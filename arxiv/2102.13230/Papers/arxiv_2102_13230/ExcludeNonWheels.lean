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

public import Papers.arxiv_2102_13230.Defs

import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
import Papers.arxiv_2102_13230.Extension
import Papers.arxiv_2102_13230.LinkPlanarity
import Papers.arxiv_2102_13230.Shells3DCyclic
import Papers.arxiv_2102_13230.ThreeManifoldLinks

/-!
# Exclusion of Non-Wheel 3-Cyclic Shells

Formalizes Lemmas 4.3 and 4.6 of Arocha and Fernández-Hidalgo (`arXiv:2102.13230`,
`condition.tex`):
- Under an intersection-preserving bijection $f : \Delta_3 \to \Delta'_3$ between closed
  $3$-manifold triangulations, the image of a $3CW_6$ edge wheel cannot span $CS_6$
  (`not_spans_CS6_of_isIntersectionPreserving`, Lemma 4.3) and the image of a $3CW_8$ edge wheel
  cannot span $CF_8$ (`not_spans_CF8_of_isIntersectionPreserving`, Lemma 4.6).

## Source correspondence & errata

- `condition.tex` (Section 4, Lemmas 4.3 & 4.6,
  Observations 4.4 & 4.7, Corollaries 4.5 & 4.8).
- Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2102_13230

open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
  PaperLib.PreAbstractSimplicialComplex SimpleGraph

/-! ### 1. Exclusion of CS₆ and CF₈ under intersection-preserving maps -/

section ExcludeCS6AndCF8

private lemma triple_swap12 {ι : Type*} [DecidableEq ι] (a b c : ι) :
    ({a, b, c} : Finset ι) = {b, a, c} := by ext x; simp; tauto

private lemma card_triple_of_ne {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

/-- At most two $3$-simplices contain a given $2$-simplex in a closed $3$-manifold
triangulation. -/
theorem three_facets_of_triangle_eq {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} (hK : IsThreeManifoldTriangulation K)
    {Y : Finset V} (hY : Y ∈ simplicesOfDim K 2)
    {F₁ F₂ F₃ : SimplexOfDim K 3} (h1 : Y ⊆ F₁.1) (h2 : Y ⊆ F₂.1) (h3 : Y ⊆ F₃.1) :
    F₁ = F₂ ∨ F₁ = F₃ ∨ F₂ = F₃ := by
  obtain ⟨_, _, _, _, -, -, hall⟩ := exists_two_facets_of_triangle hK hY
  rcases hall F₁.1 (mem_simplicesOfDim_iff.mpr F₁.2) h1 with a | a <;>
    rcases hall F₂.1 (mem_simplicesOfDim_iff.mpr F₂.2) h2 with b | b <;>
    rcases hall F₃.1 (mem_simplicesOfDim_iff.mpr F₃.2) h3 with c | c
  all_goals first | exact Or.inl (Subtype.ext (a.trans b.symm)) |
    exact Or.inr (Or.inl (Subtype.ext (a.trans c.symm))) |
    exact Or.inr (Or.inr (Subtype.ext (b.trans c.symm)))

/-- A nonempty subset of cardinality `d + 1` inside a $3$-simplex is a $d$-simplex. -/
theorem mem_simplicesOfDim_of_subset_facet {V : Type*}
    {K : AbstractSimplicialComplex V} {d : ℕ} (X : SimplexOfDim K 3)
    {S : Finset V} (hsub : S ⊆ X.1) (hcard : S.card = d + 1) :
    S ∈ simplicesOfDim K d :=
  mem_simplicesOfDim_iff.mpr ⟨(K.isRelLowerSet_faces X.2.1).2 hsub
    (Finset.card_pos.mp (by omega)), hcard⟩

/-- If `insert t S ⊆ X` with `t ∉ S` and `S` nonempty, then `S` lies in the link of `t`. -/
theorem insert_mem_link_singleton {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} (X : SimplexOfDim K 3) {t : V}
    {S : Finset V} (hne : S.Nonempty) (ht : t ∉ S) (hsub : insert t S ⊆ X.1) :
    S ∈ PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {t} := by
  rw [mem_link_nonempty, Finset.disjoint_singleton_right, Finset.union_singleton]
  exact ⟨hne, ht, mem_toPreAbstractSimplicialComplex.mpr ((K.isRelLowerSet_faces X.2.1).2 hsub
    (Finset.insert_nonempty t S))⟩

private lemma not_all_adj_five {W : Type*} {G : SimpleGraph W}
    (hkp : G.IsKuratowskiPlanar) (v : Fin 5 → W) (hinj : Function.Injective v)
    (hadj : ∀ i j : Fin 5, i ≠ j → G.Adj (v i) (v j)) : False :=
  hkp.not_isTopologicalMinor_completeGraph_fin5
    (⟨⟨v, fun h ↦ hadj _ _ h⟩, hinj⟩ : Copy (completeGraph (Fin 5)) G).isTopologicalMinor

/-- Cyclic successor modulo `k` on `Fin k`. -/
@[expose] def cycNext {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩

/-- Cyclic predecessor modulo `k` on `Fin k`. -/
@[expose] def cycPrev {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.1 + (k - 1)) % k, Nat.mod_lt _ hk⟩

@[simp]
theorem cycNext_val {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (cycNext hk i).1 = (i.1 + 1) % k := rfl

@[simp]
theorem cycPrev_val {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (cycPrev hk i).1 = (i.1 + (k - 1)) % k := rfl

private lemma cycNext_ne_self {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    cycNext (by omega : 0 < k) i ≠ i := fun h ↦ by
  have hv := congrArg Fin.val h; dsimp [cycNext] at hv
  have := i.isLt
  by_cases hl : i.1 + 1 = k
  · rw [hl, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma cycNext_cycPrev {k : ℕ} (hk : 0 < k) (i : Fin k) :
    cycNext hk (cycPrev hk i) = i := Fin.ext (by
  dsimp [cycNext, cycPrev]; simp only [Nat.mod_add_mod]; have hi := i.isLt
  rw [show i.1 + (k - 1) + 1 = i.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi])

private lemma cycPrev_cycNext {k : ℕ} (hk : 0 < k) (i : Fin k) :
    cycPrev hk (cycNext hk i) = i := Fin.ext (by
  dsimp [cycNext, cycPrev]; simp only [Nat.mod_add_mod]; have hi := i.isLt
  rw [show i.1 + 1 + (k - 1) = i.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi])

private lemma eq_of_mem_cycPair_symm {k : ℕ} (hk : 3 ≤ k) {i j : Fin k}
    (h1 : i.1 = j.1 ∨ i.1 = (j.1 + 1) % k) (h2 : j.1 = i.1 ∨ j.1 = (i.1 + 1) % k) : i = j := by
  have hi := i.isLt; have hj := j.isLt
  have hmod : ∀ x : Fin k, (x.1 + 1) % k = if x.1 + 1 = k then 0 else x.1 + 1 := fun x ↦ by
    have := x.isLt; split_ifs with hl
    · rw [hl, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  simp only [hmod] at h1 h2; split_ifs at h1 h2 <;> exact Fin.ext (by omega)

/-- Intersection cardinality of cyclic pairs `{i, i+1}` and `{j, j+1}` in `Fin k`. -/
theorem card_inter_fin_cycPair {k : ℕ} (hk : 3 ≤ k) {i j : Fin k} (hij : i.1 < j.1) :
    (({i, cycNext (by omega) i} : Finset (Fin k)) ∩ {j, cycNext (by omega) j}).card =
      if j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = k - 1) then 1 else 0 := by
  have hk0 : 0 < k := by omega
  have hni : (cycNext hk0 i).1 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
  have hnj : (cycNext hk0 j).1 = if j.1 + 1 = k then 0 else j.1 + 1 := by
    dsimp [cycNext]; split_ifs with hl
    · rw [hl, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hi := i.isLt; have hj := j.isLt
  by_cases h1 : j.1 = i.1 + 1
  · have heq : ({i, cycNext hk0 i} : Finset (Fin k)) ∩ {j, cycNext hk0 j} = {j} := by
      ext x; have hx := x.isLt
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        hni, hnj]
      split_ifs <;> omega
    simp [heq, h1]
  · by_cases h2 : i.1 = 0 ∧ j.1 = k - 1
    · have heq : ({i, cycNext hk0 i} : Finset (Fin k)) ∩ {j, cycNext hk0 j} = {i} := by
        ext x; have hx := x.isLt
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
          hni, hnj]
        split_ifs <;> omega
      simp [heq, h2]
    · by_cases hjk : j.1 + 1 = k
      · simp only [hjk, ↓reduceIte] at hnj
        have heq : ({i, cycNext hk0 i} : Finset (Fin k)) ∩ {j, cycNext hk0 j} = ∅ := by
          ext x; have hx := x.isLt
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, Fin.ext_iff]
          rw [hni, hnj, not_and_or] at *; omega
        simp [heq, h1, h2]
      · simp only [hjk, ↓reduceIte] at hnj
        have heq : ({i, cycNext hk0 i} : Finset (Fin k)) ∩ {j, cycNext hk0 j} = ∅ := by
          ext x; have hx := x.isLt
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, Fin.ext_iff]
          rw [hni, hnj, not_and_or] at *; omega
        simp [heq, h1, h2]

/-- Every facet of `facets3CW k` has cardinality `4`. -/
theorem card_facets3CW_eq_four {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    (facets3CW k i).card = 4 := by
  have hk0 : 0 < k := by omega
  have hi := i.isLt
  have hmod : (i.1 + 1) % k < k := Nat.mod_lt _ hk0
  rw [facets3CW_apply hk0, Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, not_or]
      refine ⟨fun h ↦ ?_, by omega, by omega⟩
      by_cases hl : i.1 + 1 = k
      · rw [hl, Nat.mod_self] at h; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h; omega),
    Finset.card_insert_of_notMem (by simp [Fin.mk.injEq]; omega),
    Finset.card_pair (Fin.ne_of_val_ne (by dsimp; omega))]

/-- `facets3CW k` is injective for `k ≥ 3`. -/
theorem facets3CW_injective {k : ℕ} (hk : 3 ≤ k) : Function.Injective (facets3CW k) := by
  have hk0 : 0 < k := by omega
  have hmem : ∀ a b : Fin k, facets3CW k a = facets3CW k b → a.1 = b.1 ∨ a.1 = (b.1 + 1) % k :=
    fun a b hab ↦ by
      have ha : (⟨a.1, by omega⟩ : Fin (k + 2)) ∈ facets3CW k b := by
        rw [← hab, facets3CW_apply hk0]; simp
      rw [facets3CW_apply hk0] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ha
      have := a.isLt
      rcases ha with h | h | h | h <;> first | exact Or.inl h | exact Or.inr h | omega
  exact fun r₁ r₂ h ↦ eq_of_mem_cycPair_symm hk (hmem r₁ r₂ h) (hmem r₂ r₁ h.symm)

/-- Distinct cyclic steps `{a_i, a_{i+1}, t, b}` yield distinct $3$-simplices. -/
theorem wheel_facets_injective {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} {k : ℕ} (hk : 3 ≤ k)
    {t b : V} {a : Fin k → V} {W : Fin k → SimplexOfDim K 3}
    (ha_inj : Function.Injective a) (ha_ne_t : ∀ i, a i ≠ t) (ha_ne_b : ∀ i, a i ≠ b)
    (hW_eq : ∀ i, (W i).1 = {a i, a (cycNext (by omega) i), t, b}) :
    Function.Injective W := by
  have hk0 : 0 < k := by omega
  have hmem : ∀ u v : Fin k, (W u).1 = (W v).1 → u.1 = v.1 ∨ u.1 = (v.1 + 1) % k := fun u v huv ↦ by
    have hm : a u ∈ ({a v, a (cycNext hk0 v), t, b} : Finset V) := by
      rw [← hW_eq v, ← huv, hW_eq u]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, ha_ne_t, ha_ne_b, or_false] at hm
    exact hm.elim
      (fun h ↦ Or.inl (congrArg Fin.val (ha_inj h)))
      (fun h ↦ Or.inr (congrArg Fin.val (ha_inj h)))
  exact fun i j hij ↦ eq_of_mem_cycPair_symm hk
    (hmem i j (congrArg Subtype.val hij)) (hmem j i (congrArg Subtype.val hij.symm))

/-- Extract the central edge `{t, b}`, rim vertices `a_i`, and ordered wheel facets `W_i`
from a realization of `facets3CW k`. -/
theorem exists_wheel_of_realizesModel_threeCW {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} (hK : IsThreeManifoldTriangulation K)
    {k : ℕ} (hk : 3 ≤ k) (H : Fin k → SimplexOfDim K 3)
    (hreal : ∃ b : Fin (k + 2) → V, Function.Injective b ∧
      ∀ i : Fin k, ∃ j : Fin k, (H j).1 = (facets3CW k i).image b) :
    ∃ (t b : V) (a : Fin k → V) (W : Fin k → SimplexOfDim K 3),
      t ≠ b ∧ ({t, b} : Finset V) ∈ simplicesOfDim K 1 ∧
      Function.Injective a ∧ (∀ i, a i ≠ t) ∧ (∀ i, a i ≠ b) ∧
      (∀ i, (W i).1 = {a i, a (cycNext (by omega) i), t, b}) ∧
      (∀ i, ∃ j, H j = W i) ∧
      (∀ X : SimplexOfDim K 3, ({t, b} : Finset V) ⊆ X.1 ↔ ∃ i, W i = X) := by
  have hk0 : 0 < k := by omega
  obtain ⟨e, he_inj, he_eq⟩ := hreal
  let t : V := e ⟨k, by omega⟩; let b : V := e ⟨k + 1, by omega⟩
  let a : Fin k → V := fun i ↦ e ⟨i.1, by omega⟩
  have hval : ∀ {x y : Fin (k + 2)}, e x = e y → x.1 = y.1 := fun h ↦ congrArg Fin.val (he_inj h)
  have htb : t ≠ b := fun h ↦ by have := hval h; dsimp at this; omega
  have ha_inj : Function.Injective a := fun i j h ↦ Fin.ext (by simpa [a] using hval h)
  have ha_ne_t : ∀ i, a i ≠ t := fun i h ↦ by have := hval h; dsimp [a] at this; omega
  have ha_ne_b : ∀ i, a i ≠ b := fun i h ↦ by have := hval h; dsimp [a] at this; omega
  have hex_W : ∀ i : Fin k, ∃ j : Fin k, (H j).1 = {a i, a (cycNext hk0 i), t, b} := fun i ↦
    let ⟨j, hj⟩ := he_eq i
    ⟨j, hj.trans (by rw [facets3CW_apply hk0 i]; ext z; simp [a, cycNext, t, b])⟩
  let W : Fin k → SimplexOfDim K 3 := fun i ↦
    ⟨{a i, a (cycNext hk0 i), t, b}, (hex_W i).choose_spec ▸ (H (hex_W i).choose).2.1,
      (hex_W i).choose_spec ▸ (H (hex_W i).choose).2.2⟩
  have hW_inj : Function.Injective W := wheel_facets_injective hk ha_inj ha_ne_t ha_ne_b fun _ ↦ rfl
  let S : Finset (SimplexOfDim K 3) := Finset.univ.image W
  have htb_sub_W : ∀ i : Fin k, ({t, b} : Finset V) ⊆ (W i).1 := fun i z hz ↦ by
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have hedge : ({t, b} : Finset V) ∈ simplicesOfDim K 1 :=
    mem_simplicesOfDim_of_subset_facet (W ⟨0, hk0⟩) (htb_sub_W ⟨0, hk0⟩) (Finset.card_pair htb)
  obtain ⟨m, H', hm3, _, hH'_all, hH'_cyc, -⟩ := exists_threeCW_of_edge hK htb hedge
  have hm0 : 0 < m := by omega
  let φ : Fin k → Fin m := fun i ↦ ((hH'_all (W i)).mp (htb_sub_W i)).choose
  have hφ_spec : ∀ i : Fin k, H' (φ i) = W i := fun i ↦
    ((hH'_all (W i)).mp (htb_sub_W i)).choose_spec
  have hY_in_S : ∀ (u : Fin k) (X : SimplexOfDim K 3), ({a u, t, b} : Finset V) ⊆ X.1 → X ∈ S := by
    intro u X hsub; let pv := cycPrev hk0 u
    rcases three_facets_of_triangle_eq hK (F₁ := X) (F₂ := W u) (F₃ := W pv)
      (mem_simplicesOfDim_of_subset_facet (W u)
        (fun z hz ↦ by
          dsimp [W]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
        (card_triple_of_ne (ha_ne_t u) (ha_ne_b u) htb))
      hsub
      (fun z hz ↦ by dsimp [W]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
      (fun z hz ↦ by
        dsimp [W, pv]; rw [cycNext_cycPrev hk0 u]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto) with rfl | rfl | h3
    exacts [Finset.mem_image_of_mem W (Finset.mem_univ u),
      Finset.mem_image_of_mem W (Finset.mem_univ pv),
      False.elim (cycNext_ne_self hk pv (by rw [cycNext_cycPrev hk0 u]; exact hW_inj h3))]
  have hstep_S : ∀ r : Fin m, H' r ∈ S → H' (cycNext hm0 r) ∈ S := by
    intro r hr; let r' := cycNext hm0 r
    have hcard_inter : ((H' r).1 ∩ (H' r').1).card = 3 := by
      have hinter := (isCyclicShellFacets_iff.mp hH'_cyc).2.2.2.2
      by_cases hl : r.1 + 1 = m
      · have hr'0 : r' = ⟨0, hm0⟩ := Fin.ext (by simp [r', cycNext, hl])
        have hrm : r.1 = m - 1 := by omega
        have h := hinter ⟨0, hm0⟩ r (by dsimp; omega)
        simpa [hrm, ← hr'0, Finset.inter_comm] using h
      · have h1 : r'.1 = r.1 + 1 := by
          dsimp [r', cycNext]; exact Nat.mod_eq_of_lt (by omega)
        have h := hinter r r' (by omega)
        simpa [h1] using h
    obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hr
    have hor_au : a u ∈ (H' r).1 ∩ (H' r').1 ∨ a (cycNext hk0 u) ∈ (H' r).1 ∩ (H' r').1 := by
      by_contra hn; push Not at hn
      have hle2 := Finset.card_le_card (fun z hz ↦ by
        have hzW := (hu ▸ Finset.inter_subset_left : (H' r).1 ∩ (H' r').1 ⊆ (W u).1) hz
        simp only [W, Finset.mem_insert, Finset.mem_singleton] at hzW
        rcases hzW with rfl | rfl | rfl | rfl
        exacts [absurd hz hn.1, absurd hz hn.2, by simp, by simp] :
          (H' r).1 ∩ (H' r').1 ⊆ {t, b})
      rw [Finset.card_pair htb, hcard_inter] at hle2; omega
    have htb_r' : ({t, b} : Finset V) ⊆ (H' r').1 := (hH'_all (H' r')).mpr ⟨r', rfl⟩
    exact hor_au.elim
      (fun h ↦ hY_in_S u _ (Finset.insert_subset (Finset.mem_inter.mp h).2 htb_r'))
      (fun h ↦ hY_in_S (cycNext hk0 u) _ (Finset.insert_subset (Finset.mem_inter.mp h).2 htb_r'))
  let r₀ := φ ⟨0, hk0⟩
  have hwalk : ∀ n : ℕ, H' ⟨(r₀.1 + n) % m, Nat.mod_lt _ hm0⟩ ∈ S := by
    intro n; induction n with
    | zero =>
      rw [(Fin.ext (by simp [Nat.mod_eq_of_lt r₀.isLt]) :
        (⟨(r₀.1 + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = r₀), hφ_spec ⟨0, hk0⟩]
      exact Finset.mem_image_of_mem W (Finset.mem_univ _)
    | succ n ih =>
      have hstep := hstep_S ⟨(r₀.1 + n) % m, Nat.mod_lt _ hm0⟩ ih
      rwa [(Fin.ext (by simp [cycNext, Nat.mod_add_mod, Nat.add_assoc]) :
        cycNext hm0 ⟨(r₀.1 + n) % m, Nat.mod_lt _ hm0⟩ =
          ⟨(r₀.1 + (n + 1)) % m, Nat.mod_lt _ hm0⟩)] at hstep
  refine ⟨t, b, a, W, htb, hedge, ha_inj, ha_ne_t, ha_ne_b, fun _ ↦ rfl,
    fun i ↦ ⟨(hex_W i).choose, Subtype.ext (hex_W i).choose_spec⟩, fun X ↦ ?_⟩
  rw [hH'_all]
  exact ⟨fun ⟨r, hr⟩ ↦ by
    have hrS : H' r ∈ S := by
      have h1 := r.isLt; have h2 := r₀.isLt
      have hidx : (⟨(r₀.1 + (r.1 + m - r₀.1)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = r :=
        Fin.ext (by dsimp; rw [show r₀.1 + (r.1 + m - r₀.1) = r.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h1])
      exact hidx ▸ hwalk (r.1 + m - r₀.1)
    let ⟨i, _, hi⟩ := Finset.mem_image.mp hrS; exact ⟨i, hi.trans hr⟩,
    fun ⟨i, hi⟩ ↦ ⟨φ i, (hφ_spec i).trans hi⟩⟩

/-- Match individual facets across an active-complex simplicial equivalence between
facet-generated precomplexes when `A` covers `α`. -/
theorem exists_model_facets_of_activeEquiv {p q : ℕ} {α γ : Type*}
    [DecidableEq α] [DecidableEq γ] (A : Fin p → Finset α) (B : Fin q → Finset γ)
    (φ : PreAbstractSimplicialComplex.SimplicialEquiv
      (activeComplex (PreAbstractSimplicialComplex.ofFacetFinset
        (Finset.univ.image A))).toPreAbstractSimplicialComplex
      (activeComplex (PreAbstractSimplicialComplex.ofFacetFinset
        (Finset.univ.image B))).toPreAbstractSimplicialComplex)
    (hAcov : ∀ a : α, ∃ r : Fin p, a ∈ A r)
    (hAc : ∀ r, (A r).card = 4) (hBc : ∀ s, (B s).card = 4) :
    ∃ b : α → γ, Function.Injective b ∧ ∀ r : Fin p, ∃ s : Fin q, B s = (A r).image b := by
  let PA := PreAbstractSimplicialComplex.ofFacetFinset (Finset.univ.image A)
  have ha_PA : ∀ a : α, ({a} : Finset α) ∈ PA := fun a ↦
    let ⟨r, hr⟩ := hAcov a
    mem_ofFacetFinset_iff.mpr ⟨Finset.singleton_nonempty a, A r,
      Finset.mem_image_of_mem _ (Finset.mem_univ r), Finset.singleton_subset_iff.mpr hr⟩
  let b : α → γ := fun a ↦ (φ ⟨a, ha_PA a⟩).1
  have hb_inj : Function.Injective b := fun _ _ h ↦
    Subtype.mk.inj (EquivLike.injective φ (Subtype.ext h))
  refine ⟨b, hb_inj, fun r ↦ ?_⟩
  let S : Finset {a : α // ({a} : Finset α) ∈ PA} :=
    (A r).map ⟨fun a ↦ ⟨a, ha_PA a⟩, fun _ _ h ↦ Subtype.mk.inj h⟩
  have hS_map : S.map (Function.Embedding.subtype _) = A r := by
    ext a; simp only [S, Finset.mem_map]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ h ▸ hx, fun ha ↦ ⟨_, ⟨a, ha, rfl⟩, rfl⟩⟩
  have hS_act : S ∈ activeComplex PA := by
    rw [mem_activeComplex_iff, hS_map, mem_ofFacetFinset_iff]
    exact ⟨Finset.card_pos.mp (by rw [hAc r]; omega), A r,
      Finset.mem_image_of_mem _ (Finset.mem_univ r), Finset.Subset.rfl⟩
  have himg := (φ.image_mem_iff S).mpr (mem_toPreAbstractSimplicialComplex.mpr hS_act)
  rw [mem_toPreAbstractSimplicialComplex, mem_activeComplex_iff, mem_ofFacetFinset_iff] at himg
  obtain ⟨_, F, hF, hsub⟩ := himg
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hF
  have hsub' : (A r).image b ⊆ B s := fun z hz ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact hsub (Finset.mem_map_of_mem _ (Finset.mem_image_of_mem φ (Finset.mem_map_of_mem _ ha)))
  exact ⟨s, (Finset.eq_of_subset_of_card_le hsub'
    (by rw [Finset.card_image_of_injective _ hb_inj, hAc r, hBc s])).symm⟩

/-- Extract an injective vertex realization from `SpansShell T M` when `M` covers `β`. -/
theorem exists_model_facets_of_spansShell {V' β : Type*} [DecidableEq V'] [DecidableEq β]
    {k m : ℕ} (T : Fin k → Finset V') (M : Fin m → Finset β)
    (hT_card : ∀ j : Fin k, (T j).card = 4) (hM_card : ∀ i : Fin m, (M i).card = 4)
    (hM_cov : ∀ r : β, ∃ i : Fin m, r ∈ M i) (hspan : SpansShell T M) :
    ∃ (b : β → V'), Function.Injective b ∧
      ∀ i : Fin m, ∃ j : Fin k, T j = (M i).image b :=
  let ⟨e⟩ := spansShell_iff.mp hspan
  exists_model_facets_of_activeEquiv M T e.symm hM_cov hM_card hT_card

/-- `facets3CW k` covers every vertex of `Fin (k + 2)` when `0 < k`. -/
theorem facets3CW_covers {k : ℕ} (hk : 0 < k) (r : Fin (k + 2)) :
    ∃ i : Fin k, r ∈ facets3CW k i := by
  by_cases hr : r.1 < k
  · refine ⟨⟨r.1, hr⟩, ?_⟩
    rw [facets3CW_apply hk]; simp
  · refine ⟨⟨0, hk⟩, ?_⟩
    rw [facets3CW_apply hk]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    have := r.isLt; omega

/-- Convert surjectivity onto an injective `Fin k`-indexed family into a forward match. -/
theorem exists_match_of_surj_eq_card {k : ℕ} {α β : Type*}
    (A : Fin k → α) (B : Fin k → β) (g : α → β)
    (hBinj : Function.Injective B) (hsurj : ∀ s, ∃ j, g (A j) = B s) (j : Fin k) :
    ∃ s, g (A j) = B s := by
  classical
  have heq : Finset.univ.image (g ∘ A) = Finset.univ.image B :=
    (Finset.eq_of_subset_of_card_le
      (fun _ hy ↦ let ⟨s, _, hs⟩ := Finset.mem_image.mp hy; let ⟨r, hr⟩ := hsurj s
        Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.trans hs⟩)
      (by rw [Finset.card_image_of_injective _ hBinj]; exact Finset.card_image_le)).symm
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp
    (heq ▸ Finset.mem_image_of_mem (g ∘ A) (Finset.mem_univ j))
  exact ⟨s, hs.symm⟩

private lemma cs6_nonfacet_inter_ge_two_count (r : Fin 6) (U : Finset (Fin 6))
    (hU3 : U.card = 3) (hUsub : U ⊆ facetsCS6 r) :
    4 ≤ (Finset.univ.filter fun s : Fin 6 ↦ 2 ≤ (U ∩ facetsCS6 s).card).card := by
  revert r U; decide

private lemma card_facetsCF8 (r : Fin 8) : (facetsCF8 r).card = 4 := by
  revert r; decide

private lemma cf8_nonfacet_inter_ge_five_aux :
    ∀ r : Fin 8, ∀ x ∈ facetsCF8 r,
      (∀ s : Fin 8, s ≠ r → ¬ (facetsCF8 r).erase x ⊆ facetsCF8 s) →
      5 ≤ (Finset.univ.filter fun s : Fin 8 ↦
        2 ≤ (((facetsCF8 r).erase x) ∩ facetsCF8 s).card).card := by
  decide

private lemma cf8_nonfacet_inter_ge_five (r : Fin 8) (U : Finset (Fin 8))
    (hU3 : U.card = 3) (hUsub : U ⊆ facetsCF8 r)
    (hnone : ∀ s : Fin 8, s ≠ r → ¬ U ⊆ facetsCF8 s) :
    5 ≤ (Finset.univ.filter fun s : Fin 8 ↦ 2 ≤ (U ∩ facetsCF8 s).card).card := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
    (show (facetsCF8 r \ U).card = 1 by
      rw [Finset.card_sdiff_of_subset hUsub, card_facetsCF8 r, hU3])
  have hUeq : (facetsCF8 r).erase x = U := by
    have h1 := Finset.sdiff_sdiff_eq_self hUsub; rwa [hx, Finset.sdiff_singleton_eq_erase] at h1
  rcases hUeq with rfl; exact cf8_nonfacet_inter_ge_five_aux r x
    (Finset.mem_sdiff.mp (hx.symm ▸ Finset.mem_singleton_self x)).1 hnone

private def edgeBit (n a b : ℕ) : ℕ :=
  (1 <<< (a * n + b)) ||| (1 <<< (b * n + a))

private def triBit (n a b m : ℕ) : ℕ :=
  edgeBit n a b ||| edgeBit n a m ||| edgeBit n b m

private def maskHasEdge (n mask : ℕ) (u v : Fin n) : Bool :=
  mask.testBit (u.1 * n + v.1)

private lemma testBit_edgeBit {n a b u v : ℕ} (_hu : u < n) (hv : v < n) (ha : a < n) (hb : b < n)
    (h : (edgeBit n a b).testBit (u * n + v) = true) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  have hn : 0 < n := by omega
  simp only [edgeBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at h
  have hdecomp : ∀ (p q r s : ℕ), q < n → s < n → p * n + q = r * n + s → p = r ∧ q = s :=
    fun p q r s hq hs e ↦
      ⟨by have h1 := congrArg (· / n) e
          rw [Nat.mul_comm p n, Nat.mul_comm r n, Nat.mul_add_div hn, Nat.mul_add_div hn,
            Nat.div_eq_of_lt hq, Nat.div_eq_of_lt hs, add_zero, add_zero] at h1
          exact h1,
       by have h2 := congrArg (· % n) e
          rw [Nat.mul_comm p n, Nat.mul_comm r n, Nat.mul_add_mod, Nat.mul_add_mod,
            Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hs] at h2
          exact h2⟩
  rcases h with h1 | h2
  · exact Or.inl (hdecomp u v a b hv hb h1.symm)
  · exact Or.inr (hdecomp u v b a hv ha h2.symm)

private lemma testBit_triBit {n a b m : ℕ} (ha : a < n) (hb : b < n) (hm : m < n)
    {u v : Fin n} (h : (triBit n a b m).testBit (u.1 * n + v.1) = true) :
    u ∈ ({⟨a, ha⟩, ⟨b, hb⟩, ⟨m, hm⟩} : Finset (Fin n)) ∧
    v ∈ ({⟨a, ha⟩, ⟨b, hb⟩, ⟨m, hm⟩} : Finset (Fin n)) := by
  simp only [triBit, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · rcases testBit_edgeBit u.isLt v.isLt ha hb h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rcases testBit_edgeBit u.isLt v.isLt ha hm h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rcases testBit_edgeBit u.isLt v.isLt hb hm h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private def hasK5MaskBool (n mask : ℕ) : Bool :=
  let c := List.finRange n
  c.any fun s1 ↦ c.any fun s2 ↦ decide (s1.1 < s2.1) && maskHasEdge n mask s1 s2 &&
    c.any fun s3 ↦ decide (s2.1 < s3.1) && maskHasEdge n mask s1 s3 && maskHasEdge n mask s2 s3 &&
      c.any fun s4 ↦ decide (s3.1 < s4.1) &&
        maskHasEdge n mask s1 s4 && maskHasEdge n mask s2 s4 && maskHasEdge n mask s3 s4

private def findMidMaskOpt (n mask : ℕ) (forbid : List (Fin n)) (u v : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun m ↦
    !forbid.contains m && maskHasEdge n mask u m && maskHasEdge n mask m v

private def hasK33SubdivMaskBool (n mask : ℕ) : Bool :=
  let c := List.finRange n
  c.any fun l1 ↦ c.any fun l2 ↦ decide (l1.1 < l2.1) &&
    c.any fun r0 ↦ decide (r0 ≠ l1 ∧ r0 ≠ l2) &&
      c.any fun r1 ↦ decide (r0.1 < r1.1 ∧ r1 ≠ l1 ∧ r1 ≠ l2) &&
        c.any fun r2 ↦ decide (r1.1 < r2.1 ∧ r2 ≠ l1 ∧ r2 ≠ l2) &&
          let forbid := [l1, l2, r0, r1, r2]
          let pairs := [(l1, r0), (l1, r1), (l1, r2), (l2, r0), (l2, r1), (l2, r2)]
          pairs.all (fun p ↦
            maskHasEdge n mask p.1 p.2 || (findMidMaskOpt n mask forbid p.1 p.2).isSome) &&
          (pairs.filterMap fun p ↦
            if maskHasEdge n mask p.1 p.2 then none else findMidMaskOpt n mask forbid p.1 p.2).Nodup

private lemma not_nodup_filterMap_of_getElem_eq {α : Type*} {L : List (Option α)} {i j : ℕ}
    {x : α} (hi_lt : i < L.length) (hj_lt : j < L.length) (hij : i ≠ j)
    (hi : L[i] = some x) (hj : L[j] = some x) : ¬ (L.filterMap id).Nodup := by
  induction L generalizing i j with
  | nil => simp at hi_lt
  | cons a tl ih =>
    intro hnd
    cases i with
    | zero =>
      cases j with
      | zero => exact hij rfl
      | succ j' =>
        simp only [List.getElem_cons_zero] at hi; subst hi
        simp only [List.getElem_cons_succ] at hj
        simp only [List.filterMap, id_eq, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_filterMap.mpr
          ⟨some x, hj ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj_lt), rfl⟩)
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hj; subst hj
        simp only [List.getElem_cons_succ] at hi
        simp only [List.filterMap, id_eq, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_filterMap.mpr
          ⟨some x, hi ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi_lt), rfl⟩)
      | succ j' =>
        have hnd' : (tl.filterMap id).Nodup := by
          cases a with
          | none => simp only [List.filterMap, id_eq] at hnd; exact hnd
          | some y =>
            simp only [List.filterMap, id_eq, List.nodup_cons] at hnd
            exact hnd.2
        exact ih (Nat.lt_of_succ_lt_succ hi_lt) (Nat.lt_of_succ_lt_succ hj_lt)
          (fun h ↦ hij (congrArg Nat.succ h)) hi hj hnd'

private def cs6Mask (c0 c1 c2 c3 c4 c5 : Bool) : ℕ :=
  triBit 6 0 1 (if c0 then 3 else 4) ||| triBit 6 1 2 (if c1 then 4 else 5) |||
  triBit 6 2 3 (if c2 then 5 else 0) ||| triBit 6 3 4 (if c3 then 0 else 1) |||
  triBit 6 4 5 (if c4 then 1 else 2) ||| triBit 6 5 0 (if c5 then 2 else 3)

private lemma cs6_model_nonplanar_bool :
    ∀ c0 c1 c2 c3 c4 c5 : Bool,
      let m := cs6Mask c0 c1 c2 c3 c4 c5
      (hasK5MaskBool 6 m || hasK33SubdivMaskBool 6 m) = true := by decide

private def cf8Mask (c0 c1 c2 c3 c4 c5 : Fin 4) : ℕ :=
  edgeBit 8 0 1 ||| edgeBit 8 1 2 ||| edgeBit 8 2 3 ||| edgeBit 8 3 4 |||
  edgeBit 8 4 5 ||| edgeBit 8 5 6 ||| edgeBit 8 6 7 ||| edgeBit 8 7 0 |||
  triBit 8 0 1 ((3 + c0.1) % 8) ||| triBit 8 1 2 ((4 + c1.1) % 8) |||
  triBit 8 2 3 ((5 + c2.1) % 8) ||| triBit 8 3 4 ((6 + c3.1) % 8) |||
  triBit 8 4 5 ((7 + c4.1) % 8) ||| triBit 8 5 6 ((8 + c5.1) % 8)

private def cf8CheckC0 (c0 : Fin 4) : Bool :=
  ([0, 1, 2, 3] : List (Fin 4)).all fun c1 ↦ ([0, 1, 2, 3] : List (Fin 4)).all fun c2 ↦
    ([0, 1, 2, 3] : List (Fin 4)).all fun c3 ↦ ([0, 1, 2, 3] : List (Fin 4)).all fun c4 ↦
      ([0, 1, 2, 3] : List (Fin 4)).all fun c5 ↦
        let m := cf8Mask c0 c1 c2 c3 c4 c5
        hasK5MaskBool 8 m || hasK33SubdivMaskBool 8 m

private lemma cf8CheckC0_0 : cf8CheckC0 0 = true := by decide +kernel
private lemma cf8CheckC0_1 : cf8CheckC0 1 = true := by decide +kernel
private lemma cf8CheckC0_2 : cf8CheckC0 2 = true := by decide +kernel
private lemma cf8CheckC0_3 : cf8CheckC0 3 = true := by decide +kernel

private lemma wheel_tri_in_link {V : Type*} [DecidableEq V] {K : AbstractSimplicialComplex V}
    {k : ℕ} (hk : 3 ≤ k) {t b : V} {a : Fin k → V} {W : Fin k → SimplexOfDim K 3}
    (htb : t ≠ b) (ha_ne_t : ∀ i, a i ≠ t)
    (hW_eq : ∀ i, (W i).1 = {a i, a (cycNext (by omega) i), t, b}) (i : Fin k) :
    ({b, a i, a (cycNext (by omega) i)} : Finset V) ∈
      PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {t} :=
  insert_mem_link_singleton (W i) (Finset.insert_nonempty _ _) (by simp [htb, (ha_ne_t _).symm])
    (fun z hz ↦ by rw [hW_eq i]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)

private lemma false_of_wheel_mask_nonplanar {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} (hK : IsThreeManifoldTriangulation K)
    {k : ℕ} (hk : 3 ≤ k) {t b : V} {a : Fin k → V} {W : Fin k → SimplexOfDim K 3}
    (htb : t ≠ b) (ha_inj : Function.Injective a)
    (ha_ne_t : ∀ i, a i ≠ t) (ha_ne_b : ∀ i, a i ≠ b)
    (hW_eq : ∀ i, (W i).1 = {a i, a (cycNext (by omega) i), t, b})
    (tris : Finset (Finset (Fin (k + 1))))
    (htris_L : ∀ T ∈ tris,
      T.image (fun r : Fin (k + 1) ↦ if hr : r.1 < k then a ⟨r.1, hr⟩ else b) ∈
        PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {t})
    {mask : ℕ}
    (hhub : ∀ u : Fin k, ∃ T ∈ tris, Fin.last k ∈ T ∧ u.castSucc ∈ T)
    (hadj : ∀ {u v : Fin k}, maskHasEdge k mask u v = true →
      ∃ T ∈ tris, u.castSucc ∈ T ∧ v.castSucc ∈ T)
    (hbool : (hasK5MaskBool k mask || hasK33SubdivMaskBool k mask) = true) : False := by
  classical
  let L := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {t}
  have : Finite ↑L.faces := by
    dsimp [L]; exact ((isThreeManifoldTriangulation_iff.mp hK).2 t).finite_faces.to_subtype
  have hfinL : Finite {w : V // ({w} : Finset V) ∈ L} :=
    Finite.of_injective
      (fun u : {w : V // ({w} : Finset V) ∈ L} ↦ (⟨{u.1}, u.2⟩ : L.faces))
      fun _ _ h ↦ Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))
  let _ : Fintype {w : V // ({w} : Finset V) ∈ L} := Fintype.ofFinite _
  have hb_wheel_L := wheel_tri_in_link hk htb ha_ne_t hW_eq
  let v : Fin (k + 1) → {w : V // ({w} : Finset V) ∈ L} := fun r ↦
    if hr : r.1 < k then
      ⟨a ⟨r.1, hr⟩, (L.isRelLowerSet_faces (hb_wheel_L ⟨r.1, hr⟩)).2
        (by simp) (Finset.singleton_nonempty _)⟩
    else ⟨b, (L.isRelLowerSet_faces (hb_wheel_L ⟨0, by omega⟩)).2
        (by simp) (Finset.singleton_nonempty _)⟩
  have hv_inj : Function.Injective v := fun r₁ r₂ heq ↦ by
    by_cases h1 : r₁.1 < k <;> by_cases h2 : r₂.1 < k <;>
      simp only [v, h1, h2, ↓reduceDIte, Subtype.mk.injEq] at heq
    · exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (ha_inj heq))
    · exact absurd heq (ha_ne_b ⟨r₁.1, h1⟩)
    · exact absurd heq.symm (ha_ne_b ⟨r₂.1, h2⟩)
    · exact Fin.ext (by have := r₁.isLt; have := r₂.isLt; omega)
  have hadj_pair : ∀ {p q : Fin (k + 1)}, p ≠ q → (∃ T ∈ tris, p ∈ T ∧ q ∈ T) →
      (activeComplex L).oneSkeleton.Adj (v p) (v q) := by
    rintro p q hpq ⟨T, hT, hpT, hqT⟩
    have hTv : T.image v ∈ activeComplex L := by
      rw [mem_activeComplex_iff, Finset.map_eq_image, Finset.image_image]
      convert htris_L T hT using 2; ext r; dsimp [v]; split_ifs <;> rfl
    exact AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hv_inj.ne hpq,
      ((activeComplex L).isRelLowerSet_faces hTv).2
        (Finset.insert_subset (Finset.mem_image_of_mem v hpT)
          (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem v hqT)))
        (Finset.insert_nonempty _ _)⟩
  have hsymm : ∀ {p q : Fin (k + 1)},
      (∃ T ∈ tris, p ∈ T ∧ q ∈ T) → ∃ T ∈ tris, q ∈ T ∧ p ∈ T :=
    fun ⟨T, hT, hp, hq⟩ ↦ ⟨T, hT, hq, hp⟩
  have hkp := isKuratowskiPlanar_activeComplex_link hK t
  rcases Bool.or_eq_true_iff.mp hbool with hk5 | hk33
  · simp only [hasK5MaskBool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk5
    obtain ⟨s1, _, s2, _, ⟨o1, e12⟩, s3, _, ⟨⟨o2, e13⟩, e23⟩,
      s4, _, ⟨⟨⟨o3, e14⟩, e24⟩, e34⟩⟩ := hk5
    let w5 : Fin 5 → Fin (k + 1) :=
      ![Fin.last k, s1.castSucc, s2.castSucc, s3.castSucc, s4.castSucc]
    have hw5_inj : Function.Injective w5 := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [w5, Fin.ext_iff] at hij ⊢ <;> omega
    refine not_all_adj_five hkp (fun p ↦ v (w5 p)) (hv_inj.comp hw5_inj) fun i j hij ↦
      hadj_pair (hw5_inj.ne hij) ?_
    fin_cases i <;> fin_cases j <;> simp only [w5] at hij ⊢
    all_goals first | exact absurd rfl hij | exact hhub _ | exact hsymm (hhub _) |
      exact hadj ‹_› | exact hsymm (hadj ‹_›)
  · simp only [hasK33SubdivMaskBool, List.any_eq_true, Bool.and_eq_true,
      List.all_eq_true, Bool.or_eq_true] at hk33
    obtain ⟨l1, _, l2, _, ho1, r0, _, hd0, r1, _, hd1, r2, _, hd2, hpairs, hnodup⟩ := hk33
    rw [decide_eq_true_eq] at ho1 hd0 hd1 hd2
    obtain ⟨d01, d02⟩ := hd0; obtain ⟨o2, d11, d12⟩ := hd1; obtain ⟨o3, d21, d22⟩ := hd2
    let forbid : List (Fin k) := [l1, l2, r0, r1, r2]
    let mid : Fin 2 → Fin 3 → Fin k := fun i j ↦
      (findMidMaskOpt k mask forbid (![l1, l2] i) (![r0, r1, r2] j)).getD l1
    let br : Fin 3 ⊕ Fin 3 → Fin (k + 1) :=
      Sum.elim ![Fin.last k, l1.castSucc, l2.castSucc] ![r0.castSucc, r1.castSucc, r2.castSucc]
    have hbr_inj : Function.Injective br := by
      rintro (i | j) (i' | j') h
      · congr 1; fin_cases i <;> fin_cases i' <;> simp [br, Fin.ext_iff] at h ⊢ <;> omega
      · fin_cases i <;> fin_cases j' <;> simp [br, Fin.ext_iff] at h <;> omega
      · fin_cases j <;> fin_cases i' <;> simp [br, Fin.ext_iff] at h <;> omega
      · congr 1; fin_cases j <;> fin_cases j' <;> simp [br, Fin.ext_iff] at h ⊢ <;> omega
    have hmid_spec : ∀ (i' : Fin 2) (j : Fin 3),
        maskHasEdge k mask (![l1, l2] i') (![r0, r1, r2] j) = false →
        ∃ u, findMidMaskOpt k mask forbid (![l1, l2] i') (![r0, r1, r2] j) = some u ∧
          (∀ z : Fin 3 ⊕ Fin 3, br z ≠ u.castSucc) ∧
          (∃ T ∈ tris, (![l1, l2] i').castSucc ∈ T ∧ u.castSucc ∈ T) ∧
          (∃ T ∈ tris, u.castSucc ∈ T ∧ (![r0, r1, r2] j).castSucc ∈ T) := by
      intro i' j hfalse
      rcases hpairs (![l1, l2] i', ![r0, r1, r2] j) (by fin_cases i' <;> fin_cases j <;> simp) with
        hedge | hsome
      · rw [hedge] at hfalse; cases hfalse
      · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
        have hp := List.find?_some hu; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
        have hnot_mem : u ∉ [l1, l2, r0, r1, r2] := fun hm ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp at hp
        refine ⟨u, hu, fun z ↦ ?_, hadj hp.1.2, hadj hp.2⟩
        rcases z with a | b <;> [fin_cases a; fin_cases b]
        · exact fun h ↦ by simp [br, Fin.ext_iff] at h; omega
        all_goals exact fun h ↦ hnot_mem (by simp [br, Fin.ext_iff] at h; simp [Fin.ext h])
    have hpath : ∀ ⦃u w : Fin 3 ⊕ Fin 3⦄,
        (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u w →
        ∃ p : (activeComplex L).oneSkeleton.Walk (v (br u)) (v (br w)), p.IsPath ∧
          ∀ z ∈ p.support, z = v (br u) ∨ z = v (br w) ∨ ∃ (i' : Fin 2) (j : Fin 3),
            (u = Sum.inl i'.succ ∧ w = Sum.inr j ∨ u = Sum.inr j ∧ w = Sum.inl i'.succ) ∧
            maskHasEdge k mask (![l1, l2] i') (![r0, r1, r2] j) = false ∧
            z = v (mid i' j).castSucc := by
      have hLR : ∀ (i j : Fin 3),
          ∃ p : (activeComplex L).oneSkeleton.Walk (v (br (Sum.inl i))) (v (br (Sum.inr j))),
            p.IsPath ∧ ∀ z ∈ p.support, z = v (br (Sum.inl i)) ∨ z = v (br (Sum.inr j)) ∨
              ∃ (i' : Fin 2), i = i'.succ ∧
                maskHasEdge k mask (![l1, l2] i') (![r0, r1, r2] j) = false ∧
                z = v (mid i' j).castSucc :=
        Fin.cases (fun j ↦
          have hrj : br (Sum.inr j) = (![r0, r1, r2] j).castSucc := by fin_cases j <;> rfl
          let h := hadj_pair (hbr_inj.ne (by simp)) (by rw [hrj]; exact hhub _)
          ⟨.cons h .nil, .cons .nil (by simp [h.ne]), fun z hz ↦ by
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl; exacts [Or.inl rfl, Or.inr (Or.inl rfl)]⟩) fun i' j ↦ by
          have hli : br (Sum.inl i'.succ) = (![l1, l2] i').castSucc := by fin_cases i' <;> rfl
          have hrj : br (Sum.inr j) = (![r0, r1, r2] j).castSucc := by fin_cases j <;> rfl
          rcases hme : maskHasEdge k mask (![l1, l2] i') (![r0, r1, r2] j) with _ | _
          · obtain ⟨u, hu, hnout, hlu, hur⟩ := hmid_spec i' j hme
            have h1 := hadj_pair (hnout (Sum.inl i'.succ)) (hli ▸ hlu)
            have h2 := hadj_pair (hnout (Sum.inr j)).symm (hrj ▸ hur)
            have hne_lr : v (br (Sum.inl i'.succ)) ≠ v (br (Sum.inr j)) :=
              hv_inj.ne (hbr_inj.ne (by simp))
            refine ⟨.cons h1 (.cons h2 .nil),
              .cons (.cons .nil (by simp [h2.ne])) (by simp [h1.ne, hne_lr]), fun z hz ↦ ?_⟩
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl
            exacts [Or.inl rfl, Or.inr (Or.inr ⟨i', rfl, hme, by simp [mid, hu]⟩),
              Or.inr (Or.inl rfl)]
          · have h := hadj_pair (hbr_inj.ne (by simp)) (hli ▸ hrj ▸ hadj hme)
            exact ⟨.cons h .nil, .cons .nil (by simp [h.ne]), fun z hz ↦ by
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl; exacts [Or.inl rfl, Or.inr (Or.inl rfl)]⟩
      rintro (i | j) (i' | j') h <;> simp at h
      · obtain ⟨p, hp, hmem⟩ := hLR i j'
        exact ⟨p, hp, fun z hz ↦ (hmem z hz).imp_right (Or.imp_right fun ⟨m, hm, hno, hz'⟩ ↦
          ⟨m, j', Or.inl ⟨congrArg Sum.inl hm, rfl⟩, hno, hz'⟩)⟩
      · obtain ⟨p, hp, hmem⟩ := hLR i' j
        exact ⟨p.reverse, hp.reverse, fun z hz ↦ by
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
          rcases hmem z hz with rfl | rfl | ⟨m, hm, hno, rfl⟩
          exacts [Or.inr (Or.inl rfl), Or.inl rfl,
            Or.inr (Or.inr ⟨m, j, Or.inr ⟨rfl, congrArg Sum.inl hm⟩, hno, rfl⟩)]⟩
    have hnot_br : ∀ {i' : Fin 2} {j : Fin 3},
        maskHasEdge k mask (![l1, l2] i') (![r0, r1, r2] j) = false →
        ∀ u : Fin 3 ⊕ Fin 3, v (br u) ≠ v (mid i' j).castSucc := fun {i' j} hno u heq ↦
      let ⟨_, hu, hnout, _, _⟩ := hmid_spec i' j hno
      hnout u (hv_inj heq ▸ by simp [mid, hu])
    let Lopt : List (Option (Fin k)) :=
      [(l1, r0), (l1, r1), (l1, r2), (l2, r0), (l2, r1), (l2, r2)].map fun p ↦
        if maskHasEdge k mask p.1 p.2 = true then none else findMidMaskOpt k mask forbid p.1 p.2
    have hnd : (Lopt.filterMap id).Nodup := by
      dsimp [Lopt]; rw [List.filterMap_map]; exact decide_eq_true_eq.mp hnodup
    refine hkp.not_isTopologicalMinor_completeBipartiteGraph_fin3
      ((SimpleGraph.isTopologicalMinor_iff _ _).mpr ⟨fun u ↦ v (br u),
        SimpleGraph.IsTopologicalMinorModel.of_unsymmetrized (hv_inj.comp hbr_inj)
          (fun _ _ h ↦ (hpath h).choose) (fun _ _ h ↦ (hpath h).choose_spec.1)
          (fun u w h z hz ↦ by
            rcases (hpath h).choose_spec.2 (v (br z)) hz with heq | heq | ⟨i', j, _, hno, heq⟩
            exacts [Or.inl (hbr_inj (hv_inj heq)), Or.inr (hbr_inj (hv_inj heq)),
              False.elim (hnot_br hno z heq)])
          (fun u₁ w₁ u₂ w₂ h₁ h₂ hne z hz₁ hz₂ ↦ by
            rcases (hpath h₁).choose_spec.2 z hz₁ with
              h1a | h1b | ⟨i₁', j₁, hord1, hno1, hz1_eq⟩ <;>
              rcases (hpath h₂).choose_spec.2 z hz₂ with
                h2a | h2b | ⟨i₂', j₂, hord2, hno2, hm_eq⟩
            all_goals first | exact ⟨Or.inl h1a, Or.inl h2a⟩ | exact ⟨Or.inl h1a, Or.inr h2b⟩ |
              exact ⟨Or.inr h1b, Or.inl h2a⟩ | exact ⟨Or.inr h1b, Or.inr h2b⟩ |
              exact False.elim (hnot_br ‹_› _ (‹z = v (br _)›.symm.trans ‹z = v _›)) | exfalso
            have hij : (i₁', j₁) = (i₂', j₂) := by_contra fun hne_pair ↦ by
              obtain ⟨u₁, hu₁, _, _, _⟩ := hmid_spec i₁' j₁ hno1
              obtain ⟨u₂, hu₂, _, _, _⟩ := hmid_spec i₂' j₂ hno2
              have hu_eq : u₁ = u₂ := by
                have hm_eq_mid : mid i₁' j₁ = mid i₂' j₂ :=
                  Fin.castSucc_inj.mp (hv_inj (hz1_eq.symm.trans hm_eq))
                dsimp [mid] at hm_eq_mid; rw [hu₁, hu₂] at hm_eq_mid; exact hm_eq_mid
              have hi1 := i₁'.isLt; have hj1 := j₁.isLt; have hi2 := i₂'.isLt; have hj2 := j₂.isLt
              have hne_val : i₁'.1 ≠ i₂'.1 ∨ j₁.1 ≠ j₂.1 := by
                by_contra hall; push Not at hall
                exact hne_pair (Prod.ext (Fin.ext hall.1) (Fin.ext hall.2))
              have hu₂' :
                  findMidMaskOpt k mask forbid (![l1, l2] i₂') (![r0, r1, r2] j₂) = some u₁ :=
                hu_eq ▸ hu₂
              exact not_nodup_filterMap_of_getElem_eq (x := u₁)
                (i := 3 * i₁'.1 + j₁.1) (j := 3 * i₂'.1 + j₂.1)
                (by simp [Lopt]; omega) (by simp [Lopt]; omega)
                (by omega)
                (by fin_cases i₁' <;> fin_cases j₁ <;>
                    (simp at hno1 hu₁; dsimp [Lopt]; simp [hno1, hu₁]))
                (by fin_cases i₂' <;> fin_cases j₂ <;>
                    (simp at hno2 hu₂'; dsimp [Lopt]; simp [hno2, hu₂']))
                hnd
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
            rcases hord1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hord2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hne rfl, hne Sym2.eq_swap, hne Sym2.eq_swap, hne rfl])⟩)

private lemma filter_mem_image_eq_inter {α β : Type*} [DecidableEq β]
    (S : Finset α) (b : α → β) (F : Finset β) :
    (S.filter fun q ↦ b q ∈ F).image b = F ∩ S.image b := by
  classical
  ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
  exact ⟨by rintro ⟨q, ⟨h1, h2⟩, rfl⟩; exact ⟨h2, q, h1, rfl⟩,
    by rintro ⟨h2, q, h1, rfl⟩; exact ⟨q, ⟨h1, h2⟩, rfl⟩⟩

private lemma not_subset_of_three_inter_facet
    {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    (hK' : IsThreeManifoldTriangulation K')
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : IsIntersectionPreserving K K' f)
    {k : ℕ} (hk : 3 ≤ k) {t b : V} {a : Fin k → V} {W : Fin k → SimplexOfDim K 3}
    (hW_eq : ∀ i, (W i).1 = {a i, a (cycNext (by omega) i), t, b})
    (hW_inj : Function.Injective W)
    {b' : Fin k → V'} (hb'_inj : Function.Injective b')
    {M : Fin k → Finset (Fin k)} {rOf : Fin k → Fin k}
    (hrOf_spec : ∀ i : Fin k, (f (W i)).1 = (M (rOf i)).image b')
    {E : SimplexOfDim K 3} (hb_not_E : b ∉ E.1)
    {U : Finset (Fin k)} (hU3 : U.card = 3) (hU_in_fE : U.image b' ⊆ (f E).1)
    {i s' : Fin k} (hs'_ne_i : s' ≠ i)
    (hU_sub_i : U ⊆ M (rOf i)) (hU_sub_s' : U ⊆ M (rOf s')) : False := by
  rcases three_facets_of_triangle_eq hK'
    (mem_simplicesOfDim_of_subset_facet (f E) hU_in_fE
      ((Finset.card_image_of_injective _ hb'_inj).trans hU3))
    (hrOf_spec i ▸ Finset.image_subset_image hU_sub_i : U.image b' ⊆ (f (W i)).1)
    (hrOf_spec s' ▸ Finset.image_subset_image hU_sub_s' : U.image b' ⊆ (f (W s')).1)
    hU_in_fE with h1 | h2 | h3
  · exact hs'_ne_i (hW_inj ((isIntersectionPreserving_iff.mp hf).1.1 h1)).symm
  · exact hb_not_E ((Subtype.ext_iff.mp
      ((isIntersectionPreserving_iff.mp hf).1.1 h2)) ▸ (by rw [hW_eq i]; simp))
  · exact hb_not_E ((Subtype.ext_iff.mp
      ((isIntersectionPreserving_iff.mp hf).1.1 h3)) ▸ (by rw [hW_eq s']; simp))

private lemma exists_link_chord_of_model
    {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    (hK : IsThreeManifoldTriangulation K) (hK' : IsThreeManifoldTriangulation K')
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : IsIntersectionPreserving K K' f)
    {k : ℕ} (hk : 3 ≤ k) (H : Fin k → SimplexOfDim K 3)
    (hH_cw : ∃ b : Fin (k + 2) → V, Function.Injective b ∧
      ∀ i : Fin k, ∃ j : Fin k, (H j).1 = (facets3CW k i).image b)
    {M : Fin k → Finset (Fin k)} (hM_inj : Function.Injective M)
    {b' : Fin k → V'} (hb'_inj : Function.Injective b')
    (hG_M : ∀ i : Fin k, ∃ j : Fin k, (f (H j)).1 = (M i).image b')
    (hcount4 : ∀ (r : Fin k) (U : Finset (Fin k)), U.card = 3 → U ⊆ M r →
      (∀ s : Fin k, s ≠ r → ¬ U ⊆ M s) →
      4 ≤ (Finset.univ.filter fun s : Fin k ↦ 2 ≤ (U ∩ M s).card).card) :
    ∃ (t b : V) (a : Fin k → V) (W : Fin k → SimplexOfDim K 3) (rOf : Fin k → Fin k),
      t ≠ b ∧ Function.Injective a ∧ (∀ i, a i ≠ t) ∧ (∀ i, a i ≠ b) ∧
      (∀ i, (W i).1 = {a i, a (cycNext (by omega) i), t, b}) ∧
      Function.Injective W ∧ (∀ i, (f (W i)).1 = (M (rOf i)).image b') ∧
      (∀ i : Fin k, ∃ (U : Finset (Fin k)) (m : Fin k),
        U.card = 3 ∧ U ⊆ M (rOf i) ∧ (∀ s : Fin k, s ≠ rOf i → ¬ U ⊆ M s) ∧
        m ≠ i ∧ m ≠ cycNext (by omega) i ∧
        ({a i, a (cycNext (by omega) i), a m} : Finset V) ∈
          PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {t} ∧
        ∀ s : Fin k, 2 ≤ (U ∩ M s).card →
          s ∈ ({rOf i, rOf (cycNext (by omega) i), rOf (cycPrev (by omega) i),
            rOf m, rOf (cycPrev (by omega) m)} : Finset (Fin k))) := by
  have hk0 : 0 < k := by omega
  obtain ⟨t, b, a, W, htb, _, ha_inj, ha_ne_t, ha_ne_b, hW_eq, hHW, _⟩ :=
    exists_wheel_of_realizesModel_threeCW hK hk H hH_cw
  have hW_inj : Function.Injective W := wheel_facets_injective hk ha_inj ha_ne_t ha_ne_b hW_eq
  have hHW_match : ∀ j : Fin k, ∃ s : Fin k, H j = W s :=
    exists_match_of_surj_eq_card H W id hW_inj (fun i ↦ let ⟨j, hj⟩ := hHW i; ⟨j, hj⟩)
  have hT_ex : ∀ r : Fin k, ∃ s : Fin k, (f (W s)).1 = (M r).image b' := fun r ↦
    let ⟨j, hj⟩ := hG_M r; let ⟨s, hs⟩ := hHW_match j
    ⟨s, (congrArg (fun X : SimplexOfDim K 3 ↦ (f X).1) hs.symm).trans hj⟩
  have hT_match := exists_match_of_surj_eq_card (fun s ↦ (f (W s)).1) (fun r ↦ (M r).image b') id
    (fun _ _ h ↦ hM_inj (Finset.image_injective hb'_inj h)) hT_ex
  let rOf : Fin k → Fin k := fun i ↦ (hT_match i).choose
  have hrOf_spec : ∀ i : Fin k, (f (W i)).1 = (M (rOf i)).image b' :=
    fun i ↦ (hT_match i).choose_spec
  let nx : Fin k → Fin k := cycNext hk0; let pv : Fin k → Fin k := cycPrev hk0
  have hnx_inj : Function.Injective nx := fun x y h ↦
    (cycPrev_cycNext hk0 x).symm.trans ((congrArg pv h).trans (cycPrev_cycNext hk0 y))
  refine ⟨t, b, a, W, rOf, htb, ha_inj, ha_ne_t, ha_ne_b, hW_eq, hW_inj, hrOf_spec, fun i ↦ ?_⟩
  have htri_sub : ({a i, a (nx i), t} : Finset V) ⊆ (W i).1 := fun z hz ↦ by
    rw [hW_eq i]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have htri_card : ({a i, a (nx i), t} : Finset V).card = 3 :=
    card_triple_of_ne (ha_inj.ne (cycNext_ne_self hk i).symm) (ha_ne_t i) (ha_ne_t _)
  obtain ⟨J, ⟨hJ_ne, hJ_sub⟩, _⟩ := exists_other_facet_of_triangle hK (W i) htri_sub htri_card
  have hb_not_J : b ∉ J.1 := fun hbJ ↦ hJ_ne (Subtype.ext (Finset.eq_of_subset_of_card_le
    (fun z hz ↦ by
      rw [hW_eq i] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [hJ_sub (by simp), hJ_sub (by simp [nx]), hJ_sub (by simp), hbJ])
    (by rw [(W i).2.2, J.2.2])).symm)
  obtain ⟨α, hα⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset hJ_sub, J.2.2, htri_card] : (J.1 \ {a i, a (nx i), t}).card = 1)
  obtain ⟨_, hα_not⟩ := Finset.mem_sdiff.mp (hα.symm ▸ Finset.mem_singleton_self α)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα_not
  have hJ_eq : J.1 = {a i, a (nx i), t, α} := by
    rw [← Finset.sdiff_union_of_subset hJ_sub, hα]; ext z; simp; tauto
  let U : Finset (Fin k) := (M (rOf i)).filter fun q : Fin k ↦ b' q ∈ (f J).1
  have hUsub_r : U ⊆ M (rOf i) := Finset.filter_subset _ _
  have hU3 : U.card = 3 := by
    rw [← Finset.card_image_of_injective _ hb'_inj, filter_mem_image_eq_inter,
      ← hrOf_spec i, ← (isIntersectionPreserving_iff.mp hf).2 J (W i),
      show J.1 ∩ (W i).1 = {a i, a (nx i), t} from Finset.eq_of_subset_of_card_le
        (fun z hz ↦ by
          obtain ⟨hzJ, hzW⟩ := Finset.mem_inter.mp hz; rw [hW_eq i] at hzW
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzW ⊢
          rcases hzW with rfl | rfl | rfl | rfl
          exacts [by simp, by simp [nx], by simp, absurd hzJ hb_not_J])
        (Finset.card_le_card (Finset.subset_inter hJ_sub htri_sub)), htri_card]
  have hU_in_fJ : U.image b' ⊆ (f J).1 := fun _ hx ↦
    let ⟨_, hq, h⟩ := Finset.mem_image.mp hx; h ▸ (Finset.mem_filter.mp hq).2
  have hnone_U : ∀ s : Fin k, s ≠ rOf i → ¬ U ⊆ M s := fun s hs_ne hUs ↦ by
    obtain ⟨s', hs'⟩ := hT_ex s
    have hsr := hM_inj (Finset.image_injective hb'_inj (hs'.symm.trans (hrOf_spec s')))
    subst hsr; exact not_subset_of_three_inter_facet hK' hf hk hW_eq hW_inj hb'_inj hrOf_spec
      hb_not_J hU3 hU_in_fJ (fun h ↦ hs_ne (congrArg rOf h)) hUsub_r hUs
  have hJ_ge2_of_U : ∀ s : Fin k, 2 ≤ (U ∩ M s).card →
      ∃ s' : Fin k, rOf s' = s ∧ 2 ≤ (J.1 ∩ (W s').1).card := fun s hs ↦ by
    obtain ⟨s', hs'⟩ := hT_ex s
    refine ⟨s', hM_inj (Finset.image_injective hb'_inj (by rw [← hrOf_spec s', hs'])), ?_⟩
    have hsub_img : (U ∩ M s).image b' ⊆ (f J).1 ∩ (f (W s')).1 := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hqU, hqs⟩ := Finset.mem_inter.mp hq
      exact Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hqU).2, hs' ▸ Finset.mem_image_of_mem b' hqs⟩
    rw [← Finset.card_image_of_injective _ hb'_inj] at hs
    exact (hs.trans (Finset.card_le_card hsub_img)).trans_eq
      ((isIntersectionPreserving_iff.mp hf).2 J (W s')).symm
  have hhit : ∀ s' : Fin k, 2 ≤ (J.1 ∩ (W s').1).card →
      ∃ z ∈ ({a i, a (nx i), α} : Finset V), z ∈ ({a s', a (nx s')} : Finset V) := fun s' hs' ↦ by
    by_contra hnone; push Not at hnone
    have hc : (J.1 ∩ (W s').1).card ≤ ({t} : Finset V).card := Finset.card_le_card fun z hz ↦ by
      obtain ⟨hzJ, hzW⟩ := Finset.mem_inter.mp hz
      have hzJ₀ := hzJ; rw [hJ_eq] at hzJ; rw [hW_eq s'] at hzW
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzJ hzW ⊢
      rcases hzJ with h1 | h1 | h1 | h1 <;> rcases hzW with h2 | h2 | h2 | h2
      all_goals first | exact h1 | exact h2 | exact absurd (by rw [← h2]; exact hzJ₀) hb_not_J |
        exact False.elim (hnone z (by simp [h1]) (by simp [h2, nx]))
    rw [Finset.card_singleton] at hc; omega
  have hcase : ∀ s' : Fin k, 2 ≤ (J.1 ∩ (W s').1).card →
      s' ∈ ({i, nx i, pv i} : Finset (Fin k)) ∨ α = a s' ∨ α = a (nx s') := fun s' hs' ↦ by
    obtain ⟨z, hz1, hz2⟩ := hhit s' hs'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2 ⊢
    rcases hz1 with rfl | rfl | rfl
    · rcases hz2 with h | h
      exacts [Or.inl (Or.inl (ha_inj h).symm), Or.inl (Or.inr (Or.inr
        ((cycPrev_cycNext hk0 s').symm.trans (congrArg pv (ha_inj h).symm))))]
    · rcases hz2 with h | h
      exacts [Or.inl (Or.inr (Or.inl (ha_inj h).symm)), Or.inl (Or.inl (hnx_inj (ha_inj h).symm))]
    · exact Or.inr hz2
  obtain ⟨m, rfl⟩ : ∃ m : Fin k, α = a m := by
    by_contra hnot_a; push Not at hnot_a
    have hc4 := (hcount4 (rOf i) U hU3 hUsub_r hnone_U).trans (Finset.card_le_card (fun s hs ↦ by
      obtain ⟨s', rfl, hs'⟩ := hJ_ge2_of_U s (Finset.mem_filter.mp hs).2
      rcases hcase s' hs' with hm | h | h
      exacts [Finset.mem_image_of_mem rOf hm, absurd h (hnot_a _), absurd h (hnot_a _)] :
      (Finset.univ.filter fun s : Fin k ↦ 2 ≤ (U ∩ M s).card) ⊆
        ({i, nx i, pv i} : Finset (Fin k)).image rOf))
    have hc3 : (({i, nx i, pv i} : Finset (Fin k)).image rOf).card ≤ 3 :=
      Finset.card_image_le.trans
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
    omega
  refine ⟨U, m, hU3, hUsub_r, hnone_U, fun h ↦ hα_not.1 (congrArg a h),
    fun h ↦ hα_not.2.1 (congrArg a h),
    insert_mem_link_singleton J (Finset.insert_nonempty _ _) (by simp [(ha_ne_t _).symm])
      (fun z hz ↦ by
        rw [hJ_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto),
    fun s hs ↦ ?_⟩
  obtain ⟨s', rfl, hs'⟩ := hJ_ge2_of_U s hs
  rcases hcase s' hs' with hm | h | h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl <;> simp [nx, pv]
  · have := ha_inj h; subst this; simp
  · have hm_eq : pv m = s' := (congrArg pv (ha_inj h).symm).symm.trans (cycPrev_cycNext hk0 s')
    simp [← hm_eq, pv]

private lemma false_of_wheel_plus_chords {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} (hK : IsThreeManifoldTriangulation K)
    {k n : ℕ} (hk : 3 ≤ k) {t b : V} {a : Fin k → V} {W : Fin k → SimplexOfDim K 3}
    (htb : t ≠ b) (ha_inj : Function.Injective a) (ha_ne_t : ∀ i, a i ≠ t) (ha_ne_b : ∀ i, a i ≠ b)
    (hW_eq : ∀ i, (W i).1 = {a i, a (cycNext (by omega) i), t, b})
    (ch : Fin n → Fin k × Fin k × Fin k)
    (hch_L : ∀ r : Fin n, ({a (ch r).1, a (ch r).2.1, a (ch r).2.2} : Finset V) ∈
      PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {t})
    {mask : ℕ}
    (hmask : ∀ {u v : Fin k}, maskHasEdge k mask u v = true →
      (∃ i : Fin k, (u = i ∧ v = cycNext (by omega) i) ∨ (u = cycNext (by omega) i ∧ v = i)) ∨
      ∃ r : Fin n, u ∈ ({(ch r).1, (ch r).2.1, (ch r).2.2} : Finset (Fin k)) ∧
        v ∈ ({(ch r).1, (ch r).2.1, (ch r).2.2} : Finset (Fin k)))
    (hbool : (hasK5MaskBool k mask || hasK33SubdivMaskBool k mask) = true) : False := by
  have hk0 : 0 < k := by omega
  let tris : Finset (Finset (Fin (k + 1))) :=
    (Finset.univ.image fun i : Fin k ↦ {Fin.last k, i.castSucc, (cycNext hk0 i).castSucc}) ∪
    (Finset.univ.image fun r : Fin n ↦
      {(ch r).1.castSucc, (ch r).2.1.castSucc, (ch r).2.2.castSucc})
  refine false_of_wheel_mask_nonplanar hK hk htb ha_inj ha_ne_t ha_ne_b hW_eq tris ?_
    (fun u ↦ ⟨{Fin.last k, u.castSucc, (cycNext hk0 u).castSucc},
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)),
      by simp, by simp⟩)
    (fun {u v} h ↦ ?_) hbool
  · intro T hT
    simp only [tris, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hT
    rcases hT with ⟨i, rfl⟩ | ⟨r, rfl⟩
    · convert wheel_tri_in_link hk htb ha_ne_t hW_eq i using 1
      ext z; simp [Fin.last, Fin.castSucc, cycNext, Nat.mod_lt _ hk0]
    · convert hch_L r using 1; ext z; simp [Fin.castSucc]
  · rcases hmask h with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨r, hu, hv⟩
    · exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)),
        by simp, by simp⟩
    · exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)),
        by simp, by simp⟩
    · refine ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)), ?_, ?_⟩
      all_goals simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢; tauto

private lemma fin6_not_eq_s3 (k : Fin 6) :
    let nx := cycNext (by decide : 0 < 6)
    let s3 := nx (nx (nx k))
    ∀ x ∈ ({k, nx k, nx (nx k)} : Finset (Fin 6)), x ≠ s3 ∧ x ≠ nx s3 := by
  revert k; decide

/-- **Lemma 4.3 (model form, using Corollary 4.5)**: If
$f : \Delta_3 \to \Delta'_3$ is intersection-preserving between closed $3$-manifold triangulations
and $\{H_0, \dots, H_5\}$ realizes $3CW_6$, then $\{f(H_0), \dots, f(H_5)\}$ cannot realize
$CS_6$. -/
theorem not_realizesModel_CS6_of_realizesModel_threeCW
    {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    (hK : IsThreeManifoldTriangulation K) (hK' : IsThreeManifoldTriangulation K')
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : IsIntersectionPreserving K K' f)
    (H : Fin 6 → SimplexOfDim K 3)
    (hH_cw : ∃ b : Fin 8 → V, Function.Injective b ∧
      ∀ i : Fin 6, ∃ j : Fin 6, (H j).1 = (facets3CW 6 i).image b)
    (hG_cs6 : ∃ b' : Fin 6 → V', Function.Injective b' ∧
      ∀ i : Fin 6, ∃ j : Fin 6, (f (H j)).1 = (facetsCS6 i).image b') :
    False := by
  obtain ⟨b', hb'_inj, hT_ex_H⟩ := hG_cs6
  obtain ⟨t, b, a, W, rOf, htb, ha_inj, ha_ne_t, ha_ne_b, hW_eq, hW_inj, hrOf_spec, hchord⟩ :=
    exists_link_chord_of_model hK hK' hf (by decide) H hH_cw (by decide) hb'_inj hT_ex_H
      (fun r U hU3 hUsub _ ↦ cs6_nonfacet_inter_ge_two_count r U hU3 hUsub)
  let nx : Fin 6 → Fin 6 := cycNext (by decide); let pv : Fin 6 → Fin 6 := cycPrev (by decide)
  let L := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {t}
  have hno_ear : ∀ k : Fin 6, ({a k, a (nx k), a (nx (nx k))} : Finset V) ∉ L := fun k hk_ear ↦ by
    obtain ⟨_, _, hins_t⟩ := mem_link_nonempty.mp hk_ear; rw [Finset.union_singleton] at hins_t
    have h02 : a k ≠ a (nx (nx k)) := fun h ↦ by
      have := congrArg Fin.val (ha_inj h); simp [nx, cycNext_val] at this; omega
    let Ek : SimplexOfDim K 3 := ⟨{a k, a (nx k), a (nx (nx k)), t},
      by rw [← mem_toPreAbstractSimplicialComplex]; convert hins_t using 1; ext z; simp; tauto,
      by rw [Finset.card_insert_of_notMem (by
               simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
               exact ⟨ha_inj.ne (cycNext_ne_self (by decide) k).symm, h02, ha_ne_t k⟩),
             Finset.card_insert_of_notMem (by
               simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
               exact ⟨ha_inj.ne (cycNext_ne_self (by decide) (nx k)).symm, ha_ne_t (nx k)⟩),
             Finset.card_pair (ha_ne_t _)]⟩
    let Q : Finset (Fin 6) := Finset.univ.filter fun q : Fin 6 ↦ b' q ∈ (f Ek).1
    have hQ_inter : ∀ s : Fin 6, (Q ∩ facetsCS6 (rOf s)).card = (Ek.1 ∩ (W s).1).card := fun s ↦ by
      rw [← Finset.card_image_of_injective _ hb'_inj,
        (isIntersectionPreserving_iff.mp hf).2 Ek (W s),
        hrOf_spec s, ← filter_mem_image_eq_inter]
      congr 2; ext q
      simp only [Q, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    have hQ_in : Q.image b' ⊆ (f Ek).1 := fun _ hx ↦
      let ⟨_, hq, h⟩ := Finset.mem_image.mp hx; h ▸ (Finset.mem_filter.mp hq).2
    have hQ_ge3 : ∀ j : Fin 6, ({a j, a (nx j), t} : Finset V) ⊆ Ek.1 →
        3 ≤ (Q ∩ facetsCS6 (rOf j)).card := fun j hsub ↦ by
      have htri3 : ({a j, a (nx j), t} : Finset V).card = 3 :=
        card_triple_of_ne (ha_inj.ne (cycNext_ne_self (by decide) j).symm)
          (ha_ne_t j) (ha_ne_t (nx j))
      rw [hQ_inter j]
      calc (3 : ℕ) = ({a j, a (nx j), t} : Finset V).card := htri3.symm
        _ ≤ (Ek.1 ∩ (W j).1).card := Finset.card_le_card fun z hz ↦ Finset.mem_inter.mpr
          ⟨hsub hz, by
            rw [hW_eq j]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
    have hQ3 : Q.card = 3 := by
      have hle4 : Q.card ≤ 4 := (Finset.card_image_of_injective _ hb'_inj).symm.trans_le
        ((Finset.card_le_card hQ_in).trans (by rw [(f Ek).2.2]))
      have hge3 : 3 ≤ Q.card := (hQ_ge3 k (by simp [Ek])).trans
        (Finset.card_le_card Finset.inter_subset_left)
      by_contra hne3; let s3 := nx (nx (nx k))
      have hne_s3 : ∀ x ∈ ({k, nx k, nx (nx k)} : Finset (Fin 6)),
          x ≠ s3 ∧ x ≠ nx s3 := fin6_not_eq_s3 k
      have h1 := Finset.card_union_add_card_inter Q (facetsCS6 (rOf s3))
      have h2 : (Q ∪ facetsCS6 (rOf s3)).card ≤ 6 := (Finset.card_le_univ _).trans (by simp)
      have h3 : (facetsCS6 (rOf s3)).card = 4 := by generalize rOf s3 = r; revert r; decide
      have h4 : 2 ≤ (Ek.1 ∩ (W s3).1).card := by rw [← hQ_inter s3]; omega
      have hc1 : (Ek.1 ∩ (W s3).1).card ≤ ({t} : Finset V).card := Finset.card_le_card fun z hz ↦ by
        obtain ⟨hzE, hzW⟩ := Finset.mem_inter.mp hz; rw [hW_eq s3] at hzW
        simp only [Ek, Finset.mem_insert, Finset.mem_singleton] at hzE hzW ⊢
        rcases hzE with hE | hE | hE | rfl
        · have hne := hne_s3 k (by simp)
          rcases hzW with hW | hW | hW | hW
          exacts [absurd (ha_inj (hE.symm.trans hW)) hne.1,
            absurd (ha_inj (hE.symm.trans hW)) hne.2,
            absurd (hE.symm.trans hW) (ha_ne_t _),
            absurd (hE.symm.trans hW) (ha_ne_b _)]
        · have hne := hne_s3 (nx k) (by simp)
          rcases hzW with hW | hW | hW | hW
          exacts [absurd (ha_inj (hE.symm.trans hW)) hne.1,
            absurd (ha_inj (hE.symm.trans hW)) hne.2,
            absurd (hE.symm.trans hW) (ha_ne_t _),
            absurd (hE.symm.trans hW) (ha_ne_b _)]
        · have hne := hne_s3 (nx (nx k)) (by simp)
          rcases hzW with hW | hW | hW | hW
          exacts [absurd (ha_inj (hE.symm.trans hW)) hne.1,
            absurd (ha_inj (hE.symm.trans hW)) hne.2,
            absurd (hE.symm.trans hW) (ha_ne_t _),
            absurd (hE.symm.trans hW) (ha_ne_b _)]
        · rfl
      rw [Finset.card_singleton] at hc1; omega
    have hQ_sub : ∀ j : Fin 6, 3 ≤ (Q ∩ facetsCS6 (rOf j)).card → Q ⊆ facetsCS6 (rOf j) :=
      fun j hj ↦
        (Finset.eq_of_subset_of_card_le (s := Q ∩ facetsCS6 (rOf j)) (t := Q)
          Finset.inter_subset_left (by omega)) ▸ Finset.inter_subset_right
    exact not_subset_of_three_inter_facet hK' hf (by decide) hW_eq hW_inj hb'_inj hrOf_spec
      (by simp only [Ek, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(ha_ne_b k).symm, (ha_ne_b (nx k)).symm, (ha_ne_b (nx (nx k))).symm, htb.symm⟩)
      hQ3 hQ_in (cycNext_ne_self (by decide) k)
      (hQ_sub k (hQ_ge3 k (by simp [Ek]))) (hQ_sub (nx k) (hQ_ge3 (nx k) (by simp [Ek])))
  let tgt : Fin 6 → Bool → Fin 6 := fun i b ↦ ⟨(i.1 + if b then 3 else 4) % 6, by omega⟩
  have hmod6 : ∀ (i m : Fin 6), m.1 ≠ i.1 → m.1 ≠ (i.1 + 1) % 6 →
      m.1 ≠ (i.1 + 2) % 6 → m.1 ≠ (i.1 + 5) % 6 → ∃ b : Bool, tgt i b = m := by decide
  have hex_c : ∀ i : Fin 6, ∃ b : Bool, ({a i, a (nx i), a (tgt i b)} : Finset V) ∈ L := fun i ↦ by
    obtain ⟨_, m, _, _, _, hmi, hmni, htri, _⟩ := hchord i
    have hne2 : m.1 ≠ (i.1 + 2) % 6 := fun h2 ↦ hno_ear i (by
      have hm_eq : nx (nx i) = m := Fin.ext (by simp [nx, cycNext_val, h2])
      rw [hm_eq]; exact htri)
    have hne5 : m.1 ≠ (i.1 + 5) % 6 := fun h5 ↦ hno_ear (pv i) (by
      have hp1 : nx (pv i) = i := cycNext_cycPrev (by decide) i
      rw [congrArg nx hp1, hp1, show pv i = m from Fin.ext (by simp [pv, cycPrev_val, h5])]
      convert htri using 1; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    obtain ⟨b, rfl⟩ := hmod6 i m (Fin.val_ne_of_ne hmi)
      (fun h ↦ hmni (Fin.ext (h.trans (cycNext_val _ i).symm))) hne2 hne5
    exact ⟨b, htri⟩
  let c : Fin 6 → Bool := fun i ↦ (hex_c i).choose
  refine false_of_wheel_plus_chords hK (by decide) htb ha_inj ha_ne_t ha_ne_b hW_eq
    (fun r : Fin 6 ↦ (r, nx r, tgt r (c r))) (fun r ↦ (hex_c r).choose_spec)
    (fun {u v} h ↦ Or.inr ?_) (cs6_model_nonplanar_bool (c 0) (c 1) (c 2) (c 3) (c 4) (c 5))
  have htri_k : ∀ k : Fin 6,
      (triBit 6 k.1 ((k.1 + 1) % 6)
        (if c k then (k.1 + 3) % 6 else (k.1 + 4) % 6)).testBit (u.1 * 6 + v.1) = true →
      ∃ r : Fin 6, u ∈ ({r, nx r, tgt r (c r)} : Finset (Fin 6)) ∧
        v ∈ ({r, nx r, tgt r (c r)} : Finset (Fin 6)) := fun k ht ↦ by
    obtain ⟨hu, hv⟩ := testBit_triBit k.isLt (Nat.mod_lt _ (by omega))
      (by split_ifs <;> exact Nat.mod_lt _ (by omega)) ht
    have hnk : (⟨(k.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = nx k :=
      Fin.ext (cycNext_val _ k).symm
    have hmk : (⟨if c k then (k.1 + 3) % 6 else (k.1 + 4) % 6,
        by split_ifs <;> exact Nat.mod_lt _ (by omega)⟩ : Fin 6) = tgt k (c k) :=
      Fin.ext (by dsimp [tgt]; split_ifs <;> rfl)
    exact ⟨k, by simpa [hnk, hmk] using hu, by simpa [hnk, hmk] using hv⟩
  simp only [maskHasEdge, cs6Mask, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with ((((h0 | h1) | h2) | h3) | h4) | h5
  exacts [htri_k 0 h0, htri_k 1 h1, htri_k 2 h2, htri_k 3 h3, htri_k 4 h4, htri_k 5 h5]

/-- **Lemma 4.3 (`not_spans_CS6_of_isIntersectionPreserving`)**: If $f : \Delta_3 \to \Delta'_3$
is an intersection-preserving map between closed $3$-manifold triangulations and
$\{H_0, \dots, H_5\}$ spans $3CW_6$, then $\{f(H_0), \dots, f(H_5)\}$ cannot span $CS_6$. -/
theorem not_spans_CS6_of_isIntersectionPreserving
    {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    (hK : IsThreeManifoldTriangulation K) (hK' : IsThreeManifoldTriangulation K')
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : IsIntersectionPreserving K K' f)
    (H : Fin 6 → SimplexOfDim K 3)
    (hH_cw : SpansShell (fun i ↦ (H i).1) (facets3CW 6)) :
    ¬ SpansShell (fun i ↦ (f (H i)).1) facetsCS6 := fun hG_cs6 ↦
  not_realizesModel_CS6_of_realizesModel_threeCW hK hK' hf H
    (exists_model_facets_of_spansShell (fun i ↦ (H i).1) (facets3CW 6)
      (fun i ↦ (H i).2.2) (card_facets3CW_eq_four (by decide))
      (facets3CW_covers (by decide)) hH_cw)
    (exists_model_facets_of_spansShell (fun j ↦ (f (H j)).1) facetsCS6
      (fun j ↦ (f (H j)).2.2) (fun r ↦ by revert r; decide) (by decide) hG_cs6)

/-- **Lemma 4.6 (model form, using Corollary 4.8)**: If
$f : \Delta_3 \to \Delta'_3$ is intersection-preserving between closed $3$-manifold triangulations
and $\{H_0, \dots, H_7\}$ realizes $3CW_8$, then $\{f(H_0), \dots, f(H_7)\}$ cannot realize
$CF_8$. -/
theorem not_realizesModel_CF8_of_realizesModel_threeCW
    {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    (hK : IsThreeManifoldTriangulation K) (hK' : IsThreeManifoldTriangulation K')
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : IsIntersectionPreserving K K' f)
    (H : Fin 8 → SimplexOfDim K 3)
    (hH_cw : ∃ b : Fin 10 → V, Function.Injective b ∧
      ∀ i : Fin 8, ∃ j : Fin 8, (H j).1 = (facets3CW 8 i).image b)
    (hG_cf8 : ∃ b' : Fin 8 → V', Function.Injective b' ∧
      ∀ i : Fin 8, ∃ j : Fin 8, (f (H j)).1 = (facetsCF8 i).image b') :
    False := by
  obtain ⟨b', hb'_inj, hT_ex_H⟩ := hG_cf8
  obtain ⟨t, b, a, W, rOf, htb, ha_inj, ha_ne_t, ha_ne_b, hW_eq, _, _, hchord⟩ :=
    exists_link_chord_of_model hK hK' hf (by decide) H hH_cw (by decide) hb'_inj hT_ex_H
      (fun r U hU3 hUsub hnone ↦
        le_trans (by decide : 4 ≤ 5) (cf8_nonfacet_inter_ge_five r U hU3 hUsub hnone))
  let nx : Fin 8 → Fin 8 := cycNext (by decide); let pv : Fin 8 → Fin 8 := cycPrev (by decide)
  let L := PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {t}
  let tgt : Fin 6 → Fin 4 → Fin 8 := fun i d ↦ ⟨(i.1 + 3 + d.1) % 8, by omega⟩
  have hmod8 : ∀ (i : Fin 6) (m : Fin 8), m.1 ≠ i.1 → m.1 ≠ (i.1 + 1) % 8 →
      m.1 ≠ (i.1 + 2) % 8 → m.1 ≠ (i.1 + 7) % 8 → ∃ d : Fin 4, tgt i d = m := by decide
  have hex_c : ∀ i : Fin 6, ∃ d : Fin 4,
      ({a ⟨i.1, by omega⟩, a ⟨i.1 + 1, by omega⟩, a (tgt i d)} : Finset V) ∈ L := fun i ↦ by
    let i8 : Fin 8 := ⟨i.1, by omega⟩
    obtain ⟨U, m, hU3, hUsub, hnone, hmi, hmni, htri, hsub5⟩ := hchord i8
    have hle5 : 5 ≤ ({rOf i8, rOf (nx i8), rOf (pv i8), rOf m, rOf (pv m)} : Finset (Fin 8)).card :=
      (cf8_nonfacet_inter_ge_five (rOf i8) U hU3 hUsub hnone).trans
        (Finset.card_le_card fun s hs ↦ hsub5 s (Finset.mem_filter.mp hs).2)
    have hc4 : rOf (pv m) = rOf (nx i8) ∨ rOf m = rOf (pv i8) → False := fun hor ↦ by
      have hcard_le4 : ∀ a b c d : Fin 8, ({a, b, c, d} : Finset (Fin 8)).card ≤ 4 := fun a b c d ↦
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
      have hle4 :
          ({rOf i8, rOf (nx i8), rOf (pv i8), rOf m, rOf (pv m)} : Finset (Fin 8)).card ≤ 4 := by
        rcases hor with h1 | h2
        · refine (Finset.card_le_card
            (t := ({rOf i8, rOf (nx i8), rOf (pv i8), rOf m} : Finset (Fin 8)))
            fun z hz ↦ ?_).trans (hcard_le4 _ _ _ _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl | rfl | rfl | rfl
          exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
            Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inl h1)]
        · refine (Finset.card_le_card
            (t := ({rOf i8, rOf (nx i8), rOf (pv i8), rOf (pv m)} : Finset (Fin 8)))
            fun z hz ↦ ?_).trans (hcard_le4 _ _ _ _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl | rfl | rfl | rfl
          exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
            Or.inr (Or.inr (Or.inl h2)), Or.inr (Or.inr (Or.inr rfl))]
      omega
    have hi6 := i.isLt
    have hne2 : m.1 ≠ (i.1 + 2) % 8 := fun h2 ↦ by
      rw [Nat.mod_eq_of_lt (by omega : i.1 + 2 < 8)] at h2
      exact hc4 (Or.inl (congrArg rOf (Fin.ext (by
        simp [pv, nx, cycPrev_val, cycNext_val, i8, h2]; omega))))
    have hne7 : m.1 ≠ (i.1 + 7) % 8 := fun h7 ↦ hc4 (Or.inr (congrArg rOf (Fin.ext (by
      have hpv2 : (pv i8).1 = (i.1 + 7) % 8 := cycPrev_val _ i8
      rw [hpv2, h7]))))
    obtain ⟨d, rfl⟩ := hmod8 i m (Fin.val_ne_of_ne hmi)
      (fun h ↦ hmni (Fin.ext (h.trans (cycNext_val _ i8).symm))) hne2 hne7
    exact ⟨d, by rw [show (⟨i.1 + 1, by omega⟩ : Fin 8) = nx i8 from
      Fin.ext (by simp [i8, nx, cycNext_val]; omega)]; exact htri⟩
  let c : Fin 6 → Fin 4 := fun i ↦ (hex_c i).choose
  have h4 : ∀ x : Fin 4, x ∈ ([0, 1, 2, 3] : List (Fin 4)) := fun x ↦ by fin_cases x <;> simp
  have h0 : cf8CheckC0 (c 0) = true := by
    match c 0 with
    | 0 => exact cf8CheckC0_0
    | 1 => exact cf8CheckC0_1
    | 2 => exact cf8CheckC0_2
    | 3 => exact cf8CheckC0_3
  simp only [cf8CheckC0, List.all_eq_true] at h0
  refine false_of_wheel_plus_chords hK (by decide) htb ha_inj ha_ne_t ha_ne_b hW_eq
    (fun r : Fin 6 ↦ (⟨r.1, by omega⟩, ⟨r.1 + 1, by omega⟩, tgt r (c r)))
    (fun r ↦ (hex_c r).choose_spec) (fun {u v} h ↦ ?_)
    (h0 (c 1) (h4 (c 1)) (c 2) (h4 (c 2)) (c 3) (h4 (c 3)) (c 4) (h4 (c 4)) (c 5) (h4 (c 5)))
  have hwheel : ∀ i : Fin 8,
      (edgeBit 8 i.1 ((i.1 + 1) % 8)).testBit (u.1 * 8 + v.1) = true →
      ∃ j : Fin 8, (u = j ∧ v = nx j) ∨ (u = nx j ∧ v = j) := fun i hw ↦ by
    have hni : (⟨(i.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = nx i :=
      Fin.ext (cycNext_val _ i).symm
    rcases testBit_edgeBit u.isLt v.isLt i.isLt (Nat.mod_lt _ (by omega)) hw with
      ⟨e1, e2⟩ | ⟨e1, e2⟩
    exacts [⟨i, Or.inl ⟨Fin.ext e1, hni ▸ Fin.ext e2⟩⟩,
      ⟨i, Or.inr ⟨hni ▸ Fin.ext e1, Fin.ext e2⟩⟩]
  have htri_k : ∀ k : Fin 6,
      (triBit 8 k.1 (k.1 + 1) ((k.1 + 3 + (c k).1) % 8)).testBit (u.1 * 8 + v.1) = true →
      ∃ r : Fin 6, u ∈ ({⟨r.1, by omega⟩, ⟨r.1 + 1, by omega⟩, tgt r (c r)} : Finset (Fin 8)) ∧
        v ∈ ({⟨r.1, by omega⟩, ⟨r.1 + 1, by omega⟩, tgt r (c r)} : Finset (Fin 8)) := fun k ht ↦
    ⟨k, testBit_triBit (by have := k.isLt; omega) (by have := k.isLt; omega)
      (Nat.mod_lt _ (by omega)) ht⟩
  simp only [maskHasEdge, cf8Mask, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with ((((((((((((hw | hw) | hw) | hw) | hw) | hw) | hw) | hw) |
    hc) | hc) | hc) | hc) | hc) | hc
  · exact Or.inl (hwheel 0 hw)
  · exact Or.inl (hwheel 1 hw)
  · exact Or.inl (hwheel 2 hw)
  · exact Or.inl (hwheel 3 hw)
  · exact Or.inl (hwheel 4 hw)
  · exact Or.inl (hwheel 5 hw)
  · exact Or.inl (hwheel 6 hw)
  · exact Or.inl (hwheel 7 hw)
  · exact Or.inr (htri_k 0 hc)
  · exact Or.inr (htri_k 1 hc)
  · exact Or.inr (htri_k 2 hc)
  · exact Or.inr (htri_k 3 hc)
  · exact Or.inr (htri_k 4 hc)
  · exact Or.inr (htri_k 5 hc)

/-- **Lemma 4.6 (`not_spans_CF8_of_isIntersectionPreserving`)**: If $f : \Delta_3 \to \Delta'_3$
is an intersection-preserving map between closed $3$-manifold triangulations and
$\{H_0, \dots, H_7\}$ spans $3CW_8$, then $\{f(H_0), \dots, f(H_7)\}$ cannot span $CF_8$. -/
theorem not_spans_CF8_of_isIntersectionPreserving
    {V V' : Type*} [DecidableEq V] [DecidableEq V']
    {K : AbstractSimplicialComplex V} {K' : AbstractSimplicialComplex V'}
    (hK : IsThreeManifoldTriangulation K) (hK' : IsThreeManifoldTriangulation K')
    {f : SimplexOfDim K 3 → SimplexOfDim K' 3} (hf : IsIntersectionPreserving K K' f)
    (H : Fin 8 → SimplexOfDim K 3)
    (hH_cw : SpansShell (fun i ↦ (H i).1) (facets3CW 8)) :
    ¬ SpansShell (fun i ↦ (f (H i)).1) facetsCF8 := fun hG_cf8 ↦
  not_realizesModel_CF8_of_realizesModel_threeCW hK hK' hf H
    (exists_model_facets_of_spansShell (fun i ↦ (H i).1) (facets3CW 8)
      (fun i ↦ (H i).2.2) (card_facets3CW_eq_four (by decide))
      (facets3CW_covers (by decide)) hH_cw)
    (exists_model_facets_of_spansShell (fun j ↦ (f (H j)).1) facetsCF8
      (fun j ↦ (f (H j)).2.2) (fun r ↦ by revert r; decide) (by decide) hG_cf8)

end ExcludeCS6AndCF8

end Papers.arxiv_2102_13230

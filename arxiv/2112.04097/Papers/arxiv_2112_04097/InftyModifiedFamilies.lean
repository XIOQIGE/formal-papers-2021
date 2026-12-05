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

/-!
# Modified `∞`-Families (`Type 1` and `Type 2`) and Remark 3.2

Formalization of Section 3.2 (including Remark 3.2) of Diego Bravo, Florencia Cubría, Marcelo
Fiori, and Vilmar Trevisan, *Characterization of digraphs with three complementarity eigenvalues*
(`arXiv:2112.04097v2`).

## Main declarations

- `type1Digraph_isLoopless`, `inftyDigraph_lt_type1Digraph`, `type1Digraph_isStronglyConnected`,
  `type1Digraph_outDegree`, `type1Digraph_inDegree`, `type1Digraph_arcCount`,
  `type1Digraph_not_isCycleDigraph`, `type1Digraph_proper_sc_induce_sets`,
  `type1Digraph_proper_sc_induce`, `type1Digraph_complSpectrum`,
  `type1Digraph_ncard_complSpectrum`, `type1Digraph_hasInftySubdigraph`
- `type1DigraphMinusArc`, `type1DigraphMinusArc_iso_thetaDigraph`,
  `type1Digraph_hasThetaSubdigraph`
- `type2Digraph_isLoopless`, `type1Digraph_lt_type2Digraph`, `type2Digraph_isStronglyConnected`,
  `type2Digraph_outDegree`, `type2Digraph_inDegree`, `type2Digraph_arcCount`,
  `type2Digraph_not_isCycleDigraph`, `type2DigraphIsoComm`, `type2Digraph_iso_comm`,
  `type2Digraph_cycleOuter_iso`, `type2Digraph_proper_sc_induce_sets`,
  `type2Digraph_proper_sc_induce`, `type2Digraph_complSpectrum`,
  `type2Digraph_ncard_complSpectrum`, `type2Digraph_hasInftySubdigraph`,
  `type2Digraph_hasThetaSubdigraph`
- `IsInInftyFamily_hasInftySubdigraph`, `IsInInftyFamily_ncard_complSpectrum`,
  `remark_infty_spectralRadius_lt_type1_lt_type2`, `not_isInftyDigraph_and_isType1Digraph`,
  `not_isInftyDigraph_and_isType2Digraph`, `not_isType1Digraph_and_isType2Digraph`

## Source correspondence

- `arxiv_Characterization_of_digraphs_with_three_complementarity_eigenvalues.tex`
  (`arXiv:2112.04097v2`, Section 3.2, including Type 1, Type 2, and Remark 3.2; note that
  `type2Digraph_cycleOuter_iso` and `type2Digraph_proper_sc_induce_sets` formalize the third
  proper induced cycle `\vec{C}_{r+s-2}` obtained by removing vertex `1 = 1'`).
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

private lemma iso_isStronglyConnected_iff {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.IsStronglyConnected ↔ E.IsStronglyConnected := by
  have heq : E = D.mapEquiv φ.toEquiv := by
    ext u v; rw [mapEquiv_adj]; exact φ.symm.map_rel_iff.symm
  rw [heq, isStronglyConnected_mapEquiv_iff]

private lemma not_iso_of_arcCount_ne {r₁ s₁ r₂ s₂ : ℕ} {D₁ : Digraph (Fin (r₁ + s₁ - 1))}
    {D₂ : Digraph (Fin (r₂ + s₂ - 1))} (φ : D₁.Iso D₂)
    (hne : r₁ + s₁ - 1 = r₂ + s₂ - 1 → D₁.arcCount ≠ D₂.arcCount) : False := by
  have hc := Fintype.card_congr φ.toEquiv
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  exact hne hc φ.arcCount_eq.symm

end Helpers

section Type1Digraph

/-- `type1Digraph r s` is loopless whenever `2 ≤ r` and `2 ≤ s`. -/
theorem type1Digraph_isLoopless {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (type1Digraph r s).IsLoopless := by
  intro u hu
  rw [type1Digraph_adj] at hu
  rcases hu with hinf | ⟨_, _, h1, h2⟩
  · exact inftyDigraph_isLoopless hr hs u hinf
  · omega

/-- `inftyDigraph r s` is a strict spanning subdigraph of `type1Digraph r s` (`2 ≤ r`, `2 ≤ s`). -/
theorem inftyDigraph_lt_type1Digraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    inftyDigraph r s < type1Digraph r s := by
  refine lt_of_le_of_ne (fun _ _ h ↦ (type1Digraph_adj _ _ _ _).mpr (Or.inl h)) fun heq ↦ ?_
  let u : Fin (r + s - 1) := ⟨r - 1, by omega⟩
  let v : Fin (r + s - 1) := ⟨r, by omega⟩
  have hadj1 : (type1Digraph r s).Adj u v :=
    (type1Digraph_adj _ _ _ _).mpr (Or.inr ⟨hr, hs, rfl, rfl⟩)
  have hadj0 : (inftyDigraph r s).Adj u v := heq ▸ hadj1
  rw [inftyDigraph_adj] at hadj0
  dsimp [u, v] at hadj0; omega

/-- `type1Digraph r s` is strongly connected whenever `2 ≤ r` and `2 ≤ s`. -/
theorem type1Digraph_isStronglyConnected {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (type1Digraph r s).IsStronglyConnected :=
  (inftyDigraph_isStronglyConnected hr hs).mono (inftyDigraph_lt_type1Digraph hr hs).le

/-- Out-degree profile of `type1Digraph r s` (`2 ≤ r`, `2 ≤ s`): vertices `0` and `r - 1` have
out-degree `2`, and all other vertices have out-degree `1`. -/
theorem type1Digraph_outDegree {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (u : Fin (r + s - 1)) :
    (type1Digraph r s).outDegree u = if u.val = 0 ∨ u.val = r - 1 then 2 else 1 := by
  classical
  by_cases hu_r1 : u.val = r - 1
  · simp only [show u.val = 0 ∨ u.val = r - 1 from Or.inr hu_r1, ↓reduceIte,
      outDegree_eq_card_filter]
    let v₁ : Fin (r + s - 1) := ⟨0, by omega⟩; let v₂ : Fin (r + s - 1) := ⟨r, by omega⟩
    have hvne : v₁ ≠ v₂ := Fin.ne_of_val_ne (by dsimp [v₁, v₂]; omega)
    have hset : (Finset.univ.filter fun v ↦ (type1Digraph r s).Adj u v) = {v₁, v₂} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, type1Digraph_adj, inftyDigraph_adj, Fin.ext_iff]
      dsimp [v₁, v₂]; omega
    rw [hset, Finset.card_pair hvne]
  · have heq : (type1Digraph r s).outDegree u = (inftyDigraph r s).outDegree u := by
      rw [outDegree_eq_card_filter, outDegree_eq_card_filter]; congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, type1Digraph_adj]
      exact ⟨fun h ↦ h.resolve_right (by omega), Or.inl⟩
    rw [heq, inftyDigraph_outDegree hr hs u]; split_ifs <;> omega

/-- In-degree profile of `type1Digraph r s` (`2 ≤ r`, `2 ≤ s`): vertices `0` and `r` have
in-degree `2`, and all other vertices have in-degree `1`. -/
theorem type1Digraph_inDegree {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (u : Fin (r + s - 1)) :
    (type1Digraph r s).inDegree u = if u.val = 0 ∨ u.val = r then 2 else 1 := by
  classical
  by_cases hu_r : u.val = r
  · simp only [show u.val = 0 ∨ u.val = r from Or.inr hu_r, ↓reduceIte, inDegree_eq_card_filter]
    let v₁ : Fin (r + s - 1) := ⟨0, by omega⟩; let v₂ : Fin (r + s - 1) := ⟨r - 1, by omega⟩
    have hvne : v₁ ≠ v₂ := Fin.ne_of_val_ne (by dsimp [v₁, v₂]; omega)
    have hset : (Finset.univ.filter fun v ↦ (type1Digraph r s).Adj v u) = {v₁, v₂} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, type1Digraph_adj, inftyDigraph_adj, Fin.ext_iff]
      dsimp [v₁, v₂]; omega
    rw [hset, Finset.card_pair hvne]
  · have heq : (type1Digraph r s).inDegree u = (inftyDigraph r s).inDegree u := by
      rw [inDegree_eq_card_filter, inDegree_eq_card_filter]; congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, type1Digraph_adj]
      exact ⟨fun h ↦ h.resolve_right (by omega), Or.inl⟩
    rw [heq, inftyDigraph_inDegree hr hs u]; split_ifs <;> omega

/-- Total number of directed arcs in `type1Digraph r s` (`2 ≤ r`, `2 ≤ s`) is `r + s + 1`. -/
theorem type1Digraph_arcCount {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (type1Digraph r s).arcCount = r + s + 1 := by
  classical
  rw [← sum_outDegree_eq_arcCount]
  let u₀ : Fin (r + s - 1) := ⟨0, by omega⟩; let u₁ : Fin (r + s - 1) := ⟨r - 1, by omega⟩
  have hne : u₀ ≠ u₁ := Fin.ne_of_val_ne (by dsimp [u₀, u₁]; omega)
  have hsum : ∑ u : Fin (r + s - 1), (type1Digraph r s).outDegree u =
      ∑ u : Fin (r + s - 1), (1 + if u ∈ ({u₀, u₁} : Finset (Fin (r + s - 1))) then 1 else 0) :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [type1Digraph_outDegree hr hs u]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, u₀, u₁]; split_ifs <;> omega
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
    mul_one, Finset.card_pair hne]; omega

/-- `type1Digraph r s` is not a directed cycle digraph whenever `2 ≤ r` and `2 ≤ s`. -/
theorem type1Digraph_not_isCycleDigraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ¬ (type1Digraph r s).IsCycleDigraph := by
  intro hcyc; have h1 := IsCycleDigraph_outDegree_eq_one hcyc ⟨0, by omega⟩
  rw [type1Digraph_outDegree hr hs ⟨0, by omega⟩] at h1; simp at h1

/-- Exact vertex-set classification of nonempty proper strongly connected induced subdigraphs of
`type1Digraph r s` (`2 ≤ r`, `2 ≤ s`). -/
theorem type1Digraph_proper_sc_induce_sets {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {S : Set (Fin (r + s - 1))} (hSne : S.Nonempty) (hSU : S ≠ Set.univ)
    (hSsc : ((type1Digraph r s).induce S).IsStronglyConnected) :
    Subsingleton S ∨ S = {u | u.val < r} ∨ S = {u | u.val = 0 ∨ r ≤ u.val} := by
  by_cases hextra :
      (⟨r - 1, by omega⟩ : Fin (r + s - 1)) ∈ S ∧ (⟨r, by omega⟩ : Fin (r + s - 1)) ∈ S
  · obtain ⟨hr1S, hrS⟩ := hextra; exfalso
    by_cases h0S : (⟨0, by omega⟩ : Fin (r + s - 1)) ∈ S
    · have hLall : ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k < r),
          (⟨k, by omega⟩ : Fin (r + s - 1)) ∈ S := fun k hk1 hkr ↦ by
        by_contra hkS
        have htrap : ∀ z : S,
            ReflTransGen ((type1Digraph r s).induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ z →
            z.1.val < k ∨ r ≤ z.1.val := fun z hz ↦ by
          induction hz with
          | refl => exact Or.inl hk1
          | @tail p q _ hpq ih =>
            have hpq' := induce_adj.mp hpq; have hqk := val_ne_of_notMem (by omega) hkS q
            rw [type1Digraph_adj, inftyDigraph_adj] at hpq'
            rcases hpq' with (((⟨_, _⟩ | ⟨_, _, _⟩) | (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩)) |
                ⟨_, _, _, _⟩)
            · rcases ih with hlt | hge <;> [left; right] <;> omega
            · left; omega
            · right; omega
            · rcases ih with hlt | hge <;> [omega; (right; omega)]
            · left; omega
            · right; omega
        have h := htrap ⟨⟨r - 1, by omega⟩, hr1S⟩
          (hSsc ⟨⟨0, by omega⟩, h0S⟩ ⟨⟨r - 1, by omega⟩, hr1S⟩)
        have hne_r1 : k ≠ r - 1 := fun heq ↦ hkS (mk_mem_of_val_eq hr1S (by omega) heq.symm)
        dsimp at h; omega
      have hRall : ∀ (k : ℕ) (_ : r ≤ k) (hk : k < r + s - 1),
          (⟨k, hk⟩ : Fin (r + s - 1)) ∈ S := fun k hkr hkl ↦ by
        by_contra hkS
        have hkr_lt : r < k := lt_of_le_of_ne hkr fun heq ↦ hkS (mk_mem_of_val_eq hrS hkl heq)
        have htrap : ∀ z : S,
            ReflTransGen ((type1Digraph r s).induce S).Adj ⟨⟨r, by omega⟩, hrS⟩ z →
            r ≤ z.1.val ∧ z.1.val < k := fun z hz ↦ by
          induction hz with
          | refl => exact ⟨le_rfl, hkr_lt⟩
          | @tail p q _ hpq ih =>
            have hpq' := induce_adj.mp hpq; have hqk := val_ne_of_notMem hkl hkS q
            rw [type1Digraph_adj, inftyDigraph_adj] at hpq'; omega
        have h := htrap ⟨⟨0, by omega⟩, h0S⟩ (hSsc ⟨⟨r, by omega⟩, hrS⟩ ⟨⟨0, by omega⟩, h0S⟩)
        dsimp at h; omega
      apply hSU; ext z; simp only [Set.mem_univ, iff_true]
      by_cases hz0 : z.val = 0
      · exact (Fin.ext hz0 : z = ⟨0, by omega⟩) ▸ h0S
      · by_cases hzr : z.val < r
        · exact mk_mem_of_val_eq (hLall z.val (by omega) hzr) z.isLt rfl
        · exact mk_mem_of_val_eq (hRall z.val (by omega) z.isLt) z.isLt rfl
    · have hmono : ∀ z : S,
          ReflTransGen ((type1Digraph r s).induce S).Adj ⟨⟨r, by omega⟩, hrS⟩ z →
          r ≤ z.1.val := fun z hz ↦ by
        induction hz with
        | refl => exact le_rfl
        | @tail p q _ hpq ih =>
          have hpq' := induce_adj.mp hpq; have hq0 := val_ne_of_notMem (by omega) h0S q
          rw [type1Digraph_adj, inftyDigraph_adj] at hpq'; omega
      have h := hmono ⟨⟨r - 1, by omega⟩, hr1S⟩
        (hSsc ⟨⟨r, by omega⟩, hrS⟩ ⟨⟨r - 1, by omega⟩, hr1S⟩)
      dsimp at h; omega
  · have hind : (type1Digraph r s).induce S = (inftyDigraph r s).induce S := by
      ext a b; simp only [induce_adj, type1Digraph_adj]
      refine ⟨fun h ↦ h.resolve_right fun ⟨_, _, ha, hb⟩ ↦ hextra
        ⟨mk_mem_of_val_eq a.2 (by omega) ha, mk_mem_of_val_eq b.2 (by omega) hb⟩, Or.inl⟩
    rw [hind] at hSsc; exact inftyDigraph_proper_sc_induce_sets hr hs hSne hSU hSsc

/-- Every nonempty proper strongly connected induced subdigraph of `type1Digraph r s`
(`2 ≤ r`, `2 ≤ s`) is a singleton or a directed cycle digraph. -/
theorem type1Digraph_proper_sc_induce {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {S : Set (Fin (r + s - 1))} (hSne : S.Nonempty) (hSU : S ≠ Set.univ)
    (hSsc : ((type1Digraph r s).induce S).IsStronglyConnected) :
    Subsingleton S ∨ ((type1Digraph r s).induce S).IsCycleDigraph := by
  rcases type1Digraph_proper_sc_induce_sets hr hs hSne hSU hSsc with hsub | rfl | rfl
  · exact Or.inl hsub
  · have hind : (type1Digraph r s).induce {u : Fin (r + s - 1) | u.val < r} =
        (inftyDigraph r s).induce {u : Fin (r + s - 1) | u.val < r} := by
      ext a b; simp only [induce_adj, type1Digraph_adj]; have hb : b.1.val < r := b.2
      exact ⟨fun h ↦ h.resolve_right (by omega), Or.inl⟩
    rw [hind]; exact Or.inr (isCycleDigraph_iff.mpr ⟨r, hr, inftyDigraph_cycleL_iso hr hs⟩)
  · have hind : (type1Digraph r s).induce {u : Fin (r + s - 1) | u.val = 0 ∨ r ≤ u.val} =
        (inftyDigraph r s).induce {u : Fin (r + s - 1) | u.val = 0 ∨ r ≤ u.val} := by
      ext a b; simp only [induce_adj, type1Digraph_adj]; have ha : a.1.val = 0 ∨ r ≤ a.1.val := a.2
      exact ⟨fun h ↦ h.resolve_right (by omega), Or.inl⟩
    rw [hind]; exact Or.inr (isCycleDigraph_iff.mpr ⟨s, hs, inftyDigraph_cycleR_iso hr hs⟩)

/-- The complementarity spectrum of `type1Digraph r s` (`2 ≤ r`, `2 ≤ s`) has cardinality `3`. -/
theorem type1Digraph_ncard_complSpectrum {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (type1Digraph r s).complSpectrum.ncard = 3 := by
  have _ : Nontrivial (Fin (r + s - 1)) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h⟩⟩
  exact (thm_three_complEigenvalues_iff (type1Digraph_isLoopless hr hs)
    (type1Digraph_isStronglyConnected hr hs)
    (type1Digraph_not_isCycleDigraph hr hs)).mpr
      fun _ hSne hSU hSsc ↦ type1Digraph_proper_sc_induce hr hs hSne hSU hSsc

/-- The complementarity spectrum of `type1Digraph r s` (`2 ≤ r`, `2 ≤ s`) is
`{0, 1, (type1Digraph r s).spectralRadius}`. -/
theorem type1Digraph_complSpectrum {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (type1Digraph r s).complSpectrum = {0, 1, (type1Digraph r s).spectralRadius} :=
  (thm_three_complEigenvalues_necessary (type1Digraph_isLoopless hr hs)
    (type1Digraph_isStronglyConnected hr hs) (type1Digraph_ncard_complSpectrum hr hs)).2.2.2.1

/-- `type1Digraph r s` (`2 ≤ r`, `2 ≤ s`) contains an `∞`-subdigraph. -/
theorem type1Digraph_hasInftySubdigraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    HasInftySubdigraph (type1Digraph r s) :=
  hasInftySubdigraph_iff.mpr
    ⟨r, s, hr, hs, ContainsCopy.of_le (inftyDigraph_lt_type1Digraph hr hs).le⟩

/-- Spanning subdigraph of `type1Digraph r s` obtained by removing the return arc `(r - 1, 0)`
(`(r, 1)` in 1-based indexing) of `\vec{C}_r` (Section 3.2, line 327). -/
def type1DigraphMinusArc (r s : ℕ) : Digraph (Fin (r + s - 1)) where
  Adj u v := (type1Digraph r s).Adj u v ∧ ¬ (u.val = r - 1 ∧ v.val = 0)

lemma type1DigraphMinusArc_def (r s : ℕ) :
    type1DigraphMinusArc r s =
      ⟨fun u v ↦ (type1Digraph r s).Adj u v ∧ ¬ (u.val = r - 1 ∧ v.val = 0)⟩ := by rfl

@[simp, grind =] theorem type1DigraphMinusArc_adj (r s : ℕ) (u v : Fin (r + s - 1)) :
    (type1DigraphMinusArc r s).Adj u v ↔
      (type1Digraph r s).Adj u v ∧ ¬ (u.val = r - 1 ∧ v.val = 0) := by rfl

/-- Removing the arc `(r - 1, 0)` from `type1Digraph r s` (`2 ≤ r`, `2 ≤ s`) yields a digraph
isomorphic to `thetaDigraph 0 (r - 1) (s - 2)` (Section 3.2, line 327). -/
theorem type1DigraphMinusArc_iso_thetaDigraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    Nonempty ((type1DigraphMinusArc r s).Iso (thetaDigraph 0 (r - 1) (s - 2))) := by
  have hlen : r + s - 1 = 0 + (r - 1) + (s - 2) + 2 := by omega
  refine ⟨⟨finCongr hlen, fun {u v} ↦ ?_⟩⟩
  rw [thetaDigraph_adj, type1DigraphMinusArc_adj, type1Digraph_adj, inftyDigraph_adj]
  have hu := u.isLt; have hv := v.isLt; dsimp [finCongr]; omega

/-- `type1Digraph r s` (`2 ≤ r`, `2 ≤ s`) contains a `θ`-subdigraph. -/
theorem type1Digraph_hasThetaSubdigraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    HasThetaSubdigraph (type1Digraph r s) := by
  obtain ⟨φ⟩ := type1DigraphMinusArc_iso_thetaDigraph hr hs
  have hcopy : (type1DigraphMinusArc r s).ContainsCopy (type1Digraph r s) :=
    ContainsCopy.of_le (G₁ := type1DigraphMinusArc r s) (G₂ := type1Digraph r s) fun _ _ h ↦ h.1
  exact hasThetaSubdigraph_iff.mpr
    ⟨0, r - 1, s - 2, Nat.zero_le _, by omega, (Digraph.Iso.containsCopy_iff_left φ).mp hcopy⟩

end Type1Digraph

section Type2Digraph

/-- `type2Digraph r s` is loopless whenever `2 ≤ r` and `2 ≤ s`. -/
theorem type2Digraph_isLoopless {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (type2Digraph r s).IsLoopless := by
  intro u hu; rw [type2Digraph_adj] at hu
  rcases hu with hinf | ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩
  · exact inftyDigraph_isLoopless hr hs u hinf
  · omega
  · omega

/-- `type1Digraph r s` is a strict spanning subdigraph of `type2Digraph r s` (`2 ≤ r`, `2 ≤ s`). -/
theorem type1Digraph_lt_type2Digraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    type1Digraph r s < type2Digraph r s := by
  have hle : type1Digraph r s ≤ type2Digraph r s := fun u v h ↦ by
    rw [type1Digraph_adj] at h; rw [type2Digraph_adj]
    exact h.imp id fun ⟨hr', hs', h1, h2⟩ ↦ ⟨hr', hs', Or.inl ⟨h1, h2⟩⟩
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let u : Fin (r + s - 1) := ⟨r + s - 2, by omega⟩
  let v : Fin (r + s - 1) := ⟨1, by omega⟩
  have hadj2 : (type2Digraph r s).Adj u v :=
    (type2Digraph_adj _ _ _ _).mpr (Or.inr ⟨hr, hs, Or.inr ⟨rfl, rfl⟩⟩)
  have hadj1 : (type1Digraph r s).Adj u v := heq ▸ hadj2
  rw [type1Digraph_adj, inftyDigraph_adj] at hadj1; dsimp [u, v] at hadj1; omega

/-- `type2Digraph r s` is strongly connected whenever `2 ≤ r` and `2 ≤ s`. -/
theorem type2Digraph_isStronglyConnected {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (type2Digraph r s).IsStronglyConnected :=
  (type1Digraph_isStronglyConnected hr hs).mono (type1Digraph_lt_type2Digraph hr hs).le

/-- Out-degree profile of `type2Digraph r s` (`2 ≤ r`, `2 ≤ s`): vertices `0`, `r - 1`, and
`r + s - 2` have out-degree `2`, and all other vertices have out-degree `1`. -/
theorem type2Digraph_outDegree {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (u : Fin (r + s - 1)) :
    (type2Digraph r s).outDegree u =
      if u.val = 0 ∨ u.val = r - 1 ∨ u.val = r + s - 2 then 2 else 1 := by
  classical
  by_cases hu_s : u.val = r + s - 2
  · simp only [show u.val = 0 ∨ u.val = r - 1 ∨ u.val = r + s - 2 from Or.inr (Or.inr hu_s),
      ↓reduceIte, outDegree_eq_card_filter]
    let v₁ : Fin (r + s - 1) := ⟨0, by omega⟩; let v₂ : Fin (r + s - 1) := ⟨1, by omega⟩
    have hvne : v₁ ≠ v₂ := Fin.ne_of_val_ne (by dsimp [v₁, v₂]; omega)
    have hset : (Finset.univ.filter fun v ↦ (type2Digraph r s).Adj u v) = {v₁, v₂} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, type2Digraph_adj, inftyDigraph_adj, Fin.ext_iff]
      dsimp [v₁, v₂]; omega
    rw [hset, Finset.card_pair hvne]
  · have heq : (type2Digraph r s).outDegree u = (type1Digraph r s).outDegree u := by
      rw [outDegree_eq_card_filter, outDegree_eq_card_filter]; congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, type2Digraph_adj, type1Digraph_adj]
      exact ⟨fun h ↦ h.imp id fun ⟨_, _, h12⟩ ↦ ⟨hr, hs, h12.resolve_right (by omega)⟩,
        fun h ↦ h.imp id fun ⟨_, _, h1⟩ ↦ ⟨hr, hs, Or.inl h1⟩⟩
    rw [heq, type1Digraph_outDegree hr hs u]; split_ifs <;> omega

/-- In-degree profile of `type2Digraph r s` (`2 ≤ r`, `2 ≤ s`): vertices `0`, `1`, and `r` have
in-degree `2`, and all other vertices have in-degree `1`. -/
theorem type2Digraph_inDegree {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (u : Fin (r + s - 1)) :
    (type2Digraph r s).inDegree u = if u.val = 0 ∨ u.val = 1 ∨ u.val = r then 2 else 1 := by
  classical
  by_cases hu_1 : u.val = 1
  · simp only [show u.val = 0 ∨ u.val = 1 ∨ u.val = r from Or.inr (Or.inl hu_1),
      ↓reduceIte, inDegree_eq_card_filter]
    let v₁ : Fin (r + s - 1) := ⟨0, by omega⟩; let v₂ : Fin (r + s - 1) := ⟨r + s - 2, by omega⟩
    have hvne : v₁ ≠ v₂ := Fin.ne_of_val_ne (by dsimp [v₁, v₂]; omega)
    have hset : (Finset.univ.filter fun v ↦ (type2Digraph r s).Adj v u) = {v₁, v₂} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, type2Digraph_adj, inftyDigraph_adj, Fin.ext_iff]
      dsimp [v₁, v₂]; omega
    rw [hset, Finset.card_pair hvne]
  · have heq : (type2Digraph r s).inDegree u = (type1Digraph r s).inDegree u := by
      rw [inDegree_eq_card_filter, inDegree_eq_card_filter]; congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, type2Digraph_adj, type1Digraph_adj]
      exact ⟨fun h ↦ h.imp id fun ⟨_, _, h12⟩ ↦ ⟨hr, hs, h12.resolve_right (by omega)⟩,
        fun h ↦ h.imp id fun ⟨_, _, h1⟩ ↦ ⟨hr, hs, Or.inl h1⟩⟩
    rw [heq, type1Digraph_inDegree hr hs u]; split_ifs <;> omega

/-- Total number of directed arcs in `type2Digraph r s` (`2 ≤ r`, `2 ≤ s`) is `r + s + 2`. -/
theorem type2Digraph_arcCount {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (type2Digraph r s).arcCount = r + s + 2 := by
  classical
  rw [← sum_outDegree_eq_arcCount]
  let u₀ : Fin (r + s - 1) := ⟨0, by omega⟩
  let u₁ : Fin (r + s - 1) := ⟨r - 1, by omega⟩
  let u₂ : Fin (r + s - 1) := ⟨r + s - 2, by omega⟩
  have h0_not : u₀ ∉ ({u₁, u₂} : Finset (Fin (r + s - 1))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, u₀, u₁, u₂]; omega
  have h12 : u₁ ≠ u₂ := Fin.ne_of_val_ne (by dsimp [u₁, u₂]; omega)
  have hsum : ∑ u : Fin (r + s - 1), (type2Digraph r s).outDegree u =
      ∑ u : Fin (r + s - 1),
        (1 + if u ∈ ({u₀, u₁, u₂} : Finset (Fin (r + s - 1))) then 1 else 0) :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [type2Digraph_outDegree hr hs u]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, u₀, u₁, u₂]
      split_ifs <;> omega
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
    mul_one, Finset.card_insert_of_notMem h0_not, Finset.card_pair h12]; omega

/-- `type2Digraph r s` is not a directed cycle digraph whenever `2 ≤ r` and `2 ≤ s`. -/
theorem type2Digraph_not_isCycleDigraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ¬ (type2Digraph r s).IsCycleDigraph := by
  intro hcyc
  have h1 := IsCycleDigraph_outDegree_eq_one hcyc ⟨0, by omega⟩
  rw [type2Digraph_outDegree hr hs ⟨0, by omega⟩] at h1; simp at h1

private def swapEquivLocal {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    Fin (r + s - 1) ≃ Fin (s + r - 1) :=
  ⟨inftySwapFun hr hs, inftySwapFun hs hr, inftySwapFun_invol hr hs, inftySwapFun_invol hs hr⟩

private lemma inftySwapFun_adj_iff {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (u v : Fin (r + s - 1)) :
    (inftyDigraph s r).Adj (inftySwapFun hr hs u) (inftySwapFun hr hs v) ↔
      (inftyDigraph r s).Adj u v := by
  have hfwd : ∀ {r' s' : ℕ} (hr' : 2 ≤ r') (hs' : 2 ≤ s') {a b : Fin (r' + s' - 1)},
      (inftyDigraph r' s').Adj a b →
      (inftyDigraph s' r').Adj (inftySwapFun hr' hs' a) (inftySwapFun hr' hs' b) := by
    intro r' s' hr' hs' a b hab; rw [inftyDigraph_adj] at hab ⊢
    have ha := a.isLt; have hb := b.isLt
    rcases hab with ((⟨h1, h2⟩ | ⟨_, h1, h2⟩) | (⟨h1, _, h2⟩ | ⟨h1, h2, h3⟩ | ⟨_, h1, h2⟩))
    · by_cases ha0 : a.val = 0
      · exact Or.inr (Or.inl ⟨inftySwapFun_val_zero hr' hs' ha0, hr',
          by rw [inftySwapFun_val_lt hr' hs' (by omega) (by omega)]; omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by rw [inftySwapFun_val_lt hr' hs' ha0 (by omega)]; omega,
          by rw [inftySwapFun_val_lt hr' hs' ha0 (by omega)]; omega,
          by rw [inftySwapFun_val_lt hr' hs' ha0 (by omega),
               inftySwapFun_val_lt hr' hs' (by omega) (by omega)]; omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hr',
        by rw [inftySwapFun_val_lt hr' hs' (by omega) (by omega)]; omega,
        inftySwapFun_val_zero hr' hs' h2⟩))
    · exact Or.inl (Or.inl ⟨by rw [inftySwapFun_val_zero hr' hs' h1]; omega,
        by rw [inftySwapFun_val_zero hr' hs' h1, inftySwapFun_val_ge hr' hs' (by omega)]; omega⟩)
    · exact Or.inl (Or.inl ⟨by rw [inftySwapFun_val_ge hr' hs' (by omega)]; omega,
        by rw [inftySwapFun_val_ge hr' hs' (by omega),
             inftySwapFun_val_ge hr' hs' (by omega)]; omega⟩)
    · exact Or.inl (Or.inr ⟨hs', by rw [inftySwapFun_val_ge hr' hs' (by omega)]; omega,
        inftySwapFun_val_zero hr' hs' h2⟩)
  refine ⟨fun h ↦ ?_, hfwd hr hs⟩
  have h1 := hfwd hs hr h
  rwa [inftySwapFun_invol hr hs u, inftySwapFun_invol hr hs v] at h1

/-- Explicit isomorphism `(type2Digraph r s).Iso (type2Digraph s r)` swapping the two cycles via
`inftySwapFun`. -/
def type2DigraphIsoComm {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (type2Digraph r s).Iso (type2Digraph s r) := by
  refine ⟨swapEquivLocal hr hs, fun {u v} ↦ ?_⟩
  change (type2Digraph s r).Adj (inftySwapFun hr hs u) (inftySwapFun hr hs v) ↔
    (type2Digraph r s).Adj u v
  rw [type2Digraph_adj, type2Digraph_adj]
  have hextra : ∀ {r' s' : ℕ} (hr' : 2 ≤ r') (hs' : 2 ≤ s') {a b : Fin (r' + s' - 1)},
      ((a.val = r' - 1 ∧ b.val = r') ∨ (a.val = r' + s' - 2 ∧ b.val = 1)) →
      ((inftySwapFun hr' hs' a).val = s' - 1 ∧ (inftySwapFun hr' hs' b).val = s') ∨
        ((inftySwapFun hr' hs' a).val = s' + r' - 2 ∧ (inftySwapFun hr' hs' b).val = 1) := by
    intro r' s' hr' hs' a b hab
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨by rw [inftySwapFun_val_lt hr' hs' (by omega) (by omega)]; omega,
        by rw [inftySwapFun_val_ge hr' hs' (by omega)]; omega⟩
    · exact Or.inl ⟨by rw [inftySwapFun_val_ge hr' hs' (by omega)]; omega,
        by rw [inftySwapFun_val_lt hr' hs' (by omega) (by omega)]; omega⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | ⟨_, _, h⟩
    · exact Or.inl ((inftySwapFun_adj_iff hr hs u v).mp h)
    · have h' := hextra hs hr h
      rw [inftySwapFun_invol hr hs u, inftySwapFun_invol hr hs v] at h'
      exact Or.inr ⟨hr, hs, h'⟩
  · rcases h with h | ⟨_, _, h⟩
    · exact Or.inl ((inftySwapFun_adj_iff hr hs u v).mpr h)
    · exact Or.inr ⟨hs, hr, hextra hr hs h⟩

/-- Swapping `r` and `s` gives an isomorphic `type2Digraph`. -/
theorem type2Digraph_iso_comm {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    Nonempty ((type2Digraph r s).Iso (type2Digraph s r)) :=
  ⟨type2DigraphIsoComm hr hs⟩

/-- Removing vertex `0` (`1 = 1'`) from `type2Digraph r s` (`2 ≤ r`, `2 ≤ s`) induces an outer
directed cycle `{u | 1 ≤ u.val}` isomorphic to `directedCycle (r + s - 2)`. -/
theorem type2Digraph_cycleOuter_iso {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    Nonempty (((type2Digraph r s).induce {u : Fin (r + s - 1) | 1 ≤ u.val}).Iso
      (directedCycle (r + s - 2))) := by
  let S : Set (Fin (r + s - 1)) := {u | 1 ≤ u.val}
  let f : S → Fin (r + s - 2) := fun u ↦ ⟨u.1.val - 1, by have := u.1.isLt; have := u.2; omega⟩
  let g : Fin (r + s - 2) → S := fun i ↦
    ⟨⟨i.val + 1, by have := i.isLt; omega⟩, by change 1 ≤ i.val + 1; omega⟩
  have hfg : LeftInverse g f := fun u ↦ Subtype.ext (Fin.ext (by
    have hu1 : 1 ≤ u.1.val := u.2; dsimp [f, g]; omega))
  have hgf : RightInverse g f := fun i ↦ Fin.ext (by dsimp [f, g])
  refine ⟨⟨⟨f, g, hfg, hgf⟩, fun {a b} ↦ ?_⟩⟩
  change (directedCycle (r + s - 2)).Adj (f a) (f b) ↔ ((type2Digraph r s).induce S).Adj a b
  rw [directedCycle_adj, induce_adj, type2Digraph_adj, inftyDigraph_adj]
  have ha1 : 1 ≤ a.1.val := a.2; have hb1 : 1 ≤ b.1.val := b.2
  have halt := a.1.isLt; have hblt := b.1.isLt; dsimp [f]
  constructor
  · intro hmod
    by_cases hlast : a.1.val < r + s - 2
    · rw [Nat.mod_eq_of_lt (by omega : a.1.val - 1 + 1 < r + s - 2)] at hmod
      by_cases har : a.1.val + 1 < r
      · exact Or.inl (Or.inl (Or.inl ⟨har, by omega⟩))
      · by_cases har1 : a.1.val = r - 1
        · exact Or.inr ⟨hr, hs, Or.inl ⟨har1, by omega⟩⟩
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
    · have ha_eq : a.1.val = r + s - 2 := by omega
      rw [ha_eq, show r + s - 2 - 1 + 1 = r + s - 2 by omega, Nat.mod_self] at hmod
      exact Or.inr ⟨hr, hs, Or.inr ⟨ha_eq, by omega⟩⟩
  · rintro (((⟨_, _⟩ | ⟨_, _, _⟩) | (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩)) |
        ⟨_, _, ⟨_, _⟩ | ⟨h1, h2⟩⟩)
    · rw [Nat.mod_eq_of_lt (by omega : a.1.val - 1 + 1 < r + s - 2)]; omega
    · omega
    · omega
    · rw [Nat.mod_eq_of_lt (by omega : a.1.val - 1 + 1 < r + s - 2)]; omega
    · omega
    · rw [Nat.mod_eq_of_lt (by omega : a.1.val - 1 + 1 < r + s - 2)]; omega
    · rw [h1, h2, show r + s - 2 - 1 + 1 = r + s - 2 by omega, Nat.mod_self]

/-- Exact vertex-set classification of nonempty proper strongly connected induced subdigraphs of
`type2Digraph r s` (`2 ≤ r`, `2 ≤ s`): any such `S` is a singleton, `{u | u.val < r}`,
`{u | u.val = 0 ∨ r ≤ u.val}`, or the outer `(r + s - 2)`-cycle `{u | 1 ≤ u.val}`. -/
theorem type2Digraph_proper_sc_induce_sets {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {S : Set (Fin (r + s - 1))} (hSne : S.Nonempty) (hSU : S ≠ Set.univ)
    (hSsc : ((type2Digraph r s).induce S).IsStronglyConnected) :
    Subsingleton S ∨ S = {u | u.val < r} ∨ S = {u | u.val = 0 ∨ r ≤ u.val} ∨
      S = {u | 1 ≤ u.val} := by
  by_cases hextra2 :
      (⟨r + s - 2, by omega⟩ : Fin (r + s - 1)) ∈ S ∧ (⟨1, by omega⟩ : Fin (r + s - 1)) ∈ S
  · by_cases hextra1 :
        (⟨r - 1, by omega⟩ : Fin (r + s - 1)) ∈ S ∧ (⟨r, by omega⟩ : Fin (r + s - 1)) ∈ S
    · obtain ⟨_, h1S⟩ := hextra2; obtain ⟨_, hrS⟩ := hextra1
      right; right; right
      have hLall : ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k < r),
          (⟨k, by omega⟩ : Fin (r + s - 1)) ∈ S := fun k hk1 hkr ↦ by
        by_contra hkS
        have hk_gt1 : 1 < k := lt_of_le_of_ne hk1 fun h ↦ hkS (mk_mem_of_val_eq h1S (by omega) h)
        have htrap : ∀ z : S,
            ReflTransGen ((type2Digraph r s).induce S).Adj ⟨⟨1, by omega⟩, h1S⟩ z →
            1 ≤ z.1.val ∧ z.1.val < k := fun z hz ↦ by
          induction hz with
          | refl => exact ⟨le_rfl, hk_gt1⟩
          | @tail p q _ hpq ih =>
            have hpq' := (type2Digraph_adj _ _ _ _).mp (induce_adj.mp hpq)
            rw [inftyDigraph_adj] at hpq'
            have := val_ne_of_notMem (by omega) hkS q; omega
        have h := htrap ⟨⟨r, by omega⟩, hrS⟩ (hSsc ⟨⟨1, by omega⟩, h1S⟩ ⟨⟨r, by omega⟩, hrS⟩)
        dsimp at h; omega
      have hRall : ∀ (k : ℕ) (_ : r ≤ k) (hk : k < r + s - 1),
          (⟨k, hk⟩ : Fin (r + s - 1)) ∈ S := fun k hkr hkl ↦ by
        by_contra hkS
        have hk_gt_r : r < k := lt_of_le_of_ne hkr fun h ↦ hkS (mk_mem_of_val_eq hrS hkl h)
        have htrap : ∀ z : S,
            ReflTransGen ((type2Digraph r s).induce S).Adj ⟨⟨r, by omega⟩, hrS⟩ z →
            r ≤ z.1.val ∧ z.1.val < k := fun z hz ↦ by
          induction hz with
          | refl => exact ⟨le_rfl, hk_gt_r⟩
          | @tail p q _ hpq ih =>
            have hpq' := (type2Digraph_adj _ _ _ _).mp (induce_adj.mp hpq)
            rw [inftyDigraph_adj] at hpq'
            have := val_ne_of_notMem hkl hkS q; omega
        have h := htrap ⟨⟨1, by omega⟩, h1S⟩ (hSsc ⟨⟨r, by omega⟩, hrS⟩ ⟨⟨1, by omega⟩, h1S⟩)
        dsimp at h; omega
      have h0_not : (⟨0, by omega⟩ : Fin (r + s - 1)) ∉ S := fun h0S ↦ hSU (by
        ext z; simp only [Set.mem_univ, iff_true]
        by_cases hz0 : z.val = 0
        · exact (Fin.ext hz0 : z = ⟨0, by omega⟩) ▸ h0S
        · by_cases hzr : z.val < r
          · exact mk_mem_of_val_eq (hLall z.val (by omega) hzr) z.isLt rfl
          · exact mk_mem_of_val_eq (hRall z.val (by omega) z.isLt) z.isLt rfl)
      ext z; change z ∈ S ↔ 1 ≤ z.val
      refine ⟨fun hz ↦ ?_, fun hz1 ↦ ?_⟩
      · have hz0 : z.val ≠ 0 := val_ne_of_notMem (by omega) h0_not ⟨z, hz⟩; omega
      · by_cases hzr : z.val < r
        · exact mk_mem_of_val_eq (hLall z.val hz1 hzr) z.isLt rfl
        · exact mk_mem_of_val_eq (hRall z.val (by omega) z.isLt) z.isLt rfl
    · let T : Set (Fin (s + r - 1)) := inftySwapFun hr hs '' S
      have hmem : ∀ u : Fin (r + s - 1), u ∈ S ↔ inftySwapFun hr hs u ∈ T := fun u ↦
        ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨x, hxS, hxe⟩ ↦ by
          have := congrArg (inftySwapFun hs hr) hxe
          rw [inftySwapFun_invol hr hs x, inftySwapFun_invol hr hs u] at this; exact this ▸ hxS⟩
      have hTne : T.Nonempty := hSne.image _
      have hTU : T ≠ Set.univ := fun hU ↦ hSU (Set.ext fun u ↦
        ⟨fun _ ↦ trivial, fun _ ↦ (hmem u).mpr (hU ▸ Set.mem_univ _)⟩)
      let eST : S ≃ T :=
        ⟨fun u ↦ ⟨inftySwapFun hr hs u.1, (hmem u.1).mp u.2⟩,
          fun w ↦ ⟨inftySwapFun hs hr w.1,
            (hmem _).mpr (by rw [inftySwapFun_invol hs hr]; exact w.2)⟩,
          fun u ↦ Subtype.ext (inftySwapFun_invol hr hs u.1),
          fun w ↦ Subtype.ext (inftySwapFun_invol hs hr w.1)⟩
      have hisoST : ((type2Digraph r s).induce S).Iso ((type2Digraph s r).induce T) :=
        ⟨eST, fun {a b} ↦ by
          rw [induce_adj, induce_adj]; exact (type2DigraphIsoComm hr hs).map_rel_iff⟩
      have hTsc : ((type2Digraph s r).induce T).IsStronglyConnected :=
        (iso_isStronglyConnected_iff hisoST).mp hSsc
      have hnotT : ¬ ((⟨s + r - 2, by omega⟩ : Fin (s + r - 1)) ∈ T ∧
          (⟨1, by omega⟩ : Fin (s + r - 1)) ∈ T) := fun ⟨hsrT, h1T⟩ ↦ hextra1 (by
        have h1 : inftySwapFun hr hs ⟨r - 1, by omega⟩ = ⟨s + r - 2, by omega⟩ := Fin.ext (by
          rw [inftySwapFun_val_lt hr hs (by dsimp; omega) (by dsimp; omega)]; dsimp; omega)
        have h2 : inftySwapFun hr hs ⟨r, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by
          rw [inftySwapFun_val_ge hr hs (by dsimp; omega)]; dsimp; omega)
        exact ⟨(hmem _).mpr (h1 ▸ hsrT), (hmem _).mpr (h2 ▸ h1T)⟩)
      have hindT : (type2Digraph s r).induce T = (type1Digraph s r).induce T := by
        ext a b; simp only [induce_adj, type2Digraph_adj, type1Digraph_adj]
        exact ⟨fun h ↦ h.imp id fun ⟨_, _, h12⟩ ↦ ⟨hs, hr, h12.resolve_right fun ⟨ha, hb⟩ ↦
          hnotT ⟨mk_mem_of_val_eq a.2 (by omega) ha, mk_mem_of_val_eq b.2 (by omega) hb⟩⟩,
          fun h ↦ h.imp id fun ⟨_, _, h1⟩ ↦ ⟨hs, hr, Or.inl h1⟩⟩
      rw [hindT] at hTsc
      rcases type1Digraph_proper_sc_induce_sets hs hr hTne hTU hTsc with hsubT | hTL | hTR
      · exact Or.inl (eST.subsingleton_congr.mpr hsubT)
      · right; right; left; ext u; rw [hmem u, hTL]
        change (inftySwapFun hr hs u).val < s ↔ u.val = 0 ∨ r ≤ u.val; have := u.isLt
        by_cases hu0 : u.val = 0
        · rw [inftySwapFun_val_zero hr hs hu0]; omega
        · by_cases hur : u.val < r
          · rw [inftySwapFun_val_lt hr hs hu0 hur]; omega
          · rw [inftySwapFun_val_ge hr hs hur]; omega
      · right; left; ext u; rw [hmem u, hTR]
        change ((inftySwapFun hr hs u).val = 0 ∨ s ≤ (inftySwapFun hr hs u).val) ↔ u.val < r
        have := u.isLt
        by_cases hu0 : u.val = 0
        · rw [inftySwapFun_val_zero hr hs hu0]; omega
        · by_cases hur : u.val < r
          · rw [inftySwapFun_val_lt hr hs hu0 hur]; omega
          · rw [inftySwapFun_val_ge hr hs hur]; omega
  · have hind : (type2Digraph r s).induce S = (type1Digraph r s).induce S := by
      ext a b; simp only [induce_adj, type2Digraph_adj, type1Digraph_adj]
      exact ⟨fun h ↦ h.imp id fun ⟨_, _, h12⟩ ↦ ⟨hr, hs, h12.resolve_right fun ⟨ha, hb⟩ ↦
        hextra2 ⟨mk_mem_of_val_eq a.2 (by omega) ha, mk_mem_of_val_eq b.2 (by omega) hb⟩⟩,
        fun h ↦ h.imp id fun ⟨_, _, h1⟩ ↦ ⟨hr, hs, Or.inl h1⟩⟩
    rw [hind] at hSsc
    rcases type1Digraph_proper_sc_induce_sets hr hs hSne hSU hSsc with hsub | hL | hR
    · exact Or.inl hsub
    · exact Or.inr (Or.inl hL)
    · exact Or.inr (Or.inr (Or.inl hR))

/-- Every nonempty proper strongly connected induced subdigraph of `type2Digraph r s`
(`2 ≤ r`, `2 ≤ s`) is a singleton or a directed cycle digraph. -/
theorem type2Digraph_proper_sc_induce {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {S : Set (Fin (r + s - 1))} (hSne : S.Nonempty) (hSU : S ≠ Set.univ)
    (hSsc : ((type2Digraph r s).induce S).IsStronglyConnected) :
    Subsingleton S ∨ ((type2Digraph r s).induce S).IsCycleDigraph := by
  rcases type2Digraph_proper_sc_induce_sets hr hs hSne hSU hSsc with hsub | rfl | rfl | rfl
  · exact Or.inl hsub
  · have hind : (type2Digraph r s).induce {u : Fin (r + s - 1) | u.val < r} =
        (inftyDigraph r s).induce {u : Fin (r + s - 1) | u.val < r} := by
      ext a b; simp only [induce_adj, type2Digraph_adj]
      have ha : a.1.val < r := a.2; have hb : b.1.val < r := b.2
      exact ⟨fun h ↦ h.resolve_right (by have := a.1.isLt; omega), Or.inl⟩
    rw [hind]; exact Or.inr (isCycleDigraph_iff.mpr ⟨r, hr, inftyDigraph_cycleL_iso hr hs⟩)
  · have hind : (type2Digraph r s).induce {u : Fin (r + s - 1) | u.val = 0 ∨ r ≤ u.val} =
        (inftyDigraph r s).induce {u : Fin (r + s - 1) | u.val = 0 ∨ r ≤ u.val} := by
      ext a b; simp only [induce_adj, type2Digraph_adj]
      have ha : a.1.val = 0 ∨ r ≤ a.1.val := a.2; have hb : b.1.val = 0 ∨ r ≤ b.1.val := b.2
      exact ⟨fun h ↦ h.resolve_right (by omega), Or.inl⟩
    rw [hind]; exact Or.inr (isCycleDigraph_iff.mpr ⟨s, hs, inftyDigraph_cycleR_iso hr hs⟩)
  · exact Or.inr (isCycleDigraph_iff.mpr ⟨r + s - 2, by omega, type2Digraph_cycleOuter_iso hr hs⟩)

/-- The complementarity spectrum of `type2Digraph r s` (`2 ≤ r`, `2 ≤ s`) has cardinality `3`. -/
theorem type2Digraph_ncard_complSpectrum {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (type2Digraph r s).complSpectrum.ncard = 3 := by
  have _ : Nontrivial (Fin (r + s - 1)) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h⟩⟩
  exact (thm_three_complEigenvalues_iff (type2Digraph_isLoopless hr hs)
    (type2Digraph_isStronglyConnected hr hs)
    (type2Digraph_not_isCycleDigraph hr hs)).mpr
      fun _ hSne hSU hSsc ↦ type2Digraph_proper_sc_induce hr hs hSne hSU hSsc

/-- The complementarity spectrum of `type2Digraph r s` (`2 ≤ r`, `2 ≤ s`) is
`{0, 1, (type2Digraph r s).spectralRadius}`. -/
theorem type2Digraph_complSpectrum {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (type2Digraph r s).complSpectrum = {0, 1, (type2Digraph r s).spectralRadius} :=
  (thm_three_complEigenvalues_necessary (type2Digraph_isLoopless hr hs)
    (type2Digraph_isStronglyConnected hr hs) (type2Digraph_ncard_complSpectrum hr hs)).2.2.2.1

/-- `type2Digraph r s` (`2 ≤ r`, `2 ≤ s`) contains an `∞`-subdigraph. -/
theorem type2Digraph_hasInftySubdigraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    HasInftySubdigraph (type2Digraph r s) :=
  hasInftySubdigraph_mono (type1Digraph_hasInftySubdigraph hr hs)
    (ContainsCopy.of_le (type1Digraph_lt_type2Digraph hr hs).le)

/-- `type2Digraph r s` (`2 ≤ r`, `2 ≤ s`) contains a `θ`-subdigraph. -/
theorem type2Digraph_hasThetaSubdigraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    HasThetaSubdigraph (type2Digraph r s) :=
  hasThetaSubdigraph_mono (type1Digraph_hasThetaSubdigraph hr hs)
    (ContainsCopy.of_le (type1Digraph_lt_type2Digraph hr hs).le)

end Type2Digraph

section FamilyTransferAndRemark

/-- Every digraph in the `∞`-Family contains an `∞`-subdigraph. -/
theorem IsInInftyFamily_hasInftySubdigraph {V : Type*} {D : Digraph V}
    (hD : IsInInftyFamily D) : HasInftySubdigraph D := by
  rw [isInInftyFamily_iff, isType1Digraph_iff, isType2Digraph_iff] at hD
  rcases hD with hinf | ⟨r, s, hr, hs, ⟨φ⟩⟩ | ⟨r, s, hr, hs, ⟨φ⟩⟩
  · exact hinf.hasInftySubdigraph
  · exact (Iso_hasInftySubdigraph_iff φ).mpr (type1Digraph_hasInftySubdigraph hr hs)
  · exact (Iso_hasInftySubdigraph_iff φ).mpr (type2Digraph_hasInftySubdigraph hr hs)

/-- Every finite digraph in the `∞`-Family is loopless, strongly connected, and has exactly three
complementarity eigenvalues. -/
theorem IsInInftyFamily_ncard_complSpectrum {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsInInftyFamily D) :
    D.IsLoopless ∧ D.IsStronglyConnected ∧ D.complSpectrum.ncard = 3 := by
  rw [isInInftyFamily_iff, isInftyDigraph_iff, isType1Digraph_iff, isType2Digraph_iff] at hD
  rcases hD with ⟨r, s, hr, hs, ⟨φ⟩⟩ | ⟨r, s, hr, hs, ⟨φ⟩⟩ | ⟨r, s, hr, hs, ⟨φ⟩⟩
  · exact ⟨φ.isLoopless_iff.mpr (inftyDigraph_isLoopless hr hs),
      (iso_isStronglyConnected_iff φ).mpr (inftyDigraph_isStronglyConnected hr hs),
      by rw [φ.complSpectrum_eq, inftyDigraph_ncard_complSpectrum hr hs]⟩
  · exact ⟨φ.isLoopless_iff.mpr (type1Digraph_isLoopless hr hs),
      (iso_isStronglyConnected_iff φ).mpr (type1Digraph_isStronglyConnected hr hs),
      by rw [φ.complSpectrum_eq, type1Digraph_ncard_complSpectrum hr hs]⟩
  · exact ⟨φ.isLoopless_iff.mpr (type2Digraph_isLoopless hr hs),
      (iso_isStronglyConnected_iff φ).mpr (type2Digraph_isStronglyConnected hr hs),
      by rw [φ.complSpectrum_eq, type2Digraph_ncard_complSpectrum hr hs]⟩

/-- Observation `\label{rem:dcs}` (Section 3.2): for any `2 ≤ r` and `2 ≤ s`,
`ρ(∞(r, s)) < ρ(D_1(r, s)) < ρ(D_2(r, s))`. -/
theorem remark_infty_spectralRadius_lt_type1_lt_type2 {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (inftyDigraph r s).spectralRadius < (type1Digraph r s).spectralRadius ∧
      (type1Digraph r s).spectralRadius < (type2Digraph r s).spectralRadius :=
  ⟨lemma_proper_subdigraph_spectralRadius_lt (type1Digraph_isLoopless hr hs)
      (type1Digraph_isStronglyConnected hr hs) (inftyDigraph_lt_type1Digraph hr hs),
    lemma_proper_subdigraph_spectralRadius_lt (type2Digraph_isLoopless hr hs)
      (type2Digraph_isStronglyConnected hr hs) (type1Digraph_lt_type2Digraph hr hs)⟩

/-- No digraph is simultaneously an `∞`-digraph and a Type 1 digraph. -/
theorem not_isInftyDigraph_and_isType1Digraph {V : Type*} {D : Digraph V} :
    ¬ (IsInftyDigraph D ∧ IsType1Digraph D) := fun ⟨h₁, h₂⟩ ↦ by
  obtain ⟨r₁, s₁, hr₁, hs₁, ⟨φ₁⟩⟩ := isInftyDigraph_iff.mp h₁
  obtain ⟨r₂, s₂, hr₂, hs₂, ⟨φ₂⟩⟩ := isType1Digraph_iff.mp h₂
  exact not_iso_of_arcCount_ne (φ₁.symm.trans φ₂) fun hc ↦ by
    rw [inftyDigraph_arcCount hr₁ hs₁, type1Digraph_arcCount hr₂ hs₂]; omega

/-- No digraph is simultaneously an `∞`-digraph and a Type 2 digraph. -/
theorem not_isInftyDigraph_and_isType2Digraph {V : Type*} {D : Digraph V} :
    ¬ (IsInftyDigraph D ∧ IsType2Digraph D) := fun ⟨h₁, h₂⟩ ↦ by
  obtain ⟨r₁, s₁, hr₁, hs₁, ⟨φ₁⟩⟩ := isInftyDigraph_iff.mp h₁
  obtain ⟨r₂, s₂, hr₂, hs₂, ⟨φ₂⟩⟩ := isType2Digraph_iff.mp h₂
  exact not_iso_of_arcCount_ne (φ₁.symm.trans φ₂) fun hc ↦ by
    rw [inftyDigraph_arcCount hr₁ hs₁, type2Digraph_arcCount hr₂ hs₂]; omega

/-- No digraph is simultaneously a Type 1 digraph and a Type 2 digraph. -/
theorem not_isType1Digraph_and_isType2Digraph {V : Type*} {D : Digraph V} :
    ¬ (IsType1Digraph D ∧ IsType2Digraph D) := fun ⟨h₁, h₂⟩ ↦ by
  obtain ⟨r₁, s₁, hr₁, hs₁, ⟨φ₁⟩⟩ := isType1Digraph_iff.mp h₁
  obtain ⟨r₂, s₂, hr₂, hs₂, ⟨φ₂⟩⟩ := isType2Digraph_iff.mp h₂
  exact not_iso_of_arcCount_ne (φ₁.symm.trans φ₂) fun hc ↦ by
    rw [type1Digraph_arcCount hr₁ hs₁, type2Digraph_arcCount hr₂ hs₂]; omega

end FamilyTransferAndRemark

end Papers.arxiv_2112_04097

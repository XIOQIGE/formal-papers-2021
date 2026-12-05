module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Avis, Sergio Hernández-Cuenca, "On
   the foundations and extremal structure of the holographic entropy cone", arXiv:2102.07535,
   https://arxiv.org/abs/2102.07535, DOI: https://doi.org/10.1016/j.dam.2022.11.016. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07535.Defs
public import Papers.arxiv_2102_07535.Symmetry
public import PaperLib.Geometry.Convex.PolyhedralCone.AdjacentRays
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full Dimensionality, Star Graphs, Bell Pairs, and Low-$n$ Holographic Entropy Cones

Formalization of Proposition 1 (`prop:full`) and Section 2.2 of Avis and Hernández-Cuenca
(2021), *On the foundations and extremal structure of the holographic entropy cone*
(`arXiv:2102.07535`), using standard Lean axioms:
- Star graphs `starWeight` and their realized $S$-vectors `starSVec` in $K_{n+2}$.
- The matrix `starMatrix` ($A^n$) and its bitmask-ordered form `starMatrixOrdered`, with
  exact determinant $(-1)^{n+1}$ for all $n \ge 1$.
- Linear independence of `starSVec n` and the reusable block-rank helper
  `linearIndependent_facetLift_block` for facet lifting.
- Proposition 1: `hecCone_linearSpan_eq_top` and `finrank_hecCone_linearSpan`
  ($\dim H_n = 2^n - 1$).
- Bell pairs `bellPairWeight` / `bellPairSVec`, complete descriptions of $H_1$ and $H_2$, and
  the proof that subadditivity `saDual2` defines a facet of $H_2$.
-/

public section

namespace Papers.arxiv_2102_07535

open scoped BigOperators

/-! ### Star graphs and their $S$-vectors -/

/-- The bulk (center) vertex of the star graph in $K_{n+2}$, indexed as $n \in \mathrm{Fin}(n+2)$.
-/
def starCenter (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩

/-- Value of `starCenter`. -/
@[simp] theorem starCenter_val (n : ℕ) : (starCenter n).1 = n := by rfl

private lemma starCenter_ne_sinkVert (n : ℕ) :
    starCenter n ≠ sinkVert (by omega : 0 < n + 2) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [starCenter_val, sinkVert_val] at hv
  omega

private lemma termVert_ne_starCenter {n : ℕ} (i : Fin n) :
    termVert (by omega : n < n + 2) i ≠ starCenter n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [termVert_val, starCenter_val] at hv
  omega

/-- Edge-weight vector of the star graph for $\varnothing \ne J \subseteq [n]$ in $K_{n+2}$:
unit weight on edges `(termVert i, starCenter)` for $i \in J$, and weight
`if |J| = 1 then 1 else |J| - 1` on `(sinkVert, starCenter)`. -/
def starWeight (n : ℕ) (J : TermSet n) : Weight (n + 2) := fun e ↦
  if e.1 = s(sinkVert (by omega : 0 < n + 2), starCenter n) then
    if J.1.card = 1 then 1 else (J.1.card : ℝ) - 1
  else if ∃ i ∈ J.1, e.1 = s(termVert (by omega : n < n + 2) i, starCenter n) then 1
  else 0

/-- Evaluation formula for `starWeight`. -/
@[simp] theorem starWeight_apply (n : ℕ) (J : TermSet n) (e : Edge (n + 2)) :
    starWeight n J e =
      if e.1 = s(sinkVert (by omega : 0 < n + 2), starCenter n) then
        if J.1.card = 1 then 1 else (J.1.card : ℝ) - 1
      else if ∃ i ∈ J.1, e.1 = s(termVert (by omega : n < n + 2) i, starCenter n) then 1
      else 0 := by rfl

/-- `starWeight` is nonnegative on every edge. -/
theorem starWeight_nonneg (n : ℕ) (J : TermSet n) (e : Edge (n + 2)) :
    0 ≤ starWeight n J e := by
  rw [starWeight_apply]
  split_ifs with h1 h2 h3
  · norm_num
  · have hpos : 1 ≤ J.1.card := Finset.Nonempty.card_pos J.2
    have hge2 : 2 ≤ J.1.card := by omega
    have hge2R : (2 : ℝ) ≤ (J.1.card : ℝ) := by exact_mod_cast hge2
    linarith
  · norm_num
  · norm_num

/-- The $S$-vector $S^J$ realized by the star graph for $\varnothing \ne J \subseteq [n]$:
$S^J_I = |I \cap J| - \mathbf{1}_{|J| \ge 2 \wedge J \subseteq I}$. -/
def starSVec (n : ℕ) (J : TermSet n) : SVec n := fun I ↦
  ((I.1 ∩ J.1).card : ℝ) - if 2 ≤ J.1.card ∧ J.1 ⊆ I.1 then 1 else 0

/-- Evaluation formula for `starSVec`. -/
@[simp] theorem starSVec_apply (n : ℕ) (J I : TermSet n) :
    starSVec n J I =
      ((I.1 ∩ J.1).card : ℝ) - if 2 ≤ J.1.card ∧ J.1 ⊆ I.1 then 1 else 0 := by rfl

private lemma star_edge_sink_ne_term {n : ℕ} (i : Fin n) :
    (s(sinkVert (by omega : 0 < n + 2), starCenter n) : Sym2 (Fin (n + 2))) ≠
      s(termVert (by omega : n < n + 2) i, starCenter n) := by
  intro h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact termVert_ne_sinkVert (by omega : n < n + 2) i h1.symm
  · exact starCenter_ne_sinkVert n h1.symm

private lemma star_edge_term_inj {n : ℕ} {i j : Fin n}
    (h : (s(termVert (by omega : n < n + 2) i, starCenter n) : Sym2 (Fin (n + 2))) =
      s(termVert (by omega : n < n + 2) j, starCenter n)) : i = j := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact termVert_injective (by omega : n < n + 2) h1
  · exact False.elim (termVert_ne_starCenter i h1)

private lemma cutWeight_starWeight {n : ℕ} (J I : TermSet n) {W : Finset (Fin (n + 2))}
    (hW : IsCutFor (by omega : n < n + 2) I W) :
    cutWeight (starWeight n J) W =
      if starCenter n ∈ W then
        (if J.1.card = 1 then (1 : ℝ) else (J.1.card : ℝ) - 1) + ((J.1 \ I.1).card : ℝ)
      else ((I.1 ∩ J.1).card : ℝ) := by
  classical
  have hlt : n < n + 2 := by omega
  let eSink : Edge (n + 2) := mkEdge (starCenter_ne_sinkVert n).symm
  let eTerm : Fin n → Edge (n + 2) := fun i ↦ mkEdge (termVert_ne_starCenter i)
  have heTerm_inj : Function.Injective eTerm := fun i j hij ↦
    star_edge_term_inj (by simpa only [eTerm, mkEdge_val] using congrArg Subtype.val hij)
  have heTerm_ne_sink : ∀ i : Fin n, eTerm i ≠ eSink := fun i h ↦
    star_edge_sink_ne_term i
      (by simpa only [eTerm, eSink, mkEdge_val] using (congrArg Subtype.val h).symm)
  let wSink : ℝ := if J.1.card = 1 then 1 else (J.1.card : ℝ) - 1
  have hdecomp : ∀ e : Edge (n + 2),
      starWeight n J e =
        (if e = eSink then wSink else 0) +
          ∑ i ∈ J.1, if e = eTerm i then (1 : ℝ) else 0 := by
    intro e
    rw [starWeight_apply]
    by_cases hs : e = eSink
    · subst hs
      have h1 : (eSink : Edge (n + 2)).1 =
          s(sinkVert (by omega : 0 < n + 2), starCenter n) := mkEdge_val _
      have hsum : (∑ i ∈ J.1, if eSink = eTerm i then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [(heTerm_ne_sink i).symm]
      simp [h1, wSink, hsum]
    · have h1 : e.1 ≠ s(sinkVert (by omega : 0 < n + 2), starCenter n) :=
        fun heq ↦ hs (Subtype.ext (heq.trans (mkEdge_val _).symm))
      simp only [h1, ↓reduceIte, hs, zero_add]
      by_cases hex : ∃ i ∈ J.1, e = eTerm i
      · rcases hex with ⟨i₀, hi₀, rfl⟩
        have hex' : ∃ i ∈ J.1, (eTerm i₀).1 = s(termVert hlt i, starCenter n) :=
          ⟨i₀, hi₀, mkEdge_val _⟩
        simp only [hex', ↓reduceIte]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hjne
          have : eTerm i₀ ≠ eTerm j := fun h ↦ hjne (heTerm_inj h).symm
          simp [this]
        · intro hnot; exact False.elim (hnot hi₀)
      · have hex' : ¬ ∃ i ∈ J.1, e.1 = s(termVert hlt i, starCenter n) := by
          rintro ⟨i, hi, heq⟩
          exact hex ⟨i, hi, Subtype.ext (heq.trans (mkEdge_val _).symm)⟩
        simp only [hex', ↓reduceIte]
        symm
        exact Finset.sum_eq_zero fun i hi ↦ by
          have : e ≠ eTerm i := fun h ↦ hex ⟨i, hi, h⟩
          simp [this]
  rw [cutWeight_eq_sum_indicator]
  have hrewrite :
      (∑ e : Edge (n + 2), if crossesCut W e then starWeight n J e else 0) =
        (if crossesCut W eSink then wSink else 0) +
          ∑ i ∈ J.1, if crossesCut W (eTerm i) then (1 : ℝ) else 0 := by
    calc (∑ e : Edge (n + 2), if crossesCut W e then starWeight n J e else 0)
        = ∑ e : Edge (n + 2),
            ((if crossesCut W e ∧ e = eSink then wSink else 0) +
              ∑ i ∈ J.1, if crossesCut W e ∧ e = eTerm i then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [hdecomp e]
          by_cases hc : crossesCut W e <;> simp [hc]
      _ = (∑ e : Edge (n + 2), if crossesCut W e ∧ e = eSink then wSink else 0) +
            ∑ e : Edge (n + 2),
              ∑ i ∈ J.1, if crossesCut W e ∧ e = eTerm i then (1 : ℝ) else 0 :=
          Finset.sum_add_distrib
      _ = (if crossesCut W eSink then wSink else 0) +
            ∑ i ∈ J.1, ∑ e : Edge (n + 2),
              if crossesCut W e ∧ e = eTerm i then (1 : ℝ) else 0 := by
          congr 1
          · rw [Finset.sum_eq_single eSink]
            · simp
            · intro e _ hne; simp [hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · exact Finset.sum_comm
      _ = (if crossesCut W eSink then wSink else 0) +
            ∑ i ∈ J.1, if crossesCut W (eTerm i) then (1 : ℝ) else 0 := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single (eTerm i)]
          · simp
          · intro e _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hrewrite]
  have hcrossSink : crossesCut W eSink ↔ starCenter n ∈ W := by
    simp only [eSink, crossesCut_mkEdge, hW.1, ne_eq, eq_iff_iff, false_iff, not_not]
  have hcrossTerm : ∀ i : Fin n,
      crossesCut W (eTerm i) ↔ ((i ∈ I.1) ≠ (starCenter n ∈ W)) := fun i ↦ by
    simp only [eTerm, crossesCut_mkEdge, hW.2 i]
  by_cases hc : starCenter n ∈ W
  · simp only [hc, ↓reduceIte, hcrossSink]
    congr 1
    have hfilt : J.1.filter (fun i ↦ crossesCut W (eTerm i)) = J.1 \ I.1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, hcrossTerm i, hc]; tauto
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  · simp only [hc, ↓reduceIte, hcrossSink, zero_add]
    have hfilt : J.1.filter (fun i ↦ crossesCut W (eTerm i)) = I.1 ∩ J.1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_inter, hcrossTerm i, hc]; tauto
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Each star graph weight vector `starWeight n J` realizes `starSVec n J` in $K_{n+2}$. -/
theorem starSVec_isValidPair (n : ℕ) (J : TermSet n) :
    IsValidPair (by omega : n < n + 2) (starSVec n J) (starWeight n J) := by
  have hlt : n < n + 2 := by omega
  refine (isValidPair_iff hlt _ _).mpr ⟨starWeight_nonneg n J, ?_⟩
  ext I
  rw [starSVec_apply, sVecOfWeight_apply]
  have hcard_part : (J.1 \ I.1).card + (I.1 ∩ J.1).card = J.1.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter J.1 I.1
  have hcard_partR : ((J.1 \ I.1).card : ℝ) + ((I.1 ∩ J.1).card : ℝ) = (J.1.card : ℝ) := by
    exact_mod_cast hcard_part
  have hW0 : IsCutFor hlt I (I.1.image (termVert hlt)) := image_termVert_isCutFor hlt I
  have hc0 : starCenter n ∉ I.1.image (termVert hlt) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro i _ heq; exact termVert_ne_starCenter i heq
  have hW1 : IsCutFor hlt I (insert (starCenter n) (I.1.image (termVert hlt))) := by
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [Finset.mem_insert, not_or]
      exact ⟨(starCenter_ne_sinkVert n).symm, hW0.1⟩
    · simp only [Finset.mem_insert, termVert_ne_starCenter i, false_or]
      exact hW0.2 i
  have hpos : 1 ≤ J.1.card := Finset.Nonempty.card_pos J.2
  apply le_antisymm
  · rw [le_minCutWeight_iff]
    intro W hW
    rw [cutWeight_starWeight J I hW]
    by_cases hc : starCenter n ∈ W
    · simp only [hc, ↓reduceIte]
      split_ifs with hge2sub hcard1 hcard1
      · omega
      · have hIJ : I.1 ∩ J.1 = J.1 := Finset.inter_eq_right.mpr hge2sub.2
        have hsd : J.1 \ I.1 = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hge2sub.2
        rw [hIJ, hsd]; simp
      · have hle : (I.1 ∩ J.1).card ≤ 1 := hcard1 ▸ Finset.card_le_card Finset.inter_subset_right
        have hleR : ((I.1 ∩ J.1).card : ℝ) ≤ 1 := by exact_mod_cast hle
        have hnonneg : (0 : ℝ) ≤ ((J.1 \ I.1).card : ℝ) := Nat.cast_nonneg _
        linarith
      · have hge2 : 2 ≤ J.1.card := by omega
        have hnsub : ¬ J.1 ⊆ I.1 := fun hsub ↦ hge2sub ⟨hge2, hsub⟩
        have hne : (J.1 \ I.1).Nonempty := Finset.sdiff_nonempty.mpr hnsub
        have hsd1 : 1 ≤ (J.1 \ I.1).card := Finset.Nonempty.card_pos hne
        have hsd1R : (1 : ℝ) ≤ ((J.1 \ I.1).card : ℝ) := by exact_mod_cast hsd1
        linarith
    · simp only [hc, ↓reduceIte]
      split_ifs <;> linarith
  · split_ifs with hge2sub
    · have hne1 : J.1.card ≠ 1 := by omega
      have hIJ : I.1 ∩ J.1 = J.1 := Finset.inter_eq_right.mpr hge2sub.2
      have hsd : J.1 \ I.1 = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hge2sub.2
      calc minCutWeight hlt (starWeight n J) I
          ≤ cutWeight (starWeight n J) (insert (starCenter n) (I.1.image (termVert hlt))) :=
            minCutWeight_le hlt _ hW1
        _ = (J.1.card : ℝ) - 1 + ((J.1 \ I.1).card : ℝ) := by
            rw [cutWeight_starWeight J I hW1]; simp [hne1]
        _ = ((I.1 ∩ J.1).card : ℝ) - 1 := by rw [hIJ, hsd]; simp
    · rw [sub_zero]
      calc minCutWeight hlt (starWeight n J) I
          ≤ cutWeight (starWeight n J) (I.1.image (termVert hlt)) :=
            minCutWeight_le hlt _ hW0
        _ = ((I.1 ∩ J.1).card : ℝ) := by
            rw [cutWeight_starWeight J I hW0]; simp [hc0]

/-- Every star-graph $S$-vector belongs to the holographic entropy cone $H_n$. -/
theorem starSVec_mem_hecCone (n : ℕ) (J : TermSet n) : starSVec n J ∈ hecCone n :=
  mem_hecCone_iff.mpr ⟨n + 2, by omega,
    (isRealizableIn_iff _ _).mpr ⟨starWeight n J, starSVec_isValidPair n J⟩⟩

/-! ### Block decomposition of `TermSet (n + 1)`, linear independence, and determinant -/

/-- Partition of `TermSet (n + 1)` into subsets not containing `Fin.last n`, subsets of the
form $I \cup \{\mathrm{last}\, n\}$ with $\varnothing \ne I \subseteq [n]$, and
$\{\mathrm{last}\, n\}$. -/
def termSetSuccEquiv (n : ℕ) : TermSet n ⊕ TermSet n ⊕ Unit ≃ TermSet (n + 1) where
  toFun
    | Sum.inl I => liftTermSet I
    | Sum.inr (Sum.inl I) => ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩
    | Sum.inr (Sum.inr ()) => ⟨{Fin.last n}, Finset.singleton_nonempty _⟩
  invFun J :=
    if h : (dropLastFinset J.1).Nonempty then
      if Fin.last n ∈ J.1 then Sum.inr (Sum.inl ⟨dropLastFinset J.1, h⟩)
      else Sum.inl ⟨dropLastFinset J.1, h⟩
    else Sum.inr (Sum.inr ())
  left_inv := by
    rintro (I | I | ⟨⟩)
    · have hdrop : dropLastFinset (liftTermSet I).1 = I.1 := by ext i; simp [Finset.mem_map]
      have hne : (dropLastFinset (liftTermSet I).1).Nonempty := hdrop.symm ▸ I.2
      have hnl : Fin.last n ∉ (liftTermSet I).1 := by
        simp only [liftTermSet_val, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro j _ heq; exact Fin.castSucc_ne_last j heq
      simp only [hne, ↓reduceDIte, hnl, ↓reduceIte]
      congr 1; exact Subtype.ext hdrop
    · have hdrop : dropLastFinset (insert (Fin.last n) (liftTermSet I).1) = I.1 := by
        ext i; simp [Finset.mem_insert, Finset.mem_map, Fin.castSucc_ne_last]
      have hne : (dropLastFinset (insert (Fin.last n) (liftTermSet I).1)).Nonempty :=
        hdrop.symm ▸ I.2
      simp only [hne, ↓reduceDIte, Finset.mem_insert_self, ↓reduceIte]
      congr 2; exact Subtype.ext hdrop
    · have hemp : ¬ (dropLastFinset ({Fin.last n} : Finset (Fin (n + 1)))).Nonempty := by
        rintro ⟨i, hi⟩
        rw [mem_dropLastFinset, Finset.mem_singleton] at hi
        exact Fin.castSucc_ne_last i hi
      simp [hemp]
  right_inv J := by
    by_cases h : (dropLastFinset J.1).Nonempty
    · by_cases hl : Fin.last n ∈ J.1
      · simp only [h, ↓reduceDIte, hl, ↓reduceIte]
        apply Subtype.ext; ext x
        simp only [Finset.mem_insert, liftTermSet_val, Finset.mem_map, Fin.castSuccEmb_apply,
          mem_dropLastFinset]
        by_cases hxl : x = Fin.last n
        · subst hxl; simp [hl]
        · have hlt : x.1 < n := by
            have := x.2; have : x.1 ≠ n := fun h' ↦ hxl (Fin.ext h'); omega
          let i : Fin n := ⟨x.1, hlt⟩
          have hi : i.castSucc = x := Fin.ext rfl
          simp only [hxl, false_or]
          exact ⟨fun ⟨j, hj, hjeq⟩ ↦ hjeq ▸ hj, fun hx ↦ ⟨i, by rwa [hi], hi⟩⟩
      · simp only [h, ↓reduceDIte, hl, ↓reduceIte]
        apply Subtype.ext; ext x
        simp only [liftTermSet_val, Finset.mem_map, Fin.castSuccEmb_apply, mem_dropLastFinset]
        by_cases hxl : x = Fin.last n
        · subst hxl
          simp only [hl, iff_false, not_exists, not_and]
          intro j _ heq; exact Fin.castSucc_ne_last j heq
        · have hlt : x.1 < n := by
            have := x.2; have : x.1 ≠ n := fun h' ↦ hxl (Fin.ext h'); omega
          let i : Fin n := ⟨x.1, hlt⟩
          have hi : i.castSucc = x := Fin.ext rfl
          exact ⟨fun ⟨j, hj, hjeq⟩ ↦ hjeq ▸ hj, fun hx ↦ ⟨i, by rwa [hi], hi⟩⟩
    · simp only [h, ↓reduceDIte]
      apply Subtype.ext; ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hxeq
        rcases J.2 with ⟨y, hy⟩
        by_cases hyl : y = Fin.last n
        · rwa [hxeq, ← hyl]
        · have hlt : y.1 < n := by
            have := y.2; have : y.1 ≠ n := fun h' ↦ hyl (Fin.ext h'); omega
          exact False.elim
            (h ⟨⟨y.1, hlt⟩, (mem_dropLastFinset J.1 ⟨y.1, hlt⟩).mpr (by simpa using hy)⟩)
      · intro hx
        by_contra hne
        have hlt : x.1 < n := by
          have := x.2; have : x.1 ≠ n := fun h' ↦ hne (Fin.ext h'); omega
        exact h ⟨⟨x.1, hlt⟩, (mem_dropLastFinset J.1 ⟨x.1, hlt⟩).mpr (by simpa using hx)⟩

/-- Evaluation of `termSetSuccEquiv` on the first block (`I ⊆ [n]`). -/
@[simp] theorem termSetSuccEquiv_inl {n : ℕ} (I : TermSet n) :
    termSetSuccEquiv n (Sum.inl I) = liftTermSet I := by rfl

/-- Evaluation of `termSetSuccEquiv` on the second block (`I ∪ {n+1}`). -/
@[simp] theorem termSetSuccEquiv_inr_inl {n : ℕ} (I : TermSet n) :
    termSetSuccEquiv n (Sum.inr (Sum.inl I)) =
      ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩ := by rfl

/-- Evaluation of `termSetSuccEquiv` on the singleton block (`{n+1}`). -/
@[simp] theorem termSetSuccEquiv_inr_inr {n : ℕ} :
    termSetSuccEquiv n (Sum.inr (Sum.inr ())) =
      ⟨{Fin.last n}, Finset.singleton_nonempty _⟩ := by rfl

private lemma last_notMem_liftTermSet {n : ℕ} (I : TermSet n) :
    Fin.last n ∉ (liftTermSet I).1 := by
  simp only [liftTermSet_val, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  intro i _ heq; exact Fin.castSucc_ne_last i heq

private lemma inter_liftTermSet_card {n : ℕ} (I J : TermSet n) :
    ((liftTermSet I).1 ∩ (liftTermSet J).1).card = (I.1 ∩ J.1).card := by
  have heq : (liftTermSet I).1 ∩ (liftTermSet J).1 = (I.1 ∩ J.1).map Fin.castSuccEmb := by
    ext x
    simp only [Finset.mem_inter, liftTermSet_val, Finset.mem_map, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, hji⟩⟩
      exact ⟨i, ⟨hi, Fin.castSucc_injective n hji ▸ hj⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hj⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, ⟨i, hj, rfl⟩⟩
  rw [heq, Finset.card_map]

private lemma liftTermSet_subset_iff {n : ℕ} (J I : TermSet n) :
    (liftTermSet J).1 ⊆ (liftTermSet I).1 ↔ J.1 ⊆ I.1 := by
  simp [liftTermSet_val, Finset.map_subset_map]

/-- Star vector of a lifted subset equals the zero-lifting of the smaller star vector. -/
theorem starSVec_liftTermSet (n : ℕ) (J : TermSet n) :
    starSVec (n + 1) (liftTermSet J) = zeroLiftSVec (starSVec n J) := by
  ext K
  rcases (termSetSuccEquiv n).surjective K with ⟨x, rfl⟩
  rcases x with I | I | u
  · simp only [termSetSuccEquiv_inl, zeroLiftSVec_liftTermSet, starSVec_apply,
      inter_liftTermSet_card, liftTermSet_subset_iff]
    rw [liftTermSet_val, Finset.card_map]
  · simp only [termSetSuccEquiv_inr_inl, zeroLiftSVec_insert_last, starSVec_apply]
    have hinter : insert (Fin.last n) (liftTermSet I).1 ∩ (liftTermSet J).1 =
        (liftTermSet I).1 ∩ (liftTermSet J).1 := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hJ⟩ ↦ ⟨hx.elim (fun h ↦ False.elim (last_notMem_liftTermSet J (h ▸ hJ))) id,
        hJ⟩, fun ⟨hx, hJ⟩ ↦ ⟨Or.inr hx, hJ⟩⟩
    have hsub : (liftTermSet J).1 ⊆ insert (Fin.last n) (liftTermSet I).1 ↔ J.1 ⊆ I.1 := by
      rw [← liftTermSet_subset_iff J I]
      exact ⟨fun h x hx ↦ (Finset.mem_insert.mp (h hx)).elim
        (fun h' ↦ False.elim (last_notMem_liftTermSet J (h' ▸ hx))) id,
        fun h x hx ↦ Finset.mem_insert_of_mem (h hx)⟩
    have hcard : (liftTermSet J).1.card = J.1.card := by rw [liftTermSet_val, Finset.card_map]
    simp only [hinter, inter_liftTermSet_card, hsub, hcard]
  · cases u
    simp only [termSetSuccEquiv_inr_inr, zeroLiftSVec_singleton_last, starSVec_apply]
    have hinter : ({Fin.last n} : Finset (Fin (n + 1))) ∩ (liftTermSet J).1 = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl hJ; exact last_notMem_liftTermSet J hJ
    have hnsub : ¬ (liftTermSet J).1 ⊆ {Fin.last n} := by
      intro hsub
      rcases J.2 with ⟨j, hj⟩
      have hmem : j.castSucc ∈ (liftTermSet J).1 :=
        (liftTermSet_val J).symm ▸ Finset.mem_map.mpr ⟨j, hj, rfl⟩
      exact Fin.castSucc_ne_last j (Finset.mem_singleton.mp (hsub hmem))
    simp only [hinter, Finset.card_empty, Nat.cast_zero, hnsub, and_false, ↓reduceIte, sub_zero]

private lemma starSVec_insert_last_at_last {n : ℕ} (J : TermSet n) :
    starSVec (n + 1) ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩
      ⟨{Fin.last n}, Finset.singleton_nonempty _⟩ = 1 := by
  rw [starSVec_apply]
  have hinter : ({Fin.last n} : Finset (Fin (n + 1))) ∩
      insert (Fin.last n) (liftTermSet J).1 = {Fin.last n} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, Or.inl h⟩⟩
  have hnsub : ¬ insert (Fin.last n) (liftTermSet J).1 ⊆ {Fin.last n} := by
    intro hsub
    rcases J.2 with ⟨j, hj⟩
    have hmem : j.castSucc ∈ (liftTermSet J).1 :=
      (liftTermSet_val J).symm ▸ Finset.mem_map.mpr ⟨j, hj, rfl⟩
    exact Fin.castSucc_ne_last j (Finset.mem_singleton.mp (hsub (Finset.mem_insert_of_mem hmem)))
  simp only [hinter, Finset.card_singleton, Nat.cast_one, hnsub, and_false, ↓reduceIte, sub_zero]

private lemma starSVec_singleton_last_at_lift {n : ℕ} (I : TermSet n) :
    starSVec (n + 1) ⟨{Fin.last n}, Finset.singleton_nonempty _⟩ (liftTermSet I) = 0 := by
  rw [starSVec_apply]
  have hinter : (liftTermSet I).1 ∩ ({Fin.last n} : Finset (Fin (n + 1))) = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro hI rfl; exact last_notMem_liftTermSet I hI
  simp only [hinter, Finset.card_empty, Nat.cast_zero, Finset.card_singleton, Nat.not_ofNat_le_one,
    false_and, ↓reduceIte, sub_zero]

private lemma starSVec_singleton_last_at_insert {n : ℕ} (I : TermSet n) :
    starSVec (n + 1) ⟨{Fin.last n}, Finset.singleton_nonempty _⟩
      ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩ = 1 := by
  rw [starSVec_apply]
  have hinter : insert (Fin.last n) (liftTermSet I).1 ∩
      ({Fin.last n} : Finset (Fin (n + 1))) = {Fin.last n} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Or.inl h, h⟩⟩
  simp only [hinter, Finset.card_singleton, Nat.cast_one, Nat.not_ofNat_le_one, false_and,
    ↓reduceIte, sub_zero]

private lemma starSVec_singleton_last_at_last (n : ℕ) :
    starSVec (n + 1) ⟨{Fin.last n}, Finset.singleton_nonempty _⟩
      ⟨{Fin.last n}, Finset.singleton_nonempty _⟩ = 1 := by
  rw [starSVec_apply]; simp

private lemma starSVec_insert_last_at_lift {n : ℕ} (J I : TermSet n) :
    starSVec (n + 1) ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩
      (liftTermSet I) = ((I.1 ∩ J.1).card : ℝ) := by
  rw [starSVec_apply]
  have hinter : (liftTermSet I).1 ∩ insert (Fin.last n) (liftTermSet J).1 =
      (liftTermSet I).1 ∩ (liftTermSet J).1 := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨hI, hx⟩ ↦ ⟨hI, hx.elim (fun h ↦ False.elim (last_notMem_liftTermSet I (h ▸ hI)))
      id⟩, fun ⟨hI, hJ⟩ ↦ ⟨hI, Or.inr hJ⟩⟩
  have hnsub : ¬ insert (Fin.last n) (liftTermSet J).1 ⊆ (liftTermSet I).1 := fun hsub ↦
    last_notMem_liftTermSet I (hsub (Finset.mem_insert_self _ _))
  simp only [hinter, inter_liftTermSet_card, hnsub, and_false, ↓reduceIte, sub_zero]

private lemma starSVec_insert_last_at_insert {n : ℕ} (J I : TermSet n) :
    starSVec (n + 1) ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩
      ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩ =
      ((I.1 ∩ J.1).card : ℝ) + 1 - if J.1 ⊆ I.1 then 1 else 0 := by
  rw [starSVec_apply]
  have hinter : insert (Fin.last n) (liftTermSet I).1 ∩
      insert (Fin.last n) (liftTermSet J).1 =
      insert (Fin.last n) ((liftTermSet I).1 ∩ (liftTermSet J).1) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
  have hnl_inter : Fin.last n ∉ (liftTermSet I).1 ∩ (liftTermSet J).1 := fun h ↦
    last_notMem_liftTermSet I (Finset.mem_inter.mp h).1
  have hcard_inter : (insert (Fin.last n) (liftTermSet I).1 ∩
      insert (Fin.last n) (liftTermSet J).1).card = (I.1 ∩ J.1).card + 1 := by
    rw [hinter, Finset.card_insert_of_notMem hnl_inter, inter_liftTermSet_card]
  have hcard_J : 2 ≤ (insert (Fin.last n) (liftTermSet J).1).card := by
    rw [Finset.card_insert_of_notMem (last_notMem_liftTermSet J), liftTermSet_val, Finset.card_map]
    have := Finset.Nonempty.card_pos J.2
    omega
  have hsub : insert (Fin.last n) (liftTermSet J).1 ⊆ insert (Fin.last n) (liftTermSet I).1 ↔
      J.1 ⊆ I.1 := by
    rw [← liftTermSet_subset_iff J I]
    exact ⟨fun h x hx ↦ (Finset.mem_insert.mp (h (Finset.mem_insert_of_mem hx))).elim
      (fun h' ↦ False.elim (last_notMem_liftTermSet J (h' ▸ hx))) id,
      fun h x hx ↦ (Finset.mem_insert.mp hx).elim (fun h' ↦ h' ▸ Finset.mem_insert_self _ _)
        (fun hxJ ↦ Finset.mem_insert_of_mem (h hxJ))⟩
  rw [hcard_inter, Nat.cast_add, Nat.cast_one]
  simp only [hcard_J, true_and, hsub]

private lemma starSVec_insert_last_diff {n : ℕ} (J I : TermSet n) :
    starSVec (n + 1) ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩
        ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩ -
      starSVec (n + 1) ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩
        (liftTermSet I) -
      starSVec (n + 1) ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩
        ⟨{Fin.last n}, Finset.singleton_nonempty _⟩ =
      if J.1 ⊆ I.1 then -1 else 0 := by
  rw [starSVec_insert_last_at_insert, starSVec_insert_last_at_lift, starSVec_insert_last_at_last]
  split_ifs <;> ring

private lemma linearIndependent_facetLift_block_gen {n : ℕ} {ι : Type*} [Finite ι]
    (r : ι → SVec n) (hr : LinearIndependent ℝ r) :
    LinearIndependent ℝ
      (Sum.elim (fun j : ι ↦ zeroLiftSVec (r j))
        (Sum.elim
          (fun J : TermSet n ↦
            starSVec (n + 1) ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩)
          (fun _ : Unit ↦
            starSVec (n + 1) ⟨{Fin.last n}, Finset.singleton_nonempty _⟩))) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let a : ι → ℝ := fun j ↦ g (Sum.inl j)
  let b : TermSet n → ℝ := fun J ↦ g (Sum.inr (Sum.inl J))
  let c : ℝ := g (Sum.inr (Sum.inr ()))
  have hsum : ∀ K : TermSet (n + 1),
      (∑ j : ι, a j * zeroLiftSVec (r j) K) +
        (∑ J : TermSet n, b J * starSVec (n + 1)
          ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩ K) +
        c * starSVec (n + 1) ⟨{Fin.last n}, Finset.singleton_nonempty _⟩ K = 0 := by
    intro K
    have hK := congrFun hg K
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hK
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hK
    simp only [Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr] at hK
    linarith
  have hlast : (∑ J : TermSet n, b J) + c = 0 := by
    have h := hsum ⟨{Fin.last n}, Finset.singleton_nonempty _⟩
    simp only [zeroLiftSVec_singleton_last, mul_zero, Finset.sum_const_zero, zero_add,
      starSVec_insert_last_at_last, mul_one, starSVec_singleton_last_at_last] at h
    exact h
  have htri : ∀ I : TermSet n, ∑ J : TermSet n, (if J.1 ⊆ I.1 then b J else 0) = 0 := by
    intro I
    have h1 := hsum ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩
    have h2 := hsum (liftTermSet I)
    have h3 := hsum ⟨{Fin.last n}, Finset.singleton_nonempty _⟩
    simp only [zeroLiftSVec_insert_last, starSVec_singleton_last_at_insert, mul_one] at h1
    simp only [zeroLiftSVec_liftTermSet, starSVec_singleton_last_at_lift, mul_zero, add_zero] at h2
    simp only [zeroLiftSVec_singleton_last, mul_zero, Finset.sum_const_zero, zero_add,
      starSVec_singleton_last_at_last, mul_one] at h3
    have hsub :
        (∑ J : TermSet n, b J * (if J.1 ⊆ I.1 then (-1 : ℝ) else 0)) =
          (∑ J : TermSet n, b J * starSVec (n + 1)
            ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩
            ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩) -
          (∑ J : TermSet n, b J * starSVec (n + 1)
            ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩
            (liftTermSet I)) -
          (∑ J : TermSet n, b J * starSVec (n + 1)
            ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩
            ⟨{Fin.last n}, Finset.singleton_nonempty _⟩) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [← starSVec_insert_last_diff J I]
      ring
    have hneg : (∑ J : TermSet n, b J * (if J.1 ⊆ I.1 then (-1 : ℝ) else 0)) =
        - ∑ J : TermSet n, (if J.1 ⊆ I.1 then b J else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      split_ifs <;> ring
    linarith
  have hb : ∀ J : TermSet n, b J = 0 := by
    suffices h : ∀ m : ℕ, ∀ I : TermSet n, I.1.card = m → b I = 0 from
      fun J ↦ h J.1.card J rfl
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro I hcard
      have hI := htri I
      rw [Finset.sum_eq_single I] at hI
      · simpa using hI
      · intro J _ hne
        split_ifs with hsub
        · have hlt : J.1.card < m := by
            rw [← hcard]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hsub, fun heq ↦ hne (Subtype.ext heq)⟩)
          exact ih J.1.card hlt J rfl
        · rfl
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hc : c = 0 := by
    simp only [hb, Finset.sum_const_zero, zero_add] at hlast
    exact hlast
  have ha : ∀ j : ι, a j = 0 := by
    rw [Fintype.linearIndependent_iff] at hr
    refine hr a ?_
    ext I
    have h := hsum (liftTermSet I)
    simp only [hb, hc, zero_mul, Finset.sum_const_zero, add_zero, zeroLiftSVec_liftTermSet] at h
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  rintro (j | J | ⟨⟩)
  · exact ha j
  · exact hb J
  · exact hc

/-- Block-rank lifting lemma: extending a linearly independent family `r : Fin k → SVec n` by
zero-lifting and adding the star vectors $S^{J \cup \{n+1\}}$ and $S^{\{n+1\}}$ yields a
linearly independent family in `SVec (n + 1)`. -/
theorem linearIndependent_facetLift_block {n k : ℕ} (r : Fin k → SVec n)
    (hr : LinearIndependent ℝ r) :
    LinearIndependent ℝ
      (Sum.elim (fun j : Fin k ↦ zeroLiftSVec (r j))
        (Sum.elim
          (fun J : TermSet n ↦
            starSVec (n + 1) ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩)
          (fun _ : Unit ↦
            starSVec (n + 1) ⟨{Fin.last n}, Finset.singleton_nonempty _⟩))) :=
  linearIndependent_facetLift_block_gen r hr

/-- The $2^n - 1$ star-graph $S$-vectors `starSVec n` are linearly independent in `SVec n`. -/
theorem linearIndependent_starSVec (n : ℕ) : LinearIndependent ℝ (starSVec n) := by
  induction n with
  | zero =>
    have : IsEmpty (TermSet 0) := ⟨fun I ↦ by
      rcases I.2 with ⟨i, _⟩
      exact Fin.elim0 i⟩
    exact linearIndependent_empty_type
  | succ n ih =>
    have hcomp :
        starSVec (n + 1) ∘ termSetSuccEquiv n =
          Sum.elim (fun J : TermSet n ↦ zeroLiftSVec (starSVec n J))
            (Sum.elim
              (fun J : TermSet n ↦
                starSVec (n + 1)
                  ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩)
              (fun _ : Unit ↦
                starSVec (n + 1) ⟨{Fin.last n}, Finset.singleton_nonempty _⟩)) := by
      funext x
      rcases x with J | J | u
      · exact starSVec_liftTermSet n J
      · rfl
      · cases u; rfl
    have hli := linearIndependent_facetLift_block_gen (starSVec n) ih
    rw [← hcomp] at hli
    have hli' := hli.comp (termSetSuccEquiv n).symm (termSetSuccEquiv n).symm.injective
    have hfun : (starSVec (n + 1) ∘ termSetSuccEquiv n) ∘ (termSetSuccEquiv n).symm =
        starSVec (n + 1) := by
      funext J; simp
    rwa [hfun] at hli'

/-- The square matrix $A^n$ whose rows are the star-graph $S$-vectors `starSVec n J`. -/
def starMatrix (n : ℕ) : Matrix (TermSet n) (TermSet n) ℝ :=
  fun J I ↦ starSVec n J I

/-- Entry formula for `starMatrix`. -/
@[simp] theorem starMatrix_apply (n : ℕ) (J I : TermSet n) :
    starMatrix n J I = starSVec n J I := by rfl

private lemma det_neg_subset_matrix (n : ℕ) :
    Matrix.det (Matrix.of fun J I : TermSet n ↦ if J.1 ⊆ I.1 then (-1 : ℝ) else 0) =
      (-1 : ℝ) ^ (2 ^ n - 1) := by
  classical
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (TermSet n))]
  · simp [card_termSet n]
  · intro σ _ hne
    suffices hzero : (∏ J : TermSet n, if (σ J).1 ⊆ J.1 then (-1 : ℝ) else 0) = 0 by
      simp only [Matrix.of_apply]
      rw [hzero, smul_zero]
    by_contra hnz
    have hsub : ∀ J : TermSet n, (σ J).1 ⊆ J.1 := by
      intro J
      by_contra hns
      apply hnz
      exact Finset.prod_eq_zero (Finset.mem_univ J) (by simp [hns])
    have hcard_le : ∀ J : TermSet n, (σ J).1.card ≤ J.1.card := fun J ↦
      Finset.card_le_card (hsub J)
    have hsum_eq : ∑ J : TermSet n, (σ J).1.card = ∑ J : TermSet n, J.1.card :=
      Equiv.sum_comp σ (fun J : TermSet n ↦ J.1.card)
    have hcard_eq : ∀ J : TermSet n, (σ J).1.card = J.1.card := fun J ↦
      (Finset.sum_eq_sum_iff_of_le (fun K _ ↦ hcard_le K)).mp hsum_eq J (Finset.mem_univ J)
    apply hne
    exact Equiv.ext fun J ↦ Subtype.ext (Finset.eq_of_subset_of_card_le (hsub J) (hcard_eq J).ge)
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Exact determinant of the star-graph matrix $A^n$: $\det(A^n) = (-1)^{n+1}$ for all
$n \ge 1$. -/
theorem det_starMatrix (n : ℕ) (hn : 1 ≤ n) :
    Matrix.det (starMatrix n) = (-1 : ℝ) ^ (n + 1) := by
  classical
  induction n, hn using Nat.le_induction with
  | base =>
    let I0 : TermSet 1 := ⟨{0}, Finset.singleton_nonempty _⟩
    let : Unique (TermSet 1) :=
      { default := I0
        uniq := fun I ↦ by
          apply Subtype.ext; ext x
          have hx : x = 0 := Fin.eq_zero x
          subst hx
          rcases I.2 with ⟨y, hy⟩
          have hy0 : y = 0 := Fin.eq_zero y
          subst hy0
          simp [I0, hy] }
    rw [Matrix.det_unique]
    change starMatrix 1 I0 I0 = (-1 : ℝ) ^ (1 + 1)
    simp [starMatrix_apply, starSVec_apply, I0]
  | succ n hn ih =>
    let e := termSetSuccEquiv n
    have hsub : Matrix.det (starMatrix (n + 1)) =
        Matrix.det ((starMatrix (n + 1)).submatrix e e) :=
      (Matrix.det_submatrix_equiv_self e (starMatrix (n + 1))).symm
    rw [hsub]
    let M : Matrix (TermSet n ⊕ (TermSet n ⊕ Unit)) (TermSet n ⊕ (TermSet n ⊕ Unit)) ℝ :=
      (starMatrix (n + 1)).submatrix e e
    have hM11 : ∀ J I : TermSet n, M (Sum.inl J) (Sum.inl I) = starMatrix n J I := fun J I ↦ by
      simp only [M, e, Matrix.submatrix_apply, termSetSuccEquiv_inl, starMatrix_apply,
        starSVec_liftTermSet, zeroLiftSVec_liftTermSet]
    have hM12 : ∀ J I : TermSet n,
        M (Sum.inl J) (Sum.inr (Sum.inl I)) = starMatrix n J I := fun J I ↦ by
      simp only [M, e, Matrix.submatrix_apply, termSetSuccEquiv_inl, termSetSuccEquiv_inr_inl,
        starMatrix_apply, starSVec_liftTermSet, zeroLiftSVec_insert_last]
    have hM13 : ∀ J : TermSet n, M (Sum.inl J) (Sum.inr (Sum.inr ())) = 0 := fun J ↦ by
      simp only [M, e, Matrix.submatrix_apply, termSetSuccEquiv_inl, termSetSuccEquiv_inr_inr,
        starMatrix_apply, starSVec_liftTermSet, zeroLiftSVec_singleton_last]
    have hM21 : ∀ J I : TermSet n,
        M (Sum.inr (Sum.inl J)) (Sum.inl I) = ((I.1 ∩ J.1).card : ℝ) := fun J I ↦ by
      simp only [M, e, Matrix.submatrix_apply, termSetSuccEquiv_inr_inl, termSetSuccEquiv_inl,
        starMatrix_apply, starSVec_insert_last_at_lift]
    have hM23 : ∀ J : TermSet n, M (Sum.inr (Sum.inl J)) (Sum.inr (Sum.inr ())) = 1 := fun J ↦ by
      simp only [M, e, Matrix.submatrix_apply, termSetSuccEquiv_inr_inl, termSetSuccEquiv_inr_inr,
        starMatrix_apply, starSVec_insert_last_at_last]
    have hM31 : ∀ I : TermSet n, M (Sum.inr (Sum.inr ())) (Sum.inl I) = 0 := fun I ↦ by
      simp only [M, e, Matrix.submatrix_apply, termSetSuccEquiv_inr_inr, termSetSuccEquiv_inl,
        starMatrix_apply, starSVec_singleton_last_at_lift]
    have hM32 : ∀ I : TermSet n, M (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl I)) = 1 := fun I ↦ by
      simp only [M, e, Matrix.submatrix_apply, termSetSuccEquiv_inr_inr, termSetSuccEquiv_inr_inl,
        starMatrix_apply, starSVec_singleton_last_at_insert]
    have hM33 : M (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) = 1 := by
      simp only [M, e, Matrix.submatrix_apply, termSetSuccEquiv_inr_inr, starMatrix_apply,
        starSVec_singleton_last_at_last]
    let U₁ : Matrix (TermSet n ⊕ (TermSet n ⊕ Unit)) (TermSet n ⊕ (TermSet n ⊕ Unit)) ℝ :=
      Matrix.fromBlocks (1 : Matrix (TermSet n) (TermSet n) ℝ)
        (Matrix.of fun J x ↦ match x with
          | Sum.inl I => if J = I then (-1 : ℝ) else 0
          | Sum.inr () => 0)
        0 1
    let U₂ : Matrix (TermSet n ⊕ (TermSet n ⊕ Unit)) (TermSet n ⊕ (TermSet n ⊕ Unit)) ℝ :=
      Matrix.fromBlocks (1 : Matrix (TermSet n) (TermSet n) ℝ) 0 0
        (Matrix.fromBlocks (1 : Matrix (TermSet n) (TermSet n) ℝ) 0
          (Matrix.of fun _ _ ↦ (-1 : ℝ)) 1)
    have hdetU₁ : Matrix.det U₁ = 1 := by simp [U₁]
    have hdetU₂ : Matrix.det U₂ = 1 := by simp [U₂]
    let D : Matrix (TermSet n) (TermSet n) ℝ :=
      Matrix.of fun J I ↦ ((I.1 ∩ J.1).card : ℝ)
    let T : Matrix (TermSet n) (TermSet n) ℝ :=
      Matrix.of fun J I ↦ if J.1 ⊆ I.1 then (-1 : ℝ) else 0
    let Mtilde : Matrix (TermSet n ⊕ (TermSet n ⊕ Unit)) (TermSet n ⊕ (TermSet n ⊕ Unit)) ℝ :=
      Matrix.fromBlocks (starMatrix n) 0
        (Matrix.of fun x I ↦ match x with | Sum.inl J => D J I | Sum.inr () => 0)
        (Matrix.fromBlocks T (Matrix.of fun _ _ ↦ (1 : ℝ)) 0 1)
    have hmul : M * U₁ * U₂ = Mtilde := by
      ext x y
      simp only [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [Fintype.sum_unique]
      rcases x with J | J | u
      · rcases y with I | I | v
        · simp [U₁, U₂, Mtilde, hM11, Matrix.one_apply]
        · simp [U₁, U₂, Mtilde, hM11, hM12, hM13, Matrix.one_apply]
        · cases v; simp [U₁, U₂, Mtilde, hM13, Matrix.one_apply]
      · rcases y with I | I | v
        · simp [U₁, U₂, Mtilde, D, hM21, Matrix.one_apply]
        · simp only [U₁, U₂, Mtilde, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
            Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, mul_neg,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add, add_zero,
            Finset.sum_const_zero, Sum.inl.injEq, reduceCtorEq]
          have hd := starSVec_insert_last_diff J I
          have h21 : M (Sum.inr (Sum.inl J)) (Sum.inl I) =
              starSVec (n + 1) ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩
                (liftTermSet I) := by
            simp only [M, e, Matrix.submatrix_apply, termSetSuccEquiv_inr_inl,
              termSetSuccEquiv_inl, starMatrix_apply]
          have h22 : M (Sum.inr (Sum.inl J)) (Sum.inr (Sum.inl I)) =
              starSVec (n + 1) ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩
                ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩ := by
            simp only [M, e, Matrix.submatrix_apply, termSetSuccEquiv_inr_inl, starMatrix_apply]
          have h23 : M (Sum.inr (Sum.inl J)) (Sum.inr (Sum.inr ())) =
              starSVec (n + 1) ⟨insert (Fin.last n) (liftTermSet J).1, Finset.insert_nonempty _ _⟩
                ⟨{Fin.last n}, Finset.singleton_nonempty _⟩ := by
            simp only [M, e, Matrix.submatrix_apply, termSetSuccEquiv_inr_inl,
              termSetSuccEquiv_inr_inr, starMatrix_apply]
          change -M (Sum.inr (Sum.inl J)) (Sum.inl I) +
              M (Sum.inr (Sum.inl J)) (Sum.inr (Sum.inl I)) +
              -M (Sum.inr (Sum.inl J)) (Sum.inr (Sum.inr ())) =
            if J.1 ⊆ I.1 then -1 else 0
          rw [h21, h22, h23]
          linarith
        · cases v; simp [U₁, U₂, Mtilde, hM23, Matrix.one_apply]
      · cases u
        rcases y with I | I | v
        · simp [U₁, U₂, Mtilde, hM31, Matrix.one_apply]
        · simp [U₁, U₂, Mtilde, hM31, hM32, hM33, Matrix.one_apply]
        · cases v; simp [U₁, U₂, Mtilde, hM33, Matrix.one_apply]
    have hdetM : Matrix.det M = Matrix.det Mtilde := by
      have h1 : Matrix.det (M * U₁ * U₂) = Matrix.det M * Matrix.det U₁ * Matrix.det U₂ := by
        rw [Matrix.det_mul, Matrix.det_mul]
      rw [hmul, hdetU₁, hdetU₂, mul_one, mul_one] at h1
      exact h1.symm
    have hdetMtilde : Matrix.det Mtilde = Matrix.det (starMatrix n) * Matrix.det T := by
      simp [Mtilde]
    have hodd : Odd (2 ^ n - 1) := by
      have heven : Even (2 ^ n) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [Nat.add_comm, pow_succ]
        exact ⟨2 ^ k, by ring⟩
      obtain ⟨m, hm⟩ := heven
      have hmpos : 1 ≤ m := by have := Nat.two_pow_pos n; omega
      exact ⟨m - 1, by omega⟩
    rw [hdetM, hdetMtilde, ih, det_neg_subset_matrix n, hodd.neg_one_pow]
    ring

/-- The determinant of $A^n$ has absolute value $1$ for all $n \ge 1$. -/
theorem det_starMatrix_abs (n : ℕ) (hn : 1 ≤ n) : |Matrix.det (starMatrix n)| = 1 := by
  rw [det_starMatrix n hn, abs_pow, abs_neg, abs_one, one_pow]

private lemma sum_two_pow_testBit (n : ℕ) :
    ∀ m < 2 ^ n, (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m.testBit i.1), 2 ^ i.1) = m := by
  induction n with
  | zero =>
    intro m hm
    have : m = 0 := by omega
    subst this; simp
  | succ n ih =>
    intro m hm
    have hdiv : m / 2 < 2 ^ n := by rw [pow_succ] at hm; omega
    have hsplit :
        (∑ i : Fin (n + 1), if m.testBit i.1 then 2 ^ i.1 else 0) =
          (if m.testBit 0 then 1 else 0) +
            2 * ∑ j : Fin n, if (m / 2).testBit j.1 then 2 ^ j.1 else 0 := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, Nat.testBit_succ, pow_succ']
      split_ifs <;> ring
    rw [Finset.sum_filter, hsplit]
    have hih := ih (m / 2) hdiv
    rw [Finset.sum_filter] at hih
    rw [hih, Nat.testBit_zero]
    have hmod : (if decide (m % 2 = 1) = true then 1 else 0) = m % 2 := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    rw [hmod]
    omega

private lemma testBit_sum_two_pow (n : ℕ) :
    ∀ (S : Finset (Fin n)) (j : Fin n),
      (∑ i ∈ S, 2 ^ i.1).testBit j.1 = decide (j ∈ S) := by
  induction n with
  | zero => intro _ j; exact Fin.elim0 j
  | succ n ih =>
    intro S j
    let S' : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.succ ∈ S
    have hsum :
        (∑ i ∈ S, 2 ^ i.1) = (if (0 : Fin (n + 1)) ∈ S then 1 else 0) + 2 * ∑ k ∈ S', 2 ^ k.1 := by
      have hite : (∑ i ∈ S, 2 ^ i.1) = ∑ i : Fin (n + 1), if i ∈ S then 2 ^ i.1 else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hite, Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.val_succ, pow_succ']
    rw [hsum]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.val_zero, Nat.testBit_zero]
      by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [h0, Nat.add_mul_mod_self_left]
    | succ k =>
      rw [Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if (0 : Fin (n + 1)) ∈ S then 1 else 0) + 2 * ∑ x ∈ S', 2 ^ x.1) / 2 =
          ∑ x ∈ S', 2 ^ x.1 := by split_ifs <;> omega
      rw [hdiv, ih S' k]
      simp [S']

private lemma sum_two_pow_univ (n : ℕ) : (∑ i : Fin n, 2 ^ i.1) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

private lemma sum_two_pow_lt (n : ℕ) (S : Finset (Fin n)) :
    (∑ i ∈ S, 2 ^ i.1) < 2 ^ n := by
  have hle : (∑ i ∈ S, 2 ^ i.1) ≤ ∑ i : Fin n, 2 ^ i.1 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hall := sum_two_pow_univ n
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

/-- Explicit bitmask equivalence `Fin (2^n - 1) ≃ TermSet n`, which is a linear extension of
subset inclusion (`J ⊆ I → symm J ≤ symm I`). -/
def termSetBitmaskEquiv (n : ℕ) : Fin (2 ^ n - 1) ≃ TermSet n where
  toFun k :=
    ⟨Finset.univ.filter fun i : Fin n ↦ (k.1 + 1).testBit i.1, by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hlt : k.1 + 1 < 2 ^ n := by
        have := k.2; have := Nat.one_le_two_pow (n := n); omega
      have hsum := sum_two_pow_testBit n (k.1 + 1) hlt
      rw [hemp, Finset.sum_empty] at hsum
      omega⟩
  invFun I :=
    ⟨(∑ i ∈ I.1, 2 ^ i.1) - 1, by
      have hlt := sum_two_pow_lt n I.1
      rcases I.2 with ⟨i₀, hi₀⟩
      have hge1 : 1 ≤ ∑ i ∈ I.1, 2 ^ i.1 := by
        have h1 : 1 ≤ 2 ^ i₀.1 := Nat.one_le_two_pow
        have h2 : 2 ^ i₀.1 ≤ ∑ i ∈ I.1, 2 ^ i.1 :=
          Finset.single_le_sum (f := fun i : Fin n ↦ 2 ^ i.1) (fun _ _ ↦ Nat.zero_le _) hi₀
        omega
      omega⟩
  left_inv k := by
    apply Fin.ext
    have hlt : k.1 + 1 < 2 ^ n := by
      have := k.2; have := Nat.one_le_two_pow (n := n); omega
    have hsum := sum_two_pow_testBit n (k.1 + 1) hlt
    change (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ (k.1 + 1).testBit i.1, 2 ^ i.1) - 1 = k.1
    rw [hsum]; omega
  right_inv I := by
    apply Subtype.ext; ext j
    rcases I.2 with ⟨i₀, hi₀⟩
    have hge1 : 1 ≤ ∑ i ∈ I.1, 2 ^ i.1 := by
      have h1 : 1 ≤ 2 ^ i₀.1 := Nat.one_le_two_pow
      have h2 : 2 ^ i₀.1 ≤ ∑ i ∈ I.1, 2 ^ i.1 :=
        Finset.single_le_sum (f := fun i : Fin n ↦ 2 ^ i.1) (fun _ _ ↦ Nat.zero_le _) hi₀
      omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.sub_add_cancel hge1, testBit_sum_two_pow n I.1 j]
    simp

/-- `termSetBitmaskEquiv` is a linear extension of subset inclusion. -/
theorem termSetBitmaskEquiv_symm_mono {n : ℕ} {J I : TermSet n} (h : J.1 ⊆ I.1) :
    (termSetBitmaskEquiv n).symm J ≤ (termSetBitmaskEquiv n).symm I := by
  change (∑ i ∈ J.1, 2 ^ i.1) - 1 ≤ (∑ i ∈ I.1, 2 ^ i.1) - 1
  exact Nat.sub_le_sub_right (Finset.sum_le_sum_of_subset h) 1

/-- The star-graph matrix $A^n$ indexed by `Fin (2^n - 1)` under the bitmask linear extension
of subset inclusion. -/
def starMatrixOrdered (n : ℕ) : Matrix (Fin (2 ^ n - 1)) (Fin (2 ^ n - 1)) ℝ :=
  (starMatrix n).submatrix (termSetBitmaskEquiv n) (termSetBitmaskEquiv n)

/-- Exact determinant of the ordered star-graph matrix:
$\det(A^n_{\mathrm{ord}}) = (-1)^{n+1}$ for all $n \ge 1$. -/
theorem det_starMatrixOrdered (n : ℕ) (hn : 1 ≤ n) :
    Matrix.det (starMatrixOrdered n) = (-1 : ℝ) ^ (n + 1) := by
  rw [starMatrixOrdered, Matrix.det_submatrix_equiv_self, det_starMatrix n hn]

/-! ### Proposition 1: Full dimensionality of $H_n$ -/

/-- The linear span of the holographic entropy cone $H_n$ is the entire ambient space
$\mathbb{R}^{2^n - 1}$. -/
theorem hecCone_linearSpan_eq_top (n : ℕ) : (hecCone n).linearSpan = ⊤ := by
  rcases n with _ | n
  · rw [eq_top_iff]
    intro S _
    have hS : S = 0 := funext fun I ↦ by rcases I.2 with ⟨i, _⟩; exact Fin.elim0 i
    rw [hS]
    exact zero_mem _
  · have hle : Submodule.span ℝ (Set.range (starSVec (n + 1))) ≤ (hecCone (n + 1)).linearSpan := by
      rw [PointedCone.linearSpan_def]
      refine Submodule.span_mono ?_
      rintro _ ⟨J, rfl⟩
      exact starSVec_mem_hecCone (n + 1) J
    have : Nonempty (TermSet (n + 1)) := ⟨⟨{0}, Finset.singleton_nonempty _⟩⟩
    have htop : Submodule.span ℝ (Set.range (starSVec (n + 1))) = ⊤ :=
      (linearIndependent_starSVec (n + 1)).span_eq_top_of_card_eq_finrank (by simp)
    exact top_unique (htop ▸ hle)

/-- The holographic entropy cone $H_n$ has dimension $2^n - 1$. -/
theorem finrank_hecCone_linearSpan (n : ℕ) :
    Module.finrank ℝ (hecCone n).linearSpan = 2 ^ n - 1 := by
  rw [hecCone_linearSpan_eq_top, finrank_top, Module.finrank_pi_fintype]
  simp [card_termSet]

/-! ### Bell pairs and complete descriptions of $H_1$ and $H_2$ (Section 2.2) -/

/-- Edge-weight vector of the $(u, v)$ Bell pair in $K_{n+1}$: weight $1$ on edge $s(u, v)$ and
$0$ on all other edges. -/
def bellPairWeight {n : ℕ} (u v : Fin (n + 1)) (_huv : u ≠ v) : Weight (n + 1) :=
  fun e ↦ if e.1 = s(u, v) then 1 else 0

/-- Evaluation formula for `bellPairWeight`. -/
@[simp] theorem bellPairWeight_apply {n : ℕ} (u v : Fin (n + 1)) (huv : u ≠ v)
    (e : Edge (n + 1)) :
    bellPairWeight u v huv e = if e.1 = s(u, v) then 1 else 0 := by rfl

/-- The $S$-vector of the $(u, v)$ Bell pair: $1$ if $u$ and $v$ are separated by $I$, and
$0$ otherwise. -/
def bellPairSVec {n : ℕ} (u v : Fin (n + 1)) (_huv : u ≠ v) : SVec n :=
  fun I ↦ if (u ∈ (liftTermSet I).1) ≠ (v ∈ (liftTermSet I).1) then 1 else 0

/-- Evaluation formula for `bellPairSVec`. -/
@[simp] theorem bellPairSVec_apply {n : ℕ} (u v : Fin (n + 1)) (huv : u ≠ v) (I : TermSet n) :
    bellPairSVec u v huv I =
      if (u ∈ (liftTermSet I).1) ≠ (v ∈ (liftTermSet I).1) then 1 else 0 := by rfl

private lemma isCutFor_succ_iff {n : ℕ} (I : TermSet n) (W : Finset (Fin (n + 1))) :
    IsCutFor (Nat.lt_succ_self n) I W ↔ W = (liftTermSet I).1 := by
  constructor
  · intro hW
    ext x
    by_cases hx : x.1 < n
    · let i : Fin n := ⟨x.1, hx⟩
      have hti : termVert (Nat.lt_succ_self n) i = x := Fin.ext (by rw [termVert_val])
      have hci : i.castSucc = x := Fin.ext rfl
      have hmemW : x ∈ W ↔ i ∈ I.1 := hti ▸ hW.2 i
      have hmemL : x ∈ (liftTermSet I).1 ↔ i ∈ I.1 := by
        simp only [liftTermSet_val, Finset.mem_map, Fin.castSuccEmb_apply]
        exact ⟨fun ⟨j, hj, hji⟩ ↦ (Fin.castSucc_injective n (hji.trans hci.symm)) ▸ hj,
          fun hi ↦ ⟨i, hi, hci⟩⟩
      exact hmemW.trans hmemL.symm
    · have hxs : x = sinkVert (Nat.succ_pos n) := Fin.ext (by simp; omega)
      have hxl : x = Fin.last n := Fin.ext (by simp; omega)
      rw [hxs, iff_of_false hW.1]
      rw [← hxs, hxl]
      exact last_notMem_liftTermSet I
  · rintro rfl
    refine ⟨?_, fun i ↦ ?_⟩
    · have hs : sinkVert (Nat.succ_pos n) = Fin.last n := Fin.ext (by simp)
      rw [hs]; exact last_notMem_liftTermSet I
    · have ht : termVert (Nat.lt_succ_self n) i = i.castSucc := Fin.ext (by rw [termVert_val]; rfl)
      rw [ht, liftTermSet_val, Finset.mem_map]
      simp

/-- The $(u, v)$ Bell pair weight realizes `bellPairSVec u v huv` in $K_{n+1}$. -/
theorem bellPairSVec_isValidPair {n : ℕ} (u v : Fin (n + 1)) (huv : u ≠ v) :
    IsValidPair (Nat.lt_succ_self n) (bellPairSVec u v huv) (bellPairWeight u v huv) := by
  refine (isValidPair_iff (Nat.lt_succ_self n) _ _).mpr ⟨fun e ↦ ?_, ?_⟩
  · rw [bellPairWeight_apply]; split_ifs <;> norm_num
  · ext I
    rw [bellPairSVec_apply, sVecOfWeight_apply]
    have hmin : minCutWeight (Nat.lt_succ_self n) (bellPairWeight u v huv) I =
        cutWeight (bellPairWeight u v huv) (liftTermSet I).1 := by
      apply le_antisymm
      · exact minCutWeight_le _ _ ((isCutFor_succ_iff I _).mpr rfl)
      · rw [le_minCutWeight_iff]
        intro W hW
        rw [(isCutFor_succ_iff I W).mp hW]
    rw [hmin, cutWeight_eq_sum_indicator]
    rw [Finset.sum_eq_single (mkEdge huv)]
    · simp [bellPairWeight_apply, crossesCut_mkEdge]
    · intro e _ hne
      have hval : e.1 ≠ s(u, v) := fun heq ↦ hne (Subtype.ext (heq.trans (mkEdge_val huv).symm))
      simp [bellPairWeight_apply, hval]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Every Bell pair $S$-vector belongs to the holographic entropy cone $H_n$. -/
theorem bellPairSVec_mem_hecCone {n : ℕ} (u v : Fin (n + 1)) (huv : u ≠ v) :
    bellPairSVec u v huv ∈ hecCone n :=
  mem_hecCone_iff.mpr ⟨n + 1, Nat.lt_succ_self n,
    (isRealizableIn_iff _ _).mpr ⟨bellPairWeight u v huv, bellPairSVec_isValidPair u v huv⟩⟩

/-- The unique non-empty subset $\{0\} \subseteq [1]$. -/
def termSetOne0 : TermSet 1 := ⟨{0}, Finset.singleton_nonempty _⟩

/-- Characterization of $H_1$: $S \in H_1$ iff $S_{\{0\}} \ge 0$. -/
theorem mem_hecCone_one_iff {S : SVec 1} : S ∈ hecCone 1 ↔ 0 ≤ S termSetOne0 := by
  constructor
  · intro hS; exact hecCone_nonneg hS termSetOne0
  · intro h0
    have hS : S = S termSetOne0 • bellPairSVec (n := 1) 0 1 (by decide) := by
      ext I
      have hI : I = termSetOne0 := by
        apply Subtype.ext; ext x
        have hx : x = 0 := Fin.eq_zero x
        subst hx
        rcases I.2 with ⟨y, hy⟩
        have hy0 : y = 0 := Fin.eq_zero y
        subst hy0
        simp [termSetOne0, hy]
      subst hI
      have hb : bellPairSVec (n := 1) 0 1 (by decide) termSetOne0 = 1 := by
        simp [bellPairSVec_apply, termSetOne0, liftTermSet_val]
      rw [Pi.smul_apply, smul_eq_mul, hb, mul_one]
    rw [hS]
    exact (hecCone 1).smul_mem h0 (bellPairSVec_mem_hecCone (n := 1) 0 1 (by decide))

/-- The singleton terminal subset $\{0\} \subseteq [2]$. -/
def termSetTwo0 : TermSet 2 := ⟨{0}, Finset.singleton_nonempty _⟩

/-- The singleton terminal subset $\{1\} \subseteq [2]$. -/
def termSetTwo1 : TermSet 2 := ⟨{1}, Finset.singleton_nonempty _⟩

/-- The full terminal subset $\{0, 1\} \subseteq [2]$. -/
def termSetTwo01 : TermSet 2 := ⟨{0, 1}, by simp⟩

private lemma termSetTwo_cases (I : TermSet 2) :
    I = termSetTwo0 ∨ I = termSetTwo1 ∨ I = termSetTwo01 := by
  by_cases h0 : (0 : Fin 2) ∈ I.1 <;> by_cases h1 : (1 : Fin 2) ∈ I.1
  · right; right; apply Subtype.ext; ext x; fin_cases x <;> simp [termSetTwo01, h0, h1]
  · left; apply Subtype.ext; ext x; fin_cases x <;> simp [termSetTwo0, h0, h1]
  · right; left; apply Subtype.ext; ext x; fin_cases x <;> simp [termSetTwo1, h0, h1]
  · exfalso; rcases I.2 with ⟨x, hx⟩; fin_cases x
    · exact h0 hx
    · exact h1 hx

/-- The subadditivity (mutual information) dual functional on `SVec 2`:
$S \mapsto S_{\{0\}} + S_{\{1\}} - S_{\{0,1\}}$. -/
def saDual2 : Module.Dual ℝ (SVec 2) where
  toFun S := S termSetTwo0 + S termSetTwo1 - S termSetTwo01
  map_add' S₁ S₂ := by simp only [Pi.add_apply]; ring
  map_smul' c S := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Evaluation formula for `saDual2`. -/
@[simp] theorem saDual2_apply (S : SVec 2) :
    saDual2 S = S termSetTwo0 + S termSetTwo1 - S termSetTwo01 := by rfl

/-- Subadditivity `saDual2` is nonnegative on $H_2$. -/
theorem saDual2_nonneg {S : SVec 2} (hS : S ∈ hecCone 2) : 0 ≤ saDual2 S := by
  have h := subadditivity_hecCone hS termSetTwo0 termSetTwo1
  have hu : (⟨termSetTwo0.1 ∪ termSetTwo1.1,
      termSetTwo0.2.mono Finset.subset_union_left⟩ : TermSet 2) = termSetTwo01 := by
    apply Subtype.ext; ext x; fin_cases x <;> simp [termSetTwo0, termSetTwo1, termSetTwo01]
  rw [hu] at h
  rw [saDual2_apply]
  linarith

private lemma bellPairSVec_two_02_vals :
    bellPairSVec (n := 2) 0 2 (by decide) termSetTwo0 = 1 ∧
      bellPairSVec (n := 2) 0 2 (by decide) termSetTwo1 = 0 ∧
      bellPairSVec (n := 2) 0 2 (by decide) termSetTwo01 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [bellPairSVec_apply, termSetTwo0, termSetTwo1, termSetTwo01, liftTermSet_val]

private lemma bellPairSVec_two_12_vals :
    bellPairSVec (n := 2) 1 2 (by decide) termSetTwo0 = 0 ∧
      bellPairSVec (n := 2) 1 2 (by decide) termSetTwo1 = 1 ∧
      bellPairSVec (n := 2) 1 2 (by decide) termSetTwo01 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [bellPairSVec_apply, termSetTwo0, termSetTwo1, termSetTwo01, liftTermSet_val]

private lemma bellPairSVec_two_01_vals :
    bellPairSVec (n := 2) 0 1 (by decide) termSetTwo0 = 1 ∧
      bellPairSVec (n := 2) 0 1 (by decide) termSetTwo1 = 1 ∧
      bellPairSVec (n := 2) 0 1 (by decide) termSetTwo01 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [bellPairSVec_apply, termSetTwo0, termSetTwo1, termSetTwo01, liftTermSet_val]

private lemma sVec_two_decomp (S : SVec 2) :
    S = ((S termSetTwo0 + S termSetTwo01 - S termSetTwo1) / 2) •
          bellPairSVec (n := 2) 0 2 (by decide) +
        ((S termSetTwo1 + S termSetTwo01 - S termSetTwo0) / 2) •
          bellPairSVec (n := 2) 1 2 (by decide) +
        ((S termSetTwo0 + S termSetTwo1 - S termSetTwo01) / 2) •
          bellPairSVec (n := 2) 0 1 (by decide) := by
  have h02 := bellPairSVec_two_02_vals
  have h12 := bellPairSVec_two_12_vals
  have h01 := bellPairSVec_two_01_vals
  ext I
  rcases termSetTwo_cases I with rfl | rfl | rfl
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h02.1, h12.1, h01.1]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h02.2.1, h12.2.1, h01.2.1]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h02.2.2, h12.2.2, h01.2.2]; ring

/-- $H$-representation of $H_2$: $S \in H_2$ iff subadditivity and both Araki-Lieb inequalities
hold. -/
theorem mem_hecCone_two_iff {S : SVec 2} :
    S ∈ hecCone 2 ↔
      S termSetTwo01 ≤ S termSetTwo0 + S termSetTwo1 ∧
      S termSetTwo0 ≤ S termSetTwo1 + S termSetTwo01 ∧
      S termSetTwo1 ≤ S termSetTwo0 + S termSetTwo01 := by
  constructor
  · intro hS
    have hSA := saDual2_nonneg hS
    rw [saDual2_apply] at hSA
    have hAL0 := arakiLieb_hecCone hS (I := termSetTwo0) (J := termSetTwo1) (by
      simp [termSetTwo0, termSetTwo1])
    have hAL1 := arakiLieb_hecCone hS (I := termSetTwo1) (J := termSetTwo0) (by
      simp [termSetTwo0, termSetTwo1])
    have hu01 : (⟨termSetTwo0.1 ∪ termSetTwo1.1,
        termSetTwo0.2.mono Finset.subset_union_left⟩ : TermSet 2) = termSetTwo01 := by
      apply Subtype.ext; ext x; fin_cases x <;> simp [termSetTwo0, termSetTwo1, termSetTwo01]
    have hu10 : (⟨termSetTwo1.1 ∪ termSetTwo0.1,
        termSetTwo1.2.mono Finset.subset_union_left⟩ : TermSet 2) = termSetTwo01 := by
      apply Subtype.ext; ext x; fin_cases x <;> simp [termSetTwo0, termSetTwo1, termSetTwo01]
    rw [hu01] at hAL0
    rw [hu10] at hAL1
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    rw [sVec_two_decomp S]
    refine (hecCone 2).add_mem ((hecCone 2).add_mem ?_ ?_) ?_
    · exact (hecCone 2).smul_mem (by linarith) (bellPairSVec_mem_hecCone (n := 2) 0 2 (by decide))
    · exact (hecCone 2).smul_mem (by linarith) (bellPairSVec_mem_hecCone (n := 2) 1 2 (by decide))
    · exact (hecCone 2).smul_mem (by linarith) (bellPairSVec_mem_hecCone (n := 2) 0 1 (by decide))

/-- `saDual2` is a supporting functional for the subadditivity face of $H_2$. -/
theorem isSupportingFunctional_hecCone_two_sa :
    (hecCone 2).IsSupportingFunctional saDual2
      (hecCone 2 ⊓ PointedCone.ofSubmodule (LinearMap.ker saDual2)) :=
  (PointedCone.isSupportingFunctional_iff).mpr ⟨fun _ hS ↦ saDual2_nonneg hS, rfl⟩

/-- The Bell pair $(0, 2)$ lies on the subadditivity facet of $H_2$. -/
theorem bellPairSVec_two_02_mem_saFacet :
    bellPairSVec (n := 2) 0 2 (by decide) ∈
      hecCone 2 ⊓ PointedCone.ofSubmodule (LinearMap.ker saDual2) := by
  refine ⟨bellPairSVec_mem_hecCone (n := 2) 0 2 (by decide), ?_⟩
  change saDual2 (bellPairSVec (n := 2) 0 2 (by decide)) = 0
  have h := bellPairSVec_two_02_vals
  rw [saDual2_apply, h.1, h.2.1, h.2.2]
  ring

/-- The Bell pair $(1, 2)$ lies on the subadditivity facet of $H_2$. -/
theorem bellPairSVec_two_12_mem_saFacet :
    bellPairSVec (n := 2) 1 2 (by decide) ∈
      hecCone 2 ⊓ PointedCone.ofSubmodule (LinearMap.ker saDual2) := by
  refine ⟨bellPairSVec_mem_hecCone (n := 2) 1 2 (by decide), ?_⟩
  change saDual2 (bellPairSVec (n := 2) 1 2 (by decide)) = 0
  have h := bellPairSVec_two_12_vals
  rw [saDual2_apply, h.1, h.2.1, h.2.2]
  ring

/-- The two Bell pairs $(0, 2)$ and $(1, 2)$ on the subadditivity facet of $H_2$ are linearly
independent. -/
theorem linearIndependent_bellPairSVec_two_sa :
    LinearIndependent ℝ
      ![bellPairSVec (n := 2) 0 2 (by decide), bellPairSVec (n := 2) 1 2 (by decide)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h02 := bellPairSVec_two_02_vals
  have h12 := bellPairSVec_two_12_vals
  have hg0 := congrFun hg termSetTwo0
  have hg1 := congrFun hg termSetTwo1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h02.1, h02.2.1, h12.1, h12.2.1,
    mul_one, mul_zero, add_zero, zero_add] at hg0 hg1
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- The subadditivity inequality $S_{\{0\}} + S_{\{1\}} \ge S_{\{0,1\}}$ defines a facet of
$H_2$. -/
theorem isFacetOf_hecCone_two_sa :
    (hecCone 2).IsFacetOf (hecCone 2 ⊓ PointedCone.ofSubmodule (LinearMap.ker saDual2)) := by
  let τ := hecCone 2 ⊓ PointedCone.ofSubmodule (LinearMap.ker saDual2)
  rw [PointedCone.isFacetOf_iff]
  refine ⟨isSupportingFunctional_hecCone_two_sa.isFaceOf, ?_, ?_⟩
  · intro heq
    have hmem : bellPairSVec (n := 2) 0 1 (by decide) ∈ τ := by
      rw [show τ = hecCone 2 from heq]
      exact bellPairSVec_mem_hecCone (n := 2) 0 1 (by decide)
    have hker : saDual2 (bellPairSVec (n := 2) 0 1 (by decide)) = 0 := hmem.2
    have h01 := bellPairSVec_two_01_vals
    rw [saDual2_apply, h01.1, h01.2.1, h01.2.2] at hker
    linarith
  · intro F hF hτF
    by_cases hFle : F ≤ τ
    · left; exact le_antisymm hFle hτF
    · right
      have hex : ∃ S ∈ F, S ∉ τ := by
        by_contra hall
        push Not at hall
        exact hFle fun S hS ↦ hall S hS
      rcases hex with ⟨S, hSF, hSnt⟩
      have hSC : S ∈ hecCone 2 := hF.1 hSF
      have hSA_ne : saDual2 S ≠ 0 := fun h0 ↦ hSnt ⟨hSC, h0⟩
      have hSA_pos : 0 < saDual2 S := lt_of_le_of_ne (saDual2_nonneg hSC) hSA_ne.symm
      have hAL := (mem_hecCone_two_iff).mp hSC
      let a := (S termSetTwo0 + S termSetTwo01 - S termSetTwo1) / 2
      let b := (S termSetTwo1 + S termSetTwo01 - S termSetTwo0) / 2
      let c := (S termSetTwo0 + S termSetTwo1 - S termSetTwo01) / 2
      have ha : 0 ≤ a := by simp only [a]; linarith
      have hb : 0 ≤ b := by simp only [b]; linarith
      have hc : 0 < c := by simp only [c, saDual2_apply] at hSA_pos ⊢; linarith
      have hSdecomp : S = (a • bellPairSVec (n := 2) 0 2 (by decide) +
          b • bellPairSVec (n := 2) 1 2 (by decide)) +
          c • bellPairSVec (n := 2) 0 1 (by decide) := sVec_two_decomp S
      have h1C : a • bellPairSVec (n := 2) 0 2 (by decide) +
          b • bellPairSVec (n := 2) 1 2 (by decide) ∈ hecCone 2 :=
        (hecCone 2).add_mem
          ((hecCone 2).smul_mem ha (bellPairSVec_mem_hecCone (n := 2) 0 2 (by decide)))
          ((hecCone 2).smul_mem hb (bellPairSVec_mem_hecCone (n := 2) 1 2 (by decide)))
      have h2C : c • bellPairSVec (n := 2) 0 1 (by decide) ∈ hecCone 2 :=
        (hecCone 2).smul_mem hc.le (bellPairSVec_mem_hecCone (n := 2) 0 1 (by decide))
      have h2F : c • bellPairSVec (n := 2) 0 1 (by decide) ∈ F :=
        ((hF.add_mem_iff_mem h1C h2C).mp (hSdecomp ▸ hSF)).2
      have hb01F : bellPairSVec (n := 2) 0 1 (by decide) ∈ F := by
        have hsm := F.smul_mem (inv_nonneg.mpr hc.le) h2F
        rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hsm
      have hb02F : bellPairSVec (n := 2) 0 2 (by decide) ∈ F :=
        hτF bellPairSVec_two_02_mem_saFacet
      have hb12F : bellPairSVec (n := 2) 1 2 (by decide) ∈ F :=
        hτF bellPairSVec_two_12_mem_saFacet
      apply le_antisymm hF.1
      intro T hTC
      have hT := (mem_hecCone_two_iff).mp hTC
      rw [sVec_two_decomp T]
      exact F.add_mem (F.add_mem (F.smul_mem (by linarith) hb02F)
        (F.smul_mem (by linarith) hb12F)) (F.smul_mem (by linarith) hb01F)

end Papers.arxiv_2102_07535

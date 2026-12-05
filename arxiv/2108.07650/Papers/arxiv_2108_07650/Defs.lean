module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Strong and Weighted
   Matchings in Inhomogenous Random Graphs", arXiv:2108.07650 (v1),
   https://arxiv.org/abs/2108.07650, DOI: https://doi.org/10.1214/21-ecp408. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.StrongMatching.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.MeasureTheory.Function.AEMeasurableOrder

/-!
# Definitions for Strong and Weighted Matchings (`arXiv:2108.07650v1`)

Core definitions and canonical-carrier bridges for Ghurumuruhan Ganesan's paper
*"Strong and Weighted Matchings in Inhomogenous Random Graphs"* (`arXiv:2108.07650v1`):

1. **Strong matchings and `ν_k(H)`**: bridges the paper's walk-separation formulation to the
   canonical upstream `SimpleGraph.IsStrongMatching` and `SimpleGraph.strongMatchingNum`.
2. **Minimum weight of a maximum `k`-strong matching `M_k(H)`**: defines the nonempty finite family
   `maxStrongMatchings H k`, the edge-sum weight `matchingWeight H M w`, the minimum weight
   `minStrongMatchingWeight H k w`, and a measurable canonical argmin selector
   `canonicalMinMatching H k w`.
3. **Inhomogeneous random graph construction and half-radius `k₁`**: defines `edgeIndicatorGraph`
   from independent `{0, 1}`-valued edge indicators on `K_n` and `kHalf k` (`k₁`).

## Main declarations

- `Papers.arxiv_2108_07650.isStrongMatching_iff_no_walk_le`
- `Papers.arxiv_2108_07650.isStrongMatching_zero_iff_disjoint`
- `Papers.arxiv_2108_07650.isStrongMatching_one_iff_induced`
- `Papers.arxiv_2108_07650.maxStrongMatchings`
- `Papers.arxiv_2108_07650.matchingWeight`
- `Papers.arxiv_2108_07650.minStrongMatchingWeight`
- `Papers.arxiv_2108_07650.canonicalMinMatching`
- `Papers.arxiv_2108_07650.edgeIndicatorGraph`
- `Papers.arxiv_2108_07650.kHalf`

## Source correspondence

Corresponds to `str_match_ecp_fin.tex` (`arXiv:2108.07650v1`):
- Definition 1 (lines 198--203)
- Section 2 weighted matching notation (`M_k(H)`, Theorem 1, lines 206--226)
- Section 3 random graph construction (Eqs. (3.1) and (3.3), lines 307--326)

## Formalization notes

None in the definitions covered by this module (the typographical `"if k₁ is odd"` in
Appendix Lemma 1 is avoided via `kHalf k = (k - 1) / 2`, matching Theorem 2).
-/

public section

namespace Papers.arxiv_2108_07650

open MeasureTheory

/-! ### 1. Strong Matchings (`def_one`) -/

section StrongMatchingBridge

variable {V : Type*}

/-- Paper phrasing of `k`-strong matchings (`def_one`): a subset `M ⊆ E(G)` of pairwise
vertex-disjoint edges such that no walk of length `≤ k` connects endpoints of distinct edges
`e₁ ≠ e₂` in `M`, equivalent to `SimpleGraph.IsStrongMatching G k M`. -/
theorem isStrongMatching_iff_no_walk_le {G : SimpleGraph V} {k : ℕ} {M : Set (Sym2 V)} :
    G.IsStrongMatching k M ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧
        (∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → Disjoint (e₁ : Set V) e₂) ∧
        (∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ →
          ∀ ⦃u⦄, u ∈ e₁ → ∀ ⦃v⦄, v ∈ e₂ → ¬ ∃ p : G.Walk u v, p.length ≤ k) := by
  constructor
  · intro h
    refine ⟨h.subset_edgeSet, fun e₁ he₁ e₂ he₂ hne ↦ h.disjoint_edges he₁ he₂ hne, ?_⟩
    intro e₁ he₁ e₂ he₂ hne u hu v hv ⟨p, hp⟩
    have hlt := h.lt_edist he₁ he₂ hne hu hv
    have hle : G.edist u v ≤ k := p.edist_le.trans (Nat.cast_le.mpr hp)
    exact (not_lt_of_ge hle) hlt
  · rintro ⟨hsub, _, hnowalk⟩
    refine ⟨hsub, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩
    by_contra hle
    push Not at hle
    have hne_top : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
    have hplen : p.length ≤ k := Nat.cast_le.mp (hp ▸ hle)
    exact hnowalk he₁ he₂ hne hu hv ⟨p, hplen⟩

/-- At `k = 0`, `k`-strong matchings are ordinary matchings (vertex-disjoint edge sets). -/
theorem isStrongMatching_zero_iff_disjoint {G : SimpleGraph V} {M : Set (Sym2 V)} :
    G.IsStrongMatching 0 M ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧
        ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → Disjoint (e₁ : Set V) e₂ :=
  SimpleGraph.isStrongMatching_zero_iff

/-- At `k = 1`, `k`-strong matchings coincide with induced matchings. -/
theorem isStrongMatching_one_iff_induced {G : SimpleGraph V} {M : Set (Sym2 V)} :
    G.IsStrongMatching 1 M ↔ G.IsInducedMatching M :=
  SimpleGraph.isStrongMatching_one_iff_isInducedMatching

end StrongMatchingBridge

/-! ### 2. Maximum `k`-Strong Matchings and Minimum Matching Weights `M_k(H)` -/

section WeightedMatching

variable {V : Type*} [Fintype V]

/-- The finite family of all maximum `k`-strong matchings of a finite simple graph `H`. -/
noncomputable def maxStrongMatchings (H : SimpleGraph V) (k : ℕ) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact Finset.univ.filter fun M ↦
    H.IsStrongMatching k (M : Set (Sym2 V)) ∧ M.card = H.strongMatchingNum k

/-- Membership in `maxStrongMatchings H k`. -/
@[simp]
theorem mem_maxStrongMatchings {H : SimpleGraph V} {k : ℕ} {M : Finset (Sym2 V)} :
    M ∈ maxStrongMatchings H k ↔
      H.IsStrongMatching k (M : Set (Sym2 V)) ∧ M.card = H.strongMatchingNum k := by
  classical
  unfold maxStrongMatchings
  simp

/-- Every finite graph has at least one maximum `k`-strong matching (possibly `∅`). -/
theorem maxStrongMatchings_nonempty (H : SimpleGraph V) (k : ℕ) :
    (maxStrongMatchings H k).Nonempty := by
  obtain ⟨M, hM, hcard⟩ := H.exists_finset_isStrongMatching_card_eq_strongMatchingNum k
  exact ⟨M, mem_maxStrongMatchings.mpr ⟨hM, hcard⟩⟩

/-- Total weight `∑_{e ∈ M} w(e)` of an edge subset `M` under edge weights `w : H.edgeSet → ℝ`. -/
noncomputable def matchingWeight (H : SimpleGraph V) (M : Finset (Sym2 V))
    (w : H.edgeSet → ℝ) : ℝ := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  exact ∑ e : H.edgeSet, if e.1 ∈ M then w e else 0

@[simp]
theorem matchingWeight_empty (H : SimpleGraph V) (w : H.edgeSet → ℝ) :
    matchingWeight H ∅ w = 0 := by
  classical
  unfold matchingWeight
  simp

/-- Evaluation formula for `matchingWeight` given any `Fintype H.edgeSet` instance. -/
theorem matchingWeight_eq_sum (H : SimpleGraph V) [inst : Fintype H.edgeSet]
    (M : Finset (Sym2 V)) (w : H.edgeSet → ℝ) :
    matchingWeight H M w =
      ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ w e) e.1 := by
  classical
  unfold matchingWeight
  have heq : Fintype.ofFinite H.edgeSet = inst := Subsingleton.elim _ _
  rw [heq]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hm : e.1 ∈ M
  · simp [hm]
  · simp [hm]

/-- Nonnegativity of `matchingWeight` under nonnegative edge weights. -/
theorem matchingWeight_nonneg {H : SimpleGraph V} {M : Finset (Sym2 V)} {w : H.edgeSet → ℝ}
    (hw : ∀ e, 0 ≤ w e) : 0 ≤ matchingWeight H M w := by
  classical
  unfold matchingWeight
  refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs
  · exact hw e
  · exact le_rfl

/-- Monotonicity of `matchingWeight` with respect to edge weights. -/
theorem matchingWeight_mono {H : SimpleGraph V} (M : Finset (Sym2 V)) {w₁ w₂ : H.edgeSet → ℝ}
    (hw : ∀ e, w₁ e ≤ w₂ e) : matchingWeight H M w₁ ≤ matchingWeight H M w₂ := by
  classical
  unfold matchingWeight
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split_ifs
  · exact hw e
  · exact le_rfl

/-- Difference of `matchingWeight` when updating a single edge weight `e₀`. -/
theorem matchingWeight_update_sub (H : SimpleGraph V) [DecidableEq H.edgeSet]
    (M : Finset (Sym2 V)) (w : H.edgeSet → ℝ) (e₀ : H.edgeSet) (y₁ y₂ : ℝ) :
    matchingWeight H M (Function.update w e₀ y₁) -
        matchingWeight H M (Function.update w e₀ y₂) =
      (M : Set (Sym2 V)).indicator (fun _ ↦ y₁ - y₂) e₀.1 := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  rw [matchingWeight_eq_sum, matchingWeight_eq_sum, ← Finset.sum_sub_distrib]
  have hsingle : ∀ e : H.edgeSet,
      (M : Set (Sym2 V)).indicator (fun _ ↦ Function.update w e₀ y₁ e) e.1 -
          (M : Set (Sym2 V)).indicator (fun _ ↦ Function.update w e₀ y₂ e) e.1 =
        if e = e₀ then (M : Set (Sym2 V)).indicator (fun _ ↦ y₁ - y₂) e₀.1 else 0 := fun e ↦ by
    by_cases he : e = e₀
    · subst he
      by_cases hm : e.1 ∈ M <;> simp [hm]
    · by_cases hm : e.1 ∈ M <;> simp [he, hm]
  simp [hsingle]

/-- Measurability of `w ↦ matchingWeight H M w` on `H.edgeSet → ℝ`. -/
theorem measurable_matchingWeight (H : SimpleGraph V) (M : Finset (Sym2 V)) :
    Measurable (matchingWeight H M) := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  have heq : matchingWeight H M = fun w ↦
      ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ w e) e.1 :=
    funext fun w ↦ matchingWeight_eq_sum H M w
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun e _ ↦ ?_
  by_cases hm : e.1 ∈ M
  · simp [hm, measurable_pi_apply]
  · simp [hm, measurable_const]

/-- For `M ⊆ H.edgeSet`, `matchingWeight H M` is bounded above by `M.card * c` when `∀ e, w e ≤ c`.
-/
theorem matchingWeight_le_card_mul {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hsub : (M : Set (Sym2 V)) ⊆ H.edgeSet) {w : H.edgeSet → ℝ} {c : ℝ}
    (hw : ∀ e, w e ≤ c) : matchingWeight H M w ≤ (M.card : ℝ) * c := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  rw [matchingWeight_eq_sum]
  have hcard : (M.card : ℝ) =
      ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ (1 : ℝ)) e.1 := by
    have hnat : M.card = ∑ e : H.edgeSet, if e.1 ∈ M then 1 else 0 := by
      rw [← Finset.card_filter]
      symm
      refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ⟨⟨e, hsub he⟩, by simp [he], rfl⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact he
    have hcast : (M.card : ℝ) = ∑ e : H.edgeSet, if e.1 ∈ M then (1 : ℝ) else 0 := by
      exact_mod_cast hnat
    rw [hcast]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hm : e.1 ∈ M <;> simp [hm]
  have hsum_le :
      ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ w e) e.1 ≤
        ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ c) e.1 := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    by_cases hm : e.1 ∈ M
    · simp [hm, hw e]
    · simp [hm]
  have hsum_eq :
      ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ c) e.1 =
        (∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ (1 : ℝ)) e.1) * c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hm : e.1 ∈ M <;> simp [hm]
  calc ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ w e) e.1
      ≤ ∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ c) e.1 := hsum_le
    _ = (∑ e : H.edgeSet, (M : Set (Sym2 V)).indicator (fun _ ↦ (1 : ℝ)) e.1) * c := hsum_eq
    _ = (M.card : ℝ) * c := by rw [← hcard]

/-- The minimum weight `M_k(H)` over all maximum `k`-strong matchings of `H`. -/
noncomputable def minStrongMatchingWeight (H : SimpleGraph V) (k : ℕ)
    (w : H.edgeSet → ℝ) : ℝ :=
  (maxStrongMatchings H k).inf' (maxStrongMatchings_nonempty H k) fun M ↦ matchingWeight H M w

/-- `M_k(H)` is at most the weight of any maximum `k`-strong matching `M`. -/
theorem minStrongMatchingWeight_le_of_mem {H : SimpleGraph V} {k : ℕ} {M : Finset (Sym2 V)}
    (hM : M ∈ maxStrongMatchings H k) (w : H.edgeSet → ℝ) :
    minStrongMatchingWeight H k w ≤ matchingWeight H M w :=
  Finset.inf'_le (fun M ↦ matchingWeight H M w) hM

/-- There always exists a maximum `k`-strong matching achieving `minStrongMatchingWeight H k w`. -/
theorem exists_mem_maxStrongMatchings_eq_minStrongMatchingWeight (H : SimpleGraph V) (k : ℕ)
    (w : H.edgeSet → ℝ) :
    ∃ M ∈ maxStrongMatchings H k, matchingWeight H M w = minStrongMatchingWeight H k w := by
  obtain ⟨M, hM, hMeq⟩ :=
    Finset.exists_mem_eq_inf' (maxStrongMatchings_nonempty H k) fun M ↦ matchingWeight H M w
  exact ⟨M, hM, hMeq.symm⟩

/-- `minStrongMatchingWeight H k w ≥ 0` when all edge weights are nonnegative. -/
theorem minStrongMatchingWeight_nonneg {H : SimpleGraph V} {k : ℕ} {w : H.edgeSet → ℝ}
    (hw : ∀ e, 0 ≤ w e) : 0 ≤ minStrongMatchingWeight H k w := by
  obtain ⟨M, _, hM⟩ := exists_mem_maxStrongMatchings_eq_minStrongMatchingWeight H k w
  rw [← hM]
  exact matchingWeight_nonneg hw

/-- Monotonicity of `minStrongMatchingWeight H k` in edge weights. -/
theorem minStrongMatchingWeight_mono (H : SimpleGraph V) (k : ℕ) {w₁ w₂ : H.edgeSet → ℝ}
    (hw : ∀ e, w₁ e ≤ w₂ e) :
    minStrongMatchingWeight H k w₁ ≤ minStrongMatchingWeight H k w₂ := by
  obtain ⟨M, hM, hMeq⟩ := exists_mem_maxStrongMatchings_eq_minStrongMatchingWeight H k w₂
  rw [← hMeq]
  exact (minStrongMatchingWeight_le_of_mem hM w₁).trans (matchingWeight_mono M hw)

/-- Measurability of `w ↦ minStrongMatchingWeight H k w` on `H.edgeSet → ℝ`. -/
theorem measurable_minStrongMatchingWeight (H : SimpleGraph V) (k : ℕ) :
    Measurable (minStrongMatchingWeight H k) := by
  classical
  have hmem : ∀ s : Finset (Finset (Sym2 V)), s.Nonempty →
      ∀ hs : s.Nonempty, Measurable fun w : H.edgeSet → ℝ ↦
        s.inf' hs fun M ↦ matchingWeight H M w := by
    intro s
    induction s using Finset.induction with
    | empty => intro h; simp at h
    | insert a s ha ih =>
      intro _ hs
      by_cases hse : s.Nonempty
      · have h_eq : (fun w : H.edgeSet → ℝ ↦
            (insert a s).inf' hs fun M ↦ matchingWeight H M w) =
            fun w ↦ min (matchingWeight H a w) (s.inf' hse fun M ↦ matchingWeight H M w) := by
          ext w
          exact Finset.inf'_insert hse (fun M ↦ matchingWeight H M w)
        rw [h_eq]
        exact (measurable_matchingWeight H a).min (ih hse hse)
      · rw [Finset.not_nonempty_iff_eq_empty] at hse
        subst hse
        simpa using measurable_matchingWeight H a
  exact hmem (maxStrongMatchings H k) (maxStrongMatchings_nonempty H k)
    (maxStrongMatchings_nonempty H k)

/-- If every weight `w(e)` lies in `L²(P)` and is nonnegative, then
`minStrongMatchingWeight H k (fun e ↦ w e ω)` is also in `L²(P)`. -/
theorem memLp_minStrongMatchingWeight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : SimpleGraph V} (k : ℕ) {w : H.edgeSet → Ω → ℝ}
    (hw_meas : ∀ e, AEMeasurable (w e) P) (hw_nn : ∀ e ω, 0 ≤ w e ω)
    (hw_L2 : ∀ e, MemLp (w e) 2 P) :
    MemLp (fun ω ↦ minStrongMatchingWeight H k (fun e ↦ w e ω)) 2 P := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  have hmeas : AEStronglyMeasurable (fun ω ↦ minStrongMatchingWeight H k (fun e ↦ w e ω)) P :=
    ((measurable_minStrongMatchingWeight H k).comp_aemeasurable
      (aemeasurable_pi_iff.mpr hw_meas)).aestronglyMeasurable
  obtain ⟨M, hM⟩ := maxStrongMatchings_nonempty H k
  have hbound0 : MemLp (∑ e : H.edgeSet, w e) 2 P :=
    memLp_finsetSum' Finset.univ fun e _ ↦ hw_L2 e
  have hbound : MemLp (fun ω ↦ ∑ e : H.edgeSet, w e ω) 2 P := by
    convert hbound0 using 1
    ext ω
    simp only [Finset.sum_apply]
  refine hbound.mono hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h1 : 0 ≤ minStrongMatchingWeight H k (fun e ↦ w e ω) :=
    minStrongMatchingWeight_nonneg fun e ↦ hw_nn e ω
  have h2 : minStrongMatchingWeight H k (fun e ↦ w e ω) ≤ ∑ e : H.edgeSet, w e ω := by
    refine (minStrongMatchingWeight_le_of_mem hM _).trans ?_
    rw [matchingWeight_eq_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    by_cases hm : e.1 ∈ M
    · simp [hm]
    · simp [hm, hw_nn e ω]
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (Finset.sum_nonneg fun e _ ↦ hw_nn e ω)]
  exact h2

private noncomputable def canonicalMinHits (H : SimpleGraph V) (k : ℕ) (w : H.edgeSet → ℝ) :
    Finset (Fin (maxStrongMatchings H k).card) := by
  classical
  let s := maxStrongMatchings H k
  let e : Fin s.card ≃ s := s.equivFin.symm
  exact Finset.univ.filter fun i : Fin s.card ↦
    matchingWeight H (e i).1 w = minStrongMatchingWeight H k w

private lemma canonicalMinHits_nonempty (H : SimpleGraph V) (k : ℕ) (w : H.edgeSet → ℝ) :
    (canonicalMinHits H k w).Nonempty := by
  classical
  let s := maxStrongMatchings H k
  let e : Fin s.card ≃ s := s.equivFin.symm
  obtain ⟨M, hM, hMeq⟩ := exists_mem_maxStrongMatchings_eq_minStrongMatchingWeight H k w
  refine ⟨e.symm ⟨M, hM⟩, ?_⟩
  unfold canonicalMinHits
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem : (e (e.symm ⟨M, hM⟩)).1 = M := congrArg Subtype.val (e.apply_symm_apply ⟨M, hM⟩)
  change matchingWeight H (s.equivFin.symm (e.symm ⟨M, hM⟩)).1 w = minStrongMatchingWeight H k w
  have heq : (s.equivFin.symm (e.symm ⟨M, hM⟩)).1 = M := hmem
  rw [heq]
  exact hMeq

/-- Deterministic tie-broken canonical argmin matching `W(w)` in `maxStrongMatchings H k`.
Fixing the deterministic bijection `(maxStrongMatchings H k).equivFin.symm`, it selects the
least index achieving `minStrongMatchingWeight H k w`. -/
noncomputable def canonicalMinMatching (H : SimpleGraph V) (k : ℕ)
    (w : H.edgeSet → ℝ) : Finset (Sym2 V) := by
  classical
  let s := maxStrongMatchings H k
  let e : Fin s.card ≃ s := s.equivFin.symm
  exact (e ((canonicalMinHits H k w).min' (canonicalMinHits_nonempty H k w))).1

/-- `canonicalMinMatching H k w` always belongs to `maxStrongMatchings H k`. -/
theorem canonicalMinMatching_mem (H : SimpleGraph V) (k : ℕ) (w : H.edgeSet → ℝ) :
    canonicalMinMatching H k w ∈ maxStrongMatchings H k := by
  classical
  unfold canonicalMinMatching
  exact ((maxStrongMatchings H k).equivFin.symm _).2

/-- `canonicalMinMatching H k w` achieves `minStrongMatchingWeight H k w`. -/
theorem matchingWeight_canonicalMinMatching (H : SimpleGraph V) (k : ℕ) (w : H.edgeSet → ℝ) :
    matchingWeight H (canonicalMinMatching H k w) w = minStrongMatchingWeight H k w := by
  classical
  unfold canonicalMinMatching
  have hmem := Finset.min'_mem _ (canonicalMinHits_nonempty H k w)
  unfold canonicalMinHits at hmem
  exact (Finset.mem_filter.mp hmem).2

/-- The cardinality of `canonicalMinMatching H k w` equals `H.strongMatchingNum k`. -/
theorem card_canonicalMinMatching (H : SimpleGraph V) (k : ℕ) (w : H.edgeSet → ℝ) :
    (canonicalMinMatching H k w).card = H.strongMatchingNum k :=
  (mem_maxStrongMatchings.mp (canonicalMinMatching_mem H k w)).2

/-- For every edge `e₀ : H.edgeSet`, the indicator event `{w | e₀.1 ∈ canonicalMinMatching H k w}`
is measurable on `H.edgeSet → ℝ`. -/
theorem measurableSet_mem_canonicalMinMatching (H : SimpleGraph V) (k : ℕ) (e₀ : H.edgeSet) :
    MeasurableSet {w : H.edgeSet → ℝ | e₀.1 ∈ canonicalMinMatching H k w} := by
  classical
  let s := maxStrongMatchings H k
  let e : Fin s.card ≃ s := s.equivFin.symm
  let p : Fin s.card → (H.edgeSet → ℝ) → Prop :=
    fun i w ↦ matchingWeight H (e i).1 w = minStrongMatchingWeight H k w
  have hp_meas : ∀ i : Fin s.card, MeasurableSet {w : H.edgeSet → ℝ | p i w} := fun i ↦
    measurableSet_eq_fun (measurable_matchingWeight H (e i).1)
      (measurable_minStrongMatchingWeight H k)
  let hits : (H.edgeSet → ℝ) → Finset (Fin s.card) := canonicalMinHits H k
  have hhits : ∀ w i, i ∈ hits w ↔ p i w := fun w i ↦ by
    unfold hits canonicalMinHits
    simp [s, e, p]
  have hmin : ∀ i : Fin s.card, MeasurableSet
      {w : H.edgeSet → ℝ | (hits w).min' (canonicalMinHits_nonempty H k w) = i} := fun i ↦ by
    have h_eq : {w : H.edgeSet → ℝ | (hits w).min' (canonicalMinHits_nonempty H k w) = i} =
        {w : H.edgeSet → ℝ | p i w} ∩
          ⋂ j : {j : Fin s.card // j < i}, {w : H.edgeSet → ℝ | ¬ p j.1 w} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro hmeq
        refine ⟨?_, fun ⟨j, hj⟩ hpj ↦ ?_⟩
        · have hm := Finset.min'_mem (hits w) (canonicalMinHits_nonempty H k w)
          rw [hmeq] at hm
          exact (hhits w i).mp hm
        · have hle : (hits w).min' (canonicalMinHits_nonempty H k w) ≤ j :=
            Finset.min'_le (hits w) j ((hhits w j).mpr hpj)
          exact not_le_of_gt hj (hmeq ▸ hle)
      · rintro ⟨hpi, hlt⟩
        refine le_antisymm
          (Finset.min'_le (hits w) i ((hhits w i).mpr hpi))
          (Finset.le_min' (hits w) (canonicalMinHits_nonempty H k w) i fun j hj ↦ ?_)
        by_contra hji
        push Not at hji
        exact hlt ⟨j, hji⟩ ((hhits w j).mp hj)
    rw [h_eq]
    exact (hp_meas i).inter (MeasurableSet.iInter fun j ↦ (hp_meas j.1).compl)
  have heq : {w : H.edgeSet → ℝ | e₀.1 ∈ canonicalMinMatching H k w} =
      ⋃ i : {i : Fin s.card // e₀.1 ∈ (e i).1},
        {w : H.edgeSet → ℝ | (hits w).min' (canonicalMinHits_nonempty H k w) = i.1} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro he₀
      let idx := (hits w).min' (canonicalMinHits_nonempty H k w)
      have hidx : canonicalMinMatching H k w = (e idx).1 := rfl
      exact ⟨⟨idx, hidx ▸ he₀⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, hmeq⟩
      have hidx : canonicalMinMatching H k w = (e (hits w |>.min' _)).1 := rfl
      rw [hidx, hmeq]
      exact hi
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ hmin i.1

end WeightedMatching

/-! ### 3. Inhomogeneous Random Graphs and Half-Radius `k₁` -/

section RandomGraphDefs

/-- The subgraph of `K_V` determined by a binary edge-indicator vector `X : K_V.edgeSet → ℕ`,
retaining edge `s(u, v)` (`u ≠ v`) iff `X ⟨s(u, v), h⟩ = 1`. -/
@[expose] def edgeIndicatorGraph {V : Type*} (X : (⊤ : SimpleGraph V).edgeSet → ℕ) :
    SimpleGraph V where
  Adj u v := ∃ h : u ≠ v, X ⟨s(u, v), h⟩ = 1
  symm := ⟨fun _ _ ⟨h, hx⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hx⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

@[simp]
theorem edgeIndicatorGraph_adj {V : Type*} (X : (⊤ : SimpleGraph V).edgeSet → ℕ) {u v : V} :
    (edgeIndicatorGraph X).Adj u v ↔ ∃ h : u ≠ v, X ⟨s(u, v), h⟩ = 1 :=
  Iff.rfl

/-- Every `edgeIndicatorGraph X` is a subgraph of `⊤`. -/
theorem edgeIndicatorGraph_le_top {V : Type*} (X : (⊤ : SimpleGraph V).edgeSet → ℕ) :
    edgeIndicatorGraph X ≤ ⊤ :=
  fun _ _ ⟨h, _⟩ ↦ h

/-- Half-radius `k₁` used in the ball-packing upper bound (`prop_one` and `gnp_str`):
`(k - 1) / 2` in `ℕ`, coinciding with `(k - 1) / 2` for odd `k` and `(k - 2) / 2` for even
`k ≥ 2`. -/
@[expose] def kHalf (k : ℕ) : ℕ := (k - 1) / 2

theorem kHalf_def (k : ℕ) : kHalf k = (k - 1) / 2 := rfl

theorem kHalf_eq_paper (k : ℕ) :
    kHalf k = if Odd k then (k - 1) / 2 else (k - 2) / 2 := by
  split_ifs with ho
  · rfl
  · rw [kHalf_def]
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp ho
    omega

theorem one_le_kHalf {k : ℕ} (hk : 3 ≤ k) : 1 ≤ kHalf k := by
  rw [kHalf_def]
  omega

theorem two_mul_kHalf_le {k : ℕ} : 2 * kHalf k ≤ k := by
  rw [kHalf_def]
  omega

theorem two_mul_kHalf_le_pred (k : ℕ) : 2 * kHalf k ≤ k - 1 := by
  rw [kHalf_def]
  omega

end RandomGraphDefs

end Papers.arxiv_2108_07650

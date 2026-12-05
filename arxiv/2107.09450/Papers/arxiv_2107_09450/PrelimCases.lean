module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Teeradej Kittipassorn and Boonpipop Sirirojrattana, "Monochromatic Edges in Complete Multipartite
Hypergraphs", arXiv:2107.09450v1 (2021-07-20), https://arxiv.org/abs/2107.09450. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2107_09450.Binomial
public import Papers.arxiv_2107_09450.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminary Cases of Monochromatic Edge Minimization in Multipartite Hypergraphs

This module formalizes the preliminary extremal cases for monochromatic edges in complete
multipartite uniform hypergraphs:
- classes strictly smaller than the edge size $r$ (reducing the hypergraph to the complete uniform
  hypergraph and characterizing minimizers via balanced color counts);
- zero monochromatic edges and colorings with at least as many colors as vertex classes; and
- balanced complete $k$-partite $r$-uniform hypergraphs when the number of colors $m$ divides $k$
  and $n \ge r$, including exact equality characterization, uniqueness up to equivalence, and a
  sharpness counterexample at $r = 1$.

## Main declarations

- **Small classes**: `completeMultipartite_eq_complete_of_classSize_lt`,
  `balancedCompleteMultipartite_eq_complete_of_lt`, `monochromaticEdgeCount_of_classSize_lt`,
  `isMin_monochromaticEdgeCount_of_classSize_lt_iff`.
- **Zero monochromatic edges & `card ι ≤ card C`**: `monochromaticEdgeCount_eq_zero_iff`,
  `exists_monochromaticEdgeCount_eq_zero_of_card_le`.
- **Divisible number of classes (`m ∣ k`, `n ≥ r`)**: `divisibleCanonicalColoring`,
  `divisibleCanonicalColoring_def`, `colorClassCount_divisibleCanonicalColoring`,
  `colorCount_divisibleCanonicalColoring`, `isMonochromaticClass_divisibleCanonicalColoring`,
  `balanced_divisible_monochromaticEdgeCount_ge`, `balanced_divisible_eq_min_of_monochromatic`,
  `balanced_divisible_isMin_iff`, `balanced_divisible_unique_up_to_equiv`,
  `balanced_divisible_canonical_min`, `balanced_divisible_canonical_unique_iff`,
  `prop7_uniqueness_counterexample_r_one`.

## Source correspondence

Formalizes Sections 2.5, 2.6, and Proposition 8 of Teeradej Kittipassorn and Boonpipop
Sirirojrattana, *Monochromatic Edges in Complete Multipartite Hypergraphs*, `arXiv:2107.09450v1`
(`main.tex`, lines 186–222):
- Section 2.5 (lines 186–196): `completeMultipartite_eq_complete_of_classSize_lt`,
  `balancedCompleteMultipartite_eq_complete_of_lt`, `monochromaticEdgeCount_of_classSize_lt`,
  `isMin_monochromaticEdgeCount_of_classSize_lt_iff`.
- Section 2.6, first paragraph (line 200): `monochromaticEdgeCount_eq_zero_iff`,
  `exists_monochromaticEdgeCount_eq_zero_of_card_le`.
- Proposition 8 (lines 203–219): `divisibleCanonicalColoring`,
  `balanced_divisible_monochromaticEdgeCount_ge`, `balanced_divisible_isMin_iff`,
  `balanced_divisible_unique_up_to_equiv`, `balanced_divisible_canonical_min`,
  `balanced_divisible_canonical_unique_iff`.

## Formalization notes

1. In Proposition 8 (`main.tex`, lines 203–219), the paper omits the edge-size hypothesis $r \ge 2$
   when asserting uniqueness of the balanced monochromatic-class coloring under $n \ge r$ and
   $m \mid k$. At $r = 1$, every $1$-subset is contained in a single class, so the complete
   multipartite hypergraph is edgeless and every coloring has $0$ monochromatic edges;
   `prop7_uniqueness_counterexample_r_one` witnesses that the all-color-`0` coloring on
   `balancedCompleteMultipartite 2 2 1` minimizes `monochromaticEdgeCount` without having equal
   color counts (`4 ≠ 2`). The stated uniqueness holds for $r \ge 2$
   (`balanced_divisible_isMin_iff`, `balanced_divisible_unique_up_to_equiv`).
-/

@[expose] public section

namespace Papers.arxiv_2107_09450

open TauCeti.UniformHypergraph
open scoped Finset

/-! ## Small Vertex Classes (`classSize cls i < r`) -/

section SmallClasses

private lemma card_filter_cls_eq_le {V ι : Type*} [Fintype V] [DecidableEq ι]
    (cls : V → ι) (e : Finset V) (i : ι) (hi : ∀ v ∈ e, cls v = i) :
    e.card ≤ classSize cls i := by
  classical
  have hsub : e ⊆ Finset.univ.filter (fun v ↦ cls v = i) := fun v hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hi v hv⟩
  rw [classSize_def]
  exact Finset.card_le_card hsub

/-- If every vertex class under `cls : V → ι` has strictly fewer than `r` vertices, then the
complete multipartite `r`-uniform hypergraph equals the complete `r`-uniform hypergraph on `V`. -/
theorem completeMultipartite_eq_complete_of_classSize_lt {r : ℕ} {V ι : Type*} [Fintype V]
    [Fintype ι] [DecidableEq ι] (cls : V → ι) (hsmall : ∀ i, classSize cls i < r) :
    completeMultipartite r cls = complete r V := by
  ext e
  rw [mem_edges_completeMultipartite_iff, mem_edges_complete]
  refine ⟨fun h ↦ h.1, fun hcard ↦ ⟨hcard, ?_⟩⟩
  rintro ⟨i, hi⟩
  have hle := card_filter_cls_eq_le cls e i hi
  have hlt := hsmall i
  omega

/-- Specialization of `completeMultipartite_eq_complete_of_classSize_lt` to
`balancedCompleteMultipartite`: when `n < r`, it equals `complete r (Fin k × Fin n)`. -/
theorem balancedCompleteMultipartite_eq_complete_of_lt {k n r : ℕ} (hn : n < r) :
    balancedCompleteMultipartite k n r = complete r (Fin k × Fin n) := by
  rw [balancedCompleteMultipartite_def]
  exact completeMultipartite_eq_complete_of_classSize_lt Prod.fst fun i ↦ by
    rw [classSize_prod_fst]; exact hn

/-- When `1 ≤ r` and every class has size strictly less than `r`, the number of monochromatic edges
under `c : V → C` is `∑ γ : C, (colorCount c γ).choose r`. -/
theorem monochromaticEdgeCount_of_classSize_lt {r : ℕ} {V ι C : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] [Fintype C] [DecidableEq C] (hr : 1 ≤ r) (cls : V → ι)
    (hsmall : ∀ i, classSize cls i < r) (c : V → C) :
    monochromaticEdgeCount (completeMultipartite r cls) c =
      ∑ γ : C, (colorCount c γ).choose r := by
  rw [monochromaticEdgeCount_completeMultipartite hr cls c]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hzero : ∑ i : ι, (colorClassCount cls c γ i).choose r = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hle := colorClassCount_le_classSize cls c γ i
    have hlt := hsmall i
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hzero, Nat.sub_zero]

private lemma exists_coloring_of_colorCount {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (x : C → ℕ) (hx : ∑ γ : C, x γ = Fintype.card V) :
    ∃ c : V → C, ∀ γ : C, colorCount c γ = x γ := by
  have heq : Nonempty (V ≃ (γ : C) × Fin (x γ)) :=
    ⟨Fintype.equivOfCardEq <| by rw [Fintype.card_sigma, ← hx]; simp⟩
  let e : V ≃ (γ : C) × Fin (x γ) := Classical.choice heq
  let c : V → C := fun v ↦ (e v).1
  refine ⟨c, fun γ ↦ ?_⟩
  rw [colorCount_def]
  refine (Finset.card_bij (s := (Finset.univ : Finset (Fin (x γ))))
    (fun j _ ↦ e.symm ⟨γ, j⟩) ?_ ?_ ?_).symm.trans (Finset.card_fin (x γ))
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c, Equiv.apply_symm_apply]
  · intro j₁ _ j₂ _ h
    have hsig : (⟨γ, j₁⟩ : (γ' : C) × Fin (x γ')) = ⟨γ, j₂⟩ := e.symm.injective h
    simpa using hsig
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c] at hv
    rcases hp : e v with ⟨γ', j⟩
    simp only [hp] at hv
    subst hv
    exact ⟨j, Finset.mem_univ j, by rw [← hp, Equiv.symm_apply_apply]⟩

/-- When `2 ≤ r`, `C` is nonempty, and every class has size strictly less than `r`, a coloring
`c : V → C` minimizes `monochromaticEdgeCount (completeMultipartite r cls)` over all colorings
`c' : V → C` if and only if its color counts satisfy `Optimization.IsBalancedOn Finset.univ` or
every color occurs on strictly fewer than `r` vertices. -/
theorem isMin_monochromaticEdgeCount_of_classSize_lt_iff {r : ℕ} {V ι C : Type*} [Fintype V]
    [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] [Nonempty C] (hr : 2 ≤ r)
    (cls : V → ι) (hsmall : ∀ i, classSize cls i < r) (c : V → C) :
    (∀ c' : V → C,
      monochromaticEdgeCount (completeMultipartite r cls) c ≤
        monochromaticEdgeCount (completeMultipartite r cls) c') ↔
      Optimization.IsBalancedOn Finset.univ (colorCount c) ∨ ∀ γ : C, colorCount c γ < r := by
  have hr1 : 1 ≤ r := by omega
  have hsum_c : ∑ γ : C, colorCount c γ = Fintype.card V := sum_colorCount_eq_card c
  have hmin_iff := isMin_sum_choose_iff (Finset.univ_nonempty : (Finset.univ : Finset C).Nonempty)
    (x := colorCount c) hr
  simp only [Finset.mem_univ, forall_true_left] at hmin_iff
  rw [← hmin_iff]
  constructor
  · intro hmin y hysum
    obtain ⟨c', hc'⟩ := exists_coloring_of_colorCount y (hysum.trans hsum_c)
    have hle := hmin c'
    rw [monochromaticEdgeCount_of_classSize_lt hr1 cls hsmall c,
      monochromaticEdgeCount_of_classSize_lt hr1 cls hsmall c'] at hle
    simpa only [hc'] using hle
  · intro hmin c'
    rw [monochromaticEdgeCount_of_classSize_lt hr1 cls hsmall c,
      monochromaticEdgeCount_of_classSize_lt hr1 cls hsmall c']
    exact hmin (colorCount c') ((sum_colorCount_eq_card c').trans hsum_c.symm)

end SmallClasses

/-! ## Zero Monochromatic Edges and Colorings with `card ι ≤ card C` -/

section ZeroMonochromaticEdges

/-- For `2 ≤ r`, a coloring `c : V → C` yields zero monochromatic edges in
`completeMultipartite r cls` if and only if every color `γ : C` appears in at most one class or on
strictly fewer than `r` vertices in total. -/
theorem monochromaticEdgeCount_eq_zero_iff {r : ℕ} {V ι C : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] [Finite C] [DecidableEq C] (hr : 2 ≤ r) (cls : V → ι) (c : V → C) :
    monochromaticEdgeCount (completeMultipartite r cls) c = 0 ↔
      ∀ γ : C, AtMostOneNonzero Finset.univ (colorClassCount cls c γ) ∨ colorCount c γ < r := by
  have _ : Fintype C := Fintype.ofFinite C
  let _inst : Fintype C := Fintype.ofFinite C
  have hr1 : 1 ≤ r := by omega
  rw [monochromaticEdgeCount_completeMultipartite hr1 cls c, Finset.sum_eq_zero_iff]
  refine ⟨fun h γ ↦ ?_, fun h γ _ ↦ ?_⟩
  · have h0 := h γ (Finset.mem_univ γ)
    have hle := sum_choose_colorClassCount_le_choose_colorCount hr1 cls c γ
    have heq : ∑ i : ι, (colorClassCount cls c γ i).choose r = (colorCount c γ).choose r := by
      omega
    have hsum : ∑ i : ι, colorClassCount cls c γ i = colorCount c γ :=
      sum_colorClassCount_over_classes cls c γ
    have hchar := sum_choose_eq_choose_sum_iff (Finset.univ : Finset ι)
      (colorClassCount cls c γ) hr
    rw [hsum] at hchar
    exact hchar.mp heq
  · have hsum : ∑ i : ι, colorClassCount cls c γ i = colorCount c γ :=
      sum_colorClassCount_over_classes cls c γ
    have hchar := sum_choose_eq_choose_sum_iff (Finset.univ : Finset ι)
      (colorClassCount cls c γ) hr
    rw [hsum] at hchar
    have heq := hchar.mpr (h γ)
    omega

/-- If `Fintype.card ι ≤ Fintype.card C`, then there exists a coloring `c : V → C` of
`completeMultipartite r cls` with zero monochromatic edges (for any `1 ≤ r`). -/
theorem exists_monochromaticEdgeCount_eq_zero_of_card_le {r : ℕ} {V ι C : Type*} [Fintype V]
    [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] (hr : 1 ≤ r) (cls : V → ι)
    (hcard : Fintype.card ι ≤ Fintype.card C) :
    ∃ c : V → C, monochromaticEdgeCount (completeMultipartite r cls) c = 0 := by
  let eι := Fintype.equivFin ι
  let eC := Fintype.equivFin C
  let f : ι → C := fun i ↦ eC.symm ⟨(eι i).val, lt_of_lt_of_le (eι i).isLt hcard⟩
  have hf : Function.Injective f := fun i₁ i₂ h ↦ by
    have h1 := congrArg (fun x ↦ (eC x).val) h
    simp only [f, Equiv.apply_symm_apply, Fin.val_mk] at h1
    exact eι.injective (Fin.ext h1)
  let c : V → C := fun v ↦ f (cls v)
  refine ⟨c, ?_⟩
  rw [monochromaticEdgeCount_completeMultipartite hr cls c, Finset.sum_eq_zero]
  intro γ _
  have hge : (colorCount c γ).choose r ≤ ∑ i : ι, (colorClassCount cls c γ i).choose r := by
    by_cases himg : ∃ i : ι, f i = γ
    · obtain ⟨i₀, hi₀⟩ := himg
      have hcnt : colorClassCount cls c γ i₀ = colorCount c γ := by
        rw [colorClassCount_def, colorCount_def]
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hf (h.trans hi₀.symm), h⟩⟩
      rw [← hcnt]
      exact Finset.single_le_sum (f := fun i ↦ (colorClassCount cls c γ i).choose r)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    · have hc0 : colorCount c γ = 0 := by
        rw [colorCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c] at hv
        exact himg ⟨cls v, hv⟩
      rw [hc0, Nat.choose_eq_zero_of_lt (by omega : 0 < r)]
      exact Nat.zero_le _
  omega

end ZeroMonochromaticEdges

/-! ## Divisible Number of Classes (`m ∣ k`, `n ≥ r`) -/

section DivisibleClasses

/-- Canonical `m`-coloring of `Fin k × Fin n` cycling colors across classes via `i ↦ i % m`.
When `m ∣ k` and `0 < m`, every color occurs in exactly `k / m` monochromatic classes. -/
def divisibleCanonicalColoring (k n m : ℕ) (hm : 0 < m) : Fin k × Fin n → Fin m :=
  fun p ↦ ⟨p.1.val % m, Nat.mod_lt p.1.val hm⟩

/-- Definitional unfolding of `divisibleCanonicalColoring`. -/
theorem divisibleCanonicalColoring_def (k n m : ℕ) (hm : 0 < m) (p : Fin k × Fin n) :
    divisibleCanonicalColoring k n m hm p = ⟨p.1.val % m, Nat.mod_lt p.1.val hm⟩ :=
  rfl

/-- Color-class counts of `divisibleCanonicalColoring`: class `i` has `n` vertices of color
`⟨i.val % m, _⟩` and `0` vertices of every other color. -/
@[simp]
theorem colorClassCount_divisibleCanonicalColoring (k n m : ℕ) (hm : 0 < m)
    (γ : Fin m) (i : Fin k) :
    colorClassCount Prod.fst (divisibleCanonicalColoring k n m hm) γ i =
      if i.val % m = γ.val then n else 0 := by
  rw [colorClassCount_def]
  by_cases hmod : i.val % m = γ.val
  · have hfilt :
        Finset.univ.filter
            (fun v : Fin k × Fin n ↦ v.1 = i ∧ divisibleCanonicalColoring k n m hm v = γ) =
          ({i} : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin n)) := by
      ext ⟨a, b⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, and_true, divisibleCanonicalColoring_def]
      constructor
      · intro h
        exact h.1
      · intro h
        subst h
        exact ⟨rfl, Fin.ext hmod⟩
    rw [hfilt, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_fin]
    simp [hmod]
  · have hemp :
        Finset.univ.filter
            (fun v : Fin k × Fin n ↦ v.1 = i ∧ divisibleCanonicalColoring k n m hm v = γ) =
          ∅ := by
      ext ⟨a, b⟩
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and,
        divisibleCanonicalColoring_def]
      intro ha h
      subst ha
      exact hmod (congrArg Fin.val h)
    rw [hemp, Finset.card_empty]
    simp [hmod]

/-- Every class is monochromatic under `divisibleCanonicalColoring`. -/
theorem isMonochromaticClass_divisibleCanonicalColoring (k n m : ℕ) (hm : 0 < m) (i : Fin k) :
    IsMonochromaticClass (Prod.fst : Fin k × Fin n → Fin k)
      (divisibleCanonicalColoring k n m hm) i := by
  rw [isMonochromaticClass_iff]
  intro u v hu hv
  simp only [divisibleCanonicalColoring_def, hu, hv]

private lemma card_filter_mod_eq {k m : ℕ} (hm : 0 < m) (hdvd : m ∣ k) (γ : Fin m) :
    #(Finset.univ.filter (fun i : Fin k ↦ i.val % m = γ.val)) = k / m := by
  obtain ⟨q, rfl⟩ := hdvd
  have hdiv : m * q / m = q := Nat.mul_div_cancel_left q hm
  rw [hdiv]
  refine (Finset.card_bij (s := Finset.univ.filter (fun i : Fin (m * q) ↦ i.val % m = γ.val))
    (t := (Finset.univ : Finset (Fin q)))
    (fun i _ ↦ ⟨i.val / m, Nat.div_lt_of_lt_mul (by
      have hi : i.val < m * q := i.isLt
      nlinarith)⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (Finset.card_fin q)
  · intro i₁ hi₁ i₂ hi₂ h
    have hq : i₁.val / m = i₂.val / m := congrArg Fin.val h
    have hr₁ : i₁.val % m = γ.val := (Finset.mem_filter.mp hi₁).2
    have hr₂ : i₂.val % m = γ.val := (Finset.mem_filter.mp hi₂).2
    have h1 := (Nat.div_add_mod i₁.val m).symm
    have h2 := (Nat.div_add_mod i₂.val m).symm
    rw [hq, hr₁] at h1
    rw [hr₂] at h2
    exact Fin.ext (h1.trans h2.symm)
  · intro j _
    have hj1 : j.val + 1 ≤ q := j.isLt
    have hmj : m * (j.val + 1) ≤ m * q := Nat.mul_le_mul_left m hj1
    have hlt : m * j.val + γ.val < m * q := by
      have hγ : γ.val < m := γ.isLt
      have hmul : m * (j.val + 1) = m * j.val + m := by ring
      omega
    refine ⟨⟨m * j.val + γ.val, hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt γ.isLt]
    · ext
      dsimp only
      have hmod : (m * j.val + γ.val) % m = γ.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt γ.isLt]
      have hdm := Nat.div_add_mod (m * j.val + γ.val) m
      rw [hmod] at hdm
      exact Nat.eq_of_mul_eq_mul_left hm (by omega)

/-- When `m ∣ k` and `0 < m`, every color occurs on `(k / m) * n` vertices under
`divisibleCanonicalColoring k n m hm`. -/
@[simp]
theorem colorCount_divisibleCanonicalColoring {k n m : ℕ} (hm : 0 < m) (hdvd : m ∣ k)
    (γ : Fin m) :
    colorCount (divisibleCanonicalColoring k n m hm) γ = (k / m) * n := by
  rw [← sum_colorClassCount_over_classes (Prod.fst : Fin k × Fin n → Fin k)]
  simp only [colorClassCount_divisibleCanonicalColoring]
  rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, card_filter_mod_eq hm hdvd γ]

private lemma sum_choose_class_le_k_mul_choose {V : Type*} {k n r m : ℕ} [Fintype V]
    (hr : 1 ≤ r) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n) (c : V → Fin m) :
    ∑ γ : Fin m, ∑ i : Fin k, (colorClassCount cls c γ i).choose r ≤ k * n.choose r := by
  rw [Finset.sum_comm]
  calc ∑ i : Fin k, ∑ γ : Fin m, (colorClassCount cls c γ i).choose r
      ≤ ∑ i : Fin k, (∑ γ : Fin m, colorClassCount cls c γ i).choose r :=
        Finset.sum_le_sum fun i _ ↦ sum_choose_le_choose_sum Finset.univ (fun γ ↦
          colorClassCount cls c γ i) hr
    _ = ∑ _i : Fin k, n.choose r := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_colorClassCount_over_colors, hbal i]
    _ = k * n.choose r := by simp

private lemma k_mul_choose_le_m_mul_choose {k n r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hdvd : m ∣ k) :
    k * n.choose r ≤ m * (k / m * n).choose r := by
  obtain ⟨q, rfl⟩ := hdvd
  have hdiv : m * q / m = q := Nat.mul_div_cancel_left q hm
  rw [hdiv]
  calc (m * q) * n.choose r
      = m * (q * n.choose r) := by ring
    _ ≤ m * (q * n).choose r := by
        refine Nat.mul_le_mul_left m ?_
        have h2 := sum_choose_le_choose_sum (Finset.univ : Finset (Fin q))
          (fun _ ↦ n) hr
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at h2
        exact h2

/-- Exact lower bound on monochromatic edges when `m ∣ k` and every class has size `n`:
for any `c : V → Fin m`, `m * (k / m * n).choose r - k * n.choose r` is at most
`monochromaticEdgeCount (completeMultipartite r cls) c`, and every balanced coloring with
monochromatic classes attains this bound. -/
theorem balanced_divisible_monochromaticEdgeCount_ge {V : Type*} {k n r m : ℕ} [Fintype V]
    (hr : 1 ≤ r) (hm : 1 ≤ m) (hdvd : m ∣ k) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n)
    (c : V → Fin m) :
    m * (k / m * n).choose r - k * n.choose r ≤
      monochromaticEdgeCount (completeMultipartite r cls) c := by
  have hcardV : Fintype.card V = k * n := by rw [← sum_classSize_eq_card cls]; simp [hbal]
  have hsum_color : ∑ γ : Fin m, colorCount c γ = (Finset.univ : Finset (Fin m)).card *
      (k / m * n) := by
    rw [sum_colorCount_eq_card, hcardV, Finset.card_univ, Fintype.card_fin]
    have hmul : m * (k / m) = k := Nat.mul_div_cancel' hdvd
    calc k * n = (m * (k / m)) * n := by rw [hmul]
      _ = m * (k / m * n) := by ring
  have hlower := card_mul_choose_le_sum_choose (r := r) hsum_color
  simp only [Finset.card_univ, Fintype.card_fin] at hlower
  have hupper := sum_choose_class_le_k_mul_choose (r := r) hr cls hbal c
  have hZ := monochromaticEdgeCount_completeMultipartite_int hr cls c
  have h1Z : ((m * (k / m * n).choose r : ℕ) : ℤ) ≤
      ∑ γ : Fin m, ((colorCount c γ).choose r : ℤ) := by
    exact_mod_cast hlower
  have h2Z : ∑ γ : Fin m, ∑ i : Fin k, ((colorClassCount cls c γ i).choose r : ℤ) ≤
      ((k * n.choose r : ℕ) : ℤ) := by
    exact_mod_cast hupper
  have hk_le : k * n.choose r ≤ m * (k / m * n).choose r :=
    k_mul_choose_le_m_mul_choose hr hm hdvd
  have hdiffZ : ((m * (k / m * n).choose r - k * n.choose r : ℕ) : ℤ) ≤
      (monochromaticEdgeCount (completeMultipartite r cls) c : ℤ) := by
    rw [Nat.cast_sub hk_le, hZ, Finset.sum_sub_distrib]
    linarith
  exact_mod_cast hdiffZ

/-- Any `m`-coloring with equal color counts `k / m * n` and all classes monochromatic achieves
exact equality `m * (k / m * n).choose r - k * n.choose r` in `monochromaticEdgeCount`. -/
theorem balanced_divisible_eq_min_of_monochromatic {V : Type*} {k n r m : ℕ} [Fintype V]
    (hr : 1 ≤ r) (hm : 1 ≤ m) (hdvd : m ∣ k) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n)
    {c : V → Fin m} (hcnt : ∀ γ : Fin m, colorCount c γ = k / m * n)
    (hmono : ∀ i : Fin k, IsMonochromaticClass cls c i) :
    monochromaticEdgeCount (completeMultipartite r cls) c =
      m * (k / m * n).choose r - k * n.choose r := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hZ := monochromaticEdgeCount_completeMultipartite_int hr cls c
  have hsum_color : ∑ γ : Fin m, ((colorCount c γ).choose r : ℤ) =
      ((m * (k / m * n).choose r : ℕ) : ℤ) := by
    simp only [hcnt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]
  have hclass : ∀ i : Fin k, ∑ γ : Fin m, (colorClassCount cls c γ i).choose r = n.choose r := by
    intro i
    obtain ⟨γ₀, hγ₀⟩ := (isMonochromaticClass_iff_exists_eq_classSize cls c i).mp (hmono i)
    rw [hbal i] at hγ₀
    have hother : ∀ γ : Fin m, γ ≠ γ₀ → colorClassCount cls c γ i = 0 := by
      intro γ hne
      have hsum := sum_colorClassCount_over_colors cls c i
      rw [hbal i, ← Finset.add_sum_erase _ _ (Finset.mem_univ γ₀), hγ₀] at hsum
      have h0 : ∑ x ∈ Finset.univ.erase γ₀, colorClassCount cls c x i = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp h0) γ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ γ⟩)
    rw [Finset.sum_eq_single γ₀ (fun γ _ hne ↦ by
      rw [hother γ hne, Nat.choose_eq_zero_of_lt (by omega : 0 < r)])
      (fun h ↦ absurd (Finset.mem_univ γ₀) h), hγ₀]
  have hsum_cls : ∑ γ : Fin m, ∑ i : Fin k, ((colorClassCount cls c γ i).choose r : ℤ) =
      ((k * n.choose r : ℕ) : ℤ) := by
    have hnat :
        ∑ γ : Fin m, ∑ i : Fin k, (colorClassCount cls c γ i).choose r = k * n.choose r := by
      rw [Finset.sum_comm]
      simp only [hclass, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact_mod_cast hnat
  have hk_le : k * n.choose r ≤ m * (k / m * n).choose r :=
    k_mul_choose_le_m_mul_choose hr hm hdvd
  have hZeq : (monochromaticEdgeCount (completeMultipartite r cls) c : ℤ) =
      ((m * (k / m * n).choose r - k * n.choose r : ℕ) : ℤ) := by
    rw [Nat.cast_sub hk_le, hZ, Finset.sum_sub_distrib, hsum_color, hsum_cls]
  exact_mod_cast hZeq

private lemma isMonochromaticClass_of_sum_choose_eq {V : Type*} {k n r m : ℕ} [Fintype V]
    (hr : 2 ≤ r) (hn : r ≤ n) (hm : 1 ≤ m) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n)
    (c : V → Fin m) (heq : ∑ γ : Fin m, ∑ i : Fin k, (colorClassCount cls c γ i).choose r =
      k * n.choose r) :
    ∀ i : Fin k, IsMonochromaticClass cls c i := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hle : ∀ i : Fin k, ∑ γ : Fin m, (colorClassCount cls c γ i).choose r ≤ n.choose r := by
    intro i
    have h := sum_choose_le_choose_sum Finset.univ (fun γ ↦ colorClassCount cls c γ i)
      (by omega : 1 ≤ r)
    rwa [sum_colorClassCount_over_colors, hbal i] at h
  have heach : ∀ i : Fin k, ∑ γ : Fin m, (colorClassCount cls c γ i).choose r = n.choose r := by
    rw [Finset.sum_comm] at heq
    have hsum_eq : ∑ i : Fin k, ∑ γ : Fin m, (colorClassCount cls c γ i).choose r =
        ∑ _i : Fin k, n.choose r := by
      simpa [Finset.sum_const, Nat.nsmul_eq_mul] using heq
    intro i
    by_contra hne
    have hlt : ∑ γ : Fin m, (colorClassCount cls c γ i).choose r < n.choose r :=
      lt_of_le_of_ne (hle i) hne
    have hsum_lt : ∑ j : Fin k, ∑ γ : Fin m, (colorClassCount cls c γ j).choose r <
        ∑ _j : Fin k, n.choose r :=
      Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  intro i
  have hsum_i : ∑ γ : Fin m, colorClassCount cls c γ i = n := by
    rw [sum_colorClassCount_over_colors, hbal i]
  have hchar := (sum_choose_eq_choose_sum_iff Finset.univ (fun γ ↦ colorClassCount cls c γ i) hr).mp
    (by rw [hsum_i]; exact heach i)
  rcases hchar with hone | hlt
  · rw [isMonochromaticClass_iff_atMostOnePos]
    intro γ₁ γ₂ h₁ h₂
    exact atMostOneNonzero_iff.mp hone γ₁ (Finset.mem_univ γ₁) γ₂ (Finset.mem_univ γ₂)
      (by omega) (by omega)
  · omega

/-- Exact minimization characterization when `2 ≤ r`, `1 ≤ m`, `m ∣ k`, `r ≤ n`, and every class
has size `n`: a coloring `c : V → Fin m` minimizes
`monochromaticEdgeCount (completeMultipartite r cls)` if and only if every color appears on
`(k / m) * n` vertices and every class is monochromatic. -/
theorem balanced_divisible_isMin_iff {V : Type*} {k n r m : ℕ} [Fintype V]
    (hr : 2 ≤ r) (hm : 1 ≤ m) (hdvd : m ∣ k) (hn : r ≤ n) (cls : V → Fin k)
    (hbal : ∀ i, classSize cls i = n) (c : V → Fin m) :
    (∀ c' : V → Fin m,
      monochromaticEdgeCount (completeMultipartite r cls) c ≤
        monochromaticEdgeCount (completeMultipartite r cls) c') ↔
      (∀ γ : Fin m, colorCount c γ = k / m * n) ∧
        (∀ i : Fin k, IsMonochromaticClass cls c i) := by
  have hr1 : 1 ≤ r := by omega
  have hcardV : Fintype.card V = k * n := by rw [← sum_classSize_eq_card cls]; simp [hbal]
  have exists_opt : ∃ cstar : V → Fin m,
      monochromaticEdgeCount (completeMultipartite r cls) cstar =
        m * (k / m * n).choose r - k * n.choose r := by
    let a : Fin m → Fin k → ℕ := fun γ i ↦ if i.val % m = γ.val then n else 0
    have ha : ∀ i : Fin k, ∑ γ : Fin m, a γ i = classSize cls i := fun i ↦ by
      rw [hbal i]
      let γ₀ : Fin m := ⟨i.val % m, Nat.mod_lt i.val hm⟩
      rw [Finset.sum_eq_single γ₀]
      · simp [a, γ₀]
      · intro γ _ hne
        have hval : ¬(i.val % m = γ.val) := fun h ↦ hne (Fin.ext h.symm)
        simp [a, hval]
      · exact fun h ↦ absurd (Finset.mem_univ γ₀) h
    obtain ⟨cstar, hcstar⟩ := exists_coloring_of_colorClassCount cls a ha
    have hcnt : ∀ γ : Fin m, colorCount cstar γ = k / m * n := fun γ ↦ by
      rw [← sum_colorClassCount_over_classes cls cstar γ]
      simp only [hcstar, a]
      rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, card_filter_mod_eq hm hdvd γ]
    have hmono : ∀ i : Fin k, IsMonochromaticClass cls cstar i := fun i ↦ by
      rw [isMonochromaticClass_iff_atMostOnePos]
      intro γ₁ γ₂ h₁ h₂
      rw [hcstar] at h₁ h₂
      simp only [a] at h₁ h₂
      split_ifs at h₁ h₂ with hmod₁ hmod₂
      · exact Fin.ext (hmod₁.symm.trans hmod₂)
      · omega
      · omega
      · omega
    exact ⟨cstar, balanced_divisible_eq_min_of_monochromatic hr1 hm hdvd cls hbal hcnt hmono⟩
  obtain ⟨cstar, hcstar⟩ := exists_opt
  constructor
  · intro hmin
    have hle := hmin cstar
    have hge := balanced_divisible_monochromaticEdgeCount_ge hr1 hm hdvd cls hbal c
    have heq : monochromaticEdgeCount (completeMultipartite r cls) c =
        m * (k / m * n).choose r - k * n.choose r := by omega
    have hsum_color : ∑ γ : Fin m, colorCount c γ =
        (Finset.univ : Finset (Fin m)).card * (k / m * n) := by
      rw [sum_colorCount_eq_card, hcardV, Finset.card_univ, Fintype.card_fin]
      have hmul : m * (k / m) = k := Nat.mul_div_cancel' hdvd
      calc k * n = (m * (k / m)) * n := by rw [hmul]
        _ = m * (k / m * n) := by ring
    have hlower := card_mul_choose_le_sum_choose (r := r) hsum_color
    simp only [Finset.card_univ, Fintype.card_fin] at hlower
    have hupper := sum_choose_class_le_k_mul_choose hr1 cls hbal c
    have hZ := monochromaticEdgeCount_completeMultipartite_int hr1 cls c
    have hk_le : k * n.choose r ≤ m * (k / m * n).choose r :=
      k_mul_choose_le_m_mul_choose hr1 hm hdvd
    have heqZ : ((m * (k / m * n).choose r : ℕ) : ℤ) - ((k * n.choose r : ℕ) : ℤ) =
        ∑ γ : Fin m, ((colorCount c γ).choose r : ℤ) -
          ∑ γ : Fin m, ∑ i : Fin k, ((colorClassCount cls c γ i).choose r : ℤ) := by
      rw [← Nat.cast_sub hk_le, ← heq, hZ, Finset.sum_sub_distrib]
    have hlowerZ : ((m * (k / m * n).choose r : ℕ) : ℤ) ≤
        ∑ γ : Fin m, ((colorCount c γ).choose r : ℤ) := by
      exact_mod_cast hlower
    have hupperZ : ∑ γ : Fin m, ∑ i : Fin k, ((colorClassCount cls c γ i).choose r : ℤ) ≤
        ((k * n.choose r : ℕ) : ℤ) := by
      exact_mod_cast hupper
    have hsum_eq1 : ∑ γ : Fin m, (colorCount c γ).choose r =
        (Finset.univ : Finset (Fin m)).card * (k / m * n).choose r := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (by linarith : ∑ γ : Fin m, ((colorCount c γ).choose r : ℤ) =
        ((m * (k / m * n).choose r : ℕ) : ℤ))
    have hsum_eq2 : ∑ γ : Fin m, ∑ i : Fin k, (colorClassCount cls c γ i).choose r =
        k * n.choose r := by
      exact_mod_cast (by linarith :
        ∑ γ : Fin m, ∑ i : Fin k, ((colorClassCount cls c γ i).choose r : ℤ) =
          ((k * n.choose r : ℕ) : ℤ))
    have hchar := (card_mul_choose_eq_sum_choose_iff hr hsum_color).mp hsum_eq1
    have hcnt : ∀ γ : Fin m, colorCount c γ = k / m * n := by
      rcases hchar with hall | hlt
      · exact fun γ ↦ hall γ (Finset.mem_univ γ)
      · rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact fun γ ↦ by
            have hle0 : colorCount c γ ≤ Fintype.card V := by
              rw [← sum_colorCount_eq_card c]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ γ)
            rw [hcardV, zero_mul] at hle0
            rw [Nat.zero_div, zero_mul]
            omega
        · exfalso
          have hge_r : r ≤ k / m * n := by
            have hqm : 1 ≤ k / m := Nat.div_pos (Nat.le_of_dvd hkpos hdvd) hm
            have h1 : n ≤ k / m * n := Nat.le_mul_of_pos_left n hqm
            omega
          have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          have hsum_lt : ∑ γ : Fin m, colorCount c γ <
              ∑ _γ : Fin m, (k / m * n) :=
            Finset.sum_lt_sum_of_nonempty hne_m
              fun γ _ ↦ lt_of_lt_of_le (hlt γ (Finset.mem_univ γ)) hge_r
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
          simp only [Finset.card_univ, Fintype.card_fin] at hsum_color
          omega
    exact ⟨hcnt, isMonochromaticClass_of_sum_choose_eq hr hn hm cls hbal c hsum_eq2⟩
  · rintro ⟨hcnt, hmono⟩ c'
    rw [balanced_divisible_eq_min_of_monochromatic hr1 hm hdvd cls hbal hcnt hmono]
    exact balanced_divisible_monochromaticEdgeCount_ge hr1 hm hdvd cls hbal c'

private lemma classColor_exists_unique {V : Type*} {k n m : ℕ} [Fintype V]
    (hm : 1 ≤ m) (hn : 1 ≤ n) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n)
    {c : V → Fin m} (hmono : ∀ i : Fin k, IsMonochromaticClass cls c i) (i : Fin k) :
    ∃! γ : Fin m, colorClassCount cls c γ i = n := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨γ₀, hγ₀⟩ := (isMonochromaticClass_iff_exists_eq_classSize cls c i).mp (hmono i)
  rw [hbal i] at hγ₀
  refine ⟨γ₀, hγ₀, fun γ hγ ↦ ?_⟩
  by_contra hne
  have hsum := sum_colorClassCount_over_colors cls c i
  rw [hbal i] at hsum
  have hle : colorClassCount cls c γ₀ i + colorClassCount cls c γ i ≤
      ∑ x : Fin m, colorClassCount cls c x i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ γ₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ γ⟩)]
    omega
  omega

private lemma exists_classColor_perm {V : Type*} {k n m : ℕ} [Fintype V]
    (hm : 1 ≤ m) (hn : 1 ≤ n) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n)
    {c₁ c₂ : V → Fin m} (hcnt₁ : ∀ γ : Fin m, colorCount c₁ γ = k / m * n)
    (hmono₁ : ∀ i : Fin k, IsMonochromaticClass cls c₁ i)
    (hcnt₂ : ∀ γ : Fin m, colorCount c₂ γ = k / m * n)
    (hmono₂ : ∀ i : Fin k, IsMonochromaticClass cls c₂ i) :
    ∃ π : Equiv.Perm (Fin k),
      ∀ γ i, colorClassCount cls c₂ γ (π i) = colorClassCount cls c₁ γ i := by
  classical
  let col₁ : Fin k → Fin m :=
    fun i ↦ Classical.choose (classColor_exists_unique hm hn cls hbal hmono₁ i)
  let col₂ : Fin k → Fin m :=
    fun i ↦ Classical.choose (classColor_exists_unique hm hn cls hbal hmono₂ i)
  have hcol₁ : ∀ i : Fin k, colorClassCount cls c₁ (col₁ i) i = n := fun i ↦
    (Classical.choose_spec (classColor_exists_unique hm hn cls hbal hmono₁ i)).1
  have hcol₂ : ∀ i : Fin k, colorClassCount cls c₂ (col₂ i) i = n := fun i ↦
    (Classical.choose_spec (classColor_exists_unique hm hn cls hbal hmono₂ i)).1
  have hzero₁ : ∀ γ i, γ ≠ col₁ i → colorClassCount cls c₁ γ i = 0 := by
    intro γ i hne
    have hsum := sum_colorClassCount_over_colors cls c₁ i
    rw [hbal i, ← Finset.add_sum_erase _ _ (Finset.mem_univ (col₁ i)), hcol₁ i] at hsum
    have h0 : ∑ x ∈ Finset.univ.erase (col₁ i), colorClassCount cls c₁ x i = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp h0) γ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ γ⟩)
  have hzero₂ : ∀ γ i, γ ≠ col₂ i → colorClassCount cls c₂ γ i = 0 := by
    intro γ i hne
    have hsum := sum_colorClassCount_over_colors cls c₂ i
    rw [hbal i, ← Finset.add_sum_erase _ _ (Finset.mem_univ (col₂ i)), hcol₂ i] at hsum
    have h0 : ∑ x ∈ Finset.univ.erase (col₂ i), colorClassCount cls c₂ x i = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp h0) γ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ γ⟩)
  have hfib₁ : ∀ γ : Fin m, #(Finset.univ.filter (fun i : Fin k ↦ col₁ i = γ)) = k / m := by
    intro γ
    have hsum := sum_colorClassCount_over_classes cls c₁ γ
    rw [hcnt₁ γ] at hsum
    have hsum_eq : ∑ i : Fin k, colorClassCount cls c₁ γ i =
        #(Finset.univ.filter (fun i : Fin k ↦ col₁ i = γ)) * n := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ col₁ i = γ)]
      have hpart1 : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ col₁ i = γ),
          colorClassCount cls c₁ γ i =
          #(Finset.univ.filter (fun i : Fin k ↦ col₁ i = γ)) * n := by
        rw [Finset.sum_congr rfl fun i hi ↦ by
          rw [← (Finset.mem_filter.mp hi).2, hcol₁ i], Finset.sum_const, Nat.nsmul_eq_mul]
      have hpart2 : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬(col₁ i = γ)),
          colorClassCount cls c₁ γ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hzero₁ γ i (Ne.symm (Finset.mem_filter.mp hi).2)
      rw [hpart1, hpart2, add_zero]
    exact Nat.eq_of_mul_eq_mul_right hn (hsum_eq.symm.trans hsum)
  have hfib₂ : ∀ γ : Fin m, #(Finset.univ.filter (fun i : Fin k ↦ col₂ i = γ)) = k / m := by
    intro γ
    have hsum := sum_colorClassCount_over_classes cls c₂ γ
    rw [hcnt₂ γ] at hsum
    have hsum_eq : ∑ i : Fin k, colorClassCount cls c₂ γ i =
        #(Finset.univ.filter (fun i : Fin k ↦ col₂ i = γ)) * n := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ col₂ i = γ)]
      have hpart1 : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ col₂ i = γ),
          colorClassCount cls c₂ γ i =
          #(Finset.univ.filter (fun i : Fin k ↦ col₂ i = γ)) * n := by
        rw [Finset.sum_congr rfl fun i hi ↦ by
          rw [← (Finset.mem_filter.mp hi).2, hcol₂ i], Finset.sum_const, Nat.nsmul_eq_mul]
      have hpart2 : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬(col₂ i = γ)),
          colorClassCount cls c₂ γ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hzero₂ γ i (Ne.symm (Finset.mem_filter.mp hi).2)
      rw [hpart1, hpart2, add_zero]
    exact Nat.eq_of_mul_eq_mul_right hn (hsum_eq.symm.trans hsum)
  have hfib_equiv : ∀ γ : Fin m,
      Nonempty ({i : Fin k // col₁ i = γ} ≃ {j : Fin k // col₂ j = γ}) := fun γ ↦
    ⟨Fintype.equivOfCardEq <| by
      rw [Fintype.card_subtype, Fintype.card_subtype, hfib₁ γ, hfib₂ γ]⟩
  let eFib := fun γ ↦ Classical.choice (hfib_equiv γ)
  let g₁ : Fin k ≃ (γ : Fin m) × {i : Fin k // col₁ i = γ} :=
    { toFun := fun i ↦ ⟨col₁ i, ⟨i, rfl⟩⟩
      invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨γ, ⟨i, rfl⟩⟩; rfl }
  let g₂ : Fin k ≃ (γ : Fin m) × {j : Fin k // col₂ j = γ} :=
    { toFun := fun j ↦ ⟨col₂ j, ⟨j, rfl⟩⟩
      invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨γ, ⟨j, rfl⟩⟩; rfl }
  let π : Equiv.Perm (Fin k) := (g₁.trans (Equiv.sigmaCongrRight eFib)).trans g₂.symm
  have hπ : ∀ i : Fin k, col₂ (π i) = col₁ i := fun i ↦ (eFib (col₁ i) ⟨i, rfl⟩).2
  refine ⟨π, fun γ i ↦ ?_⟩
  by_cases hγ : γ = col₁ i
  · subst hγ
    rw [hcol₁ i, ← hπ i, hcol₂ (π i)]
  · rw [hzero₁ γ i hγ, hzero₂ γ (π i) (by rw [hπ i]; exact hγ)]

/-- Uniqueness up to color and class equivalence when `2 ≤ r`, `1 ≤ m`, `m ∣ k`, `r ≤ n`, and
every class has size `n`: any two minimizing `m`-colorings are `ColoringEquiv`. -/
theorem balanced_divisible_unique_up_to_equiv {V : Type*} {k n r m : ℕ} [Fintype V]
    (hr : 2 ≤ r) (hm : 1 ≤ m) (hdvd : m ∣ k) (hn : r ≤ n) (cls : V → Fin k)
    (hbal : ∀ i, classSize cls i = n) {c₁ c₂ : V → Fin m}
    (hc₁ : ∀ c' : V → Fin m,
      monochromaticEdgeCount (completeMultipartite r cls) c₁ ≤
        monochromaticEdgeCount (completeMultipartite r cls) c')
    (hc₂ : ∀ c' : V → Fin m,
      monochromaticEdgeCount (completeMultipartite r cls) c₂ ≤
        monochromaticEdgeCount (completeMultipartite r cls) c') :
    ColoringEquiv cls c₁ c₂ := by
  have ⟨hcnt₁, hmono₁⟩ := (balanced_divisible_isMin_iff hr hm hdvd hn cls hbal c₁).mp hc₁
  have ⟨hcnt₂, hmono₂⟩ := (balanced_divisible_isMin_iff hr hm hdvd hn cls hbal c₂).mp hc₂
  obtain ⟨π, hπ⟩ := exists_classColor_perm hm (by omega : 1 ≤ n) cls hbal hcnt₁ hmono₁
    hcnt₂ hmono₂
  exact (coloringEquiv_iff_exists_perm_counts cls c₁ c₂).mpr ⟨Equiv.refl (Fin m), π, hπ⟩

/-- On `balancedCompleteMultipartite k n r` (`2 ≤ r`, `1 ≤ m`, `m ∣ k`, `r ≤ n`),
`divisibleCanonicalColoring k n m hm` minimizes `monochromaticEdgeCount`. -/
theorem balanced_divisible_canonical_min {k n r m : ℕ} (hr : 2 ≤ r) (hm : 0 < m)
    (hdvd : m ∣ k) (hn : r ≤ n) (c : Fin k × Fin n → Fin m) :
    monochromaticEdgeCount (balancedCompleteMultipartite k n r)
        (divisibleCanonicalColoring k n m hm) ≤
      monochromaticEdgeCount (balancedCompleteMultipartite k n r) c := by
  rw [balancedCompleteMultipartite_def]
  exact ((balanced_divisible_isMin_iff hr hm hdvd hn Prod.fst (classSize_prod_fst k n)
    (divisibleCanonicalColoring k n m hm)).mpr
    ⟨colorCount_divisibleCanonicalColoring hm hdvd,
      isMonochromaticClass_divisibleCanonicalColoring k n m hm⟩) c

/-- On `balancedCompleteMultipartite k n r` (`2 ≤ r`, `1 ≤ m`, `m ∣ k`, `r ≤ n`), a coloring
`c : Fin k × Fin n → Fin m` minimizes `monochromaticEdgeCount` if and only if it is
`ColoringEquiv` to `divisibleCanonicalColoring k n m hm`. -/
theorem balanced_divisible_canonical_unique_iff {k n r m : ℕ} (hr : 2 ≤ r) (hm : 0 < m)
    (hdvd : m ∣ k) (hn : r ≤ n) (c : Fin k × Fin n → Fin m) :
    monochromaticEdgeCount (balancedCompleteMultipartite k n r) c =
        monochromaticEdgeCount (balancedCompleteMultipartite k n r)
          (divisibleCanonicalColoring k n m hm) ↔
      ColoringEquiv (Prod.fst : Fin k × Fin n → Fin k) c
        (divisibleCanonicalColoring k n m hm) := by
  constructor
  · intro heq
    have hmin_c : ∀ c' : Fin k × Fin n → Fin m,
        monochromaticEdgeCount (balancedCompleteMultipartite k n r) c ≤
          monochromaticEdgeCount (balancedCompleteMultipartite k n r) c' := fun c' ↦ by
      rw [heq]; exact balanced_divisible_canonical_min hr hm hdvd hn c'
    rw [balancedCompleteMultipartite_def] at hmin_c
    exact balanced_divisible_unique_up_to_equiv hr hm hdvd hn Prod.fst (classSize_prod_fst k n)
      hmin_c (fun c' ↦ by
        rw [← balancedCompleteMultipartite_def]
        exact balanced_divisible_canonical_min hr hm hdvd hn c')
  · intro heq
    rw [balancedCompleteMultipartite_def]
    exact heq.monochromaticEdgeCount_eq

/-- Counterexample at `r = 1` on `balancedCompleteMultipartite 2 2 1` (`m = 2`, `k = 2`, `n = 2`,
so `r ≤ n` and `m ∣ k`): the all-color-`0` coloring achieves `0` monochromatic edges (hence is a
minimizer), yet its color counts `4` and `0` are unequal (`4 ≠ 2`). -/
theorem prop7_uniqueness_counterexample_r_one :
    let c₀ : Fin 2 × Fin 2 → Fin 2 := fun _ ↦ 0
    (∀ c' : Fin 2 × Fin 2 → Fin 2,
      monochromaticEdgeCount (balancedCompleteMultipartite 2 2 1) c₀ ≤
        monochromaticEdgeCount (balancedCompleteMultipartite 2 2 1) c') ∧
      colorCount c₀ 0 = 4 ∧ colorCount c₀ 1 = 0 ∧
      colorCount c₀ 0 ≠ (2 / 2) * 2 := by
  intro c₀
  have h0 : monochromaticEdgeCount (balancedCompleteMultipartite 2 2 1) c₀ = 0 := by
    rw [balancedCompleteMultipartite_def,
      monochromaticEdgeCount_completeMultipartite (by decide : 1 ≤ 1) Prod.fst c₀,
      Fin.sum_univ_two]
    decide
  refine ⟨fun c' ↦ ?_, by decide, by decide, by decide⟩
  rw [h0]
  exact Nat.zero_le _

end DivisibleClasses

end Papers.arxiv_2107_09450

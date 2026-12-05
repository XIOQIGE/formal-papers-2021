module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilong Yan, Yuejian Peng, "Non-jumping
   Turán densities of hypergraphs", arXiv:2112.14943, https://arxiv.org/abs/2112.14943, DOI:
   https://doi.org/10.1016/j.disc.2022.113195. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Lagrangian
public import Papers.arxiv_2112_14943.IrrationalAsymptotics

/-!
# Section 4 Limiting Hypergraph `B(2k, n)` (`arXiv:2112.14943v1`)

Construction and asymptotic Lagrangian analysis of the `3`-uniform hypergraph `B(2k, n)` on `Fin n`
whose edges are all `3`-subsets intersecting `{0, …, 2k - 1}`, proving `λ(B(2k, n)) ≤ α_k / 6` for
all `n` and `6 * lim_{n → ∞} λ(B(2k, n)) = α_k`, for Zilong Yan and Yuejian Peng, *"Non-jumping
Turán densities of hypergraphs"* (`arXiv:2112.14943v1`, `main.tex`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_14943.yanPengB`, `yanPengB_def`, `mem_edges_yanPengB_iff`.
- `Papers.arxiv_2112_14943.sum_disjoint_split_powersetCard`, `sum_powersetCard_two_le_sq_div_two`,
  `lagrangianPoly_complete_le_pow`.
- `Papers.arxiv_2112_14943.lagrangian_yanPengB_le`, `tendsto_lagrangian_yanPengB`,
  `tendsto_six_mul_lagrangian_yanPengB`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2112.14943v1`):

-  (Section 4, lines 363–375): `yanPengB`, `lagrangian_yanPengB_le`,
  `tendsto_lagrangian_yanPengB`, `tendsto_six_mul_lagrangian_yanPengB`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14943

open Finset Filter TauCeti TauCeti.UniformHypergraph

/-! ### 1. Disjoint subset product sums and complete-hypergraph polynomial bounds -/

/-- The `3`-uniform hypergraph `B(m, n)` on `Fin n` whose edges are all `3`-element subsets
meeting the prefix `{v : Fin n | v.1 < m}`. -/
def yanPengB (m n : ℕ) : UniformHypergraph 3 (Fin n) where
  edges := (univ.powersetCard 3).filter fun e ↦ (e.filter fun v : Fin n ↦ v.1 < m).Nonempty
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Unapplied structural equation for `yanPengB`. -/
theorem yanPengB_def (m n : ℕ) :
    yanPengB m n = ⟨(univ.powersetCard 3).filter
      fun e ↦ (e.filter fun v : Fin n ↦ v.1 < m).Nonempty,
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Characterization of edge membership in `yanPengB m n`. -/
@[simp, grind =] theorem mem_edges_yanPengB_iff {m n : ℕ} {e : Finset (Fin n)} :
    e ∈ (yanPengB m n).edges ↔ #e = 3 ∧ (e.filter fun v : Fin n ↦ v.1 < m).Nonempty := by
  simp [yanPengB_def, mem_powersetCard]

/-- Cardinality of the prefix `{v : Fin n | v.1 < m}` equals `min n m`. -/
theorem card_fin_filter_lt (m n : ℕ) :
    #((univ : Finset (Fin n)).filter fun v : Fin n ↦ v.1 < m) = min n m := by
  rw [← card_fin (min n m)]
  refine card_bij (fun v hv ↦ (⟨v.1, lt_min v.2 (mem_filter.mp hv).2⟩ : Fin (min n m)))
    (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
    fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 (min_le_left _ _)⟩,
      mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le j.2 (min_le_right _ _)⟩, rfl⟩

/-- Factorization of monomial sums over `(r + s)`-subsets of `P ∪ Q` (with `Disjoint P Q`) whose
`P`-intersection lies in `S ⊆ P.powersetCard r` and `Q`-intersection has cardinality `s`. -/
theorem sum_disjoint_split_powersetCard {α : Type*} [DecidableEq α] {P Q : Finset α}
    (hdisj : Disjoint P Q) {S : Finset (Finset α)} {r s : ℕ} (hS : S ⊆ P.powersetCard r)
    (w : α → ℝ) :
    ∑ e ∈ ((P ∪ Q).powersetCard (r + s)).filter (fun e ↦ e ∩ P ∈ S ∧ #(e ∩ Q) = s),
      ∏ v ∈ e, w v =
    (∑ g ∈ S, ∏ u ∈ g, w u) * (∑ f ∈ Q.powersetCard s, ∏ v ∈ f, w v) := by
  rw [sum_mul_sum, ← sum_product']
  refine (sum_bij (fun (gf : Finset α × Finset α) _ ↦ gf.1 ∪ gf.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨g, f⟩ hgf; dsimp only
    rcases mem_product.mp hgf with ⟨hgS, hfQ⟩
    rcases mem_powersetCard.mp (hS hgS) with ⟨hgP, hgc⟩
    rcases mem_powersetCard.mp hfQ with ⟨hfQs, hfc⟩
    have hfP : f ∩ P = ∅ := disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hfQs)
    have hgQ : g ∩ Q = ∅ := disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hgP)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset_union hgP hfQs, ?_⟩, ?_, ?_⟩
    · rw [card_union_of_disjoint (hdisj.mono hgP hfQs), hgc, hfc]
    · rwa [union_inter_distrib_right, inter_eq_left.mpr hgP, hfP, union_empty]
    · rw [union_inter_distrib_right, hgQ, inter_eq_left.mpr hfQs, empty_union, hfc]
  · rintro ⟨g₁, f₁⟩ h₁ ⟨g₂, f₂⟩ h₂ heq; dsimp only at heq
    rcases mem_product.mp h₁ with ⟨hg₁, hf₁⟩; rcases mem_product.mp h₂ with ⟨hg₂, hf₂⟩
    have hg₁P := (mem_powersetCard.mp (hS hg₁)).1; have hf₁Q := (mem_powersetCard.mp hf₁).1
    have hg₂P := (mem_powersetCard.mp (hS hg₂)).1; have hf₂Q := (mem_powersetCard.mp hf₂).1
    have hP_eq : (g₁ ∪ f₁) ∩ P = (g₂ ∪ f₂) ∩ P := congr_arg (· ∩ P) heq
    have hQ_eq : (g₁ ∪ f₁) ∩ Q = (g₂ ∪ f₂) ∩ Q := congr_arg (· ∩ Q) heq
    rw [union_inter_distrib_right, inter_eq_left.mpr hg₁P,
      disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hf₁Q), union_inter_distrib_right,
      inter_eq_left.mpr hg₂P, disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hf₂Q),
      union_empty, union_empty] at hP_eq
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hg₁P),
      inter_eq_left.mpr hf₁Q, union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hg₂P), inter_eq_left.mpr hf₂Q,
      empty_union, empty_union] at hQ_eq
    exact Prod.ext hP_eq hQ_eq
  · intro e he; rcases mem_filter.mp he with ⟨hePQ, heS, heQs⟩
    refine ⟨(e ∩ P, e ∩ Q), mem_product.mpr ⟨heS, mem_powersetCard.mpr ⟨inter_subset_right, heQs⟩⟩,
      ?_⟩
    dsimp only; rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powersetCard.mp hePQ).1]
  · rintro ⟨g, f⟩ hgf; dsimp only; rcases mem_product.mp hgf with ⟨hgS, hfQ⟩
    exact (prod_union (hdisj.mono (mem_powersetCard.mp (hS hgS)).1
      (mem_powersetCard.mp hfQ).1)).symm

/-- Elementary symmetric quadratic bound
`∑_{g ∈ S.powersetCard 2} ∏_{u ∈ g} z u ≤ (∑_{u ∈ S} z u) ^ 2 / 2`. -/
theorem sum_powersetCard_two_le_sq_div_two {α : Type*} (S : Finset α) (z : α → ℝ) :
    ∑ g ∈ S.powersetCard 2, ∏ u ∈ g, z u ≤ (∑ u ∈ S, z u) ^ 2 / 2 := by
  classical
  have hsq : (∑ u ∈ S, z u) ^ 2 =
      (∑ u ∈ S, z u ^ 2) + 2 * ∑ g ∈ S.powersetCard 2, ∏ u ∈ g, z u := by
    rw [sq, sum_mul_sum, ← sum_product']
    have hpart : S ×ˢ S =
        ((S ×ˢ S).filter fun p ↦ p.1 = p.2) ∪ ((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2) := by
      ext ⟨x, y⟩; simp only [mem_union, mem_filter, mem_product]; tauto
    have hdisj : Disjoint ((S ×ˢ S).filter fun p ↦ p.1 = p.2)
        ((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2) := by
      rw [Finset.disjoint_left]; intro p h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [hpart, sum_union hdisj]
    congr 1
    · refine (sum_bij (fun u _ ↦ (u, u)) (fun u hu ↦ mem_filter.mpr
        ⟨mem_product.mpr ⟨hu, hu⟩, rfl⟩) (fun _ _ _ _ h ↦ congr_arg Prod.fst h) ?_
        (fun u _ ↦ sq (z u))).symm
      rintro ⟨x, y⟩ hp; rcases mem_filter.mp hp with ⟨hxy, heq⟩; dsimp only at heq; subst heq
      exact ⟨x, (mem_product.mp hxy).1, rfl⟩
    · have hbi : ((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2) =
          (S.powersetCard 2).biUnion fun g ↦ (g ×ˢ g).filter fun p ↦ p.1 ≠ p.2 := by
        ext ⟨x, y⟩; simp only [mem_biUnion, mem_filter, mem_product, mem_powersetCard]
        constructor
        · rintro ⟨⟨hx, hy⟩, hne⟩
          exact ⟨{x, y}, ⟨insert_subset hx (singleton_subset_iff.mpr hy), card_pair hne⟩,
            ⟨by simp, by simp⟩, hne⟩
        · rintro ⟨g, ⟨hgS, _⟩, ⟨hx, hy⟩, hne⟩; exact ⟨⟨hgS hx, hgS hy⟩, hne⟩
      have hpw : ((S.powersetCard 2) : Set (Finset α)).PairwiseDisjoint
          fun g ↦ (g ×ˢ g).filter fun p ↦ p.1 ≠ p.2 := fun g₁ hg₁ g₂ hg₂ hne ↦ by
        change Disjoint _ _; rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
        rcases mem_filter.mp h1 with ⟨hxy1, hxy_ne⟩; rcases mem_product.mp hxy1 with ⟨hx1, hy1⟩
        rcases mem_filter.mp h2 with ⟨hxy2, _⟩; rcases mem_product.mp hxy2 with ⟨hx2, hy2⟩
        have hg₁eq : g₁ = {x, y} := (eq_of_subset_of_card_le
          (insert_subset hx1 (singleton_subset_iff.mpr hy1))
          (by rw [card_pair hxy_ne, (mem_powersetCard.mp hg₁).2])).symm
        have hg₂eq : g₂ = {x, y} := (eq_of_subset_of_card_le
          (insert_subset hx2 (singleton_subset_iff.mpr hy2))
          (by rw [card_pair hxy_ne, (mem_powersetCard.mp hg₂).2])).symm
        exact hne (hg₁eq.trans hg₂eq.symm)
      rw [hbi, sum_biUnion hpw, mul_sum]; refine sum_congr rfl fun g hg ↦ ?_
      rcases card_eq_two.mp (mem_powersetCard.mp hg).2 with ⟨x, y, hxy, rfl⟩
      have hset : (({x, y} : Finset α) ×ˢ {x, y}).filter (fun p ↦ p.1 ≠ p.2) =
          {(x, y), (y, x)} := by
        ext ⟨u, w⟩; simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hne⟩
          · exact absurd rfl hne
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hne
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hxy⟩
          · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, hxy.symm⟩
      rw [hset, sum_pair (by intro h; exact hxy (congr_arg Prod.fst h)), prod_pair hxy]; ring
  linarith [sum_nonneg (s := S) fun u _ ↦ sq_nonneg (z u)]

/-- Maclaurin-type homogeneous bound
`(complete r (Fin n)).lagrangianPoly p ≤ ((∑ p_i) / n) ^ r * n.choose r` for nonnegative weights
`p` when `1 ≤ r ≤ n`. -/
theorem lagrangianPoly_complete_le_pow {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (complete r (Fin n)).lagrangianPoly p ≤ ((∑ i, p i) / (n : ℝ)) ^ r * (n.choose r : ℝ) := by
  set w : ℝ := ∑ i, p i
  have hw0 : 0 ≤ w := sum_nonneg fun i _ ↦ hp i
  by_cases hw : w = 0
  · have hp0 : ∀ i : Fin n, p i = 0 := fun i ↦ by
      linarith [hp i, single_le_sum (fun j _ ↦ hp j) (mem_univ i)]
    have hpoly0 : (complete r (Fin n)).lagrangianPoly p = 0 := by
      rw [lagrangianPoly_def]; refine sum_eq_zero fun e he ↦ ?_
      rcases card_pos.mp (by rw [(complete r (Fin n)).edge_card e he]; omega) with ⟨i, hi⟩
      exact prod_eq_zero hi (hp0 i)
    rw [hpoly0, hw, zero_div, zero_pow (by omega : r ≠ 0), zero_mul]
  · let q : Fin n → ℝ := w⁻¹ • p
    have hq_simp : q ∈ simplexSet (Fin n) := by
      rw [mem_simplexSet_iff]; refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hw0) (hp i), ?_⟩
      simp only [q, Pi.smul_apply, smul_eq_mul, ← mul_sum]; exact inv_mul_cancel₀ hw
    have hq_le := (complete r (Fin n)).lagrangianPoly_le_lagrangian hq_simp
    rw [lagrangian_complete hr hrn] at hq_le
    have hscale : (complete r (Fin n)).lagrangianPoly p =
        w ^ r * (complete r (Fin n)).lagrangianPoly q := by
      rw [show p = w • q by ext i; simp [q, mul_inv_cancel_left₀ hw], lagrangianPoly_smul]
    rw [hscale, div_pow]
    have := mul_le_mul_of_nonneg_left hq_le (pow_nonneg hw0 r)
    linarith [show w ^ r * ((n.choose r : ℝ) / (n : ℝ) ^ r) =
      w ^ r / (n : ℝ) ^ r * (n.choose r : ℝ) by ring]

/-! ### 2. Asymptotic Lagrangian of `yanPengB (2 * k) n` -/

private lemma lagrangianPoly_yanPengB_split (m n : ℕ) (x : Fin n → ℝ) :
    let P := (univ : Finset (Fin n)).filter fun v ↦ v.1 < m
    let Q := (univ : Finset (Fin n)).filter fun v ↦ m ≤ v.1
    (yanPengB m n).lagrangianPoly x =
      (∑ g ∈ P.powersetCard 3, ∏ u ∈ g, x u) +
      (∑ g ∈ P.powersetCard 2, ∏ u ∈ g, x u) * (∑ v ∈ Q, x v) +
      (∑ u ∈ P, x u) * (∑ f ∈ Q.powersetCard 2, ∏ v ∈ f, x v) := by
  intro P Q
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro v hvP hvQ
    have h1 := (mem_filter.mp hvP).2; have h2 := (mem_filter.mp hvQ).2; omega
  have hunion : P ∪ Q = univ := by
    ext v; simp only [P, Q, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact lt_or_ge v.1 m
  let E (r s : ℕ) := ((P ∪ Q).powersetCard (r + s)).filter
    fun e ↦ e ∩ P ∈ P.powersetCard r ∧ #(e ∩ Q) = s
  have hedges : (yanPengB m n).edges = E 3 0 ∪ (E 2 1 ∪ E 1 2) := by
    ext e
    have hfilter_eq : e.filter (fun v : Fin n ↦ v.1 < m) = e ∩ P := by ext v; simp [P]
    have hcard_split : #e = #(e ∩ P) + #(e ∩ Q) := by
      rw [← card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left, hunion, inter_univ]
    simp only [mem_edges_yanPengB_iff, hfilter_eq, E, hunion, mem_union, mem_filter,
      mem_powersetCard, subset_univ, true_and, inter_subset_right]
    constructor
    · rintro ⟨hc, hne⟩; have hpos : 1 ≤ #(e ∩ P) := card_pos.mpr hne
      rcases (by omega : #(e ∩ P) = 3 ∨ #(e ∩ P) = 2 ∨ #(e ∩ P) = 1) with h3 | h2 | h1
      · exact Or.inl ⟨hc, h3, by omega⟩
      · exact Or.inr (Or.inl ⟨hc, h2, by omega⟩)
      · exact Or.inr (Or.inr ⟨hc, h1, by omega⟩)
    · rintro (⟨hc, h3, _⟩ | ⟨hc, h2, _⟩ | ⟨hc, h1, _⟩) <;> exact ⟨hc, card_pos.mp (by omega)⟩
  have hE_disj : ∀ r₁ s₁ r₂ s₂, r₁ ≠ r₂ → Disjoint (E r₁ s₁) (E r₂ s₂) :=
    fun r₁ s₁ r₂ s₂ hne ↦ by
      rw [Finset.disjoint_left]; intro e he₁ he₂
      exact hne (((mem_powersetCard.mp (mem_filter.mp he₁).2.1).2).symm.trans
        (mem_powersetCard.mp (mem_filter.mp he₂).2.1).2)
  rw [lagrangianPoly_def, hedges, sum_union (disjoint_union_right.mpr
      ⟨hE_disj 3 0 2 1 (by omega), hE_disj 3 0 1 2 (by omega)⟩),
    sum_union (hE_disj 2 1 1 2 (by omega))]
  dsimp only [E]
  rw [sum_disjoint_split_powersetCard hdisj (Subset.refl (P.powersetCard 3)) (s := 0) x,
    sum_disjoint_split_powersetCard hdisj (Subset.refl (P.powersetCard 2)) (s := 1) x,
    sum_disjoint_split_powersetCard hdisj (Subset.refl (P.powersetCard 1)) (s := 2) x]
  simp only [powersetCard_zero, powersetCard_one, sum_singleton, prod_empty, mul_one, sum_map,
    Function.Embedding.coeFn_mk, prod_singleton]; ring

/-- For every `k ≥ 1` and `n : ℕ`, the Lagrangian of `yanPengB (2 * k) n` is at most
`yanPengAlpha k / 6`. -/
theorem lagrangian_yanPengB_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (yanPengB (2 * k) n).lagrangian ≤ yanPengAlpha k / 6 := by
  by_cases hn : n = 0
  · subst hn; rw [lagrangian_of_isEmpty]; exact (div_pos (yanPengAlpha_pos hk) (by norm_num)).le
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    rcases (yanPengB (2 * k) n).exists_isOptimalWeight with ⟨z, hzOpt⟩
    rcases isOptimalWeight_iff.mp hzOpt with ⟨hzSimp, hzEq⟩
    rcases mem_simplexSet_iff.mp hzSimp with ⟨hz_nn, hz_sum⟩
    let P := (univ : Finset (Fin n)).filter fun v ↦ v.1 < 2 * k
    let Q := (univ : Finset (Fin n)).filter fun v ↦ 2 * k ≤ v.1
    have hdisjPQ : Disjoint P Q := by
      rw [Finset.disjoint_left]; intro v hvP hvQ
      have h1 := (mem_filter.mp hvP).2; have h2 := (mem_filter.mp hvQ).2; omega
    have hunionPQ : P ∪ Q = univ := by
      ext v; simp only [P, Q, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact lt_or_ge v.1 (2 * k)
    let a : ℝ := ∑ v ∈ P, z v
    have ha0 : 0 ≤ a := sum_nonneg fun v _ ↦ hz_nn v
    have hQ_sum : ∑ v ∈ Q, z v = 1 - a := by
      have : a + ∑ v ∈ Q, z v = 1 := by rw [← sum_union hdisjPQ, hunionPQ]; exact hz_sum
      linarith
    have ha_le : a ≤ 1 := by linarith [sum_nonneg (s := Q) fun v _ ↦ hz_nn v]
    let p : Fin (2 * k) → ℝ := fun i ↦ if hi : i.1 < n then z ⟨i.1, hi⟩ else 0
    have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ by
      dsimp only [p]; split_ifs
      · exact hz_nn _
      · exact le_rfl
    have hp_sum : ∑ i : Fin (2 * k), p i = a := by
      rw [← sum_filter_add_sum_filter_not univ (fun i : Fin (2 * k) ↦ i.1 < n)]
      have h0 : ∑ i ∈ univ.filter (fun i : Fin (2 * k) ↦ ¬i.1 < n), p i = 0 :=
        sum_eq_zero fun i hi ↦ by
          dsimp only [p]; exact dite_eq_right_iff.mpr fun h ↦ absurd h (mem_filter.mp hi).2
      rw [h0, add_zero]
      refine sum_bij (fun i hi ↦ (⟨i.1, (mem_filter.mp hi).2⟩ : Fin n))
        (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, i.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
        (fun v hv ↦ ⟨⟨v.1, (mem_filter.mp hv).2⟩, mem_filter.mpr ⟨mem_univ _, v.2⟩, rfl⟩)
        fun i hi ↦ by
          dsimp only [p]; split_ifs with h
          · rfl
          · exact absurd (mem_filter.mp hi).2 h
    have hP_pow : ∀ r : ℕ, ∑ g ∈ P.powersetCard r, ∏ u ∈ g, z u ≤
        (complete r (Fin (2 * k))).lagrangianPoly p := fun r ↦ by
      rw [lagrangianPoly_def]
      let emb : Finset (Fin n) → Finset (Fin (2 * k)) := fun g ↦
        (univ : Finset (Fin (2 * k))).filter fun i ↦ ∃ hi : i.1 < n, (⟨i.1, hi⟩ : Fin n) ∈ g
      have hemb_img : ∀ g ∈ P.powersetCard r, emb g ∈ (complete r (Fin (2 * k))).edges ∧
          ∏ i ∈ emb g, p i = ∏ u ∈ g, z u := fun g hg ↦ by
        rcases mem_powersetCard.mp hg with ⟨hgP, hgc⟩
        have hbij : #(emb g) = #g := by
          refine card_bij (fun i hi ↦ (⟨i.1, (mem_filter.mp hi).2.choose⟩ : Fin n))
            (fun i hi ↦ (mem_filter.mp hi).2.choose_spec)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
            fun u hu ↦ ⟨⟨u.1, (mem_filter.mp (hgP hu)).2⟩,
              mem_filter.mpr ⟨mem_univ _, u.2, hu⟩, rfl⟩
        refine ⟨mem_edges_complete.mpr (hbij.trans hgc), ?_⟩
        refine prod_bij (fun i hi ↦ (⟨i.1, (mem_filter.mp hi).2.choose⟩ : Fin n))
          (fun i hi ↦ (mem_filter.mp hi).2.choose_spec)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
          (fun u hu ↦ ⟨⟨u.1, (mem_filter.mp (hgP hu)).2⟩,
            mem_filter.mpr ⟨mem_univ _, u.2, hu⟩, rfl⟩)
          fun i hi ↦ by
            dsimp only [p]; split_ifs with h
            · rfl
            · exact absurd (mem_filter.mp hi).2.choose h
      have hemb_inj : Set.InjOn emb (P.powersetCard r) := fun g₁ hg₁ g₂ hg₂ heq ↦ by
        ext u; constructor <;> intro hu
        · have huP := (mem_filter.mp ((mem_powersetCard.mp hg₁).1 hu)).2
          have hmem : (⟨u.1, huP⟩ : Fin (2 * k)) ∈ emb g₂ := by
            rw [← heq]; exact mem_filter.mpr ⟨mem_univ _, u.2, hu⟩
          exact (mem_filter.mp hmem).2.choose_spec
        · have huP := (mem_filter.mp ((mem_powersetCard.mp hg₂).1 hu)).2
          have hmem : (⟨u.1, huP⟩ : Fin (2 * k)) ∈ emb g₁ := by
            rw [heq]; exact mem_filter.mpr ⟨mem_univ _, u.2, hu⟩
          exact (mem_filter.mp hmem).2.choose_spec
      rw [← sum_congr rfl fun g hg ↦ (hemb_img g hg).2,
        ← sum_image (f := fun e : Finset (Fin (2 * k)) ↦ ∏ i ∈ e, p i) hemb_inj]
      exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun g hg ↦ (hemb_img g hg).1)
        fun _ _ _ ↦ prod_nonneg fun i _ ↦ hp_nn i
    have ht3 : ∑ g ∈ P.powersetCard 3, ∏ u ∈ g, z u ≤
        (a / (2 * (k : ℝ))) ^ 3 * ((2 * k).choose 3 : ℝ) := by
      by_cases hk2 : 3 ≤ 2 * k
      · have hle := (hP_pow 3).trans (lagrangianPoly_complete_le_pow (by norm_num) hk2 hp_nn)
        rwa [hp_sum, Nat.cast_mul, Nat.cast_ofNat] at hle
      · have hP_lt : #P < 3 := by
          dsimp only [P]; rw [card_fin_filter_lt]; omega
        rw [powersetCard_eq_empty.mpr hP_lt, sum_empty]; positivity
    have ht2 : ∑ g ∈ P.powersetCard 2, ∏ u ∈ g, z u ≤
        (a / (2 * (k : ℝ))) ^ 2 * ((2 * k).choose 2 : ℝ) := by
      have hle := (hP_pow 2).trans (lagrangianPoly_complete_le_pow (by norm_num) (by omega) hp_nn)
      rwa [hp_sum, Nat.cast_mul, Nat.cast_ofNat] at hle
    have hQ2 := sum_powersetCard_two_le_sq_div_two Q z
    rw [hQ_sum] at hQ2
    have hpoly_le : (yanPengB (2 * k) n).lagrangianPoly z ≤ yanPengSec4F k a := by
      rw [lagrangianPoly_yanPengB_split (2 * k) n z, yanPengSec4F_def]
      change (∑ g ∈ P.powersetCard 3, ∏ u ∈ g, z u) +
        (∑ g ∈ P.powersetCard 2, ∏ u ∈ g, z u) * (∑ v ∈ Q, z v) +
        (∑ u ∈ P, z u) * (∑ f ∈ Q.powersetCard 2, ∏ v ∈ f, z v) ≤ _
      rw [hQ_sum]
      linarith [ht3, mul_le_mul_of_nonneg_right ht2 (by linarith : 0 ≤ 1 - a),
        mul_le_mul_of_nonneg_left hQ2 ha0]
    rw [← hzEq]
    exact hpoly_le.trans (yanPengSec4F_le_yanPengAlpha_div_six hk ⟨ha0, ha_le⟩)

/-- As `n → ∞`, the Lagrangian of `yanPengB (2 * k) n` converges to `yanPengAlpha k / 6`. -/
theorem tendsto_lagrangian_yanPengB {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ (yanPengB (2 * k) n).lagrangian) atTop (nhds (yanPengAlpha k / 6)) := by
  let a := yanPengSec4Crit k
  have ha := yanPengSec4Crit_mem_Ioo hk
  let C : ℝ := a * (1 - a) ^ 2 / 2
  have hsub_atTop : Tendsto (fun n : ℕ ↦ ((n - 2 * k : ℕ) : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b
    refine ⟨⌈b⌉₊ + 2 * k, fun n hn ↦ (Nat.le_ceil b).trans (Nat.cast_le.mpr (by omega))⟩
  have hlow_tendsto :
      Tendsto (fun n : ℕ ↦ yanPengAlpha k / 6 - C / ((n - 2 * k : ℕ) : ℝ))
        atTop (nhds (yanPengAlpha k / 6)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := yanPengAlpha k / 6)).sub
        (tendsto_const_nhds.div_atTop hsub_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * k + 1)] with n hn
    let P := (univ : Finset (Fin n)).filter fun v ↦ v.1 < 2 * k
    let Q := (univ : Finset (Fin n)).filter fun v ↦ 2 * k ≤ v.1
    have hcardP : #P = 2 * k := by dsimp only [P]; rw [card_fin_filter_lt]; omega
    have hdisjPQ : Disjoint P Q := by
      rw [Finset.disjoint_left]; intro v hvP hvQ
      have h1 := (mem_filter.mp hvP).2; have h2 := (mem_filter.mp hvQ).2; omega
    have hunionPQ : P ∪ Q = univ := by
      ext v; simp only [P, Q, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact lt_or_ge v.1 (2 * k)
    have hcardQ : #Q = n - 2 * k := by
      have htot : #P + #Q = n := by rw [← card_union_of_disjoint hdisjPQ, hunionPQ, card_fin]
      omega
    let x : Fin n → ℝ := fun v ↦
      if v.1 < 2 * k then a / (2 * (k : ℝ)) else (1 - a) / ((n - 2 * k : ℕ) : ℝ)
    have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hq_pos : (0 : ℝ) < ((n - 2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp : ∀ v ∈ P, x v = a / (2 * (k : ℝ)) := fun v hv ↦ by
      dsimp only [x]; exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_filter.mp hv).2 h
    have hq : ∀ v ∈ Q, x v = (1 - a) / ((n - 2 * k : ℕ) : ℝ) := fun v hv ↦ by
      dsimp only [x]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mem_filter.mp hv).2)
    have hsP : ∑ v ∈ P, x v = a := by
      rw [sum_congr rfl hp, sum_const, hcardP, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
        mul_div_cancel₀ _ hk_pos.ne']
    have hsQ : ∑ v ∈ Q, x v = 1 - a := by
      rw [sum_congr rfl hq, sum_const, hcardQ, nsmul_eq_mul, mul_div_cancel₀ _ hq_pos.ne']
    have hx_simp : x ∈ simplexSet (Fin n) := by
      rw [mem_simplexSet_iff]; refine ⟨fun v ↦ ?_, ?_⟩
      · dsimp only [x]; split_ifs
        · exact div_nonneg ha.1.le hk_pos.le
        · exact div_nonneg (sub_nonneg.mpr ha.2.le) hq_pos.le
      · rw [← hunionPQ, sum_union hdisjPQ, hsP, hsQ, add_sub_cancel]
    have hpow_const : ∀ (S : Finset (Fin n)) (r : ℕ) (c : ℝ), (∀ v ∈ S, x v = c) →
        ∑ g ∈ S.powersetCard r, ∏ u ∈ g, x u = ((#S).choose r : ℝ) * c ^ r := fun S r c hc ↦ by
      rw [sum_congr rfl fun g hg ↦ prod_congr rfl fun u hu ↦ hc u ((mem_powersetCard.mp hg).1 hu)]
      simp_rw [prod_const]
      rw [sum_congr rfl (g := fun _ ↦ c ^ r) fun g hg ↦ by rw [(mem_powersetCard.mp hg).2],
        sum_const, card_powersetCard, nsmul_eq_mul]
    have hpoly : (yanPengB (2 * k) n).lagrangianPoly x =
        yanPengAlpha k / 6 - C / ((n - 2 * k : ℕ) : ℝ) := by
      rw [lagrangianPoly_yanPengB_split (2 * k) n x]
      change (∑ g ∈ P.powersetCard 3, ∏ u ∈ g, x u) +
        (∑ g ∈ P.powersetCard 2, ∏ u ∈ g, x u) * (∑ v ∈ Q, x v) +
        (∑ u ∈ P, x u) * (∑ f ∈ Q.powersetCard 2, ∏ v ∈ f, x v) = _
      rw [hpow_const P 3 _ hp, hpow_const P 2 _ hp, hpow_const Q 2 _ hq, hsP, hsQ, hcardP, hcardQ,
        ← yanPengSec4F_crit_eq hk, yanPengSec4F_def]
      set m := n - 2 * k
      have hm1 : 1 ≤ m := by omega
      have hch2 : ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
        have h2 : m.choose 2 * 2 = m * (m - 1) :=
          Nat.choose_two_right m ▸ Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd
        have hcast : ((m.choose 2 * 2 : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) :=
          congr_arg Nat.cast h2
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one] at hcast
        linarith
      rw [hch2]; dsimp only [C, a]; field_simp [hk_pos.ne', hq_pos.ne']; ring
    exact hpoly ▸ (yanPengB (2 * k) n).lagrangianPoly_le_lagrangian hx_simp
  · exact Eventually.of_forall fun n ↦ lagrangian_yanPengB_le hk n

/-- As `n → ∞`, `6` times the Lagrangian of `yanPengB (2 * k) n` converges to `yanPengAlpha k`. -/
theorem tendsto_six_mul_lagrangian_yanPengB {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ 6 * (yanPengB (2 * k) n).lagrangian) atTop (nhds (yanPengAlpha k)) := by
  simpa [mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0)] using
    (tendsto_const_nhds (x := (6 : ℝ))).mul (tendsto_lagrangian_yanPengB hk)

end Papers.arxiv_2112_14943

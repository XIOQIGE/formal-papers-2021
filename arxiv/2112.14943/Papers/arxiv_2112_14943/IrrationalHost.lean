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

public import PaperLib.Combinatorics.Hypergraph.SparseAlteration
public import Papers.arxiv_2112_14943.LimitingHypergraph

/-!
# Section 4 `(2k + 1)`-Part Host and Sparse Alteration (`arXiv:2112.14943v1`)

Construction and asymptotic edge/Lagrangian lower bounds of the `(2k + 1)`-part `3`-uniform host
hypergraph `G(t)` and its locally sparse alteration `G^*(t)` in the `(2k + 1)`-st vertex part for
Section 4 of Zilong Yan and Yuejian Peng, *"Non-jumping Turán densities of hypergraphs"*
(`arXiv:2112.14943v1`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2112_14943.yanPengSec4Part`, `yanPengSec4Part_def`, `mem_yanPengSec4Part_iff`,
  `yanPengSec4LastPart`, `yanPengSec4LastPart_def`, `mem_yanPengSec4LastPart_iff`,
  `yanPengSec4LastPartEmb`, `yanPengSec4LastPartEmb_def`, `yanPengSec4LastPartEmb_apply_val`,
  `card_yanPengSec4Part`, `card_yanPengSec4LastPart`.
- `Papers.arxiv_2112_14943.yanPengSec4Host`, `yanPengSec4Host_def`,
  `mem_edges_yanPengSec4Host_iff`, `mem_edges_yanPengSec4Host_iff_inter`, `sum_transversals_eq`,
  `card_edges_yanPengSec4Host`.
- `Papers.arxiv_2112_14943.yanPengSec4AlteredHost`, `yanPengSec4AlteredHost_def`,
  `mem_edges_yanPengSec4AlteredHost_iff`, `card_edges_yanPengSec4AlteredHost`,
  `exists_yanPengSec4AlteredHost_lagrangian_ge`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2112.14943v1`):

-  and  (Section 4, lines 383–410): `yanPengSec4Part`,
  `yanPengSec4LastPart`, `yanPengSec4LastPartEmb`, `yanPengSec4Host`,
  `card_edges_yanPengSec4Host`, `yanPengSec4AlteredHost`, `card_edges_yanPengSec4AlteredHost`,
  `exists_yanPengSec4AlteredHost_lagrangian_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14943

open Finset Filter TauCeti TauCeti.UniformHypergraph

/-! ### 1. `(2k + 1)`-part vertex partition of `Fin t` -/

/-- The `i`-th small vertex part `V_{i + 1}` (`i : Fin (2 * k)`) of `Fin t`, consisting of vertices
with index in `[i * yanPengPartSmall k t, (i + 1) * yanPengPartSmall k t)`. -/
noncomputable def yanPengSec4Part (k t : ℕ) (i : Fin (2 * k)) : Finset (Fin t) :=
  univ.filter fun v : Fin t ↦
    i.1 * yanPengPartSmall k t ≤ v.1 ∧ v.1 < (i.1 + 1) * yanPengPartSmall k t

/-- Unapplied structural equation for `yanPengSec4Part`. -/
theorem yanPengSec4Part_def (k t : ℕ) (i : Fin (2 * k)) :
    yanPengSec4Part k t i = univ.filter fun v : Fin t ↦
      i.1 * yanPengPartSmall k t ≤ v.1 ∧ v.1 < (i.1 + 1) * yanPengPartSmall k t := by rfl

/-- Characterization of vertex membership in `yanPengSec4Part k t i`. -/
@[simp, grind =] theorem mem_yanPengSec4Part_iff {k t : ℕ} {i : Fin (2 * k)} {v : Fin t} :
    v ∈ yanPengSec4Part k t i ↔
      i.1 * yanPengPartSmall k t ≤ v.1 ∧ v.1 < (i.1 + 1) * yanPengPartSmall k t := by
  simp [yanPengSec4Part_def]

/-- The `(2k + 1)`-st vertex part `V_{2k + 1}` of `Fin t`, consisting of all remaining vertices
with index at least `2 * k * yanPengPartSmall k t`. -/
noncomputable def yanPengSec4LastPart (k t : ℕ) : Finset (Fin t) :=
  univ.filter fun v : Fin t ↦ 2 * k * yanPengPartSmall k t ≤ v.1

/-- Unapplied structural equation for `yanPengSec4LastPart`. -/
theorem yanPengSec4LastPart_def (k t : ℕ) :
    yanPengSec4LastPart k t =
      univ.filter fun v : Fin t ↦ 2 * k * yanPengPartSmall k t ≤ v.1 := by rfl

/-- Characterization of vertex membership in `yanPengSec4LastPart k t`. -/
@[simp, grind =] theorem mem_yanPengSec4LastPart_iff {k t : ℕ} {v : Fin t} :
    v ∈ yanPengSec4LastPart k t ↔ 2 * k * yanPengPartSmall k t ≤ v.1 := by
  simp [yanPengSec4LastPart_def]

/-- Order-preserving embedding of `Fin (yanPengPartLarge k t)` onto `yanPengSec4LastPart k t`. -/
noncomputable def yanPengSec4LastPartEmb (k t : ℕ) : Fin (yanPengPartLarge k t) ↪ Fin t where
  toFun j := ⟨2 * k * yanPengPartSmall k t + j.1, by
    have hj : j.1 < t - 2 * k * yanPengPartSmall k t := yanPengPartLarge_def k t ▸ j.2
    omega⟩
  inj' _ _ h := Fin.ext (by have := congr_arg Fin.val h; dsimp only at this; omega)

/-- Unapplied structural equation for `yanPengSec4LastPartEmb`. -/
theorem yanPengSec4LastPartEmb_def (k t : ℕ) :
    yanPengSec4LastPartEmb k t =
      ⟨fun j ↦ ⟨2 * k * yanPengPartSmall k t + j.1, by
        have hj : j.1 < t - 2 * k * yanPengPartSmall k t := yanPengPartLarge_def k t ▸ j.2
        omega⟩,
        fun _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp only at this; omega)⟩ := by rfl

/-- Underlying natural-number value of `yanPengSec4LastPartEmb k t j`. -/
@[simp, grind =] theorem yanPengSec4LastPartEmb_apply_val (k t : ℕ)
    (j : Fin (yanPengPartLarge k t)) :
    (yanPengSec4LastPartEmb k t j).1 = 2 * k * yanPengPartSmall k t + j.1 := by rfl

/-- Pairwise disjointness of the `2k` small vertex parts `yanPengSec4Part k t i`. -/
theorem disjoint_yanPengSec4Part {k t : ℕ} :
    Pairwise (Function.onFun Disjoint (yanPengSec4Part k t)) := by
  intro i j hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro v hvi hvj
  rcases mem_yanPengSec4Part_iff.mp hvi with ⟨hi1, hi2⟩
  rcases mem_yanPengSec4Part_iff.mp hvj with ⟨hj1, hj2⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have : (i.1 + 1) * yanPengPartSmall k t ≤ j.1 * yanPengPartSmall k t :=
      Nat.mul_le_mul_right _ hlt
    omega
  · have : (j.1 + 1) * yanPengPartSmall k t ≤ i.1 * yanPengPartSmall k t :=
      Nat.mul_le_mul_right _ hgt
    omega

/-- Disjointness of each small part `yanPengSec4Part k t i` from `yanPengSec4LastPart k t`. -/
theorem disjoint_yanPengSec4Part_lastPart (k t : ℕ) (i : Fin (2 * k)) :
    Disjoint (yanPengSec4Part k t i) (yanPengSec4LastPart k t) := by
  rw [Finset.disjoint_left]; intro v hvi hvL
  rcases mem_yanPengSec4Part_iff.mp hvi with ⟨_, hi2⟩
  have hL := mem_yanPengSec4LastPart_iff.mp hvL
  have : (i.1 + 1) * yanPengPartSmall k t ≤ 2 * k * yanPengPartSmall k t :=
    Nat.mul_le_mul_right _ i.2
  omega

/-- Union of the `2k` small parts equals the initial segment `{v : Fin t | v < 2k * m₁}`. -/
theorem biUnion_yanPengSec4Part_eq (k t : ℕ) :
    univ.biUnion (yanPengSec4Part k t) =
      univ.filter fun v : Fin t ↦ v.1 < 2 * k * yanPengPartSmall k t := by
  ext v; simp only [mem_biUnion, mem_univ, true_and, mem_yanPengSec4Part_iff, mem_filter]
  constructor
  · rintro ⟨i, _, hi2⟩; exact lt_of_lt_of_le hi2 (Nat.mul_le_mul_right _ i.2)
  · intro hv
    have hm_pos : 0 < yanPengPartSmall k t := by
      by_contra hm; push Not at hm; simp [Nat.le_zero.mp hm] at hv
    refine ⟨⟨v.1 / yanPengPartSmall k t, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hv)⟩,
      ?_, ?_⟩
    · dsimp only; rw [Nat.mul_comm]; exact Nat.mul_div_le v.1 _
    · dsimp only; rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ v.1 hm_pos

private lemma map_yanPengSec4LastPartEmb (k t : ℕ) :
    (univ : Finset (Fin (yanPengPartLarge k t))).map (yanPengSec4LastPartEmb k t) =
      yanPengSec4LastPart k t := by
  ext v; simp only [Finset.mem_map, mem_univ, true_and, mem_yanPengSec4LastPart_iff]
  constructor
  · rintro ⟨j, rfl⟩; simp
  · intro hv
    have hlt : v.1 - 2 * k * yanPengPartSmall k t < yanPengPartLarge k t := by
      have := v.2; rw [yanPengPartLarge_def]; omega
    exact ⟨⟨v.1 - 2 * k * yanPengPartSmall k t, hlt⟩, Fin.ext (by simp [Nat.add_sub_of_le hv])⟩

/-- For `k ≥ 1`, each of the `2k` small vertex parts has cardinality `yanPengPartSmall k t`. -/
theorem card_yanPengSec4Part {k : ℕ} (hk : 1 ≤ k) (t : ℕ) (i : Fin (2 * k)) :
    #(yanPengSec4Part k t i) = yanPengPartSmall k t := by
  rw [← card_fin (yanPengPartSmall k t)]
  refine (card_bij (fun (j : Fin (yanPengPartSmall k t)) _ ↦
      (⟨i.1 * yanPengPartSmall k t + j.1, ?_⟩ : Fin t)) ?_ ?_ ?_).symm
  · have h1 := Nat.mul_le_mul_right (yanPengPartSmall k t) i.2
    have h2 := two_mul_yanPengPartSmall_le hk t; have hj := j.2; nlinarith
  · intro j _; rw [mem_yanPengSec4Part_iff]; dsimp only
    have hmul : (i.1 + 1) * yanPengPartSmall k t =
        i.1 * yanPengPartSmall k t + yanPengPartSmall k t := Nat.add_one_mul _ _
    have hj := j.2; omega
  · intro _ _ _ _ h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp only at this; omega)
  · intro v hv; rcases mem_yanPengSec4Part_iff.mp hv with ⟨hv1, hv2⟩
    have hmul : (i.1 + 1) * yanPengPartSmall k t =
        i.1 * yanPengPartSmall k t + yanPengPartSmall k t := Nat.add_one_mul _ _
    exact ⟨⟨v.1 - i.1 * yanPengPartSmall k t, by omega⟩, mem_univ _,
      Fin.ext (by dsimp only; omega)⟩

/-- The `(2k + 1)`-st vertex part `yanPengSec4LastPart k t` has cardinality
`yanPengPartLarge k t`. -/
theorem card_yanPengSec4LastPart (k t : ℕ) :
    #(yanPengSec4LastPart k t) = yanPengPartLarge k t := by
  rw [← map_yanPengSec4LastPartEmb, card_map, card_fin]

/-! ### 2. Base `(2k + 1)`-part host `G(t)` and altered host `G^*(t)` -/

/-- The `(2k + 1)`-part host `3`-uniform hypergraph `G(t)` on `Fin t`, consisting of `3`-sets
either meeting three distinct small parts, two distinct small parts and the `(2k + 1)`-st part, or
one small part and two vertices of the `(2k + 1)`-st part. -/
noncomputable def yanPengSec4Host (k t : ℕ) : UniformHypergraph 3 (Fin t) where
  edges := (univ.powersetCard 3).filter fun e ↦
    (#(e ∩ yanPengSec4LastPart k t) = 0 ∧ ∀ i : Fin (2 * k), #(e ∩ yanPengSec4Part k t i) ≤ 1) ∨
    (#(e ∩ yanPengSec4LastPart k t) = 1 ∧ ∀ i : Fin (2 * k), #(e ∩ yanPengSec4Part k t i) ≤ 1) ∨
    (#(e ∩ yanPengSec4LastPart k t) = 2 ∧ ∃ i : Fin (2 * k), #(e ∩ yanPengSec4Part k t i) = 1)
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Unapplied structural equation for `yanPengSec4Host`. -/
theorem yanPengSec4Host_def (k t : ℕ) :
    yanPengSec4Host k t = ⟨(univ.powersetCard 3).filter fun e ↦
      (#(e ∩ yanPengSec4LastPart k t) = 0 ∧ ∀ i : Fin (2 * k), #(e ∩ yanPengSec4Part k t i) ≤ 1) ∨
      (#(e ∩ yanPengSec4LastPart k t) = 1 ∧ ∀ i : Fin (2 * k), #(e ∩ yanPengSec4Part k t i) ≤ 1) ∨
      (#(e ∩ yanPengSec4LastPart k t) = 2 ∧ ∃ i : Fin (2 * k), #(e ∩ yanPengSec4Part k t i) = 1),
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Characterization of edge membership in `yanPengSec4Host k t`. -/
@[simp, grind =] theorem mem_edges_yanPengSec4Host_iff {k t : ℕ} {e : Finset (Fin t)} :
    e ∈ (yanPengSec4Host k t).edges ↔
      #e = 3 ∧
      ((#(e ∩ yanPengSec4LastPart k t) = 0 ∧
          ∀ i : Fin (2 * k), #(e ∩ yanPengSec4Part k t i) ≤ 1) ∨
        (#(e ∩ yanPengSec4LastPart k t) = 1 ∧
          ∀ i : Fin (2 * k), #(e ∩ yanPengSec4Part k t i) ≤ 1) ∨
        (#(e ∩ yanPengSec4LastPart k t) = 2 ∧
          ∃ i : Fin (2 * k), #(e ∩ yanPengSec4Part k t i) = 1)) := by
  simp [yanPengSec4Host_def, mem_powersetCard]

/-- Equivalent intersection-cap characterization of edges in `yanPengSec4Host k t`: `#e = 3`,
at most `2` vertices in `yanPengSec4LastPart k t`, and at most `1` vertex in each small part. -/
theorem mem_edges_yanPengSec4Host_iff_inter {k t : ℕ} {e : Finset (Fin t)} :
    e ∈ (yanPengSec4Host k t).edges ↔
      #e = 3 ∧ #(e ∩ yanPengSec4LastPart k t) ≤ 2 ∧
        ∀ i : Fin (2 * k), #(e ∩ yanPengSec4Part k t i) ≤ 1 := by
  have hpart_disj : Disjoint (univ.biUnion (yanPengSec4Part k t)) (yanPengSec4LastPart k t) := by
    rw [biUnion_yanPengSec4Part_eq, Finset.disjoint_left]; intro v hv1 hv2
    have h1 := (mem_filter.mp hv1).2; have h2 := mem_yanPengSec4LastPart_iff.mp hv2; omega
  have hpart_union : univ.biUnion (yanPengSec4Part k t) ∪ yanPengSec4LastPart k t = univ := by
    rw [biUnion_yanPengSec4Part_eq]; ext v
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_yanPengSec4LastPart_iff, iff_true]
    exact lt_or_ge v.1 _
  have hsum_card : #e = (∑ i : Fin (2 * k), #(e ∩ yanPengSec4Part k t i)) +
      #(e ∩ yanPengSec4LastPart k t) := by
    have he_eq : e = (e ∩ univ.biUnion (yanPengSec4Part k t)) ∪ (e ∩ yanPengSec4LastPart k t) := by
      rw [← inter_union_distrib_left, hpart_union, inter_univ]
    have hpw : ((univ : Finset (Fin (2 * k))) : Set (Fin (2 * k))).PairwiseDisjoint
        (fun i ↦ e ∩ yanPengSec4Part k t i) := fun i _ j _ hij ↦
      (disjoint_yanPengSec4Part hij).mono inter_subset_right inter_subset_right
    conv_lhs => rw [he_eq]
    rw [card_union_of_disjoint (hpart_disj.mono inter_subset_right inter_subset_right),
      inter_biUnion, card_biUnion hpw]
  rw [mem_edges_yanPengSec4Host_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hc, ⟨h0, hall⟩ | ⟨h1, hall⟩ | ⟨h2, i, hi⟩⟩
    · exact ⟨hc, by omega, hall⟩
    · exact ⟨hc, by omega, hall⟩
    · refine ⟨hc, by omega, fun j ↦ ?_⟩
      by_cases hij : j = i
      · subst hij; omega
      · have hsub := sum_le_sum_of_subset (f := fun l ↦ #(e ∩ yanPengSec4Part k t l))
          (subset_univ ({i, j} : Finset (Fin (2 * k))))
        rw [sum_pair (Ne.symm hij)] at hsub; omega
  · rintro ⟨hc, hL, hall⟩; refine ⟨hc, ?_⟩
    rcases (by omega : #(e ∩ yanPengSec4LastPart k t) = 0 ∨
        #(e ∩ yanPengSec4LastPart k t) = 1 ∨ #(e ∩ yanPengSec4LastPart k t) = 2) with
      h0 | h1 | h2
    · exact Or.inl ⟨h0, hall⟩
    · exact Or.inr (Or.inl ⟨h1, hall⟩)
    · refine Or.inr (Or.inr ⟨h2, ?_⟩)
      have hsum1 : ∑ i : Fin (2 * k), #(e ∩ yanPengSec4Part k t i) = 1 := by omega
      have hne0 : ∃ i ∈ (univ : Finset (Fin (2 * k))), #(e ∩ yanPengSec4Part k t i) ≠ 0 := by
        by_contra h; push Not at h; rw [sum_eq_zero h] at hsum1; omega
      rcases hne0 with ⟨i, _, hi0⟩; have hi_le := hall i; exact ⟨i, by omega⟩

/-- Monomial sum over `r`-element partial transversals of pairwise disjoint blocks
`B : Fin n → Finset α` equals `(complete r (Fin n)).lagrangianPoly (fun i ↦ ∑ u ∈ B i, w u)`. -/
theorem sum_transversals_eq {α : Type*} [DecidableEq α] {n : ℕ}
    (B : Fin n → Finset α) (hdisj : Pairwise (Function.onFun Disjoint B)) (r : ℕ) (w : α → ℝ) :
    ∑ g ∈ ((univ.biUnion B).powersetCard r).filter (fun g ↦ ∀ i : Fin n, #(g ∩ B i) ≤ 1),
      ∏ u ∈ g, w u =
    (complete r (Fin n)).lagrangianPoly (fun i ↦ ∑ u ∈ B i, w u) := by
  let T := ((univ.biUnion B).powersetCard r).filter fun g ↦ ∀ i : Fin n, #(g ∩ B i) ≤ 1
  let idxOf (g : Finset α) : Finset (Fin n) := univ.filter fun i ↦ (g ∩ B i).Nonempty
  have hidx_card : ∀ g ∈ T, #(idxOf g) = r := fun g hg ↦ by
    rcases mem_filter.mp hg with ⟨hg_pc, hg_le⟩
    rcases mem_powersetCard.mp hg_pc with ⟨hg_sub, hgc⟩
    have hg_bi : g = univ.biUnion (fun i ↦ g ∩ B i) := by
      rw [← inter_biUnion, inter_eq_left.mpr hg_sub]
    have hpw : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (fun i ↦ g ∩ B i) :=
      fun i _ j _ hij ↦ (hdisj hij).mono inter_subset_right inter_subset_right
    have hsum : #g = ∑ i : Fin n, #(g ∩ B i) := by conv_lhs => rw [hg_bi]; exact card_biUnion hpw
    have hterm : ∀ i : Fin n, #(g ∩ B i) = if i ∈ idxOf g then 1 else 0 := fun i ↦ by
      simp only [idxOf, mem_filter, mem_univ, true_and]
      by_cases hne : (g ∩ B i).Nonempty
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
        have hpos := card_pos.mpr hne; have hle := hg_le i; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, not_nonempty_iff_eq_empty.mp hne, card_empty]
    rw [← hgc, hsum, sum_congr rfl fun i _ ↦ hterm i, sum_boole, Nat.cast_id, filter_mem_eq_inter,
      univ_inter]
  have hT_part : T = (complete r (Fin n)).edges.biUnion (fun I ↦ T.filter fun g ↦ idxOf g = I) := by
    ext g; simp only [mem_biUnion, mem_edges_complete, mem_filter]
    exact ⟨fun hg ↦ ⟨idxOf g, hidx_card g hg, hg, rfl⟩, fun ⟨_, _, hg, _⟩ ↦ hg⟩
  have hfib_disj : ((complete r (Fin n)).edges : Set (Finset (Fin n))).PairwiseDisjoint
      (fun I ↦ T.filter fun g ↦ idxOf g = I) := fun I₁ _ I₂ _ hne ↦ by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro g hg₁ hg₂
    exact hne (((mem_filter.mp hg₁).2).symm.trans (mem_filter.mp hg₂).2)
  change ∑ g ∈ T, ∏ u ∈ g, w u = _
  rw [lagrangianPoly_def, hT_part, sum_biUnion hfib_disj]; refine sum_congr rfl fun I hI ↦ ?_
  have hIr : #I = r := mem_edges_complete.mp hI
  rw [← prod_coe_sort I (fun i ↦ ∑ u ∈ B i, w u), prod_univ_sum]
  have hpi_inj : ∀ φ ∈ Fintype.piFinset (fun i : ↥I ↦ B i.1), Function.Injective φ :=
    fun φ hφ i j hij ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj (Subtype.val_injective.ne hne))
        (Fintype.mem_piFinset.mp hφ i) (hij ▸ Fintype.mem_piFinset.mp hφ j)
  have hpi_in : ∀ φ ∈ Fintype.piFinset (fun i : ↥I ↦ B i.1), ∀ i : ↥I,
      ((univ : Finset ↥I).image φ) ∩ B i.1 = {φ i} := fun φ hφ i ↦ by
    ext u; simp only [mem_inter, mem_image, mem_univ, true_and, mem_singleton]
    refine ⟨?_, fun hu ↦ ⟨⟨i, hu.symm⟩, hu ▸ Fintype.mem_piFinset.mp hφ i⟩⟩
    rintro ⟨⟨j, rfl⟩, hjB⟩
    have : j = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj (Subtype.val_injective.ne hne))
        (Fintype.mem_piFinset.mp hφ j) hjB
    rw [this]
  refine (sum_bij (fun (φ : ∀ i : ↥I, α) _ ↦ (univ : Finset ↥I).image φ) ?_ ?_ ?_ ?_).symm
  · intro φ hφ
    have hinter_out : ∀ k : Fin n, k ∉ I → ((univ : Finset ↥I).image φ) ∩ B k = ∅ :=
      fun k hk ↦ by
        ext u; simp only [mem_inter, mem_image, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨⟨j, rfl⟩, hjB⟩
        exact Finset.disjoint_left.mp (hdisj (fun h : j.1 = k ↦ hk (h ▸ j.2)))
          (Fintype.mem_piFinset.mp hφ j) hjB
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro u hu; rcases mem_image.mp hu with ⟨i, _, rfl⟩
      exact mem_biUnion.mpr ⟨i.1, mem_univ _, Fintype.mem_piFinset.mp hφ i⟩
    · rw [card_image_of_injective _ (hpi_inj φ hφ), card_univ, Fintype.card_coe, hIr]
    · intro k; by_cases hk : k ∈ I
      · rw [hpi_in φ hφ ⟨k, hk⟩, card_singleton]
      · rw [hinter_out k hk, card_empty]; omega
    · ext k; simp only [idxOf, mem_filter, mem_univ, true_and]
      by_cases hk : k ∈ I
      · rw [hpi_in φ hφ ⟨k, hk⟩]; simp [hk]
      · rw [hinter_out k hk]; simp [hk]
  · intro φ₁ h₁ φ₂ h₂ heq; funext i
    exact singleton_injective (by rw [← hpi_in φ₁ h₁ i, heq, hpi_in φ₂ h₂ i])
  · intro g hg; rcases mem_filter.mp hg with ⟨hgT, hgI⟩
    have hgc : #g = r := (mem_powersetCard.mp (mem_filter.mp hgT).1).2
    have hne : ∀ i : ↥I, (g ∩ B i.1).Nonempty := fun i ↦
      (mem_filter.mp (show i.1 ∈ idxOf g by rw [hgI]; exact i.2)).2
    let φ : ∀ i : ↥I, α := fun i ↦ (hne i).choose
    have hφ_mem : ∀ i : ↥I, φ i ∈ g ∩ B i.1 := fun i ↦ (hne i).choose_spec
    have hφ_pi : φ ∈ Fintype.piFinset (fun i : ↥I ↦ B i.1) :=
      Fintype.mem_piFinset.mpr fun i ↦ (mem_inter.mp (hφ_mem i)).2
    refine ⟨φ, hφ_pi, eq_of_subset_of_card_le (fun u hu ↦ by
      rcases mem_image.mp hu with ⟨i, _, rfl⟩; exact (mem_inter.mp (hφ_mem i)).1) ?_⟩
    rw [card_image_of_injective _ (hpi_inj φ hφ_pi), card_univ, Fintype.card_coe, hIr, hgc]
  · intro φ hφ; exact (prod_image fun i _ j _ hij ↦ hpi_inj φ hφ hij).symm

/-- Exact edge count of `yanPengSec4Host k t` in terms of `yanPengPartSmall k t` and
`yanPengPartLarge k t` for `k ≥ 1`. -/
theorem card_edges_yanPengSec4Host {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    #(yanPengSec4Host k t).edges =
      (2 * k).choose 3 * (yanPengPartSmall k t) ^ 3 +
      (2 * k).choose 2 * (yanPengPartSmall k t) ^ 2 * (yanPengPartLarge k t) +
      2 * k * (yanPengPartSmall k t) * (yanPengPartLarge k t).choose 2 := by
  let P := univ.biUnion (yanPengSec4Part k t)
  let Q := yanPengSec4LastPart k t
  have hdisj : Disjoint P Q := by
    dsimp only [P, Q]; rw [biUnion_yanPengSec4Part_eq, Finset.disjoint_left]; intro v hv1 hv2
    have h1 := (mem_filter.mp hv1).2; have h2 := mem_yanPengSec4LastPart_iff.mp hv2; omega
  have hunion : P ∪ Q = univ := by
    dsimp only [P, Q]; rw [biUnion_yanPengSec4Part_eq]; ext v
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_yanPengSec4LastPart_iff, iff_true]
    exact lt_or_ge v.1 _
  let S (r : ℕ) := (P.powersetCard r).filter
    fun g ↦ ∀ i : Fin (2 * k), #(g ∩ yanPengSec4Part k t i) ≤ 1
  let E (r s : ℕ) := ((P ∪ Q).powersetCard (r + s)).filter
    fun e ↦ e ∩ P ∈ S r ∧ #(e ∩ Q) = s
  have hedges : (yanPengSec4Host k t).edges = E 3 0 ∪ (E 2 1 ∪ E 1 2) := by
    ext e
    have hcard_split : #e = #(e ∩ P) + #(e ∩ Q) := by
      rw [← card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left, hunion, inter_univ]
    have hpart_inter : ∀ i : Fin (2 * k),
        (e ∩ P) ∩ yanPengSec4Part k t i = e ∩ yanPengSec4Part k t i := fun i ↦ by
      rw [inter_assoc,
        inter_eq_right.mpr (subset_biUnion_of_mem (yanPengSec4Part k t) (mem_univ i))]
    simp only [mem_edges_yanPengSec4Host_iff_inter, E, S, hunion, mem_union, mem_filter,
      mem_powersetCard, subset_univ, true_and, inter_subset_right, hpart_inter]
    change (#e = 3 ∧ #(e ∩ Q) ≤ 2 ∧ _) ↔ _
    constructor
    · rintro ⟨hc, hL, hall⟩
      rcases (by omega : #(e ∩ Q) = 0 ∨ #(e ∩ Q) = 1 ∨ #(e ∩ Q) = 2) with h0 | h1 | h2
      · exact Or.inl ⟨hc, ⟨by omega, hall⟩, h0⟩
      · exact Or.inr (Or.inl ⟨hc, ⟨by omega, hall⟩, h1⟩)
      · exact Or.inr (Or.inr ⟨hc, ⟨by omega, hall⟩, h2⟩)
    · rintro (⟨hc, ⟨_, hall⟩, h0⟩ | ⟨hc, ⟨_, hall⟩, h1⟩ | ⟨hc, ⟨_, hall⟩, h2⟩) <;>
        exact ⟨hc, by omega, hall⟩
  have hE_disj : ∀ r₁ s₁ r₂ s₂, s₁ ≠ s₂ → Disjoint (E r₁ s₁) (E r₂ s₂) :=
    fun r₁ s₁ r₂ s₂ hne ↦ by
      rw [Finset.disjoint_left]; intro e he₁ he₂
      exact hne (((mem_filter.mp he₁).2.2).symm.trans (mem_filter.mp he₂).2.2)
  have hS_card : ∀ r, (#(S r) : ℝ) = ((2 * k).choose r : ℝ) * (yanPengPartSmall k t : ℝ) ^ r :=
    fun r ↦ by
      have htr := sum_transversals_eq (yanPengSec4Part k t) disjoint_yanPengSec4Part r (fun _ ↦ 1)
      simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one, lagrangianPoly_def] at htr
      rw [htr, sum_congr rfl (g := fun _ ↦ (yanPengPartSmall k t : ℝ) ^ r) fun I hI ↦ by
          rw [prod_congr rfl (g := fun _ ↦ (yanPengPartSmall k t : ℝ)) fun i _ ↦ by
              rw [card_yanPengSec4Part hk t i],
            prod_const, mem_edges_complete.mp hI],
        sum_const, card_edges_complete, Fintype.card_fin, nsmul_eq_mul]
  have hcast : (#(yanPengSec4Host k t).edges : ℝ) =
      (((2 * k).choose 3 * (yanPengPartSmall k t) ^ 3 +
        (2 * k).choose 2 * (yanPengPartSmall k t) ^ 2 * (yanPengPartLarge k t) +
        2 * k * (yanPengPartSmall k t) * (yanPengPartLarge k t).choose 2 : ℕ) : ℝ) := by
    rw [show (#(yanPengSec4Host k t).edges : ℝ) =
        ∑ e ∈ (yanPengSec4Host k t).edges, ∏ _ ∈ e, (1 : ℝ) by simp,
      hedges, sum_union (disjoint_union_right.mpr
        ⟨hE_disj 3 0 2 1 (by omega), hE_disj 3 0 1 2 (by omega)⟩),
      sum_union (hE_disj 2 1 1 2 (by omega))]
    dsimp only [E]
    rw [sum_disjoint_split_powersetCard hdisj (filter_subset _ (P.powersetCard 3)) (s := 0) _,
      sum_disjoint_split_powersetCard hdisj (filter_subset _ (P.powersetCard 2)) (s := 1) _,
      sum_disjoint_split_powersetCard hdisj (filter_subset _ (P.powersetCard 1)) (s := 2) _]
    simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one, card_powersetCard,
      show Q = yanPengSec4LastPart k t from rfl, card_yanPengSec4LastPart]
    rw [hS_card 3, hS_card 2, hS_card 1]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_one]; push_cast; ring
  exact Nat.cast_inj.mp hcast

/-- The altered `(2k + 1)`-part host `3`-uniform hypergraph `G^*(t)` obtained by inserting `A`
into the `(2k + 1)`-st vertex part `yanPengSec4LastPart k t`. -/
noncomputable def yanPengSec4AlteredHost (k t : ℕ)
    (A : UniformHypergraph 3 (Fin (yanPengPartLarge k t))) : UniformHypergraph 3 (Fin t) where
  edges := (yanPengSec4Host k t).edges ∪
    A.edges.map (Finset.mapEmbedding (yanPengSec4LastPartEmb k t)).toEmbedding
  edge_card e he := by
    rcases mem_union.mp he with heG | heA
    · exact (yanPengSec4Host k t).edge_card e heG
    · rcases Finset.mem_map.mp heA with ⟨f, hf, rfl⟩; simpa using A.edge_card f hf

/-- Unapplied structural equation for `yanPengSec4AlteredHost`. -/
theorem yanPengSec4AlteredHost_def (k t : ℕ)
    (A : UniformHypergraph 3 (Fin (yanPengPartLarge k t))) :
    yanPengSec4AlteredHost k t A = ⟨(yanPengSec4Host k t).edges ∪
      A.edges.map (Finset.mapEmbedding (yanPengSec4LastPartEmb k t)).toEmbedding,
      fun e he ↦ by
        rcases mem_union.mp he with heG | heA
        · exact (yanPengSec4Host k t).edge_card e heG
        · rcases Finset.mem_map.mp heA with ⟨f, hf, rfl⟩; simpa using A.edge_card f hf⟩ := by rfl

/-- Characterization of edge membership in `yanPengSec4AlteredHost k t A`. -/
@[simp, grind =] theorem mem_edges_yanPengSec4AlteredHost_iff {k t : ℕ}
    {A : UniformHypergraph 3 (Fin (yanPengPartLarge k t))} {e : Finset (Fin t)} :
    e ∈ (yanPengSec4AlteredHost k t A).edges ↔
      e ∈ (yanPengSec4Host k t).edges ∨
        ∃ f ∈ A.edges, f.map (yanPengSec4LastPartEmb k t) = e := by
  simp [yanPengSec4AlteredHost_def, Finset.mapEmbedding_apply]

/-- Exact edge count of `yanPengSec4AlteredHost k t A` as `#G(t).edges + #A.edges`. -/
theorem card_edges_yanPengSec4AlteredHost (k t : ℕ)
    (A : UniformHypergraph 3 (Fin (yanPengPartLarge k t))) :
    #(yanPengSec4AlteredHost k t A).edges = #(yanPengSec4Host k t).edges + #A.edges := by
  rw [yanPengSec4AlteredHost_def]; dsimp only
  rw [card_union_of_disjoint, card_map]
  rw [Finset.disjoint_left]; intro e heG heA
  rcases mem_edges_yanPengSec4Host_iff_inter.mp heG with ⟨_, hL, _⟩
  rcases Finset.mem_map.mp heA with ⟨f, hf, rfl⟩
  have hsub : f.map (yanPengSec4LastPartEmb k t) ⊆ yanPengSec4LastPart k t := by
    intro v hv; rcases Finset.mem_map.mp hv with ⟨j, _, rfl⟩
    rw [mem_yanPengSec4LastPart_iff, yanPengSec4LastPartEmb_apply_val]; omega
  have hc : #(f.map (yanPengSec4LastPartEmb k t) ∩ yanPengSec4LastPart k t) = 3 := by
    rw [inter_eq_left.mpr hsub, card_map, A.edge_card f hf]
  change #(f.map (yanPengSec4LastPartEmb k t) ∩ yanPengSec4LastPart k t) ≤ 2 at hL; omega

/-- For every `k ≥ 2` and `s ≥ 3`, there exist `c₁ > 0` and `T₀ ≥ 1` such that for all `t ≥ T₀`,
some `s`-locally-sparse `3`-uniform hypergraph `A` on `Fin (yanPengPartLarge k t)` raises the
Lagrangian of `yanPengSec4AlteredHost k t A` to at least `yanPengAlpha k / 6 + c₁ / t`. -/
theorem exists_yanPengSec4AlteredHost_lagrangian_ge {k s : ℕ} (hk : 2 ≤ k) (hs : 3 ≤ s) :
    ∃ c₁ > 0, ∃ T₀ ≥ 1, ∀ t ≥ T₀,
      ∃ A : UniformHypergraph 3 (Fin (yanPengPartLarge k t)),
        A.IsLocallySparse s ∧
          yanPengAlpha k / 6 + c₁ / (t : ℝ) ≤ (yanPengSec4AlteredHost k t A).lagrangian := by
  have hk1 : 1 ≤ k := by omega
  rcases exists_yanPengSec4_host_edge_bound hk with ⟨c₁, hc₁, T₁, hT₁⟩
  rcases exists_locallySparse_edges_ge (r := 3) (s := s) (by norm_num) hs
      (c := (k : ℝ)) (Nat.cast_nonneg k) with ⟨t₀, ht₀⟩
  rcases (Filter.tendsto_atTop_atTop.mp (tendsto_yanPengPartLarge_atTop hk1)) t₀ with ⟨T₂, hT₂⟩
  refine ⟨c₁, hc₁, max 1 (max T₁ T₂), le_max_left _ _, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht_T₁ : T₁ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have ht_T₂ : T₂ ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  rcases ht₀ (yanPengPartLarge k t) (hT₂ t ht_T₂) with ⟨A, hA_edges, hA_sparse⟩
  have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  refine ⟨A, hA_sparse, ?_⟩
  have hlag := (yanPengSec4AlteredHost k t A).card_edges_div_pow_le_lagrangian
  rw [Fintype.card_fin, card_edges_yanPengSec4AlteredHost, card_edges_yanPengSec4Host hk1 t,
    Nat.cast_add] at hlag
  exact ((hT₁ t ht_T₁).trans
    (div_le_div_of_nonneg_right (add_le_add_right hA_edges _) (by positivity))).trans hlag

end Papers.arxiv_2112_14943

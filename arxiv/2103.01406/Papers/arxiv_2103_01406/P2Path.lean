module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe, "The
   Secure Domination Number of Cartesian Products of Small Graphs with Paths and Cycles",
   arXiv:2103.01406, https://arxiv.org/abs/2103.01406. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01406.Defs

/-!
# The Secure Domination Number of $P_2 \mathbin{\square} P_n$

Exact determination of the secure domination number
$\gamma_s(P_2 \mathbin{\square} P_n) = \lceil (3n + 1) / 4 \rceil$ for all $n \ge 2$ (together with
$\gamma_s(P_2 \mathbin{\square} P_1) = 1$), via column-type balance identities, second-end copy
structure, forbidden `101101` patterns, congruence constraints modulo `4` on internal empty copies,
exclusion of type-`2` copies (`020` blocks), and strong induction over `n`, formalized in Lean with
standard Lean axioms.

## Main declarations

- **Column balance and base case**: `typeCount_zero_eq_ceil_div_four_add_typeCount_two`,
  `secureDominationNumber_pathGraph_two_boxProd_pathGraph_one`.
- **Second-end structure and forbidden `101101` pattern**:
  `p2_path_second_end_colType_zero`, `not_pattern_101101_of_interior_adj`,
  `not_pattern_101101_pathGraph_two`, `not_pattern_101101_cycleGraph_two`,
  `not_pattern_101101_mobiusLadder`.
- **Modulo-`4` reduction, absence of type-`2` copies, and main theorem**:
  `mod_four_eq_zero_and_internal_colType_zero`, `typeCount_two_eq_zero_of_card_eq`,
  `secureDominationNumber_pathGraph_two_boxProd_pathGraph`.

## Source correspondence

- Section 4: `\label{eq-P2Pnm0}`, `\label{lem-P2PnG2}`, `\label{lem-P2Pn101101}`,
  `\label{lem-P2Pn0mod4}`, `\label{lem-P2Pnm20}`, `\label{thm-P2xPn}`.
  Note on indexing: the source numbers copies $P_2^1, \dots, P_2^k$ from `1` to `k`, whereas
  `Fin k` is `0`-indexed (`0` to `k - 1`), so the `1`-indexed copy $P_2^m$ corresponds to
  `i : Fin k` with `i.val + 1 = m` (internal copies `3 ≤ m ≤ k - 2` correspond to
  `2 ≤ i.val ≤ k - 3`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_01406

open SimpleGraph

/-! ### 1. Equation on Empty-Column Count and Basic Column Helpers -/

private instance instDecidableRelBoxProdAdjP2 {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G □ H).Adj :=
  fun x y ↦ decidable_of_iff' (G.Adj x.1 y.1 ∧ x.2 = y.2 ∨ H.Adj x.2 y.2 ∧ x.1 = y.1) Iff.rfl

/-- Column balance specialized to $|S| = \lceil (3k - 3) / 4 \rceil$:
$m_0 = \lceil k / 4 \rceil + m_2$. -/
theorem typeCount_zero_eq_ceil_div_four_add_typeCount_two {k : ℕ} (hk : 1 ≤ k)
    {S : Finset (Fin 2 × Fin k)} (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) :
    typeCount S 0 = ⌈(k : ℚ) / 4⌉₊ + typeCount S 2 := by
  have hbal := balance_fin2 S
  rw [hcard, ceil_three_mul_sub_three_div_four hk] at hbal
  rw [ceil_div_four]; omega

private lemma adj_p2_path_iff {k : ℕ} (r₁ r₂ : Fin 2) (c₁ c₂ : Fin k) :
    (pathGraph 2 □ pathGraph k).Adj (r₁, c₁) (r₂, c₂) ↔
      (r₂ = r₁.rev ∧ c₂ = c₁) ∨ (r₂ = r₁ ∧ (c₁.val + 1 = c₂.val ∨ c₂.val + 1 = c₁.val)) := by
  have := r₁.isLt; have := r₂.isLt
  rw [boxProd_adj, pathGraph_adj, pathGraph_adj]; simp only [Fin.ext_iff, Fin.val_rev]; omega

private lemma colType_le_two {k : ℕ} (S : Finset (Fin 2 × Fin k)) (i : Fin k) :
    colType S i ≤ 2 := by simpa using colType_le_card S i

private lemma colType_eq_two_iff {k : ℕ} (S : Finset (Fin 2 × Fin k)) (i : Fin k) :
    colType S i = 2 ↔ ∀ r : Fin 2, (r, i) ∈ S := by
  rw [colType_def]; refine ⟨fun h r ↦ ?_, fun h ↦ ?_⟩
  · have heq : colFinset S i = Finset.univ := Finset.eq_univ_of_card _ (by simpa using h)
    exact (mem_colFinset S i r).mp (heq ▸ Finset.mem_univ r)
  · simp [Finset.eq_univ_iff_forall.mpr fun r ↦ (mem_colFinset S i r).mpr (h r)]

private lemma typeCount_pos_of_colType_eq {k t : ℕ} {S : Finset (Fin 2 × Fin k)} (i : Fin k)
    (hi : colType S i = t) : 0 < typeCount S t :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private lemma colType_ne_two_of_typeCount_two_eq_zero {k : ℕ} {S : Finset (Fin 2 × Fin k)}
    (hm2 : typeCount S 2 = 0) (i : Fin k) : colType S i ≠ 2 :=
  fun h ↦ absurd (typeCount_pos_of_colType_eq i h) (by omega)

private lemma exists_row_of_colType_eq_one {k : ℕ} {S : Finset (Fin 2 × Fin k)} {i : Fin k}
    (hi : colType S i = 1) : ∃ r : Fin 2, (r, i) ∈ S ∧ (r.rev, i) ∉ S := by
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hi
  refine ⟨r, (mem_colFinset S i r).mp (hr ▸ Finset.mem_singleton_self r), fun hrev ↦ ?_⟩
  have hm := hr ▸ (mem_colFinset S i r.rev).mpr hrev
  rw [Finset.mem_singleton, Fin.ext_iff, Fin.val_rev] at hm; have := r.isLt; omega

private lemma notMem_rev_of_colType_eq_one {k : ℕ} {S : Finset (Fin 2 × Fin k)} {i : Fin k}
    {r : Fin 2} (hi : colType S i = 1) (hr : (r, i) ∈ S) : (r.rev, i) ∉ S := by
  obtain ⟨u, _, hurev⟩ := exists_row_of_colType_eq_one hi
  by_cases hru : r = u
  · exact hru ▸ hurev
  · have : r = u.rev := by
      have := r.isLt; have := u.isLt
      ext; simp only [Fin.val_rev]; simp only [Fin.ext_iff] at hru; omega
    exact absurd (this ▸ hr) hurev

/-- Reversal automorphism of `pathGraph 2 □ pathGraph k` along the path factor. -/
private abbrev pathColRevIso (k : ℕ) : pathGraph 2 □ pathGraph k ≃g pathGraph 2 □ pathGraph k :=
  boxProdCongr Iso.refl (pathRevIso k)

private lemma pathColRevIso_apply {k : ℕ} (r : Fin 2) (c : Fin k) :
    pathColRevIso k (r, c) = (r, c.rev) := rfl

private lemma isSecureDominatingSet_map_pathColRevIso {k : ℕ} {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ pathGraph k) (S : Set (Fin 2 × Fin k))) :
    IsSecureDominatingSet (pathGraph 2 □ pathGraph k)
      ((S.map (pathColRevIso k).toEquiv.toEmbedding : Finset _) : Set (Fin 2 × Fin k)) := by
  rw [Finset.coe_map]
  exact (Iso.isSecureDominatingSet_image_iff (pathColRevIso k) (S : Set (Fin 2 × Fin k))).mpr hS

private lemma colType_map_pathColRevIso {k : ℕ} (S : Finset (Fin 2 × Fin k)) (i : Fin k) :
    colType (S.map (pathColRevIso k).toEquiv.toEmbedding) i = colType S i.rev := by
  rw [colType_def, colType_def]
  congr 1; ext r
  simp only [mem_colFinset, Finset.mem_map]
  refine ⟨fun ⟨⟨ru, cu⟩, hxS, hx⟩ ↦ ?_, fun hr ↦ ⟨(r, i.rev), hr, ?_⟩⟩
  · have hx' : (ru, cu.rev) = (r, i) := hx
    obtain ⟨rfl, hcu⟩ := Prod.mk.inj hx'
    have hcu' : cu = i.rev := by rw [← hcu, Fin.rev_rev]
    rwa [← hcu']
  · change pathColRevIso k (r, i.rev) = (r, i)
    rw [pathColRevIso_apply, Fin.rev_rev]

private lemma typeCount_map_pathColRevIso {k : ℕ} (S : Finset (Fin 2 × Fin k)) (t : ℕ) :
    typeCount (S.map (pathColRevIso k).toEquiv.toEmbedding) t = typeCount S t := by
  rw [typeCount_def, typeCount_def]
  exact Finset.card_bij (fun i _ ↦ i.rev)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (colType_map_pathColRevIso S i).symm.trans (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Fin.rev_inj.mp h)
    (fun i hi ↦ ⟨i.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (colType_map_pathColRevIso S i.rev).trans (by simpa [Fin.rev_rev] using
        (Finset.mem_filter.mp hi).2)⟩, Fin.rev_rev i⟩)

/-- If column `0` is empty in a dominating set of `P_2 □ P_k` (`2 ≤ k`), column `1` has type `2`. -/
private lemma colType_one_eq_two_of_first_zero {k : ℕ} (hk : 2 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hdom : (pathGraph 2 □ pathGraph k).IsDominatingSet (S : Set (Fin 2 × Fin k)))
    (h0 : colType S ⟨0, by omega⟩ = 0) :
    colType S ⟨1, by omega⟩ = 2 := by
  rw [colType_eq_two_iff]
  intro r
  have h0_empty := (colType_eq_zero_iff S ⟨0, by omega⟩).mp h0
  obtain ⟨⟨ru, cu⟩, huS, hadj⟩ := hdom (r, ⟨0, by omega⟩) (h0_empty r)
  rw [adj_p2_path_iff] at hadj
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, hcu⟩
  · exact absurd huS (h0_empty _)
  · have hcu1 : cu = ⟨1, by omega⟩ := Fin.ext (by dsimp at hcu ⊢; omega)
    rwa [← hcu1]

/-- If column `k - 1` is empty in a dominating set of `P_2 □ P_k` (`2 ≤ k`), column `k - 2` has
type `2`. -/
private lemma colType_sub_two_eq_two_of_last_zero {k : ℕ} (hk : 2 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hdom : (pathGraph 2 □ pathGraph k).IsDominatingSet (S : Set (Fin 2 × Fin k)))
    (hlast : colType S ⟨k - 1, by omega⟩ = 0) :
    colType S ⟨k - 2, by omega⟩ = 2 := by
  let S' := S.map (pathColRevIso k).toEquiv.toEmbedding
  have hdom' : (pathGraph 2 □ pathGraph k).IsDominatingSet (S' : Set (Fin 2 × Fin k)) := by
    rw [Finset.coe_map]
    exact ((pathColRevIso k).isDominatingSet_image_iff (S : Set (Fin 2 × Fin k))).mpr hdom
  have h0' : colType S' ⟨0, by omega⟩ = 0 := by
    rw [colType_map_pathColRevIso]; exact hlast
  have h1' := colType_one_eq_two_of_first_zero hk hdom' h0'
  rwa [colType_map_pathColRevIso] at h1'

/-- Two consecutive empty columns `c, c + 1` (`1 ≤ c`, `c + 1 < k`) force column `c - 1` to have
type `2`. -/
private lemma colType_pred_eq_two_of_pair_zero {k c : ℕ} (hc1 : 1 ≤ c) (hck : c + 1 < k)
    {S : Finset (Fin 2 × Fin k)}
    (hdom : (pathGraph 2 □ pathGraph k).IsDominatingSet (S : Set (Fin 2 × Fin k)))
    (hz0 : colType S ⟨c, by omega⟩ = 0) (hz1 : colType S ⟨c + 1, by omega⟩ = 0) :
    colType S ⟨c - 1, by omega⟩ = 2 := by
  rw [colType_eq_two_iff]
  intro r
  have hc_empty := (colType_eq_zero_iff S ⟨c, by omega⟩).mp hz0
  have hc1_empty := (colType_eq_zero_iff S ⟨c + 1, by omega⟩).mp hz1
  obtain ⟨⟨ru, cu⟩, huS, hadj⟩ := hdom (r, ⟨c, by omega⟩) (hc_empty r)
  rw [adj_p2_path_iff] at hadj
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, hcu | hcu⟩
  · exact absurd huS (hc_empty _)
  · have hcu' : cu = ⟨c + 1, by omega⟩ := Fin.ext (by dsimp at hcu ⊢; omega)
    rw [hcu'] at huS; exact absurd huS (hc1_empty _)
  · have hcu' : cu = ⟨c - 1, by omega⟩ := Fin.ext (by dsimp at hcu ⊢; omega)
    rwa [← hcu']

private lemma not_first_two_colType_zero {k : ℕ} (hk : 2 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hdom : (pathGraph 2 □ pathGraph k).IsDominatingSet (S : Set (Fin 2 × Fin k)))
    (h0 : colType S ⟨0, by omega⟩ = 0) (h1 : colType S ⟨1, by omega⟩ = 0) : False := by
  have := colType_one_eq_two_of_first_zero hk hdom h0
  omega

private lemma not_last_two_colType_zero {k : ℕ} (hk : 2 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hdom : (pathGraph 2 □ pathGraph k).IsDominatingSet (S : Set (Fin 2 × Fin k)))
    (h1 : colType S ⟨k - 2, by omega⟩ = 0) (h0 : colType S ⟨k - 1, by omega⟩ = 0) : False := by
  have := colType_sub_two_eq_two_of_last_zero hk hdom h0
  omega

private lemma exists_guard_after_move {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {v w z : V} (hdom : G.IsDominatingSet (((S : Set V) \ {w}) ∪ {v}))
    (hzS : z ∉ S) (hzv : z ≠ v) (hnadj : ¬ G.Adj z v) :
    ∃ u ∈ S, u ≠ w ∧ G.Adj z u := by
  obtain ⟨u, (⟨huS, huw⟩ | huv), hzu⟩ := hdom z fun h ↦
      h.elim (fun h' ↦ hzS h'.1) (fun h' ↦ hzv (Set.mem_singleton_iff.mp h'))
  · exact ⟨u, huS, Set.mem_singleton_iff.not.mp huw, hzu⟩
  · exact absurd (Set.mem_singleton_iff.mp huv ▸ hzu) hnadj

/-- If columns `0` and `2` are empty in a secure dominating set of `P_2 □ P_k` (`3 ≤ k`), then
every row `r` must have a guard in column `3` (`∃ c : Fin k, c.val = 3 ∧ (r, c) ∈ S`). -/
private lemma exists_col_three_of_prefix_020 {k : ℕ} (hk : 3 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ pathGraph k) (S : Set (Fin 2 × Fin k)))
    (h0 : colType S ⟨0, by omega⟩ = 0) (h2 : colType S ⟨2, by omega⟩ = 0) (r : Fin 2) :
    ∃ c : Fin k, c.val = 3 ∧ (r, c) ∈ S := by
  have h0_empty := (colType_eq_zero_iff S ⟨0, by omega⟩).mp h0
  have h2_empty := (colType_eq_zero_iff S ⟨2, by omega⟩).mp h2
  obtain ⟨⟨rw, cw⟩, hwS, hvw, hdom_move⟩ :=
    (isSecureDominatingSet_iff_forall_notMem _ _).mp hS (r, ⟨0, by omega⟩) (h0_empty r)
  rw [adj_p2_path_iff] at hvw
  have hw_eq : rw = r ∧ cw = ⟨1, by omega⟩ := by
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, hcw⟩
    · exact absurd hwS (h0_empty _)
    · exact ⟨rfl, Fin.ext (by dsimp at hcw ⊢; omega)⟩
  obtain ⟨hrw, hcw⟩ := hw_eq; subst cw; rw [hrw] at hdom_move
  obtain ⟨⟨rz, cz⟩, hzS, hzne, hz_adj⟩ := exists_guard_after_move hdom_move (h2_empty r)
    (by simp [Fin.ext_iff]) (by rw [adj_p2_path_iff]; simp [Fin.ext_iff])
  rw [adj_p2_path_iff] at hz_adj
  rcases hz_adj with ⟨_, rfl⟩ | ⟨hrz, hcz | hcz⟩
  · exact absurd hzS (h2_empty _)
  · rw [hrz] at hzS; exact ⟨cz, by dsimp at hcz; omega, hzS⟩
  · exact absurd (Prod.ext hrz (Fin.ext (by dsimp at hcz ⊢; omega))) hzne

private lemma colType_three_eq_two_of_prefix_020 {k : ℕ} (hk : 4 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ pathGraph k) (S : Set (Fin 2 × Fin k)))
    (h0 : colType S ⟨0, by omega⟩ = 0) (h2 : colType S ⟨2, by omega⟩ = 0) :
    colType S ⟨3, by omega⟩ = 2 := by
  rw [colType_eq_two_iff]; intro r
  obtain ⟨c, hc3, hmem⟩ := exists_col_three_of_prefix_020 (by omega) hS h0 h2 r
  rwa [(Fin.ext hc3 : c = ⟨3, by omega⟩)] at hmem

/-! ### 2. Small Base Cases (`1 ≤ n ≤ 4`) and Second-End Structure (`\label{lem-P2PnG2}`) -/

/-- Exact secure domination number $\gamma_s(P_2 \mathbin{\square} P_1) = 1$. -/
theorem secureDominationNumber_pathGraph_two_boxProd_pathGraph_one :
    secureDominationNumber (pathGraph 2 □ pathGraph 1) = 1 :=
  le_antisymm (secureDominationNumber_le_of_isSecureDominatingSet (S := {(0, 0)}) (by decide))
    (one_le_secureDominationNumber_of_nonempty _)

private lemma p2_path_eq_two :
    secureDominationNumber (pathGraph 2 □ pathGraph 2) = 2 := by
  refine le_antisymm ((secureDominationNumber_pathGraph_two_boxProd_pathGraph_le (n := 2)
      (by omega)).trans_eq (by rw [ceil_three_mul_add_one_div_four])) ?_
  obtain ⟨S, hS, hcard⟩ := exists_isSecureDominatingSet_card_eq (pathGraph 2 □ pathGraph 2)
  by_contra hlt
  have hsum := sum_colType_eq_card S; rw [Fin.sum_univ_two] at hsum
  by_cases h0 : colType S 0 = 0
  · have h1 : colType S 1 = 2 := colType_one_eq_two_of_first_zero (by omega) hS.isDominatingSet h0
    omega
  · have h1 : colType S 1 = 0 := by omega
    have h0' : colType S 0 = 2 :=
      colType_sub_two_eq_two_of_last_zero (by omega) hS.isDominatingSet h1
    omega

private lemma p2_path_eq_three :
    secureDominationNumber (pathGraph 2 □ pathGraph 3) = 3 := by
  refine le_antisymm ((secureDominationNumber_pathGraph_two_boxProd_pathGraph_le (n := 3)
      (by omega)).trans_eq (by rw [ceil_three_mul_add_one_div_four])) ?_
  obtain ⟨S, hS, hcard⟩ := exists_isSecureDominatingSet_card_eq (pathGraph 2 □ pathGraph 3)
  by_contra hlt
  have hsum := sum_colType_eq_card S; rw [Fin.sum_univ_three] at hsum
  by_cases h0 : colType S 0 = 0
  · have h1 : colType S 1 = 2 := colType_one_eq_two_of_first_zero (by omega) hS.isDominatingSet h0
    have h2 : colType S 2 = 0 := by omega
    obtain ⟨c, hc3, _⟩ := exists_col_three_of_prefix_020 (by omega) hS h0 h2 0
    have := c.isLt; omega
  · by_cases h2 : colType S 2 = 0
    · have h1 : colType S 1 = 2 :=
        colType_sub_two_eq_two_of_last_zero (by omega) hS.isDominatingSet h2
      omega
    · have h1 : colType S 1 = 0 := by omega
      have hc0 : colType S 0 = 1 := by omega
      have hc2 : colType S 2 = 1 := by omega
      obtain ⟨r, _, hr0_not⟩ := exists_row_of_colType_eq_one hc0
      have h1_empty := (colType_eq_zero_iff S 1).mp h1
      obtain ⟨⟨ru, cu⟩, huS, hadj⟩ := hS.isDominatingSet (r.rev, 1) (h1_empty r.rev)
      rw [adj_p2_path_iff] at hadj
      have hr2_mem : (r.rev, (2 : Fin 3)) ∈ S := by
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, hcu | hcu⟩
        · exact absurd huS (h1_empty _)
        · rwa [← (Fin.ext (by have := cu.isLt; dsimp at hcu ⊢; omega) : cu = 2)]
        · rw [(Fin.ext (by dsimp at hcu ⊢; omega) : cu = 0)] at huS; exact absurd huS hr0_not
      have hr2_not : (r, (2 : Fin 3)) ∉ S := by
        simpa [Fin.rev_rev] using notMem_rev_of_colType_eq_one hc2 hr2_mem
      obtain ⟨⟨rw, cw⟩, hwS, hvw, hdom_move⟩ :=
        (isSecureDominatingSet_iff_forall_notMem _ _).mp hS (r, 1) (h1_empty r)
      rw [adj_p2_path_iff] at hvw
      have hw_eq : rw = r ∧ cw = 0 := by
        rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, hcw | hcw⟩
        · exact absurd hwS (h1_empty _)
        · rw [(Fin.ext (by have := cw.isLt; dsimp at hcw ⊢; omega) : cw = 2)] at hwS
          exact absurd hwS hr2_not
        · exact ⟨rfl, Fin.ext (by dsimp at hcw ⊢; omega)⟩
      obtain ⟨hrw, hcw⟩ := hw_eq; subst cw; rw [hrw] at hdom_move
      obtain ⟨⟨rz, cz⟩, hzS, hzne, hz_adj⟩ := exists_guard_after_move hdom_move hr0_not (by simp)
        (by rw [adj_p2_path_iff, Fin.rev_rev]; have := r.isLt; simp [Fin.ext_iff, Fin.val_rev];
            omega)
      rw [adj_p2_path_iff] at hz_adj
      rcases hz_adj with ⟨hrz, rfl⟩ | ⟨_, hcz⟩
      · rw [Fin.rev_rev] at hrz; exact hzne (Prod.ext hrz rfl)
      · rw [(Fin.ext (by have := cz.isLt; dsimp at hcz ⊢; omega) : cz = 1)] at hzS
        exact h1_empty _ hzS

/-- If a secure dominating set `S` of `P_2 □ P_k` (`3 ≤ k`) has cardinality
`⌈(3k - 3) / 4⌉₊`, `γ_s(P_2 □ P_n) = ⌈(3n + 1) / 4⌉₊` holds for `2 ≤ n < k`, and the second copy
has type `0`, then the first copy has type `1` and the third copy has type `2`; symmetrically for
the penultimate copy. -/
theorem p2_path_second_end_colType_zero {k : ℕ} (hk : 3 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ pathGraph k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊)
    (hih : ∀ n, 2 ≤ n → n < k →
      secureDominationNumber (pathGraph 2 □ pathGraph n) = ⌈(3 * (n : ℚ) + 1) / 4⌉₊) :
    (colType S ⟨1, by omega⟩ = 0 →
      colType S ⟨0, by omega⟩ = 1 ∧ colType S ⟨2, by omega⟩ = 2) ∧
    (colType S ⟨k - 2, by omega⟩ = 0 →
      colType S ⟨k - 1, by omega⟩ = 1 ∧ colType S ⟨k - 3, by omega⟩ = 2) := by
  have hfirst : ∀ {S' : Finset (Fin 2 × Fin k)},
      IsSecureDominatingSet (pathGraph 2 □ pathGraph k) (S' : Set (Fin 2 × Fin k)) →
      S'.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊ → colType S' ⟨1, by omega⟩ = 0 →
      colType S' ⟨0, by omega⟩ = 1 ∧ colType S' ⟨2, by omega⟩ = 2 := by
    intro S' hS' hcard' h1
    by_cases hk3 : k = 3
    · subst hk3
      have hle := secureDominationNumber_le_of_isSecureDominatingSet hS'
      rw [p2_path_eq_three, hcard', ceil_three_mul_sub_three_div_four (by omega)] at hle; omega
    · have hc0_ne0 : colType S' ⟨0, by omega⟩ ≠ 0 :=
        fun h0 ↦ not_first_two_colType_zero (by omega) hS'.isDominatingSet h0 h1
      have hc0_ne2 : colType S' ⟨0, by omega⟩ ≠ 2 := fun h02 ↦ by
        have htrim := path_trim_prefix (l := 2) (by omega) (by omega) hS' h1
        rw [Fin.sum_univ_two, hih (k - 2) (by omega) (by omega), ceil_three_mul_add_one_div_four,
          hcard', ceil_three_mul_sub_three_div_four (by omega)] at htrim
        dsimp at htrim; rw [h02, h1] at htrim; omega
      have hc0 : colType S' ⟨0, by omega⟩ = 1 := by
        have := colType_le_two S' ⟨0, by omega⟩; omega
      refine ⟨hc0, ?_⟩
      obtain ⟨r, _, hr0_not⟩ := exists_row_of_colType_eq_one hc0
      have h1_empty := (colType_eq_zero_iff S' ⟨1, by omega⟩).mp h1
      obtain ⟨⟨ru, cu⟩, huS, hadj⟩ := hS'.isDominatingSet (r.rev, ⟨1, by omega⟩) (h1_empty r.rev)
      rw [adj_p2_path_iff] at hadj
      have hr_rev_2 : (r.rev, ⟨2, by omega⟩) ∈ S' := by
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, hcu | hcu⟩
        · exact absurd huS (h1_empty _)
        · rwa [← (Fin.ext (by dsimp at hcu ⊢; omega) : cu = ⟨2, by omega⟩)]
        · rw [(Fin.ext (by dsimp at hcu ⊢; omega) : cu = ⟨0, by omega⟩)] at huS
          exact absurd huS hr0_not
      obtain ⟨⟨rw, cw⟩, hwS, hvw, hdom_move⟩ :=
        (isSecureDominatingSet_iff_forall_notMem _ _).mp hS' (r.rev, ⟨0, by omega⟩) hr0_not
      rw [adj_p2_path_iff] at hvw
      have hw_eq : rw = r ∧ cw = ⟨0, by omega⟩ := by
        rcases hvw with ⟨hrw, rfl⟩ | ⟨_, hcw⟩
        · rw [Fin.rev_rev] at hrw; exact ⟨hrw, rfl⟩
        · rw [(Fin.ext (by dsimp at hcw ⊢; omega) : cw = ⟨1, by omega⟩)] at hwS
          exact absurd hwS (h1_empty _)
      obtain ⟨hrw, hcw⟩ := hw_eq; subst cw; rw [hrw] at hdom_move
      obtain ⟨⟨rz, cz⟩, hzS, hzne, hz_adj⟩ := exists_guard_after_move hdom_move (h1_empty r)
        (by simp [Fin.ext_iff])
        (by rw [adj_p2_path_iff]; have := r.isLt; simp [Fin.ext_iff, Fin.val_rev]; omega)
      rw [adj_p2_path_iff] at hz_adj
      have hr_2 : (r, ⟨2, by omega⟩) ∈ S' := by
        rcases hz_adj with ⟨_, rfl⟩ | ⟨hrz, hcz | hcz⟩
        · exact absurd hzS (h1_empty _)
        · rwa [← hrz, ← (Fin.ext (by dsimp at hcz ⊢; omega) : cz = ⟨2, by omega⟩)]
        · exact absurd (Prod.ext hrz (Fin.ext (by dsimp at hcz ⊢; omega))) hzne
      rw [colType_eq_two_iff]; intro u
      have := r.isLt; have := u.isLt
      rcases (show u.val = r.val ∨ u.val = r.rev.val by simp only [Fin.val_rev]; omega) with
        hu | hu <;> rwa [Fin.ext hu]
  refine ⟨hfirst hS hcard, fun hpen ↦ ?_⟩
  obtain ⟨hc0', hc2'⟩ := hfirst (isSecureDominatingSet_map_pathColRevIso hS)
    ((Finset.card_map _).trans hcard) (by rw [colType_map_pathColRevIso]; exact hpen)
  rw [colType_map_pathColRevIso] at hc0' hc2'
  exact ⟨hc0', hc2'⟩

private lemma p2_path_eq_four :
    secureDominationNumber (pathGraph 2 □ pathGraph 4) = 4 := by
  refine le_antisymm ((secureDominationNumber_pathGraph_two_boxProd_pathGraph_le (n := 4)
      (by omega)).trans_eq (by rw [ceil_three_mul_add_one_div_four])) ?_
  obtain ⟨S, hS, hcard⟩ := exists_isSecureDominatingSet_card_eq (pathGraph 2 □ pathGraph 4)
  by_contra hlt
  have hih : ∀ n, 2 ≤ n → n < 4 →
      secureDominationNumber (pathGraph 2 □ pathGraph n) = ⌈(3 * (n : ℚ) + 1) / 4⌉₊ := by
    intro n hn2 hn4; rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
    · rw [p2_path_eq_two, ceil_three_mul_add_one_div_four]
    · rw [p2_path_eq_three, ceil_three_mul_add_one_div_four]
  have hsum := sum_colType_eq_card S; rw [Fin.sum_univ_four] at hsum
  have hcard3 : S.card = 3 := by
    by_contra hne3; have hbal := balance_fin2 S
    obtain ⟨m, hm⟩ := Finset.card_pos.mp (show 0 < typeCount S 0 by omega)
    have hsp := path_split_empty_col m.isLt hS (Finset.mem_filter.mp hm).2; have := m.isLt
    rcases (show m.val = 0 ∨ m.val = 1 ∨ m.val = 2 ∨ m.val = 3 by omega) with
      hmv | hmv | hmv | hmv
    · rw [hmv, p2_path_eq_three] at hsp; omega
    · rw [hmv, secureDominationNumber_pathGraph_two_boxProd_pathGraph_one, p2_path_eq_two] at hsp
      omega
    · rw [hmv, p2_path_eq_two, secureDominationNumber_pathGraph_two_boxProd_pathGraph_one] at hsp
      omega
    · rw [hmv, p2_path_eq_three] at hsp; omega
  have hcard_ceil : S.card = ⌈(3 * ((4 : ℕ) : ℚ) - 3) / 4⌉₊ := by
    rw [ceil_three_mul_sub_three_div_four (by omega), hcard3]
  have hsec_end := p2_path_second_end_colType_zero (by omega) hS hcard_ceil hih
  by_cases h0 : colType S 0 = 0
  · have h1 : colType S 1 = 2 := colType_one_eq_two_of_first_zero (by omega) hS.isDominatingSet h0
    by_cases h2 : colType S 2 = 0
    · have h3 : colType S 3 = 2 := colType_three_eq_two_of_prefix_020 (by omega) hS h0 h2; omega
    · have h3 : colType S 3 = 0 := by omega
      have h2' : colType S 2 = 2 :=
        colType_sub_two_eq_two_of_last_zero (by omega) hS.isDominatingSet h3
      omega
  · by_cases h3 : colType S 3 = 0
    · have h2 : colType S 2 = 2 :=
        colType_sub_two_eq_two_of_last_zero (by omega) hS.isDominatingSet h3
      have h1 : colType S 1 = 0 := by omega
      have h3' := colType_three_eq_two_of_prefix_020 (by omega)
        (isSecureDominatingSet_map_pathColRevIso hS)
        (by rw [colType_map_pathColRevIso]; exact h3) (by rw [colType_map_pathColRevIso]; exact h1)
      rw [colType_map_pathColRevIso] at h3'; change colType S 0 = 2 at h3'; omega
    · by_cases h1 : colType S 1 = 0
      · obtain ⟨hc0, hc2⟩ := hsec_end.1 h1
        change colType S 0 = 1 at hc0; change colType S 2 = 2 at hc2; omega
      · have h2 : colType S 2 = 0 := by omega
        obtain ⟨hc3, hc1⟩ := hsec_end.2 h2
        change colType S 3 = 1 at hc3; change colType S 1 = 2 at hc1; omega

/-! ### 3. Forbidden `101101` Pattern (`\label{lem-P2Pn101101}`) -/

/-- Local 6-column forbidden `101101` pattern for any graph `G` on `Fin 2 × Fin k` whose edges
incident to the four interior columns `c + 1 .. c + 4` agree with `pathGraph 2 □ pathGraph k`. -/
theorem not_pattern_101101_of_interior_adj {k c : ℕ} (hc : c + 5 < k)
    {G : SimpleGraph (Fin 2 × Fin k)}
    (hadj_int : ∀ x y : Fin 2 × Fin k, c + 1 ≤ x.2.val → x.2.val ≤ c + 4 →
      (G.Adj x y ↔ (pathGraph 2 □ pathGraph k).Adj x y))
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin k))) :
    ¬ (colType S ⟨c, by omega⟩ = 1 ∧ colType S ⟨c + 1, by omega⟩ = 0 ∧
        colType S ⟨c + 2, by omega⟩ = 1 ∧ colType S ⟨c + 3, by omega⟩ = 1 ∧
        colType S ⟨c + 4, by omega⟩ = 0 ∧ colType S ⟨c + 5, by omega⟩ = 1) := by
  rintro ⟨ht0, ht1, ht2, ht3, ht4, ht5⟩
  let c0 : Fin k := ⟨c, by omega⟩; let c1 : Fin k := ⟨c + 1, by omega⟩
  let c2 : Fin k := ⟨c + 2, by omega⟩; let c3 : Fin k := ⟨c + 3, by omega⟩
  let c4 : Fin k := ⟨c + 4, by omega⟩; let c5 : Fin k := ⟨c + 5, by omega⟩
  have h1_empty := (colType_eq_zero_iff S c1).mp ht1
  have h4_empty := (colType_eq_zero_iff S c4).mp ht4
  obtain ⟨r, _, hr_rev_c0_not⟩ := exists_row_of_colType_eq_one ht0
  have honly_c1 : ∀ u : Fin 2 × Fin k, u ∈ S → G.Adj (r.rev, c1) u → u = (r.rev, c2) := by
    rintro ⟨ru, cu⟩ huS hadj
    rw [hadj_int _ _ (by dsimp [c1]; omega) (by dsimp [c1]; omega), adj_p2_path_iff] at hadj
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, hcu | hcu⟩
    · exact absurd huS (h1_empty _)
    · exact Prod.ext rfl (Fin.ext (by dsimp [c1, c2] at hcu ⊢; omega))
    · rw [(Fin.ext (by dsimp [c0, c1] at hcu ⊢; omega) : cu = c0)] at huS
      exact absurd huS hr_rev_c0_not
  obtain ⟨u1, hu1S, hadj1⟩ := hS.isDominatingSet (r.rev, c1) (h1_empty r.rev)
  have hr_rev_c2 : (r.rev, c2) ∈ S := honly_c1 u1 hu1S hadj1 ▸ hu1S
  have hr_c2_not : (r, c2) ∉ S := by
    simpa [Fin.rev_rev] using notMem_rev_of_colType_eq_one ht2 hr_rev_c2
  obtain ⟨w1, hw1S, hvw1, hdom1⟩ :=
    (isSecureDominatingSet_iff_forall_notMem _ _).mp hS (r.rev, c1) (h1_empty r.rev)
  have hw1_eq := honly_c1 w1 hw1S hvw1; subst hw1_eq
  obtain ⟨⟨rz1, cz1⟩, hz1S, hz1ne, hz1_adj⟩ := exists_guard_after_move hdom1 hr_c2_not
    (by simp [c1, c2, Fin.ext_iff]) (by
      rw [hadj_int _ _ (by dsimp [c2]; omega) (by dsimp [c2]; omega), adj_p2_path_iff]
      have := r.isLt; simp [c1, c2, Fin.ext_iff, Fin.val_rev]; omega)
  have hr_c3 : (r, c3) ∈ S := by
    rw [hadj_int _ _ (by dsimp [c2]; omega) (by dsimp [c2]; omega), adj_p2_path_iff] at hz1_adj
    rcases hz1_adj with ⟨rfl, rfl⟩ | ⟨hrz, hcz | hcz⟩
    · exact absurd rfl hz1ne
    · rwa [← hrz, ← (Fin.ext (by dsimp [c2, c3] at hcz ⊢; omega) : cz1 = c3)]
    · rw [(Fin.ext (by dsimp [c1, c2] at hcz ⊢; omega) : cz1 = c1)] at hz1S
      exact absurd hz1S (h1_empty _)
  have hr_rev_c3_not : (r.rev, c3) ∉ S := notMem_rev_of_colType_eq_one ht3 hr_c3
  obtain ⟨⟨ru4, cu4⟩, hu4S, hadj4⟩ := hS.isDominatingSet (r.rev, c4) (h4_empty r.rev)
  have hr_rev_c5 : (r.rev, c5) ∈ S := by
    rw [hadj_int _ _ (by dsimp [c4]; omega) (by dsimp [c4]; omega), adj_p2_path_iff] at hadj4
    rcases hadj4 with ⟨rfl, rfl⟩ | ⟨rfl, hcu | hcu⟩
    · exact absurd hu4S (h4_empty _)
    · rwa [← (Fin.ext (by dsimp [c4, c5] at hcu ⊢; omega) : cu4 = c5)]
    · rw [(Fin.ext (by dsimp [c3, c4] at hcu ⊢; omega) : cu4 = c3)] at hu4S
      exact absurd hu4S hr_rev_c3_not
  have hr_c5_not : (r, c5) ∉ S := by
    simpa [Fin.rev_rev] using notMem_rev_of_colType_eq_one ht5 hr_rev_c5
  obtain ⟨⟨rw, cw⟩, hwS, hvw, hdom_atk⟩ :=
    (isSecureDominatingSet_iff_forall_notMem _ _).mp hS (r, c2) hr_c2_not
  rw [hadj_int _ _ (by dsimp [c2]; omega) (by dsimp [c2]; omega), adj_p2_path_iff] at hvw
  have hw_cases : (rw = r.rev ∧ cw = c2) ∨ (rw = r ∧ cw = c3) := by
    rcases hvw with ⟨hrw, rfl⟩ | ⟨hrw, hcw | hcw⟩
    · exact Or.inl ⟨hrw, rfl⟩
    · exact Or.inr ⟨hrw, Fin.ext (by dsimp [c2, c3] at hcw ⊢; omega)⟩
    · rw [(Fin.ext (by dsimp [c1, c2] at hcw ⊢; omega) : cw = c1)] at hwS
      exact absurd hwS (h1_empty _)
  rcases hw_cases with ⟨hrw, hcw⟩ | ⟨hrw, hcw⟩
  · subst cw; rw [hrw] at hdom_atk
    obtain ⟨⟨rz, cz⟩, hzS, hzne, hz_adj⟩ := exists_guard_after_move hdom_atk (h1_empty r.rev)
      (by simp [c1, c2, Fin.ext_iff]) (by
        rw [hadj_int _ _ (by dsimp [c1]; omega) (by dsimp [c1]; omega), adj_p2_path_iff]
        have := r.isLt; simp [c1, c2, Fin.ext_iff, Fin.val_rev]; omega)
    rw [hadj_int _ _ (by dsimp [c1]; omega) (by dsimp [c1]; omega), adj_p2_path_iff] at hz_adj
    rcases hz_adj with ⟨_, rfl⟩ | ⟨hrz, hcz | hcz⟩
    · exact h1_empty _ hzS
    · exact hzne (Prod.ext hrz (Fin.ext (by dsimp [c1, c2] at hcz ⊢; omega)))
    · rw [hrz, (Fin.ext (by dsimp [c0, c1] at hcz ⊢; omega) : cz = c0)] at hzS
      exact hr_rev_c0_not hzS
  · subst cw; rw [hrw] at hdom_atk
    obtain ⟨⟨rz, cz⟩, hzS, hzne, hz_adj⟩ := exists_guard_after_move hdom_atk (h4_empty r)
      (by simp [c2, c4, Fin.ext_iff]) (by
        rw [hadj_int _ _ (by dsimp [c4]; omega) (by dsimp [c4]; omega), adj_p2_path_iff]
        simp [c2, c4, Fin.ext_iff])
    rw [hadj_int _ _ (by dsimp [c4]; omega) (by dsimp [c4]; omega), adj_p2_path_iff] at hz_adj
    rcases hz_adj with ⟨_, rfl⟩ | ⟨hrz, hcz | hcz⟩
    · exact h4_empty _ hzS
    · rw [hrz, (Fin.ext (by dsimp [c4, c5] at hcz ⊢; omega) : cz = c5)] at hzS
      exact hr_c5_not hzS
    · exact hzne (Prod.ext hrz (Fin.ext (by dsimp [c3, c4] at hcz ⊢; omega)))

/-- Forbidden `101101` column pattern on `pathGraph 2 □ pathGraph k`. -/
theorem not_pattern_101101_pathGraph_two {k c : ℕ} (hc : c + 5 < k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ pathGraph k) (S : Set (Fin 2 × Fin k))) :
    ¬ (colType S ⟨c, by omega⟩ = 1 ∧ colType S ⟨c + 1, by omega⟩ = 0 ∧
        colType S ⟨c + 2, by omega⟩ = 1 ∧ colType S ⟨c + 3, by omega⟩ = 1 ∧
        colType S ⟨c + 4, by omega⟩ = 0 ∧ colType S ⟨c + 5, by omega⟩ = 1) :=
  not_pattern_101101_of_interior_adj hc (fun _ _ _ _ ↦ Iff.rfl) hS

/-- Forbidden `101101` column pattern on `pathGraph 2 □ cycleGraph k` when `c + 5 < k`. -/
theorem not_pattern_101101_cycleGraph_two {k c : ℕ} (hc : c + 5 < k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ cycleGraph k) (S : Set (Fin 2 × Fin k))) :
    ¬ (colType S ⟨c, by omega⟩ = 1 ∧ colType S ⟨c + 1, by omega⟩ = 0 ∧
        colType S ⟨c + 2, by omega⟩ = 1 ∧ colType S ⟨c + 3, by omega⟩ = 1 ∧
        colType S ⟨c + 4, by omega⟩ = 0 ∧ colType S ⟨c + 5, by omega⟩ = 1) := by
  refine not_pattern_101101_of_interior_adj hc ?_ hS
  rintro ⟨rx, cx⟩ ⟨ry, cy⟩ hx1 hx4
  dsimp at hx1 hx4
  have := cx.isLt; have := cy.isLt
  rw [boxProd_adj, boxProd_adj]
  refine or_congr_right (and_congr_left fun _ ↦ ?_)
  dsimp only
  rw [cycleGraph_adj_val_iff (by omega : 3 ≤ k), pathGraph_adj]
  omega

/-- Forbidden `101101` column pattern on `mobiusLadder k` when `c + 5 < k`. -/
theorem not_pattern_101101_mobiusLadder {k c : ℕ} (hc : c + 5 < k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (mobiusLadder k) (S : Set (Fin 2 × Fin k))) :
    ¬ (colType S ⟨c, by omega⟩ = 1 ∧ colType S ⟨c + 1, by omega⟩ = 0 ∧
        colType S ⟨c + 2, by omega⟩ = 1 ∧ colType S ⟨c + 3, by omega⟩ = 1 ∧
        colType S ⟨c + 4, by omega⟩ = 0 ∧ colType S ⟨c + 5, by omega⟩ = 1) := by
  refine not_pattern_101101_of_interior_adj hc ?_ hS
  rintro ⟨rx, cx⟩ ⟨ry, cy⟩ hx1 hx4
  dsimp at hx1 hx4
  rw [mobiusLadder_adj]
  refine ⟨fun h ↦ h.elim id fun ⟨_, _, htw⟩ ↦ by dsimp at htw; omega, Or.inl⟩

/-! ### 4. Modulo-`4` Reduction (`\label{lem-P2Pn0mod4}`) -/

private lemma gamma_eq_of_one_le_lt {k : ℕ}
    (hih : ∀ n, 2 ≤ n → n < k →
      secureDominationNumber (pathGraph 2 □ pathGraph n) = ⌈(3 * (n : ℚ) + 1) / 4⌉₊)
    {n : ℕ} (hn1 : 1 ≤ n) (hnk : n < k) :
    secureDominationNumber (pathGraph 2 □ pathGraph n) = (3 * n + 4) / 4 := by
  by_cases hn2 : 2 ≤ n
  · rw [hih n hn2 hnk, ceil_three_mul_add_one_div_four]
  · obtain rfl : n = 1 := by omega
    exact secureDominationNumber_pathGraph_two_boxProd_pathGraph_one

private lemma no_card_eq_le_four {k : ℕ} (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ pathGraph k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) : False := by
  have hle := secureDominationNumber_le_of_isSecureDominatingSet hS
  rw [hcard, ceil_three_mul_sub_three_div_four (by omega)] at hle
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl
  · rw [p2_path_eq_two] at hle; omega
  · rw [p2_path_eq_three] at hle; omega
  · rw [p2_path_eq_four] at hle; omega

private lemma non_end_empty_col_mod_four {k : ℕ} (hk : 3 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ pathGraph k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊)
    (hih : ∀ n, 2 ≤ n → n < k →
      secureDominationNumber (pathGraph 2 □ pathGraph n) = ⌈(3 * (n : ℚ) + 1) / 4⌉₊)
    {m : Fin k} (hm1 : 1 ≤ m.val) (hmk : m.val ≤ k - 2) (hm0 : colType S m = 0) :
    (k % 4 = 0 ∧ (m.val % 4 = 1 ∨ m.val % 4 = 2)) ∨ (k % 4 = 3 ∧ m.val % 4 = 1) := by
  have hsp := path_split_empty_col m.isLt hS hm0
  obtain ⟨b, hb1, hb2⟩ : ∃ b, k - 1 - m.val = b ∧ m.val + b + 1 = k :=
    ⟨k - 1 - m.val, rfl, by omega⟩
  rw [hb1, gamma_eq_of_one_le_lt hih hm1 m.isLt,
    gamma_eq_of_one_le_lt hih (by omega) (by omega),
    hcard, ceil_three_mul_sub_three_div_four (by omega)] at hsp
  rcases (show m.val % 4 = 0 ∨ m.val % 4 = 1 ∨ m.val % 4 = 2 ∨ m.val % 4 = 3 by omega) with
    _ | _ | _ | _ <;>
    rcases (show b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 by omega) with
      _ | _ | _ | _ <;> omega

/-- If a secure dominating set `S` of `P_2 □ P_k` (`2 ≤ k`) has cardinality `⌈(3k - 3) / 4⌉₊` and
`γ_s(P_2 □ P_n) = ⌈(3n + 1) / 4⌉₊` holds for `2 ≤ n < k`, then `k ≡ 0 (mod 4)` and every internal
empty copy (`2 ≤ i.val ≤ k - 3` in `0`-indexed `Fin k`, i.e., `3 ≤ m ≤ k - 2` in `1`-indexed
copies $P_2^m$) satisfies `(i.val + 1) % 4 ∈ {2, 3}`. -/
theorem mod_four_eq_zero_and_internal_colType_zero {k : ℕ} (hk : 2 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ pathGraph k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊)
    (hih : ∀ n, 2 ≤ n → n < k →
      secureDominationNumber (pathGraph 2 □ pathGraph n) = ⌈(3 * (n : ℚ) + 1) / 4⌉₊) :
    k % 4 = 0 ∧
      ∀ i : Fin k, 2 ≤ i.val → i.val ≤ k - 3 → colType S i = 0 →
        (i.val + 1) % 4 = 2 ∨ (i.val + 1) % 4 = 3 := by
  by_cases hk4 : k ≤ 4
  · exact False.elim (no_card_eq_le_four hk hk4 hS hcard)
  · have hk5 : 5 ≤ k := by omega
    have hm0_eq := typeCount_zero_eq_ceil_div_four_add_typeCount_two (by omega) hcard
    rw [ceil_div_four] at hm0_eq
    have hk_mod4 : k % 4 = 0 := by
      rcases (show k % 4 = 0 ∨ (k % 4 = 1 ∨ k % 4 = 2) ∨ k % 4 = 3 by omega) with
        hm04 | hm12 | hm3
      · exact hm04
      · exfalso
        let Z := Finset.univ.filter fun i : Fin k ↦ colType S i = 0
        have hZ_sub : Z ⊆ {⟨0, by omega⟩, ⟨k - 1, by omega⟩} := by
          intro i hi
          have hi0 : colType S i = 0 := (Finset.mem_filter.mp hi).2
          have := i.isLt
          by_cases hi_mid : 1 ≤ i.val ∧ i.val ≤ k - 2
          · have hmod := non_end_empty_col_mod_four (by omega) hS hcard hih hi_mid.1 hi_mid.2 hi0
            omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        have hZ_le : Z.card ≤ 2 := (Finset.card_le_card hZ_sub).trans Finset.card_le_two
        change typeCount S 0 ≤ 2 at hZ_le
        have hm2_zero : typeCount S 2 = 0 := by omega
        have hpair_card : ({⟨0, by omega⟩, ⟨k - 1, by omega⟩} : Finset (Fin k)).card ≤ 2 :=
          Finset.card_le_two
        have hZ_eq : Z = {⟨0, by omega⟩, ⟨k - 1, by omega⟩} :=
          Finset.eq_of_subset_of_card_le hZ_sub (by change _ ≤ typeCount S 0; omega)
        have hc0 : colType S ⟨0, by omega⟩ = 0 := by
          have : (⟨0, by omega⟩ : Fin k) ∈ Z := by rw [hZ_eq]; simp
          exact (Finset.mem_filter.mp this).2
        have hc1 := colType_one_eq_two_of_first_zero (by omega) hS.isDominatingSet hc0
        exact colType_ne_two_of_typeCount_two_eq_zero hm2_zero _ hc1
      · exfalso
        have hk7 : 7 ≤ k := by omega
        let Z := Finset.univ.filter fun i : Fin k ↦ colType S i = 0
        let Z_left := Z.filter fun i : Fin k ↦ i.val < 2
        let Z_right := Z.filter fun i : Fin k ↦ k - 2 ≤ i.val
        let Z_int := Z.filter fun i : Fin k ↦ 2 ≤ i.val ∧ i.val < k - 2
        have hZ_split : Z.card = Z_left.card + Z_right.card + Z_int.card := by
          have hd1 : Disjoint Z_left Z_right :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
          have hd2 : Disjoint (Z_left ∪ Z_right) Z_int := by
            rw [Finset.disjoint_union_left]
            exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega,
              Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
          rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
          congr 1; ext i
          dsimp only [Z_left, Z_right, Z_int]
          simp only [Finset.mem_union, Finset.mem_filter]
          refine ⟨fun hi ↦ ?_, fun h ↦ h.elim (fun h' ↦ h'.elim And.left And.left) And.left⟩
          by_cases h1 : i.val < 2
          · exact Or.inl (Or.inl ⟨hi, h1⟩)
          · by_cases h2 : k - 2 ≤ i.val
            · exact Or.inl (Or.inr ⟨hi, h2⟩)
            · exact Or.inr ⟨hi, by omega, by omega⟩
        have hpair_le1 : ∀ (P : Fin k → Prop) [DecidablePred P] (u v : Fin k),
            Z.filter P ⊆ {u, v} → ¬ (u ∈ Z.filter P ∧ v ∈ Z.filter P) →
              (Z.filter P).card ≤ 1 := by
          intro P _ u v hsub hnb
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,
            fun heq ↦ hnb ⟨by rw [heq]; simp, by rw [heq]; simp⟩⟩)
          have := Finset.card_le_two (a := u) (b := v); omega
        have hZl_le : Z_left.card ≤ 1 := hpair_le1 _ ⟨0, by omega⟩ ⟨1, by omega⟩
          (fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).2
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
          (fun ⟨h0m, h1m⟩ ↦ not_first_two_colType_zero (by omega) hS.isDominatingSet
            (Finset.mem_filter.mp (Finset.mem_filter.mp h0m).1).2
            (Finset.mem_filter.mp (Finset.mem_filter.mp h1m).1).2)
        have hZr_le : Z_right.card ≤ 1 := hpair_le1 _ ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩
          (fun i hi ↦ by
            have := i.isLt; have := (Finset.mem_filter.mp hi).2
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega)
          (fun ⟨h0m, h1m⟩ ↦ not_last_two_colType_zero (by omega) hS.isDominatingSet
            (Finset.mem_filter.mp (Finset.mem_filter.mp h0m).1).2
            (Finset.mem_filter.mp (Finset.mem_filter.mp h1m).1).2)
        have hZint_le : Z_int.card ≤ k / 4 - 1 := by
          let fi : Fin k → ℕ := fun i ↦ i.val / 4 - 1
          have hmem_int : ∀ x ∈ Z_int, x.val % 4 = 1 ∧ 1 ≤ x.val / 4 ∧ x.val / 4 < k / 4 := by
            intro x hx; obtain ⟨hxZ, hx1, hx2⟩ := Finset.mem_filter.mp hx
            have hmod := non_end_empty_col_mod_four (by omega) hS hcard hih
              (by omega) (by omega) (Finset.mem_filter.mp hxZ).2
            omega
          have hinj : Set.InjOn fi (Z_int : Set (Fin k)) := fun a ha b hb hab ↦ by
            obtain ⟨_, ha1, _⟩ := hmem_int a ha; obtain ⟨_, hb1, _⟩ := hmem_int b hb
            dsimp [fi] at hab; exact Fin.ext (by omega)
          have hsub : Z_int.image fi ⊆ Finset.range (k / 4 - 1) := fun y hy ↦ by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
            obtain ⟨_, hx1, hx2⟩ := hmem_int x hx; rw [Finset.mem_range]; dsimp [fi]; omega
          exact (Finset.card_image_of_injOn hinj).symm.trans_le
            ((Finset.card_le_card hsub).trans_eq (Finset.card_range _))
        have hZ_card : Z.card = typeCount S 0 := rfl
        have hm2_zero : typeCount S 2 = 0 := by omega
        obtain ⟨i, hi_left⟩ := Finset.card_pos.mp (show 0 < Z_left.card by omega)
        obtain ⟨hiZ, hi_lt2⟩ := Finset.mem_filter.mp hi_left
        have hi0 := (Finset.mem_filter.mp hiZ).2
        rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi_eq | hi_eq
        · rw [(Fin.ext hi_eq : i = ⟨0, by omega⟩)] at hi0
          exact colType_ne_two_of_typeCount_two_eq_zero hm2_zero _
            (colType_one_eq_two_of_first_zero (by omega) hS.isDominatingSet hi0)
        · rw [(Fin.ext hi_eq : i = ⟨1, by omega⟩)] at hi0
          exact colType_ne_two_of_typeCount_two_eq_zero hm2_zero _
            ((p2_path_second_end_colType_zero (by omega) hS hcard hih).1 hi0).2
    refine ⟨hk_mod4, fun i hi2 hik hi0 ↦ ?_⟩
    have := i.isLt
    have hmod := non_end_empty_col_mod_four (by omega) hS hcard hih (by omega) (by omega) hi0
    omega

/-! ### 5. Absence of Type-`2` Copies (`\label{lem-P2Pnm20}`) -/

private lemma sum_range_interior_ones (n : ℕ) :
    ∑ x ∈ Finset.range (n + 2), (if x = 0 ∨ x = n + 1 then 0 else 1) = n := by
  have hsum0 : ∀ m, ∑ x ∈ Finset.range (m + 1), (if x = 0 then 0 else 1) = m := by
    intro m; induction m with
    | zero => decide
    | succ m ih => rw [Finset.sum_range_succ, ih]; simp
  rw [Finset.sum_range_succ, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h, add_zero]
  refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans (hsum0 n)
  rw [Finset.mem_range] at hx; split_ifs <;> omega

private lemma sum_colType_ge_of_inner_pos_and_two {k a l : ℕ} (hl : 3 ≤ l) (hal : a + l ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (ha0 : colType S ⟨a, by omega⟩ = 0) (hal0 : colType S ⟨a + l - 1, by omega⟩ = 0)
    (hpos : ∀ (t : ℕ) (_ : 0 < t) (_ : t + 1 < l), 1 ≤ colType S ⟨a + t, by omega⟩)
    {j : Fin k} (hj : a < j.val ∧ j.val < a + l - 1) (hj2 : colType S j = 2) :
    l - 1 ≤ ∑ t : Fin l, colType S ⟨a + t.val, by omega⟩ := by
  let tj : Fin l := ⟨j.val - a, by omega⟩
  let f : Fin l → ℕ := fun t ↦
    if t.val = 0 ∨ t.val = l - 1 then 0 else if t = tj then 2 else 1
  have hle : ∀ t : Fin l, f t ≤ colType S ⟨a + t.val, by omega⟩ := fun t ↦ by
    have := t.isLt; dsimp [f]; split_ifs with h_end h_tj
    · omega
    · subst h_tj; rw [(Fin.ext (by dsimp [tj]; omega) : (⟨a + tj.val, by omega⟩ : Fin k) = j), hj2]
    · exact hpos t.val (by omega) (by omega)
  refine le_trans ?_ (Finset.sum_le_sum fun t _ ↦ hle t)
  let g : Fin l → ℕ := fun t ↦ if t.val = 0 ∨ t.val = l - 1 then 0 else 1
  have hfg : ∑ t : Fin l, f t = ∑ t : Fin l, g t + 1 := by
    have hdiff : ∀ t : Fin l, f t = g t + if t = tj then 1 else 0 := fun t ↦ by
      have := t.isLt
      by_cases h1 : t.val = 0 ∨ t.val = l - 1 <;> by_cases h2 : t = tj
      · subst h2; dsimp [tj] at h1; omega
      · simp [f, g, h1, h2]
      · subst h2; simp [f, g, h1]
      · simp [f, g, h1, h2]
    simp [hdiff, Finset.sum_add_distrib]
  have hg : ∑ t : Fin l, g t = l - 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ if x = 0 ∨ x = l - 1 then 0 else 1) l]
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 2 := ⟨l - 2, by omega⟩
    simpa using sum_range_interior_ones n
  omega

/-- No type-`2` column can lie in a left end-block when `3 ≤ typeCount S' 0`. -/
private lemma exists_lt_colType_zero_of_two {k : ℕ} (hk : 3 ≤ k)
    (hih : ∀ n, 2 ≤ n → n < k →
      secureDominationNumber (pathGraph 2 □ pathGraph n) = ⌈(3 * (n : ℚ) + 1) / 4⌉₊)
    {S' : Finset (Fin 2 × Fin k)}
    (hS' : IsSecureDominatingSet (pathGraph 2 □ pathGraph k) (S' : Set (Fin 2 × Fin k)))
    (hcard' : S'.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊)
    (hm0' : 3 ≤ typeCount S' 0) {j : Fin k} (hj2 : colType S' j = 2) :
    (Finset.univ.filter fun i : Fin k ↦ i.val < j.val ∧ colType S' i = 0).Nonempty := by
  let L := Finset.univ.filter fun i : Fin k ↦ i.val < j.val ∧ colType S' i = 0
  let R := Finset.univ.filter fun i : Fin k ↦ j.val < i.val ∧ colType S' i = 0
  have hLR_card : L.card + R.card = typeCount S' 0 := by
    rw [typeCount_def, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.elim And.right And.right, fun hi0 ↦ ?_⟩
    have hne : i.val ≠ j.val := fun h ↦ by have := (Fin.ext h : i = j) ▸ hi0; omega
    omega
  change L.Nonempty; by_contra hL_emp
  rw [Finset.not_nonempty_iff_eq_empty] at hL_emp
  have hR_card : 3 ≤ R.card := by rw [hL_emp] at hLR_card; simpa using hLR_card.trans_ge hm0'
  have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
  let b := R.min' hR_ne; have hbR : b ∈ R := R.min'_mem hR_ne
  obtain ⟨hjb, hb0⟩ := (Finset.mem_filter.mp hbR).2
  have hb_lt_last : b.val + 1 < k := by
    obtain ⟨c, hc⟩ := Finset.card_pos.mp
      (show 0 < (R.erase b).card by rw [Finset.card_erase_of_mem hbR]; omega)
    have hbc : b < c := lt_of_le_of_ne (R.min'_le c (Finset.mem_of_mem_erase hc))
      (Finset.ne_of_mem_erase hc).symm
    have := c.isLt; rw [Fin.lt_def] at hbc; omega
  let l := b.val + 1
  have htrim := path_trim_prefix (l := l) (by omega) (by omega) hS' (by simpa [l] using hb0)
  have hsum_ge : l ≤ ∑ t : Fin l, colType S' ⟨t.val, by omega⟩ := by
    let tj : Fin l := ⟨j.val, by omega⟩; let tb : Fin l := ⟨b.val, by omega⟩
    have hge1 : ∀ t : Fin l, (if t = tb then 0 else if t = tj then 2 else 1) ≤
        colType S' ⟨t.val, by omega⟩ := fun t ↦ by
      have := t.isLt; split_ifs with htb htj
      · omega
      · subst htj; rw [(Fin.ext rfl : (⟨tj.val, by omega⟩ : Fin k) = j), hj2]
      · by_contra h0_t
        have ht0 : colType S' ⟨t.val, by omega⟩ = 0 := by omega
        by_cases hlt_j : t.val < j.val
        · have hmemL : (⟨t.val, by omega⟩ : Fin k) ∈ L :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_j, ht0⟩
          rw [hL_emp] at hmemL; exact Finset.notMem_empty _ hmemL
        · have hgt_j : j.val < t.val := by simp [Fin.ext_iff, tj] at htj; omega
          have hle_b := R.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_j, ht0⟩)
          simp [Fin.le_def, tb, Fin.ext_iff] at hle_b htb; omega
    refine le_trans ?_ (Finset.sum_le_sum fun t _ ↦ hge1 t)
    have hneq : tj ≠ tb := by simp [Fin.ext_iff, tj, tb]; omega
    have hsum_eq : ∑ t : Fin l, ((if t = tb then 0 else if t = tj then 2 else 1) +
        (if t = tb then 1 else 0)) = ∑ t : Fin l, (1 + (if t = tj then 1 else 0)) :=
      Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp_all
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_eq
    simp [Finset.sum_const, Fintype.card_fin] at hsum_eq; omega
  have htrim' := (Nat.add_le_add_left hsum_ge _).trans htrim
  rw [gamma_eq_of_one_le_lt hih (by omega) (by omega), hcard',
    ceil_three_mul_sub_three_div_four (by omega)] at htrim'; omega

/-- If a secure dominating set `S` of `P_2 □ P_k` (`2 ≤ k`) has cardinality `⌈(3k - 3) / 4⌉₊` and
`γ_s(P_2 □ P_n) = ⌈(3n + 1) / 4⌉₊` holds for `2 ≤ n < k`, then `S` contains no type-`2` copies
(`typeCount S 2 = 0`). -/
theorem typeCount_two_eq_zero_of_card_eq {k : ℕ} (hk : 2 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ pathGraph k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊)
    (hih : ∀ n, 2 ≤ n → n < k →
      secureDominationNumber (pathGraph 2 □ pathGraph n) = ⌈(3 * (n : ℚ) + 1) / 4⌉₊) :
    typeCount S 2 = 0 := by
  by_cases hk4 : k ≤ 4
  · exact False.elim (no_card_eq_le_four hk hk4 hS hcard)
  · obtain ⟨hk_mod4, _⟩ := mod_four_eq_zero_and_internal_colType_zero hk hS hcard hih
    have hk8 : 8 ≤ k := by omega
    by_contra hm2_ne
    have hm0_eq := typeCount_zero_eq_ceil_div_four_add_typeCount_two (by omega) hcard
    rw [ceil_div_four] at hm0_eq
    have hm0_ge3 : 3 ≤ typeCount S 0 := by omega
    have h020 : ∀ (S' : Finset (Fin 2 × Fin k)),
        IsSecureDominatingSet (pathGraph 2 □ pathGraph k) (S' : Set (Fin 2 × Fin k)) →
        S'.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊ → 3 ≤ typeCount S' 0 →
        ∀ j : Fin k, colType S' j = 2 → ∃ (h1 : 1 ≤ j.val) (h2 : j.val + 1 < k),
          colType S' ⟨j.val - 1, by omega⟩ = 0 ∧ colType S' ⟨j.val + 1, h2⟩ = 0 := by
      intro S' hS' hcard' hm0' j hj2
      let L := Finset.univ.filter fun i : Fin k ↦ i.val < j.val ∧ colType S' i = 0
      let R := Finset.univ.filter fun i : Fin k ↦ j.val < i.val ∧ colType S' i = 0
      have hL_nonempty : L.Nonempty :=
        exists_lt_colType_zero_of_two (by omega) hih hS' hcard' hm0' hj2
      have hR_nonempty : R.Nonempty := by
        obtain ⟨i, hi⟩ := exists_lt_colType_zero_of_two (by omega) hih
          (isSecureDominatingSet_map_pathColRevIso hS') ((Finset.card_map _).trans hcard')
          (by rw [typeCount_map_pathColRevIso]; exact hm0')
          (j := j.rev) (by rw [colType_map_pathColRevIso, Fin.rev_rev]; exact hj2)
        obtain ⟨hij, hi0⟩ := (Finset.mem_filter.mp hi).2
        rw [colType_map_pathColRevIso] at hi0; have := i.isLt; have := j.isLt
        exact ⟨i.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp only [Fin.val_rev] at hij ⊢; omega, hi0⟩⟩
      let a := L.max' hL_nonempty; let b := R.min' hR_nonempty
      have ha_mem : a ∈ L := L.max'_mem hL_nonempty
      have hb_mem : b ∈ R := R.min'_mem hR_nonempty
      obtain ⟨haj, ha0⟩ := (Finset.mem_filter.mp ha_mem).2
      obtain ⟨hjb, hb0⟩ := (Finset.mem_filter.mp hb_mem).2
      have := b.isLt; let l := b.val - a.val + 1
      have hpos_in : ∀ (t : ℕ) (_ : 0 < t) (_ : t + 1 < b.val - a.val + 1),
          1 ≤ colType S' ⟨a.val + t, by omega⟩ := by
        intro t ht0 htl; by_contra h0_in
        have hz_in : colType S' ⟨a.val + t, by omega⟩ = 0 := by omega
        by_cases hlt_j : a.val + t < j.val
        · have hle_a := L.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_j, hz_in⟩)
          rw [Fin.le_def] at hle_a; dsimp at hle_a; omega
        · have hne_j : a.val + t ≠ j.val := fun heq ↦ by
            have := (Fin.ext heq : (⟨a.val + t, by omega⟩ : Fin k) = j) ▸ hz_in; omega
          have hle_b := R.min'_le _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, hz_in⟩)
          rw [Fin.le_def] at hle_b; dsimp at hle_b; omega
      have hsum_blk := sum_colType_ge_of_inner_pos_and_two (l := l) (by omega) (a := a.val)
        (by omega) ha0 (by simpa [l, show a.val + (b.val - a.val + 1) - 1 = b.val by omega]
          using hb0) hpos_in ⟨haj, by dsimp [l]; omega⟩ hj2
      have htrim := path_trim_block (a := a.val) (l := l) (by omega) (by omega) hS' ha0
        (by simpa [l, show a.val + (b.val - a.val + 1) - 1 = b.val by omega] using hb0)
      have htrim' : secureDominationNumber (pathGraph 2 □ pathGraph a.val) +
          secureDominationNumber (pathGraph 2 □ pathGraph (k - (a.val + l))) + (l - 1) ≤
          3 * k / 4 := by
        have := (Nat.add_le_add_left hsum_blk _).trans htrim
        rwa [hcard', ceil_three_mul_sub_three_div_four (by omega)] at this
      have hl_eq3 : l = 3 := by
        have : IsEmpty (Fin 2 × Fin 0) := ⟨fun x ↦ x.2.elim0⟩
        by_cases ha_z : a.val = 0 <;> by_cases hb_last : a.val + l = k
        · exfalso
          have hZ_sub : (Finset.univ.filter fun i : Fin k ↦ colType S' i = 0) ⊆ {a, b} := by
            intro i hi; have hi0 := (Finset.mem_filter.mp hi).2; have := i.isLt
            by_cases hi_end : i.val = 0 ∨ i.val = k - 1
            · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
              dsimp [l] at hb_last; omega
            · have := hpos_in i.val (by omega) (by dsimp [l] at hb_last; omega)
              rw [(Fin.ext (by dsimp; omega) : (⟨a.val + i.val, by omega⟩ : Fin k) = i),
                hi0] at this; omega
          have : typeCount S' 0 ≤ 2 := (Finset.card_le_card hZ_sub).trans Finset.card_le_two
          omega
        · rw [ha_z, secureDominationNumber_of_isEmpty (G := pathGraph 2 □ pathGraph 0),
            zero_add, zero_add, gamma_eq_of_one_le_lt hih (by omega) (by omega)] at htrim'; omega
        · rw [show k - (a.val + l) = 0 by omega,
            secureDominationNumber_of_isEmpty (G := pathGraph 2 □ pathGraph 0), add_zero,
            gamma_eq_of_one_le_lt hih (by omega) a.isLt] at htrim'; omega
        · rw [gamma_eq_of_one_le_lt hih (by omega) a.isLt,
            gamma_eq_of_one_le_lt hih (by omega) (by omega)] at htrim'; omega
      dsimp [l] at hl_eq3
      have ha_eq : a = ⟨j.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hb_eq : b = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact ⟨by omega, by omega, ha_eq ▸ ha0, hb_eq ▸ hb0⟩
    have hno_mid_two : ∀ (S' : Finset (Fin 2 × Fin k)),
        IsSecureDominatingSet (pathGraph 2 □ pathGraph k) (S' : Set (Fin 2 × Fin k)) →
        S'.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊ → 3 ≤ typeCount S' 0 →
        ∀ j : Fin k, 2 ≤ j.val → j.val ≤ k - 3 → colType S' j ≠ 2 := by
      intro S' hS' hcard' hm0' j hj1 hj2 hj_eq2
      obtain ⟨_, _, hprev0, hnext0⟩ := h020 S' hS' hcard' hm0' j hj_eq2
      have hm_prev := non_end_empty_col_mod_four (by omega) hS' hcard' hih
        (by dsimp; omega) (by dsimp; omega) hprev0
      have hm_next := non_end_empty_col_mod_four (by omega) hS' hcard' hih
        (by dsimp; omega) (by dsimp; omega) hnext0
      dsimp at hm_prev hm_next; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < typeCount S 2 by omega)
    have hj2 : colType S j = 2 := (Finset.mem_filter.mp hj).2
    obtain ⟨hj_ge1, hj_lt, hprev0, hnext0⟩ := h020 S hS hcard hm0_ge3 j hj2
    have hj_end : j.val = 1 ∨ j.val = k - 2 := by
      by_contra hmid; exact hno_mid_two S hS hcard hm0_ge3 j (by omega) (by omega) hj2
    rcases hj_end with hj_eq1 | hj_eq_pen
    · rw [(Fin.ext (by dsimp; omega) : (⟨j.val - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩)] at hprev0
      rw [(Fin.ext (by dsimp; omega) : (⟨j.val + 1, hj_lt⟩ : Fin k) = ⟨2, by omega⟩)] at hnext0
      exact hno_mid_two S hS hcard hm0_ge3 ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        (colType_three_eq_two_of_prefix_020 (by omega) hS hprev0 hnext0)
    · rw [(Fin.ext (by dsimp; omega) : (⟨j.val - 1, by omega⟩ : Fin k) = ⟨k - 3, by omega⟩)]
        at hprev0
      rw [(Fin.ext (by dsimp; omega) : (⟨j.val + 1, hj_lt⟩ : Fin k) = ⟨k - 1, by omega⟩)] at hnext0
      exact hno_mid_two _ (isSecureDominatingSet_map_pathColRevIso hS)
        ((Finset.card_map _).trans hcard) (by rw [typeCount_map_pathColRevIso]; exact hm0_ge3)
        ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        (colType_three_eq_two_of_prefix_020 (by omega) (isSecureDominatingSet_map_pathColRevIso hS)
          (by rw [colType_map_pathColRevIso]; exact hnext0)
          (by rw [colType_map_pathColRevIso]; exact hprev0))

/-! ### 6. Main Theorem (`\label{thm-P2xPn}`) -/

/-- Exact secure domination number of $P_2 \mathbin{\square} P_n$ for `2 ≤ n`:
$$\gamma_s(P_2 \mathbin{\square} P_n) = \left\lceil \frac{3n + 1}{4} \right\rceil.$$ -/
theorem secureDominationNumber_pathGraph_two_boxProd_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    secureDominationNumber (pathGraph 2 □ pathGraph n) = ⌈(3 * (n : ℚ) + 1) / 4⌉₊ := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    refine le_antisymm (secureDominationNumber_pathGraph_two_boxProd_pathGraph_le hn) ?_
    obtain ⟨S, hS, hcard_eq⟩ := exists_isSecureDominatingSet_card_eq (pathGraph 2 □ pathGraph k)
    rw [← hcard_eq]; by_contra hlt
    have hih : ∀ m, 2 ≤ m → m < k →
        secureDominationNumber (pathGraph 2 □ pathGraph m) = ⌈(3 * (m : ℚ) + 1) / 4⌉₊ :=
      fun m hm2 hmk ↦ ih m hmk hm2
    by_cases hk4 : k ≤ 4
    · rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl
      · rw [p2_path_eq_two] at hcard_eq; rw [ceil_three_mul_add_one_div_four] at hlt; omega
      · rw [p2_path_eq_three] at hcard_eq; rw [ceil_three_mul_add_one_div_four] at hlt; omega
      · rw [p2_path_eq_four] at hcard_eq; rw [ceil_three_mul_add_one_div_four] at hlt; omega
    · have hcard_ceil : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊ := by
        rw [ceil_three_mul_add_one_div_four] at hlt
        rw [ceil_three_mul_sub_three_div_four (by omega)]; by_contra hne
        have hbal := balance_fin2 S
        obtain ⟨m, hm⟩ := Finset.card_pos.mp (show 0 < typeCount S 0 by omega)
        have hsp := path_split_empty_col m.isLt hS (Finset.mem_filter.mp hm).2; have := m.isLt
        have : IsEmpty (Fin 2 × Fin 0) := ⟨fun x ↦ x.2.elim0⟩
        by_cases hm_z : m.val = 0
        · rw [hm_z, secureDominationNumber_of_isEmpty (G := pathGraph 2 □ pathGraph 0),
            zero_add, gamma_eq_of_one_le_lt hih (by omega) (by omega)] at hsp; omega
        · by_cases hm_last : m.val = k - 1
          · rw [hm_last, show k - 1 - (k - 1) = 0 by omega,
              secureDominationNumber_of_isEmpty (G := pathGraph 2 □ pathGraph 0), add_zero,
              gamma_eq_of_one_le_lt hih (by omega) (by omega)] at hsp; omega
          · rw [gamma_eq_of_one_le_lt hih (by omega) m.isLt,
              gamma_eq_of_one_le_lt hih (by omega) (by omega)] at hsp; omega
      obtain ⟨hk_mod4, hint_mod⟩ :=
        mod_four_eq_zero_and_internal_colType_zero hn hS hcard_ceil hih
      have hm2_zero := typeCount_two_eq_zero_of_card_eq hn hS hcard_ceil hih
      obtain ⟨q, rfl⟩ : ∃ q, k = 4 * q := ⟨k / 4, by omega⟩
      have hq2 : 2 ≤ q := by omega
      have hm0_eq : typeCount S 0 = q := by
        have h := typeCount_zero_eq_ceil_div_four_add_typeCount_two (by omega) hcard_ceil
        rw [ceil_div_four, hm2_zero] at h; omega
      have hcol_eq1_of_ne0 : ∀ i : Fin (4 * q), colType S i ≠ 0 → colType S i = 1 := fun i hi ↦ by
        have := colType_le_two S i
        have := colType_ne_two_of_typeCount_two_eq_zero hm2_zero i; omega
      have hsec_end := p2_path_second_end_colType_zero (by omega) hS hcard_ceil hih
      have hnot_bnd0 : colType S ⟨0, by omega⟩ ≠ 0 ∧ colType S ⟨1, by omega⟩ ≠ 0 ∧
          colType S ⟨4 * q - 2, by omega⟩ ≠ 0 ∧ colType S ⟨4 * q - 1, by omega⟩ ≠ 0 :=
        ⟨fun h ↦ colType_ne_two_of_typeCount_two_eq_zero hm2_zero _
            (colType_one_eq_two_of_first_zero (by omega) hS.isDominatingSet h),
          fun h ↦ colType_ne_two_of_typeCount_two_eq_zero hm2_zero _ (hsec_end.1 h).2,
          fun h ↦ colType_ne_two_of_typeCount_two_eq_zero hm2_zero _ (hsec_end.2 h).2,
          fun h ↦ colType_ne_two_of_typeCount_two_eq_zero hm2_zero _
            (colType_sub_two_eq_two_of_last_zero (by omega) hS.isDominatingSet h)⟩
      have hZ_props : ∀ i : Fin (4 * q), colType S i = 0 →
          2 ≤ i.val ∧ i.val ≤ 4 * q - 3 ∧ (i.val % 4 = 1 ∨ i.val % 4 = 2) := by
        intro i hi0; have := i.isLt
        have hi_int : 2 ≤ i.val ∧ i.val ≤ 4 * q - 3 := by
          by_contra hnot
          rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 4 * q - 2 ∨ i.val = 4 * q - 1
            by omega) with heq | heq | heq | heq
          · exact hnot_bnd0.1 ((Fin.ext heq : i = ⟨0, by omega⟩) ▸ hi0)
          · exact hnot_bnd0.2.1 ((Fin.ext heq : i = ⟨1, by omega⟩) ▸ hi0)
          · exact hnot_bnd0.2.2.1 ((Fin.ext heq : i = ⟨4 * q - 2, by omega⟩) ▸ hi0)
          · exact hnot_bnd0.2.2.2 ((Fin.ext heq : i = ⟨4 * q - 1, by omega⟩) ▸ hi0)
        have hm := hint_mod i hi_int.1 hi_int.2 hi0; exact ⟨hi_int.1, hi_int.2, by omega⟩
      let Z := Finset.univ.filter fun i : Fin (4 * q) ↦ colType S i = 0
      let fb : Fin (4 * q) → Fin q := fun i ↦ ⟨i.val / 4, by have := i.isLt; omega⟩
      have hinj_fb : Set.InjOn fb (Z : Set (Fin (4 * q))) := by
        intro a ha b hb hab
        have ha0 := (Finset.mem_filter.mp ha).2; have hb0 := (Finset.mem_filter.mp hb).2
        obtain ⟨_, _, ham⟩ := hZ_props a ha0; obtain ⟨_, _, hbm⟩ := hZ_props b hb0
        simp only [fb, Fin.ext_iff] at hab; by_contra hne
        have hne' : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
        have := a.isLt; have := b.isLt
        rcases (show (1 ≤ a.val ∧ b.val = a.val + 1) ∨ (1 ≤ b.val ∧ a.val = b.val + 1)
          by omega) with ⟨ha1, hba⟩ | ⟨hb1, hab'⟩
        · rw [(Fin.ext hba : b = ⟨a.val + 1, by omega⟩)] at hb0
          exact colType_ne_two_of_typeCount_two_eq_zero hm2_zero _
            (colType_pred_eq_two_of_pair_zero ha1 (by omega) hS.isDominatingSet ha0 hb0)
        · rw [(Fin.ext hab' : a = ⟨b.val + 1, by omega⟩)] at ha0
          exact colType_ne_two_of_typeCount_two_eq_zero hm2_zero _
            (colType_pred_eq_two_of_pair_zero hb1 (by omega) hS.isDominatingSet hb0 ha0)
      have himg_univ : Z.image fb = Finset.univ :=
        Finset.eq_univ_of_card _ ((Finset.card_image_of_injOn hinj_fb).trans
          (hm0_eq.trans (Fintype.card_fin q).symm))
      have hblk_pair : ∀ (t : ℕ) (ht : t < q),
          (colType S ⟨4 * t + 1, by omega⟩ = 0 ∧ colType S ⟨4 * t + 2, by omega⟩ = 1) ∨
          (colType S ⟨4 * t + 1, by omega⟩ = 1 ∧ colType S ⟨4 * t + 2, by omega⟩ = 0) := by
        intro t ht
        have hnb : ¬ (colType S ⟨4 * t + 1, by omega⟩ = 0 ∧
            colType S ⟨4 * t + 2, by omega⟩ = 0) := fun ⟨h10, h20⟩ ↦ by
          have heq := hinj_fb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h10⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h20⟩) (Fin.ext (by simp [fb]; omega))
          simp [Fin.ext_iff] at heq
        obtain ⟨i, hiZ, hfi⟩ := Finset.mem_image.mp
          (by rw [himg_univ]; exact Finset.mem_univ (⟨t, ht⟩ : Fin q))
        have hi0 := (Finset.mem_filter.mp hiZ).2
        obtain ⟨_, _, him⟩ := hZ_props i hi0; simp only [fb, Fin.ext_iff] at hfi
        rcases (show i.val = 4 * t + 1 ∨ i.val = 4 * t + 2 by omega) with hi1 | hi2
        · have h10 : colType S ⟨4 * t + 1, by omega⟩ = 0 :=
            (Fin.ext hi1 : i = ⟨4 * t + 1, by omega⟩) ▸ hi0
          exact Or.inl ⟨h10, hcol_eq1_of_ne0 _ fun h20 ↦ hnb ⟨h10, h20⟩⟩
        · have h20 : colType S ⟨4 * t + 2, by omega⟩ = 0 :=
            (Fin.ext hi2 : i = ⟨4 * t + 2, by omega⟩) ▸ hi0
          exact Or.inr ⟨hcol_eq1_of_ne0 _ fun h10 ↦ hnb ⟨h10, h20⟩, h20⟩
      have hall_two : ∀ (t : ℕ) (ht : t < q), colType S ⟨4 * t + 2, by omega⟩ = 0 := by
        intro t; induction t with
        | zero =>
          intro h0q; rcases hblk_pair 0 h0q with ⟨h10, _⟩ | ⟨_, h20⟩
          · exact absurd h10 hnot_bnd0.2.1
          · exact h20
        | succ t iht =>
          intro ht1q; have ht2 := iht (by omega)
          have ht1 : colType S ⟨4 * t + 1, by omega⟩ = 1 := by
            rcases hblk_pair t (by omega) with ⟨_, h21⟩ | ⟨h11, _⟩ <;> [omega; exact h11]
          have ht3 : colType S ⟨4 * t + 3, by omega⟩ = 1 :=
            hcol_eq1_of_ne0 _ fun h0 ↦ by have := (hZ_props _ h0).2.2; dsimp at this; omega
          have ht4 : colType S ⟨4 * t + 4, by omega⟩ = 1 :=
            hcol_eq1_of_ne0 _ fun h0 ↦ by have := (hZ_props _ h0).2.2; dsimp at this; omega
          rcases hblk_pair (t + 1) ht1q with ⟨h50, h61⟩ | ⟨_, h60⟩
          · exfalso
            exact not_pattern_101101_pathGraph_two (c := 4 * t + 1) (by omega) hS
              ⟨ht1, by simpa using ht2, by simpa using ht3, by simpa using ht4,
               by simpa [show 4 * t + 1 + 4 = 4 * (t + 1) + 1 by ring] using h50,
               by simpa [show 4 * t + 1 + 5 = 4 * (t + 1) + 2 by ring] using h61⟩
          · exact h60
      exact hnot_bnd0.2.2.1 ((Fin.ext (by dsimp; omega) :
        (⟨4 * (q - 1) + 2, by omega⟩ : Fin (4 * q)) = ⟨4 * q - 2, by omega⟩) ▸
        hall_two (q - 1) (by omega))

end Papers.arxiv_2103_01406

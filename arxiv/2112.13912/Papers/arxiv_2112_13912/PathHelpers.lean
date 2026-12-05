module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Aceval Garcia,
   "On the Number of Maximum Inner Distance Latin Squares", arXiv:2112.13912 (v1),
   https://arxiv.org/abs/2112.13912. Original paper copyright (c) 2021 Omar Aceval Garcia,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2112_13912.Paths

/-!
# Shared Counting, Interval, and Monochromatic Helpers for Path Classification

Interval counting, alternating-zero bounds, monochromatic non-zero block lemmas, and extreme
index extraction lemmas used in the proof of Theorem 3.6 (`PathType1`, `PathType2Bounds`,
`PathClassification`) from Section 3.3 of Omar Aceval Garcia, *On the Number of Maximum Inner
Distance Latin Squares* (`arXiv:2112.13912v1`).

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `fin_sum_init_add_last`, `card_filter_Icc_fin`, `card_no_adj_le`,
  `mem_Icc_iff_even_of_no_adj`, `sum_card_init_three_vals`, `mod_sub_eq_of_eq`.
- `exists_min_max_pred`, `monochromatic_of_no_zero`, `exists_zero_of_pos_and_neg`,
  `mono_prefix_of_no_zero`, `mono_suffix_of_no_zero`.

## Source correspondence

- Supporting combinatorial lemmas for Section 3.3 (`main.tex`,
  lines 703–778).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-- Split a sum over `Fin n` into the first `n - 1` entries plus the final entry `n - 1`. -/
lemma fin_sum_init_add_last {n : ℕ} (hn : 0 < n) (f : Fin n → ℤ) :
    ∑ j : Fin n, f j =
      (∑ j : Fin (n - 1), f ⟨j.val, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  have hsplit : (Finset.univ : Finset (Fin n)) =
      insert ⟨n - 1, by omega⟩ (Finset.univ.filter fun j : Fin n ↦ j.val < n - 1) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff]
    have := j.isLt; omega
  have hnotmem : (⟨n - 1, by omega⟩ : Fin n) ∉
      Finset.univ.filter (fun j : Fin n ↦ j.val < n - 1) := by simp
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]
  congr 1
  have hbij : Finset.univ.filter (fun j : Fin n ↦ j.val < n - 1) =
      Finset.univ.map ⟨fun j : Fin (n - 1) ↦ (⟨j.val, by omega⟩ : Fin n),
        fun _ _ h ↦ Fin.ext (congrArg (@Fin.val n) h)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, by rintro ⟨x, rfl⟩; exact x.isLt⟩
  rw [hbij, Finset.sum_map]
  rfl

/-- Cardinality of the closed interval `[a, b]` inside `Fin n`. -/
lemma card_filter_Icc_fin {n a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b)).card = b - a + 1 := by
  have hbij : Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b) =
      (Finset.Icc a b).attach.map
        ⟨fun x ↦ (⟨x.1, by have := Finset.mem_Icc.mp x.2; omega⟩ : Fin n),
          fun _ _ h ↦ Subtype.ext (congrArg (@Fin.val n) h)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_Icc]
    exact ⟨fun hj ↦ ⟨j.val, hj, Fin.ext rfl⟩, by rintro ⟨x, hx, rfl⟩; exact hx⟩
  rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Icc]
  omega

/-- An independent subset of indices in `[a, b]` (no two adjacent elements satisfy `P`) has size
at most `((b - a + 1) + 1) / 2`. -/
lemma card_no_adj_le {n a b : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hab : a ≤ b) (hb : b < n)
    (hno : ∀ j : ℕ, a ≤ j → ∀ _ : j + 1 ≤ b, ¬ (P ⟨j, by omega⟩ ∧ P ⟨j + 1, by omega⟩)) :
    2 * (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b ∧ P j)).card ≤
      (b - a + 1) + 1 := by
  set S := Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b ∧ P j)
  let S' := S.filter (fun j : Fin n ↦ j.val < b)
  have hS_le : S.card ≤ S'.card + 1 := by
    have hsub : S ⊆ insert ⟨b, hb⟩ S' := by
      intro x hx
      simp only [Finset.mem_insert, S', S, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff] at hx ⊢
      by_cases hxb : x.val = b
      · exact Or.inl hxb
      · exact Or.inr ⟨⟨hx.1, hx.2.1, hx.2.2⟩, by omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  let fFun : Fin n → Fin n := fun j ↦ if hj : j.val + 1 < n then ⟨j.val + 1, hj⟩ else ⟨0, by omega⟩
  let f : Fin n ↪ Fin n :=
    ⟨fFun, by
      intro x y h
      dsimp only [fFun] at h
      by_cases hx : x.val + 1 < n <;> by_cases hy : y.val + 1 < n
      · simp only [hx, hy, ↓reduceDIte, Fin.ext_iff] at h; exact Fin.ext (by omega)
      · simp only [hx, hy, ↓reduceDIte, Fin.ext_iff] at h; omega
      · simp only [hx, hy, ↓reduceDIte, Fin.ext_iff] at h; omega
      · have := x.isLt; have := y.isLt; exact Fin.ext (by omega)⟩
  have hdj : Disjoint S (S'.map f) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, S', S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    rcases hx' with ⟨y, ⟨⟨hy1, hy2, hyP⟩, hyb⟩, hfy⟩
    have hyn : y.val + 1 < n := by omega
    have hxy : x = ⟨y.val + 1, hyn⟩ := by
      have hfy' : fFun y = x := hfy
      dsimp only [fFun] at hfy'
      rw [dite_eq_left hyn] at hfy'
      exact hfy'.symm
    exact hno y.val hy1 (by omega) ⟨by simpa using hyP, hxy ▸ hx.2.2⟩
  have hsubU : S ∪ S'.map f ⊆ Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_map, S', S, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx ⊢
    rcases hx with ⟨hx1, hx2, _⟩ | ⟨y, ⟨⟨hy1, _, _⟩, hyb⟩, hfy⟩
    · exact ⟨hx1, hx2⟩
    · have hyn : y.val + 1 < n := by omega
      have hxy : x.val = y.val + 1 := by
        have hfy' : fFun y = x := hfy
        dsimp only [fFun] at hfy'
        rw [dite_eq_left hyn] at hfy'
        exact (congrArg Fin.val hfy').symm
      omega
  have hcardU := Finset.card_le_card hsubU
  rw [Finset.card_union_of_disjoint hdj, Finset.card_map, card_filter_Icc_fin hab hb] at hcardU
  omega

/-- A maximum-size independent subset of `[a, a + 2 * t]` (size `t + 1`) consists precisely of
the even offsets `a + 2 * k`. -/
lemma mem_Icc_iff_even_of_no_adj {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {a t : ℕ} (htn : a + 2 * t < n)
    (hno : ∀ j : ℕ, a ≤ j → ∀ _ : j + 1 ≤ a + 2 * t,
      ¬ (P ⟨j, by omega⟩ ∧ P ⟨j + 1, by omega⟩))
    (hcard : (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ a + 2 * t ∧ P j)).card =
      t + 1) :
    ∀ j : Fin n, a ≤ j.val → j.val ≤ a + 2 * t → (P j ↔ (j.val - a) % 2 = 0) := by
  induction t generalizing a with
  | zero =>
    intro j hj1 hj2
    have hja : j = ⟨a, by omega⟩ := Fin.ext (by dsimp; omega)
    subst hja
    have hflt : Finset.univ.filter (fun x : Fin n ↦ a ≤ x.val ∧ x.val ≤ a + 2 * 0 ∧ P x) =
        if P ⟨a, htn⟩ then {⟨a, htn⟩} else ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hpa : P ⟨a, htn⟩
      · simp only [hpa, ↓reduceIte, Finset.mem_singleton, Fin.ext_iff]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ by omega,
          fun hx ↦ ⟨by omega, by omega, (Fin.ext (by dsimp; omega) : x = ⟨a, htn⟩) ▸ hpa⟩⟩
      · simp only [hpa, ↓reduceIte, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2, hpx⟩
        have hxa : x = ⟨a, htn⟩ := Fin.ext (by dsimp; omega)
        exact hpa (hxa ▸ hpx)
    rw [hflt] at hcard
    by_cases hpa : P ⟨a, htn⟩
    · simp [hpa]
    · simp [hpa] at hcard
  | succ t' ih =>
    have hsub_tail : Finset.univ.filter
        (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ a + 2 * t' ∧ P j) ⊆
        Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ a + 2 * (t' + 1) ∧ P j) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, by omega, hx.2.2⟩
    have hcard_le : (Finset.univ.filter
        (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ a + 2 * t' ∧ P j)).card ≤ t' + 1 := by
      have h := card_no_adj_le (P := P) (a := a) (b := a + 2 * t') (by omega) (by omega)
        (fun j hj1 hj2 ↦ hno j hj1 (by omega))
      omega
    have htop_le : (Finset.univ.filter
        (fun j : Fin n ↦ a + 2 * t' + 1 ≤ j.val ∧ j.val ≤ a + 2 * (t' + 1) ∧ P j)).card ≤ 1 := by
      by_contra hgt
      have h1 : (Finset.univ.filter
          (fun j : Fin n ↦ a + 2 * t' + 1 ≤ j.val ∧ j.val ≤ a + 2 * (t' + 1) ∧ P j)).card ≤ 2 := by
        have hsub : Finset.univ.filter
            (fun j : Fin n ↦ a + 2 * t' + 1 ≤ j.val ∧ j.val ≤ a + 2 * (t' + 1) ∧ P j) ⊆
            {⟨a + 2 * t' + 1, by omega⟩, ⟨a + 2 * (t' + 1), htn⟩} := by
          intro x hx; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            Fin.ext_iff] at hx ⊢
          omega
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      have heq2 : (Finset.univ.filter
          (fun j : Fin n ↦ a + 2 * t' + 1 ≤ j.val ∧ j.val ≤ a + 2 * (t' + 1) ∧ P j)).card = 2 := by
        omega
      have hp1 : P ⟨a + 2 * t' + 1, by omega⟩ := by
        by_contra hn1
        have hsub : Finset.univ.filter
            (fun j : Fin n ↦ a + 2 * t' + 1 ≤ j.val ∧ j.val ≤ a + 2 * (t' + 1) ∧ P j) ⊆
            {⟨a + 2 * (t' + 1), htn⟩} := by
          intro x hx; simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at hx ⊢
          by_contra hne
          exact hn1 ((Fin.ext (by dsimp; omega) : x = ⟨a + 2 * t' + 1, by omega⟩) ▸ hx.2.2.2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hc; omega
      have hp2 : P ⟨a + 2 * (t' + 1), htn⟩ := by
        by_contra hn2
        have hsub : Finset.univ.filter
            (fun j : Fin n ↦ a + 2 * t' + 1 ≤ j.val ∧ j.val ≤ a + 2 * (t' + 1) ∧ P j) ⊆
            {⟨a + 2 * t' + 1, by omega⟩} := by
          intro x hx; simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at hx ⊢
          by_contra hne
          exact hn2 ((Fin.ext (by dsimp; omega) : x = ⟨a + 2 * (t' + 1), htn⟩) ▸ hx.2.2.2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hc; omega
      exact hno (a + 2 * t' + 1) (by omega) (by omega) ⟨hp1, hp2⟩
    have hsplit : Finset.univ.filter
        (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ a + 2 * (t' + 1) ∧ P j) =
        Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ a + 2 * t' ∧ P j) ∪
        Finset.univ.filter
          (fun j : Fin n ↦ a + 2 * t' + 1 ≤ j.val ∧ j.val ≤ a + 2 * (t' + 1) ∧ P j) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun ⟨h1, h2, hp⟩ ↦ if h : x.val ≤ a + 2 * t' then Or.inl ⟨h1, h, hp⟩
        else Or.inr ⟨by omega, h2, hp⟩,
        fun h ↦ h.elim (fun ⟨h1, h2, hp⟩ ↦ ⟨h1, by omega, hp⟩)
          (fun ⟨h1, h2, hp⟩ ↦ ⟨by omega, h2, hp⟩)⟩
    have hdj : Disjoint
        (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ a + 2 * t' ∧ P j))
        (Finset.univ.filter
          (fun j : Fin n ↦ a + 2 * t' + 1 ≤ j.val ∧ j.val ≤ a + 2 * (t' + 1) ∧ P j)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2; omega
    have hcard_split := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdj, hcard] at hcard_split
    have hcard_head : (Finset.univ.filter
        (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ a + 2 * t' ∧ P j)).card = t' + 1 := by omega
    have hih := ih (by omega) (fun j hj1 hj2 ↦ hno j hj1 (by omega)) hcard_head
    have hp_last_prev : P ⟨a + 2 * t', by omega⟩ :=
      (hih ⟨a + 2 * t', by omega⟩ (by dsimp; omega) (by dsimp; omega)).mpr (by dsimp; omega)
    have hnot_mid : ¬ P ⟨a + 2 * t' + 1, by omega⟩ := fun hp ↦
      hno (a + 2 * t') (by omega) (by omega) ⟨hp_last_prev, hp⟩
    have hp_last : P ⟨a + 2 * (t' + 1), htn⟩ := by
      have hpos : 0 < (Finset.univ.filter
          (fun j : Fin n ↦ a + 2 * t' + 1 ≤ j.val ∧ j.val ≤ a + 2 * (t' + 1) ∧ P j)).card := by
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxeq : x = ⟨a + 2 * (t' + 1), htn⟩ := by
        apply Fin.ext; dsimp
        by_contra hne
        exact hnot_mid ((Fin.ext (by dsimp; omega) : x = ⟨a + 2 * t' + 1, by omega⟩) ▸ hx.2.2)
      exact hxeq ▸ hx.2.2
    intro j hj1 hj2
    by_cases hj_le : j.val ≤ a + 2 * t'
    · exact hih j hj1 hj_le
    · by_cases hj_mid : j.val = a + 2 * t' + 1
      · have hjeq : j = ⟨a + 2 * t' + 1, by omega⟩ := Fin.ext hj_mid
        rw [hjeq]; exact iff_of_false hnot_mid (by dsimp; omega)
      · have hjeq : j = ⟨a + 2 * (t' + 1), htn⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq]; exact iff_of_true hp_last (by dsimp; omega)

/-- Sum and count identity for the first `2 * m - 1` entries of `d` taking values in `{-1, 0, 1}`.
-/
lemma sum_card_init_three_vals {m : ℕ} (_hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hbd : ∀ j : Fin (2 * m - 1), |d ⟨j.val, by omega⟩| ≤ 1) :
    (∑ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ =
      ((Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1)).card : ℤ) -
      ((Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1)).card : ℤ)) ∧
    ((Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1)).card +
      (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1)).card +
      (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0)).card =
        2 * m - 1) := by
  let P := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 1)
  let N := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = -1)
  let Z := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ d ⟨j.val, by omega⟩ = 0)
  have hsplit : (Finset.univ : Finset (Fin (2 * m - 1))) = P ∪ (N ∪ Z) := by
    ext x; simp only [Finset.mem_univ, P, N, Z, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    have h := hbd x; rw [abs_le] at h; omega
  have hdj1 : Disjoint P (N ∪ Z) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [P, N, Z, Finset.mem_filter, Finset.mem_union] at hx1 hx2; omega
  have hdj2 : Disjoint N Z := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [N, Z, Finset.mem_filter] at hx1 hx2; omega
  constructor
  · change ∑ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ = (P.card : ℤ) - (N.card : ℤ)
    rw [hsplit, Finset.sum_union hdj1, Finset.sum_union hdj2]
    have hP : ∑ j ∈ P, d ⟨j.val, by omega⟩ = (P.card : ℤ) := by
      rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    have hN : ∑ j ∈ N, d ⟨j.val, by omega⟩ = -(N.card : ℤ) := by
      rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
        nsmul_eq_mul, mul_neg_one]
    have hZ : ∑ j ∈ Z, d ⟨j.val, by omega⟩ = 0 := by
      rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
        nsmul_eq_mul, mul_zero]
    rw [hP, hN, hZ]; omega
  · have hcard := congrArg Finset.card hsplit
    rw [Finset.card_fin, Finset.card_union_of_disjoint hdj1, Finset.card_union_of_disjoint hdj2]
      at hcard
    change P.card + N.card + Z.card = 2 * m - 1
    omega

/-- Inversion of `(n - 1 + n - k) % n = r` for `k, r < n`. -/
lemma mod_sub_eq_of_eq {n k r : ℕ} (hn : 0 < n) (hk : k < n) (hr : r < n)
    (h : (n - 1 + n - k) % n = r) : k = (n - 1 + n - r) % n := by
  by_cases hle : k ≤ n - 1
  · have h1 : (n - 1 + n - k) % n = n - 1 - k := by
      rw [show n - 1 + n - k = (n - 1 - k) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1] at h
    rw [← h, show n - 1 + n - (n - 1 - k) = k + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hk]
  · omega

/-- Extract the minimum and maximum elements of a nonempty predicate `P` on `Fin n` without
retaining `Finset.inf'` or `Finset.sup'` expressions in the goal context. -/
lemma exists_min_max_pred {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hne : (Finset.univ.filter P).Nonempty) :
    ∃ zMin zMax : Fin n, zMin.val ≤ zMax.val ∧ P zMin ∧ P zMax ∧
      (∀ j : Fin n, j.val < zMin.val → ¬ P j) ∧
      (∀ j : Fin n, zMax.val < j.val → ¬ P j) ∧
      (∀ j : Fin n, P j → zMin.val ≤ j.val ∧ j.val ≤ zMax.val) := by
  obtain ⟨zMin, hzMin_mem, hzMin_le⟩ := Finset.exists_mem_eq_inf' hne Fin.val
  obtain ⟨zMax, hzMax_mem, hzMax_ge⟩ := Finset.exists_mem_eq_sup' hne Fin.val
  have hpMin : P zMin := (Finset.mem_filter.mp hzMin_mem).2
  have hpMax : P zMax := (Finset.mem_filter.mp hzMax_mem).2
  have hle : zMin.val ≤ zMax.val := by
    have h := Finset.inf'_le Fin.val hzMax_mem
    rwa [hzMin_le] at h
  have hrng : ∀ j : Fin n, P j → zMin.val ≤ j.val ∧ j.val ≤ zMax.val := by
    intro j hj
    have hj_mem : j ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have h1 := Finset.inf'_le Fin.val hj_mem
    have h2 := Finset.le_sup' Fin.val hj_mem
    rw [hzMin_le] at h1
    rw [hzMax_ge] at h2
    exact ⟨h1, h2⟩
  refine ⟨zMin, zMax, hle, hpMin, hpMax, ?_, ?_, hrng⟩
  · intro j hlt hpj
    have := (hrng j hpj).1
    omega
  · intro j hlt hpj
    have := (hrng j hpj).2
    omega

/-- Any zero-free subinterval `[a, b]` of `Fin (2 * m - 1)` in an `IsExtDiffRowMiD` is
monochromatic (either all `1` or all `-1`). -/
lemma monochromatic_of_no_zero {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) {a b : ℕ} (hb : b < 2 * m - 1)
    (hnz : ∀ j : Fin (2 * m - 1), a ≤ j.val → j.val ≤ b → d ⟨j.val, by omega⟩ ≠ 0) :
    (∀ j : Fin (2 * m - 1), a ≤ j.val → j.val ≤ b → d ⟨j.val, by omega⟩ = 1) ∨
    (∀ j : Fin (2 * m - 1), a ≤ j.val → j.val ≤ b → d ⟨j.val, by omega⟩ = -1) := by
  by_cases hab : b < a
  · exact Or.inl fun j hj1 hj2 ↦ False.elim (by omega)
  · have ha_le : a ≤ b := by omega
    have hsame : ∀ (k : ℕ) (_ : a + k ≤ b), d ⟨a + k, by omega⟩ = d ⟨a, by omega⟩ := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k' ih =>
        have ih' := ih (by omega)
        have hnz1 := hnz ⟨a + k', by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hnz2 := hnz ⟨a + k' + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hb1 := abs_le.mp (extDiff_abs_le_one hm hd ⟨a + k', by omega⟩)
        have hb2 := abs_le.mp (extDiff_abs_le_one hm hd ⟨a + k' + 1, by omega⟩)
        have hr1 := extDiff_rule1 hm hd ⟨a + k', by omega⟩
        dsimp only at hnz1 hnz2 hb1 hb2 hr1
        have heq : (⟨a + (k' + 1), by omega⟩ : Fin (2 * m)) = ⟨a + k' + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]
        omega
    have hb0 := abs_le.mp (extDiff_abs_le_one hm hd ⟨a, by omega⟩)
    have hnz0 := hnz ⟨a, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    dsimp only at hb0 hnz0
    have hcases : d ⟨a, by omega⟩ = 1 ∨ d ⟨a, by omega⟩ = -1 := by omega
    rcases hcases with ha1 | ha1
    · left
      intro j hj1 hj2
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj1
      have hheq : (⟨j.val, by omega⟩ : Fin (2 * m)) = ⟨a + k, by omega⟩ := Fin.ext hk
      rw [hheq, hsame k (by omega), ha1]
    · right
      intro j hj1 hj2
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj1
      have hheq : (⟨j.val, by omega⟩ : Fin (2 * m)) = ⟨a + k, by omega⟩ := Fin.ext hk
      rw [hheq, hsame k (by omega), ha1]

/-- Any `IsExtDiffRowMiD` containing both `1` and `-1` in its first `2 * m - 1` entries also
contains a `0` in its first `2 * m - 1` entries. -/
lemma exists_zero_of_pos_and_neg {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d)
    (hpos : ∃ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ = 1)
    (hneg : ∃ j : Fin (2 * m - 1), d ⟨j.val, by omega⟩ = -1) :
    ∃ z : Fin (2 * m - 1), d ⟨z.val, by omega⟩ = 0 := by
  by_contra hnz
  push Not at hnz
  obtain ⟨jp, hjp⟩ := hpos
  obtain ⟨jn, hjn⟩ := hneg
  rcases monochromatic_of_no_zero hm hd (a := 0) (b := 2 * m - 2) (by omega)
      (fun j _ _ ↦ hnz j) with all1 | allN1
  · have := all1 jn (Nat.zero_le _) (by have := jn.isLt; omega); omega
  · have := allN1 jp (Nat.zero_le _) (by have := jp.isLt; omega); omega

/-- Any zero-free prefix `[0, zMin)` of `Fin (2 * m - 1)` in an `IsExtDiffRowMiD` is monochromatic.
-/
lemma mono_prefix_of_no_zero {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) {zMin : ℕ} (hzMin_lt : zMin < 2 * m - 1)
    (hzMin_min : ∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ ≠ 0) :
    (∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ = 1) ∨
    (∀ j : Fin (2 * m - 1), j.val < zMin → d ⟨j.val, by omega⟩ = -1) := by
  by_cases hz0 : zMin = 0
  · exact Or.inl fun j hj ↦ False.elim (by omega)
  · have hmono := monochromatic_of_no_zero hm hd (a := 0) (b := zMin - 1) (by omega)
      (fun j hj1 hj2 ↦ hzMin_min j (by omega))
    rcases hmono with h1 | h1
    · exact Or.inl fun j hj ↦ h1 j (Nat.zero_le _) (by omega)
    · exact Or.inr fun j hj ↦ h1 j (Nat.zero_le _) (by omega)

/-- Any zero-free suffix `(zMax, 2 * m - 2]` of `Fin (2 * m - 1)` in an `IsExtDiffRowMiD` is
monochromatic. -/
lemma mono_suffix_of_no_zero {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) {zMax : ℕ} (_hzMax_lt : zMax < 2 * m - 1)
    (hzMax_max : ∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ ≠ 0) :
    (∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ = 1) ∨
    (∀ j : Fin (2 * m - 1), zMax < j.val → d ⟨j.val, by omega⟩ = -1) := by
  by_cases hzm : 2 * m - 2 ≤ zMax
  · exact Or.inl fun j hj ↦ False.elim (by have := j.isLt; omega)
  · have hmono := monochromatic_of_no_zero hm hd (a := zMax + 1) (b := 2 * m - 2) (by omega)
      (fun j hj1 hj2 ↦ hzMax_max j (by omega))
    rcases hmono with h1 | h1
    · exact Or.inl fun j hj ↦ h1 j (by omega) (by have := j.isLt; omega)
    · exact Or.inr fun j hj ↦ h1 j (by omega) (by have := j.isLt; omega)

end Papers.arxiv_2112_13912

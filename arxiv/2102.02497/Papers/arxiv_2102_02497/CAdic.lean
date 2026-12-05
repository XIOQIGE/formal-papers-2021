module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "A Rauzy fractal unbounded
   in all directions of the plane", arXiv:2102.02497v2 (arXiv:2102.02497),
   https://arxiv.org/abs/2102.02497, DOI: https://doi.org/10.5802/crmath.162. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_02497.CassaigneSubstitutions

/-!
# Unbalanced C-adic Word and Doeblin Letter-Frequency Convergence

This module constructs an explicit unbalanced C-adic infinite word `unbalancedCAdicWord` from
`cAdicUnbalancedDirective`, proves via Doeblin `1/2`-contraction on `posCAdicBlock` that it admits
a letter frequency vector, and shows that its finite factors realize every integer vector in `ℤ^3`
as a difference of abelianizations, following Mélodie Andrieu, *"A Rauzy fractal unbounded in all
directions of the plane"* (`arXiv:2102.02497v2`,
`Arxiv_Rauzy_fractalv2.tex`, Introduction, lines 180–187 and
225–230), under standard Lean axioms.

## Main declarations

- `cAdicUnbalancedDirective`, `isCAdicDirectiveSeq_cAdicUnbalancedDirective`: explicit primitive
  C-adic directive sequence interleaving `posCAdicBlock` with factor-difference blocks.
- `unbalancedCAdicWord`, `isStandardCAdicWord_unbalancedCAdicWord`,
  `isCAdicWord_unbalancedCAdicWord`: the resulting unbalanced C-adic word.
- `admitsLetterFrequencies_of_infinitely_many_posCAdicBlock`,
  `admitsLetterFrequencies_unbalancedCAdicWord`: Doeblin contraction proof of letter frequency
  convergence.
- `exists_factors_abelianize_sub_eq_unbalancedCAdicWord`,
  `exists_cAdicWord_admitsLetterFrequencies_and_all_diff`: realization of every `x : Fin 3 → ℤ`
  as `abelianize u - abelianize v` for factors `u, v` of `unbalancedCAdicWord`.

## Source correspondence

- `Arxiv_Rauzy_fractalv2.tex` (``,
  ``, lines 180–187 and 225–230): construction of an unbalanced C-adic word
  admitting letter frequencies whose abelianized factor differences exhaust `ℤ^3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_02497

section UnbalancedCAdicWord

private noncomputable def enumVec3 : ℕ → (Fin 3 → ℤ) :=
  Classical.choose (exists_surjective_nat (Fin 3 → ℤ))

private lemma enumVec3_surjective : Function.Surjective enumVec3 :=
  Classical.choose_spec (exists_surjective_nat (Fin 3 → ℤ))

private lemma cAdicBlockSeq_ext_mem {p : List (Fin 3 → List (Fin 3))}
    (hp : ∀ σ ∈ p, σ ∈ cAdicSet) : ∀ σ ∈ p ++ posCAdicBlock, σ ∈ cAdicSet := fun σ hσ ↦ by
  rcases List.mem_append.mp hσ with h | h
  · exact hp σ h
  · exact mem_cAdicSet_of_mem_posCAdicBlock h

private noncomputable def cAdicBlockSeq :
    ℕ → {p : List (Fin 3 → List (Fin 3)) // ∀ σ ∈ p, σ ∈ cAdicSet}
  | 0 => ⟨Classical.choose (cAdic_lemma_families (enumVec3 0)),
      (Classical.choose_spec (cAdic_lemma_families (enumVec3 0))).1⟩
  | k + 1 =>
    let prev := cAdicBlockSeq k; let hp_ext := cAdicBlockSeq_ext_mem prev.2
    let s := Classical.choose (cAdic_lemma_prefix hp_ext (enumVec3 (k + 1)))
    have hs := (Classical.choose_spec (cAdic_lemma_prefix hp_ext (enumVec3 (k + 1)))).1
    ⟨prev.1 ++ posCAdicBlock ++ s, fun σ hσ ↦ (List.mem_append.mp hσ).elim (hp_ext σ) (hs σ)⟩

private lemma cAdicBlockSeq_succ_eq (k : ℕ) :
    ∃ s : List (Fin 3 → List (Fin 3)), (∀ σ ∈ s, σ ∈ cAdicSet) ∧
      (cAdicBlockSeq (k + 1)).1 = (cAdicBlockSeq k).1 ++ posCAdicBlock ++ s :=
  ⟨_, (Classical.choose_spec (cAdic_lemma_prefix (cAdicBlockSeq_ext_mem (cAdicBlockSeq k).2)
    (enumVec3 (k + 1)))).1, by rw [cAdicBlockSeq]⟩

private lemma cAdicBlockSeq_prefix_le {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (cAdicBlockSeq k₁).1 <+: (cAdicBlockSeq k₂).1 := by
  induction k₂, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ k₂ _ ih =>
    obtain ⟨s, _, hs⟩ := cAdicBlockSeq_succ_eq k₂
    exact ih.trans (by rw [hs, List.append_assoc]; exact List.prefix_append _ _)

private lemma length_cAdicBlockSeq_ge (k : ℕ) : 5 * k ≤ (cAdicBlockSeq k).1.length := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨s, _, hs⟩ := cAdicBlockSeq_succ_eq k
    rw [hs]; simp only [List.length_append, length_posCAdicBlock]; omega

/-- Infinite directive sequence built inductively so every finite block `(cAdicBlockSeq k).1` is a
prefix and `posCAdicBlock` occurs infinitely often. -/
noncomputable def cAdicUnbalancedDirective (n : ℕ) : Fin 3 → List (Fin 3) :=
  (cAdicBlockSeq (n + 1)).1[n]'(by have := length_cAdicBlockSeq_ge (n + 1); omega)

private lemma cAdicUnbalancedDirective_mem (n : ℕ) : cAdicUnbalancedDirective n ∈ cAdicSet :=
  (cAdicBlockSeq (n + 1)).2 _ (List.getElem_mem _)

private lemma infPrefix_cAdicUnbalancedDirective_block (k : ℕ) :
    List.infPrefix cAdicUnbalancedDirective (cAdicBlockSeq k).1.length = (cAdicBlockSeq k).1 := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_; rw [List.getElem_infPrefix]
  change (cAdicBlockSeq (i + 1)).1[i]'(by have := length_cAdicBlockSeq_ge (i + 1); omega) =
    (cAdicBlockSeq k).1[i]'hi₂
  have hi_len₁ : i < (cAdicBlockSeq (i + 1)).1.length := by
    have := length_cAdicBlockSeq_ge (i + 1); omega
  rcases cAdicBlockSeq_prefix_le (show i + 1 ≤ max (i + 1) k from le_max_left _ _) with ⟨t₁, ht₁⟩
  rcases cAdicBlockSeq_prefix_le (show k ≤ max (i + 1) k from le_max_right _ _) with ⟨t₂, ht₂⟩
  have h1 := List.getElem_append_left (bs := t₁) hi_len₁ (h' := by rw [List.length_append]; omega)
  have h2 := List.getElem_append_left (bs := t₂) hi₂ (h' := by rw [List.length_append]; omega)
  simp only [ht₁] at h1; simp only [ht₂] at h2; exact h1.symm.trans h2

private lemma infSlice_cAdicUnbalancedDirective_posBlock (k : ℕ) :
    List.infSlice cAdicUnbalancedDirective (cAdicBlockSeq k).1.length 5 = posCAdicBlock := by
  obtain ⟨s, _, hs⟩ := cAdicBlockSeq_succ_eq k
  have hpref := infPrefix_cAdicUnbalancedDirective_block (k + 1)
  have hlen : (cAdicBlockSeq (k + 1)).1.length = (cAdicBlockSeq k).1.length + 5 + s.length := by
    rw [hs]; simp [length_posCAdicBlock, Nat.add_assoc]
  have hadd := (List.infPrefix_add cAdicUnbalancedDirective ((cAdicBlockSeq k).1.length + 5)
    s.length).trans (by rw [List.infPrefix_add])
  rw [← hlen, hpref, hs, infPrefix_cAdicUnbalancedDirective_block k] at hadd
  have h5 := congrArg (fun l : List (Fin 3 → List (Fin 3)) ↦
    (l.drop (cAdicBlockSeq k).1.length).take 5) hadd
  simp only [List.append_assoc, List.drop_left, List.take_left', List.length_infSlice] at h5
  exact h5.symm

/-- `cAdicUnbalancedDirective` is a valid C-adic directive sequence. -/
theorem isCAdicDirectiveSeq_cAdicUnbalancedDirective :
    IsCAdicDirectiveSeq cAdicUnbalancedDirective :=
  isCAdicDirectiveSeq_of_infinitely_many_posCAdicBlock cAdicUnbalancedDirective_mem fun m ↦
    ⟨(cAdicBlockSeq m).1.length, by have := length_cAdicBlockSeq_ge m; omega,
      infSlice_cAdicUnbalancedDirective_posBlock m⟩

/-- The unbalanced standard C-adic right-infinite word constructed from `cAdicUnbalancedDirective`.
-/
@[expose] noncomputable def unbalancedCAdicWord : ℕ → Fin 3 :=
  standardCAdicWordOfDirective cAdicUnbalancedDirective

theorem unbalancedCAdicWord_def :
    unbalancedCAdicWord = standardCAdicWordOfDirective cAdicUnbalancedDirective := rfl

/-- `unbalancedCAdicWord` is a standard C-adic word. -/
theorem isStandardCAdicWord_unbalancedCAdicWord : IsStandardCAdicWord unbalancedCAdicWord :=
  isStandardCAdicWord_standardCAdicWordOfDirective isCAdicDirectiveSeq_cAdicUnbalancedDirective

/-- `unbalancedCAdicWord` is a C-adic word. -/
theorem isCAdicWord_unbalancedCAdicWord : IsCAdicWord unbalancedCAdicWord :=
  isStandardCAdicWord_unbalancedCAdicWord.isCAdicWord

/-! #### Doeblin `1/2`-contraction and letter frequency convergence -/

private lemma count_evalSubList_eq_sum (p : List (Fin 3 → List (Fin 3)))
    (u : List (Fin 3)) (j : Fin 3) :
    ((evalSubList p u).count j : ℝ) =
      ∑ c : Fin 3, (u.count c : ℝ) * ((evalSubList p [c]).count j : ℝ) := by
  have hab := congrFun (abelianize_evalSubList p u) j
  rw [abelianize_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at hab
  have hcast := congrArg (Int.cast (R := ℝ)) hab
  simp only [abelianize_apply, incidenceMatrixList_singleton_entry, Int.cast_add, Int.cast_mul,
    Int.cast_natCast] at hcast
  simpa [Fin.sum_univ_three] using hcast

private lemma length_evalSubList_eq_sum (p : List (Fin 3 → List (Fin 3))) (u : List (Fin 3)) :
    ((evalSubList p u).length : ℝ) =
      ∑ c : Fin 3, (u.count c : ℝ) * ((evalSubList p [c]).length : ℝ) := by
  have hcast := congrArg (Int.cast (R := ℝ)) (sum_abelianize_eq_length (evalSubList p u))
  simp only [abelianize_apply, Int.cast_sum, Int.cast_natCast] at hcast
  rw [← hcast, Finset.sum_congr rfl fun j _ ↦ count_evalSubList_eq_sum p u j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
  simpa [abelianize_apply] using
    congrArg (Int.cast (R := ℝ)) (sum_abelianize_eq_length (evalSubList p [c]))

private lemma count_take_evalSubList_bounds
    (p : List (Fin 3 → List (Fin 3))) (j : Fin 3)
    {lo hi : ℝ} (hlo0 : 0 ≤ lo) (hhi1 : hi ≤ 1) (hlohi : lo ≤ hi)
    (hbounds : ∀ a : Fin 3,
      lo * ((evalSubList p [a]).length : ℝ) ≤ ((evalSubList p [a]).count j : ℝ) ∧
      ((evalSubList p [a]).count j : ℝ) ≤ hi * ((evalSubList p [a]).length : ℝ))
    (t : List (Fin 3)) (N : ℕ) (hN : N ≤ (evalSubList p t).length) :
    let M : ℝ := max ((evalSubList p [0]).length : ℝ)
      (max ((evalSubList p [1]).length : ℝ) ((evalSubList p [2]).length : ℝ))
    lo * (N : ℝ) - M ≤ (((evalSubList p t).take N).count j : ℝ) ∧
    (((evalSubList p t).take N).count j : ℝ) ≤ hi * (N : ℝ) + M := by
  intro M; induction t generalizing N with
  | nil =>
    rw [evalSubList_word_nil, List.length_nil] at hN; obtain rfl := Nat.eq_zero_of_le_zero hN
    simp only [evalSubList_word_nil, List.take_nil, List.count_nil, Nat.cast_zero, mul_zero,
      zero_sub, zero_add]
    have hM : 0 ≤ M := le_trans (Nat.cast_nonneg _) (le_max_left _ _); exact ⟨by linarith, hM⟩
  | cons a tl ih =>
    rw [← List.singleton_append, evalSubList_word_append] at hN ⊢
    set W := evalSubList p [a]
    have hWM : (W.length : ℝ) ≤ M := by
      fin_cases a
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    by_cases hle : N ≤ W.length
    · rw [List.take_append_of_le_length hle]
      have hcnt : (((W.take N).count j : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr
        ((List.count_le_length (a := j) (l := W.take N)).trans (List.length_take_le N W))
      have hNM : (N : ℝ) ≤ M := le_trans (Nat.cast_le.mpr hle) hWM
      have hloN : lo * (N : ℝ) ≤ M := by
        have := mul_le_mul_of_nonneg_right (hlohi.trans hhi1) (Nat.cast_nonneg N); linarith
      have hhiN : 0 ≤ hi * (N : ℝ) := mul_nonneg (hlo0.trans hlohi) (Nat.cast_nonneg N)
      exact ⟨by linarith [(Nat.cast_nonneg ((W.take N).count j) : (0 : ℝ) ≤ _)], by linarith⟩
    · have hgt : W.length < N := Nat.lt_of_not_ge hle
      rw [List.take_append, List.take_of_length_le hgt.le, List.count_append, Nat.cast_add]
      obtain ⟨ih_lo, ih_hi⟩ := ih (N - W.length) (by rw [List.length_append] at hN; omega)
      obtain ⟨hW_lo, hW_hi⟩ := hbounds a; rw [Nat.cast_sub hgt.le] at ih_lo ih_hi
      constructor <;> linarith

private lemma doeblin_lower_bound {L C : Fin 3 → ℝ} (hL_pos : ∀ c, 0 < L c)
    {A : Fin 3 → Fin 3 → ℝ} (hA_lo : ∀ r c, 1 ≤ A r c) (hA_hi : ∀ r c, A r c ≤ 2)
    (lo : ℝ) (hlo_bound : ∀ c, lo ≤ C c / L c) (r : Fin 3) :
    lo + ((∑ c : Fin 3, C c) / (∑ c : Fin 3, L c) - lo) / 2 ≤
      (∑ c : Fin 3, A r c * C c) / (∑ c : Fin 3, A r c * L c) := by
  set W := ∑ c : Fin 3, L c; set S := ∑ c : Fin 3, C c; set q := S / W
  set L' := ∑ c : Fin 3, A r c * L c; set C' := ∑ c : Fin 3, A r c * C c
  have hW_pos : 0 < W := Finset.sum_pos (fun c _ ↦ hL_pos c) Finset.univ_nonempty
  have hL'_pos : 0 < L' :=
    Finset.sum_pos (fun c _ ↦ mul_pos (by linarith [hA_lo r c]) (hL_pos c)) Finset.univ_nonempty
  have hlo_mul : ∀ c, lo * L c ≤ C c := fun c ↦ (le_div_iff₀ (hL_pos c)).mp (hlo_bound c)
  have hq_lo : lo ≤ q := by
    rw [le_div_iff₀ hW_pos, Finset.mul_sum]; exact Finset.sum_le_sum fun c _ ↦ hlo_mul c
  have hL'_le_2W : L' ≤ 2 * W := calc L' = ∑ c : Fin 3, A r c * L c := rfl
    _ ≤ ∑ c : Fin 3, 2 * L c :=
      Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (hA_hi r c) (hL_pos c).le
    _ = 2 * W := (Finset.mul_sum _ _ _).symm
  have hdecomp : C' - lo * L' = (S - lo * W) + ∑ c : Fin 3, (A r c - 1) * (C c - lo * L c) := by
    simp only [C', L', S, W, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hsum_nonneg : 0 ≤ ∑ c : Fin 3, (A r c - 1) * (C c - lo * L c) :=
    Finset.sum_nonneg fun c _ ↦ mul_nonneg (by linarith [hA_lo r c]) (by linarith [hlo_mul c])
  have hqW : (q - lo) * W = S - lo * W := by rw [sub_mul, div_mul_cancel₀ _ hW_pos.ne']
  have h2 := mul_le_mul_of_nonneg_left hL'_le_2W (show 0 ≤ (q - lo) / 2 by linarith)
  have hdiv : (q - lo) / 2 ≤ C' / L' - lo := by
    rw [le_sub_iff_add_le, le_div_iff₀ hL'_pos]; linarith
  linarith

private lemma doeblin_contraction_step {L C : Fin 3 → ℝ} (hL_pos : ∀ c, 0 < L c)
    {A : Fin 3 → Fin 3 → ℝ} (hA_lo : ∀ r c, 1 ≤ A r c) (hA_hi : ∀ r c, A r c ≤ 2)
    (lo hi : ℝ) (hlo_bound : ∀ c, lo ≤ C c / L c) (hhi_bound : ∀ c, C c / L c ≤ hi) :
    let L' : Fin 3 → ℝ := fun r ↦ ∑ c : Fin 3, A r c * L c
    let C' : Fin 3 → ℝ := fun r ↦ ∑ c : Fin 3, A r c * C c
    let q : ℝ := (∑ c : Fin 3, C c) / (∑ c : Fin 3, L c)
    (∀ r, lo + (q - lo) / 2 ≤ C' r / L' r) ∧ (∀ r, C' r / L' r ≤ hi - (hi - q) / 2) := by
  refine ⟨fun r ↦ doeblin_lower_bound hL_pos hA_lo hA_hi lo hlo_bound r, fun r ↦ ?_⟩
  have hneg := doeblin_lower_bound hL_pos hA_lo hA_hi (-hi)
    (fun c ↦ by rw [neg_div, neg_le_neg_iff]; exact hhi_bound c) r
  simp only [mul_neg, Finset.sum_neg_distrib, neg_div] at hneg; linarith

private noncomputable def blockRatio (s : ℕ → Fin 3 → List (Fin 3)) (j : Fin 3)
    (m : ℕ) (c : Fin 3) : ℝ :=
  ((evalSubList (List.infPrefix s m) [c]).count j : ℝ) /
    ((evalSubList (List.infPrefix s m) [c]).length : ℝ)

private noncomputable def blockRatioLo (s : ℕ → Fin 3 → List (Fin 3)) (j : Fin 3) (m : ℕ) : ℝ :=
  min (blockRatio s j m 0) (min (blockRatio s j m 1) (blockRatio s j m 2))

private noncomputable def blockRatioHi (s : ℕ → Fin 3 → List (Fin 3)) (j : Fin 3) (m : ℕ) : ℝ :=
  max (blockRatio s j m 0) (max (blockRatio s j m 1) (blockRatio s j m 2))

private lemma blockRatio_len_pos {s : ℕ → Fin 3 → List (Fin 3)} (hs_mem : ∀ n, s n ∈ cAdicSet)
    (m : ℕ) (c : Fin 3) : (0 : ℝ) < ((evalSubList (List.infPrefix s m) [c]).length : ℝ) :=
  Nat.cast_pos.mpr (List.length_pos_of_ne_nil (evalSubList_ne_nil_of_forall_mem_cAdicSet
    (fun σ hσ ↦ by obtain ⟨_, _, rfl⟩ := List.mem_infPrefix.mp hσ; exact hs_mem _) (by simp)))

private lemma blockRatio_bounds {s : ℕ → Fin 3 → List (Fin 3)} (hs_mem : ∀ n, s n ∈ cAdicSet)
    (j : Fin 3) (m : ℕ) (c : Fin 3) :
    blockRatioLo s j m ≤ blockRatio s j m c ∧ blockRatio s j m c ≤ blockRatioHi s j m ∧
      0 ≤ blockRatioLo s j m ∧ blockRatioLo s j m ≤ blockRatioHi s j m ∧
      blockRatioHi s j m ≤ 1 := by
  have hr : ∀ d : Fin 3, 0 ≤ blockRatio s j m d ∧ blockRatio s j m d ≤ 1 := fun d ↦
    ⟨div_nonneg (Nat.cast_nonneg _) (blockRatio_len_pos hs_mem m d).le,
      div_le_one_of_le₀ (Nat.cast_le.mpr List.count_le_length) (blockRatio_len_pos hs_mem m d).le⟩
  have hlo : blockRatioLo s j m ≤ blockRatio s j m c := by
    fin_cases c
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hhi : blockRatio s j m c ≤ blockRatioHi s j m := by
    fin_cases c
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨hlo, hhi, by simp only [blockRatioLo, le_min_iff]; exact ⟨(hr 0).1, (hr 1).1, (hr 2).1⟩,
    hlo.trans hhi, by simp only [blockRatioHi, max_le_iff]; exact ⟨(hr 0).2, (hr 1).2, (hr 2).2⟩⟩

private lemma blockRatio_mono {s : ℕ → Fin 3 → List (Fin 3)} (hs_mem : ∀ n, s n ∈ cAdicSet)
    (j : Fin 3) {m n : ℕ} (hmn : m ≤ n) :
    blockRatioLo s j m ≤ blockRatioLo s j n ∧ blockRatioHi s j n ≤ blockRatioHi s j m := by
  have hbr : ∀ r' : Fin 3, blockRatioLo s j m ≤ blockRatio s j n r' ∧
      blockRatio s j n r' ≤ blockRatioHi s j m := fun r' ↦ by
    have heq : evalSubList (List.infPrefix s n) [r'] = evalSubList (List.infPrefix s m)
        (evalSubList (List.infSlice s m (n - m)) [r']) := by
      conv_lhs => rw [(Nat.add_sub_of_le hmn).symm, List.infPrefix_add, evalSubList_append]
    have hC := heq ▸ count_evalSubList_eq_sum (List.infPrefix s m)
      (evalSubList (List.infSlice s m (n - m)) [r']) j
    have hL := heq ▸ length_evalSubList_eq_sum (List.infPrefix s m)
      (evalSubList (List.infSlice s m (n - m)) [r'])
    have hlo_mul : blockRatioLo s j m * ((evalSubList (List.infPrefix s n) [r']).length : ℝ) ≤
        ((evalSubList (List.infPrefix s n) [r']).count j : ℝ) := by
      rw [hC, hL, Finset.mul_sum]; refine Finset.sum_le_sum fun c _ ↦ ?_
      have hc := (le_div_iff₀ (blockRatio_len_pos hs_mem m c)).mp (blockRatio_bounds hs_mem j m c).1
      nlinarith [hc, (Nat.cast_nonneg ((evalSubList (List.infSlice s m (n - m)) [r']).count c) :
        (0 : ℝ) ≤ _)]
    have hhi_mul : ((evalSubList (List.infPrefix s n) [r']).count j : ℝ) ≤
        blockRatioHi s j m * ((evalSubList (List.infPrefix s n) [r']).length : ℝ) := by
      rw [hC, hL, Finset.mul_sum]; refine Finset.sum_le_sum fun c _ ↦ ?_
      have hc := (div_le_iff₀ (blockRatio_len_pos hs_mem m c)).mp
        (blockRatio_bounds hs_mem j m c).2.1
      nlinarith [hc, (Nat.cast_nonneg ((evalSubList (List.infSlice s m (n - m)) [r']).count c) :
        (0 : ℝ) ≤ _)]
    exact ⟨(le_div_iff₀ (blockRatio_len_pos hs_mem n r')).mpr hlo_mul,
      (div_le_iff₀ (blockRatio_len_pos hs_mem n r')).mpr hhi_mul⟩
  exact ⟨by simp only [blockRatioLo, le_min_iff]; exact ⟨(hbr 0).1, (hbr 1).1, (hbr 2).1⟩,
    by simp only [blockRatioHi, max_le_iff]; exact ⟨(hbr 0).2, (hbr 1).2, (hbr 2).2⟩⟩

private lemma blockRatio_contract {s : ℕ → Fin 3 → List (Fin 3)} (hs_mem : ∀ n, s n ∈ cAdicSet)
    (m : ℕ) (j' : Fin 3) (hm_pos : List.infSlice s m 5 = posCAdicBlock) :
    blockRatioHi s j' (m + 5) - blockRatioLo s j' (m + 5) ≤
      (blockRatioHi s j' m - blockRatioLo s j' m) / 2 := by
  let L : Fin 3 → ℝ := fun c ↦ ((evalSubList (List.infPrefix s m) [c]).length : ℝ)
  let C : Fin 3 → ℝ := fun c ↦ ((evalSubList (List.infPrefix s m) [c]).count j' : ℝ)
  let A : Fin 3 → Fin 3 → ℝ := fun r' c ↦ ((evalSubList posCAdicBlock [r']).count c : ℝ)
  have hA_lo : ∀ r' c, 1 ≤ A r' c := fun r' c ↦ by
    have h1 := (incidenceMatrixList_posCAdicBlock_bounds r' c).1
    rw [incidenceMatrixList_singleton_entry] at h1
    simpa [A] using (Nat.cast_le (α := ℝ)).mpr (show 1 ≤ (evalSubList posCAdicBlock [r']).count c
      from by omega)
  have hA_hi : ∀ r' c, A r' c ≤ 2 := fun r' c ↦ by
    have h2 := (incidenceMatrixList_posCAdicBlock_bounds r' c).2
    rw [incidenceMatrixList_singleton_entry] at h2
    simpa [A] using (Nat.cast_le (α := ℝ)).mpr (show (evalSubList posCAdicBlock [r']).count c ≤ 2
      from by omega)
  have hCL : ∀ r', blockRatio s j' (m + 5) r' =
      (∑ c : Fin 3, A r' c * C c) / (∑ c : Fin 3, A r' c * L c) := fun r' ↦ by
    rw [blockRatio, show evalSubList (List.infPrefix s (m + 5)) [r'] = evalSubList
      (List.infPrefix s m) (evalSubList posCAdicBlock [r']) from by
      rw [List.infPrefix_add, hm_pos, evalSubList_append],
      count_evalSubList_eq_sum, length_evalSubList_eq_sum]
  obtain ⟨hlow, hup⟩ := doeblin_contraction_step (blockRatio_len_pos hs_mem m) hA_lo hA_hi
    (blockRatioLo s j' m) (blockRatioHi s j' m)
    (fun c ↦ (blockRatio_bounds hs_mem j' m c).1) (fun c ↦ (blockRatio_bounds hs_mem j' m c).2.1)
  have hlo_new : blockRatioLo s j' m + ((∑ c : Fin 3, C c) / (∑ c : Fin 3, L c) -
      blockRatioLo s j' m) / 2 ≤ blockRatioLo s j' (m + 5) := by
    simp only [blockRatioLo, le_min_iff]
    exact ⟨by rw [hCL 0]; exact hlow 0, by rw [hCL 1]; exact hlow 1, by rw [hCL 2]; exact hlow 2⟩
  have hhi_new : blockRatioHi s j' (m + 5) ≤ blockRatioHi s j' m - (blockRatioHi s j' m -
      (∑ c : Fin 3, C c) / (∑ c : Fin 3, L c)) / 2 := by
    simp only [blockRatioHi, max_le_iff]
    exact ⟨by rw [hCL 0]; exact hup 0, by rw [hCL 1]; exact hup 1, by rw [hCL 2]; exact hup 2⟩
  linarith

private lemma hasLetterFrequency_of_infinitely_many_posCAdicBlock
    {s : ℕ → (Fin 3 → List (Fin 3))} (hs_mem : ∀ n : ℕ, s n ∈ cAdicSet)
    (hs_pos : ∀ m : ℕ, ∃ k ≥ m, List.infSlice s k 5 = posCAdicBlock)
    (hs_dir : IsCAdicDirectiveSeq s) (j : Fin 3) :
    ∃ f : ℝ, HasLetterFrequency (standardCAdicWordOfDirective s) j f := by
  classical
  let w := standardCAdicWordOfDirective s; let nextIdx : ℕ → ℕ := fun m ↦ Nat.find (hs_pos m) + 5
  have hnext : ∀ m : ℕ, blockRatioHi s j (nextIdx m) - blockRatioLo s j (nextIdx m) ≤
      (blockRatioHi s j m - blockRatioLo s j m) / 2 := fun m ↦ by
    have hk := Nat.find_spec (hs_pos m); have hm := blockRatio_mono hs_mem j hk.1
    have hc := blockRatio_contract hs_mem (Nat.find (hs_pos m)) j hk.2
    change blockRatioHi s j (Nat.find (hs_pos m) + 5) -
      blockRatioLo s j (Nat.find (hs_pos m) + 5) ≤ (blockRatioHi s j m - blockRatioLo s j m) / 2
    linarith [hm.1, hm.2, hc]
  let idx : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ nextIdx prev)
  have hdiam_pow : ∀ k : ℕ, blockRatioHi s j (idx k) - blockRatioLo s j (idx k) ≤
      (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => change blockRatioHi s j 0 - blockRatioLo s j 0 ≤ 1; linarith
        [(blockRatio_bounds hs_mem j 0 0).2.2.1, (blockRatio_bounds hs_mem j 0 0).2.2.2.2]
    | succ k ih =>
      have hc := hnext (idx k)
      change blockRatioHi s j (nextIdx (idx k)) - blockRatioLo s j (nextIdx (idx k)) ≤
        (1 / 2 : ℝ) ^ (k + 1)
      rw [pow_succ]; linarith
  let f : ℝ := sSup (Set.range (blockRatioLo s j))
  have hbdd_lo : BddAbove (Set.range (blockRatioLo s j)) := ⟨1, by
    rintro _ ⟨m, rfl⟩
    exact ((blockRatio_bounds hs_mem j m 0).2.2.2.1).trans (blockRatio_bounds hs_mem j m 0).2.2.2.2⟩
  have hlo_le_f : ∀ m : ℕ, blockRatioLo s j m ≤ f := fun m ↦ le_csSup hbdd_lo ⟨m, rfl⟩
  have hf_le_hi : ∀ n : ℕ, f ≤ blockRatioHi s j n := fun n ↦
    csSup_le ⟨blockRatioLo s j 0, 0, rfl⟩ (by
      rintro _ ⟨m, rfl⟩
      have hm := (blockRatio_mono hs_mem j (le_max_left m n)).1
      have hn := (blockRatio_mono hs_mem j (le_max_right m n)).2
      linarith [(blockRatio_bounds hs_mem j (max m n) 0).2.2.2.1])
  refine ⟨f, ?_⟩; rw [hasLetterFrequency_iff, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  set m := idx k; let M : ℕ := max (evalSubList (List.infPrefix s m) [0]).length
    (max (evalSubList (List.infPrefix s m) [1]).length
      (evalSubList (List.infPrefix s m) [2]).length)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((M : ℝ) / (ε / 2))
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMN : (M : ℝ) / (N : ℝ) < ε / 2 := by
    have h2 := (div_lt_iff₀ (show 0 < ε / 2 by positivity)).mp
      (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left N₀ 1) hN)))
    rw [div_lt_iff₀ hN_real_pos]; linarith
  obtain ⟨n, hnm, hpref⟩ :
      ∃ n ≥ m, List.infPrefix w N <+: evalSubList (List.infPrefix s n) [0] := by
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
      (tendstoFiniteWords_iff_forall_infPrefix_isPrefix.mp
        (tendstoFiniteWords_standardCAdicWordOfDirective hs_dir 0) N)
    exact ⟨max n₀ m, le_max_right _ _, hn₀ (max n₀ m) (le_max_left _ _)⟩
  have heq_sub : evalSubList (List.infPrefix s n) [0] =
      evalSubList (List.infPrefix s m) (evalSubList (List.infSlice s m (n - m)) [0]) := by
    conv_lhs => rw [(Nat.add_sub_of_le hnm).symm, List.infPrefix_add, evalSubList_append]
  have htake : List.infPrefix w N =
      (evalSubList (List.infPrefix s m) (evalSubList (List.infSlice s m (n - m)) [0])).take N := by
    rcases hpref with ⟨tl, htl⟩; rw [← heq_sub, ← htl, List.take_left' (List.length_infPrefix w N)]
  have hN_le : N ≤ (evalSubList (List.infPrefix s m)
      (evalSubList (List.infSlice s m (n - m)) [0])).length := by
    rw [← heq_sub]; have hl := hpref.length_le; rwa [List.length_infPrefix] at hl
  have hbounds_W : ∀ a : Fin 3,
      blockRatioLo s j m * ((evalSubList (List.infPrefix s m) [a]).length : ℝ) ≤
        ((evalSubList (List.infPrefix s m) [a]).count j : ℝ) ∧
      ((evalSubList (List.infPrefix s m) [a]).count j : ℝ) ≤
        blockRatioHi s j m * ((evalSubList (List.infPrefix s m) [a]).length : ℝ) := fun a ↦
    ⟨(le_div_iff₀ (blockRatio_len_pos hs_mem m a)).mp (blockRatio_bounds hs_mem j m a).1,
      (div_le_iff₀ (blockRatio_len_pos hs_mem m a)).mp (blockRatio_bounds hs_mem j m a).2.1⟩
  obtain ⟨hcnt_lo, hcnt_hi⟩ := count_take_evalSubList_bounds (List.infPrefix s m) j
    (blockRatio_bounds hs_mem j m 0).2.2.1 (blockRatio_bounds hs_mem j m 0).2.2.2.2
    (blockRatio_bounds hs_mem j m 0).2.2.2.1 hbounds_W
    (evalSubList (List.infSlice s m (n - m)) [0]) N hN_le
  have hM_eq : (M : ℝ) = max ((evalSubList (List.infPrefix s m) [0]).length : ℝ)
      (max ((evalSubList (List.infPrefix s m) [1]).length : ℝ)
        ((evalSubList (List.infPrefix s m) [2]).length : ℝ)) := by simp [M, Nat.cast_max]
  rw [← htake] at hcnt_lo hcnt_hi; rw [← hM_eq] at hcnt_lo hcnt_hi
  have hdiv_lo : blockRatioLo s j m - (M : ℝ) / (N : ℝ) ≤
      ((List.infPrefix w N).count j : ℝ) / (N : ℝ) :=
    (le_div_iff₀ hN_real_pos).mpr (by rw [sub_mul, div_mul_cancel₀ _ hN_real_pos.ne']; linarith)
  have hdiv_hi : ((List.infPrefix w N).count j : ℝ) / (N : ℝ) ≤
      blockRatioHi s j m + (M : ℝ) / (N : ℝ) :=
    (div_le_iff₀ hN_real_pos).mpr (by rw [add_mul, div_mul_cancel₀ _ hN_real_pos.ne']; linarith)
  have hdiam_m : blockRatioHi s j m - blockRatioLo s j m < ε / 2 := (hdiam_pow k).trans_lt hk
  have hlo_f := hlo_le_f m; have hf_hi := hf_le_hi m
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Any sequence in `cAdicSet` containing `posCAdicBlock` starting at arbitrarily large indices
generates a standard C-adic word admitting letter frequencies. -/
theorem admitsLetterFrequencies_of_infinitely_many_posCAdicBlock
    {s : ℕ → (Fin 3 → List (Fin 3))} (hs_mem : ∀ n : ℕ, s n ∈ cAdicSet)
    (hs_pos : ∀ m : ℕ, ∃ k ≥ m, List.infSlice s k 5 = posCAdicBlock) :
    AdmitsLetterFrequencies (standardCAdicWordOfDirective s) := by
  classical
  have hs_dir := isCAdicDirectiveSeq_of_infinitely_many_posCAdicBlock hs_mem hs_pos
  have h := fun j : Fin 3 ↦
    hasLetterFrequency_of_infinitely_many_posCAdicBlock hs_mem hs_pos hs_dir j
  exact ⟨fun j ↦ Classical.choose (h j), fun j ↦ Classical.choose_spec (h j)⟩

/-- `unbalancedCAdicWord` admits a letter frequency vector. -/
theorem admitsLetterFrequencies_unbalancedCAdicWord : AdmitsLetterFrequencies unbalancedCAdicWord :=
  admitsLetterFrequencies_of_infinitely_many_posCAdicBlock cAdicUnbalancedDirective_mem
    fun m ↦ ⟨(cAdicBlockSeq m).1.length, by have := length_cAdicBlockSeq_ge m; omega,
      infSlice_cAdicUnbalancedDirective_posBlock m⟩


/-- Every integer vector `x : Fin 3 → ℤ` occurs as `abelianize u - abelianize v` for two factors
`u, v` of `unbalancedCAdicWord`. -/
theorem exists_factors_abelianize_sub_eq_unbalancedCAdicWord (x : Fin 3 → ℤ) :
    ∃ u ∈ InfiniteWord.oneSidedWordFactors unbalancedCAdicWord,
      ∃ v ∈ InfiniteWord.oneSidedWordFactors unbalancedCAdicWord,
        abelianize u - abelianize v = x := by
  obtain ⟨k, hk⟩ := enumVec3_surjective x
  have hfac : ∀ u : List (Fin 3), u <:+: evalSubList (cAdicBlockSeq k).1 [0] →
      u ∈ InfiniteWord.oneSidedWordFactors unbalancedCAdicWord := fun u hu ↦ by
    rw [← infPrefix_cAdicUnbalancedDirective_block k] at hu
    exact mem_oneSidedWordFactors_of_infix hu
      (evalSubList_singleton_mem_oneSidedWordFactors_standardCAdicWordOfDirective
        isCAdicDirectiveSeq_cAdicUnbalancedDirective (cAdicBlockSeq k).1.length 0)
  rcases k with _ | k
  · obtain ⟨u, v, hu, hv, hdiff⟩ := (Classical.choose_spec (cAdic_lemma_families (enumVec3 0))).2
    exact ⟨u, hfac u hu, v, hfac v hv, hdiff.trans hk⟩
  · let prev := cAdicBlockSeq k; have hp_ext := cAdicBlockSeq_ext_mem prev.2
    obtain ⟨u, v, hu, hv, hdiff⟩ :=
      (Classical.choose_spec (cAdic_lemma_prefix hp_ext (enumVec3 (k + 1)))).2
    have hblock : (cAdicBlockSeq (k + 1)).1 = prev.1 ++ posCAdicBlock ++
        Classical.choose (cAdic_lemma_prefix hp_ext (enumVec3 (k + 1))) := by rw [cAdicBlockSeq]
    rw [← hblock] at hu hv; exact ⟨u, hfac u hu, v, hfac v hv, hdiff.trans hk⟩

/-- Main C-adic theorem: there exists a C-adic word `w` admitting letter frequencies such that
every `x : Fin 3 → ℤ` occurs as `abelianize u - abelianize v` for two factors `u, v` of `w`. -/
theorem exists_cAdicWord_admitsLetterFrequencies_and_all_diff :
    ∃ w : ℕ → Fin 3, IsCAdicWord w ∧ AdmitsLetterFrequencies w ∧
      ∀ x : Fin 3 → ℤ,
        ∃ u ∈ InfiniteWord.oneSidedWordFactors w,
          ∃ v ∈ InfiniteWord.oneSidedWordFactors w, abelianize u - abelianize v = x :=
  ⟨unbalancedCAdicWord, isCAdicWord_unbalancedCAdicWord,
    admitsLetterFrequencies_unbalancedCAdicWord,
    exists_factors_abelianize_sub_eq_unbalancedCAdicWord⟩

end UnbalancedCAdicWord

end Papers.arxiv_2102_02497
end

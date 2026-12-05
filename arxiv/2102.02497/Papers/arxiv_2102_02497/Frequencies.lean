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

public import Papers.arxiv_2102_02497.Substitutions

/-!
# Letter Frequencies, Continued Fraction Cocycle, and Rational Independence

This module formalizes the existence, factor-set invariance, uniform factor convergence, and strict
positivity of letter frequencies for Arnoux–Rauzy and episturmian words, the prefix discrepancy
function, the multidimensional Arnoux–Rauzy continued fraction map `F_{AR}` together with its
projective cocycle along directive sequences, and the rational linear independence of the entries
of the letter frequency vector from Mélodie Andrieu, *"A Rauzy fractal unbounded in all directions
of the plane"* (`arXiv:2102.02497v2`, `Arxiv_Rauzy_fractalv2.tex`,
under standard Lean axioms, Sections 1, 2, 3, and
6).

## Main declarations

- **Existence, uniform convergence, factor invariance, and positivity of letter frequencies**:
  - `IsStandardEpisturmianWord.admitsLetterFrequencies`,
    `IsEpisturmianArWord.admitsLetterFrequencies`,
    `IsArnouxRauzyWord.admitsLetterFrequencies`: existence of letter frequencies for
    standard episturmian, episturmian Arnoux–Rauzy (`2 ≤ d`), and ternary Arnoux–Rauzy words.
  - `letterFreqVec_eq_of_isStandardEpisturmianWord_of_oneSidedWordFactors_eq`,
    `IsEpisturmianArWord.tendsto_uniform_factor_count_div`: invariance of
    `letterFreqVec` across words sharing the factor set of a standard episturmian word and uniform
    convergence of empirical letter proportions over all finite factors.
  - `IsEpisturmianArWord.letterFreqVec_pos`,
    `IsArnouxRauzyWord.letterFreqVec_pos`,
    `IsEpisturmianArWord.sum_letterFreqVec_eq_one`,
    `IsArnouxRauzyWord.sum_letterFreqVec_eq_one`: strict positivity of every letter
    frequency and unit total mass.
- **Discrepancy function**:
  - `discrepancy`: supremum norm deviation
    `max_{a} |count_a(p_n(w)) - n * f_w(a)|`, with `discrepancy_def`, `discrepancy_zero`,
    `discrepancy_nonneg`, `abs_count_sub_le_discrepancy`, and `discrepancy_le_iff`.
- **Arnoux–Rauzy continued fraction map and directive cocycle**:
  - `arnouxRauzyCFMap`: subtractive continued fraction map `F_{AR}` on `Fin d → ℝ`,
    with deterministic branch evaluations `arnouxRauzyCFMap_of_not_exists`,
    `arnouxRauzyCFMap_eq_update_of_unique`, `arnouxRauzyCFMap_eq_update_of_sum_erase_lt`,
    `arnouxRauzyCFMap_eq_vecMul_of_sum_erase_lt`, `arnouxRauzyCFMap_eq_vecMul_of_pos`, and
    explicit `Fin 3` branches `arnouxRauzyCFMap_fin3_zero`, `arnouxRauzyCFMap_fin3_one`,
    `arnouxRauzyCFMap_fin3_two`.
  - `exists_pos_smul_letterFreqVec_standardWordOfDirective_shift`,
    `sum_erase_letterFreqVec_lt_of_eq_arSub`,
    `exists_pos_arnouxRauzyCFMap_iterate_letterFreqVec`,
    `arnouxRauzyCFMap_iterate_letterFreqVec_pos`,
    `eq_arSub_iff_sum_erase_le_arnouxRauzyCFMap_iterate`,
    `eq_arSub_iff_sum_erase_lt_arnouxRauzyCFMap_iterate`: projective incidence-matrix
    cocycle and correspondence between `s n = arSub i` and coordinate dominance of `F_{AR}^n(f_0)`.
- **Rational linear independence of letter frequencies**:
  - `IsEpisturmianArWord.linearIndependent_letterFreqVec`,
    `IsStandardEpisturmianWord.linearIndependent_letterFreqVec`,
    `letterFreqVec_linearIndependent_of_isArnouxRauzyWord`: `ℚ`-linear independence of
    the letter frequency vector for `2 ≤ d` and for ternary Arnoux–Rauzy words, together with
    concrete intended-domain witnesses `admitsLetterFrequencies_cyclic` and
    `linearIndependent_letterFreqVec_cyclic`.

## Source correspondence

Anchored to `Arxiv_Rauzy_fractalv2.tex`:
- Section 1 (``, ``, lines 157–168, 197–209):
  `arnouxRauzyCFMap`, `arnouxRauzyCFMap_fin3_zero`, `arnouxRauzyCFMap_fin3_one`,
  `arnouxRauzyCFMap_fin3_two`, `IsArnouxRauzyWord.admitsLetterFrequencies`,
  `letterFreqVec_linearIndependent_of_isArnouxRauzyWord`,
  `IsEpisturmianArWord.linearIndependent_letterFreqVec`.
- Section 2 (``, lines 239–250):
  `letterFreqVec_linearIndependent_of_isArnouxRauzyWord`,
  `IsEpisturmianArWord.linearIndependent_letterFreqVec`.
- Section 3 (``, lines 314–322):
  `IsStandardEpisturmianWord.admitsLetterFrequencies`,
  `IsEpisturmianArWord.admitsLetterFrequencies`, `discrepancy`.
- Section 6 (``, ``, lines 528–546):
  `eq_arSub_iff_sum_erase_le_arnouxRauzyCFMap_iterate`,
  `arnouxRauzyCFMap_iterate_letterFreqVec_pos`,
  `IsEpisturmianArWord.linearIndependent_letterFreqVec`,
  `letterFreqVec_linearIndependent_of_isArnouxRauzyWord`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_02497

/-! ### 1. Existence, Factor Invariance, and Positivity of Letter Frequencies -/

section LetterFrequencyExistence

section BlockContraction

variable {d : ℕ} {s : ℕ → (Fin d → List (Fin d))}

private def arBlock (s : ℕ → (Fin d → List (Fin d))) (m : ℕ) (c : Fin d) : List (Fin d) :=
  evalSubList (List.infPrefix s m) [c]

private lemma arBlock_succ_same {m : ℕ} {u : Fin d} (hm : s m = arSub u) :
    arBlock s (m + 1) u = arBlock s m u := by
  rw [arBlock, List.infPrefix_succ, evalSubList_append, evalSubList_cons, evalSubList_nil,
    evalSub_singleton, hm, arSub_same, arBlock]

private lemma arBlock_succ_of_ne {m : ℕ} {u c : Fin d} (hm : s m = arSub u) (hcu : c ≠ u) :
    arBlock s (m + 1) c = arBlock s m u ++ arBlock s m c := by
  rw [arBlock, List.infPrefix_succ, evalSubList_append, evalSubList_cons, evalSubList_nil,
    evalSub_singleton, hm, arSub_of_ne hcu, show ([u, c] : List (Fin d)) = [u] ++ [c] from rfl,
    evalSubList_word_append, arBlock, arBlock]

private lemma mem_arBlock_self (hs : ∀ k : ℕ, s k ∈ arSet d) (m : ℕ) (c : Fin d) :
    c ∈ arBlock s m c := by
  induction m generalizing c with
  | zero => simp [arBlock]
  | succ m ih =>
    obtain ⟨u, hu⟩ := mem_arSet_iff.mp (hs m)
    by_cases hcu : c = u
    · subst hcu; rw [arBlock_succ_same hu.symm]; exact ih c
    · rw [arBlock_succ_of_ne hu.symm hcu]; exact List.mem_append_right _ (ih c)

private def arBlockLen (s : ℕ → (Fin d → List (Fin d))) (m : ℕ) (c : Fin d) : ℝ :=
  ((arBlock s m c).length : ℝ)

private noncomputable def arBlockRatio (s : ℕ → (Fin d → List (Fin d)))
    (a : Fin d) (m : ℕ) (c : Fin d) : ℝ :=
  ((arBlock s m c).count a : ℝ) / arBlockLen s m c

private lemma arBlockLen_pos (hs : ∀ k : ℕ, s k ∈ arSet d) (m : ℕ) (c : Fin d) :
    0 < arBlockLen s m c := by
  rw [arBlockLen]
  exact_mod_cast List.length_pos_of_ne_nil (List.ne_nil_of_mem (mem_arBlock_self hs m c))

private lemma arBlockLen_succ_same {m : ℕ} {u : Fin d} (hm : s m = arSub u) :
    arBlockLen s (m + 1) u = arBlockLen s m u := by
  simp [arBlockLen, arBlock_succ_same hm]

private lemma arBlockLen_succ_of_ne {m : ℕ} {u c : Fin d} (hm : s m = arSub u) (hcu : c ≠ u) :
    arBlockLen s (m + 1) c = arBlockLen s m u + arBlockLen s m c := by
  simp [arBlockLen, arBlock_succ_of_ne hm hcu, Nat.cast_add]

private lemma arBlockRatio_succ_same (a : Fin d) {m : ℕ} {u : Fin d} (hm : s m = arSub u) :
    arBlockRatio s a (m + 1) u = arBlockRatio s a m u := by
  simp [arBlockRatio, arBlock_succ_same hm, arBlockLen_succ_same hm]

private lemma arBlockRatio_succ_of_ne (hs : ∀ k : ℕ, s k ∈ arSet d) (a : Fin d)
    {m : ℕ} {u c : Fin d} (hm : s m = arSub u) (hcu : c ≠ u) :
    arBlockRatio s a (m + 1) c =
      (arBlockRatio s a m u * arBlockLen s m u + arBlockRatio s a m c * arBlockLen s m c) /
        (arBlockLen s m u + arBlockLen s m c) := by
  have hlu : arBlockLen s m u ≠ 0 := (arBlockLen_pos hs m u).ne'
  have hlc : arBlockLen s m c ≠ 0 := (arBlockLen_pos hs m c).ne'
  rw [arBlockRatio, arBlock_succ_of_ne hm hcu, List.count_append, Nat.cast_add,
    arBlockLen_succ_of_ne hm hcu, arBlockRatio, arBlockRatio, div_mul_cancel₀ _ hlu,
    div_mul_cancel₀ _ hlc]

private noncomputable def arRatioLo [Nonempty (Fin d)]
    (s : ℕ → (Fin d → List (Fin d))) (a : Fin d) (m : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (arBlockRatio s a m)

private noncomputable def arRatioHi [Nonempty (Fin d)]
    (s : ℕ → (Fin d → List (Fin d))) (a : Fin d) (m : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (arBlockRatio s a m)

private lemma arRatioLo_le [Nonempty (Fin d)] (a : Fin d) (m : ℕ) (c : Fin d) :
    arRatioLo s a m ≤ arBlockRatio s a m c :=
  Finset.inf'_le _ (Finset.mem_univ c)

private lemma le_arRatioHi [Nonempty (Fin d)] (a : Fin d) (m : ℕ) (c : Fin d) :
    arBlockRatio s a m c ≤ arRatioHi s a m :=
  Finset.le_sup' _ (Finset.mem_univ c)

private lemma arRatioLo_le_arRatioHi [Nonempty (Fin d)] (a : Fin d) (m : ℕ) :
    arRatioLo s a m ≤ arRatioHi s a m := by
  obtain ⟨c⟩ := ‹Nonempty (Fin d)›
  exact (arRatioLo_le (s := s) a m c).trans (le_arRatioHi (s := s) a m c)

private lemma arRatioLo_nonneg [Nonempty (Fin d)] (a : Fin d) (m : ℕ) : 0 ≤ arRatioLo s a m :=
  (Finset.le_inf'_iff _ _).mpr fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma arRatioHi_le_one [Nonempty (Fin d)] (a : Fin d) (m : ℕ) : arRatioHi s a m ≤ 1 :=
  (Finset.sup'_le_iff _ _).mpr fun _ _ ↦ by
    rw [arBlockRatio, arBlockLen]
    exact div_le_one_of_le₀ (by exact_mod_cast List.count_le_length) (Nat.cast_nonneg _)

private lemma arRatioLo_mono [Nonempty (Fin d)] (hs : ∀ k : ℕ, s k ∈ arSet d) (a : Fin d) :
    Monotone (arRatioLo s a) := by
  refine monotone_nat_of_le_succ fun m ↦ (Finset.le_inf'_iff _ _).mpr fun c _ ↦ ?_
  obtain ⟨u, hu⟩ := mem_arSet_iff.mp (hs m)
  by_cases hcu : c = u
  · subst hcu; rw [arBlockRatio_succ_same a hu.symm]; exact arRatioLo_le a m c
  · rw [arBlockRatio_succ_of_ne hs a hu.symm hcu]
    have hlu := arBlockLen_pos hs m u; have hlc := arBlockLen_pos hs m c
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_right (arRatioLo_le (s := s) a m u) hlu.le,
      mul_le_mul_of_nonneg_right (arRatioLo_le (s := s) a m c) hlc.le]

private lemma arRatioHi_anti [Nonempty (Fin d)] (hs : ∀ k : ℕ, s k ∈ arSet d) (a : Fin d) :
    Antitone (arRatioHi s a) := by
  refine antitone_nat_of_succ_le fun m ↦ (Finset.sup'_le_iff _ _).mpr fun c _ ↦ ?_
  obtain ⟨u, hu⟩ := mem_arSet_iff.mp (hs m)
  by_cases hcu : c = u
  · subst hcu; rw [arBlockRatio_succ_same a hu.symm]; exact le_arRatioHi a m c
  · rw [arBlockRatio_succ_of_ne hs a hu.symm hcu]
    have hlu := arBlockLen_pos hs m u; have hlc := arBlockLen_pos hs m c
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_right (le_arRatioHi (s := s) a m u) hlu.le,
      mul_le_mul_of_nonneg_right (le_arRatioHi (s := s) a m c) hlc.le]

private lemma exists_arRatio_contraction_step [Nonempty (Fin d)]
    (hs : IsArDirectiveSeq s) (a : Fin d) (m : ℕ) :
    ∃ m' : ℕ, m ≤ m' ∧
      arRatioHi s a m' - arRatioLo s a m' ≤ (arRatioHi s a m - arRatioLo s a m) / 2 := by
  classical
  obtain ⟨hs_set, hs_inf⟩ := isArDirectiveSeq_iff.mp hs
  obtain ⟨amax, _, hamax⟩ := Finset.exists_max_image Finset.univ (arBlockLen s m)
    Finset.univ_nonempty
  have hex : ∃ t : ℕ, m ≤ t ∧ s t = arSub amax := by
    obtain ⟨t₀, ht₀_eq, ht₀_gt⟩ := (hs_inf amax).exists_gt m
    exact ⟨t₀, ht₀_gt.le, ht₀_eq⟩
  let t₁ : ℕ := Nat.find hex
  obtain ⟨ht₁_ge, ht₁_eq⟩ := Nat.find_spec hex
  have hmax_t₁ : ∀ t : ℕ, m ≤ t → t ≤ t₁ → ∀ c : Fin d, arBlockLen s t c ≤ arBlockLen s t amax := by
    intro t hmt
    induction t, hmt using Nat.le_induction with
    | base => exact fun _ c ↦ hamax c (Finset.mem_univ c)
    | succ t hmt ih =>
      intro htt c
      obtain ⟨u, hu⟩ := mem_arSet_iff.mp (hs_set t)
      have hamax_ne_u : amax ≠ u := fun heq ↦
        Nat.find_min hex (Nat.lt_of_succ_le htt) ⟨hmt, hu.symm.trans (congrArg arSub heq.symm)⟩
      rw [arBlockLen_succ_of_ne hu.symm hamax_ne_u]
      by_cases hcu : c = u
      · subst hcu; rw [arBlockLen_succ_same hu.symm]; linarith [arBlockLen_pos hs_set t amax]
      · rw [arBlockLen_succ_of_ne hu.symm hcu]; linarith [ih (Nat.le_of_succ_le htt) c]
  have hW_max := hmax_t₁ t₁ ht₁_ge le_rfl
  set W : ℝ := arBlockLen s t₁ amax
  set qstar : ℝ := arBlockRatio s a t₁ amax
  have hlo_t₁ : ∀ c : Fin d, arRatioLo s a m ≤ arBlockRatio s a t₁ c := fun c ↦
    (arRatioLo_mono hs_set a ht₁_ge).trans (arRatioLo_le a t₁ c)
  have hhi_t₁ : ∀ c : Fin d, arBlockRatio s a t₁ c ≤ arRatioHi s a m := fun c ↦
    (le_arRatioHi a t₁ c).trans (arRatioHi_anti hs_set a ht₁_ge)
  have hlo_bound : (arRatioLo s a m + qstar) / 2 ≤ arRatioLo s a (t₁ + 1) := by
    refine (Finset.le_inf'_iff _ _).mpr fun c _ ↦ ?_
    by_cases hc : c = amax
    · subst hc; rw [arBlockRatio_succ_same a ht₁_eq]; linarith [hlo_t₁ c]
    · rw [arBlockRatio_succ_of_ne hs_set a ht₁_eq hc]
      have hL := arBlockLen_pos hs_set t₁ c; have hW := arBlockLen_pos hs_set t₁ amax
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      have hdiff : 0 ≤ (qstar - arRatioLo s a m) * (W - arBlockLen s t₁ c) +
          2 * (arBlockRatio s a t₁ c - arRatioLo s a m) * arBlockLen s t₁ c :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr (hlo_t₁ amax)) (sub_nonneg.mpr (hW_max c)))
          (mul_nonneg (by linarith [hlo_t₁ c]) hL.le)
      linarith
  have hhi_bound : arRatioHi s a (t₁ + 1) ≤ (arRatioHi s a m + qstar) / 2 := by
    refine (Finset.sup'_le_iff _ _).mpr fun c _ ↦ ?_
    by_cases hc : c = amax
    · subst hc; rw [arBlockRatio_succ_same a ht₁_eq]; linarith [hhi_t₁ c]
    · rw [arBlockRatio_succ_of_ne hs_set a ht₁_eq hc]
      have hL := arBlockLen_pos hs_set t₁ c; have hW := arBlockLen_pos hs_set t₁ amax
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have hdiff : 0 ≤ (arRatioHi s a m - qstar) * (W - arBlockLen s t₁ c) +
          2 * (arRatioHi s a m - arBlockRatio s a t₁ c) * arBlockLen s t₁ c :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr (hhi_t₁ amax)) (sub_nonneg.mpr (hW_max c)))
          (mul_nonneg (by linarith [hhi_t₁ c]) hL.le)
      linarith
  exact ⟨t₁ + 1, Nat.le_succ_of_le ht₁_ge, by linarith⟩

private lemma exists_limit_arRatio [Nonempty (Fin d)] (hs : IsArDirectiveSeq s) (a : Fin d) :
    ∃ fa : ℝ, (∀ m : ℕ, arRatioLo s a m ≤ fa ∧ fa ≤ arRatioHi s a m) ∧
      Filter.Tendsto (fun m ↦ arRatioHi s a m - arRatioLo s a m) Filter.atTop (nhds 0) := by
  have hs_set := (isArDirectiveSeq_iff.mp hs).1
  have hgap_pow : ∀ k : ℕ, ∃ m : ℕ, arRatioHi s a m - arRatioLo s a m ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [pow_zero]
      linarith [arRatioLo_nonneg (s := s) a 0, arRatioHi_le_one (s := s) a 0]
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨m', _, hm'⟩ := exists_arRatio_contraction_step hs a m
      exact ⟨m', by rw [pow_succ]; linarith⟩
  have hgap_tendsto :
      Filter.Tendsto (fun m ↦ arRatioHi s a m - arRatioLo s a m) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨M, hM⟩ := hgap_pow k
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (arRatioLo_le_arRatioHi a m))]
    have hle : arRatioHi s a m - arRatioLo s a m ≤ arRatioHi s a M - arRatioLo s a M := by
      linarith [arRatioLo_mono hs_set a hm, arRatioHi_anti hs_set a hm]
    exact (hle.trans hM).trans_lt hk
  have hne : (Set.range (arRatioLo s a)).Nonempty := ⟨arRatioLo s a 0, 0, rfl⟩
  have hbdd : BddAbove (Set.range (arRatioLo s a)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact (arRatioLo_le_arRatioHi a m).trans (arRatioHi_le_one a m)
  obtain ⟨fa, hfa⟩ := Real.exists_isLUB hne hbdd
  refine ⟨fa, fun m ↦ ⟨hfa.1 ⟨m, rfl⟩, hfa.2 ?_⟩, hgap_tendsto⟩
  rintro _ ⟨k, rfl⟩
  exact (arRatioLo_mono hs_set a (Nat.le_max_right m k)).trans
    ((arRatioLo_le_arRatioHi a (max m k)).trans (arRatioHi_anti hs_set a (Nat.le_max_left m k)))

end BlockContraction

private lemma prefix_evalSubList_decomp {α : Type*} [Nonempty α]
    (p : List (α → List α)) {y u : List α} (hu : u <+: evalSubList p y) :
    ∃ (y' v₂ : List α) (c₂ : α), u = evalSubList p y' ++ v₂ ∧ v₂ <+: evalSubList p [c₂] := by
  obtain ⟨c₀⟩ := ‹Nonempty α›
  induction y generalizing u with
  | nil =>
    rw [evalSubList_word_nil, List.prefix_nil] at hu; subst hu
    exact ⟨[], [], c₀, by simp [evalSubList_word_nil], List.nil_prefix⟩
  | cons c tl ih =>
    rw [← List.singleton_append, evalSubList_word_append] at hu
    rcases hu with ⟨t, ht⟩
    by_cases hlen : u.length ≤ (evalSubList p [c]).length
    · have htk := congrArg (List.take u.length) ht
      rw [List.take_left, List.take_append_of_le_length hlen] at htk
      exact ⟨[], u, c, by simp [evalSubList_word_nil], htk ▸ List.take_prefix _ _⟩
    · have hle := Nat.le_of_not_ge hlen
      have htake := congrArg (List.take (evalSubList p [c]).length) ht
      rw [List.take_append_of_le_length hle, List.take_left] at htake
      have hd := congrArg (List.drop (evalSubList p [c]).length) ht
      rw [List.drop_append_of_le_length hle, List.drop_left] at hd
      obtain ⟨y', v₂, c₂, hy', hv₂⟩ := ih ⟨t, hd⟩
      refine ⟨c :: y', v₂, c₂, ?_, hv₂⟩
      rw [← List.take_append_drop (evalSubList p [c]).length u, htake, hy', ← List.append_assoc,
        ← evalSubList_word_append, List.singleton_append]

private lemma infix_evalSubList_decomp {α : Type*} [Nonempty α]
    (p : List (α → List α)) {y u : List α} (hu : u <:+: evalSubList p y) :
    (∃ c : α, u <:+: evalSubList p [c]) ∨
      ∃ (v₁ y' v₂ : List α) (c₁ c₂ : α),
        u = v₁ ++ evalSubList p y' ++ v₂ ∧
          v₁ <:+ evalSubList p [c₁] ∧ v₂ <+: evalSubList p [c₂] := by
  obtain ⟨c₀⟩ := ‹Nonempty α›
  rcases hu with ⟨pre, suf, hps⟩
  have hpref : pre ++ u <+: evalSubList p y := ⟨suf, hps⟩
  clear hps suf
  induction y generalizing pre with
  | nil =>
    rw [evalSubList_word_nil, List.prefix_nil, List.append_eq_nil_iff] at hpref
    rcases hpref with ⟨_, rfl⟩
    exact Or.inl ⟨c₀, List.nil_infix⟩
  | cons c tl ih =>
    rw [← List.singleton_append, evalSubList_word_append] at hpref
    set Bc := evalSubList p [c]
    rcases hpref with ⟨t, ht⟩
    by_cases h1 : (pre ++ u).length ≤ Bc.length
    · have htk := congrArg (List.take (pre ++ u).length) ht
      rw [List.take_left, List.take_append_of_le_length h1] at htk
      rcases (htk ▸ List.take_prefix (pre ++ u).length Bc : pre ++ u <+: Bc) with ⟨s, hs⟩
      exact Or.inl ⟨c, pre, s, hs⟩
    · by_cases h2 : Bc.length ≤ pre.length
      · have hd := congrArg (List.drop Bc.length)
          (by simpa only [List.append_assoc] using ht : pre ++ (u ++ t) = Bc ++ evalSubList p tl)
        rw [List.drop_append_of_le_length h2, List.drop_left, ← List.append_assoc] at hd
        exact ih (pre.drop Bc.length) ⟨t, hd⟩
      · let k : ℕ := Bc.length - pre.length
        have hk_le : k ≤ u.length := by rw [List.length_append] at h1; omega
        have hk_eq : (pre ++ u.take k).length = Bc.length := by
          rw [List.length_append, List.length_take_of_le hk_le]; omega
        have hsplit : (pre ++ u.take k) ++ (u.drop k ++ t) = Bc ++ evalSubList p tl := by
          rw [List.append_assoc pre (u.take k), ← List.append_assoc (u.take k) (u.drop k) t,
            List.take_append_drop, ← List.append_assoc, ht]
        have hv₁_eq := congrArg (List.take Bc.length) hsplit
        rw [List.take_left' hk_eq, List.take_left] at hv₁_eq
        have hdr := congrArg (List.drop Bc.length) hsplit
        rw [List.drop_left' hk_eq, List.drop_left] at hdr
        obtain ⟨y', v₂, c₂, hy', hv₂⟩ := prefix_evalSubList_decomp p ⟨t, hdr⟩
        refine Or.inr ⟨u.take k, y', v₂, c, c₂, ?_, ⟨pre, hv₁_eq⟩, hv₂⟩
        conv_lhs => rw [← List.take_append_drop k u]
        rw [hy', ← List.append_assoc]

private lemma abs_count_sub_mul_length_le {α : Type*} [DecidableEq α]
    (a : α) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (v : List α) :
    |((v.count a : ℝ) - f * (v.length : ℝ))| ≤ (v.length : ℝ) := by
  have hcnt0 : (0 : ℝ) ≤ (v.count a : ℝ) := Nat.cast_nonneg _
  have hcnt1 : (v.count a : ℝ) ≤ (v.length : ℝ) := by exact_mod_cast List.count_le_length
  have hm0 := mul_nonneg hf0 (Nat.cast_nonneg v.length)
  have hm1 := mul_le_of_le_one_left (Nat.cast_nonneg v.length) hf1
  rw [abs_le]; constructor <;> linarith

private lemma abs_count_sub_evalSubList_le {d : ℕ}
    (p : List (Fin d → List (Fin d))) (a : Fin d) {f ε : ℝ}
    (hblock : ∀ c : Fin d,
      |(((evalSubList p [c]).count a : ℝ) - f * ((evalSubList p [c]).length : ℝ))| ≤
        ε * ((evalSubList p [c]).length : ℝ))
    (y : List (Fin d)) :
    |(((evalSubList p y).count a : ℝ) - f * ((evalSubList p y).length : ℝ))| ≤
      ε * ((evalSubList p y).length : ℝ) := by
  induction y with
  | nil => simp [evalSubList_word_nil]
  | cons c tl ih =>
    rw [← List.singleton_append, evalSubList_word_append, List.count_append, List.length_append,
      Nat.cast_add, Nat.cast_add]
    have hsplit : (((evalSubList p [c]).count a : ℝ) + ((evalSubList p tl).count a : ℝ)) -
        f * (((evalSubList p [c]).length : ℝ) + ((evalSubList p tl).length : ℝ)) =
      (((evalSubList p [c]).count a : ℝ) - f * ((evalSubList p [c]).length : ℝ)) +
        (((evalSubList p tl).count a : ℝ) - f * ((evalSubList p tl).length : ℝ)) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith [hblock c, ih])

private lemma exists_uniform_factor_freq_of_isArDirectiveSeq {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) :
    ∃ f : Fin d → ℝ, (∀ a : Fin d, 0 < f a) ∧
      ∀ (a : Fin d) {ε : ℝ}, 0 < ε →
        ∃ N : ℕ, ∀ u ∈ InfiniteWord.oneSidedWordFactors (standardWordOfDirective s),
          N ≤ u.length → |((u.count a : ℝ) / (u.length : ℝ)) - f a| < ε := by
  have hne_fin : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hnt_fin : Nontrivial (Fin d) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  obtain ⟨hs_set, hs_inf⟩ := isArDirectiveSeq_iff.mp hs
  classical
  let f : Fin d → ℝ := fun a ↦ Classical.choose (exists_limit_arRatio hs a)
  have hf_spec : ∀ a : Fin d,
      (∀ m : ℕ, arRatioLo s a m ≤ f a ∧ f a ≤ arRatioHi s a m) ∧
        Filter.Tendsto (fun m ↦ arRatioHi s a m - arRatioLo s a m) Filter.atTop (nhds 0) :=
    fun a ↦ Classical.choose_spec (exists_limit_arRatio hs a)
  have hf_pos : ∀ a : Fin d, 0 < f a := by
    intro a
    obtain ⟨m, hm⟩ := (hs_inf a).nonempty
    have hlo_pos : 0 < arRatioLo s a (m + 1) := by
      rw [arRatioLo, Finset.lt_inf'_iff]
      intro c _
      have hmem : a ∈ arBlock s (m + 1) c := by
        by_cases hca : c = a
        · subst hca; rw [arBlock_succ_same hm]; exact mem_arBlock_self hs_set m c
        · rw [arBlock_succ_of_ne hm hca]; exact List.mem_append_left _ (mem_arBlock_self hs_set m a)
      exact div_pos (by exact_mod_cast List.count_pos_iff.mpr hmem)
        (arBlockLen_pos hs_set (m + 1) c)
    exact hlo_pos.trans_le ((hf_spec a).1 (m + 1)).1
  refine ⟨f, hf_pos, fun a {ε} hε ↦ ?_⟩
  obtain ⟨m, hm_raw⟩ := Metric.tendsto_atTop.mp (hf_spec a).2 (ε / 2) (half_pos hε)
  have hm_gap : arRatioHi s a m - arRatioLo s a m < ε / 2 := by
    have hm := hm_raw m le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (arRatioLo_le_arRatioHi a m))] at hm
  set p := List.infPrefix s m
  let M : ℕ := Finset.univ.sup fun c : Fin d ↦ (evalSubList p [c]).length
  have hM_le : ∀ c : Fin d, (evalSubList p [c]).length ≤ M :=
    fun c ↦ Finset.le_sup (f := fun b : Fin d ↦ (evalSubList p [b]).length) (Finset.mem_univ c)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * (M : ℝ) / ε)
  refine ⟨max N₀ 1, fun u hu hNu ↦ ?_⟩
  have hlen_pos : (0 : ℝ) < (u.length : ℝ) := by exact_mod_cast (le_max_right N₀ 1).trans hNu
  have hN₀_le : (N₀ : ℝ) ≤ (u.length : ℝ) := by exact_mod_cast (le_max_left N₀ 1).trans hNu
  have hf0 : 0 ≤ f a := (hf_pos a).le
  have hf1 : f a ≤ 1 := ((hf_spec a).1 0).2.trans (arRatioHi_le_one a 0)
  obtain ⟨y, hy⟩ : ∃ y : List (Fin d), u <:+: evalSubList p y := by
    obtain ⟨k₀, hk₀⟩ := mem_oneSidedWordFactors_iff_exists_infix_infPrefix.mp hu
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((tendstoFiniteWords_iff_forall_infPrefix_isPrefix.mp
        (tendstoFiniteWords_standardWordOfDirective hd hs ⟨0, by omega⟩)) k₀)
    let k : ℕ := max m K
    have hpref_k := hK k (le_max_right m K)
    have hk_split : k = m + (k - m) := (Nat.add_sub_of_le (le_max_left m K)).symm
    refine ⟨evalSubList (List.infSlice s m (k - m)) [⟨0, by omega⟩], ?_⟩
    have heval : evalSubList (List.infPrefix s k) [⟨0, by omega⟩] =
        evalSubList p (evalSubList (List.infSlice s m (k - m)) [⟨0, by omega⟩]) := by
      conv_lhs => rw [hk_split, List.infPrefix_add, evalSubList_append]
    exact heval ▸ hk₀.trans hpref_k.isInfix
  set gap : ℝ := arRatioHi s a m - arRatioLo s a m
  have hgap_nonneg : 0 ≤ gap := sub_nonneg.mpr (arRatioLo_le_arRatioHi a m)
  have hblock_err : ∀ c : Fin d,
      |(((evalSubList p [c]).count a : ℝ) - f a * ((evalSubList p [c]).length : ℝ))| ≤
        gap * ((evalSubList p [c]).length : ℝ) := by
    intro c
    have hL : 0 < arBlockLen s m c := arBlockLen_pos hs_set m c
    have habs_q : |arBlockRatio s a m c - f a| ≤ gap := by
      rw [abs_le]; constructor <;>
        linarith [arRatioLo_le (s := s) a m c, le_arRatioHi (s := s) a m c,
          ((hf_spec a).1 m).1, ((hf_spec a).1 m).2]
    calc
      |(((evalSubList p [c]).count a : ℝ) - f a * ((evalSubList p [c]).length : ℝ))|
        = |(arBlockRatio s a m c - f a) * arBlockLen s m c| := by
          congr 1
          rw [sub_mul, arBlockRatio, div_mul_cancel₀ _ hL.ne']
          simp only [arBlock, arBlockLen, p]
      _ = |arBlockRatio s a m c - f a| * arBlockLen s m c := by rw [abs_mul, abs_of_pos hL]
      _ ≤ gap * ((evalSubList p [c]).length : ℝ) := mul_le_mul_of_nonneg_right habs_q hL.le
  have herr_u :
      |((u.count a : ℝ) - f a * (u.length : ℝ))| ≤ 2 * (M : ℝ) + gap * (u.length : ℝ) := by
    rcases infix_evalSubList_decomp p hy with ⟨c, huc⟩ | ⟨v₁, y', v₂, c₁, c₂, rfl, hv₁, hv₂⟩
    · have hle_M : (u.length : ℝ) ≤ (M : ℝ) := by exact_mod_cast huc.length_le.trans (hM_le c)
      exact (abs_count_sub_mul_length_le a hf0 hf1 u).trans
        (by linarith [mul_nonneg hgap_nonneg hlen_pos.le])
    · have hv₁_err : |((v₁.count a : ℝ) - f a * (v₁.length : ℝ))| ≤ (M : ℝ) :=
        (abs_count_sub_mul_length_le a hf0 hf1 v₁).trans
          (by exact_mod_cast hv₁.length_le.trans (hM_le c₁))
      have hv₂_err : |((v₂.count a : ℝ) - f a * (v₂.length : ℝ))| ≤ (M : ℝ) :=
        (abs_count_sub_mul_length_le a hf0 hf1 v₂).trans
          (by exact_mod_cast hv₂.length_le.trans (hM_le c₂))
      have hy'_err := abs_count_sub_evalSubList_le p a hblock_err y'
      have hy'_len : ((evalSubList p y').length : ℝ) ≤
          ((v₁ ++ evalSubList p y' ++ v₂).length : ℝ) := by
        exact_mod_cast (by simp only [List.length_append]; omega)
      have hsum_eq :
          (((v₁ ++ evalSubList p y' ++ v₂).count a : ℝ) -
              f a * ((v₁ ++ evalSubList p y' ++ v₂).length : ℝ)) =
            ((v₁.count a : ℝ) - f a * (v₁.length : ℝ)) +
              (((evalSubList p y').count a : ℝ) - f a * ((evalSubList p y').length : ℝ)) +
              ((v₂.count a : ℝ) - f a * (v₂.length : ℝ)) := by
        simp only [List.count_append, List.length_append, Nat.cast_add]; ring
      rw [hsum_eq]
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
        (by linarith [mul_le_mul_of_nonneg_left hy'_len hgap_nonneg])
  have hdiv_err :
      |((u.count a : ℝ) / (u.length : ℝ)) - f a| ≤ 2 * (M : ℝ) / (u.length : ℝ) + gap := by
    have hrew : ((u.count a : ℝ) / (u.length : ℝ) - f a) =
        ((u.count a : ℝ) - f a * (u.length : ℝ)) / (u.length : ℝ) := by
      rw [sub_div, mul_div_cancel_right₀ _ hlen_pos.ne']
    rw [hrew, abs_div, abs_of_pos hlen_pos, div_le_iff₀ hlen_pos]
    exact herr_u.trans_eq (by rw [add_mul, div_mul_cancel₀ _ hlen_pos.ne'])
  have hterm1 : 2 * (M : ℝ) / (u.length : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hlen_pos]
    have h1 : 4 * (M : ℝ) / ε < (u.length : ℝ) := hN₀.trans_le hN₀_le
    rw [div_lt_iff₀ hε] at h1; linarith
  linarith

private lemma hasLetterFrequencies_of_factors_eq_standardWordOfDirective {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) :
    ∃ f : Fin d → ℝ, (∀ a : Fin d, 0 < f a) ∧
      ∀ w : ℕ → Fin d,
        InfiniteWord.oneSidedWordFactors w =
          InfiniteWord.oneSidedWordFactors (standardWordOfDirective s) →
        HasLetterFrequencies w f := by
  obtain ⟨f, hf_pos, huni⟩ := exists_uniform_factor_freq_of_isArDirectiveSeq hd hs
  refine ⟨f, hf_pos, fun w hfac ↦ hasLetterFrequencies_iff.mpr fun a ↦ ?_⟩
  rw [hasLetterFrequency_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := huni a hε
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hmem : List.infPrefix w n ∈
      InfiniteWord.oneSidedWordFactors (standardWordOfDirective s) :=
    hfac ▸ infPrefix_mem_oneSidedWordFactors w n
  have hlt := hN (List.infPrefix w n) hmem (by rw [List.length_infPrefix]; omega)
  rw [List.length_infPrefix] at hlt
  rwa [Real.dist_eq]

private lemma exists_directive_of_isEpisturmianArWord {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {w : ℕ → Fin d} (hw : IsEpisturmianArWord w) :
    ∃ s : ℕ → (Fin d → List (Fin d)), IsArDirectiveSeq s ∧
      InfiniteWord.oneSidedWordFactors w =
        InfiniteWord.oneSidedWordFactors (standardWordOfDirective s) := by
  obtain ⟨w₀, hw₀, hfac⟩ := isEpisturmianArWord_iff.mp hw
  obtain ⟨s, hs, hlim⟩ := isStandardEpisturmianWord_iff.mp hw₀
  exact ⟨s, hs, eq_standardWordOfDirective_of_tendstoFiniteWords hd hs (hlim ⟨0, by omega⟩) ▸ hfac⟩

/-- Every standard episturmian word on an alphabet of size `2 ≤ d` admits letter frequencies. -/
theorem IsStandardEpisturmianWord.admitsLetterFrequencies {d : ℕ} (hd : 2 ≤ d)
    {w₀ : ℕ → Fin d} (hw₀ : IsStandardEpisturmianWord w₀) :
    AdmitsLetterFrequencies w₀ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨s, hs, hfac⟩ := exists_directive_of_isEpisturmianArWord hd hw₀.isEpisturmianArWord
  obtain ⟨f, _, hf⟩ := hasLetterFrequencies_of_factors_eq_standardWordOfDirective hd hs
  exact admitsLetterFrequencies_iff.mpr ⟨f, hf w₀ hfac⟩

/-- Any right-infinite word sharing the finite-factor language of a standard episturmian word
(`2 ≤ d`) has the same letter frequency vector. -/
theorem letterFreqVec_eq_of_isStandardEpisturmianWord_of_oneSidedWordFactors_eq {d : ℕ}
    (hd : 2 ≤ d) {w w₀ : ℕ → Fin d} (hw₀ : IsStandardEpisturmianWord w₀)
    (hfac : InfiniteWord.oneSidedWordFactors w = InfiniteWord.oneSidedWordFactors w₀) :
    letterFreqVec w = letterFreqVec w₀ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨s, hs, hfac₀⟩ := exists_directive_of_isEpisturmianArWord hd hw₀.isEpisturmianArWord
  obtain ⟨f, _, hf⟩ := hasLetterFrequencies_of_factors_eq_standardWordOfDirective hd hs
  exact (hf w (hfac.trans hfac₀)).eq_letterFreqVec.symm.trans (hf w₀ hfac₀).eq_letterFreqVec

/-- Every episturmian Arnoux–Rauzy word on an alphabet of size `2 ≤ d` admits letter frequencies.
-/
theorem IsEpisturmianArWord.admitsLetterFrequencies {d : ℕ} (hd : 2 ≤ d)
    {w : ℕ → Fin d} (hw : IsEpisturmianArWord w) :
    AdmitsLetterFrequencies w := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨s, hs, hfac⟩ := exists_directive_of_isEpisturmianArWord hd hw
  obtain ⟨f, _, hf⟩ := hasLetterFrequencies_of_factors_eq_standardWordOfDirective hd hs
  exact admitsLetterFrequencies_iff.mpr ⟨f, hf w hfac⟩

/-- Every ternary Arnoux–Rauzy word admits letter frequencies. -/
theorem IsArnouxRauzyWord.admitsLetterFrequencies {w : ℕ → Fin 3} (hw : IsArnouxRauzyWord w) :
    AdmitsLetterFrequencies w := by
  obtain ⟨w₀, hw₀, hfac⟩ := isArnouxRauzyWord_iff.mp hw
  exact (isEpisturmianArWord_iff.mpr ⟨w₀, isStandardArnouxRauzyWord_iff.mp hw₀, hfac⟩)
    |>.admitsLetterFrequencies (by decide)

/-- Uniform convergence of empirical letter proportions over all finite factors of an episturmian
Arnoux–Rauzy word (`2 ≤ d`) as the factor length grows. -/
theorem IsEpisturmianArWord.tendsto_uniform_factor_count_div {d : ℕ} (hd : 2 ≤ d)
    {w : ℕ → Fin d} (hw : IsEpisturmianArWord w) (a : Fin d) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ u ∈ InfiniteWord.oneSidedWordFactors w,
      N ≤ u.length → |((u.count a : ℝ) / (u.length : ℝ)) - letterFreqVec w a| < ε := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨s, hs, hfac⟩ := exists_directive_of_isEpisturmianArWord hd hw
  obtain ⟨f, _, huni⟩ := exists_uniform_factor_freq_of_isArDirectiveSeq hd hs
  obtain ⟨N, hN⟩ := huni a hε
  have hfw : f = letterFreqVec w := by
    refine HasLetterFrequencies.eq_letterFreqVec (hasLetterFrequencies_iff.mpr fun b ↦ ?_)
    rw [hasLetterFrequency_iff, Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨M, hM⟩ := huni b hδ
    refine ⟨max M 1, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hlt := hM (List.infPrefix w n) (hfac ▸ infPrefix_mem_oneSidedWordFactors w n)
      (by rw [List.length_infPrefix]; omega)
    rwa [List.length_infPrefix] at hlt
  exact ⟨N, fun u hu hNu ↦ hfw ▸ hN u (hfac ▸ hu) hNu⟩

/-- Every letter frequency of an episturmian Arnoux–Rauzy word (`2 ≤ d`) is strictly positive. -/
theorem IsEpisturmianArWord.letterFreqVec_pos {d : ℕ} (hd : 2 ≤ d)
    {w : ℕ → Fin d} (hw : IsEpisturmianArWord w) (a : Fin d) :
    0 < letterFreqVec w a := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨s, hs, hfac⟩ := exists_directive_of_isEpisturmianArWord hd hw
  obtain ⟨f, hf_pos, hf⟩ := hasLetterFrequencies_of_factors_eq_standardWordOfDirective hd hs
  exact (hf w hfac).eq_letterFreqVec ▸ hf_pos a

/-- Every letter frequency of a ternary Arnoux–Rauzy word is strictly positive. -/
theorem IsArnouxRauzyWord.letterFreqVec_pos {w : ℕ → Fin 3} (hw : IsArnouxRauzyWord w)
    (a : Fin 3) : 0 < letterFreqVec w a := by
  obtain ⟨w₀, hw₀, hfac⟩ := isArnouxRauzyWord_iff.mp hw
  exact (isEpisturmianArWord_iff.mpr ⟨w₀, isStandardArnouxRauzyWord_iff.mp hw₀, hfac⟩)
    |>.letterFreqVec_pos (by decide) a

/-- The entries of the letter frequency vector of an episturmian Arnoux–Rauzy word (`2 ≤ d`) sum to
`1`. -/
theorem IsEpisturmianArWord.sum_letterFreqVec_eq_one {d : ℕ} (hd : 2 ≤ d)
    {w : ℕ → Fin d} (hw : IsEpisturmianArWord w) :
    ∑ a : Fin d, letterFreqVec w a = 1 :=
  (hw.admitsLetterFrequencies hd).hasLetterFrequencies_letterFreqVec.sum_eq_one

/-- The entries of the letter frequency vector of a ternary Arnoux–Rauzy word sum to `1`. -/
theorem IsArnouxRauzyWord.sum_letterFreqVec_eq_one {w : ℕ → Fin 3} (hw : IsArnouxRauzyWord w) :
    ∑ a : Fin 3, letterFreqVec w a = 1 :=
  hw.admitsLetterFrequencies.hasLetterFrequencies_letterFreqVec.sum_eq_one

end LetterFrequencyExistence

/-! ### 2. Discrepancy Function -/

section Discrepancy

/-- The prefix discrepancy function `n ↦ max_{a} |count_a(p_n(w)) - n * f_w(a)|` of a
right-infinite word `w : ℕ → α` over a finite nonempty alphabet `α`. -/
noncomputable def discrepancy {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (w : ℕ → α) (n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a ↦
    |((List.infPrefix w n).count a : ℝ) - (n : ℝ) * letterFreqVec w a|

theorem discrepancy_def {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (w : ℕ → α) (n : ℕ) :
    discrepancy w n = Finset.univ.sup' Finset.univ_nonempty fun a ↦
      |((List.infPrefix w n).count a : ℝ) - (n : ℝ) * letterFreqVec w a| := rfl

@[simp, grind =]
theorem discrepancy_zero {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] (w : ℕ → α) :
    discrepancy w 0 = 0 := by
  simp [discrepancy_def]

/-- The prefix discrepancy function is always nonnegative. -/
theorem discrepancy_nonneg {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (w : ℕ → α) (n : ℕ) : 0 ≤ discrepancy w n := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  exact (abs_nonneg _).trans (Finset.le_sup'
    (fun a : α ↦ |((List.infPrefix w n).count a : ℝ) - (n : ℝ) * letterFreqVec w a|)
    (Finset.mem_univ a₀))

/-- Every single-letter prefix count deviation is bounded by `discrepancy w n`. -/
theorem abs_count_sub_le_discrepancy {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (w : ℕ → α) (n : ℕ) (a : α) :
    |((List.infPrefix w n).count a : ℝ) - (n : ℝ) * letterFreqVec w a| ≤ discrepancy w n :=
  Finset.le_sup'
    (fun b : α ↦ |((List.infPrefix w n).count b : ℝ) - (n : ℝ) * letterFreqVec w b|)
    (Finset.mem_univ a)

/-- Universal property of `discrepancy w n`: it is bounded above by `C` iff every letter's prefix
count deviation is bounded above by `C`. -/
theorem discrepancy_le_iff {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {w : ℕ → α} {n : ℕ} {C : ℝ} :
    discrepancy w n ≤ C ↔
      ∀ a : α, |((List.infPrefix w n).count a : ℝ) - (n : ℝ) * letterFreqVec w a| ≤ C := by
  rw [discrepancy_def, Finset.sup'_le_iff]
  exact ⟨fun h a ↦ h a (Finset.mem_univ a), fun h a _ ↦ h a⟩

end Discrepancy

/-! ### 3. Arnoux–Rauzy Continued Fraction Map and Frequency Cocycle -/

section ContinuedFractionAndCocycle

/-- The multidimensional subtractive Arnoux–Rauzy continued fraction map `F_{AR}` on `Fin d → ℝ`,
subtracting `∑_{j ≠ i} x_j` from a coordinate `x_i` dominating the sum of all other coordinates,
and acting as the identity if no such coordinate exists. -/
noncomputable def arnouxRauzyCFMap {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := by
  classical
  exact if h : ∃ i : Fin d, (∑ j ∈ Finset.univ.erase i, x j) ≤ x i
    then Function.update x (Classical.choose h)
      (x (Classical.choose h) - ∑ j ∈ Finset.univ.erase (Classical.choose h), x j)
    else x

theorem arnouxRauzyCFMap_def {d : ℕ} (x : Fin d → ℝ) :
    arnouxRauzyCFMap x = by
      classical
      exact if h : ∃ i : Fin d, (∑ j ∈ Finset.univ.erase i, x j) ≤ x i
        then Function.update x (Classical.choose h)
          (x (Classical.choose h) - ∑ j ∈ Finset.univ.erase (Classical.choose h), x j)
        else x := rfl

/-- When no coordinate dominates the sum of the remaining coordinates, `arnouxRauzyCFMap` fixes `x`.
-/
theorem arnouxRauzyCFMap_of_not_exists {d : ℕ} {x : Fin d → ℝ}
    (h : ¬ ∃ i : Fin d, (∑ j ∈ Finset.univ.erase i, x j) ≤ x i) :
    arnouxRauzyCFMap x = x := by
  classical
  rw [arnouxRauzyCFMap_def]
  simp only [h, ↓reduceDIte]

/-- Deterministic evaluation of `arnouxRauzyCFMap x` whenever `i` is the unique coordinate
dominating the sum of the remaining coordinates. -/
theorem arnouxRauzyCFMap_eq_update_of_unique {d : ℕ} {x : Fin d → ℝ} {i : Fin d}
    (hi : (∑ j ∈ Finset.univ.erase i, x j) ≤ x i)
    (huniq : ∀ k : Fin d, k ≠ i → x k < ∑ j ∈ Finset.univ.erase k, x j) :
    arnouxRauzyCFMap x = Function.update x i (x i - ∑ j ∈ Finset.univ.erase i, x j) := by
  classical
  have hex : ∃ k : Fin d, (∑ j ∈ Finset.univ.erase k, x j) ≤ x k := ⟨i, hi⟩
  rw [arnouxRauzyCFMap_def]
  simp only [hex, ↓reduceDIte]
  have hchoose : Classical.choose hex = i := by
    by_contra hne
    exact not_lt_of_ge (Classical.choose_spec hex) (huniq _ hne)
  rw [hchoose]

/-- Subtracting `∑_{j ≠ i} x j` from `x i` coincides with right-multiplying the row vector `x` by
the real cast of `arIncidenceInv i`. -/
theorem update_sub_sum_erase_eq_vecMul_arIncidenceInv {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    Function.update x i (x i - ∑ j ∈ Finset.univ.erase i, x j) =
      Matrix.vecMul x ((arIncidenceInv i).map Int.cast) := by
  ext c
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, arIncidenceInv_apply]
  by_cases hci : c = i
  · subst hci
    rw [Function.update_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    simp only [↓reduceIte, Int.cast_one, mul_one]
    have hsum : (∑ r ∈ Finset.univ.erase c,
        x r * ↑(if r = c then (1 : ℤ) else -1)) = - ∑ r ∈ Finset.univ.erase c, x r := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrc : r ≠ c := Finset.ne_of_mem_erase hr
      simp only [hrc, ↓reduceIte, Int.cast_neg, Int.cast_one, mul_neg_one]
    rw [hsum, sub_eq_add_neg]
  · rw [Function.update_of_ne hci, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    simp only [↓reduceIte, Int.cast_one, mul_one]
    have hsum : (∑ r ∈ Finset.univ.erase c,
        x r * ↑(if r = c then (1 : ℤ) else if c = i then -1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrc : r ≠ c := Finset.ne_of_mem_erase hr
      simp only [hrc, hci, ↓reduceIte, Int.cast_zero, mul_zero]
    rw [hsum, add_zero]

private lemma eq_of_sum_erase_le_of_sum_erase_lt {d : ℕ} {x : Fin d → ℝ}
    (hx : ∀ j : Fin d, 0 ≤ x j) {i k : Fin d}
    (hi : (∑ j ∈ Finset.univ.erase i, x j) ≤ x i)
    (hk : (∑ j ∈ Finset.univ.erase k, x j) < x k) : i = k := by
  by_contra hne
  have hxi : x i ≤ ∑ j ∈ Finset.univ.erase k, x j :=
    Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
  have hxk : x k ≤ ∑ j ∈ Finset.univ.erase i, x j :=
    Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ k⟩)
  linarith

/-- On the nonnegative orthant, strict dominance `(∑_{j ≠ i} x j) < x i` uniquely selects branch `i`
in `arnouxRauzyCFMap`. -/
theorem arnouxRauzyCFMap_eq_update_of_sum_erase_lt {d : ℕ} {x : Fin d → ℝ}
    (hx : ∀ j : Fin d, 0 ≤ x j) {i : Fin d}
    (hi : (∑ j ∈ Finset.univ.erase i, x j) < x i) :
    arnouxRauzyCFMap x = Function.update x i (x i - ∑ j ∈ Finset.univ.erase i, x j) :=
  arnouxRauzyCFMap_eq_update_of_unique hi.le fun k hki ↦ by
    by_contra hge
    exact hki (eq_of_sum_erase_le_of_sum_erase_lt hx (not_lt.mp hge) hi)

/-- Matrix form of `arnouxRauzyCFMap` on the nonnegative orthant when `(∑_{j ≠ i} x j) < x i`. -/
theorem arnouxRauzyCFMap_eq_vecMul_of_sum_erase_lt {d : ℕ} {x : Fin d → ℝ}
    (hx : ∀ j : Fin d, 0 ≤ x j) {i : Fin d}
    (hi : (∑ j ∈ Finset.univ.erase i, x j) < x i) :
    arnouxRauzyCFMap x = Matrix.vecMul x ((arIncidenceInv i).map Int.cast) :=
  (arnouxRauzyCFMap_eq_update_of_sum_erase_lt hx hi).trans
    (update_sub_sum_erase_eq_vecMul_arIncidenceInv x i)

/-- For `3 ≤ d` and strictly positive coordinates `0 < x j`, weak dominance `(∑_{j ≠ i} x j) ≤ x i`
already uniquely selects branch `i` and evaluates to `vecMul x M_{σ_i}⁻¹`. -/
theorem arnouxRauzyCFMap_eq_vecMul_of_pos {d : ℕ} (hd : 3 ≤ d) {x : Fin d → ℝ}
    (hx : ∀ j : Fin d, 0 < x j) {i : Fin d}
    (hi : (∑ j ∈ Finset.univ.erase i, x j) ≤ x i) :
    arnouxRauzyCFMap x = Matrix.vecMul x ((arIncidenceInv i).map Int.cast) := by
  refine (arnouxRauzyCFMap_eq_update_of_unique hi fun k hki ↦ ?_).trans
    (update_sub_sum_erase_eq_vecMul_arIncidenceInv x i)
  have hcard : 0 < ((Finset.univ.erase i).erase k).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard
  have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
  have hsum_er := Finset.add_sum_erase (Finset.univ.erase i) x hk_mem
  have hm_le : x m ≤ ∑ j ∈ (Finset.univ.erase i).erase k, x j :=
    Finset.single_le_sum (fun j _ ↦ (hx j).le) hm
  have hxi : x i ≤ ∑ j ∈ Finset.univ.erase k, x j :=
    Finset.single_le_sum (fun j _ ↦ (hx j).le)
      (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩)
  linarith [hx m]

private lemma sum_erase_fin3_zero (x : Fin 3 → ℝ) :
    (∑ j ∈ Finset.univ.erase (0 : Fin 3), x j) = x 1 + x 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv]; simp

private lemma sum_erase_fin3_one (x : Fin 3 → ℝ) :
    (∑ j ∈ Finset.univ.erase (1 : Fin 3), x j) = x 0 + x 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv]; simp; ring

private lemma sum_erase_fin3_two (x : Fin 3 → ℝ) :
    (∑ j ∈ Finset.univ.erase (2 : Fin 3), x j) = x 0 + x 1 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv]; simp; ring

/-- Explicit evaluation of the first branch `x 0 ≥ x 1 + x 2` of `arnouxRauzyCFMap` on
`Fin 3 → ℝ` with strictly positive entries. -/
theorem arnouxRauzyCFMap_fin3_zero {x : Fin 3 → ℝ} (hx : ∀ j : Fin 3, 0 < x j)
    (h0 : x 1 + x 2 ≤ x 0) :
    arnouxRauzyCFMap x = ![x 0 - x 1 - x 2, x 1, x 2] := by
  rw [arnouxRauzyCFMap_eq_vecMul_of_pos (by decide) hx (i := 0) (by rwa [sum_erase_fin3_zero]),
    ← update_sub_sum_erase_eq_vecMul_arIncidenceInv, sum_erase_fin3_zero]
  ext j; fin_cases j <;> simp [sub_sub]

/-- Explicit evaluation of the second branch `x 1 ≥ x 0 + x 2` of `arnouxRauzyCFMap` on
`Fin 3 → ℝ` with strictly positive entries. -/
theorem arnouxRauzyCFMap_fin3_one {x : Fin 3 → ℝ} (hx : ∀ j : Fin 3, 0 < x j)
    (h1 : x 0 + x 2 ≤ x 1) :
    arnouxRauzyCFMap x = ![x 0, x 1 - x 0 - x 2, x 2] := by
  rw [arnouxRauzyCFMap_eq_vecMul_of_pos (by decide) hx (i := 1) (by rwa [sum_erase_fin3_one]),
    ← update_sub_sum_erase_eq_vecMul_arIncidenceInv, sum_erase_fin3_one]
  ext j; fin_cases j <;> simp [sub_sub]

/-- Explicit evaluation of the third branch `x 2 ≥ x 0 + x 1` of `arnouxRauzyCFMap` on
`Fin 3 → ℝ` with strictly positive entries. -/
theorem arnouxRauzyCFMap_fin3_two {x : Fin 3 → ℝ} (hx : ∀ j : Fin 3, 0 < x j)
    (h2 : x 0 + x 1 ≤ x 2) :
    arnouxRauzyCFMap x = ![x 0, x 1, x 2 - x 0 - x 1] := by
  rw [arnouxRauzyCFMap_eq_vecMul_of_pos (by decide) hx (i := 2) (by rwa [sum_erase_fin3_two]),
    ← update_sub_sum_erase_eq_vecMul_arIncidenceInv, sum_erase_fin3_two]
  ext j; fin_cases j <;> simp [sub_sub]

private lemma tendsto_finset_sum_real {ι : Type*} (t : Finset ι) {g : ι → ℕ → ℝ} {c : ι → ℝ}
    (hg : ∀ i ∈ t, Filter.Tendsto (g i) Filter.atTop (nhds (c i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ t, g i n) Filter.atTop (nhds (∑ i ∈ t, c i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a u hau ih =>
    simp only [Finset.sum_insert hau]
    exact (hg a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma count_arSub {d : ℕ} (i b a : Fin d) :
    (arSub i b).count a = if a = i then 1 else if b = a then 1 else 0 := by
  by_cases hbi : b = i
  · subst hbi; rw [arSub_same]
    by_cases hai : a = b
    · subst hai; simp
    · simp [hai, Ne.symm hai]
  · rw [arSub_of_ne hbi]
    by_cases hai : a = i
    · subst hai; simp [Ne.symm hbi]
    · by_cases hba : b = a
      · subst hba; simp [hai, Ne.symm hai]
      · simp [hai, Ne.symm hai, hba]

private lemma isArDirectiveSeq_add_left {d : ℕ} {s : ℕ → (Fin d → List (Fin d))}
    (hs : IsArDirectiveSeq s) (m : ℕ) : IsArDirectiveSeq (fun k ↦ s (m + k)) := by
  induction m with
  | zero => simpa using hs
  | succ m ih =>
    have heq : (fun n ↦ s (m + (n + 1))) = (fun k ↦ s (m + 1 + k)) :=
      funext fun k ↦ congrArg s (by omega)
    exact heq ▸ ih.shift

private lemma vecMul_incidenceMatrix_arSub_real {d : ℕ} (y : Fin d → ℝ) (i a : Fin d) :
    (Matrix.vecMul y ((incidenceMatrix (arSub i)).map Int.cast)) a =
      if a = i then ∑ b : Fin d, y b else y a := by
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, incidenceMatrix_apply, abelianize_apply,
    count_arSub]
  by_cases hai : a = i
  · simp only [hai, ↓reduceIte, Nat.cast_one, Int.cast_one, mul_one]
  · simp only [hai, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    simp only [↓reduceIte, Nat.cast_one, Int.cast_one, mul_one]
    have h0 : ∑ x ∈ Finset.univ.erase a,
        y x * (↑(↑(if x = a then (1 : ℕ) else 0) : ℤ) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      simp only [Finset.ne_of_mem_erase hx, ↓reduceIte, Nat.cast_zero, Int.cast_zero, mul_zero]
    rw [h0, add_zero]

section Cocycle

variable {d : ℕ} [NeZero d]

/-- One-step frequency cocycle along an Arnoux–Rauzy directive sequence (`2 ≤ d`): the letter
frequency vector of `standardWordOfDirective s` is a strictly positive scalar multiple of
`vecMul f₁ M_{s 0}` where `f₁` is the letter frequency vector of the shifted standard word. -/
theorem exists_pos_smul_letterFreqVec_standardWordOfDirective_shift
    (hd : 2 ≤ d) {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) :
    ∃ c : ℝ, 0 < c ∧
      letterFreqVec (standardWordOfDirective s) =
        c • Matrix.vecMul (letterFreqVec (standardWordOfDirective (fun k ↦ s (k + 1))))
          ((incidenceMatrix (s 0)).map Int.cast) := by
  set w₀ := standardWordOfDirective s
  set w₁ := standardWordOfDirective (fun k ↦ s (k + 1))
  set f₀ := letterFreqVec w₀
  set f₁ := letterFreqVec w₁
  have hw₀_epi := (isStandardEpisturmianWord_standardWordOfDirective hd hs).isEpisturmianArWord
  have hw₁_epi :=
    (isStandardEpisturmianWord_standardWordOfDirective hd hs.shift).isEpisturmianArWord
  have hf₀ : HasLetterFrequencies w₀ f₀ :=
    (hw₀_epi.admitsLetterFrequencies hd).hasLetterFrequencies_letterFreqVec
  have hf₁ : HasLetterFrequencies w₁ f₁ :=
    (hw₁_epi.admitsLetterFrequencies hd).hasLetterFrequencies_letterFreqVec
  have hf₁_pos : ∀ b : Fin d, 0 < f₁ b := hw₁_epi.letterFreqVec_pos hd
  have hf₁_sum : ∑ b : Fin d, f₁ b = 1 := hw₁_epi.sum_letterFreqVec_eq_one hd
  obtain ⟨i, hi_eq⟩ := mem_arSet_iff.mp ((isArDirectiveSeq_iff.mp hs).1 0)
  have hs0 : s 0 = arSub i := hi_eq.symm
  have hs0_ne : ∀ b : Fin d, s 0 b ≠ [] := by rw [hs0]; exact arSub_ne_nil i
  set g : Fin d → ℝ := Matrix.vecMul f₁ ((incidenceMatrix (s 0)).map Int.cast)
  have hS_pos : 0 < ∑ a : Fin d, g a := by
    have hg_i : g i = 1 := by
      simp only [g, hs0, vecMul_incidenceMatrix_arSub_real, ↓reduceIte, hf₁_sum]
    have hg_nonneg : ∀ a : Fin d, 0 ≤ g a := by
      intro a; simp only [g, hs0, vecMul_incidenceMatrix_arSub_real]
      split_ifs; · rw [hf₁_sum]; norm_num
      · exact (hf₁_pos a).le
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hg_i]
    linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ.erase i) ↦ hg_nonneg a]
  set N : ℕ → ℕ := fun k ↦ (evalSub (s 0) (List.infPrefix w₁ k)).length
  have hN_atTop : Filter.Tendsto N Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ by
      have h := length_le_length_evalSub_of_ne_nil hs0_ne (List.infPrefix w₁ k)
      rw [List.length_infPrefix] at h; exact h) Filter.tendsto_id
  have hcnt_tendsto : ∀ a : Fin d,
      Filter.Tendsto (fun k : ℕ ↦ ((evalSub (s 0) (List.infPrefix w₁ k)).count a : ℝ) / (k : ℝ))
        Filter.atTop (nhds (g a)) := by
    intro a
    have hsum_t := tendsto_finset_sum_real Finset.univ fun b _ ↦
      (hasLetterFrequency_iff.mp (hasLetterFrequencies_iff.mp hf₁ b)).mul_const
        (incidenceMatrix (s 0) b a : ℝ)
    refine hsum_t.congr' ((Filter.eventually_ge_atTop 1).mono fun k _ ↦ ?_)
    dsimp only
    have hab_r : (((evalSub (s 0) (List.infPrefix w₁ k)).count a : ℤ) : ℝ) =
        ((∑ b : Fin d, abelianize (List.infPrefix w₁ k) b * incidenceMatrix (s 0) b a : ℤ) : ℝ) :=
      congrArg Int.cast (congrFun (abelianize_evalSub (s 0) (List.infPrefix w₁ k)) a)
    simp only [abelianize_apply, Int.cast_natCast, Int.cast_sum, Int.cast_mul] at hab_r
    rw [hab_r, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hlen_tendsto : Filter.Tendsto (fun k : ℕ ↦ (N k : ℝ) / (k : ℝ))
      Filter.atTop (nhds (∑ a : Fin d, g a)) := by
    refine (tendsto_finset_sum_real Finset.univ fun a _ ↦ hcnt_tendsto a).congr'
      ((Filter.eventually_ge_atTop 1).mono fun k _ ↦ ?_)
    dsimp only [N]; rw [← Finset.sum_div]; congr 1
    have hab_r := congrArg (Int.cast : ℤ → ℝ)
      (sum_abelianize_eq_length (evalSub (s 0) (List.infPrefix w₁ k)))
    simpa only [abelianize_apply, Int.cast_sum, Int.cast_natCast] using hab_r
  refine ⟨1 / ∑ a : Fin d, g a, one_div_pos.mpr hS_pos, ?_⟩
  ext a
  have hdiv_t := (hcnt_tendsto a).div hlen_tendsto hS_pos.ne'
  have hsub_t := (hasLetterFrequency_iff.mp (hasLetterFrequencies_iff.mp hf₀ a)).comp hN_atTop
  have heq_ev : (fun k : ℕ ↦ ((List.infPrefix w₀ (N k)).count a : ℝ) / (N k : ℝ)) =ᶠ[Filter.atTop]
      (fun k : ℕ ↦ (((evalSub (s 0) (List.infPrefix w₁ k)).count a : ℝ) / (k : ℝ)) /
        ((N k : ℝ) / (k : ℝ))) := by
    refine (Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_
    dsimp only [w₀, N]
    rw [standardWordOfDirective_eq_evalSubInf_shift hd hs,
      infPrefix_evalSubInf_length_evalSub hs0_ne w₁ k,
      div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega))]
  have hf₀_eq : f₀ a = g a / ∑ b : Fin d, g b :=
    tendsto_nhds_unique hsub_t (hdiv_t.congr' heq_ev.symm)
  simp only [Pi.smul_apply, smul_eq_mul, one_div]
  change f₀ a = (∑ b : Fin d, g b)⁻¹ * g a
  rw [hf₀_eq, div_eq_inv_mul]

/-- If `s 0 = arSub i` for an Arnoux–Rauzy directive sequence `s` (`2 ≤ d`), then the `i`-th
entry of `letterFreqVec (standardWordOfDirective s)` strictly exceeds the sum of the remaining
entries. -/
theorem sum_erase_letterFreqVec_lt_of_eq_arSub (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) {i : Fin d}
    (hs0 : s 0 = arSub i) :
    (∑ j ∈ Finset.univ.erase i, letterFreqVec (standardWordOfDirective s) j) <
      letterFreqVec (standardWordOfDirective s) i := by
  obtain ⟨c, hc_pos, hc_eq⟩ := exists_pos_smul_letterFreqVec_standardWordOfDirective_shift hd hs
  set f₁ := letterFreqVec (standardWordOfDirective (fun k ↦ s (k + 1)))
  have hf₁_pos : 0 < f₁ i :=
    (isStandardEpisturmianWord_standardWordOfDirective hd hs.shift).isEpisturmianArWord
      |>.letterFreqVec_pos hd i
  rw [hc_eq, hs0]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hi_val : (Matrix.vecMul f₁ ((incidenceMatrix (arSub i)).map Int.cast)) i =
      f₁ i + ∑ j ∈ Finset.univ.erase i, f₁ j := by
    simp only [vecMul_incidenceMatrix_arSub_real, ↓reduceIte]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hj_sum : (∑ j ∈ Finset.univ.erase i,
      c * (Matrix.vecMul f₁ ((incidenceMatrix (arSub i)).map Int.cast)) j) =
        c * ∑ j ∈ Finset.univ.erase i, f₁ j := by
    rw [← Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [vecMul_incidenceMatrix_arSub_real, Finset.ne_of_mem_erase hj, ↓reduceIte]
  rw [hi_val, hj_sum, mul_add]
  linarith [mul_pos hc_pos hf₁_pos]

/-- Iterating `arnouxRauzyCFMap` `m` times on `letterFreqVec (standardWordOfDirective s)` yields a
strictly positive scalar multiple of the letter frequency vector of the `m`-shifted standard word.
-/
theorem exists_pos_arnouxRauzyCFMap_iterate_letterFreqVec (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      (arnouxRauzyCFMap^[m] (letterFreqVec (standardWordOfDirective s))) =
        c • letterFreqVec (standardWordOfDirective (fun k ↦ s (m + k))) := by
  induction m with
  | zero => exact ⟨1, zero_lt_one, by simp⟩
  | succ m ih =>
    obtain ⟨cm, hcm_pos, hcm_eq⟩ := ih
    set sm : ℕ → (Fin d → List (Fin d)) := fun k ↦ s (m + k)
    have hsm : IsArDirectiveSeq sm := isArDirectiveSeq_add_left hs m
    obtain ⟨i, hi⟩ := mem_arSet_iff.mp ((isArDirectiveSeq_iff.mp hs).1 m)
    have hsm0 : sm 0 = arSub i := by simpa [sm] using hi.symm
    obtain ⟨cstep, hcstep_pos, hcstep_eq⟩ :=
      exists_pos_smul_letterFreqVec_standardWordOfDirective_shift hd hsm
    have hlt_sm := sum_erase_letterFreqVec_lt_of_eq_arSub hd hsm hsm0
    set fm := letterFreqVec (standardWordOfDirective sm)
    have hfm_nonneg : ∀ j : Fin d, 0 ≤ (cm • fm) j := fun j ↦
      mul_nonneg hcm_pos.le
        ((isStandardEpisturmianWord_standardWordOfDirective hd hsm).isEpisturmianArWord
          |>.letterFreqVec_pos hd j).le
    have hlt_cm : (∑ j ∈ Finset.univ.erase i, (cm • fm) j) < (cm • fm) i := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_lt_mul_of_pos_left hlt_sm hcm_pos
    rw [Function.iterate_succ_apply', hcm_eq]
    change ∃ c, 0 < c ∧ arnouxRauzyCFMap (cm • fm) = _
    rw [arnouxRauzyCFMap_eq_vecMul_of_sum_erase_lt hfm_nonneg hlt_cm]
    have hsm_shift : (fun k ↦ sm (k + 1)) = (fun k ↦ s (m + 1 + k)) :=
      funext fun k ↦ congrArg s (by omega)
    have hfm_eq : fm = cstep • Matrix.vecMul
        (letterFreqVec (standardWordOfDirective (fun k ↦ s (m + 1 + k))))
        ((incidenceMatrix (arSub i)).map Int.cast) := by
      simpa only [fm, hsm0, hsm_shift] using hcstep_eq
    have hinv : ((incidenceMatrix (arSub i)).map (Int.cast : ℤ → ℝ)) *
        ((arIncidenceInv i).map (Int.cast : ℤ → ℝ)) = 1 := by
      ext r c
      have hrc := congrArg (Int.cast : ℤ → ℝ)
        (congrFun (congrFun (incidenceMatrix_arSub_mul_inv i) r) c)
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, Int.cast_sum,
        Int.cast_mul] at hrc ⊢
      rw [hrc]
      split_ifs <;> simp
    refine ⟨cm * cstep, mul_pos hcm_pos hcstep_pos, ?_⟩
    rw [hfm_eq, smul_smul, Matrix.smul_vecMul, Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]

/-- Every coordinate of `arnouxRauzyCFMap^[n] (letterFreqVec (standardWordOfDirective s))` remains
strictly positive for all `n : ℕ`. -/
theorem arnouxRauzyCFMap_iterate_letterFreqVec_pos (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) (n : ℕ) (j : Fin d) :
    0 < (arnouxRauzyCFMap^[n] (letterFreqVec (standardWordOfDirective s))) j := by
  obtain ⟨c, hc_pos, hc_eq⟩ := exists_pos_arnouxRauzyCFMap_iterate_letterFreqVec hd hs n
  rw [hc_eq]
  exact mul_pos hc_pos
    ((isStandardEpisturmianWord_standardWordOfDirective hd
      (isArDirectiveSeq_add_left hs n)).isEpisturmianArWord.letterFreqVec_pos hd j)

/-- Along an Arnoux–Rauzy directive sequence `s` (`2 ≤ d`), `s n = arSub i` iff the `i`-th entry
of `F_{AR}^n(f_0)` strictly exceeds the sum of the remaining entries. -/
theorem eq_arSub_iff_sum_erase_lt_arnouxRauzyCFMap_iterate (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) (n : ℕ) (i : Fin d) :
    s n = arSub i ↔
      (∑ j ∈ Finset.univ.erase i,
        (arnouxRauzyCFMap^[n] (letterFreqVec (standardWordOfDirective s))) j) <
        (arnouxRauzyCFMap^[n] (letterFreqVec (standardWordOfDirective s))) i := by
  have hfwd : ∀ k : Fin d, s n = arSub k →
      (∑ j ∈ Finset.univ.erase k,
        (arnouxRauzyCFMap^[n] (letterFreqVec (standardWordOfDirective s))) j) <
        (arnouxRauzyCFMap^[n] (letterFreqVec (standardWordOfDirective s))) k := by
    intro k hk
    obtain ⟨c, hc_pos, hc_eq⟩ := exists_pos_arnouxRauzyCFMap_iterate_letterFreqVec hd hs n
    have hlt := sum_erase_letterFreqVec_lt_of_eq_arSub hd (isArDirectiveSeq_add_left hs n)
      (i := k) (by simpa using hk)
    rw [hc_eq]; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_lt_mul_of_pos_left hlt hc_pos
  refine ⟨hfwd i, fun hlt ↦ ?_⟩
  obtain ⟨k, hk⟩ := mem_arSet_iff.mp ((isArDirectiveSeq_iff.mp hs).1 n)
  have hik := eq_of_sum_erase_le_of_sum_erase_lt
    (fun j ↦ (arnouxRauzyCFMap_iterate_letterFreqVec_pos hd hs n j).le) hlt.le (hfwd k hk.symm)
  rw [hik, hk]

/-- Along an Arnoux–Rauzy directive sequence `s` (`2 ≤ d`), `s n = arSub i` iff the `i`-th entry
of `F_{AR}^n(f_0)` is at least the sum of the remaining entries. -/
theorem eq_arSub_iff_sum_erase_le_arnouxRauzyCFMap_iterate (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) (n : ℕ) (i : Fin d) :
    s n = arSub i ↔
      (∑ j ∈ Finset.univ.erase i,
        (arnouxRauzyCFMap^[n] (letterFreqVec (standardWordOfDirective s))) j) ≤
        (arnouxRauzyCFMap^[n] (letterFreqVec (standardWordOfDirective s))) i := by
  refine ⟨fun h ↦ ((eq_arSub_iff_sum_erase_lt_arnouxRauzyCFMap_iterate hd hs n i).mp h).le,
    fun hle ↦ ?_⟩
  obtain ⟨k, hk⟩ := mem_arSet_iff.mp ((isArDirectiveSeq_iff.mp hs).1 n)
  have hlt_k := (eq_arSub_iff_sum_erase_lt_arnouxRauzyCFMap_iterate hd hs n k).mp hk.symm
  have hik := eq_of_sum_erase_le_of_sum_erase_lt
    (fun j ↦ (arnouxRauzyCFMap_iterate_letterFreqVec_pos hd hs n j).le) hle hlt_k
  rw [hik, hk]

end Cocycle

end ContinuedFractionAndCocycle

/-! ### 4. Rational Linear Independence of Letter Frequencies -/

section RationalIndependence

private lemma exists_int_relation_of_not_linearIndependent {d : ℕ} {f : Fin d → ℝ}
    (hdep : ¬ LinearIndependent ℚ f) :
    ∃ l₀ : Fin d → ℤ, l₀ ≠ 0 ∧ ∑ j : Fin d, f j * (l₀ j : ℝ) = 0 := by
  rw [linearIndependent_iff'] at hdep
  push Not at hdep
  obtain ⟨s, g₀, hsum₀, i₀, hi₀_mem, hi₀_ne⟩ := hdep
  classical
  let g : Fin d → ℚ := fun j ↦ if j ∈ s then g₀ j else 0
  have hg_sum : ∑ j : Fin d, g j • f j = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ s)]
    · rw [← hsum₀]; exact Finset.sum_congr rfl fun j hj ↦ by simp only [g, hj, ↓reduceIte]
    · intro j _ hj; simp only [g, hj, ↓reduceIte, zero_smul]
  have hg_ne : g i₀ ≠ 0 := by simp only [g, hi₀_mem, ↓reduceIte, ne_eq, hi₀_ne, not_false_eq_true]
  let D : ℕ := ∏ k : Fin d, (g k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ ↦ Rat.den_pos (g k)
  let l₀ : Fin d → ℤ := fun j ↦ (g j).num * ↑(∏ k ∈ Finset.univ.erase j, (g k).den)
  have hl₀_rat : ∀ j : Fin d, ((l₀ j : ℤ) : ℚ) = (D : ℚ) * g j := by
    intro j
    have hprod : ((g j).den : ℚ) * (∏ k ∈ Finset.univ.erase j, ((g k).den : ℚ)) = (D : ℚ) := by
      dsimp only [D]; rw [Nat.cast_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    calc
      ((l₀ j : ℤ) : ℚ) = ((g j).num : ℚ) * ∏ k ∈ Finset.univ.erase j, ((g k).den : ℚ) := by
        simp [l₀, Int.cast_mul, Int.cast_natCast]
      _ = g j * (((g j).den : ℚ) * ∏ k ∈ Finset.univ.erase j, ((g k).den : ℚ)) := by
        rw [← Rat.mul_den_eq_num]; ring
      _ = (D : ℚ) * g j := by rw [hprod, mul_comm]
  have hl₀_ne : l₀ ≠ 0 := fun h0 ↦ by
    have hval : ((l₀ i₀ : ℤ) : ℚ) = 0 := by simp [h0]
    rw [hl₀_rat i₀] at hval
    exact hg_ne ((mul_eq_zero.mp hval).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne'))
  refine ⟨l₀, hl₀_ne, ?_⟩
  have hl₀_real : ∀ j : Fin d, (l₀ j : ℝ) = (D : ℝ) * (g j : ℝ) := fun j ↦ by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using
      congrArg (Rat.cast : ℚ → ℝ) (hl₀_rat j)
  have hg_real : ∑ j : Fin d, (g j : ℝ) * f j = 0 := by simpa only [Rat.smul_def] using hg_sum
  calc
    ∑ j : Fin d, f j * (l₀ j : ℝ) = (D : ℝ) * ∑ j : Fin d, (g j : ℝ) * f j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hl₀_real j]; ring
    _ = 0 := by rw [hg_real, mul_zero]

private lemma mulVec_incidenceMatrix_arSub {d : ℕ} (r : Fin d) (v : Fin d → ℤ) (j : Fin d) :
    Matrix.mulVec (incidenceMatrix (arSub r)) v j = if j = r then v r else v j + v r := by
  simp only [Matrix.mulVec, dotProduct, incidenceMatrix_apply, abelianize_apply, count_arSub]
  by_cases hjr : j = r
  · subst hjr
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [↓reduceIte, Nat.cast_one, one_mul]
    have h0 : ∑ x ∈ Finset.univ.erase j,
        (↑(if x = j then (1 : ℕ) else if j = x then 1 else 0) : ℤ) * v x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxj : x ≠ j := Finset.ne_of_mem_erase hx
      simp only [hxj, Ne.symm hxj, ↓reduceIte, Nat.cast_zero, zero_mul]
    rw [h0, add_zero]
  · simp only [hjr, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hjr, Finset.mem_univ r⟩)]
    simp only [hjr, ↓reduceIte, Nat.cast_one, one_mul]
    have h0 : ∑ k ∈ (Finset.univ.erase j).erase r,
        (↑(if k = r then (1 : ℕ) else if j = k then 1 else 0) : ℤ) * v k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkr : k ≠ r := (Finset.mem_erase.mp hk).1
      have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      simp only [hkr, Ne.symm hkj, ↓reduceIte, Nat.cast_zero, zero_mul]
    rw [h0, add_zero]

private def intMaxEntry {d : ℕ} [Nonempty (Fin d)] (v : Fin d → ℤ) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty v

private def intMinEntry {d : ℕ} [Nonempty (Fin d)] (v : Fin d → ℤ) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty v

private def intSpread {d : ℕ} [Nonempty (Fin d)] (v : Fin d → ℤ) : ℤ :=
  intMaxEntry v - intMinEntry v

private lemma sign_change_of_pos_orthog {d : ℕ} [Nonempty (Fin d)] {x : Fin d → ℝ}
    (hx : ∀ j : Fin d, 0 < x j) {v : Fin d → ℤ} (hv : v ≠ 0)
    (horth : ∑ j : Fin d, x j * (v j : ℝ) = 0) :
    intMinEntry v < 0 ∧ 0 < intMaxEntry v := by
  have hex_ne : ∃ j₀ : Fin d, v j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex_ne
  constructor
  · by_contra hge
    have hall : ∀ j : Fin d, 0 ≤ v j := fun j ↦
      (not_lt.mp hge).trans (Finset.inf'_le _ (Finset.mem_univ j))
    have hpos : 0 < x j₀ * (v j₀ : ℝ) :=
      mul_pos (hx j₀) (by exact_mod_cast lt_of_le_of_ne (hall j₀) hj₀.symm)
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, x j * (v j : ℝ) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx j).le (by exact_mod_cast hall j)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at horth; linarith
  · by_contra hle
    have hall : ∀ j : Fin d, v j ≤ 0 := fun j ↦
      (Finset.le_sup' _ (Finset.mem_univ j)).trans (not_lt.mp hle)
    have hneg : x j₀ * (v j₀ : ℝ) < 0 :=
      mul_neg_of_pos_of_neg (hx j₀) (by exact_mod_cast lt_of_le_of_ne (hall j₀) hj₀)
    have hrest : ∑ j ∈ Finset.univ.erase j₀, x j * (v j : ℝ) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hx j).le (by exact_mod_cast hall j)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at horth; linarith

private lemma spread_step_le_and_rigid {d : ℕ} [Nonempty (Fin d)] (r : Fin d) {v : Fin d → ℤ}
    (hmin : intMinEntry v < 0) (hmax : 0 < intMaxEntry v) :
    let v' := Matrix.mulVec (incidenceMatrix (arSub r)) v
    intSpread v' ≤ intSpread v ∧
      ∀ (M : ℤ) (a b : Fin d), intSpread v ≤ M → v' a - v' b = M →
        a ≠ r ∧ b ≠ r ∧ v a - v b = M := by
  intro v'
  have hv_le : ∀ j : Fin d, v j ≤ intMaxEntry v := fun j ↦ Finset.le_sup' _ (Finset.mem_univ j)
  have hle_v : ∀ j : Fin d, intMinEntry v ≤ v j := fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
  have hpair_le : ∀ a b : Fin d, v' a - v' b ≤ intSpread v := fun a b ↦ by
    dsimp only [v', intSpread]
    rw [mulVec_incidenceMatrix_arSub, mulVec_incidenceMatrix_arSub]
    have := hv_le a; have := hle_v a; have := hv_le b; have := hle_v b
    split_ifs <;> omega
  refine ⟨?_, fun M a b hDM heq ↦ ?_⟩
  · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v'
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v'
    dsimp only [intSpread, intMaxEntry, intMinEntry]; rw [ha, hb]; exact hpair_le a b
  · dsimp only [v', intSpread] at heq hDM
    rw [mulVec_incidenceMatrix_arSub, mulVec_incidenceMatrix_arSub] at heq
    have := hv_le a; have := hle_v a; have := hv_le b; have := hle_v b
    by_cases har : a = r <;> by_cases hbr : b = r <;>
      simp only [har, hbr, ↓reduceIte] at heq
    · omega
    · omega
    · omega
    · exact ⟨har, hbr, by omega⟩

private lemma dual_orthog_step {d : ℕ} {x : Fin d → ℝ} {v : Fin d → ℤ} (r : Fin d)
    (horth : ∑ j : Fin d, x j * (v j : ℝ) = 0) :
    ∑ j : Fin d,
      Function.update x r (x r - ∑ k ∈ Finset.univ.erase r, x k) j *
        (↑(Matrix.mulVec (incidenceMatrix (arSub r)) v j) : ℝ) = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), Function.update_self,
    mulVec_incidenceMatrix_arSub]
  simp only [↓reduceIte]
  have hsum_er : (∑ j ∈ Finset.univ.erase r,
      Function.update x r (x r - ∑ k ∈ Finset.univ.erase r, x k) j *
        (↑(Matrix.mulVec (incidenceMatrix (arSub r)) v j) : ℝ)) =
      (∑ j ∈ Finset.univ.erase r, x j * (v j : ℝ)) +
        (∑ j ∈ Finset.univ.erase r, x j) * (v r : ℝ) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≠ r := Finset.ne_of_mem_erase hj
    rw [Function.update_of_ne hjr, mulVec_incidenceMatrix_arSub]
    simp only [hjr, ↓reduceIte, Int.cast_add]; ring
  rw [hsum_er]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at horth
  linarith

private def dualVecIter {d : ℕ} (s : ℕ → (Fin d → List (Fin d))) (l₀ : Fin d → ℤ) :
    ℕ → Fin d → ℤ
  | 0 => l₀
  | m + 1 => Matrix.mulVec (incidenceMatrix (s m)) (dualVecIter s l₀ m)

/-- For `2 ≤ d`, the letter frequency vector of any episturmian Arnoux–Rauzy word over `Fin d` has
`ℚ`-linearly independent entries. -/
theorem IsEpisturmianArWord.linearIndependent_letterFreqVec {d : ℕ} (hd : 2 ≤ d)
    {w : ℕ → Fin d} (hw : IsEpisturmianArWord w) :
    LinearIndependent ℚ (letterFreqVec w) := by
  have : NeZero d := ⟨by omega⟩
  have hne_fin : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨w₀, hw₀, hfac⟩ := isEpisturmianArWord_iff.mp hw
  rw [letterFreqVec_eq_of_isStandardEpisturmianWord_of_oneSidedWordFactors_eq hd hw₀ hfac]
  obtain ⟨s, hs, hlim⟩ := isStandardEpisturmianWord_iff.mp hw₀
  rw [eq_standardWordOfDirective_of_tendstoFiniteWords hd hs (hlim ⟨0, by omega⟩)]
  set f₀ := letterFreqVec (standardWordOfDirective s)
  by_contra hdep
  obtain ⟨l₀, hl₀_ne, hl₀_orth⟩ := exists_int_relation_of_not_linearIndependent hdep
  set l := dualVecIter s l₀
  have hl_succ : ∀ m : ℕ, l (m + 1) = Matrix.mulVec (incidenceMatrix (s m)) (l m) := fun _ ↦ rfl
  obtain ⟨hs_set, hs_inf⟩ := isArDirectiveSeq_iff.mp hs
  have hl_ne : ∀ m : ℕ, l m ≠ 0 := by
    intro m; induction m with
    | zero => exact hl₀_ne
    | succ m ih =>
      intro h0
      obtain ⟨r, hr⟩ := mem_arSet_iff.mp (hs_set m)
      have hr0 : l m r = 0 := by
        have h1 := congrFun h0 r
        rw [hl_succ, ← hr, mulVec_incidenceMatrix_arSub] at h1
        simpa only [↓reduceIte, Pi.zero_apply] using h1
      refine ih (funext fun j ↦ ?_)
      by_cases hjr : j = r
      · exact hjr ▸ hr0
      · have h1 := congrFun h0 j
        rw [hl_succ, ← hr, mulVec_incidenceMatrix_arSub] at h1
        simpa only [hjr, ↓reduceIte, hr0, add_zero, Pi.zero_apply] using h1
  have hl_orth : ∀ m : ℕ, ∑ j : Fin d, (arnouxRauzyCFMap^[m] f₀) j * (l m j : ℝ) = 0 := by
    intro m; induction m with
    | zero => exact hl₀_orth
    | succ m ih =>
      obtain ⟨r, hr⟩ := mem_arSet_iff.mp (hs_set m)
      have hlt_r := (eq_arSub_iff_sum_erase_lt_arnouxRauzyCFMap_iterate hd hs m r).mp hr.symm
      have hpos_m : ∀ j : Fin d, 0 ≤ (arnouxRauzyCFMap^[m] f₀) j :=
        fun j ↦ (arnouxRauzyCFMap_iterate_letterFreqVec_pos hd hs m j).le
      rw [Function.iterate_succ_apply',
        arnouxRauzyCFMap_eq_update_of_sum_erase_lt hpos_m hlt_r, hl_succ, ← hr]
      exact dual_orthog_step r ih
  have hl_signs : ∀ m : ℕ, intMinEntry (l m) < 0 ∧ 0 < intMaxEntry (l m) := fun m ↦
    sign_change_of_pos_orthog (arnouxRauzyCFMap_iterate_letterFreqVec_pos hd hs m)
      (hl_ne m) (hl_orth m)
  have hspread_pos : ∀ m : ℕ, 0 < intSpread (l m) := fun m ↦ by
    have := hl_signs m; dsimp only [intSpread]; omega
  have hspread_anti : Antitone (fun m ↦ intSpread (l m)) :=
    antitone_nat_of_succ_le fun m ↦ by
      obtain ⟨r, hr⟩ := mem_arSet_iff.mp (hs_set m)
      rw [hl_succ, ← hr]
      exact (spread_step_le_and_rigid r (hl_signs m).1 (hl_signs m).2).1
  have hex_strict_drop : ∀ m : ℕ, ∃ m' : ℕ, intSpread (l m') < intSpread (l m) := by
    intro m; classical
    let tj : Fin d → ℕ := fun j ↦ Classical.choose ((hs_inf j).exists_gt m)
    have htj_spec : ∀ j : Fin d, s (tj j) = arSub j ∧ m < tj j :=
      fun j ↦ Classical.choose_spec ((hs_inf j).exists_gt m)
    let m' : ℕ := Finset.univ.sup tj + 1
    have hm_le_m' : m ≤ m' :=
      (htj_spec ⟨0, by omega⟩).2.le.trans
        ((Finset.le_sup (Finset.mem_univ (⟨0, by omega⟩ : Fin d))).trans (Nat.le_succ _))
    refine ⟨m', lt_of_le_of_ne (hspread_anti hm_le_m') fun heq ↦ ?_⟩
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (l m')
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (l m')
    have hab_m' : l m' a - l m' b = intSpread (l m) := by
      rw [← heq]; dsimp only [intSpread, intMaxEntry, intMinEntry]; rw [ha, hb]
    have hback : ∀ k : ℕ, k ≤ m' - m →
        l (m' - k) a - l (m' - k) b = intSpread (l m) ∧
          ∀ t : ℕ, m' - k ≤ t → t < m' → s t ≠ arSub a := by
      intro k; induction k with
      | zero => exact fun _ ↦ ⟨by simpa using hab_m', fun _ ht1 ht2 ↦ by omega⟩
      | succ k ih =>
        intro hk
        obtain ⟨hdiff_prev, hno_prev⟩ := ih (Nat.le_of_succ_le hk)
        let t₀ : ℕ := m' - (k + 1)
        obtain ⟨r, hr⟩ := mem_arSet_iff.mp (hs_set t₀)
        have hstep_eq : Matrix.mulVec (incidenceMatrix (arSub r)) (l t₀) a -
            Matrix.mulVec (incidenceMatrix (arSub r)) (l t₀) b = intSpread (l m) := by
          rw [hr, ← hl_succ, show t₀ + 1 = m' - k by omega]; exact hdiff_prev
        obtain ⟨har, _, hdiff_t₀⟩ := (spread_step_le_and_rigid r (hl_signs t₀).1
          (hl_signs t₀).2).2 (intSpread (l m)) a b (hspread_anti (by omega)) hstep_eq
        refine ⟨hdiff_t₀, fun t ht1 ht2 ↦ ?_⟩
        by_cases hteq : t = t₀
        · subst hteq; rw [← hr]; exact fun h ↦ har (arSub_injective h).symm
        · exact hno_prev t (by omega) ht2
    have hall_ne := (hback (m' - m) le_rfl).2
    rw [Nat.sub_sub_self hm_le_m'] at hall_ne
    exact hall_ne (tj a) (htj_spec a).2.le
      (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))) (htj_spec a).1
  classical
  let natSpread : ℕ → ℕ := fun m ↦ (intSpread (l m)).toNat
  have hnat_lt : ∀ m : ℕ, natSpread (Classical.choose (hex_strict_drop m)) < natSpread m := by
    intro m
    have := Classical.choose_spec (hex_strict_drop m)
    have := hspread_pos (Classical.choose (hex_strict_drop m))
    have := hspread_pos m
    dsimp only [natSpread]; omega
  let seq : ℕ → ℕ := fun n ↦ Nat.rec 0 (fun _ acc ↦ Classical.choose (hex_strict_drop acc)) n
  have hseq_bound : ∀ n : ℕ, natSpread (seq n) + n ≤ natSpread (seq 0) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hstep : natSpread (Classical.choose (hex_strict_drop (seq n))) < natSpread (seq n) :=
        hnat_lt (seq n)
      change natSpread (Classical.choose (hex_strict_drop (seq n))) + (n + 1) ≤ natSpread (seq 0)
      omega
  have := hseq_bound (natSpread (seq 0) + 1)
  omega

/-- For `2 ≤ d`, the letter frequency vector of any standard episturmian word over `Fin d` has
`ℚ`-linearly independent entries. -/
theorem IsStandardEpisturmianWord.linearIndependent_letterFreqVec {d : ℕ} (hd : 2 ≤ d)
    {w₀ : ℕ → Fin d} (hw₀ : IsStandardEpisturmianWord w₀) :
    LinearIndependent ℚ (letterFreqVec w₀) :=
  hw₀.isEpisturmianArWord.linearIndependent_letterFreqVec hd

/-- The vector of letter frequencies of any ternary Arnoux–Rauzy word has `ℚ`-linearly independent
entries. -/
theorem letterFreqVec_linearIndependent_of_isArnouxRauzyWord {w : ℕ → Fin 3}
    (hw : IsArnouxRauzyWord w) :
    LinearIndependent ℚ (letterFreqVec w) := by
  obtain ⟨w₀, hw₀, hfac⟩ := isArnouxRauzyWord_iff.mp hw
  exact (isEpisturmianArWord_iff.mpr ⟨w₀, isStandardArnouxRauzyWord_iff.mp hw₀, hfac⟩)
    |>.linearIndependent_letterFreqVec (by decide)

/-- Non-vacuity witness: the cyclic ternary Arnoux–Rauzy word admits letter frequencies. -/
theorem admitsLetterFrequencies_cyclic :
    AdmitsLetterFrequencies (standardWordOfDirective (cyclicArDirective 3)) :=
  isArnouxRauzyWord_cyclic.admitsLetterFrequencies

/-- Non-vacuity witness: the letter frequency vector of the cyclic ternary Arnoux–Rauzy word has
`ℚ`-linearly independent entries. -/
theorem linearIndependent_letterFreqVec_cyclic :
    LinearIndependent ℚ (letterFreqVec (standardWordOfDirective (cyclicArDirective 3))) :=
  letterFreqVec_linearIndependent_of_isArnouxRauzyWord isArnouxRauzyWord_cyclic

end RationalIndependence

end Papers.arxiv_2102_02497
end

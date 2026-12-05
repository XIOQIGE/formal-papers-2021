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

public import Papers.arxiv_2102_02497.Synchronization

/-!
# Backward Desubstitution, Combinatorial Characterization, and Directive Uniqueness

This module establishes the backward desubstitution equivalence showing that every strict
episturmian word (`2 ≤ d`)—and more generally every infinite word of complexity `(d - 1) * n + 1`
with a unique right-special and a unique left-special factor of each length—is an Arnoux–Rauzy
episturmian word, together with the ternary Arnoux–Rauzy characterization (`d = 3`) and uniqueness
of the associated standard word `w₀` and directive sequence `s`, from Mélodie Andrieu, *"A Rauzy
fractal unbounded in all directions of the plane"*
(`arXiv:2102.02497v2`, `Arxiv_Rauzy_fractalv2.tex`,
under standard Lean axioms, Sections 1–3).

## Main declarations

- **Backward desubstitution and combinatorial characterizations (`2 ≤ d` and `d = 3`)**:
  - `isEpisturmianArWord_of_complexity_and_unique_special`: every word over `Fin d`
    (`2 ≤ d`) of complexity `(d - 1) * n + 1` admitting a unique right-special and a unique
    left-special factor of each length is an Arnoux–Rauzy episturmian word.
  - `IsStrictEpisturmianWord.isEpisturmianArWord`,
    `isStrictEpisturmianWord_iff_isEpisturmianArWord`,
    `isArnouxRauzyWord_iff_complexity_and_unique_special`.
- **Uniqueness of standard word and directive sequence (`2 ≤ d` and `d = 3`)**:
  - `eq_of_isArDirectiveSeq_of_oneSidedWordFactors_eq`,
    `eq_of_isStandardEpisturmianWord_of_oneSidedWordFactors_eq`,
    `existsUnique_standardEpisturmianWord_of_isEpisturmianArWord`,
    `existsUnique_arDirectiveSeq_of_isEpisturmianArWord`,
    `existsUnique_standardArnouxRauzyWord_of_isArnouxRauzyWord`,
    `existsUnique_arDirectiveSeq_of_isArnouxRauzyWord`.

## Source correspondence

Anchored to `Arxiv_Rauzy_fractalv2.tex`:
- Section 1 & Section 2 (``, lines 180, 225): equivalence between strict
  episturmian words and substitutional episturmian Arnoux–Rauzy words
  (`isStrictEpisturmianWord_iff_isEpisturmianArWord`).
- Section 3 (``, line 285): uniqueness of the standard Arnoux–Rauzy word
  `w₀` and directive sequence `(s_n)_{n ∈ ℕ}` associated with `w`
  (`existsUnique_standardArnouxRauzyWord_of_isArnouxRauzyWord`,
  `existsUnique_arDirectiveSeq_of_isArnouxRauzyWord`, and `2 ≤ d` generalizations).
- Section 3 (``, line 286): equivalence between substitutional
  Arnoux–Rauzy words and complexity `2n + 1` with unique right- and left-special factors of each
  length (`isArnouxRauzyWord_iff_complexity_and_unique_special`, and `2 ≤ d` generalization
  `isEpisturmianArWord_of_complexity_and_unique_special`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_02497

/-! ### 1. Backward Desubstitution and Combinatorial Characterizations -/

section BackwardDesubstitution

private def isGoodWord {d : ℕ} (w : ℕ → Fin d) : Prop :=
  (∀ n : ℕ, InfiniteWord.oneSidedComplexity w n = (d - 1) * n + 1) ∧
  (∀ n : ℕ, ∃! u, u ∈ InfiniteWord.oneSidedLanguageOfLength w n ∧ IsRightSpecialFactor w u) ∧
  (∀ n : ℕ, ∃! u, u ∈ InfiniteWord.oneSidedLanguageOfLength w n ∧ IsLeftSpecialFactor w u)

private lemma mem_oneSidedLanguageOfLength_iff_factors {α : Type*} {w : ℕ → α} {n : ℕ}
    {u : List α} :
    u ∈ InfiniteWord.oneSidedLanguageOfLength w n ↔
      u ∈ InfiniteWord.oneSidedWordFactors w ∧ u.length = n := by
  rw [InfiniteWord.mem_oneSidedLanguageOfLength_iff, InfiniteWord.mem_oneSidedWordFactors_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i, by rw [← hi, InfiniteWord.length_infSlice, hi]⟩,
      by rw [← hi, InfiniteWord.length_infSlice]⟩,
    fun ⟨⟨i, hi⟩, hlen⟩ ↦ ⟨i, hlen ▸ hi⟩⟩

private lemma infSlice_shift_one {α : Type*} (w : ℕ → α) (k n : ℕ) :
    InfiniteWord.infSlice (fun m ↦ w (m + 1)) k n = InfiniteWord.infSlice w (k + 1) n := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [InfiniteWord.length_infSlice] at hj
  simp only [InfiniteWord.getElem_infSlice]; congr 1; omega

private lemma right_fiber_sum {d : ℕ} (w : ℕ → Fin d) (n : ℕ) :
    ∃ (Ln : Finset (List (Fin d))) (deg : List (Fin d) → ℕ),
      (∀ u, u ∈ Ln ↔ u ∈ InfiniteWord.oneSidedLanguageOfLength w n) ∧
      InfiniteWord.oneSidedComplexity w n = Ln.card ∧
      InfiniteWord.oneSidedComplexity w (n + 1) = ∑ u ∈ Ln, deg u ∧
      (∀ u ∈ Ln, 1 ≤ deg u ∧ deg u ≤ d) ∧
      (∀ u ∈ Ln, (deg u = d ↔ ∀ a : Fin d, u ++ [a] ∈ InfiniteWord.oneSidedWordFactors w)) ∧
      (∀ u ∈ Ln, (2 ≤ deg u ↔ IsRightSpecialFactor w u)) ∧
      (∀ u ∈ Ln, (deg u = 1 → ∃! a : Fin d, u ++ [a] ∈ InfiniteWord.oneSidedWordFactors w)) := by
  classical
  have hfin_n := InfiniteWord.oneSidedLanguageOfLength_finite w n
  have hfin_s := InfiniteWord.oneSidedLanguageOfLength_finite w (n + 1)
  set Ln := hfin_n.toFinset
  set Ls := hfin_s.toFinset
  let ext : List (Fin d) → Finset (Fin d) :=
    fun u ↦ Finset.univ.filter (fun a : Fin d ↦ u ++ [a] ∈ InfiniteWord.oneSidedWordFactors w)
  have hmaps : ∀ v ∈ Ls, v.take n ∈ Ln := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv ⊢
    obtain ⟨i, rfl⟩ := InfiniteWord.mem_oneSidedLanguageOfLength_iff.mp hv
    rw [InfiniteWord.infSlice_take, Nat.min_eq_left (Nat.le_succ n)]
    exact InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr ⟨i, rfl⟩
  have hfib_eq : ∀ u ∈ Ln, (Ls.filter (fun v ↦ v.take n = u)).card = (ext u).card := by
    intro u hu
    have hu_len :=
      InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength (hfin_n.mem_toFinset.mp hu)
    have himg : Ls.filter (fun v ↦ v.take n = u) = (ext u).image (fun a ↦ u ++ [a]) := by
      ext v; rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨fun ⟨hvLs, htake⟩ ↦ ?_, fun ⟨a, ha, hv_eq⟩ ↦ ?_⟩
      · obtain ⟨hv_fac, hv_len⟩ :=
          mem_oneSidedLanguageOfLength_iff_factors.mp (hfin_s.mem_toFinset.mp hvLs)
        have hv_drop : (v.drop n).length = 1 := by simp [hv_len]
        rcases hd_eq : v.drop n with _ | ⟨a, _ | ⟨b, l'⟩⟩
        · simp [hd_eq] at hv_drop
        · have hv_eq : u ++ [a] = v := by rw [← htake, ← hd_eq, List.take_append_drop]
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hv_eq.symm ▸ hv_fac⟩, hv_eq⟩
        · simp [hd_eq] at hv_drop
      · subst hv_eq
        refine ⟨hfin_s.mem_toFinset.mpr (mem_oneSidedLanguageOfLength_iff_factors.mpr
          ⟨(Finset.mem_filter.mp ha).2, by simp [hu_len]⟩), ?_⟩
        rw [← hu_len, List.take_left]
    rw [himg, Finset.card_image_of_injective]
    intro a b hab; exact List.singleton_injective (List.append_cancel_left hab)
  refine ⟨Ln, fun u ↦ (ext u).card, fun u ↦ hfin_n.mem_toFinset, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [InfiniteWord.oneSidedComplexity_def, Set.ncard_eq_toFinset_card _ hfin_n]
  · rw [InfiniteWord.oneSidedComplexity_def, Set.ncard_eq_toFinset_card _ hfin_s]
    change Ls.card = ∑ u ∈ Ln, (ext u).card
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_congr rfl fun u hu ↦ hfib_eq u hu
  · intro u hu
    refine ⟨Finset.card_pos.mpr ?_, (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)⟩
    obtain ⟨i, hi⟩ := InfiniteWord.mem_oneSidedLanguageOfLength_iff.mp (hfin_n.mem_toFinset.mp hu)
    refine ⟨w (i + n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hslice : InfiniteWord.infSlice w i (n + 1) = u ++ [w (i + n)] := by
      rw [InfiniteWord.infSlice_add w i n 1, hi, InfiniteWord.infSlice_one]
    exact (mem_oneSidedLanguageOfLength_iff_factors.mp
      (InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr ⟨i, hslice⟩)).1
  · intro u _
    refine ⟨fun hcard a ↦ ?_, fun ha ↦ ?_⟩
    · have huniv : ext u = Finset.univ :=
        Finset.eq_univ_of_card (ext u) (by rw [Fintype.card_fin]; exact hcard)
      have ha_mem : a ∈ ext u := huniv ▸ Finset.mem_univ a
      exact (Finset.mem_filter.mp ha_mem).2
    · have hfilt : ext u = Finset.univ := Finset.filter_true_of_mem (fun a _ ↦ ha a)
      change (ext u).card = d
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
  · intro u hu
    have hu_fac := (mem_oneSidedLanguageOfLength_iff_factors.mp (hfin_n.mem_toFinset.mp hu)).1
    change 2 ≤ (ext u).card ↔ _
    rw [← Nat.lt_iff_add_one_le, Finset.one_lt_card_iff]
    refine ⟨fun ⟨a, b, ha, hb, hab⟩ ↦ isRightSpecialFactor_iff.mpr
        ⟨hu_fac, a, b, hab, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩,
      fun hrs ↦ ?_⟩
    obtain ⟨_, a, b, hab, ha, hb⟩ := isRightSpecialFactor_iff.mp hrs
    exact ⟨a, b, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩, hab⟩
  · intro u _ hcard
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have ha_mem : a ∈ ext u := by rw [ha]; exact Finset.mem_singleton_self a
    refine ⟨a, (Finset.mem_filter.mp ha_mem).2, fun b hb ↦ ?_⟩
    have hb_mem : b ∈ ext u := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
    rw [ha, Finset.mem_singleton] at hb_mem; exact hb_mem

private lemma left_fiber_sum {d : ℕ} (w : ℕ → Fin d) (n : ℕ) :
    ∃ (Ln : Finset (List (Fin d))) (deg : List (Fin d) → ℕ),
      (∀ u, u ∈ Ln ↔ u ∈ InfiniteWord.oneSidedLanguageOfLength w n) ∧
      InfiniteWord.oneSidedComplexity w n = Ln.card ∧
      InfiniteWord.oneSidedComplexity w (n + 1) = ∑ u ∈ Ln, deg u ∧
      (∀ u ∈ Ln, deg u ≤ d) ∧
      (∀ u ∈ Ln, u ≠ List.infPrefix w n → 1 ≤ deg u) ∧
      (∀ u ∈ Ln, (deg u = d ↔ ∀ a : Fin d, (a :: u) ∈ InfiniteWord.oneSidedWordFactors w)) ∧
      (∀ u ∈ Ln, (2 ≤ deg u ↔ IsLeftSpecialFactor w u)) ∧
      (∀ u ∈ Ln, (1 ≤ deg u → ∃ a : Fin d, (a :: u) ∈ InfiniteWord.oneSidedWordFactors w)) := by
  classical
  have hfin_n := InfiniteWord.oneSidedLanguageOfLength_finite w n
  have hfin_s := InfiniteWord.oneSidedLanguageOfLength_finite w (n + 1)
  set Ln := hfin_n.toFinset
  set Ls := hfin_s.toFinset
  let ext : List (Fin d) → Finset (Fin d) :=
    fun u ↦ Finset.univ.filter (fun a : Fin d ↦ (a :: u) ∈ InfiniteWord.oneSidedWordFactors w)
  have hmaps : ∀ v ∈ Ls, v.drop 1 ∈ Ln := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv ⊢
    obtain ⟨i, rfl⟩ := InfiniteWord.mem_oneSidedLanguageOfLength_iff.mp hv
    rw [InfiniteWord.infSlice_drop, Nat.add_sub_cancel]
    exact InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr ⟨i + 1, rfl⟩
  have hfib_eq : ∀ u ∈ Ln, (Ls.filter (fun v ↦ v.drop 1 = u)).card = (ext u).card := by
    intro u hu
    have hu_len :=
      InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength (hfin_n.mem_toFinset.mp hu)
    have himg : Ls.filter (fun v ↦ v.drop 1 = u) = (ext u).image (fun a ↦ a :: u) := by
      ext v; rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨fun ⟨hvLs, hdrop⟩ ↦ ?_, fun ⟨a, ha, hv_eq⟩ ↦ ?_⟩
      · obtain ⟨hv_fac, hv_len⟩ :=
          mem_oneSidedLanguageOfLength_iff_factors.mp (hfin_s.mem_toFinset.mp hvLs)
        have hv_take : (v.take 1).length = 1 := by simp [hv_len]
        rcases ht_eq : v.take 1 with _ | ⟨a, _ | ⟨b, l'⟩⟩
        · simp [ht_eq] at hv_take
        · have hv_eq : a :: u = v := by
            rw [← List.singleton_append, ← ht_eq, ← hdrop, List.take_append_drop]
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hv_eq.symm ▸ hv_fac⟩, hv_eq⟩
        · simp [ht_eq] at hv_take
      · subst hv_eq
        refine ⟨hfin_s.mem_toFinset.mpr (mem_oneSidedLanguageOfLength_iff_factors.mpr
          ⟨(Finset.mem_filter.mp ha).2, by simp [hu_len]⟩), rfl⟩
    rw [himg, Finset.card_image_of_injective]
    intro a b hab; exact ((List.cons.injEq _ _ _ _).mp hab).1
  refine ⟨Ln, fun u ↦ (ext u).card, fun u ↦ hfin_n.mem_toFinset, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [InfiniteWord.oneSidedComplexity_def, Set.ncard_eq_toFinset_card _ hfin_n]
  · rw [InfiniteWord.oneSidedComplexity_def, Set.ncard_eq_toFinset_card _ hfin_s]
    change Ls.card = ∑ u ∈ Ln, (ext u).card
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_congr rfl fun u hu ↦ hfib_eq u hu
  · intro u _; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  · intro u hu hne
    obtain ⟨i, hi⟩ := InfiniteWord.mem_oneSidedLanguageOfLength_iff.mp (hfin_n.mem_toFinset.mp hu)
    rcases i with _ | j
    · exfalso; apply hne; rw [← hi]
      refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
      rw [InfiniteWord.length_infSlice] at hk
      rw [InfiniteWord.getElem_infSlice, List.getElem_infPrefix, Nat.zero_add]
    · refine Finset.card_pos.mpr ⟨w j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hslice : InfiniteWord.infSlice w j (n + 1) = w j :: u := by
        rw [show n + 1 = 1 + n by omega, InfiniteWord.infSlice_add, InfiniteWord.infSlice_one,
          List.singleton_append, hi]
      exact (mem_oneSidedLanguageOfLength_iff_factors.mp
        (InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr ⟨j, hslice⟩)).1
  · intro u _
    refine ⟨fun hcard a ↦ ?_, fun ha ↦ ?_⟩
    · have huniv : ext u = Finset.univ :=
        Finset.eq_univ_of_card (ext u) (by rw [Fintype.card_fin]; exact hcard)
      have ha_mem : a ∈ ext u := huniv ▸ Finset.mem_univ a
      exact (Finset.mem_filter.mp ha_mem).2
    · have hfilt : ext u = Finset.univ := Finset.filter_true_of_mem (fun a _ ↦ ha a)
      change (ext u).card = d
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
  · intro u hu
    have hu_fac := (mem_oneSidedLanguageOfLength_iff_factors.mp (hfin_n.mem_toFinset.mp hu)).1
    change 2 ≤ (ext u).card ↔ _
    rw [← Nat.lt_iff_add_one_le, Finset.one_lt_card_iff]
    refine ⟨fun ⟨a, b, ha, hb, hab⟩ ↦ isLeftSpecialFactor_iff.mpr
        ⟨hu_fac, a, b, hab, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩,
      fun hls ↦ ?_⟩
    obtain ⟨_, a, b, hab, ha, hb⟩ := isLeftSpecialFactor_iff.mp hls
    exact ⟨a, b, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩, hab⟩
  · intro u _ hpos
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos; exact ⟨a, (Finset.mem_filter.mp ha).2⟩

private lemma rightExt_of_isGoodWord {d : ℕ} (hd : 1 ≤ d) {w : ℕ → Fin d} (hw : isGoodWord w)
    (n : ℕ) :
    (∀ u ∈ InfiniteWord.oneSidedLanguageOfLength w n, IsRightSpecialFactor w u →
      ∀ a : Fin d, u ++ [a] ∈ InfiniteWord.oneSidedWordFactors w) ∧
    (∀ u ∈ InfiniteWord.oneSidedLanguageOfLength w n, ¬ IsRightSpecialFactor w u →
      ∃! a : Fin d, u ++ [a] ∈ InfiniteWord.oneSidedWordFactors w) := by
  obtain ⟨Ln, deg, hLn, hcard_n, hsum, hdeg_bds, hdeg_d, hdeg_rs, hdeg_one⟩ :=
    right_fiber_sum w n
  obtain ⟨r₀, ⟨hr₀_lang, hr₀_rs⟩, hr₀_uniq⟩ := hw.2.1 n
  have hr₀_Ln : r₀ ∈ Ln := (hLn r₀).mpr hr₀_lang
  have hother : ∀ u ∈ Ln.erase r₀, deg u = 1 := by
    intro u hu
    obtain ⟨hne, hu_Ln⟩ := Finset.mem_erase.mp hu
    have hnot : ¬ IsRightSpecialFactor w u := fun hrs ↦ hne (hr₀_uniq u ⟨(hLn u).mp hu_Ln, hrs⟩)
    have hlt2 : ¬ (2 ≤ deg u) := fun h2 ↦ hnot ((hdeg_rs u hu_Ln).mp h2)
    have h1 := (hdeg_bds u hu_Ln).1; omega
  have hLn_pos : 1 ≤ Ln.card := Finset.card_pos.mpr ⟨r₀, hr₀_Ln⟩
  have hsum_eq : Ln.card + (d - 1) = deg r₀ + (Ln.card - 1) := by
    have hc1 := hw.1 n; have hc2 := hw.1 (n + 1)
    rw [hcard_n] at hc1
    rw [hsum, ← Finset.add_sum_erase Ln deg hr₀_Ln, Finset.sum_congr rfl hother,
      Finset.sum_const, Finset.card_erase_of_mem hr₀_Ln, smul_eq_mul, mul_one,
      Nat.mul_succ] at hc2
    omega
  have hr₀_le := (hdeg_bds r₀ hr₀_Ln).2
  have hdeg_r₀ : deg r₀ = d := by omega
  refine ⟨fun u hu_lang hu_rs ↦ ?_, fun u hu_lang hu_nrs ↦ ?_⟩
  · have hu_eq : u = r₀ := hr₀_uniq u ⟨hu_lang, hu_rs⟩
    subst hu_eq; exact (hdeg_d u hr₀_Ln).mp hdeg_r₀
  · have hu_Ln : u ∈ Ln := (hLn u).mpr hu_lang
    exact hdeg_one u hu_Ln
      (hother u (Finset.mem_erase.mpr ⟨fun heq ↦ hu_nrs (heq ▸ hr₀_rs), hu_Ln⟩))

private lemma leftExt_of_isGoodWord {d : ℕ} (hd : 2 ≤ d) {w : ℕ → Fin d} (hw : isGoodWord w)
    (n : ℕ) :
    (∀ u ∈ InfiniteWord.oneSidedLanguageOfLength w n, IsLeftSpecialFactor w u →
      ∀ a : Fin d, (a :: u) ∈ InfiniteWord.oneSidedWordFactors w) ∧
    (∀ u ∈ InfiniteWord.oneSidedLanguageOfLength w n,
      ∃ a : Fin d, (a :: u) ∈ InfiniteWord.oneSidedWordFactors w) := by
  obtain ⟨Ln, deg, hLn, hcard_n, hsum, hdeg_le, hdeg_ne, hdeg_d, hdeg_ls, hdeg_one⟩ :=
    left_fiber_sum w n
  obtain ⟨l₀, ⟨hl₀_lang, hl₀_ls⟩, hl₀_uniq⟩ := hw.2.2 n
  have hl₀_Ln : l₀ ∈ Ln := (hLn l₀).mpr hl₀_lang
  set p₀ := List.infPrefix w n
  have hp₀_lang : p₀ ∈ InfiniteWord.oneSidedLanguageOfLength w n := by
    refine InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr ⟨0, ?_⟩
    refine List.ext_getElem (by simp [p₀]) fun k hk _ ↦ ?_
    rw [InfiniteWord.length_infSlice] at hk
    rw [InfiniteWord.getElem_infSlice, List.getElem_infPrefix, Nat.zero_add]
  have hp₀_Ln : p₀ ∈ Ln := (hLn p₀).mpr hp₀_lang
  have hp₀_pos : 1 ≤ deg p₀ := by
    by_contra! hzero
    have hdeg_p₀ : deg p₀ = 0 := by omega
    have hne_pl : p₀ ≠ l₀ := by
      intro heq; have h2 := (hdeg_ls l₀ hl₀_Ln).mpr hl₀_ls; rw [← heq] at h2; omega
    have hl₀_er : l₀ ∈ Ln.erase p₀ := Finset.mem_erase.mpr ⟨hne_pl.symm, hl₀_Ln⟩
    have hcard_ge2 : 2 ≤ Ln.card := by
      have h1 : 1 ≤ (Ln.erase p₀).card := Finset.card_pos.mpr ⟨l₀, hl₀_er⟩
      rw [Finset.card_erase_of_mem hp₀_Ln] at h1
      have hpos : 1 ≤ Ln.card := Finset.card_pos.mpr ⟨p₀, hp₀_Ln⟩; omega
    have hmid : ∀ u ∈ (Ln.erase p₀).erase l₀, deg u = 1 := by
      intro u hu
      obtain ⟨hne_l, hu_er⟩ := Finset.mem_erase.mp hu
      obtain ⟨hne_p, hu_Ln⟩ := Finset.mem_erase.mp hu_er
      have hnot_ls : ¬ IsLeftSpecialFactor w u :=
        fun hls ↦ hne_l (hl₀_uniq u ⟨(hLn u).mp hu_Ln, hls⟩)
      have hlt2 : ¬ (2 ≤ deg u) := fun h2 ↦ hnot_ls ((hdeg_ls u hu_Ln).mp h2)
      have h1 := hdeg_ne u hu_Ln hne_p; omega
    have hsum_eq : Ln.card + (d - 1) = deg p₀ + (deg l₀ + (Ln.card - 2)) := by
      have hc1 := hw.1 n; have hc2 := hw.1 (n + 1)
      rw [hcard_n] at hc1
      rw [hsum, ← Finset.add_sum_erase Ln deg hp₀_Ln,
        ← Finset.add_sum_erase (Ln.erase p₀) deg hl₀_er,
        Finset.sum_congr rfl hmid, Finset.sum_const, Finset.card_erase_of_mem hl₀_er,
        Finset.card_erase_of_mem hp₀_Ln, smul_eq_mul, mul_one, Nat.mul_succ] at hc2
      omega
    have hl₀_le := hdeg_le l₀ hl₀_Ln; omega
  have hpos_all : ∀ u ∈ Ln, 1 ≤ deg u :=
    fun u hu ↦ if hup : u = p₀ then hup ▸ hp₀_pos else hdeg_ne u hu hup
  have hother : ∀ u ∈ Ln.erase l₀, deg u = 1 := by
    intro u hu
    obtain ⟨hne, hu_Ln⟩ := Finset.mem_erase.mp hu
    have hnot : ¬ IsLeftSpecialFactor w u := fun hls ↦ hne (hl₀_uniq u ⟨(hLn u).mp hu_Ln, hls⟩)
    have hlt2 : ¬ (2 ≤ deg u) := fun h2 ↦ hnot ((hdeg_ls u hu_Ln).mp h2)
    have h1 := hpos_all u hu_Ln; omega
  have hLn_pos : 1 ≤ Ln.card := Finset.card_pos.mpr ⟨l₀, hl₀_Ln⟩
  have hsum_eq : Ln.card + (d - 1) = deg l₀ + (Ln.card - 1) := by
    have hc1 := hw.1 n; have hc2 := hw.1 (n + 1)
    rw [hcard_n] at hc1
    rw [hsum, ← Finset.add_sum_erase Ln deg hl₀_Ln, Finset.sum_congr rfl hother,
      Finset.sum_const, Finset.card_erase_of_mem hl₀_Ln, smul_eq_mul, mul_one,
      Nat.mul_succ] at hc2
    omega
  have hl₀_le := hdeg_le l₀ hl₀_Ln
  have hdeg_l₀ : deg l₀ = d := by omega
  refine ⟨fun u hu_lang hu_ls ↦ ?_, fun u hu_lang ↦ ?_⟩
  · have hu_eq : u = l₀ := hl₀_uniq u ⟨hu_lang, hu_ls⟩
    subst hu_eq; exact (hdeg_d u hl₀_Ln).mp hdeg_l₀
  · exact hdeg_one u ((hLn u).mpr hu_lang) (hpos_all u ((hLn u).mpr hu_lang))

private lemma oneSidedComplexity_eq_of_unique_rs_all_ext {d : ℕ} (hd : 1 ≤ d) {w : ℕ → Fin d}
    (hrs : ∀ n : ℕ, ∃! u, u ∈ InfiniteWord.oneSidedLanguageOfLength w n ∧ IsRightSpecialFactor w u)
    (hext : ∀ n u, u ∈ InfiniteWord.oneSidedLanguageOfLength w n → IsRightSpecialFactor w u →
      ∀ a : Fin d, u ++ [a] ∈ InfiniteWord.oneSidedWordFactors w) :
    ∀ n : ℕ, InfiniteWord.oneSidedComplexity w n = (d - 1) * n + 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨Ln, deg, hLn, hcard_n, hsum, hdeg_bds, hdeg_d, hdeg_rs, _⟩ := right_fiber_sum w n
    obtain ⟨r₀, ⟨hr₀_lang, hr₀_rs⟩, hr₀_uniq⟩ := hrs n
    have hr₀_Ln : r₀ ∈ Ln := (hLn r₀).mpr hr₀_lang
    have hdeg_r₀ : deg r₀ = d := (hdeg_d r₀ hr₀_Ln).mpr (hext n r₀ hr₀_lang hr₀_rs)
    have hother : ∀ u ∈ Ln.erase r₀, deg u = 1 := by
      intro u hu
      obtain ⟨hne, hu_Ln⟩ := Finset.mem_erase.mp hu
      have hnot : ¬ IsRightSpecialFactor w u :=
        fun hrs' ↦ hne (hr₀_uniq u ⟨(hLn u).mp hu_Ln, hrs'⟩)
      have hlt2 : ¬ (2 ≤ deg u) := fun h2 ↦ hnot ((hdeg_rs u hu_Ln).mp h2)
      have h1 := (hdeg_bds u hu_Ln).1; omega
    have hLn_pos : 1 ≤ Ln.card := Finset.card_pos.mpr ⟨r₀, hr₀_Ln⟩
    rw [hsum, ← Finset.add_sum_erase Ln deg hr₀_Ln, hdeg_r₀, Finset.sum_congr rfl hother,
      Finset.sum_const, Finset.card_erase_of_mem hr₀_Ln, smul_eq_mul, mul_one, ← hcard_n, ih,
      Nat.mul_succ]
    omega

private lemma oneSidedWordFactors_shift_eq {d : ℕ} (hd : 2 ≤ d) {w : ℕ → Fin d}
    (hw : isGoodWord w) :
    InfiniteWord.oneSidedWordFactors (fun m ↦ w (m + 1)) =
      InfiniteWord.oneSidedWordFactors w := by
  ext u; constructor
  · rintro ⟨j, hj⟩; rw [infSlice_shift_one] at hj
    exact InfiniteWord.mem_oneSidedWordFactors_iff.mpr ⟨j + 1, hj⟩
  · intro hu
    obtain ⟨j, hj⟩ := InfiniteWord.mem_oneSidedWordFactors_iff.mp hu
    rcases j with _ | k
    · have hu_lang : u ∈ InfiniteWord.oneSidedLanguageOfLength w u.length :=
        InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr ⟨0, hj⟩
      obtain ⟨a, ha⟩ := (leftExt_of_isGoodWord hd hw u.length).2 u hu_lang
      obtain ⟨m, hm⟩ := InfiniteWord.mem_oneSidedWordFactors_iff.mp ha
      rw [List.length_cons, Nat.add_comm u.length 1, InfiniteWord.infSlice_add,
        InfiniteWord.infSlice_one, List.singleton_append] at hm
      have hu_slice := ((List.cons.injEq _ _ _ _).mp hm).2
      exact InfiniteWord.mem_oneSidedWordFactors_iff.mpr ⟨m, by rw [infSlice_shift_one, hu_slice]⟩
    · exact InfiniteWord.mem_oneSidedWordFactors_iff.mpr ⟨k, by rw [infSlice_shift_one, hj]⟩

private lemma exists_unique_special_letter_one {d : ℕ} (hd : 2 ≤ d) {w : ℕ → Fin d}
    (hw : isGoodWord w) :
    ∃ i : Fin d,
      (∀ a b : Fin d, [a, b] ∈ InfiniteWord.oneSidedWordFactors w → a = i ∨ b = i) ∧
      (w 0 = i ∨ w 1 = i) := by
  obtain ⟨r₁, ⟨hr₁_lang, hr₁_rs⟩, hr₁_uniq⟩ := hw.2.1 1
  obtain ⟨l₁, ⟨hl₁_lang, hl₁_ls⟩, hl₁_uniq⟩ := hw.2.2 1
  obtain ⟨k, hk_eq⟩ := List.length_eq_one_iff.mp
    (InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hr₁_lang)
  obtain ⟨i, hi_eq⟩ := List.length_eq_one_iff.mp
    (InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hl₁_lang)
  rw [hk_eq] at hr₁_lang hr₁_rs hr₁_uniq
  rw [hi_eq] at hl₁_lang hl₁_ls hl₁_uniq
  have hki : k = i := by
    by_contra hne
    have hli_ext : [i, i] ∈ InfiniteWord.oneSidedWordFactors w :=
      (leftExt_of_isGoodWord hd hw 1).1 [i] hl₁_lang hl₁_ls i
    have hi_nrs : ¬ IsRightSpecialFactor w [i] := by
      intro hrs'
      have heq := hr₁_uniq [i] ⟨hl₁_lang, hrs'⟩
      exact hne ((List.cons.injEq _ _ _ _).mp heq).1.symm
    obtain ⟨c, _, hc_uniq⟩ := (rightExt_of_isGoodWord (by omega) hw 1).2 [i] hl₁_lang hi_nrs
    have hci : c = i := (hc_uniq i hli_ext).symm
    have hnext_i : ∀ m : ℕ, w m = i → w (m + 1) = i := by
      intro m hm
      have hpair : [i, w (m + 1)] ∈ InfiniteWord.oneSidedWordFactors w := by
        refine InfiniteWord.mem_oneSidedWordFactors_iff.mpr ⟨m, ?_⟩
        rw [show ([i, w (m + 1)] : List (Fin d)).length = 1 + 1 by simp,
          InfiniteWord.infSlice_add, InfiniteWord.infSlice_one, InfiniteWord.infSlice_one, hm]
        rfl
      rw [← hci]; exact hc_uniq (w (m + 1)) hpair
    obtain ⟨m₀, hm₀⟩ := InfiniteWord.mem_oneSidedLanguageOfLength_iff.mp hl₁_lang
    have hm₀_eq : w m₀ = i := by
      have h0 := congrArg (·[0]?) hm₀
      rw [InfiniteWord.infSlice_one, List.getElem?_cons_zero, List.getElem?_cons_zero,
        Option.some.injEq] at h0
      exact h0
    have hconst : ∀ t : ℕ, w (m₀ + t) = i := by
      intro t; induction t with | zero => simpa using hm₀_eq | succ t ih => exact hnext_i _ ih
    have hbdd : ∀ n : ℕ, InfiniteWord.oneSidedComplexity w n ≤ m₀ + 1 := by
      intro n; classical
      have hfin := InfiniteWord.oneSidedLanguageOfLength_finite w n
      have hsub : hfin.toFinset ⊆
          (Finset.range (m₀ + 1)).image (fun m ↦ InfiniteWord.infSlice w m n) := by
        intro u hu
        obtain ⟨m, hm⟩ := InfiniteWord.mem_oneSidedLanguageOfLength_iff.mp (hfin.mem_toFinset.mp hu)
        by_cases hlt : m < m₀ + 1
        · exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hlt, hm⟩
        · refine Finset.mem_image.mpr ⟨m₀, Finset.mem_range.mpr (by omega), ?_⟩
          rw [← hm]; refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
          rw [InfiniteWord.length_infSlice] at hj
          rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice]
          have hm_j : w (m + j) = i := by
            have := hconst (m - m₀ + j); rwa [show m₀ + (m - m₀ + j) = m + j by omega] at this
          exact (hconst j).trans hm_j.symm
      rw [InfiniteWord.oneSidedComplexity_def, Set.ncard_eq_toFinset_card _ hfin]
      exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
    have hbig := hbdd (m₀ + 1)
    rw [hw.1 (m₀ + 1)] at hbig
    have h2 : 1 ≤ d - 1 := by omega
    nlinarith
  subst hki
  have hall : ∀ a b : Fin d, [a, b] ∈ InfiniteWord.oneSidedWordFactors w → a = k ∨ b = k := by
    intro a b hab
    by_cases hak : a = k
    · exact Or.inl hak
    · refine Or.inr ?_
      have ha_lang : [a] ∈ InfiniteWord.oneSidedLanguageOfLength w 1 :=
        mem_oneSidedLanguageOfLength_iff_factors.mpr
          ⟨mem_oneSidedWordFactors_of_infix ⟨[], [b], rfl⟩ hab, rfl⟩
      have ha_nrs : ¬ IsRightSpecialFactor w [a] := by
        intro hrs'; exact hak ((List.cons.injEq _ _ _ _).mp (hr₁_uniq [a] ⟨ha_lang, hrs'⟩)).1
      have hak_ext : [a, k] ∈ InfiniteWord.oneSidedWordFactors w :=
        (leftExt_of_isGoodWord hd hw 1).1 [k] hl₁_lang hl₁_ls a
      obtain ⟨c, _, hc_uniq⟩ := (rightExt_of_isGoodWord (by omega) hw 1).2 [a] ha_lang ha_nrs
      exact (hc_uniq b hab).trans (hc_uniq k hak_ext).symm
  exact ⟨k, hall, hall (w 0) (w 1) (InfiniteWord.mem_oneSidedWordFactors_iff.mpr ⟨0, rfl⟩)⟩

private def desubPos {d : ℕ} (i : Fin d) (v : ℕ → Fin d) : ℕ → ℕ
  | 0 => 0
  | n + 1 => let p := desubPos i v n; if v (p + 1) = i then p + 1 else p + 2

private lemma desubPos_props {d : ℕ} (i : Fin d) {v : ℕ → Fin d} (hv0 : v 0 = i)
    (hv2 : ∀ a b : Fin d, [a, b] ∈ InfiniteWord.oneSidedWordFactors v → a = i ∨ b = i) (n : ℕ) :
    v (desubPos i v n) = i ∧ n ≤ desubPos i v n ∧
      evalSub (arSub i) (List.infPrefix (fun k ↦ v (desubPos i v k + 1)) n) =
        List.infPrefix v (desubPos i v n) := by
  induction n with
  | zero => simp [desubPos, hv0]
  | succ n ih =>
    obtain ⟨hvi, hle, hpref⟩ := ih
    set p := desubPos i v n
    have hpair : [v (p + 1), v (p + 2)] ∈ InfiniteWord.oneSidedWordFactors v := by
      refine InfiniteWord.mem_oneSidedWordFactors_iff.mpr ⟨p + 1, ?_⟩
      rw [show ([v (p + 1), v (p + 2)] : List (Fin d)).length = 1 + 1 by simp,
        InfiniteWord.infSlice_add, InfiniteWord.infSlice_one, InfiniteWord.infSlice_one]
      rfl
    rw [List.infPrefix_succ, evalSub_append, evalSub_singleton, hpref]
    dsimp only [desubPos]
    by_cases h1 : v (p + 1) = i
    · have hite : (if v (p + 1) = i then p + 1 else p + 2) = p + 1 :=
        ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)
      rw [hite, h1, arSub_same, List.infPrefix_succ, hvi]
      exact ⟨rfl, by omega, rfl⟩
    · have hite : (if v (p + 1) = i then p + 1 else p + 2) = p + 2 :=
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1)
      rw [hite, arSub_of_ne h1]
      have h2 : v (p + 2) = i := (hv2 (v (p + 1)) (v (p + 2)) hpair).resolve_left h1
      refine ⟨h2, by omega, ?_⟩
      rw [show p + 2 = (p + 1) + 1 by omega, List.infPrefix_succ, List.infPrefix_succ,
        List.append_assoc, hvi]; rfl

private lemma evalSubInf_desubWord_eq {d : ℕ} (i : Fin d) {v : ℕ → Fin d} (hv0 : v 0 = i)
    (hv2 : ∀ a b : Fin d, [a, b] ∈ InfiniteWord.oneSidedWordFactors v → a = i ∨ b = i) :
    evalSubInf (arSub i) (fun k ↦ v (desubPos i v k + 1)) = v := by
  funext k
  set w' : ℕ → Fin d := fun m ↦ v (desubPos i v m + 1)
  obtain ⟨_, hle, hpref⟩ := desubPos_props i hv0 hv2 (k + 1)
  have hlt : k < (evalSub (arSub i) (List.infPrefix w' (k + 1))).length := by
    rw [hpref, List.length_infPrefix]; omega
  rw [evalSubInf_eq_getElem_of_lt (arSub_ne_nil i) w' hlt]
  have hlen : k < (List.infPrefix v (desubPos i v (k + 1))).length := by
    rw [List.length_infPrefix]; omega
  have hopt : ((evalSub (arSub i) (List.infPrefix w' (k + 1)))[k]?) =
      ((List.infPrefix v (desubPos i v (k + 1)))[k]?) := congrArg (·[k]?) hpref
  rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlen, Option.some.injEq] at hopt
  exact hopt.trans (List.getElem_infPrefix v _ k hlen)

private lemma isRightSpecialFactor_suffix {α : Type*} {w : ℕ → α} {p u : List α}
    (h : IsRightSpecialFactor w (p ++ u)) : IsRightSpecialFactor w u := by
  obtain ⟨hmem, a, b, hab, ha, hb⟩ := isRightSpecialFactor_iff.mp h
  exact isRightSpecialFactor_iff.mpr ⟨mem_oneSidedWordFactors_of_infix ⟨p, [], by simp⟩ hmem,
    a, b, hab, mem_oneSidedWordFactors_of_infix ⟨p, [], by simp [List.append_assoc]⟩ ha,
    mem_oneSidedWordFactors_of_infix ⟨p, [], by simp [List.append_assoc]⟩ hb⟩

private lemma isLeftSpecialFactor_prefix {α : Type*} {w : ℕ → α} {u q : List α}
    (h : IsLeftSpecialFactor w (u ++ q)) : IsLeftSpecialFactor w u := by
  obtain ⟨hmem, a, b, hab, ha, hb⟩ := isLeftSpecialFactor_iff.mp h
  exact isLeftSpecialFactor_iff.mpr ⟨mem_oneSidedWordFactors_of_infix ⟨[], q, rfl⟩ hmem,
    a, b, hab, mem_oneSidedWordFactors_of_infix ⟨[], q, by simp [List.cons_append]⟩ ha,
    mem_oneSidedWordFactors_of_infix ⟨[], q, by simp [List.cons_append]⟩ hb⟩

private lemma rs_suffix_chain_of_isGoodWord {d : ℕ} {v : ℕ → Fin d} (hv : isGoodWord v) :
    ∀ m n : ℕ, m ≤ n → ∀ y₁ ∈ InfiniteWord.oneSidedLanguageOfLength v m,
      IsRightSpecialFactor v y₁ →
      ∀ y₂ ∈ InfiniteWord.oneSidedLanguageOfLength v n,
        IsRightSpecialFactor v y₂ → y₁ <:+ y₂ := by
  intro m n hmn
  induction hmn with
  | refl =>
    intro y₁ hy₁ hrs₁ y₂ hy₂ hrs₂
    exact ((hv.2.1 m).unique ⟨hy₁, hrs₁⟩ ⟨hy₂, hrs₂⟩) ▸ List.suffix_rfl
  | @step n hle ih =>
    intro y₁ hy₁ hrs₁ y₂ hy₂ hrs₂
    have hy₂_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hy₂
    obtain ⟨a, tl, rfl⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by omega : 0 < y₂.length))
    have htl_rs := isRightSpecialFactor_suffix (p := [a]) (by simpa using hrs₂)
    have htl_lang : tl ∈ InfiniteWord.oneSidedLanguageOfLength v n :=
      mem_oneSidedLanguageOfLength_iff_factors.mpr
        ⟨(isRightSpecialFactor_iff.mp htl_rs).1, by simp at hy₂_len; omega⟩
    exact (ih y₁ hy₁ hrs₁ tl htl_lang htl_rs).trans (List.suffix_cons a tl)

private lemma ls_prefix_chain_of_isGoodWord {d : ℕ} {v : ℕ → Fin d} (hv : isGoodWord v) :
    ∀ m n : ℕ, m ≤ n → ∀ y₁ ∈ InfiniteWord.oneSidedLanguageOfLength v m,
      IsLeftSpecialFactor v y₁ →
      ∀ y₂ ∈ InfiniteWord.oneSidedLanguageOfLength v n,
        IsLeftSpecialFactor v y₂ → y₁ <+: y₂ := by
  intro m n hmn
  induction hmn with
  | refl =>
    intro y₁ hy₁ hls₁ y₂ hy₂ hls₂
    exact ((hv.2.2 m).unique ⟨hy₁, hls₁⟩ ⟨hy₂, hls₂⟩) ▸ List.prefix_rfl
  | @step n hle ih =>
    intro y₁ hy₁ hls₁ y₂ hy₂ hls₂
    have hy₂_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hy₂
    have hne : y₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hsplit : y₂.dropLast ++ [y₂.getLast hne] = y₂ := List.dropLast_append_getLast hne
    have htl_ls : IsLeftSpecialFactor v y₂.dropLast :=
      isLeftSpecialFactor_prefix (q := [y₂.getLast hne]) (hsplit.symm ▸ hls₂)
    have htl_lang : y₂.dropLast ∈ InfiniteWord.oneSidedLanguageOfLength v n :=
      mem_oneSidedLanguageOfLength_iff_factors.mpr
        ⟨(isLeftSpecialFactor_iff.mp htl_ls).1, by rw [List.length_dropLast, hy₂_len]; simp⟩
    exact (ih y₁ hy₁ hls₁ y₂.dropLast htl_lang htl_ls).trans ⟨[y₂.getLast hne], hsplit⟩

private lemma isGoodWord_of_factors_eq {d : ℕ} {w₁ w₂ : ℕ → Fin d}
    (hfac : InfiniteWord.oneSidedWordFactors w₁ = InfiniteWord.oneSidedWordFactors w₂)
    (hw₁ : isGoodWord w₁) : isGoodWord w₂ := by
  have hlang := oneSidedLanguageOfLength_eq_of_factors_eq hfac
  have hrs : ∀ u, IsRightSpecialFactor w₁ u ↔ IsRightSpecialFactor w₂ u :=
    fun u ↦ by simp only [isRightSpecialFactor_iff, hfac]
  have hls : ∀ u, IsLeftSpecialFactor w₁ u ↔ IsLeftSpecialFactor w₂ u :=
    fun u ↦ by simp only [isLeftSpecialFactor_iff, hfac]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hc := hw₁.1 n
    rwa [InfiniteWord.oneSidedComplexity_def, hlang n, ← InfiniteWord.oneSidedComplexity_def] at hc
  · simpa only [← hlang n, ← hrs] using hw₁.2.1 n
  · simpa only [← hlang n, ← hls] using hw₁.2.2 n

private lemma exists_desub_step {d : ℕ} (hd : 2 ≤ d) (w : ℕ → Fin d) (hw : isGoodWord w) :
    ∃ (i : Fin d) (w' : ℕ → Fin d), isGoodWord w' ∧
      InfiniteWord.oneSidedWordFactors w =
        InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w') := by
  obtain ⟨i, hi_pair, h01⟩ := exists_unique_special_letter_one hd hw
  set v : ℕ → Fin d := if w 0 = i then w else fun m ↦ w (m + 1)
  have hfac_vw : InfiniteWord.oneSidedWordFactors v = InfiniteWord.oneSidedWordFactors w := by
    by_cases h0 : w 0 = i <;> simp [v, h0, oneSidedWordFactors_shift_eq hd hw]
  have hv0 : v 0 = i := by
    by_cases h0 : w 0 = i
    · simp [v, h0]
    · simp only [v, h0, ↓reduceIte]; exact h01.resolve_left h0
  have hv_good : isGoodWord v := isGoodWord_of_factors_eq hfac_vw.symm hw
  have hv2 : ∀ a b : Fin d, [a, b] ∈ InfiniteWord.oneSidedWordFactors v → a = i ∨ b = i :=
    fun a b hab ↦ hi_pair a b (hfac_vw ▸ hab)
  set w' : ℕ → Fin d := fun k ↦ v (desubPos i v k + 1)
  have hv_eq : evalSubInf (arSub i) w' = v := evalSubInf_desubWord_eq i hv0 hv2
  have hrs' : ∀ n : ℕ,
      ∃! u', u' ∈ InfiniteWord.oneSidedLanguageOfLength w' n ∧ IsRightSpecialFactor w' u' := by
    intro n
    obtain ⟨r_m, ⟨hr_lang, hr_rs⟩, _⟩ := hv_good.2.1 (2 * n + 1)
    have hr_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hr_lang
    have hr_ne : r_m ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨z', hz'_rs, _, hz'_eq⟩ := rs_lift_evalSubInf_arSub i w' hr_ne (hv_eq.symm ▸ hr_rs)
    have hz'_len : n ≤ z'.length := by
      have hle := length_evalSub_arSub_le i z'
      rcases hz'_eq with h | h
      · have hl := congrArg List.length h
        have hr_l : (evalSub (arSub i) z' ++ [i]).length = (evalSub (arSub i) z').length + 1 :=
          by simp
        rw [hr_len, hr_l] at hl; omega
      · have hl := congrArg List.length h
        have h1 : (i :: r_m).length = r_m.length + 1 := rfl
        have h2 : (evalSub (arSub i) z' ++ [i]).length = (evalSub (arSub i) z').length + 1 :=
          by simp
        rw [h1, hr_len, h2] at hl; omega
    set u₀' := z'.drop (z'.length - n)
    have hu₀'_eq : z'.take (z'.length - n) ++ u₀' = z' := List.take_append_drop _ _
    have hu₀'_rs : IsRightSpecialFactor w' u₀' :=
      isRightSpecialFactor_suffix (hu₀'_eq.symm ▸ hz'_rs)
    have hu₀'_len : u₀'.length = n := by rw [List.length_drop]; omega
    have hu₀'_lang : u₀' ∈ InfiniteWord.oneSidedLanguageOfLength w' n :=
      mem_oneSidedLanguageOfLength_iff_factors.mpr
        ⟨(isRightSpecialFactor_iff.mp hu₀'_rs).1, hu₀'_len⟩
    refine ⟨u₀', ⟨hu₀'_lang, hu₀'_rs⟩, fun u' ⟨hu'_lang, hu'_rs⟩ ↦ ?_⟩
    set y₁ := evalSub (arSub i) u₀' ++ [i]
    set y₂ := evalSub (arSub i) u' ++ [i]
    have hy₁_rs : IsRightSpecialFactor v y₁ :=
      hv_eq ▸ (isRightSpecialFactor_evalSubInf_arSub_iff i w' u₀').mpr hu₀'_rs
    have hy₂_rs : IsRightSpecialFactor v y₂ :=
      hv_eq ▸ (isRightSpecialFactor_evalSubInf_arSub_iff i w' u').mpr hu'_rs
    have hy₁_lang : y₁ ∈ InfiniteWord.oneSidedLanguageOfLength v y₁.length :=
      mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨(isRightSpecialFactor_iff.mp hy₁_rs).1, rfl⟩
    have hy₂_lang : y₂ ∈ InfiniteWord.oneSidedLanguageOfLength v y₂.length :=
      mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨(isRightSpecialFactor_iff.mp hy₂_rs).1, rfl⟩
    have hu'_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu'_lang
    rcases le_total y₁.length y₂.length with hle | hle
    · have hsuf := (evalSub_arSub_append_singleton_isSuffix_iff i).mp
        (rs_suffix_chain_of_isGoodWord hv_good _ _ hle y₁ hy₁_lang hy₁_rs y₂ hy₂_lang hy₂_rs)
      exact (hsuf.eq_of_length (hu₀'_len.trans hu'_len.symm)).symm
    · have hsuf := (evalSub_arSub_append_singleton_isSuffix_iff i).mp
        (rs_suffix_chain_of_isGoodWord hv_good _ _ hle y₂ hy₂_lang hy₂_rs y₁ hy₁_lang hy₁_rs)
      exact hsuf.eq_of_length (hu'_len.trans hu₀'_len.symm)
  have hls' : ∀ n : ℕ,
      ∃! u', u' ∈ InfiniteWord.oneSidedLanguageOfLength w' n ∧ IsLeftSpecialFactor w' u' := by
    intro n
    obtain ⟨l_m, ⟨hl_lang, hl_ls⟩, _⟩ := hv_good.2.2 (2 * n + 1)
    have hl_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hl_lang
    have hl_ne : l_m ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨z', hz'_ls, hz'_eq⟩ := ls_lift_evalSubInf_arSub i w' hl_ne (hv_eq.symm ▸ hl_ls)
    have hz'_len : n ≤ z'.length := by
      have hle := length_evalSub_arSub_le i z'
      rcases hz'_eq with h | h
      · have hl := congrArg List.length h
        have hl_l : (evalSub (arSub i) z' ++ [i]).length = (evalSub (arSub i) z').length + 1 :=
          by simp
        rw [hl_len, hl_l] at hl; omega
      · have hl := congrArg List.length h
        have h1 : (l_m ++ [i]).length = l_m.length + 1 := by simp
        have h2 : (evalSub (arSub i) z' ++ [i]).length = (evalSub (arSub i) z').length + 1 :=
          by simp
        rw [h1, hl_len, h2] at hl; omega
    set u₀' := z'.take n
    have hu₀'_eq : u₀' ++ z'.drop n = z' := List.take_append_drop _ _
    have hu₀'_ls : IsLeftSpecialFactor w' u₀' :=
      isLeftSpecialFactor_prefix (hu₀'_eq.symm ▸ hz'_ls)
    have hu₀'_len : u₀'.length = n := List.length_take_of_le hz'_len
    have hu₀'_lang : u₀' ∈ InfiniteWord.oneSidedLanguageOfLength w' n :=
      mem_oneSidedLanguageOfLength_iff_factors.mpr
        ⟨(isLeftSpecialFactor_iff.mp hu₀'_ls).1, hu₀'_len⟩
    refine ⟨u₀', ⟨hu₀'_lang, hu₀'_ls⟩, fun u' ⟨hu'_lang, hu'_rs⟩ ↦ ?_⟩
    set y₁ := evalSub (arSub i) u₀' ++ [i]
    set y₂ := evalSub (arSub i) u' ++ [i]
    have hy₁_ls : IsLeftSpecialFactor v y₁ :=
      hv_eq ▸ (isLeftSpecialFactor_evalSubInf_arSub_iff i w' u₀').mpr hu₀'_ls
    have hy₂_ls : IsLeftSpecialFactor v y₂ :=
      hv_eq ▸ (isLeftSpecialFactor_evalSubInf_arSub_iff i w' u').mpr hu'_rs
    have hy₁_lang : y₁ ∈ InfiniteWord.oneSidedLanguageOfLength v y₁.length :=
      mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨(isLeftSpecialFactor_iff.mp hy₁_ls).1, rfl⟩
    have hy₂_lang : y₂ ∈ InfiniteWord.oneSidedLanguageOfLength v y₂.length :=
      mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨(isLeftSpecialFactor_iff.mp hy₂_ls).1, rfl⟩
    have hu'_len := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu'_lang
    rcases le_total y₁.length y₂.length with hle | hle
    · have hpref := (evalSub_arSub_append_singleton_isPrefix_iff i).mp
        (ls_prefix_chain_of_isGoodWord hv_good _ _ hle y₁ hy₁_lang hy₁_ls y₂ hy₂_lang hy₂_ls)
      exact (hpref.eq_of_length (hu₀'_len.trans hu'_len.symm)).symm
    · have hpref := (evalSub_arSub_append_singleton_isPrefix_iff i).mp
        (ls_prefix_chain_of_isGoodWord hv_good _ _ hle y₂ hy₂_lang hy₂_ls y₁ hy₁_lang hy₁_ls)
      exact hpref.eq_of_length (hu'_len.trans hu₀'_len.symm)
  have hrs_all' : ∀ n u', u' ∈ InfiniteWord.oneSidedLanguageOfLength w' n →
      IsRightSpecialFactor w' u' →
      ∀ a : Fin d, u' ++ [a] ∈ InfiniteWord.oneSidedWordFactors w' := by
    intro n u' _ hu'_rs a
    set y := evalSub (arSub i) u' ++ [i]
    have hy_rs : IsRightSpecialFactor v y :=
      hv_eq ▸ (isRightSpecialFactor_evalSubInf_arSub_iff i w' u').mpr hu'_rs
    have hy_lang : y ∈ InfiniteWord.oneSidedLanguageOfLength v y.length :=
      mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨(isRightSpecialFactor_iff.mp hy_rs).1, rfl⟩
    exact (evalSub_arSub_append_right_mem_oneSidedWordFactors_evalSubInf_iff i w' u' a).mp
      (hv_eq.symm ▸ (rightExt_of_isGoodWord (by omega) hv_good y.length).1 y hy_lang hy_rs a)
  exact ⟨i, w', ⟨oneSidedComplexity_eq_of_unique_rs_all_ext (by omega) hrs' hrs_all', hrs', hls'⟩,
    by rw [← hfac_vw, hv_eq]⟩

private noncomputable def desubStep {d : ℕ} (hd : 2 ≤ d)
    (p : {w : ℕ → Fin d // isGoodWord w}) : Fin d × {w : ℕ → Fin d // isGoodWord w} :=
  let h := exists_desub_step hd p.1 p.2
  (Classical.choose h, ⟨Classical.choose (Classical.choose_spec h),
    (Classical.choose_spec (Classical.choose_spec h)).1⟩)

private lemma desubStep_factors {d : ℕ} (hd : 2 ≤ d)
    (p : {w : ℕ → Fin d // isGoodWord w}) :
    InfiniteWord.oneSidedWordFactors p.1 =
      InfiniteWord.oneSidedWordFactors
        (evalSubInf (arSub (desubStep hd p).1) (desubStep hd p).2.1) :=
  (Classical.choose_spec (Classical.choose_spec (exists_desub_step hd p.1 p.2))).2

private noncomputable def desubChain {d : ℕ} (hd : 2 ≤ d) (w : ℕ → Fin d)
    (hw : isGoodWord w) : ℕ → Fin d × {w' : ℕ → Fin d // isGoodWord w'}
  | 0 => desubStep hd ⟨w, hw⟩
  | n + 1 => desubStep hd (desubChain hd w hw n).2

private lemma desubChain_step_factors {d : ℕ} (hd : 2 ≤ d) (w : ℕ → Fin d)
    (hw : isGoodWord w) (k : ℕ) :
    InfiniteWord.oneSidedWordFactors (desubChain hd w hw k).2.1 =
      InfiniteWord.oneSidedWordFactors
        (evalSubInf (arSub (desubChain hd w hw (k + 1)).1)
          (desubChain hd w hw (k + 1)).2.1) :=
  desubStep_factors hd (desubChain hd w hw k).2

private lemma evalSubList_arSub_singleton_mem_factors_of_desubChain {d : ℕ} (hd : 2 ≤ d)
    (w : ℕ → Fin d) (hw : isGoodWord w) (n : ℕ) (a : Fin d) :
    evalSubList (List.infPrefix (fun k ↦ arSub (desubChain hd w hw k).1) n) [a] ∈
      InfiniteWord.oneSidedWordFactors w := by
  suffices hgen : ∀ (m : ℕ) (p : {w' : ℕ → Fin d // isGoodWord w'}) (b : Fin d),
      evalSubList (List.infPrefix (fun k ↦ arSub (desubChain hd p.1 p.2 k).1) m) [b] ∈
        InfiniteWord.oneSidedWordFactors p.1 from hgen n ⟨w, hw⟩ a
  intro m
  induction m with
  | zero =>
    intro p b
    obtain ⟨r₁, ⟨hr₁_lang, hr₁_rs⟩, _⟩ := p.2.2.1 0
    have hr₁_eq : r₁ = [] := List.eq_nil_of_length_eq_zero
      (InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hr₁_lang)
    rw [hr₁_eq] at hr₁_lang hr₁_rs
    simpa using (rightExt_of_isGoodWord (by omega) p.2 0).1 [] hr₁_lang hr₁_rs b
  | succ m ih =>
    intro p b
    have hchain_succ : ∀ k : ℕ,
        desubChain hd p.1 p.2 (k + 1) =
          desubChain hd (desubStep hd p).2.1 (desubStep hd p).2.2 k := by
      intro k; induction k with
      | zero => rfl
      | succ k ihk =>
        change desubStep hd (desubChain hd p.1 p.2 (k + 1)).2 =
          desubStep hd (desubChain hd (desubStep hd p).2.1 (desubStep hd p).2.2 k).2
        rw [ihk]
    have hstep_pref : List.infPrefix (fun k ↦ arSub (desubChain hd p.1 p.2 k).1) (m + 1) =
        arSub (desubStep hd p).1 ::
          List.infPrefix (fun k ↦ arSub (desubChain hd (desubStep hd p).2.1
            (desubStep hd p).2.2 k).1) m := by
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      rw [List.length_infPrefix] at hj
      rcases j with _ | j
      · simp [desubChain]
      · simp [List.getElem_infPrefix, hchain_succ]
    rw [hstep_pref, evalSubList_cons, desubStep_factors hd p,
      mem_oneSidedWordFactors_evalSubInf_iff (arSub_ne_nil _)]
    exact ⟨_, ih (desubStep hd p).2 b, List.infix_rfl⟩

private lemma exists_mem_of_isGoodWord {d : ℕ} (hd : 2 ≤ d) {w : ℕ → Fin d} (hw : isGoodWord w)
    (j : Fin d) : j ∈ Set.range w := by
  obtain ⟨r₀, ⟨hr₀_lang, hr₀_rs⟩, _⟩ := hw.2.1 0
  have hr₀_eq : r₀ = [] := List.eq_nil_of_length_eq_zero
    (InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hr₀_lang)
  rw [hr₀_eq] at hr₀_lang hr₀_rs
  have hj := (rightExt_of_isGoodWord (by omega) hw 0).1 [] hr₀_lang hr₀_rs j
  rw [List.nil_append] at hj
  obtain ⟨m, hm⟩ := InfiniteWord.mem_oneSidedWordFactors_iff.mp hj
  have h0 := congrArg (·[0]?) hm
  rw [List.length_singleton, InfiniteWord.infSlice_one, List.getElem?_cons_zero,
    List.getElem?_cons_zero, Option.some.injEq] at h0
  exact ⟨m, h0⟩

private lemma recurrent_of_isGoodWord {d : ℕ} (hd : 2 ≤ d) {w : ℕ → Fin d} (hw : isGoodWord w) :
    InfiniteWord.IsRecurrentOneSided w := by
  rw [InfiniteWord.isRecurrentOneSided_iff]
  intro u _ N
  suffices hshift : ∀ k : ℕ,
      InfiniteWord.oneSidedWordFactors (fun m ↦ w (m + k)) =
        InfiniteWord.oneSidedWordFactors w ∧ isGoodWord (fun m ↦ w (m + k)) by
    obtain ⟨hfacN, _⟩ := hshift N
    have huN : u ∈ InfiniteWord.oneSidedWordFactors (fun m ↦ w (m + N)) := by rwa [hfacN]
    obtain ⟨m, hm⟩ := InfiniteWord.mem_oneSidedWordFactors_iff.mp huN
    refine ⟨m + N, by omega, ?_⟩
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    rw [InfiniteWord.length_infSlice] at hj
    have h1 := congrArg (·[j]?) hm
    rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem?_eq_getElem hj,
      InfiniteWord.getElem_infSlice] at h1
    rw [InfiniteWord.getElem_infSlice, show m + N + j = m + j + N by omega]
    exact Option.some.inj h1
  intro k
  induction k with
  | zero => exact ⟨rfl, hw⟩
  | succ k ih =>
    obtain ⟨hfac_k, hgood_k⟩ := ih
    have hstep := oneSidedWordFactors_shift_eq hd hgood_k
    have hfac_s : InfiniteWord.oneSidedWordFactors (fun m ↦ w (m + (k + 1))) =
        InfiniteWord.oneSidedWordFactors w := by
      have heq : (fun m ↦ w (m + (k + 1))) = (fun m ↦ (fun t ↦ w (t + k)) (m + 1)) :=
        funext fun m ↦ congrArg w (show m + (k + 1) = m + 1 + k by omega)
      rw [heq, hstep, hfac_k]
    exact ⟨hfac_s, isGoodWord_of_factors_eq hfac_s.symm hw⟩

private lemma gap_shrink_under_arSub {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {w' : ℕ → Fin d} {u : List (Fin d)}
    (hfac : j :: u ++ [j] ∈ InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w')) :
    ∃ z : List (Fin d), z.length + 1 ≤ u.length ∧
      j :: z ++ [j] ∈ InfiniteWord.oneSidedWordFactors w' := by
  have hmem_iju : i :: j :: u ++ [j] ∈
      InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w') :=
    (cons_mem_oneSidedWordFactors_evalSubInf_arSub_iff i w' hij.symm (u ++ [j])).mp hfac
  have hmem_ijui : (i :: j :: u ++ [j]) ++ [i] ∈
      InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w') := by
    have heq : i :: j :: u ++ [j] = (i :: j :: u) ++ [j] := by simp
    rw [heq]; exact append_i_mem_of_mem_oneSidedWordFactors_evalSubInf_arSub i w' hij.symm
      (by simpa using hmem_iju)
  have hno : ∀ a b : Fin d, [a, b] <:+: (i :: j :: u ++ [j]) ++ [i] → a = i ∨ b = i :=
    fun a b hab ↦ eq_or_eq_of_pair_mem_oneSidedWordFactors_evalSubInf_arSub i w'
      (mem_oneSidedWordFactors_of_infix hab hmem_ijui)
  obtain ⟨z_full, hz⟩ := exists_eq_evalSub_arSub_append_singleton i
    ⟨j :: u ++ [j, i], by simp⟩ ⟨i :: j :: u ++ [j], rfl⟩ hno
  have hmem_z : z_full ∈ InfiniteWord.oneSidedWordFactors w' :=
    (evalSub_arSub_append_singleton_mem_oneSidedWordFactors_evalSubInf_iff i w' z_full).mp
      (hz ▸ hmem_ijui)
  rcases z_full with _ | ⟨a, z_tail⟩
  · have hlen := congrArg List.length hz; simp at hlen
  · have hai : a = j := by
      by_cases ha_i : a = i
      · subst ha_i
        obtain ⟨t, ht⟩ := head_evalSub_arSub_append_singleton a z_tail
        rw [List.cons_append, evalSub_cons, arSub_same, List.singleton_append] at hz
        have hz' : a :: (j :: u ++ [j]) ++ [a] = a :: (evalSub (arSub a) z_tail ++ [a]) := by
          simpa [List.append_assoc] using hz
        rw [ht] at hz'
        simp only [List.cons_append, List.cons.injEq] at hz'
        exact absurd hz'.2.1.symm hij
      · rw [List.cons_append, evalSub_cons, arSub_of_ne ha_i, List.append_assoc] at hz
        simp only [List.cons_append, List.cons.injEq] at hz
        exact hz.2.1.symm
    have heq_j : (i :: a :: u ++ [a]) ++ [i] = evalSub (arSub i) (a :: z_tail) ++ [i] := by
      simpa only [hai] using hz
    rw [evalSub_cons, arSub_of_ne (hai ▸ hij.symm), List.append_assoc] at heq_j
    have htail_eq : u ++ [a, i] = evalSub (arSub i) z_tail ++ [i] := by
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq_j; exact heq_j.2.2
    have hdrop_i : u ++ [a] = evalSub (arSub i) z_tail := by
      rw [show u ++ [a, i] = (u ++ [a]) ++ [i] by simp] at htail_eq
      exact List.append_cancel_right htail_eq
    have hz_ne : z_tail ≠ [] := by
      intro heq; rw [heq, evalSub_nil] at hdrop_i
      exact List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil a []) hdrop_i
    have hsplit := List.dropLast_append_getLast hz_ne
    set z := z_tail.dropLast
    set last := z_tail.getLast hz_ne
    have hsub_split : evalSub (arSub i) z_tail = evalSub (arSub i) z ++ arSub i last := by
      rw [← hsplit, evalSub_append, evalSub_singleton]
    rw [hsub_split] at hdrop_i
    have hlast_eq : last = a := by
      by_cases hli : last = i
      · rw [hli, arSub_same] at hdrop_i
        have hlast_c := congrArg (·.getLast?) hdrop_i
        simp at hlast_c; exact absurd hlast_c.symm (hai ▸ hij)
      · rw [arSub_of_ne hli] at hdrop_i
        have hlast_c := congrArg (·.getLast?) hdrop_i
        simp at hlast_c; exact hlast_c.symm
    rw [hlast_eq, arSub_of_ne (hai ▸ hij.symm)] at hdrop_i
    have hu_eq : u = evalSub (arSub i) z ++ [i] := by
      rw [show evalSub (arSub i) z ++ [i, a] = (evalSub (arSub i) z ++ [i]) ++ [a] by simp]
        at hdrop_i
      exact List.append_cancel_right hdrop_i
    have hle := length_le_length_evalSub_of_ne_nil (arSub_ne_nil i) z
    refine ⟨z, by rw [hu_eq]; simp; omega, ?_⟩
    rw [hai, ← hsplit, hlast_eq, hai] at hmem_z
    exact hmem_z

private lemma isArDirectiveSeq_desubChain {d : ℕ} (hd : 2 ≤ d) (w : ℕ → Fin d)
    (hw : isGoodWord w) :
    IsArDirectiveSeq (fun k ↦ arSub (desubChain hd w hw k).1) := by
  refine ⟨fun k ↦ ⟨(desubChain hd w hw k).1, rfl⟩, fun j ↦ ?_⟩
  by_contra hfin
  rw [Set.not_infinite] at hfin
  classical
  let S := {n : ℕ | arSub (desubChain hd w hw n).1 = arSub j}
  let N : ℕ := if hne : S.Nonempty then hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne) + 1
    else 0
  have hno_ge : ∀ n ≥ N, (desubChain hd w hw n).1 ≠ j := by
    intro n hn heq
    have hmem : n ∈ S := congrArg arSub heq
    have hne : S.Nonempty := ⟨n, hmem⟩
    have hN_eq : N = hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne) + 1 := by simp [N, hne]
    have hle := Finset.le_max' _ n (hfin.mem_toFinset.mpr hmem)
    omega
  set pN := (desubChain hd w hw N).2
  have hj_occurs : ∃ m₁ m₂ : ℕ, m₁ < m₂ ∧ pN.1 m₁ = j ∧ pN.1 m₂ = j := by
    obtain ⟨m₁, hm₁⟩ := exists_mem_of_isGoodWord hd pN.2 j
    have hm₁_mem : [j] ∈ InfiniteWord.oneSidedWordFactors pN.1 :=
      InfiniteWord.mem_oneSidedWordFactors_iff.mpr ⟨m₁, by
        rw [List.length_singleton, InfiniteWord.infSlice_one, hm₁]⟩
    obtain ⟨m₂, hm₂_ge, hm₂⟩ :=
      InfiniteWord.isRecurrentOneSided_iff.mp (recurrent_of_isGoodWord hd pN.2) [j] hm₁_mem (m₁ + 1)
    have hm₂_j : pN.1 m₂ = j := by
      have h0 := congrArg (·[0]?) hm₂
      simpa [InfiniteWord.infSlice_one] using h0
    exact ⟨m₁, m₂, by omega, hm₁, hm₂_j⟩
  obtain ⟨m₁, m₂, hm₁₂, hm₁, hm₂⟩ := hj_occurs
  let z₀ := InfiniteWord.infSlice pN.1 (m₁ + 1) (m₂ - m₁ - 1)
  have hz₀_mem : j :: z₀ ++ [j] ∈ InfiniteWord.oneSidedWordFactors pN.1 := by
    refine InfiniteWord.mem_oneSidedWordFactors_iff.mpr ⟨m₁, ?_⟩
    have hlen : (j :: z₀ ++ [j]).length = 1 + (m₂ - m₁ - 1) + 1 := by simp [z₀]; omega
    rw [hlen, InfiniteWord.infSlice_add, InfiniteWord.infSlice_add, InfiniteWord.infSlice_one,
      InfiniteWord.infSlice_one, hm₁, show m₁ + (1 + (m₂ - m₁ - 1)) = m₂ by omega, hm₂]
    rfl
  have hstep_gap : ∀ t : ℕ, ∃ z : List (Fin d), z.length + t ≤ z₀.length ∧
      j :: z ++ [j] ∈ InfiniteWord.oneSidedWordFactors (desubChain hd w hw (N + t)).2.1 := by
    intro t
    induction t with
    | zero => exact ⟨z₀, le_rfl, hz₀_mem⟩
    | succ t iht =>
      obtain ⟨z, hz_len, hz_mem⟩ := iht
      have hne : (desubChain hd w hw (N + t + 1)).1 ≠ j := hno_ge (N + t + 1) (by omega)
      have hfac_eq := desubChain_step_factors hd w hw (N + t)
      rw [show N + t + 1 = N + (t + 1) by omega] at hne hfac_eq
      rw [hfac_eq] at hz_mem
      obtain ⟨z', hz'_len, hz'_mem⟩ := gap_shrink_under_arSub hne hz_mem
      exact ⟨z', by omega, hz'_mem⟩
  obtain ⟨z, hz_len, _⟩ := hstep_gap (z₀.length + 1)
  omega

private lemma factors_subset_imp_eq_of_complexity_eq {d : ℕ} {w₁ w₂ : ℕ → Fin d}
    (hsub : InfiniteWord.oneSidedWordFactors w₂ ⊆ InfiniteWord.oneSidedWordFactors w₁)
    (hcomp : ∀ n : ℕ, InfiniteWord.oneSidedComplexity w₁ n = InfiniteWord.oneSidedComplexity w₂ n) :
    InfiniteWord.oneSidedWordFactors w₁ = InfiniteWord.oneSidedWordFactors w₂ := by
  ext u
  refine ⟨fun hu ↦ ?_, fun hu ↦ hsub hu⟩
  set n := u.length
  have hfin₁ := InfiniteWord.oneSidedLanguageOfLength_finite w₁ n
  have hfin₂ := InfiniteWord.oneSidedLanguageOfLength_finite w₂ n
  have hsub_fin : hfin₂.toFinset ⊆ hfin₁.toFinset := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv ⊢
    obtain ⟨hv_fac, hv_len⟩ := mem_oneSidedLanguageOfLength_iff_factors.mp hv
    exact mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨hsub hv_fac, hv_len⟩
  have hcard : hfin₂.toFinset.card = hfin₁.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin₂, ← Set.ncard_eq_toFinset_card _ hfin₁,
      ← InfiniteWord.oneSidedComplexity_def, ← InfiniteWord.oneSidedComplexity_def, hcomp n]
  have heq_fin := Finset.eq_of_subset_of_card_le hsub_fin hcard.ge
  have hu_mem : u ∈ hfin₁.toFinset :=
    hfin₁.mem_toFinset.mpr (mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨hu, rfl⟩)
  rw [← heq_fin, Set.Finite.mem_toFinset] at hu_mem
  exact (mem_oneSidedLanguageOfLength_iff_factors.mp hu_mem).1

/-- Every infinite word `w : ℕ → Fin d` (`2 ≤ d`) of complexity `(d - 1) * n + 1` admitting a
unique right-special and a unique left-special factor of each length `n` is an Arnoux–Rauzy
episturmian word. -/
theorem isEpisturmianArWord_of_complexity_and_unique_special {d : ℕ} (hd : 2 ≤ d)
    {w : ℕ → Fin d}
    (hcomp : ∀ n : ℕ, InfiniteWord.oneSidedComplexity w n = (d - 1) * n + 1)
    (hrs : ∀ n : ℕ, ∃! u, u ∈ InfiniteWord.oneSidedLanguageOfLength w n ∧ IsRightSpecialFactor w u)
    (hls : ∀ n : ℕ, ∃! u, u ∈ InfiniteWord.oneSidedLanguageOfLength w n ∧ IsLeftSpecialFactor w u) :
    IsEpisturmianArWord w := by
  have : NeZero d := ⟨by omega⟩
  have hw : isGoodWord w := ⟨hcomp, hrs, hls⟩
  let s : ℕ → (Fin d → List (Fin d)) := fun k ↦ arSub (desubChain hd w hw k).1
  have hs : IsArDirectiveSeq s := isArDirectiveSeq_desubChain hd w hw
  set w₀ := standardWordOfDirective s
  have hw₀_std : IsStandardEpisturmianWord w₀ :=
    isStandardEpisturmianWord_standardWordOfDirective hd hs
  have hw₀_strict : IsStrictEpisturmianWord w₀ := hw₀_std.isStrictEpisturmianWord hd
  have hsub : InfiniteWord.oneSidedWordFactors w₀ ⊆ InfiniteWord.oneSidedWordFactors w := by
    intro u hu
    obtain ⟨m, hm⟩ := (mem_oneSidedWordFactors_standardWordOfDirective_iff hd hs u).mp hu
    exact mem_oneSidedWordFactors_of_infix hm
      (evalSubList_arSub_singleton_mem_factors_of_desubChain hd w hw m ⟨0, by omega⟩)
  have hcomp_eq : ∀ n : ℕ,
      InfiniteWord.oneSidedComplexity w n = InfiniteWord.oneSidedComplexity w₀ n :=
    fun n ↦ (hcomp n).trans (hw₀_strict.oneSidedComplexity_eq (by omega) n).symm
  exact ⟨w₀, hw₀_std, factors_subset_imp_eq_of_complexity_eq hsub hcomp_eq⟩

/-- Every strict episturmian word over `Fin d` (`2 ≤ d`) is an Arnoux–Rauzy episturmian word. -/
theorem IsStrictEpisturmianWord.isEpisturmianArWord {d : ℕ} (hd : 2 ≤ d)
    {w : ℕ → Fin d} (hw : IsStrictEpisturmianWord w) :
    IsEpisturmianArWord w := by
  have hcomp : ∀ n : ℕ, InfiniteWord.oneSidedComplexity w n = (d - 1) * n + 1 :=
    hw.oneSidedComplexity_eq (by omega)
  have hrs : ∀ n : ℕ, ∃! u, u ∈ InfiniteWord.oneSidedLanguageOfLength w n ∧
      IsRightSpecialFactor w u := fun n ↦ (hw.2 n).1
  have hls : ∀ n : ℕ, ∃! u, u ∈ InfiniteWord.oneSidedLanguageOfLength w n ∧
      IsLeftSpecialFactor w u := by
    intro n
    obtain ⟨r₀, ⟨hr₀_lang, hr₀_rs⟩, hr₀_uniq⟩ := hrs n
    have hrev_iff := isRightSpecialFactor_iff_isLeftSpecialFactor_reverse hw.1
    have hlang_rev : ∀ u, u ∈ InfiniteWord.oneSidedLanguageOfLength w n →
        u.reverse ∈ InfiniteWord.oneSidedLanguageOfLength w n := fun u hu ↦
      mem_oneSidedLanguageOfLength_iff_factors.mpr
        ⟨hw.1 u (mem_oneSidedLanguageOfLength_iff_factors.mp hu).1,
          by rw [List.length_reverse, InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu]⟩
    refine ⟨r₀.reverse, ⟨hlang_rev r₀ hr₀_lang, (hrev_iff r₀).mp hr₀_rs⟩,
      fun u ⟨hu_lang, hu_ls⟩ ↦ ?_⟩
    have hur_rs : IsRightSpecialFactor w u.reverse := by
      rw [hrev_iff, List.reverse_reverse]; exact hu_ls
    simpa using congrArg List.reverse (hr₀_uniq u.reverse ⟨hlang_rev u hu_lang, hur_rs⟩)
  exact isEpisturmianArWord_of_complexity_and_unique_special hd hcomp hrs hls

/-- Equivalence between strict episturmian words and substitutional Arnoux–Rauzy episturmian
words over `Fin d` (`2 ≤ d`). -/
theorem isStrictEpisturmianWord_iff_isEpisturmianArWord {d : ℕ} (hd : 2 ≤ d)
    {w : ℕ → Fin d} :
    IsStrictEpisturmianWord w ↔ IsEpisturmianArWord w :=
  ⟨fun h ↦ h.isEpisturmianArWord hd, fun h ↦ h.isStrictEpisturmianWord hd⟩

/-- Combinatorial characterization of ternary Arnoux–Rauzy words: `w : ℕ → Fin 3` is an
Arnoux–Rauzy word if and only if its complexity is `2 * n + 1` and it admits a unique
right-special and a unique left-special factor of each length `n`. -/
theorem isArnouxRauzyWord_iff_complexity_and_unique_special {w : ℕ → Fin 3} :
    IsArnouxRauzyWord w ↔
      (∀ n : ℕ, InfiniteWord.oneSidedComplexity w n = 2 * n + 1) ∧
      (∀ n : ℕ, ∃! u, u ∈ InfiniteWord.oneSidedLanguageOfLength w n ∧ IsRightSpecialFactor w u) ∧
      (∀ n : ℕ, ∃! u, u ∈ InfiniteWord.oneSidedLanguageOfLength w n ∧ IsLeftSpecialFactor w u) := by
  constructor
  · intro hw
    have hstrict := hw.isStrictEpisturmianWord
    refine ⟨hstrict.oneSidedComplexity_eq (by decide), fun n ↦ (hstrict.2 n).1, fun n ↦ ?_⟩
    obtain ⟨r₀, ⟨hr₀_lang, hr₀_rs⟩, hr₀_uniq⟩ := (hstrict.2 n).1
    have hrev_iff := isRightSpecialFactor_iff_isLeftSpecialFactor_reverse hstrict.1
    have hlang_rev : ∀ u, u ∈ InfiniteWord.oneSidedLanguageOfLength w n →
        u.reverse ∈ InfiniteWord.oneSidedLanguageOfLength w n := fun u hu ↦
      mem_oneSidedLanguageOfLength_iff_factors.mpr
        ⟨hstrict.1 u (mem_oneSidedLanguageOfLength_iff_factors.mp hu).1,
          by rw [List.length_reverse, InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu]⟩
    refine ⟨r₀.reverse, ⟨hlang_rev r₀ hr₀_lang, (hrev_iff r₀).mp hr₀_rs⟩,
      fun u ⟨hu_lang, hu_ls⟩ ↦ ?_⟩
    have hur_rs : IsRightSpecialFactor w u.reverse := by
      rw [hrev_iff, List.reverse_reverse]; exact hu_ls
    simpa using congrArg List.reverse (hr₀_uniq u.reverse ⟨hlang_rev u hu_lang, hur_rs⟩)
  · rintro ⟨hcomp, hrs, hls⟩
    obtain ⟨w₀, hw₀, hfac⟩ := isEpisturmianArWord_of_complexity_and_unique_special (by decide)
      hcomp hrs hls
    exact ⟨w₀, isStandardArnouxRauzyWord_iff.mpr hw₀, hfac⟩

end BackwardDesubstitution

/-! ### 2. Uniqueness of Standard Word and Directive Sequence -/

section DirectiveUniqueness

private lemma arSub_first_unique_of_factors_eq {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {s₁ s₂ : ℕ → (Fin d → List (Fin d))} (hs₁ : IsArDirectiveSeq s₁) (hs₂ : IsArDirectiveSeq s₂)
    (hfac : InfiniteWord.oneSidedWordFactors (standardWordOfDirective s₁) =
      InfiniteWord.oneSidedWordFactors (standardWordOfDirective s₂)) :
    s₁ 0 = s₂ 0 := by
  obtain ⟨i₁, hi₁⟩ := hs₁.1 0
  obtain ⟨i₂, hi₂⟩ := hs₂.1 0
  rw [← hi₁, ← hi₂]
  congr 1
  by_contra hne
  have hst₁ := isStrictEpisturmianWord_standardWordOfDirective hd hs₁
  set w₁ := standardWordOfDirective s₁
  set w₂ := standardWordOfDirective s₂
  have hw₁_eq : w₁ = evalSubInf (arSub i₁) (standardWordOfDirective (fun n ↦ s₁ (n + 1))) := by
    dsimp only [w₁]; rw [standardWordOfDirective_eq_evalSubInf_shift hd hs₁, ← hi₁]
  have hw₂_eq : w₂ = evalSubInf (arSub i₂) (standardWordOfDirective (fun n ↦ s₂ (n + 1))) := by
    dsimp only [w₂]; rw [standardWordOfDirective_eq_evalSubInf_shift hd hs₂, ← hi₂]
  have hi₁_ext : ∀ a : Fin d, [i₁, a] ∈ InfiniteWord.oneSidedWordFactors w₁ := by
    have hpair_r : [i₁] ∈ InfiniteWord.oneSidedLanguageOfLength w₁ 1 := by
      refine InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr ⟨0, ?_⟩
      rw [InfiniteWord.infSlice_one, hw₁_eq, evalSubInf_arSub_zero]
    have hi₁_rs : IsRightSpecialFactor w₁ [i₁] := by
      have h0 : (evalSub (arSub i₁) [] ++ [i₁]) = [i₁] := rfl
      rw [hw₁_eq, ← h0]
      refine (isRightSpecialFactor_evalSubInf_arSub_iff i₁ _ []).mpr ?_
      have hstrict' := isStrictEpisturmianWord_standardWordOfDirective hd hs₁.shift
      obtain ⟨r₀, ⟨hr₀_lang, hr₀_rs⟩, _⟩ := (hstrict'.2 0).1
      have hr₀_eq : r₀ = [] := List.eq_nil_of_length_eq_zero
        (InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hr₀_lang)
      exact hr₀_eq ▸ hr₀_rs
    exact (hst₁.2 1).2 [i₁] hpair_r hi₁_rs
  have h11 : [i₁, i₁] ∈ InfiniteWord.oneSidedWordFactors w₂ := by rw [← hfac]; exact hi₁_ext i₁
  rw [hw₂_eq] at h11
  rcases eq_or_eq_of_pair_mem_oneSidedWordFactors_evalSubInf_arSub i₂ _ h11 with h | h
  · exact hne h
  · exact hne h

private lemma factors_shift_eq_of_factors_eq {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {s₁ s₂ : ℕ → (Fin d → List (Fin d))} (hs₁ : IsArDirectiveSeq s₁) (hs₂ : IsArDirectiveSeq s₂)
    (hfac : InfiniteWord.oneSidedWordFactors (standardWordOfDirective s₁) =
      InfiniteWord.oneSidedWordFactors (standardWordOfDirective s₂)) :
    InfiniteWord.oneSidedWordFactors (standardWordOfDirective (fun n ↦ s₁ (n + 1))) =
      InfiniteWord.oneSidedWordFactors (standardWordOfDirective (fun n ↦ s₂ (n + 1))) := by
  have hs0 : s₁ 0 = s₂ 0 := arSub_first_unique_of_factors_eq hd hs₁ hs₂ hfac
  obtain ⟨i, hi⟩ := hs₁.1 0
  have hs₁0 : s₁ 0 = arSub i := hi.symm
  have hs₂0 : s₂ 0 = arSub i := hs0.symm.trans hs₁0
  have hw₁_eq : standardWordOfDirective s₁ =
      evalSubInf (arSub i) (standardWordOfDirective (fun n ↦ s₁ (n + 1))) := by
    rw [standardWordOfDirective_eq_evalSubInf_shift hd hs₁, hs₁0]
  have hw₂_eq : standardWordOfDirective s₂ =
      evalSubInf (arSub i) (standardWordOfDirective (fun n ↦ s₂ (n + 1))) := by
    rw [standardWordOfDirective_eq_evalSubInf_shift hd hs₂, hs₂0]
  rw [hw₁_eq, hw₂_eq] at hfac
  ext u
  rw [← evalSub_arSub_append_singleton_mem_oneSidedWordFactors_evalSubInf_iff i _ u,
    ← evalSub_arSub_append_singleton_mem_oneSidedWordFactors_evalSubInf_iff i _ u, hfac]

/-- Two Arnoux–Rauzy directive sequences (`2 ≤ d`) generating standard words with the same factor
language must be equal. -/
theorem eq_of_isArDirectiveSeq_of_oneSidedWordFactors_eq {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {s₁ s₂ : ℕ → (Fin d → List (Fin d))} (hs₁ : IsArDirectiveSeq s₁) (hs₂ : IsArDirectiveSeq s₂)
    (hfac : InfiniteWord.oneSidedWordFactors (standardWordOfDirective s₁) =
      InfiniteWord.oneSidedWordFactors (standardWordOfDirective s₂)) :
    s₁ = s₂ := by
  funext n
  suffices h : ∀ (n : ℕ) (t₁ t₂ : ℕ → (Fin d → List (Fin d))),
      IsArDirectiveSeq t₁ → IsArDirectiveSeq t₂ →
      InfiniteWord.oneSidedWordFactors (standardWordOfDirective t₁) =
        InfiniteWord.oneSidedWordFactors (standardWordOfDirective t₂) →
      t₁ n = t₂ n from h n s₁ s₂ hs₁ hs₂ hfac
  intro m
  induction m with
  | zero => exact fun t₁ t₂ ht₁ ht₂ hf ↦ arSub_first_unique_of_factors_eq hd ht₁ ht₂ hf
  | succ m ih =>
    intro t₁ t₂ ht₁ ht₂ hf
    exact ih (fun k ↦ t₁ (k + 1)) (fun k ↦ t₂ (k + 1)) ht₁.shift ht₂.shift
      (factors_shift_eq_of_factors_eq hd ht₁ ht₂ hf)

/-- Two standard episturmian words over `Fin d` (`2 ≤ d`) with the same set of factors are equal. -/
theorem eq_of_isStandardEpisturmianWord_of_oneSidedWordFactors_eq {d : ℕ} (hd : 2 ≤ d)
    {w₁ w₂ : ℕ → Fin d} (hw₁ : IsStandardEpisturmianWord w₁) (hw₂ : IsStandardEpisturmianWord w₂)
    (hfac : InfiniteWord.oneSidedWordFactors w₁ = InfiniteWord.oneSidedWordFactors w₂) :
    w₁ = w₂ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨s₁, hs₁, ht₁⟩ := isStandardEpisturmianWord_iff.mp hw₁
  obtain ⟨s₂, hs₂, ht₂⟩ := isStandardEpisturmianWord_iff.mp hw₂
  rw [eq_standardWordOfDirective_of_tendstoFiniteWords hd hs₁ (ht₁ ⟨0, by omega⟩),
    eq_standardWordOfDirective_of_tendstoFiniteWords hd hs₂ (ht₂ ⟨0, by omega⟩)] at hfac ⊢
  rw [eq_of_isArDirectiveSeq_of_oneSidedWordFactors_eq hd hs₁ hs₂ hfac]

/-- Every Arnoux–Rauzy episturmian word over `Fin d` (`2 ≤ d`) has a unique associated standard
episturmian word `w₀` with the same factor language. -/
theorem existsUnique_standardEpisturmianWord_of_isEpisturmianArWord {d : ℕ} (hd : 2 ≤ d)
    {w : ℕ → Fin d} (hw : IsEpisturmianArWord w) :
    ∃! w₀ : ℕ → Fin d, IsStandardEpisturmianWord w₀ ∧
      InfiniteWord.oneSidedWordFactors w = InfiniteWord.oneSidedWordFactors w₀ := by
  obtain ⟨w₀, hw₀, hfac⟩ := isEpisturmianArWord_iff.mp hw
  exact ⟨w₀, ⟨hw₀, hfac⟩, fun w₁ ⟨hw₁, hfac₁⟩ ↦
    eq_of_isStandardEpisturmianWord_of_oneSidedWordFactors_eq hd hw₁ hw₀ (hfac₁.symm.trans hfac)⟩

/-- Every Arnoux–Rauzy episturmian word over `Fin d` (`2 ≤ d`) has a unique associated Arnoux–Rauzy
directive sequence `s`. -/
theorem existsUnique_arDirectiveSeq_of_isEpisturmianArWord {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {w : ℕ → Fin d} (hw : IsEpisturmianArWord w) :
    ∃! s : ℕ → (Fin d → List (Fin d)), IsArDirectiveSeq s ∧
      InfiniteWord.oneSidedWordFactors w =
        InfiniteWord.oneSidedWordFactors (standardWordOfDirective s) := by
  obtain ⟨w₀, hw₀, hfac⟩ := isEpisturmianArWord_iff.mp hw
  obtain ⟨s, hs, ht⟩ := isStandardEpisturmianWord_iff.mp hw₀
  have heq := eq_standardWordOfDirective_of_tendstoFiniteWords hd hs (ht ⟨0, by omega⟩)
  exact ⟨s, ⟨hs, heq ▸ hfac⟩, fun s' ⟨hs', hfac'⟩ ↦
    eq_of_isArDirectiveSeq_of_oneSidedWordFactors_eq hd hs' hs (hfac'.symm.trans (heq ▸ hfac))⟩

/-- Every ternary Arnoux–Rauzy word has a unique associated standard Arnoux–Rauzy word `w₀` with
the same factor language. -/
theorem existsUnique_standardArnouxRauzyWord_of_isArnouxRauzyWord {w : ℕ → Fin 3}
    (hw : IsArnouxRauzyWord w) :
    ∃! w₀ : ℕ → Fin 3, IsStandardArnouxRauzyWord w₀ ∧
      InfiniteWord.oneSidedWordFactors w = InfiniteWord.oneSidedWordFactors w₀ := by
  obtain ⟨w₀, hw₀, hfac⟩ := isArnouxRauzyWord_iff.mp hw
  exact ⟨w₀, ⟨hw₀, hfac⟩, fun w₁ ⟨hw₁, hfac₁⟩ ↦
    eq_of_isStandardEpisturmianWord_of_oneSidedWordFactors_eq (by decide)
      (isStandardArnouxRauzyWord_iff.mp hw₁) (isStandardArnouxRauzyWord_iff.mp hw₀)
      (hfac₁.symm.trans hfac)⟩

/-- Every ternary Arnoux–Rauzy word has a unique associated Arnoux–Rauzy directive sequence `s`. -/
theorem existsUnique_arDirectiveSeq_of_isArnouxRauzyWord {w : ℕ → Fin 3}
    (hw : IsArnouxRauzyWord w) :
    ∃! s : ℕ → (Fin 3 → List (Fin 3)), IsArDirectiveSeq s ∧
      InfiniteWord.oneSidedWordFactors w =
        InfiniteWord.oneSidedWordFactors (standardWordOfDirective s) := by
  obtain ⟨w₀, hw₀, hfac⟩ := isArnouxRauzyWord_iff.mp hw
  exact existsUnique_arDirectiveSeq_of_isEpisturmianArWord (by decide)
    (isEpisturmianArWord_iff.mpr ⟨w₀, isStandardArnouxRauzyWord_iff.mp hw₀, hfac⟩)

end DirectiveUniqueness

end Papers.arxiv_2102_02497
end

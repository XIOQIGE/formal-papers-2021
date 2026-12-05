module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gerhard Ramharter and Luca Q. Zamboni, "Continuants with equal values, a combinatorial approach",
arXiv:2105.09000 (v1, 2021), https://arxiv.org/abs/2105.09000.
Original paper copyright (c) 2021 Gerhard Ramharter and Luca Q. Zamboni, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_09000.Preliminaries

/-!
# Unbounded Continuant Multiplicity on Lacunary Alphabets (`arXiv:2105.09000`)

Final inductive sequence construction and main theorems for Gerhard Ramharter and Luca Q. Zamboni,
*"Continuants with equal values, a combinatorial approach"* (`arXiv:2105.09000`, `v1`):
equipartitioned word multiplicities, distinctness of lacunary alphabets, admissibility condition
``, asymptotic lower bound `` and `Filter.liminf` estimate on
`abelianRevClass` vs. `distinctContinuantCount`, the inductive unbounded-multiplicity sequence,
the main theorems (`main_theorem_lacunary`, `main_theorem_full_alphabet`,
`infinite_lacunaryAlphabets_unbounded_multiplicity`,
`infinite_strictlyLacunaryAlphabets_unbounded_multiplicity`), the `Finset ℕ` equivalence for
`GenContFract.ExactContinuantMultiplicityConjecture`, and intended-domain non-vacuity witnesses.

## Main declarations

- **Equipartition counts, alphabet distinctness & class upper bound**: `equipartitionWord_count`,
  `strictMonoOn_card_lacunaryFinset`, `injOn_lacunaryFinset`, `card_wordPerms_le_card_pow`.
- **Admissibility & asymptotic ratio bounds (``, ``)**:
  `IsAdmissibleAlphabet`, `isAdmissibleAlphabet_def`, `isAdmissibleAlphabet_iff`,
  `exists_threshold_isAdmissibleAlphabet`, `rpow_distinctContinuantCount_lt`,
  `eventually_HVal_pow_lt_abelianRevClass_div_distinctContinuantCount`,
  `eventually_distinctContinuantCount_mul_HVal_pow_lt_abelianRevClass`,
  `isCoboundedUnder_ge_abelianRevClass_div_distinctContinuantCount_rpow`,
  `HVal_le_liminf_abelianRevClass_div_distinctContinuantCount_rpow`.
- **Main unbounded-multiplicity theorems**:
  `exists_word_lt_continuantMultiplicity_of_isAdmissibleAlphabet`,
  `exists_word_seq_tendsto_continuantMultiplicity_of_isAdmissibleAlphabet`,
  `main_theorem_lacunary`, `main_theorem_full_alphabet`,
  `infinite_lacunaryAlphabets_unbounded_multiplicity`,
  `infinite_strictlyLacunaryAlphabets_unbounded_multiplicity`.
- **Open conjecture equivalence & non-vacuity witnesses**:
  `exactContinuantMultiplicityConjecture_iff_finset`, `lacunary_strict_prefix_nonvacuous`,
  `continuant_multiplicity_two_witness`.

## Source correspondence

- `main.tex` (lines 141–152, 218–221): uniform Parikh
  multiplicity `m` (`equipartitionWord_count`) and upper Stirling bound on
  `(P(A, p)) ^ (1 / m)` (`rpow_distinctContinuantCount_lt`).
- `main.tex` (lines 234–276, ``, ``):
  admissible alphabets (`IsAdmissibleAlphabet`, `exists_threshold_isAdmissibleAlphabet`),
  asymptotic ratio lower bound ``
  (`eventually_HVal_pow_lt_abelianRevClass_div_distinctContinuantCount`,
  `eventually_distinctContinuantCount_mul_HVal_pow_lt_abelianRevClass`), and `liminf` lower bound
  (`HVal_le_liminf_abelianRevClass_div_distinctContinuantCount_rpow`).
- `main.tex` (lines 36–37, 77–87, 277–298): single-step
  pigeonhole witness (`exists_word_lt_continuantMultiplicity_of_isAdmissibleAlphabet`), inductive
  sequence construction (`exists_word_seq_tendsto_continuantMultiplicity_of_isAdmissibleAlphabet`),
  main theorem on lacunary alphabets (`main_theorem_lacunary`), full-alphabet specialization
  `b₁ = t = l = 1` (`main_theorem_full_alphabet`), and infinite families of distinct lacunary
  alphabets (`infinite_lacunaryAlphabets_unbounded_multiplicity`,
  `infinite_strictlyLacunaryAlphabets_unbounded_multiplicity`).
- `main.tex` (lines 308–309): equivalence between
  `GenContFract.ExactContinuantMultiplicityConjecture` and `Finset ℕ` alphabets
  (`exactContinuantMultiplicityConjecture_iff_finset`).

## Formalization Notes

None (all results in this file rely on ``/`` and asymptotic Stirling
estimates, which hold strictly on the intended regime; see
`README.md#formalization-notes` for the single boundary-equality note on ``).
-/

public section

namespace Papers.arxiv_2105_09000

open Filter Set
open scoped Topology

/-! ### 1. Equipartition Counts, Alphabet Distinctness, and Class Upper Bound -/

section AlphabetCombinatorics

private lemma count_flatMap_replicate_eq {α : Type*} [DecidableEq α] {d : ℕ} {a : Fin d → α}
    (ha : Function.Injective a) (m : ℕ) (x : α) :
    ∀ {L : List (Fin d)}, L.Nodup →
      (L.flatMap fun i ↦ List.replicate m (a i)).count x = if ∃ i ∈ L, a i = x then m else 0
  | [], _ => by simp
  | j :: tl, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := count_flatMap_replicate_eq ha m x hnd.2
    rw [List.flatMap_cons, List.count_append, ih]
    by_cases hxj : a j = x
    · have hnot : ¬ ∃ i ∈ tl, a i = x := by
        rintro ⟨i, hi, hxi⟩
        exact hnd.1 ((ha (hxi.trans hxj.symm)) ▸ hi)
      simp [hxj, hnot]
    · have hc0 : (List.replicate m (a j)).count x = 0 :=
        List.count_eq_zero.mpr fun hmem ↦ hxj (List.mem_replicate.mp hmem).2.symm
      simp [hc0, hxj]

/-- In `equipartitionWord b l s m`, each element of `lacunaryFinset b l s` occurs with exact
multiplicity `m`, and no other digit occurs (`hb_mono` and `hb_le` ensure all alphabet letters are
distinct). -/
theorem equipartitionWord_count {t : ℕ} {b : Fin t → ℕ} {l s m x : ℕ}
    (hb_mono : StrictMono b) (hb_le : ∀ i, b i ≤ l) :
    (equipartitionWord b l s m).count x = if x ∈ lacunaryFinset b l s then m else 0 := by
  have hinj : Function.Injective (fun i : Fin (s - l + t) ↦ lacunaryEnum b l i.1) :=
    (strictMono_lacunaryEnum hb_mono hb_le).injective.comp Fin.val_injective
  have heqv : (∃ i ∈ List.finRange (s - l + t), lacunaryEnum b l i.1 = x) ↔
      x ∈ lacunaryFinset b l s := by
    rw [mem_lacunaryFinset_iff_exists_lacunaryEnum]
    constructor
    · rintro ⟨i, _, hi⟩; exact ⟨i.1, i.isLt, hi⟩
    · rintro ⟨i, hi, hix⟩; exact ⟨⟨i, hi⟩, List.mem_finRange _, hix⟩
  simp only [equipartitionWord_def, count_flatMap_replicate_eq hinj m x (List.nodup_finRange _),
    heqv]

/-- For fixed strictly monotone `b` bounded by `l`, `s ↦ (lacunaryFinset b l s).card` is strictly
increasing on `Set.Ici l`. -/
theorem strictMonoOn_card_lacunaryFinset {t l : ℕ} {b : Fin t → ℕ} (hb_mono : StrictMono b)
    (hb_le : ∀ i, b i ≤ l) :
    StrictMonoOn (fun s ↦ (lacunaryFinset b l s).card) (Set.Ici l) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have h1 : l ≤ s₁ := hs₁
  have h2 : l ≤ s₂ := hs₂
  dsimp only
  rw [card_lacunaryFinset_eq hb_mono hb_le, card_lacunaryFinset_eq hb_mono hb_le]
  omega

/-- Distinct upper endpoints `s ≥ l` yield distinct lacunary alphabets `lacunaryFinset b l s`. -/
theorem injOn_lacunaryFinset {t l : ℕ} {b : Fin t → ℕ} (hb_mono : StrictMono b)
    (hb_le : ∀ i, b i ≤ l) :
    Set.InjOn (fun s ↦ lacunaryFinset b l s) (Set.Ici l) :=
  fun _ hs₁ _ hs₂ heq ↦ (strictMonoOn_card_lacunaryFinset hb_mono hb_le).injOn hs₁ hs₂
    (congrArg Finset.card heq)

/-- Elementary word-counting upper bound: if every letter of `w : List α` lies in `A : Finset α`,
then `|(GenContFract.wordPerms w)| ≤ A.card ^ w.length`. -/
theorem card_wordPerms_le_card_pow {α : Type*} [DecidableEq α] {w : List α} {A : Finset α}
    (hw : ∀ x ∈ w, x ∈ A) :
    (GenContFract.wordPerms w).card ≤ A.card ^ w.length := by
  let Aopt : Finset (Option α) := A.map ⟨some, Option.some_injective α⟩
  let tgt : Finset (Fin w.length → Option α) := Fintype.piFinset fun _ : Fin w.length ↦ Aopt
  have hle : (GenContFract.wordPerms w).card ≤ tgt.card := by
    refine Finset.card_le_card_of_injOn (fun v (i : Fin w.length) ↦ v[i.1]?) ?_ ?_
    · intro v hv
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      have hv_len : v.length = w.length := GenContFract.length_eq_of_mem_wordPerms hv
      have hi_v : i.1 < v.length := hv_len.symm ▸ i.isLt
      dsimp only
      rw [List.getElem?_eq_getElem hi_v]
      refine Finset.mem_map.mpr ⟨v[i.1], hw _ ?_, rfl⟩
      exact (GenContFract.mem_wordPerms.mp hv).subset (List.getElem_mem hi_v)
    · intro v₁ hv₁ v₂ hv₂ heq
      have hl₁ : v₁.length = w.length := GenContFract.length_eq_of_mem_wordPerms hv₁
      have hl₂ : v₂.length = w.length := GenContFract.length_eq_of_mem_wordPerms hv₂
      refine List.ext_getElem? fun n ↦ ?_
      by_cases hn : n < w.length
      · exact congrFun heq ⟨n, hn⟩
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hcard : tgt.card = A.card ^ w.length := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, Finset.card_map]
  exact hle.trans_eq hcard

end AlphabetCombinatorics

/-! ### 2. Admissible Alphabets (``) and Asymptotic Ratio Bounds (``) -/

section AdmissibilityAndRatio

/-- Admissibility condition for a lacunary alphabet `lacunaryFinset b l s` in Ramharter–Zamboni:
`t ≤ l < s`, `s0Threshold t l ≤ s`, and `1 < HVal t l s` (``). -/
def IsAdmissibleAlphabet (t l s : ℕ) : Prop :=
  t ≤ l ∧ l < s ∧ s0Threshold t l ≤ s ∧ 1 < HVal t l s

/-- Definitional formula for `IsAdmissibleAlphabet`. -/
theorem isAdmissibleAlphabet_def (t l s : ℕ) :
    IsAdmissibleAlphabet t l s =
      (t ≤ l ∧ l < s ∧ s0Threshold t l ≤ s ∧ 1 < HVal t l s) := by rfl

/-- Characterization of `IsAdmissibleAlphabet`. -/
@[simp, grind =]
theorem isAdmissibleAlphabet_iff {t l s : ℕ} :
    IsAdmissibleAlphabet t l s ↔
      t ≤ l ∧ l < s ∧ s0Threshold t l ≤ s ∧ 1 < HVal t l s := by rfl

/-- For every `t ≤ l`, there exists a threshold `S₀ > max l (s0Threshold t l)` such that
`IsAdmissibleAlphabet t l s` holds for all `s ≥ S₀`. -/
theorem exists_threshold_isAdmissibleAlphabet (t l : ℕ) (htl : t ≤ l) :
    ∃ S₀ : ℕ, max l (s0Threshold t l) < S₀ ∧ ∀ s ≥ S₀, IsAdmissibleAlphabet t l s := by
  obtain ⟨S₀, hS₀, hH⟩ := exists_HVal_gt_one t l htl
  exact ⟨S₀, hS₀, fun s hs ↦ ⟨htl, (le_max_left _ _).trans_lt (hS₀.trans_le hs),
    (le_max_right _ _).trans (hS₀.le.trans hs), hH s hs⟩⟩

/-- Explicit `12 / 11` Stirling upper bound for
`(distinctContinuantCount (equipartitionWord b l s m)) ^ (1 / m)` when `m ≥ m0Threshold s`. -/
theorem rpow_distinctContinuantCount_lt {t : ℕ} {b : Fin t → ℕ} {l s m : ℕ}
    (hb_mono : StrictMono b) (hb_pos : ∀ i, 1 ≤ b i) (hb_le : ∀ i, b i ≤ l)
    (hls : l < s) (hm : m0Threshold s ≤ m) :
    (GenContFract.distinctContinuantCount (equipartitionWord b l s m) : ℝ) ^ (1 / (m : ℝ)) <
        (100 / 99 : ℝ) * ((s + 1).factorial : ℝ) ∧
      (100 / 99 : ℝ) * ((s + 1).factorial : ℝ) <
        (100 / 99 : ℝ) * (12 / 11 : ℝ) * Real.exp (-((s : ℝ) + 1)) * ((s : ℝ) + 1) ^ (s + 1) *
          Real.sqrt (2 * Real.pi * ((s : ℝ) + 1)) := by
  have hm1 : 1 ≤ m := (one_le_m0Threshold s).trans hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hineq5 := distinctContinuantCount_lt_ineq5 hb_mono hb_pos hb_le hls hm
  have hrpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hineq5 (by positivity : (0 : ℝ) < 1 / (m : ℝ))
  have hbase : 0 ≤ (100 / 99 : ℝ) * ((s + 1).factorial : ℝ) := by positivity
  rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hbase, mul_one_div_cancel hm_pos.ne',
    Real.rpow_one] at hrpow
  have hstirl := mul_lt_mul_of_pos_left
    (factorial_lt_twelve_div_eleven_stirling (by omega : 1 ≤ s + 1))
    (by norm_num : (0 : ℝ) < 100 / 99)
  have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hstirl
  exact ⟨hrpow, hstirl.trans_eq (by ring)⟩

/-- **Asymptotic multiplicity-ratio lower bound (``)**: for any `t ≤ l < s` with
`s0Threshold t l ≤ s` and valid prefix `b`,
`(HVal t l s) ^ m < |abelianRevClass (equipartitionWord b l s m)| / distinctContinuantCount ...`
for all sufficiently large `m`. -/
theorem eventually_HVal_pow_lt_abelianRevClass_div_distinctContinuantCount
    {t l s : ℕ} (htl : t ≤ l) (hls : l < s) (hs0 : s0Threshold t l ≤ s)
    {b : Fin t → ℕ} (hb_mono : StrictMono b) (hb_pos : ∀ i, 1 ≤ b i) (hb_le : ∀ i, b i ≤ l) :
    ∀ᶠ m : ℕ in atTop,
      (HVal t l s) ^ m <
        ((GenContFract.abelianRevClass (equipartitionWord b l s m)).card : ℝ) /
          (GenContFract.distinctContinuantCount (equipartitionWord b l s m) : ℝ) := by
  filter_upwards [eventually_HVal_pow_lt_factorial_ratio htl hls hs0,
    eventually_ge_atTop (m0Threshold s)] with m hfac hm0
  let w := equipartitionWord b l s m
  have hN_ge : (((s - l + t) * m).factorial : ℝ) / (2 * ((m.factorial : ℝ) ^ (s - l + t))) ≤
      ((GenContFract.abelianRevClass w).card : ℝ) :=
    card_abelianRevClass_equipartitionWord_ge hb_mono hb_le
  have hP_lt : (GenContFract.distinctContinuantCount w : ℝ) <
      ((100 / 99 : ℝ) * ((s + 1).factorial : ℝ)) ^ m :=
    distinctContinuantCount_lt_ineq5 hb_mono hb_pos hb_le hls hm0
  have hP_pos : (0 : ℝ) < GenContFract.distinctContinuantCount w :=
    Nat.cast_pos.mpr (GenContFract.one_le_distinctContinuantCount w)
  have hnum_pos : (0 : ℝ) <
      (((s - l + t) * m).factorial : ℝ) / (2 * ((m.factorial : ℝ) ^ (s - l + t))) := by
    positivity
  have hdiv_lt : ((((s - l + t) * m).factorial : ℝ) / (2 * ((m.factorial : ℝ) ^ (s - l + t)))) /
        (((100 / 99 : ℝ) * ((s + 1).factorial : ℝ)) ^ m) <
      ((GenContFract.abelianRevClass w).card : ℝ) /
        (GenContFract.distinctContinuantCount w : ℝ) :=
    (div_lt_div_of_pos_left hnum_pos hP_pos hP_lt).trans_le
      (div_le_div_of_nonneg_right hN_ge hP_pos.le)
  exact hfac.trans hdiv_lt

/-- Multiplicative form of ``: eventually
`distinctContinuantCount (equipartitionWord b l s m) * (HVal t l s) ^ m < |abelianRevClass ...|`. -/
theorem eventually_distinctContinuantCount_mul_HVal_pow_lt_abelianRevClass
    {t l s : ℕ} (htl : t ≤ l) (hls : l < s) (hs0 : s0Threshold t l ≤ s)
    {b : Fin t → ℕ} (hb_mono : StrictMono b) (hb_pos : ∀ i, 1 ≤ b i) (hb_le : ∀ i, b i ≤ l) :
    ∀ᶠ m : ℕ in atTop,
      (GenContFract.distinctContinuantCount (equipartitionWord b l s m) : ℝ) * (HVal t l s) ^ m <
        ((GenContFract.abelianRevClass (equipartitionWord b l s m)).card : ℝ) := by
  filter_upwards
    [eventually_HVal_pow_lt_abelianRevClass_div_distinctContinuantCount
      htl hls hs0 hb_mono hb_pos hb_le] with m hm
  have hP_pos : (0 : ℝ) <
      GenContFract.distinctContinuantCount (equipartitionWord b l s m) :=
    Nat.cast_pos.mpr (GenContFract.one_le_distinctContinuantCount _)
  rwa [lt_div_iff₀ hP_pos, mul_comm] at hm

/-- Coboundedness guard ensuring `Filter.liminf` of `(N(A, p) / P(A, p)) ^ (1 / m)` is finite. -/
theorem isCoboundedUnder_ge_abelianRevClass_div_distinctContinuantCount_rpow
    {t l s : ℕ} {b : Fin t → ℕ} (hb_mono : StrictMono b) (hb_le : ∀ i, b i ≤ l) :
    IsCoboundedUnder (· ≥ ·) atTop (fun m : ℕ ↦
      (((GenContFract.abelianRevClass (equipartitionWord b l s m)).card : ℝ) /
        (GenContFract.distinctContinuantCount (equipartitionWord b l s m) : ℝ)) ^
          (1 / (m : ℝ))) := by
  let d : ℕ := s - l + t
  let B : ℝ := max 1 ((d : ℝ) ^ d)
  refine isCoboundedUnder_ge_of_eventually_le atTop (x := B) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm1
  let w := equipartitionWord b l s m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hP_ge1 : (1 : ℝ) ≤ GenContFract.distinctContinuantCount w :=
    Nat.one_le_cast.mpr (GenContFract.one_le_distinctContinuantCount w)
  have hN_le_perms : (GenContFract.abelianRevClass w).card ≤ (GenContFract.wordPerms w).card := by
    rw [GenContFract.abelianRevClass_def]
    exact Finset.card_image_le
  have hperms_le : (GenContFract.wordPerms w).card ≤ d ^ (d * m) := by
    calc (GenContFract.wordPerms w).card
        ≤ (lacunaryFinset b l s).card ^ w.length :=
          card_wordPerms_le_card_pow fun _ hx ↦ mem_lacunaryFinset_of_mem_equipartitionWord hx
      _ = d ^ (d * m) := by
          rw [card_lacunaryFinset_eq hb_mono hb_le, length_equipartitionWord]
  have hratio_le : ((GenContFract.abelianRevClass w).card : ℝ) /
        (GenContFract.distinctContinuantCount w : ℝ) ≤ B ^ m := by
    calc ((GenContFract.abelianRevClass w).card : ℝ) /
          (GenContFract.distinctContinuantCount w : ℝ)
        ≤ ((GenContFract.abelianRevClass w).card : ℝ) := div_le_self (by positivity) hP_ge1
      _ ≤ (d : ℝ) ^ (d * m) := by exact_mod_cast hN_le_perms.trans hperms_le
      _ = ((d : ℝ) ^ d) ^ m := by rw [pow_mul]
      _ ≤ B ^ m := pow_le_pow_left₀ (by positivity) (le_max_right _ _) m
  have hr := Real.rpow_le_rpow (by positivity) hratio_le (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  rwa [← Real.rpow_natCast B m, ← Real.rpow_mul hB_nn, mul_one_div_cancel hm_pos.ne',
    Real.rpow_one] at hr

/-- **Asymptotic `m`-th root `liminf` bound (`main.tex` lines 239–260)**: for `t ≤ l < s` with
`s0Threshold t l ≤ s` and valid prefix `b`,
`HVal t l s ≤ Filter.liminf (fun m ↦ (N(A, p) / P(A, p)) ^ (1 / m)) Filter.atTop`. -/
theorem HVal_le_liminf_abelianRevClass_div_distinctContinuantCount_rpow
    {t l s : ℕ} (htl : t ≤ l) (hls : l < s) (hs0 : s0Threshold t l ≤ s)
    {b : Fin t → ℕ} (hb_mono : StrictMono b) (hb_pos : ∀ i, 1 ≤ b i) (hb_le : ∀ i, b i ≤ l) :
    HVal t l s ≤ liminf (fun m : ℕ ↦
      (((GenContFract.abelianRevClass (equipartitionWord b l s m)).card : ℝ) /
        (GenContFract.distinctContinuantCount (equipartitionWord b l s m) : ℝ)) ^
          (1 / (m : ℝ))) atTop := by
  refine le_liminf_of_le
    (isCoboundedUnder_ge_abelianRevClass_div_distinctContinuantCount_rpow hb_mono hb_le) ?_
  filter_upwards
    [eventually_HVal_pow_lt_abelianRevClass_div_distinctContinuantCount
      htl hls hs0 hb_mono hb_pos hb_le, eventually_ge_atTop 1] with m hm hm1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hH_nn : 0 ≤ HVal t l s := (HVal_pos hls).le
  have hr := Real.rpow_lt_rpow (pow_nonneg hH_nn m) hm (by positivity : (0 : ℝ) < 1 / (m : ℝ))
  rw [← Real.rpow_natCast (HVal t l s) m, ← Real.rpow_mul hH_nn,
    mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hr
  exact hr.le

end AdmissibilityAndRatio

/-! ### 3. Inductive Sequence Construction and Main Theorems -/

section MainTheorems

/-- Single-step pigeonhole construction (`main.tex` lines 277–294): on any admissible alphabet
`lacunaryFinset b l s`, for any multiplicity bound `μ₀` and minimum block size `mMin`, there exist
`m ≥ max 1 mMin` and a permutation `v` of `equipartitionWord b l s m` over `lacunaryFinset b l s`
with length `(s - l + t) * m` and `μ₀ < continuantMultiplicity v`. -/
theorem exists_word_lt_continuantMultiplicity_of_isAdmissibleAlphabet
    {t l s : ℕ} (hadm : IsAdmissibleAlphabet t l s) {b : Fin t → ℕ}
    (hb_mono : StrictMono b) (hb_pos : ∀ i, 1 ≤ b i) (hb_le : ∀ i, b i ≤ l)
    (μ₀ mMin : ℕ) :
    ∃ m : ℕ, max 1 mMin ≤ m ∧ ∃ v : List ℕ,
      v ∈ GenContFract.wordPerms (equipartitionWord b l s m) ∧
      (∀ x ∈ v, x ∈ lacunaryFinset b l s) ∧
      v.length = (s - l + t) * m ∧
      μ₀ < GenContFract.continuantMultiplicity v := by
  obtain ⟨htl, hls, hs0, hH⟩ := isAdmissibleAlphabet_iff.mp hadm
  obtain ⟨m, hm_ge, hm_pow, hm_ratio⟩ := ((eventually_ge_atTop (max 1 mMin)).and
    (((tendsto_pow_atTop_atTop_of_one_lt hH).eventually_gt_atTop (μ₀ : ℝ)).and
      (eventually_distinctContinuantCount_mul_HVal_pow_lt_abelianRevClass
        htl hls hs0 hb_mono hb_pos hb_le))).exists
  let w := equipartitionWord b l s m
  have hP_pos : (0 : ℝ) < GenContFract.distinctContinuantCount w :=
    Nat.cast_pos.mpr (GenContFract.one_le_distinctContinuantCount w)
  have hmul_real : ((μ₀ * GenContFract.distinctContinuantCount w : ℕ) : ℝ) <
      ((GenContFract.abelianRevClass w).card : ℝ) := by
    rw [Nat.cast_mul]
    calc (μ₀ : ℝ) * (GenContFract.distinctContinuantCount w : ℝ)
        = (GenContFract.distinctContinuantCount w : ℝ) * (μ₀ : ℝ) := mul_comm _ _
      _ < (GenContFract.distinctContinuantCount w : ℝ) * (HVal t l s) ^ m :=
          mul_lt_mul_of_pos_left hm_pow hP_pos
      _ < ((GenContFract.abelianRevClass w).card : ℝ) := hm_ratio
  have hmul_nat : μ₀ * GenContFract.distinctContinuantCount w <
      (GenContFract.abelianRevClass w).card := Nat.cast_lt.mp hmul_real
  obtain ⟨v, hv, hmult⟩ := GenContFract.exists_perm_lt_continuantMultiplicity_of_mul_lt hmul_nat
  refine ⟨m, hm_ge, v, hv, mem_lacunaryFinset_of_mem_perm_equipartitionWord hv, ?_, hmult⟩
  rw [GenContFract.length_eq_of_mem_wordPerms hv, length_equipartitionWord]

/-- Inductive sequence construction (`main.tex` lines 277–296): for any admissible alphabet
`lacunaryFinset b l s`, there exists a sequence of words `w : ℕ → List ℕ` over
`lacunaryFinset b l s` with strictly increasing lengths, pairwise distinct reversal classes,
strictly increasing multiplicities `≥ 2`, and `continuantMultiplicity (w k) → ∞`. -/
theorem exists_word_seq_tendsto_continuantMultiplicity_of_isAdmissibleAlphabet
    {t l s : ℕ} (hadm : IsAdmissibleAlphabet t l s) {b : Fin t → ℕ}
    (hb_mono : StrictMono b) (hb_pos : ∀ i, 1 ≤ b i) (hb_le : ∀ i, b i ≤ l) :
    ∃ w : ℕ → List ℕ,
      (∀ k, ∀ x ∈ w k, x ∈ lacunaryFinset b l s) ∧
      Function.Injective (fun k ↦ GenContFract.revMk (w k)) ∧
      StrictMono (fun k ↦ (w k).length) ∧
      StrictMono (fun k ↦ GenContFract.continuantMultiplicity (w k)) ∧
      (∀ k, 2 ≤ GenContFract.continuantMultiplicity (w k)) ∧
      Tendsto (fun k ↦ GenContFract.continuantMultiplicity (w k)) atTop atTop := by
  classical
  have hls : l < s := (isAdmissibleAlphabet_iff.mp hadm).2.1
  have hd_pos : 1 ≤ s - l + t := by omega
  let State := {p : ℕ × List ℕ //
    1 ≤ p.1 ∧ (∀ x ∈ p.2, x ∈ lacunaryFinset b l s) ∧
      p.2.length = (s - l + t) * p.1 ∧ 2 ≤ GenContFract.continuantMultiplicity p.2}
  have h0_ex := exists_word_lt_continuantMultiplicity_of_isAdmissibleAlphabet
    hadm hb_mono hb_pos hb_le 1 1
  let s0 : State :=
    let m₀ := Classical.choose h0_ex
    let hm₀ := Classical.choose_spec h0_ex
    let v₀ := Classical.choose hm₀.2
    let hv₀ := Classical.choose_spec hm₀.2
    ⟨(m₀, v₀), (le_max_left 1 1).trans hm₀.1, hv₀.2.1, hv₀.2.2.1, hv₀.2.2.2⟩
  let next : State → State := fun cur ↦
    let hstep := exists_word_lt_continuantMultiplicity_of_isAdmissibleAlphabet
      hadm hb_mono hb_pos hb_le (GenContFract.continuantMultiplicity cur.1.2) (cur.1.1 + 1)
    let m₁ := Classical.choose hstep
    let hm₁ := Classical.choose_spec hstep
    let v₁ := Classical.choose hm₁.2
    let hv₁ := Classical.choose_spec hm₁.2
    ⟨(m₁, v₁), (le_max_left 1 _).trans hm₁.1, hv₁.2.1, hv₁.2.2.1,
      cur.2.2.2.2.trans hv₁.2.2.2.le⟩
  have hnext_m : ∀ cur : State, cur.1.1 + 1 ≤ (next cur).1.1 := fun cur ↦ by
    dsimp only [next]
    exact (le_max_right 1 _).trans (Classical.choose_spec
      (exists_word_lt_continuantMultiplicity_of_isAdmissibleAlphabet
        hadm hb_mono hb_pos hb_le (GenContFract.continuantMultiplicity cur.1.2)
        (cur.1.1 + 1))).1
  have hnext_mu : ∀ cur : State,
      GenContFract.continuantMultiplicity cur.1.2 <
        GenContFract.continuantMultiplicity (next cur).1.2 := fun cur ↦ by
    dsimp only [next]
    exact (Classical.choose_spec (Classical.choose_spec
      (exists_word_lt_continuantMultiplicity_of_isAdmissibleAlphabet
        hadm hb_mono hb_pos hb_le (GenContFract.continuantMultiplicity cur.1.2)
        (cur.1.1 + 1))).2).2.2.2
  let seq : ℕ → State := Nat.rec s0 fun _ cur ↦ next cur
  let w : ℕ → List ℕ := fun k ↦ (seq k).1.2
  have hlen_strict : StrictMono (fun k ↦ (w k).length) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    dsimp only [w]
    rw [(seq k).2.2.2.1, show seq (k + 1) = next (seq k) from rfl, (next (seq k)).2.2.2.1]
    exact Nat.mul_lt_mul_of_pos_left (hnext_m (seq k)) hd_pos
  have hmu_strict : StrictMono (fun k ↦ GenContFract.continuantMultiplicity (w k)) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    exact hnext_mu (seq k)
  have hinj : Function.Injective (fun k ↦ GenContFract.revMk (w k)) := by
    intro i j hij
    have hlen_eq : (w i).length = (w j).length := by
      rcases GenContFract.revMk_eq_iff.mp hij with h | h
      · rw [h]
      · rw [h, List.length_reverse]
    exact hlen_strict.injective hlen_eq
  exact ⟨w, fun k ↦ (seq k).2.2.1, hinj, hlen_strict, hmu_strict,
    fun k ↦ (seq k).2.2.2.2, hmu_strict.tendsto_atTop⟩

/-- **Main Theorem of Ramharter and Zamboni (`arXiv:2105.09000`, `main.tex` lines 77–84)**:
for fixed integers `t ≤ l` (generalizing `1 ≤ t ≤ l`) and strictly increasing positive prefix
digits `b₀ < ⋯ < b_{t - 1} ≤ l`, for all sufficiently large `s > l`, the lacunary alphabet
`lacunaryFinset b l s` admits an infinite sequence of words `w_k` (with strictly increasing
lengths and pairwise distinct reversal classes) whose continuant multiplicities satisfy
`μ(w_k) → ∞` as `k → ∞`. -/
theorem main_theorem_lacunary {t l : ℕ} (htl : t ≤ l) {b : Fin t → ℕ}
    (hb_mono : StrictMono b) (hb_pos : ∀ i, 1 ≤ b i) (hb_le : ∀ i, b i ≤ l) :
    ∃ S₀ : ℕ, l < S₀ ∧ ∀ s ≥ S₀,
      ∃ w : ℕ → List ℕ,
        (∀ k, ∀ x ∈ w k, x ∈ lacunaryFinset b l s) ∧
        Function.Injective (fun k ↦ GenContFract.revMk (w k)) ∧
        StrictMono (fun k ↦ (w k).length) ∧
        Tendsto (fun k ↦ GenContFract.continuantMultiplicity (w k)) atTop atTop := by
  obtain ⟨S₀, hS₀, hadm⟩ := exists_threshold_isAdmissibleAlphabet t l htl
  refine ⟨S₀, (le_max_left l _).trans_lt hS₀, fun s hs ↦ ?_⟩
  obtain ⟨w, hw_mem, hw_inj, hw_len, _, _, hw_tend⟩ :=
    exists_word_seq_tendsto_continuantMultiplicity_of_isAdmissibleAlphabet
      (hadm s hs) hb_mono hb_pos hb_le
  exact ⟨w, hw_mem, hw_inj, hw_len, hw_tend⟩

/-- Specialization of `main_theorem_lacunary` to `b₁ = t = l = 1` (`main.tex` line 86): for all
sufficiently large `s ≥ 2`, the full alphabet `{1, …, s}` admits an infinite sequence of
reversal-distinct words of strictly increasing length whose continuant multiplicities tend to
`∞`. -/
theorem main_theorem_full_alphabet :
    ∃ S₀ : ℕ, 1 < S₀ ∧ ∀ s ≥ S₀,
      ∃ w : ℕ → List ℕ,
        (∀ k, ∀ x ∈ w k, x ∈ Finset.Icc 1 s) ∧
        Function.Injective (fun k ↦ GenContFract.revMk (w k)) ∧
        StrictMono (fun k ↦ (w k).length) ∧
        Tendsto (fun k ↦ GenContFract.continuantMultiplicity (w k)) atTop atTop := by
  obtain ⟨S₀, hS₀, hmain⟩ := main_theorem_lacunary (t := 1) (l := 1) le_rfl
    (b := fun _ : Fin 1 ↦ 1) (fun i j hij ↦ absurd hij (by omega : ¬ i < j))
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  refine ⟨S₀, hS₀, fun s hs ↦ ?_⟩
  obtain ⟨w, hw_mem, hw_inj, hw_len, hw_tend⟩ := hmain s hs
  refine ⟨w, fun k x hx ↦ ?_, hw_inj, hw_len, hw_tend⟩
  rw [← lacunaryFinset_at_one (Nat.one_le_of_lt (hS₀.trans_le hs))]
  exact hw_mem k x hx

/-- Infinite-alphabets corollary (`main.tex` lines 36–37, 73–74, 296–297): for any valid prefix
`1 ≤ t ≤ l` and `b₀ < ⋯ < b_{t - 1} ≤ l`, there exist infinitely many distinct lacunary alphabets
`A = lacunaryFinset b l s` (`l < s`) admitting a sequence of words `w_k` with `μ(w_k) → ∞`. -/
theorem infinite_lacunaryAlphabets_unbounded_multiplicity {t l : ℕ} (htl : t ≤ l)
    {b : Fin t → ℕ} (hb_mono : StrictMono b) (hb_pos : ∀ i, 1 ≤ b i) (hb_le : ∀ i, b i ≤ l) :
    {A : Finset ℕ | (∃ s > l, A = lacunaryFinset b l s) ∧
      ∃ w : ℕ → List ℕ,
        (∀ k, ∀ x ∈ w k, x ∈ A) ∧
        Function.Injective (fun k ↦ GenContFract.revMk (w k)) ∧
        StrictMono (fun k ↦ (w k).length) ∧
        Tendsto (fun k ↦ GenContFract.continuantMultiplicity (w k)) atTop atTop}.Infinite := by
  obtain ⟨S₀, hS₀, hmain⟩ := main_theorem_lacunary htl hb_mono hb_pos hb_le
  have himg : ((fun s ↦ lacunaryFinset b l s) '' Set.Ici S₀).Infinite :=
    (Set.Ici_infinite S₀).image ((injOn_lacunaryFinset hb_mono hb_le).mono fun s hs ↦
      hS₀.le.trans hs)
  refine himg.mono ?_
  rintro A ⟨s, hs, rfl⟩
  exact ⟨⟨s, hS₀.trans_le hs, rfl⟩, hmain s hs⟩

/-- Strictly lacunary (`t < l`, `A ≠ Finset.Icc 1 s`) infinite-alphabets witness (`main.tex` lines
36–37, 296–297): infinitely many distinct strictly lacunary alphabets of the form
`{b₁ < ⋯ < bₜ < l + 1 < ⋯ < s}` admit sequences of words with continuant multiplicities tending
to `∞`. -/
theorem infinite_strictlyLacunaryAlphabets_unbounded_multiplicity :
    {A : Finset ℕ |
      (∃ t l s : ℕ, ∃ b : Fin t → ℕ,
        1 ≤ t ∧ t < l ∧ l < s ∧ StrictMono b ∧ (∀ i, 1 ≤ b i ∧ b i ≤ l) ∧
        A = lacunaryFinset b l s ∧ A ≠ Finset.Icc 1 s) ∧
      ∃ w : ℕ → List ℕ,
        (∀ k, ∀ x ∈ w k, x ∈ A) ∧
        Function.Injective (fun k ↦ GenContFract.revMk (w k)) ∧
        StrictMono (fun k ↦ (w k).length) ∧
        Tendsto (fun k ↦ GenContFract.continuantMultiplicity (w k)) atTop atTop}.Infinite := by
  let b : Fin 2 → ℕ := ![1, 3]
  have hb_mono : StrictMono b := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [b]
  have hb_pos : ∀ i, 1 ≤ b i := fun i ↦ by fin_cases i <;> simp [b]
  have hb_le : ∀ i, b i ≤ 4 := fun i ↦ by fin_cases i <;> simp [b]
  obtain ⟨S₀, hS₀, hmain⟩ := main_theorem_lacunary (t := 2) (l := 4) (by omega)
    hb_mono hb_pos hb_le
  have himg : ((fun s ↦ lacunaryFinset b 4 s) '' Set.Ici S₀).Infinite :=
    (Set.Ici_infinite S₀).image ((injOn_lacunaryFinset hb_mono hb_le).mono fun s hs ↦
      hS₀.le.trans hs)
  refine himg.mono ?_
  rintro A ⟨s, hs, rfl⟩
  have h4s : 4 < s := hS₀.trans_le hs
  have hne : lacunaryFinset b 4 s ≠ Finset.Icc 1 s := by
    intro heq
    have h2 : 2 ∈ lacunaryFinset b 4 s := heq ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [mem_lacunaryFinset] at h2
    rcases h2 with ⟨i, hi⟩ | ⟨h5, _⟩
    · fin_cases i <;> simp [b] at hi
    · omega
  exact ⟨⟨2, 4, s, b, by omega, by omega, h4s, hb_mono, fun i ↦ ⟨hb_pos i, hb_le i⟩,
    rfl, hne⟩, hmain s hs⟩

end MainTheorems

/-! ### 4. Open Conjecture Equivalence and Intended-Domain Non-Vacuity Witnesses -/

section ConjectureAndWitnesses

/-- Equivalence between `GenContFract.ExactContinuantMultiplicityConjecture` (`Fin s ↪o ℕ`) and
its `Finset ℕ` alphabet formulation (`main.tex` line 309): for every finite alphabet `A ⊆ ℕ_{≥ 1}`
of size `≥ 2` and every `μ ≥ 2`, infinitely many words over `A` have multiplicity `μ`. -/
theorem exactContinuantMultiplicityConjecture_iff_finset :
    GenContFract.ExactContinuantMultiplicityConjecture ↔
      ∀ (A : Finset ℕ), 2 ≤ A.card → (∀ x ∈ A, 1 ≤ x) →
        ∀ (μ : ℕ), 2 ≤ μ →
          {w : List ℕ | (∀ x ∈ w, x ∈ A) ∧ GenContFract.continuantMultiplicity w = μ}.Infinite := by
  rw [GenContFract.exactContinuantMultiplicityConjecture_def]
  constructor
  · intro hconj A hcard hpos μ hμ
    let e := A.orderEmbOfFin rfl
    have heqv : {w : List ℕ | (∀ x ∈ w, x ∈ A) ∧ GenContFract.continuantMultiplicity w = μ} =
        {w : List ℕ | (∀ x ∈ w, ∃ i, e i = x) ∧ GenContFract.continuantMultiplicity w = μ} := by
      ext w
      simp only [Set.mem_ofPred_eq, and_congr_left_iff]
      intro _
      refine forall₂_congr fun x _ ↦ ?_
      have hrange : ∀ y, (∃ i, e i = y) ↔ y ∈ A := fun y ↦ by
        have hsr : Set.range e = (A : Set ℕ) := Finset.range_orderEmbOfFin A rfl
        rw [← Set.mem_range, hsr, Finset.mem_coe]
      exact (hrange x).symm
    rw [heqv]
    exact hconj A.card hcard e e.strictMono
      (fun i ↦ hpos _ (Finset.orderEmbOfFin_mem A rfl i)) μ hμ
  · intro hfin s hs a ha_mono ha_pos μ hμ
    let A : Finset ℕ := Finset.univ.image a
    have hcard : A.card = s := by
      rw [Finset.card_image_of_injective _ ha_mono.injective, Finset.card_fin]
    have hpos : ∀ x ∈ A, 1 ≤ x := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ha_pos i
    have heqv : {w : List ℕ | (∀ x ∈ w, ∃ i, a i = x) ∧ GenContFract.continuantMultiplicity w = μ} =
        {w : List ℕ | (∀ x ∈ w, x ∈ A) ∧ GenContFract.continuantMultiplicity w = μ} := by
      ext w
      simp [A]
    rw [heqv]
    exact hfin A (hcard ▸ hs) hpos μ hμ

/-- Concrete intended-domain joint non-vacuity witness on the genuinely lacunary prefix
`t = 2`, `l = 4`, `b = ![1, 3]` (omitting `2` and `4`): all theorem hypotheses hold
simultaneously, `lacunaryFinset ![1, 3] 4 6 = {1, 3, 5, 6}`, and `IsAdmissibleAlphabet 2 4 s` is
inhabited. -/
theorem lacunary_strict_prefix_nonvacuous :
    let b : Fin 2 → ℕ := ![1, 3]
    (1 ≤ 2 ∧ 2 ≤ 4 ∧ StrictMono b ∧ (∀ i, 1 ≤ b i) ∧ (∀ i, b i ≤ 4)) ∧
      lacunaryFinset b 4 6 = {1, 3, 5, 6} ∧
      2 ∉ lacunaryFinset b 4 6 ∧ 4 ∉ lacunaryFinset b 4 6 ∧
      ∃ s : ℕ, IsAdmissibleAlphabet 2 4 s := by
  let b : Fin 2 → ℕ := ![1, 3]
  have hb_mono : StrictMono b := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [b]
  have hfin : lacunaryFinset b 4 6 = {1, 3, 5, 6} := by
    rw [lacunaryFinset_def]
    decide
  have hnot2 : 2 ∉ lacunaryFinset b 4 6 := by rw [hfin]; decide
  have hnot4 : 4 ∉ lacunaryFinset b 4 6 := by rw [hfin]; decide
  obtain ⟨S₀, _, hadm⟩ := exists_threshold_isAdmissibleAlphabet 2 4 (by omega)
  exact ⟨⟨by omega, by omega, hb_mono, fun i ↦ by fin_cases i <;> simp,
    fun i ↦ by fin_cases i <;> simp⟩, hfin, hnot2, hnot4, S₀, hadm S₀ le_rfl⟩

/-- Concrete exact multiplicity-`2` witness over `{1, 2, 3, 4}`:
`GenContFract.continuantMultiplicity [1, 2, 3, 4] = 2`. -/
theorem continuant_multiplicity_two_witness :
    GenContFract.continuantMultiplicity ([1, 2, 3, 4] : List ℕ) = 2 := by
  have hge := GenContFract.continuant_multiplicity_four_witness.2.2.2
  refine le_antisymm ?_ hge
  let r1 : GenContFract.RevClass ℕ := GenContFract.revMk ([1, 2, 3, 4] : List ℕ)
  let r2 : GenContFract.RevClass ℕ := GenContFract.revMk ([2, 3, 1, 4] : List ℕ)
  have hsub : (GenContFract.abelianRevClass ([1, 2, 3, 4] : List ℕ)).filter
      (fun x ↦ GenContFract.revContinuant x = GenContFract.continuant ([1, 2, 3, 4] : List ℕ)) ⊆
      {r1, r2} := by
    intro z hz
    obtain ⟨hz_ab, hz_cont⟩ := Finset.mem_filter.mp hz
    obtain ⟨v, hv, rfl⟩ := GenContFract.mem_abelianRevClass.mp hz_ab
    have hp : v.Perm [1, 2, 3, 4] := GenContFract.mem_wordPerms.mp hv
    have hlen : v.length = 4 := hp.length_eq
    have hc1 : v.count 1 = 1 := by rw [hp.count_eq]; simp
    have hc2 : v.count 2 = 1 := by rw [hp.count_eq]; simp
    have hc3 : v.count 3 = 1 := by rw [hp.count_eq]; simp
    have hc4 : v.count 4 = 1 := by rw [hp.count_eq]; simp
    have hmem : ∀ e ∈ v, e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := fun e he ↦ by
      simpa using hp.subset he
    have hkv : GenContFract.continuant v = 43 := by
      simpa [GenContFract.revContinuant_revMk] using hz_cont
    clear hz_ab hv hp
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, v = [a, b, c, d] := by
      rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | e⟩⟩⟩⟩ <;>
        first | exact ⟨_, _, _, _, rfl⟩ | simp at hlen
    have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hc := hmem c (by simp)
    have hd := hmem d (by simp)
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;>
      rcases hd with rfl | rfl | rfl | rfl
    all_goals
      first
      | (exfalso; revert hc1 hc2 hc3 hc4; decide)
      | (exfalso; simp only [GenContFract.continuant_cons_cons,
          GenContFract.continuant_singleton, GenContFract.continuant_nil] at hkv; omega)
      | (simp only [Finset.mem_insert, Finset.mem_singleton, r1, r2, GenContFract.revMk_eq_iff];
         decide)
  rw [GenContFract.continuantMultiplicity_def]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

end ConjectureAndWitnesses

end Papers.arxiv_2105_09000

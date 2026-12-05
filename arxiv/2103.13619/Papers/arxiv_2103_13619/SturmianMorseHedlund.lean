module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import Papers.arxiv_2103_13619.SturmianAperiodic
public import Papers.arxiv_2103_13619.SturmianUnbalanced

/-!
# Morse–Hedlund and Mechanical Characterizations of Sturmian Words

This module completes the classical Morse–Hedlund / Coven–Hedlund and mechanical characterizations
of right-infinite Sturmian binary words by combining the aperiodicity and irrational mechanical
realization results of `Papers.arxiv_2103_13619.SturmianAperiodic` with the minimal unbalanced
pair and crossover obstruction results of `Papers.arxiv_2103_13619.SturmianUnbalanced`:

1. **Balancedness & aperiodicity characterization**:
   `isSturmianNatWord_iff_isBalancedNatWord_and_not_isEventuallyPeriodicOneSided`
   proves that a right-infinite binary word has subword complexity $p_w(n) = n + 1$ for all $n$ if
   and only if it is balanced and not eventually periodic.
2. **Irrational mechanical words are Sturmian**:
   `Papers.arxiv_2103_13619.isSturmianNatWord_lowerMechSeq` and
   `Papers.arxiv_2103_13619.isSturmianNatWord_upperMechSeq`.
3. **Mechanical characterization of Sturmian words**:
   `Papers.arxiv_2103_13619.isSturmianNatWord_iff_exists_irrational_mech` proves that a
   right-infinite binary word is Sturmian if and only if it is a lower or upper mechanical sequence
   of irrational slope $\alpha \in (0, 1)$ and intercept $\rho \in [0, 1)$.

## Main declarations

In `namespace Papers.arxiv_2103_13619`:

- `isSturmianNatWord_iff_isBalancedNatWord_and_not_isEventuallyPeriodicOneSided`
- `isSturmianNatWord_lowerMechSeq`
- `isSturmianNatWord_upperMechSeq`
- `isSturmianNatWord_iff_exists_irrational_mech`

## Source correspondence

- `BalancedWords4.tex`, Section 1 (lines 46–58):
  - Morse–Hedlund characterization of Sturmian words as aperiodic balanced binary words:
    `isSturmianNatWord_iff_isBalancedNatWord_and_not_isEventuallyPeriodicOneSided`.
  - Characterization of Sturmian words as lower or upper mechanical codings of irrational
    rotations: `isSturmianNatWord_lowerMechSeq`, `isSturmianNatWord_upperMechSeq`,
    `isSturmianNatWord_iff_exists_irrational_mech`.

## Formalization Notes

None.
-/

public section

open List

namespace Papers.arxiv_2103_13619

section SturmianMorseHedlund

private lemma no_crossover {s W : List Bool} (a : Bool) (hpal : s.reverse = s)
    (hpre : W.take (s.length + 1) = s ++ [a])
    (hsuf : W.drop (W.length - (s.length + 1)) = (!a) :: s)
    (hW_len : s.length + 2 ≤ W.length)
    (hno_int : ∀ r, 1 ≤ r → r < W.length - s.length → (W.drop r).take s.length ≠ s)
    (hbal : ∀ u v : List Bool, (u <:+: W ∨ u <:+: (false :: s) ∨ u <:+: (true :: s)) →
      (v <:+: W ∨ v <:+: (false :: s) ∨ v <:+: (true :: s)) →
      u.length = v.length → u.length ≤ s.length + 1 →
      |(u.countTrue : ℤ) - (v.countTrue : ℤ)| ≤ 1) : False := by
  cases a
  · exact no_crossover_false_aux hpal hpre hsuf hW_len hno_int hbal
  · let s' := s.map Bool.not
    let W' := W.map Bool.not
    have hcnt_not : ∀ l : List Bool, (l.map Bool.not).countTrue = l.length - l.countTrue := by
      intro l; induction l with
      | nil => simp [List.countTrue_nil]
      | cons b bs ih =>
        cases b
        · have := bs.countTrue_le_length
          simp [List.countTrue_cons, ih]
          omega
        · simp [List.countTrue_cons, ih]
    have hnot_inv : ∀ l : List Bool, (l.map Bool.not).map Bool.not = l := fun l ↦ by
      simp [List.map_map, Function.comp_def]
    have hpal' : s'.reverse = s' := by
      simp only [s', ← List.map_reverse, hpal]
    have hpre' : W'.take (s'.length + 1) = s' ++ [false] := by
      simp [W', s', ← List.map_take, hpre]
    have hsuf' : W'.drop (W'.length - (s'.length + 1)) = true :: s' := by
      simp [W', s', ← List.map_drop, hsuf]
    have hno' : ∀ r, 1 ≤ r → r < W'.length - s'.length → (W'.drop r).take s'.length ≠ s' := by
      intro r hr1 hr2 hEq
      apply hno_int r hr1 (by simpa [W', s'] using hr2)
      have h1 := congrArg (List.map Bool.not) hEq
      simpa [W', s', ← List.map_take, ← List.map_drop, hnot_inv] using h1
    have hbal' : ∀ u v : List Bool, (u <:+: W' ∨ u <:+: (false :: s') ∨ u <:+: (true :: s')) →
        (v <:+: W' ∨ v <:+: (false :: s') ∨ v <:+: (true :: s')) →
        u.length = v.length → u.length ≤ s'.length + 1 →
        |(u.countTrue : ℤ) - (v.countTrue : ℤ)| ≤ 1 := by
      intro u v hu hv huv hlen
      have hmap_in : ∀ l : List Bool, (l <:+: W' ∨ l <:+: (false :: s') ∨ l <:+: (true :: s')) →
          (l.map Bool.not <:+: W ∨ l.map Bool.not <:+: (false :: s) ∨
            l.map Bool.not <:+: (true :: s)) := by
        intro l hl
        rcases hl with h1 | h2 | h3
        · left; simpa [W', hnot_inv] using List.IsInfix.map Bool.not h1
        · right; right; simpa [s', hnot_inv] using List.IsInfix.map Bool.not h2
        · right; left; simpa [s', hnot_inv] using List.IsInfix.map Bool.not h3
      have hb := hbal (u.map Bool.not) (v.map Bool.not) (hmap_in u hu) (hmap_in v hv)
        (by simp [huv]) (by simpa [s'] using hlen)
      rw [hcnt_not u, hcnt_not v] at hb
      have hcu := u.countTrue_le_length
      have hcv := v.countTrue_le_length
      rw [abs_le] at hb ⊢
      omega
    exact no_crossover_false_aux hpal' hpre' hsuf' (by simpa [W', s'] using hW_len) hno' hbal'

private lemma unique_right_special_of_isSturmian {w : ℕ → Bool} (hw : IsSturmianNatWord w)
    (m : ℕ) {s : List Bool} (hs0 : IsFactorOfNatWord (s ++ [false]) w)
    (hs1 : IsFactorOfNatWord (s ++ [true]) w) (hls : s.length = m) :
    ∀ u : List Bool, u.length = m → u ≠ s →
      ∀ b₁ b₂ : Bool, IsFactorOfNatWord (u ++ [b₁]) w → IsFactorOfNatWord (u ++ [b₂]) w →
      b₁ = b₂ := by
  classical
  intro u hlu hus b₁ b₂ hb₁ hb₂
  by_contra hne
  have hu0 : IsFactorOfNatWord (u ++ [false]) w := by cases b₁ <;> cases b₂ <;> simp_all
  have hu1 : IsFactorOfNatWord (u ++ [true]) w := by cases b₁ <;> cases b₂ <;> simp_all
  let Lm := InfiniteWord.oneSidedLanguageOfLength w m
  let Lm1 := InfiniteWord.oneSidedLanguageOfLength w (m + 1)
  have hfin_m1 := InfiniteWord.oneSidedLanguageOfLength_finite w (m + 1)
  have hmem_m1 : ∀ x : List Bool, x.length = m + 1 → IsFactorOfNatWord x w → x ∈ Lm1 := by
    intro x hlen hx
    rw [isFactorOfNatWord_def] at hx
    rcases hx with ⟨i, hi⟩
    exact InfiniteWord.mem_oneSidedLanguageOfLength_iff.2 ⟨i, hlen ▸ hi⟩
  have hext : ∀ v ∈ Lm, ∃ b : Bool, v ++ [b] ∈ Lm1 := by
    intro v hv
    rcases InfiniteWord.mem_oneSidedLanguageOfLength_iff.1 hv with ⟨i, rfl⟩
    refine ⟨w (i + m), InfiniteWord.mem_oneSidedLanguageOfLength_iff.2 ⟨i, ?_⟩⟩
    rw [InfiniteWord.infSlice_add, InfiniteWord.infSlice_one]
  choose ext hext_mem using hext
  let f : Lm → Lm1 := fun v ↦ ⟨v.1 ++ [ext v.1 v.2], hext_mem v.1 v.2⟩
  have hf_inj : Function.Injective f := fun v₁ v₂ hEq ↦ Subtype.ext <| by
    have h := congrArg Subtype.val hEq
    have hl1 : v₁.1.length = m := by
      rcases InfiniteWord.mem_oneSidedLanguageOfLength_iff.1 v₁.2 with ⟨i, hi⟩
      rw [← hi, InfiniteWord.length_infSlice]
    have hl2 : v₂.1.length = m := by
      rcases InfiniteWord.mem_oneSidedLanguageOfLength_iff.1 v₂.2 with ⟨i, hi⟩
      rw [← hi, InfiniteWord.length_infSlice]
    have htk := congrArg (List.take m) h
    simp only [f, List.take_append_of_le_length hl1.ge, List.take_append_of_le_length hl2.ge,
      List.take_of_length_le hl1.le, List.take_of_length_le hl2.le] at htk
    exact htk
  have hs_mem : s ∈ Lm := by
    rw [isFactorOfNatWord_def] at hs0
    rcases hs0 with ⟨i, hi⟩
    refine InfiniteWord.mem_oneSidedLanguageOfLength_iff.2 ⟨i, ?_⟩
    have htk := congrArg (List.take m) hi
    rw [InfiniteWord.infSlice_take, List.length_append, List.length_singleton, hls,
      Nat.min_eq_left (by omega), List.take_append_of_le_length hls.ge,
      List.take_of_length_le hls.le] at htk
    exact htk
  have hu_mem : u ∈ Lm := by
    rw [isFactorOfNatWord_def] at hu0
    rcases hu0 with ⟨i, hi⟩
    refine InfiniteWord.mem_oneSidedLanguageOfLength_iff.2 ⟨i, ?_⟩
    have htk := congrArg (List.take m) hi
    rw [InfiniteWord.infSlice_take, List.length_append, List.length_singleton, hlu,
      Nat.min_eq_left (by omega), List.take_append_of_le_length hlu.ge,
      List.take_of_length_le hlu.le] at htk
    exact htk
  let s_alt : List Bool := s ++ [!ext s hs_mem]
  let u_alt : List Bool := u ++ [!ext u hu_mem]
  have hs_alt_mem : s_alt ∈ Lm1 := by
    refine hmem_m1 s_alt (by simp [s_alt, hls]) ?_
    cases h : ext s hs_mem
    · simpa [s_alt, h] using hs1
    · simpa [s_alt, h] using hs0
  have hu_alt_mem : u_alt ∈ Lm1 := by
    refine hmem_m1 u_alt (by simp [u_alt, hlu]) ?_
    cases h : ext u hu_mem
    · simpa [u_alt, h] using hu1
    · simpa [u_alt, h] using hu0
  have hs_not_img : s_alt ∉ Set.range (fun v : Lm ↦ (f v).1) := by
    rintro ⟨⟨v, hv⟩, hEq⟩
    have hlv : v.length = m := by
      rcases InfiniteWord.mem_oneSidedLanguageOfLength_iff.1 hv with ⟨i, hi⟩
      rw [← hi, InfiniteWord.length_infSlice]
    have htk := congrArg (List.take m) hEq
    simp only [f, s_alt, List.take_append_of_le_length hlv.ge,
      List.take_append_of_le_length hls.ge, List.take_of_length_le hlv.le,
      List.take_of_length_le hls.le] at htk
    subst htk
    have hlast := List.append_cancel_left hEq
    simp only [List.cons.injEq, and_true] at hlast
    cases h : ext v hv <;> simp [h] at hlast
  have hu_not_img : u_alt ∉ Set.range (fun v : Lm ↦ (f v).1) := by
    rintro ⟨⟨v, hv⟩, hEq⟩
    have hlv : v.length = m := by
      rcases InfiniteWord.mem_oneSidedLanguageOfLength_iff.1 hv with ⟨i, hi⟩
      rw [← hi, InfiniteWord.length_infSlice]
    have htk := congrArg (List.take m) hEq
    simp only [f, u_alt, List.take_append_of_le_length hlv.ge,
      List.take_append_of_le_length hlu.ge, List.take_of_length_le hlv.le,
      List.take_of_length_le hlu.le] at htk
    subst htk
    have hlast := List.append_cancel_left hEq
    simp only [List.cons.injEq, and_true] at hlast
    cases h : ext v hv <;> simp [h] at hlast
  have hsu_ne : s_alt ≠ u_alt := fun hEq ↦ by
    have htk := congrArg (List.take m) hEq
    simp only [s_alt, u_alt, List.take_append_of_le_length hls.ge,
      List.take_append_of_le_length hlu.ge, List.take_of_length_le hls.le,
      List.take_of_length_le hlu.le] at htk
    exact hus htk.symm
  let img := Set.range (fun v : Lm ↦ (f v).1)
  have himg_sub : insert s_alt (insert u_alt img) ⊆ Lm1 := by
    rintro x (rfl | rfl | ⟨v, rfl⟩)
    · exact hs_alt_mem
    · exact hu_alt_mem
    · exact (f v).2
  have : Finite Lm := (InfiniteWord.oneSidedLanguageOfLength_finite w m).to_subtype
  have himg_fin : img.Finite := Set.finite_range _
  have hLm_card : Lm.ncard = m + 1 := by
    rw [← InfiniteWord.oneSidedComplexity_def]
    exact isSturmianNatWord_iff.1 hw m
  have himg_card : img.ncard = m + 1 := by
    have hbij : Function.Injective (fun v : Lm ↦ (f v).1) :=
      fun a b h ↦ hf_inj (Subtype.ext h)
    rw [Set.ncard_range_of_injective hbij, Nat.card_coe_set_eq, hLm_card]
  have hs_not_ins : s_alt ∉ insert u_alt img := by
    rw [Set.mem_insert_iff, not_or]
    exact ⟨hsu_ne, hs_not_img⟩
  have hcard_ge : m + 3 ≤ Lm1.ncard := by
    calc
      m + 3 = img.ncard + 2 := by omega
      _ = (insert s_alt (insert u_alt img)).ncard := by
          rw [Set.ncard_insert_of_notMem hs_not_ins (himg_fin.insert u_alt),
            Set.ncard_insert_of_notMem hu_not_img himg_fin]
      _ ≤ Lm1.ncard := Set.ncard_le_ncard himg_sub hfin_m1
  have hlm1 : Lm1.ncard = m + 2 := by
    rw [← InfiniteWord.oneSidedComplexity_def]
    exact isSturmianNatWord_iff.1 hw (m + 1)
  omega

private lemma isBalancedNatWord_of_isSturmian {w : ℕ → Bool} (hw : IsSturmianNatWord w) :
    IsBalancedNatWord w := by
  by_contra hnot
  obtain ⟨s, hpal, h0s0, h1s1, hmin⟩ := minimal_unbalanced_pair hnot
  set m := s.length
  have hrec : ∀ u : List Bool, IsFactorOfNatWord u w → ∀ N : ℕ,
      ∃ j ≥ N, InfiniteWord.infSlice w j u.length = u := fun u hu N ↦
    InfiniteWord.isRecurrentOneSided_iff.1 (isRecurrent_of_isSturmian hw) u
      (InfiniteWord.mem_oneSidedWordFactors_iff.2 (isFactorOfNatWord_def u w ▸ hu)) N
  have h0s : IsFactorOfNatWord (false :: s) w := by
    have hs := factor_slice_of_natWord h0s0 (a := 0) (b := m + 1) (by simp [m])
    have heq : ((false :: s ++ [false]).drop 0).take (m + 1) = false :: s := by
      rw [List.drop_zero, List.cons_append, List.take_succ_cons,
        List.take_append_of_le_length (by simp [m]), List.take_of_length_le le_rfl]
    rwa [heq] at hs
  have h1s : IsFactorOfNatWord (true :: s) w := by
    have hs := factor_slice_of_natWord h1s1 (a := 0) (b := m + 1) (by simp [m])
    have heq : ((true :: s ++ [true]).drop 0).take (m + 1) = true :: s := by
      rw [List.drop_zero, List.cons_append, List.take_succ_cons,
        List.take_append_of_le_length (by simp [m]), List.take_of_length_le le_rfl]
    rwa [heq] at hs
  have hno_cross_idx : ∀ a : Bool, ∀ i j : ℕ, InfiniteWord.infSlice w i m = s →
      w (i + m) = a → i < j → InfiniteWord.infSlice w j m = s →
      (∀ r, i < r → r < j → InfiniteWord.infSlice w r m ≠ s) → w (j - 1) = a := by
    intro a i j hi hwa hij hjs hminj
    by_contra hne
    have hwb : w (j - 1) = !a := by cases a <;> cases h : w (j - 1) <;> simp_all
    have hj_ge2 : i + 2 ≤ j := by
      by_contra hlt
      have hW1 : InfiniteWord.infSlice w i (m + 1) = s ++ [a] := by
        rw [InfiniteWord.infSlice_add, InfiniteWord.infSlice_one, hi, hwa]
      have hW2 : InfiniteWord.infSlice w i (m + 1) = (!a) :: s := by
        rw [show m + 1 = 1 + m by omega, InfiniteWord.infSlice_add, InfiniteWord.infSlice_one,
          show i + 1 = j by omega, hjs, show i = j - 1 by omega, hwb]; rfl
      have hcnt := congrArg List.countTrue (hW1.symm.trans hW2)
      simp only [List.countTrue_append, List.countTrue_cons, List.countTrue_nil] at hcnt
      cases a <;> simp at hcnt
    let W := InfiniteWord.infSlice w i (j - i + m)
    have hW_len : m + 2 ≤ W.length := by simp [W]; omega
    have hW_pre : W.take (m + 1) = s ++ [a] := by
      rw [show W = InfiniteWord.infSlice w i (j - i + m) from rfl, InfiniteWord.infSlice_take,
        Nat.min_eq_left (by omega), InfiniteWord.infSlice_add, InfiniteWord.infSlice_one, hi, hwa]
    have hW_suf : W.drop (W.length - (m + 1)) = (!a) :: s := by
      simp only [W, InfiniteWord.length_infSlice, InfiniteWord.infSlice_drop]
      rw [show i + (j - i + m - (m + 1)) = j - 1 by omega,
        show j - i + m - (j - i + m - (m + 1)) = 1 + m by omega,
        InfiniteWord.infSlice_add, InfiniteWord.infSlice_one, hwb,
        show j - 1 + 1 = j by omega, hjs]; rfl
    have hW_no_int : ∀ r, 1 ≤ r → r < W.length - m → (W.drop r).take m ≠ s := by
      intro r hr1 hr2
      simp only [W, InfiniteWord.length_infSlice] at hr2
      rw [show W = InfiniteWord.infSlice w i (j - i + m) from rfl, InfiniteWord.infSlice_drop,
        InfiniteWord.infSlice_take, Nat.min_eq_left (by omega)]
      exact hminj (i + r) (by omega) (by omega)
    have hW_fac : IsFactorOfNatWord W w := by
      rw [isFactorOfNatWord_def]
      exact ⟨i, by simp [W]⟩
    have hW_bal : ∀ u v : List Bool, (u <:+: W ∨ u <:+: (false :: s) ∨ u <:+: (true :: s)) →
        (v <:+: W ∨ v <:+: (false :: s) ∨ v <:+: (true :: s)) →
        u.length = v.length → u.length ≤ m + 1 →
        |(u.countTrue : ℤ) - (v.countTrue : ℤ)| ≤ 1 := by
      have hin_fac : ∀ u : List Bool, (u <:+: W ∨ u <:+: (false :: s) ∨ u <:+: (true :: s)) →
          IsFactorOfNatWord u w := by
        intro u hu
        have hinf : ∀ x : List Bool, u <:+: x → IsFactorOfNatWord x w →
            IsFactorOfNatWord u w := by
          rintro x ⟨p, q, rfl⟩ hx
          have hs := factor_slice_of_natWord hx (a := p.length) (b := u.length) (by simp)
          have heq : ((p ++ u ++ q).drop p.length).take u.length = u := by
            rw [List.append_assoc, List.drop_left' rfl, List.take_left' rfl]
          rwa [heq] at hs
        rcases hu with h1 | h2 | h3
        · exact hinf W h1 hW_fac
        · exact hinf (false :: s) h2 h0s
        · exact hinf (true :: s) h3 h1s
      exact fun u v hu hv huv hlen ↦ hmin u v (hin_fac u hu) (hin_fac v hv) huv hlen
    exact no_crossover a hpal hW_pre hW_suf hW_len hW_no_int hW_bal
  have hnot_both_rs : ¬ (IsFactorOfNatWord ((false :: s) ++ [true]) w ∧
      IsFactorOfNatWord ((true :: s) ++ [false]) w) := by
    rintro ⟨h0s1, h1s0⟩
    have huniq_m1 := unique_right_special_of_isSturmian hw (m + 1)
      (by simpa [List.cons_append] using h0s0) h0s1 (by simp [m])
    have hne : (true :: s) ≠ (false :: s) := by simp
    have hf := huniq_m1 (true :: s) (by simp [m]) hne false true h1s0
      (by simpa [List.cons_append] using h1s1)
    exact Bool.noConfusion hf
  have htrap : ∀ c : Bool,
      (∀ b : Bool, IsFactorOfNatWord ((c :: s) ++ [b]) w → b = c) →
      IsFactorOfNatWord ((c :: s) ++ [c]) w →
      IsFactorOfNatWord (((!c) :: s) ++ [!c]) w → False := by
    intro c hdet hcc hnn
    rw [isFactorOfNatWord_def] at hcc
    rcases hcc with ⟨i₀, hi₀⟩
    have hi₀_s : InfiniteWord.infSlice w (i₀ + 1) m = s ∧ w (i₀ + 1 + m) = c := by
      have hlen : ((c :: s) ++ [c]).length = m + 2 := by simp [m]
      rw [hlen] at hi₀
      refine ⟨?_, ?_⟩
      · have h1 := congrArg (fun l : List Bool ↦ (l.drop 1).take m) hi₀
        rw [InfiniteWord.infSlice_drop, InfiniteWord.infSlice_take,
          Nat.min_eq_left (by omega)] at h1
        rw [List.cons_append, List.drop_succ_cons, List.drop_zero,
          List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl] at h1
        exact h1
      · have h1 := congrArg (fun l : List Bool ↦ l[m + 1]?) hi₀
        simp only [InfiniteWord.infSlice_def, List.getElem?_ofFn, show m + 1 < m + 2 by omega,
          ↓reduceDIte] at h1
        have h2 : ((c :: s) ++ [c])[m + 1]? = some c := by
          rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_right (by simp [m])]
          simp [m]
        rw [h2] at h1
        have := Option.some.inj h1
        rwa [show i₀ + 1 + m = i₀ + (m + 1) by omega]
    have hall : ∀ k : ℕ, i₀ + 1 ≤ k → InfiniteWord.infSlice w k m = s → w (k + m) = c := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk hks
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact hi₀_s.2
        · classical
          let S_prev : Finset ℕ := (Finset.range k).filter fun r ↦
            i₀ + 1 ≤ r ∧ InfiniteWord.infSlice w r m = s
          have hSne : S_prev.Nonempty := ⟨i₀ + 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt,
            le_rfl, hi₀_s.1⟩⟩
          set r := S_prev.max' hSne
          have hr_mem := Finset.mem_filter.1 (Finset.max'_mem S_prev hSne)
          have hr_lt : r < k := Finset.mem_range.1 hr_mem.1
          have hr_ge : i₀ + 1 ≤ r := hr_mem.2.1
          have hr_s : InfiniteWord.infSlice w r m = s := hr_mem.2.2
          have hr_min : ∀ t, r < t → t < k → InfiniteWord.infSlice w t m ≠ s :=
            fun t ht1 ht2 hts ↦ by
              have hle : t ≤ r := Finset.le_max' S_prev t
                (Finset.mem_filter.2 ⟨Finset.mem_range.2 ht2, by omega, hts⟩)
              omega
          have hr_c : w (r + m) = c := ih r hr_lt hr_ge hr_s
          have hk_prev : w (k - 1) = c := hno_cross_idx c r k hr_s hr_c hr_lt hks hr_min
          have hk_fac : IsFactorOfNatWord ((c :: s) ++ [w (k + m)]) w := by
            rw [isFactorOfNatWord_def]
            refine ⟨k - 1, ?_⟩
            rw [List.length_append, List.length_cons, List.length_singleton,
              show m + 1 + 1 = 1 + (m + 1) by omega, InfiniteWord.infSlice_add,
              InfiniteWord.infSlice_one, hk_prev, show k - 1 + 1 = k by omega,
              InfiniteWord.infSlice_add, InfiniteWord.infSlice_one, hks]; rfl
          exact hdet (w (k + m)) hk_fac
    obtain ⟨j, hj, hjs⟩ := hrec (((!c) :: s) ++ [!c]) hnn (i₀ + 1)
    have hlen : (((!c) :: s) ++ [!c]).length = m + 2 := by simp [m]
    rw [hlen] at hjs
    have hj_s : InfiniteWord.infSlice w (j + 1) m = s := by
      have h1 := congrArg (fun l : List Bool ↦ (l.drop 1).take m) hjs
      rw [InfiniteWord.infSlice_drop, InfiniteWord.infSlice_take,
        Nat.min_eq_left (by omega)] at h1
      rw [List.cons_append, List.drop_succ_cons, List.drop_zero,
        List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl] at h1
      exact h1
    have hj_nc : w (j + 1 + m) = !c := by
      have h1 := congrArg (fun l : List Bool ↦ l[m + 1]?) hjs
      simp only [InfiniteWord.infSlice_def, List.getElem?_ofFn, show m + 1 < m + 2 by omega,
        ↓reduceDIte] at h1
      have h2 : (((!c) :: s) ++ [!c])[m + 1]? = some (!c) := by
        rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_right (by simp [m])]
        simp [m]
      rw [h2] at h1
      have := Option.some.inj h1
      rwa [show j + 1 + m = j + (m + 1) by omega]
    have hj_c := hall (j + 1) (by omega) hj_s
    rw [hj_nc] at hj_c
    cases c <;> simp at hj_c
  rw [not_and_or] at hnot_both_rs
  rcases hnot_both_rs with hno01 | hno10
  · exact htrap false (fun b hb ↦ by cases b with | false => rfl | true => exact absurd hb hno01)
      (by simpa [List.cons_append] using h0s0) (by simpa [List.cons_append] using h1s1)
  · exact htrap true (fun b hb ↦ by cases b with | false => exact absurd hb hno10 | true => rfl)
      (by simpa [List.cons_append] using h1s1) (by simpa [List.cons_append] using h0s0)

/-- **Morse–Hedlund / Coven–Hedlund characterization**: a right-infinite binary word is Sturmian
if and only if it is balanced and not eventually periodic. -/
theorem isSturmianNatWord_iff_isBalancedNatWord_and_not_isEventuallyPeriodicOneSided
    (w : ℕ → Bool) :
    IsSturmianNatWord w ↔
      IsBalancedNatWord w ∧ ¬ InfiniteWord.IsEventuallyPeriodicOneSided w := by
  constructor
  · intro hw
    exact ⟨isBalancedNatWord_of_isSturmian hw, not_isEventuallyPeriodic_of_isSturmian hw⟩
  · rintro ⟨hbal, haper⟩
    obtain ⟨α, _, _, ρ, _, hw_mech⟩ := exists_irrational_mech_of_balanced_aperiodic hbal haper
    rw [isSturmianNatWord_iff]
    intro n
    have hge : n + 1 ≤ InfiniteWord.oneSidedComplexity w n :=
      InfiniteWord.add_one_le_oneSidedComplexity_of_not_eventually_periodic w haper n
    have hle : InfiniteWord.oneSidedComplexity w n ≤ n + 1 := by
      rcases hw_mech with rfl | rfl
      · exact complexity_le_of_lowerMechSeq α ρ n
      · exact complexity_le_of_upperMechSeq α ρ n
    omega

/-- Every lower mechanical sequence of irrational slope $\alpha \in (0, 1)$ is Sturmian. -/
theorem isSturmianNatWord_lowerMechSeq {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (ρ : ℝ) : IsSturmianNatWord (lowerMechSeq α ρ) :=
  (isSturmianNatWord_iff_isBalancedNatWord_and_not_isEventuallyPeriodicOneSided _).2
    ⟨isBalancedNatWord_lowerMechSeq ⟨hα.1.le, hα.2.le⟩ ρ,
      not_isEventuallyPeriodic_of_irrational_mech ⟨hα.1.le, hα.2.le⟩ hirr ρ _ (Or.inl rfl)⟩

/-- Every upper mechanical sequence of irrational slope $\alpha \in (0, 1)$ is Sturmian. -/
theorem isSturmianNatWord_upperMechSeq {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : Irrational α) (ρ : ℝ) : IsSturmianNatWord (upperMechSeq α ρ) :=
  (isSturmianNatWord_iff_isBalancedNatWord_and_not_isEventuallyPeriodicOneSided _).2
    ⟨isBalancedNatWord_upperMechSeq ⟨hα.1.le, hα.2.le⟩ ρ,
      not_isEventuallyPeriodic_of_irrational_mech ⟨hα.1.le, hα.2.le⟩ hirr ρ _ (Or.inr rfl)⟩

/-- **Mechanical characterization of Sturmian words**: a right-infinite binary word is Sturmian
if and only if it is a lower or upper mechanical sequence of irrational slope $\alpha \in (0, 1)$
and intercept $\rho \in [0, 1)$. -/
theorem isSturmianNatWord_iff_exists_irrational_mech (w : ℕ → Bool) :
    IsSturmianNatWord w ↔
      ∃ α ∈ Set.Ioo (0 : ℝ) 1, Irrational α ∧ ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
        w = lowerMechSeq α ρ ∨ w = upperMechSeq α ρ := by
  constructor
  · intro hw
    obtain ⟨hbal, haper⟩ :=
      (isSturmianNatWord_iff_isBalancedNatWord_and_not_isEventuallyPeriodicOneSided w).1 hw
    exact exists_irrational_mech_of_balanced_aperiodic hbal haper
  · rintro ⟨α, hα, hirr, ρ, _, rfl | rfl⟩
    · exact isSturmianNatWord_lowerMechSeq hα hirr ρ
    · exact isSturmianNatWord_upperMechSeq hα hirr ρ

end SturmianMorseHedlund

end Papers.arxiv_2103_13619

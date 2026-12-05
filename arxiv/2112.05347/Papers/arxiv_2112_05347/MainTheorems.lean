module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Tao Lü, Jin Chen, Zhi-Xiong Wen,
   and Wen Wu, "On the 2-binomial complexity of the generalized Thue-Morse words",
   arXiv:2112.05347, https://arxiv.org/abs/2112.05347
   (DOI: https://doi.org/10.1016/j.tcs.2023.114342).
   Original paper copyright (c) 2021-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2112_05347.AbelianComplexity
public import Papers.arxiv_2112_05347.FiberCounting

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact $2$-Binomial Complexity and Ultimate Periodicity of the Generalized Thue–Morse Word

This module completes Section 4, Section 3.1, Section 2.2, and Section 1 of Lü, Chen, Wen, and Wu
(`arXiv:2112.05347`):
- Theorem `\label{2:n:0}` (Theorem 4 in `main.tex`), Theorem `\label{2:n:r}` (Theorem 5),
  and Theorem `\label{main:result2}` (Theorem 3).
- Corollary 1 (ultimate periodicity with minimal period $m^2$) and Conjecture 1
  (`UltimatePeriodicityConjecture`).
- Concrete verifications of Example 1, the piecewise representative-value characterization of
  $[c, d]$, Figure 1, and the Parikh-constant morphism remark following Theorem 2.

## Main declarations

- `Papers.arxiv_2112_05347.binomialComplexity_two_mul`: Theorem `\label{2:n:0}`.
- `Papers.arxiv_2112_05347.binomialComplexity_two_not_dvd`: Theorem `\label{2:n:r}`.
- `Papers.arxiv_2112_05347.binomialComplexity_two_eq`: Theorem `\label{main:result2}` (Theorem 3).
- `Papers.arxiv_2112_05347.binomialComplexity_two_add_sq`,
  `Papers.arxiv_2112_05347.isEventuallyPeriodic_binomialComplexity_two`,
  `Papers.arxiv_2112_05347.binomialComplexity_two_period_minimal`: Corollary 1 and minimality of
  the ultimate period $m^2$.
- `Papers.arxiv_2112_05347.UltimatePeriodicityConjecture`,
  `Papers.arxiv_2112_05347.ultimatePeriodicityConjecture_iff`: Conjecture 1 (`Prop` definition).
- `Papers.arxiv_2112_05347.binomialComplexity_two_three_examples`: concrete values for $m = 3$.
- `Papers.arxiv_2112_05347.remarkParikhMorphism`,
  `Papers.arxiv_2112_05347.not_binomialEquiv_two_remark_printed`,
  `Papers.arxiv_2112_05347.remark_parikhConstant_repaired_witness`: Parikh-constant morphism
  remark and errata verification.
- `Papers.arxiv_2112_05347.example_010001_001010_values`: Example 1.
- `Papers.arxiv_2112_05347.mem_cyclicIcc_iff_val`,
  `Papers.arxiv_2112_05347.figure_one_cyclic_intervals`: piecewise $[c, d]$ characterization and
  Figure 1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.05347`):
- §1 Remark following Theorem 2 (line 149): `remarkParikhMorphism`,
  `not_binomialEquiv_two_remark_printed`, `remark_parikhConstant_repaired_witness`.
- §1 & §4 Theorem `\label{main:result2}` (lines 153–162, 755–757): `binomialComplexity_two_eq`.
- §1 Corollary (lines 164–166): `binomialComplexity_two_add_sq`,
  `isEventuallyPeriodic_binomialComplexity_two`, `binomialComplexity_two_period_minimal`.
- §1 Conjecture (lines 170–172): `UltimatePeriodicityConjecture`,
  `ultimatePeriodicityConjecture_iff`.
- §2.2 Example 1 (lines 210–217): `example_010001_001010_values`.
- §3.1 Cyclic intervals and Figure 1 (lines 263–296): `mem_cyclicIcc_iff_val`,
  `figure_one_cyclic_intervals`.
- §4 Theorem `\label{2:n:0}` (lines 666–705): `binomialComplexity_two_mul`.
- §4 Theorem `\label{2:n:r}` (lines 707–754): `binomialComplexity_two_not_dvd`.

## Formalization Notes

See `README.md#formalization-notes` for a minor typo in the non-theorem remark following
Theorem 2 (line 149 of `main.tex`). All numbered lemmas, propositions, theorems, and corollaries
in the paper hold verbatim as stated.
-/

public section

namespace Papers.arxiv_2112_05347

section MainTheorems

variable {m : ℕ} [NeZero m]

/-- For every $m \ge 3$ and $k \ge m$, the $2$-binomial complexity of the generalized Thue–Morse
word $\mathbf{t}_m$ at aligned length $k m$ satisfies
\[
  b_{\mathbf{t}_m, 2}(k m) = b_{\mathbf{t}_m, 1}(k) + m (m - 1) (m (m - 1) + 1).
\] -/
theorem binomialComplexity_two_mul (hm : 3 ≤ m) {k : ℕ} (hk : m ≤ k) :
    InfiniteWord.binomialComplexity (word m) 2 (k * m) =
      InfiniteWord.binomialComplexity (word m) 1 k + m * (m - 1) * (m * (m - 1) + 1) := by
  have hm2 : 2 ≤ m := by omega
  rw [InfiniteWord.binomialComplexity_eq_ncard_image_extendedParikhVector,
    InfiniteWord.binomialComplexity_one_eq_ncard_image_parikhVector]
  -- Partition `oneSidedLanguageOfLength (word m) (k * m)` into `F₁` (aligned, `s = 0`) and
  -- `⋃ (i, a, b) ∈ Icc 1 (m-1) × ZMod m × ZMod m, F₂(i, a, b)` (unaligned, `s = m - i`).
  set F₁ : Set (List (ZMod m)) :=
    {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (k * m) |
      ∃ v : List (ZMod m), w = [] ++ sigmaExpand m v ++ []}
  let I : Finset (ℕ × ZMod m × ZMod m) :=
    (Finset.Icc 1 (m - 1)) ×ˢ
      ((Finset.univ : Finset (ZMod m)) ×ˢ (Finset.univ : Finset (ZMod m)))
  let F₂ : ℕ × ZMod m × ZMod m → Set (List (ZMod m)) := fun t ↦
    {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (k * m) |
      ∃ v : List (ZMod m),
        w = cyclicArc m t.2.1 t.1 ++ sigmaExpand m v ++ cyclicArc m t.2.2 (m - t.1)}
  have hcov : InfiniteWord.oneSidedLanguageOfLength (word m) (k * m) =
      F₁ ∪ ⋃ t ∈ I, F₂ t := by
    ext w
    constructor
    · intro hw
      obtain ⟨j, rfl⟩ := hw
      have hdec := infSlice_decomp_canonical hm2 j (n := k * m)
        (Nat.le_mul_of_pos_left m (by omega))
      dsimp only at hdec
      by_cases hs0 : j % m = 0
      · rw [ite_eq_left hs0] at hdec
        left
        refine ⟨⟨j, rfl⟩, InfiniteWord.infSlice (word m) (j / m) (k * m / m), ?_⟩
        rw [Nat.mul_mod_left, cyclicArc_zero] at hdec
        exact hdec
      · rw [ite_eq_right hs0] at hdec
        right
        have hs_lt : j % m < m := Nat.mod_lt j (by omega)
        have hs_pos : 0 < j % m := Nat.pos_of_ne_zero hs0
        set i := m - j % m
        have hi_mem : i ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hrem : (k * m - i) % m = m - i := by
          have h1 : k * m - i = (k - 1) * m + (m - i) := by
            have : (k - 1) * m + m = k * m := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
            omega
          rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hrem] at hdec
        refine Set.mem_iUnion₂.mpr
          ⟨(i, word m (j / m) + ((j % m : ℕ) : ZMod m),
            word m (j / m + 1 + (k * m - i) / m)),
            Finset.mem_product.mpr
              ⟨hi_mem, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
            ⟨j, rfl⟩, InfiniteWord.infSlice (word m) (j / m + 1) ((k * m - i) / m), hdec⟩
    · rintro (h | h)
      · exact h.1
      · obtain ⟨t, _, ht⟩ := Set.mem_iUnion₂.mp h
        exact ht.1
  have himg_union :
      List.extendedParikhVector 2 '' InfiniteWord.oneSidedLanguageOfLength (word m) (k * m) =
        (List.extendedParikhVector 2 '' F₁) ∪ ⋃ t ∈ I, (List.extendedParikhVector 2 '' F₂ t) := by
    rw [hcov, Set.image_union, Set.image_iUnion₂]
  have hsq : m * m ≤ k * m := Nat.mul_le_mul_right m hk
  have hnil_s : ([] : List (ZMod m)) ∈ properSuffixSet m :=
    ⟨⟨0, List.nil_suffix⟩, by simp; omega⟩
  have hnil_p : ([] : List (ZMod m)) ∈ properPrefixSet m :=
    ⟨⟨0, List.nil_prefix⟩, by simp; omega⟩
  have hmem_s : ∀ t ∈ I, cyclicArc m t.2.1 t.1 ∈ properSuffixSet m := by
    intro t ht
    have hi := Finset.mem_Icc.mp (Finset.mem_product.mp ht).1
    exact ⟨⟨t.2.1 + (t.1 : ZMod m), cyclicArc_isSuffix_sigmaWord t.2.1 (by omega)⟩,
      by simp; omega⟩
  have hmem_p : ∀ t ∈ I, cyclicArc m t.2.2 (m - t.1) ∈ properPrefixSet m := by
    intro t ht
    have hi := Finset.mem_Icc.mp (Finset.mem_product.mp ht).1
    exact ⟨⟨t.2.2, cyclicArc_isPrefix_sigmaWord t.2.2 (by omega)⟩, by simp; omega⟩
  have hdisj_12 : Disjoint (List.extendedParikhVector 2 '' F₁)
      (⋃ t ∈ I, (List.extendedParikhVector 2 '' F₂ t)) := by
    rw [Set.disjoint_iUnion₂_right]
    intro t ht
    have hi := Finset.mem_Icc.mp (Finset.mem_product.mp ht).1
    refine disjoint_extendedParikhVector_of_border_ne hm hsq hnil_s hnil_p
      (hmem_s t ht) (hmem_p t ht) ?_
    left; intro h
    have := congrArg List.length h; simp at this; omega
  have hdisj_2 : Set.PairwiseDisjoint (I : Set (ℕ × ZMod m × ZMod m))
      (fun t ↦ List.extendedParikhVector 2 '' F₂ t) := by
    intro t₁ ht₁ t₂ ht₂ hne
    have h1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_coe.mp ht₁)).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_coe.mp ht₂)).1
    refine disjoint_extendedParikhVector_of_border_ne hm hsq
      (hmem_s t₁ (Finset.mem_coe.mp ht₁)) (hmem_p t₁ (Finset.mem_coe.mp ht₁))
      (hmem_s t₂ (Finset.mem_coe.mp ht₂)) (hmem_p t₂ (Finset.mem_coe.mp ht₂)) ?_
    by_contra hnot
    push Not at hnot
    have ⟨hi_eq, ha_eq⟩ := cyclicArc_inj h1.1 hnot.1
    have ⟨_, hb_eq⟩ := cyclicArc_inj (by omega : 1 ≤ m - t₁.1) hnot.2
    exact hne (Prod.ext hi_eq (Prod.ext ha_eq hb_eq))
  have hfin_lang : (InfiniteWord.oneSidedLanguageOfLength (word m) (k * m)).Finite :=
    InfiniteWord.oneSidedLanguageOfLength_finite (word m) (k * m)
  have hfin_F1 : (List.extendedParikhVector 2 '' F₁).Finite :=
    Set.Finite.image _ (hfin_lang.subset fun _ h ↦ h.1)
  have hfin_F2 : ∀ t ∈ I, (List.extendedParikhVector 2 '' F₂ t).Finite := fun t _ ↦
    Set.Finite.image _ (hfin_lang.subset fun _ h ↦ h.1)
  rw [himg_union, Set.ncard_union_eq hdisj_12 hfin_F1 (I.finite_toSet.biUnion hfin_F2),
    ncard_biUnion_finset I _ hfin_F2 hdisj_2]
  -- Evaluate Term 1: `(extendedParikhVector 2 '' F₁).ncard` equals abelian complexity at `k`.
  have hterm1 : (List.extendedParikhVector 2 '' F₁).ncard =
      (List.parikhVector '' InfiniteWord.oneSidedLanguageOfLength (word m) k).ncard := by
    classical
    let Φ : (ZMod m → ℕ) → ({x : List (ZMod m) // x.length ≤ 2} → ℕ) := fun p ↦
      if h : ∃ v ∈ InfiniteWord.oneSidedLanguageOfLength (word m) k, List.parikhVector v = p then
        List.extendedParikhVector 2 (sigmaExpand m (Classical.choose h))
      else 0
    have hΦ_eq : ∀ v ∈ InfiniteWord.oneSidedLanguageOfLength (word m) k,
        Φ (List.parikhVector v) = List.extendedParikhVector 2 (sigmaExpand m v) := by
      intro v hv
      have hex : ∃ v' ∈ InfiniteWord.oneSidedLanguageOfLength (word m) k,
          List.parikhVector v' = List.parikhVector v := ⟨v, hv, rfl⟩
      simp only [Φ, hex, ↓reduceDIte]
      have hp := (Classical.choose_spec hex).2
      exact List.binomialEquiv_iff_extendedParikhVector_eq.mp
        ((sigmaExpand_binomialEquiv_two_iff hm2 _ _).mpr
          (List.binomialEquiv_one_iff_parikhVector_eq.mpr hp))
    have hΦ_img : Φ '' (List.parikhVector '' InfiniteWord.oneSidedLanguageOfLength (word m) k) =
        List.extendedParikhVector 2 '' F₁ := by
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        rw [hΦ_eq v hv]
        obtain ⟨q, rfl⟩ := hv
        refine ⟨sigmaExpand m (InfiniteWord.infSlice (word m) q k), ?_, rfl⟩
        refine ⟨⟨m * q, by rw [mul_comm k m, infSlice_word_mul hm2]⟩,
          InfiniteWord.infSlice (word m) q k, by simp⟩
      · rintro ⟨_, ⟨hw, v, rfl⟩, rfl⟩
        simp only [List.nil_append, List.append_nil] at hw ⊢
        have hvlen : v.length = k := by
          have := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hw
          simp only [length_sigmaExpand] at this
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (this.trans (mul_comm k m))
        have hv_mem : v ∈ InfiniteWord.oneSidedLanguageOfLength (word m) k := by
          obtain ⟨j, hj⟩ := hw
          have hj' : InfiniteWord.infSlice (word m) j (m * v.length) = sigmaExpand m v := by
            rwa [hvlen, mul_comm m k]
          obtain ⟨_, hv_eq⟩ := dvd_and_eq_infSlice_of_infSlice_eq_sigmaExpand hm2 (by omega) hj'
          exact ⟨j / m, by rw [← hvlen]; exact hv_eq.symm⟩
        exact ⟨List.parikhVector v, ⟨v, hv_mem, rfl⟩, hΦ_eq v hv_mem⟩
    have hΦ_inj : Set.InjOn Φ
        (List.parikhVector '' InfiniteWord.oneSidedLanguageOfLength (word m) k) := by
      rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ heq
      rw [hΦ_eq v₁ hv₁, hΦ_eq v₂ hv₂] at heq
      exact List.binomialEquiv_one_iff_parikhVector_eq.mp
        ((sigmaExpand_binomialEquiv_two_iff hm2 v₁ v₂).mp
          (List.binomialEquiv_iff_extendedParikhVector_eq.mpr heq))
    rw [← hΦ_img, Set.InjOn.ncard_image hΦ_inj]
  -- Evaluate Term 2: sum over `I = Icc 1 (m-1) × ZMod m × ZMod m`.
  have hterm2 : ∑ t ∈ I, (List.extendedParikhVector 2 '' F₂ t).ncard =
      m * (m - 1) * (m * (m - 1) + 1) := by
    have hpt : ∀ t ∈ I, (List.extendedParikhVector 2 '' F₂ t).ncard =
        if ((k + 1 : ℕ) : ZMod m) = t.2.2 - (t.2.1 + (t.1 : ZMod m)) + 1 then 1 else m := by
      intro ⟨i, a, b⟩ ht
      have hi := Finset.mem_Icc.mp (Finset.mem_product.mp ht).1
      have hi1 : 1 ≤ i := hi.1
      have him : i ≤ m - 1 := hi.2
      have hkm : i + m * (k - 1) + (m - i) = k * m := by
        have : m * (k - 1) + m = k * m := by
          rw [mul_comm, ← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
      have hF₂_eq : F₂ (i, a, b) =
          {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (i + m * (k - 1) + (m - i)) |
            ∃ v : List (ZMod m), v.length = k - 1 ∧
              w = cyclicArc m a i ++ sigmaExpand m v ++ cyclicArc m b (m - i)} := by
        ext w
        simp only [F₂, Set.mem_ofPred_eq, hkm]
        constructor
        · rintro ⟨hw, v, rfl⟩
          have hlen := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hw
          simp only [List.length_append, length_cyclicArc, length_sigmaExpand] at hlen
          have hvlen : v.length = k - 1 := by
            have : m * v.length = m * (k - 1) := by omega
            exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) this
          exact ⟨hw, v, hvlen, rfl⟩
        · rintro ⟨hw, v, _, rfl⟩
          exact ⟨hw, v, rfl⟩
      rw [hF₂_eq]
      have hres := ncard_fiber_both (i := i) (l := m - i) (L := k - 1) hm hi1 (by omega)
        (by omega) (by omega) (by omega) (hkm.symm ▸ hsq) (by omega) a b
      rw [show k - 1 + 2 = k + 1 by omega] at hres
      exact hres
    rw [Finset.sum_congr rfl hpt]
    dsimp only [I]
    rw [Finset.sum_product]
    have hinner : ∀ i ∈ Finset.Icc 1 (m - 1),
        ∑ ab ∈ (Finset.univ : Finset (ZMod m)) ×ˢ (Finset.univ : Finset (ZMod m)),
          (if ((k + 1 : ℕ) : ZMod m) = ab.2 - (ab.1 + (i : ZMod m)) + 1 then 1 else m) =
        m * (m * (m - 1) + 1) := by
      intro i _
      rw [Finset.univ_product_univ]
      exact sum_fiber_both_pairs ((k + 1 : ℕ) : ZMod m) (i : ZMod m)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    rw [show m - 1 + 1 - 1 = m - 1 by omega]
    ring
  rw [hterm1, hterm2]

/-- For every $m \ge 3$ and $n \ge m^2$ with $m \nmid n$, the $2$-binomial complexity of the
generalized Thue–Morse word $\mathbf{t}_m$ at length $n$ equals
\[
  b_{\mathbf{t}_m, 2}(n) = m^4 - 2 m^3 + 2 m^2.
\] -/
theorem binomialComplexity_two_not_dvd (hm : 3 ≤ m) {n : ℕ} (hn : m ^ 2 ≤ n) (hndvd : ¬ m ∣ n) :
    InfiniteWord.binomialComplexity (word m) 2 n = m ^ 4 - 2 * m ^ 3 + 2 * m ^ 2 := by
  have hn_mul : m * m ≤ n := by rwa [← pow_two]
  have hm2 : 2 ≤ m := by omega
  set k := n / m
  set r := n % m
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hrm : r < m := Nat.mod_lt n (by omega)
  have hk : m ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr hn_mul
  have hnr : n = k * m + r := by
    rw [mul_comm k m]
    exact (Nat.div_add_mod n m).symm
  have hnr' : n = m * k + r := by rw [mul_comm m k]; exact hnr
  rw [InfiniteWord.binomialComplexity_eq_ncard_image_extendedParikhVector]
  -- Partition `oneSidedLanguageOfLength (word m) n` into four disjoint families `S₁, S₂, S₃, S₄`:
  -- S₁: `a|_r ++ sigma m v` (`a : ZMod m`, `|v| = k`),
  -- S₂: `sigma m v ++ b|_r` (`b : ZMod m`, `|v| = k`),
  -- S₃: `a|_i ++ sigma m v ++ b|_{r - i}` (`i ∈ [1, r - 1]`, `a, b : ZMod m`, `|v| = k`),
  -- S₄: `a|_i ++ sigma m v ++ b|_{m + r - i}` (`i ∈ [r + 1, m - 1]`, `|v| = k - 1`).
  let S₁ : ZMod m → Set (List (ZMod m)) := fun a ↦
    {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n |
      ∃ v : List (ZMod m), w = cyclicArc m a r ++ sigmaExpand m v ++ []}
  let S₂ : ZMod m → Set (List (ZMod m)) := fun b ↦
    {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n |
      ∃ v : List (ZMod m), w = [] ++ sigmaExpand m v ++ cyclicArc m b r}
  let I₃ : Finset (ℕ × ZMod m × ZMod m) :=
    (Finset.Icc 1 (r - 1)) ×ˢ
      ((Finset.univ : Finset (ZMod m)) ×ˢ (Finset.univ : Finset (ZMod m)))
  let S₃ : ℕ × ZMod m × ZMod m → Set (List (ZMod m)) := fun t ↦
    {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n |
      ∃ v : List (ZMod m),
        w = cyclicArc m t.2.1 t.1 ++ sigmaExpand m v ++ cyclicArc m t.2.2 (r - t.1)}
  let I₄ : Finset (ℕ × ZMod m × ZMod m) :=
    (Finset.Icc (r + 1) (m - 1)) ×ˢ
      ((Finset.univ : Finset (ZMod m)) ×ˢ (Finset.univ : Finset (ZMod m)))
  let S₄ : ℕ × ZMod m × ZMod m → Set (List (ZMod m)) := fun t ↦
    {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n |
      ∃ v : List (ZMod m),
        w = cyclicArc m t.2.1 t.1 ++ sigmaExpand m v ++ cyclicArc m t.2.2 (m + r - t.1)}
  let U₁ := ⋃ a ∈ (Finset.univ : Finset (ZMod m)), List.extendedParikhVector 2 '' S₁ a
  let U₂ := ⋃ b ∈ (Finset.univ : Finset (ZMod m)), List.extendedParikhVector 2 '' S₂ b
  let U₃ := ⋃ t ∈ I₃, List.extendedParikhVector 2 '' S₃ t
  let U₄ := ⋃ t ∈ I₄, List.extendedParikhVector 2 '' S₄ t
  -- Step 1: Cover `oneSidedLanguageOfLength (word m) n` by `S₁, S₂, S₃, S₄`.
  have hcov : InfiniteWord.oneSidedLanguageOfLength (word m) n =
      (⋃ a ∈ (Finset.univ : Finset (ZMod m)), S₁ a) ∪
      (⋃ b ∈ (Finset.univ : Finset (ZMod m)), S₂ b) ∪
      (⋃ t ∈ I₃, S₃ t) ∪ (⋃ t ∈ I₄, S₄ t) := by
    ext w
    constructor
    · intro hw
      obtain ⟨j, rfl⟩ := hw
      have hdec := infSlice_decomp_canonical hm2 j (n := n) (by nlinarith)
      dsimp only at hdec
      by_cases hs0 : j % m = 0
      · rw [ite_eq_left hs0] at hdec
        left; left; right
        exact Set.mem_iUnion₂.mpr ⟨word m (j / m + n / m), Finset.mem_univ _,
          ⟨j, rfl⟩, InfiniteWord.infSlice (word m) (j / m) (n / m), hdec⟩
      · rw [ite_eq_right hs0] at hdec
        have hs_lt : j % m < m := Nat.mod_lt j (by omega)
        have hs_pos : 0 < j % m := Nat.pos_of_ne_zero hs0
        set i := m - j % m
        have hi1 : 1 ≤ i := by omega
        have him : i < m := by omega
        rcases lt_trichotomy i r with hir | hir_eq | hri
        · have hrem : (n - i) % m = r - i := by
            have h1 : n - i = k * m + (r - i) := by omega
            rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hrem] at hdec
          left; right
          exact Set.mem_iUnion₂.mpr
            ⟨(i, word m (j / m) + ((j % m : ℕ) : ZMod m), word m (j / m + 1 + (n - i) / m)),
              Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, by omega⟩,
                Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
              ⟨j, rfl⟩, InfiniteWord.infSlice (word m) (j / m + 1) ((n - i) / m), hdec⟩
        · have hrem : (n - i) % m = 0 := by
            have h1 : n - i = k * m := by omega
            rw [h1, Nat.mul_mod_left]
          rw [hrem, cyclicArc_zero, hir_eq] at hdec
          left; left; left
          exact Set.mem_iUnion₂.mpr
            ⟨word m (j / m) + ((j % m : ℕ) : ZMod m), Finset.mem_univ _,
              ⟨j, rfl⟩, _, hdec⟩
        · have hrem : (n - i) % m = m + r - i := by
            have h1 : n - i = (k - 1) * m + (m + r - i) := by
              have : (k - 1) * m + m = k * m := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
              omega
            rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hrem] at hdec
          right
          exact Set.mem_iUnion₂.mpr
            ⟨(i, word m (j / m) + ((j % m : ℕ) : ZMod m), word m (j / m + 1 + (n - i) / m)),
              Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
              ⟨j, rfl⟩, InfiniteWord.infSlice (word m) (j / m + 1) ((n - i) / m), hdec⟩
    · rintro (((h | h) | h) | h) <;>
        (obtain ⟨_, _, hx⟩ := Set.mem_iUnion₂.mp h; exact hx.1)
  have himg : List.extendedParikhVector 2 '' InfiniteWord.oneSidedLanguageOfLength (word m) n =
      U₁ ∪ U₂ ∪ U₃ ∪ U₄ := by
    rw [hcov, Set.image_union, Set.image_union, Set.image_union,
      Set.image_iUnion₂, Set.image_iUnion₂, Set.image_iUnion₂, Set.image_iUnion₂]
  -- Step 2: Membership in `properSuffixSet` / `properPrefixSet` and pairwise disjointness.
  have hnil_s : ([] : List (ZMod m)) ∈ properSuffixSet m :=
    ⟨⟨0, List.nil_suffix⟩, by simp; omega⟩
  have hnil_p : ([] : List (ZMod m)) ∈ properPrefixSet m :=
    ⟨⟨0, List.nil_prefix⟩, by simp; omega⟩
  have hs_arc : ∀ (x : ZMod m) {l : ℕ}, l < m → cyclicArc m x l ∈ properSuffixSet m :=
    fun x {l} hl ↦ ⟨⟨x + (l : ZMod m), cyclicArc_isSuffix_sigmaWord x hl.le⟩, by simpa using hl⟩
  have hp_arc : ∀ (x : ZMod m) {l : ℕ}, l < m → cyclicArc m x l ∈ properPrefixSet m :=
    fun x {l} hl ↦ ⟨⟨x, cyclicArc_isPrefix_sigmaWord x hl.le⟩, by simpa using hl⟩
  have hdisj_12 : Disjoint U₁ U₂ := by
    rw [Set.disjoint_iUnion₂_left]
    intro a _; rw [Set.disjoint_iUnion₂_right]; intro b _
    refine disjoint_extendedParikhVector_of_border_ne hm hn_mul
      (hs_arc a hrm) hnil_p hnil_s (hp_arc b hrm) ?_
    left; intro h; have := congrArg List.length h; simp at this; omega
  have hdisj_12_3 : Disjoint (U₁ ∪ U₂) U₃ := by
    rw [Set.disjoint_union_left]
    constructor
    · rw [Set.disjoint_iUnion₂_left]; intro a _; rw [Set.disjoint_iUnion₂_right]; intro t ht
      have hi := Finset.mem_Icc.mp (Finset.mem_product.mp ht).1
      refine disjoint_extendedParikhVector_of_border_ne hm hn_mul (hs_arc a hrm) hnil_p
        (hs_arc t.2.1 (by omega)) (hp_arc t.2.2 (by omega)) ?_
      right; intro h; have := congrArg List.length h; simp at this; omega
    · rw [Set.disjoint_iUnion₂_left]; intro b _; rw [Set.disjoint_iUnion₂_right]; intro t ht
      have hi := Finset.mem_Icc.mp (Finset.mem_product.mp ht).1
      refine disjoint_extendedParikhVector_of_border_ne hm hn_mul hnil_s (hp_arc b hrm)
        (hs_arc t.2.1 (by omega)) (hp_arc t.2.2 (by omega)) ?_
      left; intro h; have := congrArg List.length h; simp at this; omega
  have hdisj_123_4 : Disjoint (U₁ ∪ U₂ ∪ U₃) U₄ := by
    rw [Set.disjoint_union_left, Set.disjoint_union_left]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Set.disjoint_iUnion₂_left]; intro a _; rw [Set.disjoint_iUnion₂_right]; intro t ht
      have hi := Finset.mem_Icc.mp (Finset.mem_product.mp ht).1
      refine disjoint_extendedParikhVector_of_border_ne hm hn_mul (hs_arc a hrm) hnil_p
        (hs_arc t.2.1 (by omega)) (hp_arc t.2.2 (by omega)) ?_
      right; intro h; have := congrArg List.length h; simp at this; omega
    · rw [Set.disjoint_iUnion₂_left]; intro b _; rw [Set.disjoint_iUnion₂_right]; intro t ht
      have hi := Finset.mem_Icc.mp (Finset.mem_product.mp ht).1
      refine disjoint_extendedParikhVector_of_border_ne hm hn_mul hnil_s (hp_arc b hrm)
        (hs_arc t.2.1 (by omega)) (hp_arc t.2.2 (by omega)) ?_
      left; intro h; have := congrArg List.length h; simp at this; omega
    · rw [Set.disjoint_iUnion₂_left]; intro t₁ ht₁; rw [Set.disjoint_iUnion₂_right]; intro t₂ ht₂
      have h1 := Finset.mem_Icc.mp (Finset.mem_product.mp ht₁).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_product.mp ht₂).1
      refine disjoint_extendedParikhVector_of_border_ne hm hn_mul
        (hs_arc t₁.2.1 (by omega)) (hp_arc t₁.2.2 (by omega))
        (hs_arc t₂.2.1 (by omega)) (hp_arc t₂.2.2 (by omega)) ?_
      left; intro h; have := congrArg List.length h; simp at this; omega
  have hfin_lang := InfiniteWord.oneSidedLanguageOfLength_finite (word m) n
  have hfin_1 : ∀ a ∈ (Finset.univ : Finset (ZMod m)),
      (List.extendedParikhVector 2 '' S₁ a).Finite :=
    fun _ _ ↦ Set.Finite.image _ (hfin_lang.subset fun _ h ↦ h.1)
  have hfin_2 : ∀ b ∈ (Finset.univ : Finset (ZMod m)),
      (List.extendedParikhVector 2 '' S₂ b).Finite :=
    fun _ _ ↦ Set.Finite.image _ (hfin_lang.subset fun _ h ↦ h.1)
  have hfin_3 : ∀ t ∈ I₃, (List.extendedParikhVector 2 '' S₃ t).Finite :=
    fun _ _ ↦ Set.Finite.image _ (hfin_lang.subset fun _ h ↦ h.1)
  have hfin_4 : ∀ t ∈ I₄, (List.extendedParikhVector 2 '' S₄ t).Finite :=
    fun _ _ ↦ Set.Finite.image _ (hfin_lang.subset fun _ h ↦ h.1)
  have hfinU₁ : U₁.Finite := Finset.univ.finite_toSet.biUnion hfin_1
  have hfinU₂ : U₂.Finite := Finset.univ.finite_toSet.biUnion hfin_2
  have hfinU₃ : U₃.Finite := I₃.finite_toSet.biUnion hfin_3
  have hfinU₄ : U₄.Finite := I₄.finite_toSet.biUnion hfin_4
  rw [himg, Set.ncard_union_eq hdisj_123_4 ((hfinU₁.union hfinU₂).union hfinU₃) hfinU₄,
    Set.ncard_union_eq hdisj_12_3 (hfinU₁.union hfinU₂) hfinU₃,
    Set.ncard_union_eq hdisj_12 hfinU₁ hfinU₂]
  -- Step 3: Evaluate `U₁.ncard`, `U₂.ncard`, `U₃.ncard`, `U₄.ncard`.
  have hU₁ : U₁.ncard = m * (1 + m * (m - 1) / 2) := by
    have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (ZMod m)) : Set (ZMod m))
        (fun a ↦ List.extendedParikhVector 2 '' S₁ a) := by
      intro a₁ _ a₂ _ hne
      refine disjoint_extendedParikhVector_of_border_ne hm hn_mul (hs_arc a₁ hrm) hnil_p
        (hs_arc a₂ hrm) hnil_p ?_
      left; intro h; exact hne (cyclicArc_inj hr1 h).2
    rw [ncard_biUnion_finset Finset.univ _ hfin_1 hpw]
    have hpt : ∀ a : ZMod m,
        (List.extendedParikhVector 2 '' S₁ a).ncard = 1 + m * (m - 1) / 2 := by
      intro a
      have hS_eq : S₁ a = {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (r + m * k) |
          ∃ v : List (ZMod m), v.length = k ∧ w = cyclicArc m a r ++ sigmaExpand m v} := by
        ext w
        simp only [S₁, Set.mem_ofPred_eq, List.append_nil, show r + m * k = n by omega]
        constructor
        · rintro ⟨hw, v, rfl⟩
          have hlen := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hw
          simp only [List.length_append, length_cyclicArc, length_sigmaExpand] at hlen
          have : m * v.length = m * k := by omega
          exact ⟨hw, v, Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) this, rfl⟩
        · rintro ⟨hw, v, _, rfl⟩; exact ⟨hw, v, rfl⟩
      rw [hS_eq]
      exact ncard_fiber_left hm hk hr1 hrm a
    simp [hpt, ZMod.card]
  have hU₂ : U₂.ncard = m * (1 + m * (m - 1) / 2) := by
    have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (ZMod m)) : Set (ZMod m))
        (fun b ↦ List.extendedParikhVector 2 '' S₂ b) := by
      intro b₁ _ b₂ _ hne
      refine disjoint_extendedParikhVector_of_border_ne hm hn_mul hnil_s (hp_arc b₁ hrm)
        hnil_s (hp_arc b₂ hrm) ?_
      right; intro h; exact hne (cyclicArc_inj hr1 h).2
    rw [ncard_biUnion_finset Finset.univ _ hfin_2 hpw]
    have hpt : ∀ b : ZMod m,
        (List.extendedParikhVector 2 '' S₂ b).ncard = 1 + m * (m - 1) / 2 := by
      intro b
      have hS_eq : S₂ b = {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (m * k + r) |
          ∃ v : List (ZMod m), v.length = k ∧ w = sigmaExpand m v ++ cyclicArc m b r} := by
        ext w
        simp only [S₂, Set.mem_ofPred_eq, List.nil_append, show m * k + r = n by omega]
        constructor
        · rintro ⟨hw, v, rfl⟩
          have hlen := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hw
          simp only [List.length_append, length_cyclicArc, length_sigmaExpand] at hlen
          have : m * v.length = m * k := by omega
          exact ⟨hw, v, Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) this, rfl⟩
        · rintro ⟨hw, v, _, rfl⟩; exact ⟨hw, v, rfl⟩
      rw [hS_eq]
      exact ncard_fiber_right hm hk hr1 hrm b
    simp [hpt, ZMod.card]
  have hU₃ : U₃.ncard = (r - 1) * (m * (m * (m - 1) + 1)) := by
    have hpw : Set.PairwiseDisjoint (I₃ : Set (ℕ × ZMod m × ZMod m))
        (fun t ↦ List.extendedParikhVector 2 '' S₃ t) := by
      intro t₁ ht₁ t₂ ht₂ hne
      have h1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_coe.mp ht₁)).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_coe.mp ht₂)).1
      refine disjoint_extendedParikhVector_of_border_ne hm hn_mul
        (hs_arc t₁.2.1 (by omega)) (hp_arc t₁.2.2 (by omega))
        (hs_arc t₂.2.1 (by omega)) (hp_arc t₂.2.2 (by omega)) ?_
      by_contra hnot; push Not at hnot
      have ⟨hi_eq, ha_eq⟩ := cyclicArc_inj h1.1 hnot.1
      have ⟨_, hb_eq⟩ := cyclicArc_inj (by omega : 1 ≤ r - t₁.1) hnot.2
      exact hne (Prod.ext hi_eq (Prod.ext ha_eq hb_eq))
    rw [ncard_biUnion_finset I₃ _ hfin_3 hpw]
    have hpt : ∀ t ∈ I₃, (List.extendedParikhVector 2 '' S₃ t).ncard =
        if ((k + 2 : ℕ) : ZMod m) = t.2.2 - (t.2.1 + (t.1 : ZMod m)) + 1 then 1 else m := by
      intro ⟨i, a, b⟩ ht
      have hi := Finset.mem_Icc.mp (Finset.mem_product.mp ht).1
      have hi1 : 1 ≤ i := hi.1
      have hir : i ≤ r - 1 := hi.2
      have hlen_eq : i + m * k + (r - i) = n := by omega
      have hS_eq : S₃ (i, a, b) =
          {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (i + m * k + (r - i)) |
            ∃ v : List (ZMod m), v.length = k ∧
              w = cyclicArc m a i ++ sigmaExpand m v ++ cyclicArc m b (r - i)} := by
        ext w; simp only [S₃, Set.mem_ofPred_eq, hlen_eq]
        constructor
        · rintro ⟨hw, v, rfl⟩
          have hlen := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hw
          simp only [List.length_append, length_cyclicArc, length_sigmaExpand] at hlen
          have : m * v.length = m * k := by omega
          exact ⟨hw, v, Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) this, rfl⟩
        · rintro ⟨hw, v, _, rfl⟩; exact ⟨hw, v, rfl⟩
      rw [hS_eq]
      exact ncard_fiber_both (i := i) (l := r - i) (L := k) hm hi1 (by omega) (by omega)
        (by omega) (by omega) (hlen_eq.symm ▸ hn_mul) (by omega) a b
    rw [Finset.sum_congr rfl hpt]
    dsimp only [I₃]
    rw [Finset.sum_product]
    have hinner : ∀ i ∈ Finset.Icc 1 (r - 1),
        ∑ ab ∈ (Finset.univ : Finset (ZMod m)) ×ˢ (Finset.univ : Finset (ZMod m)),
          (if ((k + 2 : ℕ) : ZMod m) = ab.2 - (ab.1 + (i : ZMod m)) + 1 then 1 else m) =
        m * (m * (m - 1) + 1) := by
      intro i _
      rw [Finset.univ_product_univ]
      exact sum_fiber_both_pairs ((k + 2 : ℕ) : ZMod m) (i : ZMod m)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    rw [show r - 1 + 1 - 1 = r - 1 by omega]
  have hU₄ : U₄.ncard = (m - r - 1) * (m * (m * (m - 1) + 1)) := by
    have hpw : Set.PairwiseDisjoint (I₄ : Set (ℕ × ZMod m × ZMod m))
        (fun t ↦ List.extendedParikhVector 2 '' S₄ t) := by
      intro t₁ ht₁ t₂ ht₂ hne
      have h1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_coe.mp ht₁)).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_coe.mp ht₂)).1
      refine disjoint_extendedParikhVector_of_border_ne hm hn_mul
        (hs_arc t₁.2.1 (by omega)) (hp_arc t₁.2.2 (by omega))
        (hs_arc t₂.2.1 (by omega)) (hp_arc t₂.2.2 (by omega)) ?_
      by_contra hnot; push Not at hnot
      have ⟨hi_eq, ha_eq⟩ := cyclicArc_inj (by omega : 1 ≤ t₁.1) hnot.1
      have ⟨_, hb_eq⟩ := cyclicArc_inj (by omega : 1 ≤ m + r - t₁.1) hnot.2
      exact hne (Prod.ext hi_eq (Prod.ext ha_eq hb_eq))
    rw [ncard_biUnion_finset I₄ _ hfin_4 hpw]
    have hpt : ∀ t ∈ I₄, (List.extendedParikhVector 2 '' S₄ t).ncard =
        if ((k + 1 : ℕ) : ZMod m) = t.2.2 - (t.2.1 + (t.1 : ZMod m)) + 1 then 1 else m := by
      intro ⟨i, a, b⟩ ht
      have hi := Finset.mem_Icc.mp (Finset.mem_product.mp ht).1
      have hi_lo : r + 1 ≤ i := hi.1
      have hi_hi : i ≤ m - 1 := hi.2
      have hlen_eq : i + m * (k - 1) + (m + r - i) = n := by
        have : m * (k - 1) + m = m * k := by
          rw [mul_comm m (k - 1), ← Nat.add_one_mul, Nat.sub_add_cancel (by omega), mul_comm]
        omega
      have hS_eq : S₄ (i, a, b) =
          {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (i + m * (k - 1) + (m + r - i)) |
            ∃ v : List (ZMod m), v.length = k - 1 ∧
              w = cyclicArc m a i ++ sigmaExpand m v ++ cyclicArc m b (m + r - i)} := by
        ext w; simp only [S₄, Set.mem_ofPred_eq, hlen_eq]
        constructor
        · rintro ⟨hw, v, rfl⟩
          have hlen := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hw
          simp only [List.length_append, length_cyclicArc, length_sigmaExpand] at hlen
          have : m * v.length = m * (k - 1) := by omega
          exact ⟨hw, v, Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) this, rfl⟩
        · rintro ⟨hw, v, _, rfl⟩; exact ⟨hw, v, rfl⟩
      rw [hS_eq]
      have hres := ncard_fiber_both (i := i) (l := m + r - i) (L := k - 1) hm
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (hlen_eq.symm ▸ hn_mul) (by omega) a b
      rw [show k - 1 + 2 = k + 1 by omega] at hres
      exact hres
    rw [Finset.sum_congr rfl hpt]
    dsimp only [I₄]
    rw [Finset.sum_product]
    have hinner : ∀ i ∈ Finset.Icc (r + 1) (m - 1),
        ∑ ab ∈ (Finset.univ : Finset (ZMod m)) ×ˢ (Finset.univ : Finset (ZMod m)),
          (if ((k + 1 : ℕ) : ZMod m) = ab.2 - (ab.1 + (i : ZMod m)) + 1 then 1 else m) =
        m * (m * (m - 1) + 1) := by
      intro i _
      rw [Finset.univ_product_univ]
      exact sum_fiber_both_pairs ((k + 1 : ℕ) : ZMod m) (i : ZMod m)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    rw [show m - 1 + 1 - (r + 1) = m - r - 1 by omega]
  -- Step 4: Sum all four parts.
  rw [hU₁, hU₂, hU₃, hU₄]
  have h2dvd : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨j * (m - 1), ?_⟩
      rw [hj]; ring
    · refine ⟨m * j, ?_⟩
      have hsub : m - 1 = 2 * j := by omega
      rw [hsub]; ring
  obtain ⟨t, ht⟩ := h2dvd
  rw [ht, Nat.mul_div_cancel_left t (by omega)]
  have h2m3 : 2 * m ^ 3 ≤ m ^ 4 := by
    have : 2 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right (m ^ 3) (by omega)
    simpa [pow_succ'] using this
  zify [hm, (by omega : 1 ≤ m), (by omega : 1 ≤ r), (by omega : r ≤ m),
    (by omega : 1 ≤ m - r), h2m3]
  have htZ : (m : ℤ) * ((m : ℤ) - 1) = 2 * (t : ℤ) := by
    have := congrArg (Nat.cast : ℕ → ℤ) ht
    push_cast [show 1 ≤ m by omega] at this
    exact this
  linear_combination - (m : ℤ) * ((m : ℤ) - 1) * htZ

/-- For every $m \ge 3$ and every $n \ge m^2$, the $2$-binomial complexity of the generalized
Thue–Morse word $\mathbf{t}_m$ satisfies
\[
  b_{\mathbf{t}_m, 2}(n) = \begin{cases}
    b_{\mathbf{t}_m, 1}(n / m) + m (m - 1) (m (m - 1) + 1), & \text{if } m \mid n; \\
    m^4 - 2 m^3 + 2 m^2, & \text{otherwise.}
  \end{cases}
\] -/
theorem binomialComplexity_two_eq (hm : 3 ≤ m) {n : ℕ} (hn : m ^ 2 ≤ n) :
    InfiniteWord.binomialComplexity (word m) 2 n =
      if m ∣ n then
        InfiniteWord.binomialComplexity (word m) 1 (n / m) + m * (m - 1) * (m * (m - 1) + 1)
      else m ^ 4 - 2 * m ^ 3 + 2 * m ^ 2 := by
  have hn_mul : m * m ≤ n := by rwa [← pow_two]
  by_cases hdvd : m ∣ n
  · rw [ite_eq_left hdvd]
    have hk : m ≤ n / m := (Nat.le_div_iff_mul_le (by omega)).mpr hn_mul
    have hmul : (n / m) * m = n := Nat.div_mul_cancel hdvd
    conv_lhs => rw [← hmul]
    exact binomialComplexity_two_mul hm hk
  · rw [ite_eq_right hdvd]
    exact binomialComplexity_two_not_dvd hm hn hdvd

/-- Periodicity of $b_{\mathbf{t}_m, 2}$ with period $m^2$ for all $m \ge 3$ and $n \ge m^2$:
$b_{\mathbf{t}_m, 2}(n + m^2) = b_{\mathbf{t}_m, 2}(n)$. -/
theorem binomialComplexity_two_add_sq (hm : 3 ≤ m) {n : ℕ} (hn : m ^ 2 ≤ n) :
    InfiniteWord.binomialComplexity (word m) 2 (n + m ^ 2) =
      InfiniteWord.binomialComplexity (word m) 2 n := by
  have hm2 : 2 ≤ m := by omega
  have hn_mul : m * m ≤ n := by rwa [← pow_two]
  have hn' : m ^ 2 ≤ n + m ^ 2 := le_trans hn (Nat.le_add_right _ _)
  rw [binomialComplexity_two_eq hm hn', binomialComplexity_two_eq hm hn]
  have hdvd_iff : m ∣ n + m ^ 2 ↔ m ∣ n := by
    rw [pow_two]
    exact Nat.dvd_add_left (dvd_mul_left m m)
  by_cases hdvd : m ∣ n
  · rw [ite_eq_left (hdvd_iff.mpr hdvd), ite_eq_left hdvd]
    have hk : m ≤ n / m := (Nat.le_div_iff_mul_le (by omega)).mpr hn_mul
    have hdiv : (n + m ^ 2) / m = n / m + m := by
      rw [pow_two, Nat.add_mul_div_left _ _ (by omega)]
    rw [hdiv, binomialComplexity_one_eq hm2 (by omega), binomialComplexity_one_eq hm2 hk,
      abelianComplexityFormula_add]
  · rw [ite_eq_right (mt hdvd_iff.mp hdvd), ite_eq_right hdvd]

/-- For every $m \ge 3$, the $2$-binomial complexity $b_{\mathbf{t}_m, 2}$ of the generalized
Thue–Morse word $\mathbf{t}_m$ is ultimately periodic with period $m^2$ starting at $n = m^2$. -/
theorem isEventuallyPeriodic_binomialComplexity_two (hm : 3 ≤ m) :
    InfiniteWord.IsEventuallyPeriodicOneSided
      (fun n ↦ InfiniteWord.binomialComplexity (word m) 2 n) ∧
    ∀ n : ℕ, m ^ 2 ≤ n →
      InfiniteWord.binomialComplexity (word m) 2 (n + m ^ 2) =
        InfiniteWord.binomialComplexity (word m) 2 n :=
  ⟨⟨m ^ 2, Nat.pow_pos (by omega), m ^ 2, fun _ hn ↦ binomialComplexity_two_add_sq hm hn⟩,
    fun _ hn ↦ binomialComplexity_two_add_sq hm hn⟩

/-- Minimality of the ultimate period $m^2$ of $b_{\mathbf{t}_m, 2}$: for every $m \ge 3$ and
every $0 < p < m^2$, $b_{\mathbf{t}_m, 2}(m^2 + p) \ne b_{\mathbf{t}_m, 2}(m^2)$. -/
theorem binomialComplexity_two_period_minimal (hm : 3 ≤ m) {p : ℕ}
    (hp0 : 0 < p) (hpm : p < m ^ 2) :
    InfiniteWord.binomialComplexity (word m) 2 (m ^ 2 + p) ≠
      InfiniteWord.binomialComplexity (word m) 2 (m ^ 2) := by
  have hm2 : 2 ≤ m := by omega
  rw [binomialComplexity_two_eq hm (Nat.le_add_right _ _),
    binomialComplexity_two_eq hm le_rfl]
  have hdvd_sq : m ∣ m ^ 2 := by rw [pow_two]; exact dvd_mul_left m m
  rw [ite_eq_left hdvd_sq, show m ^ 2 / m = m by rw [pow_two, Nat.mul_div_cancel _ (by omega)],
    binomialComplexity_one_eq hm2 le_rfl]
  by_cases hp_dvd : m ∣ p
  · have hsum_dvd : m ∣ m ^ 2 + p := dvd_add hdvd_sq hp_dvd
    rw [ite_eq_left hsum_dvd]
    have hdiv : (m ^ 2 + p) / m = m + p / m := by
      rw [pow_two, Nat.mul_add_div (by omega)]
    rw [hdiv]
    rw [binomialComplexity_one_eq hm2 (Nat.le_add_right m _)]
    intro heq
    have hf := Nat.add_right_cancel heq
    set q := p / m
    have hq1 : 1 ≤ q := by
      have hmul : m * q = p := Nat.mul_div_cancel' hp_dvd
      by_contra h0
      have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
      rw [hq0, mul_zero] at hmul; omega
    have hqm : q < m := by
      rw [pow_two] at hpm
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hpm
    have hmod_q : (m + q) % m = q := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hqm]
    have hq_ne : q ≠ 0 := by omega
    simp only [abelianComplexityFormula_def, Nat.mod_self, ite_true, hmod_q,
      ite_eq_right hq_ne] at hf
    by_cases hodd : m % 2 = 1
    · simp only [hodd, ite_true] at hf
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · omega
      · have hk1 : 1 ≤ k := by omega
        have h1 : m * (m ^ 2 - 1) / 4 = m * (k * (k + 1)) := by
          have : m ^ 2 - 1 = 4 * (k * (k + 1)) := by
            rw [hk, show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring, Nat.add_sub_cancel]
          rw [this, show m * (4 * (k * (k + 1))) = 4 * (m * (k * (k + 1))) by ring,
            Nat.mul_div_cancel_left _ (by omega)]
        have h2 : m * (m - 1) ^ 2 / 4 = m * k ^ 2 := by
          have : (m - 1) ^ 2 = 4 * k ^ 2 := by rw [hk, Nat.add_sub_cancel]; ring
          rw [this, show m * (4 * k ^ 2) = 4 * (m * k ^ 2) by ring,
            Nat.mul_div_cancel_left _ (by omega)]
        rw [h1, h2] at hf
        nlinarith
    · simp only [hodd, ite_false] at hf
      obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have hk2 : 2 ≤ k := by omega
      have h1 : m ^ 3 / 4 = 2 * k ^ 3 := by
        rw [hk, show (2 * k) ^ 3 = 4 * (2 * k ^ 3) by ring,
          Nat.mul_div_cancel_left _ (by omega)]
      rw [h1] at hf
      by_cases hqe : q % 2 = 0
      · rw [ite_eq_left hqe] at hf
        have hle : 2 * k ^ 2 ≤ 2 * k ^ 3 := by nlinarith
        have h2 : (m * (m - 1) ^ 2 + 5 * m) / 4 = 2 * k ^ 3 - 2 * k ^ 2 + 3 * k := by
          have hnum : m * (m - 1) ^ 2 + 5 * m = 4 * (2 * k ^ 3 - 2 * k ^ 2 + 3 * k) := by
            rw [hk]; zify [hle, (by omega : 1 ≤ 2 * k)]; ring
          rw [hnum, Nat.mul_div_cancel_left _ (by omega)]
        rw [h2] at hf
        zify [hle] at hf hk2
        nlinarith
      · rw [ite_eq_right hqe] at hf
        have h2 : m ^ 2 * (m - 2) / 4 = 2 * k ^ 2 * (k - 1) := by
          have hnum : m ^ 2 * (m - 2) = 4 * (2 * k ^ 2 * (k - 1)) := by
            rw [hk]; zify [(by omega : 1 ≤ k), (by omega : 2 ≤ 2 * k)]; ring
          rw [hnum, Nat.mul_div_cancel_left _ (by omega)]
        rw [h2] at hf
        zify [(by omega : 1 ≤ k)] at hf
        nlinarith
  · have hndvd : ¬ m ∣ m ^ 2 + p := by
      intro h; exact hp_dvd ((Nat.dvd_add_right hdvd_sq).mp h)
    rw [ite_eq_right hndvd]
    intro heq
    have hgt : m < abelianComplexityFormula m m := by
      simp only [abelianComplexityFormula_def, Nat.mod_self, ite_true]
      by_cases hodd : m % 2 = 1
      · rw [ite_eq_left hodd]
        rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
        · omega
        · have hk1 : 1 ≤ k := by omega
          have h1 : m * (m ^ 2 - 1) / 4 = m * (k * (k + 1)) := by
            have : m ^ 2 - 1 = 4 * (k * (k + 1)) := by
              rw [hk, show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring, Nat.add_sub_cancel]
            rw [this, show m * (4 * (k * (k + 1))) = 4 * (m * (k * (k + 1))) by ring,
              Nat.mul_div_cancel_left _ (by omega)]
          rw [h1]
          have hmul_le : m ≤ m * (k * (k + 1)) := Nat.le_mul_of_pos_right m (by nlinarith)
          omega
      · rw [ite_eq_right hodd]
        obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
        have hk2 : 2 ≤ k := by omega
        have h1 : m ^ 3 / 4 = 2 * k ^ 3 := by
          rw [hk, show (2 * k) ^ 3 = 4 * (2 * k ^ 3) by ring,
            Nat.mul_div_cancel_left _ (by omega)]
        rw [h1]
        have hk_cub : k ≤ k ^ 3 := by
          calc k ≤ k * k ^ 2 := Nat.le_mul_of_pos_right k (by nlinarith)
            _ = k ^ 3 := by ring
        omega
    have h2m3 : 2 * m ^ 3 ≤ m ^ 4 := by
      have : 2 * m ^ 3 ≤ m * m ^ 3 := Nat.mul_le_mul_right (m ^ 3) (by omega)
      simpa [pow_succ'] using this
    zify [h2m3, (by omega : 1 ≤ m)] at heq hgt
    nlinarith

end MainTheorems

section ConjectureAndExamples

/-- The open conjecture that for every alphabet size $m \ge 3$ and every order $k \ge 3$, the
$k$-binomial complexity $b_{\mathbf{t}_m, k}(n)$ of the generalized Thue–Morse word $\mathbf{t}_m$
is ultimately periodic with period $m^k$. -/
def UltimatePeriodicityConjecture : Prop :=
  ∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ k ≥ 3, ∃ N : ℕ, ∀ n ≥ N,
    InfiniteWord.binomialComplexity (word m) k (n + m ^ k) =
      InfiniteWord.binomialComplexity (word m) k n

/-- Definitional unfolding of `UltimatePeriodicityConjecture`. -/
theorem ultimatePeriodicityConjecture_def :
    UltimatePeriodicityConjecture =
      ∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ k ≥ 3, ∃ N : ℕ, ∀ n ≥ N,
        InfiniteWord.binomialComplexity (word m) k (n + m ^ k) =
          InfiniteWord.binomialComplexity (word m) k n := by
  rfl

/-- Logical equivalence unfolding `UltimatePeriodicityConjecture`. -/
@[simp, grind =]
theorem ultimatePeriodicityConjecture_iff :
    UltimatePeriodicityConjecture ↔
      ∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ k ≥ 3, ∃ N : ℕ, ∀ n ≥ N,
        InfiniteWord.binomialComplexity (word m) k (n + m ^ k) =
          InfiniteWord.binomialComplexity (word m) k n := by
  rfl

/-- Concrete evaluations of the $2$-binomial complexity of the ternary Thue–Morse word
$\mathbf{t}_3$ at factor lengths $n = 9, 10, 11, 12, 18$: $b_{\mathbf{t}_3, 2}(9) = 49$,
$b_{\mathbf{t}_3, 2}(10) = 45$, $b_{\mathbf{t}_3, 2}(11) = 45$, $b_{\mathbf{t}_3, 2}(12) = 48$,
and $b_{\mathbf{t}_3, 2}(18) = 49$. -/
theorem binomialComplexity_two_three_examples :
    InfiniteWord.binomialComplexity (word 3) 2 9 = 49 ∧
    InfiniteWord.binomialComplexity (word 3) 2 10 = 45 ∧
    InfiniteWord.binomialComplexity (word 3) 2 11 = 45 ∧
    InfiniteWord.binomialComplexity (word 3) 2 12 = 48 ∧
    InfiniteWord.binomialComplexity (word 3) 2 18 = 49 := by
  have h9 : InfiniteWord.binomialComplexity (word 3) 2 9 = 49 := by
    rw [binomialComplexity_two_eq (by omega) (by omega)]
    have hdvd : 3 ∣ 9 := by decide
    rw [ite_eq_left hdvd, show 9 / 3 = 3 by rfl, binomialComplexity_one_eq (by omega) le_rfl]
    decide
  have h10 : InfiniteWord.binomialComplexity (word 3) 2 10 = 45 := by
    rw [binomialComplexity_two_eq (by omega) (by omega)]
    have hndvd : ¬ 3 ∣ 10 := by decide
    rw [ite_eq_right hndvd]; decide
  have h11 : InfiniteWord.binomialComplexity (word 3) 2 11 = 45 := by
    rw [binomialComplexity_two_eq (by omega) (by omega)]
    have hndvd : ¬ 3 ∣ 11 := by decide
    rw [ite_eq_right hndvd]; decide
  have h12 : InfiniteWord.binomialComplexity (word 3) 2 12 = 48 := by
    rw [binomialComplexity_two_eq (by omega) (by omega)]
    have hdvd : 3 ∣ 12 := by decide
    rw [ite_eq_left hdvd, show 12 / 3 = 4 by rfl, binomialComplexity_one_eq (by omega) (by omega)]
    decide
  have h18 : InfiniteWord.binomialComplexity (word 3) 2 18 = 49 := by
    have h := binomialComplexity_two_add_sq (m := 3) (by omega) (n := 9) (by omega)
    simpa [h9] using h
  exact ⟨h9, h10, h11, h12, h18⟩

/-- The $3$-uniform Parikh-constant morphism $\sigma : 0 \mapsto 012,\; 1 \mapsto 210,\;
2 \mapsto 120$ on `Fin 3`, whose fixed point $\sigma^\infty(0)$ admits $2$-binomially equivalent
bordered factors with distinct non-empty borders. -/
def remarkParikhMorphism : TauCeti.UniformMorphism 3 (Fin 3) where
  block
    | 0 => ![0, 1, 2]
    | 1 => ![2, 1, 0]
    | 2 => ![1, 2, 0]

/-- Definitional unfolding of `remarkParikhMorphism`. -/
theorem remarkParikhMorphism_def :
    remarkParikhMorphism =
      ⟨fun a ↦ match a with | 0 => ![0, 1, 2] | 1 => ![2, 1, 0] | 2 => ![1, 2, 0]⟩ := by
  rfl

private theorem wordBlock_remarkParikhMorphism (a : Fin 3) :
    remarkParikhMorphism.wordBlock a =
      match a with | 0 => [0, 1, 2] | 1 => [2, 1, 0] | 2 => [1, 2, 0] := by
  rw [TauCeti.UniformMorphism.wordBlock_def]
  fin_cases a <;> rfl

/-- `remarkParikhMorphism` is prolongable at `0 : Fin 3`. -/
theorem isProlongable_remarkParikhMorphism : remarkParikhMorphism.IsProlongable 0 :=
  (remarkParikhMorphism.isProlongable_iff 0).mpr rfl

/-- `remarkParikhMorphism` is Parikh-constant: all three letter images are $1$-binomially
equivalent. -/
theorem remarkParikhMorphism_parikhConstant (a b : Fin 3) :
    List.BinomialEquiv 1 (remarkParikhMorphism.wordBlock a)
      (remarkParikhMorphism.wordBlock b) := by
  rw [List.binomialEquiv_one_iff_count_eq, wordBlock_remarkParikhMorphism,
    wordBlock_remarkParikhMorphism]
  fin_cases a <;> fin_cases b <;> intro c <;> fin_cases c <;> decide

/-- For `remarkParikhMorphism`, the words $\sigma(10122)21$ and $\sigma(22101)12$ are not
$2$-binomially equivalent because $\binom{\sigma(10122)21}{12} = 18 \ne 19 =
\binom{\sigma(22101)12}{12}$. -/
theorem not_binomialEquiv_two_remark_printed :
    ¬ List.BinomialEquiv 2
      (remarkParikhMorphism.expandWord [1, 0, 1, 2, 2] ++ [2, 1])
      (remarkParikhMorphism.expandWord [2, 2, 1, 0, 1] ++ [1, 2]) := by
  intro h
  have h12 := (List.binomialEquiv_two_iff.mp h).2 1 2
  simp only [TauCeti.UniformMorphism.expandWord_def, List.flatMap_cons, List.flatMap_nil,
    wordBlock_remarkParikhMorphism] at h12
  revert h12
  decide

/-- Both $u' = \sigma(20122)21$ and $v' = \sigma(22101)12$ occur as factors of the fixed point
$\mathbf{x} = \sigma^\infty(0)$ of `remarkParikhMorphism` and satisfy $u' \sim_2 v'$ with distinct
non-empty suffixes $21 \ne 12$. -/
theorem remark_parikhConstant_repaired_witness :
    let x := remarkParikhMorphism.fixedPoint 0
    let u' := remarkParikhMorphism.expandWord [2, 0, 1, 2, 2] ++ [2, 1]
    let v' := remarkParikhMorphism.expandWord [2, 2, 1, 0, 1] ++ [1, 2]
    u' ∈ InfiniteWord.oneSidedWordFactors x ∧
    v' ∈ InfiniteWord.oneSidedWordFactors x ∧
    List.BinomialEquiv 2 u' v' := by
  have hsim : List.BinomialEquiv 2
      (remarkParikhMorphism.expandWord [2, 0, 1, 2, 2] ++ [2, 1])
      (remarkParikhMorphism.expandWord [2, 2, 1, 0, 1] ++ [1, 2]) := by
    rw [List.binomialEquiv_two_iff]
    simp only [TauCeti.UniformMorphism.expandWord_def, List.flatMap_cons, List.flatMap_nil,
      wordBlock_remarkParikhMorphism]
    exact ⟨fun a ↦ by fin_cases a <;> decide,
      fun c d ↦ by fin_cases c <;> fin_cases d <;> decide⟩
  have hpref : ∀ n (hn : n < (remarkParikhMorphism.iterWord 0 5).length),
      (remarkParikhMorphism.iterWord 0 5)[n] = remarkParikhMorphism.fixedPoint 0 n :=
    fun _ hn ↦ isProlongable_remarkParikhMorphism.getElem_iterWord (by omega) 5 hn
  have hfac_of_infix : ∀ w : List (Fin 3), w <:+: remarkParikhMorphism.iterWord 0 5 →
      w ∈ InfiniteWord.oneSidedWordFactors (remarkParikhMorphism.fixedPoint 0) := by
    intro w ⟨p, s, hps⟩
    refine ⟨p.length, ?_⟩
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    rw [InfiniteWord.getElem_infSlice]
    have hidx : p.length + j < (remarkParikhMorphism.iterWord 0 5).length := by
      rw [← hps, List.length_append, List.length_append]; omega
    rw [← hpref (p.length + j) hidx]
    have hget := congrArg (·[p.length + j]?) hps
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right p.length j),
      Nat.add_sub_cancel_left, List.getElem?_append_left hj₂, List.getElem?_eq_getElem hj₂,
      List.getElem?_eq_getElem hidx, Option.some.injEq] at hget
    exact hget.symm
  refine ⟨hfac_of_infix _ ?_, hfac_of_infix _ ?_, hsim⟩ <;>
  · simp only [TauCeti.UniformMorphism.iterWord_def, Function.iterate_succ_apply',
      Function.iterate_zero_apply, TauCeti.UniformMorphism.expandWord_def, List.flatMap_cons,
      List.flatMap_nil, List.flatMap_append, wordBlock_remarkParikhMorphism]
    decide

/-- For the binary words $u = 010001$ and $v = 001010$ over `Fin 2`, all scattered-subword
binomial coefficients of length $1$ and $2$ take the values $(4, 2, 6, 5, 3, 1)$, so
$u \sim_2 v$. -/
theorem example_010001_001010_values :
    let u : List (Fin 2) := [0, 1, 0, 0, 0, 1]
    let v : List (Fin 2) := [0, 0, 1, 0, 1, 0]
    List.wordBinom u [0] = 4 ∧ List.wordBinom u [1] = 2 ∧
    List.wordBinom u [0, 0] = 6 ∧ List.wordBinom u [0, 1] = 5 ∧
    List.wordBinom u [1, 0] = 3 ∧ List.wordBinom u [1, 1] = 1 ∧
    List.wordBinom v [0] = 4 ∧ List.wordBinom v [1] = 2 ∧
    List.wordBinom v [0, 0] = 6 ∧ List.wordBinom v [0, 1] = 5 ∧
    List.wordBinom v [1, 0] = 3 ∧ List.wordBinom v [1, 1] = 1 ∧
    List.BinomialEquiv 2 u v := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [List.binomialEquiv_two_iff]
  exact ⟨fun a ↦ by fin_cases a <;> decide,
    fun c d ↦ by fin_cases c <;> fin_cases d <;> decide⟩

/-- Piecewise representative-value characterization of the closed cyclic interval $[c, d]$ on
$\mathbb{Z}/m\mathbb{Z}$ for distinct endpoints $c \ne d$: when $c.\mathrm{val} < d.\mathrm{val}$,
$[c, d]$ consists of all $e$ with $c.\mathrm{val} \le e.\mathrm{val} \le d.\mathrm{val}$, and when
$c.\mathrm{val} > d.\mathrm{val}$, $[c, d]$ consists of all $e$ with
$c.\mathrm{val} \le e.\mathrm{val}$ or $e.\mathrm{val} \le d.\mathrm{val}$. -/
theorem mem_cyclicIcc_iff_val {m : ℕ} [NeZero m] {c d e : ZMod m} (hcd : c ≠ d) :
    e ∈ cyclicIcc m c d ↔
      if c.val < d.val then c.val ≤ e.val ∧ e.val ≤ d.val
      else c.val ≤ e.val ∨ e.val ≤ d.val := by
  rw [mem_cyclicIcc_iff]
  have hval_sub : ∀ x : ZMod m, (x - c).val =
      if c.val ≤ x.val then x.val - c.val else x.val + m - c.val := by
    intro x
    have hx := ZMod.val_lt x
    have hc := ZMod.val_lt c
    by_cases hle : c.val ≤ x.val
    · simp only [hle, ite_true]
      have heq : x - c = ((x.val - c.val : ℕ) : ZMod m) := by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [heq, ZMod.val_natCast_of_lt (by omega)]
    · simp only [hle, ite_false]
      have heq : x - c = ((x.val + m - c.val : ℕ) : ZMod m) := by
        rw [Nat.cast_sub (by omega : c.val ≤ x.val + m), Nat.cast_add, ZMod.natCast_self,
          add_zero, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [heq, ZMod.val_natCast_of_lt (by omega)]
  have hcd_val : c.val ≠ d.val := fun h ↦ hcd (ZMod.val_injective m h)
  have hc_lt := ZMod.val_lt c
  have hd_lt := ZMod.val_lt d
  have he_lt := ZMod.val_lt e
  rw [hval_sub e, hval_sub d]
  split_ifs <;> constructor <;> intro h <;> omega

/-- Concrete evaluation of the closed cyclic interval $[2, 5] = \{2, 3, 4, 5\}$ and the open
cyclic interval $(6, 1) = \{7, 8, 9, 10, 11, 0\}$ on $\mathbb{Z}/12\mathbb{Z}$. -/
theorem figure_one_cyclic_intervals :
    cyclicIcc 12 2 5 = ({2, 3, 4, 5} : Finset (ZMod 12)) ∧
      cyclicIoo 12 6 1 = ({7, 8, 9, 10, 11, 0} : Finset (ZMod 12)) := by
  decide

end ConjectureAndExamples

end Papers.arxiv_2112_05347

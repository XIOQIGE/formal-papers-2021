module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, Giorgis Petridis, "Almost
   orthogonal subsets of vector spaces over finite fields", arXiv:2101.09597,
   https://arxiv.org/abs/2101.09597, DOI: https://doi.org/10.1016/j.ejc.2022.103515. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09597.BilinearStructure
public import Papers.arxiv_2101_09597.CharacterSums
public import Papers.arxiv_2101_09597.Defs
public import Papers.arxiv_2101_09597.Preparations

import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Character-Sum Upper Bound for Even Dimension and $\varepsilon(\mathcal{B}) = 1$

This module formalizes Section 5 of `arXiv:2101.09597` (Ali Mohammadi and Giorgis Petridis,
*Almost orthogonal subsets of vector spaces over finite fields*), establishing the sharp upper
bound $|S| \le 2 q^{n/2} - 2$ on $(3, 2)$-orthogonal subsets $S \subseteq \mathbb{F}_q^n$ for all
even dimensions $n \ge 0$ and all odd prime powers $q \ge 3$ when $\varepsilon(\mathcal{B}) = 1$,
removing the $q \ge 7$ hypothesis via finite-field character-sum estimates.

All declarations in this module rely only on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_09597.sq_card_add_one_le_of_even_finrank`,
  `Papers.arxiv_2101_09597.card_le_two_mul_pow_add_div_sub_one_finrank`, and
  `Papers.arxiv_2101_09597.card_le_two_mul_pow_add_div_sub_one_pi`: the character-sum quadratic
  and floor upper bounds $|S| \le 2 q^{n/2} + \lfloor 2|D|/|S| \rfloor - 1$.
* `Papers.arxiv_2101_09597.card_le_two_mul_sub_one_of_finrank_two`,
  `Papers.arxiv_2101_09597.card_le_two_mul_sub_one_dim_two`,
  `Papers.arxiv_2101_09597.card_le_two_mul_pow_sub_one_of_even_finrank`, and
  `Papers.arxiv_2101_09597.card_le_two_mul_pow_sub_one_of_even_pi`: the two-dimensional bound
  $|S| \le 2(q - 1)$ for all odd $q \ge 3$ and the intermediate bound $|S| \le 2 q^{n/2} - 1$.
* `Papers.arxiv_2101_09597.IsMaximalKLOrthogonal`,
  `Papers.arxiv_2101_09597.selfOrthSubset`,
  `Papers.arxiv_2101_09597.card_sub_one_dvd_card_selfOrthSubset`, and
  `Papers.arxiv_2101_09597.card_sub_one_dvd_card_sub_nonSelfOrthSubset`: maximal
  $(k, l)$-orthogonal sets and $(q - 1) \mid |S \setminus D|$ for maximal $(3, 2)$-orthogonal $S$.
* `Papers.arxiv_2101_09597.card_le_or_card_nonSelfOrthSubset_eq_two_or_forall_card_le_one_pi`
  and `Papers.arxiv_2101_09597.card_le_three_mul_pow_pred_of_subset_orthogonal_singleton_pi`:
  the three-way structural dichotomy on $D$ and $T_{\bm{v}}$ and the hyperplane bound
  $|S| \le 3 q^{n/2 - 1} \le 2 q^{n/2} - 2$.
* `Papers.arxiv_2101_09597.card_le_of_even_subspaceEpsilon_eq_one`,
  `Papers.arxiv_2101_09597.card_le_of_even_epsilon_eq_one_all_odd`, and
  `Papers.arxiv_2101_09597.maxKLOrthogonalCard_three_two_even_epsilon_one_le`: the sharp bound
  $\mathcal{S}_{3, 2}(q, n, \mathcal{B}) \le 2 q^{n/2} - 2$ for even $n$ and all odd $q \ge 3$
  when $\varepsilon(\mathcal{B}) = 1$.

## Source correspondence

* Section 5 (`main.tex` lines 804–860): ``, ``, and
  ``.
* Section 5 (`main.tex` lines 864–875): `` and ``.
* Section 5, Claims 5.4–5.6 (`main.tex` lines 878–948): ``, ``,
  and ``.
* Section 5 (`main.tex` lines 802, 950–977): `` and completion of the proof
  of Theorem 2.1 (``) for even $n$, $\varepsilon(\mathcal{B}) = 1$, and all
  odd prime powers $q \ge 3$.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2101_09597

open LinearMap (BilinForm)
open scoped Matrix

/-! ### Arithmetic helpers for Section 5 -/

private lemma three_le_card_of_odd {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) : 3 ≤ Fintype.card F := by
  obtain ⟨k, hk⟩ := hq; have := Fintype.one_lt_card (α := F); omega

private lemma ringChar_ne_two_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) : ringChar F ≠ 2 := fun hc ↦ by
  have hev := FiniteField.even_card_of_char_two hc; obtain ⟨k, hk⟩ := hq; omega

private lemma odd_card_of_not_isSquare {F : Type*} [Field F] [Fintype F] {γ : F}
    (hγ : ¬ IsSquare γ) : Odd (Fintype.card F) :=
  Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two fun hc ↦
    hγ (FiniteField.isSquare_of_char_two hc γ))

private lemma three_le_pow {q k : ℕ} (hq3 : 3 ≤ q) (hk : 1 ≤ k) : 3 ≤ q ^ k :=
  (show 3 ≤ q ^ 1 by simpa using hq3).trans (Nat.pow_le_pow_right (by omega) hk)

private lemma pow_add_four_mul_sub_le_pow {q m k : ℕ} (hq3 : 3 ≤ q) (hm2 : 2 ≤ m) (hkm : k ≤ m) :
    q ^ k + 4 * (m - k) ≤ q ^ m := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [pow_zero, Nat.sub_zero]
    refine le_trans ?_ (Nat.pow_le_pow_left hq3 m)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm2
    clear hm2 hkm
    induction d with
    | zero => norm_num
    | succ d ih =>
      have : 9 ≤ 3 ^ (2 + d) :=
        (by norm_num : 9 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
      rw [← add_assoc, pow_succ']; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    rw [Nat.add_sub_cancel_left]
    clear hm2 hkm
    induction d with
    | zero => simp
    | succ d ih =>
      have hge3 : 3 ≤ q ^ (k + d) := three_le_pow hq3 (by omega)
      have hmul : 3 * q ^ (k + d) ≤ q ^ (k + (d + 1)) := by
        rw [← add_assoc, pow_succ']; exact Nat.mul_le_mul_right _ hq3
      omega

private lemma even_quad_sub_two_le_two_mul_pow_sub_one {q m : ℕ} (hq3 : 3 ≤ q) (hm3 : 3 ≤ m) :
    (2 * m) * (2 * m + 1) - 2 ≤ 2 * q ^ m - 1 := by
  suffices h : (2 * m) * (2 * m + 1) ≤ 2 * 3 ^ m by
    have := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hq3 m); omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm3
  clear hm3
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hstep : 2 * 3 ^ (3 + (d + 1)) = 3 * (2 * 3 ^ (3 + d)) := by
      rw [← add_assoc, pow_succ']; ring
    rw [hstep]; nlinarith

/-! ### Character-sum quadratic and floor bounds -/

section CharacterSumBound

private lemma card_add_norm_sum_nonOrthNeigh_le {F V : Type*} [Field F] [Fintype F]
    (hq3 : 3 ≤ Fintype.card F) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hev : Even (Module.finrank F V)) (hn4 : 4 ≤ Module.finrank F V)
    {B : BilinForm F V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    {S : Finset V} (hS : IsKLOrthogonal B 3 2 (S : Set V)) {s : V} (hs : s ∈ S) :
    ((nonOrthNeigh B S s).card : ℝ) +
        ‖∑ x ∈ nonOrthNeigh B S s, AddChar.FiniteField.stdAddChar F (B s x)‖ ≤
      (Fintype.card F : ℝ) ^ (Module.finrank F V / 2) := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  let Vs := selfOrthSpan B S s
  let _ : Fintype Vs := Fintype.ofFinite Vs
  let Rs := selfOrthNeigh B S s
  let Ts := nonSelfOrthNeigh B S s
  obtain ⟨-, -, -, -, hdisj_VT, h2dim⟩ := nonOrthNeigh_structure hBsymm hBnd hS hs
  have hnorm_Ts : ‖∑ x ∈ Ts, AddChar.FiniteField.stdAddChar F (B s x)‖ ≤ (Ts.card : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp)
  have hstep1 :
      ((nonOrthNeigh B S s).card : ℝ) +
          ‖∑ x ∈ nonOrthNeigh B S s, AddChar.FiniteField.stdAddChar F (B s x)‖ ≤
        (Fintype.card Vs : ℝ) + 2 * (Ts.card : ℝ) := by
    by_cases hR : Rs.Nonempty
    · obtain ⟨r, hr⟩ := hR
      have hs_not_orth : s ∉ subsetOrthogonal B (Vs : Set V) := fun hmem ↦
        (mem_selfOrthNeigh_iff.mp hr).2.2.1 ((hBsymm.eq r s).trans (mem_subsetOrthogonal_iff.mp
          hmem r (by change r ∈ selfOrthSpan B S s; rw [selfOrthSpan_def]
                     exact Submodule.subset_span hr)))
      let Vfin : Finset V := (Vs : Set V).toFinset
      have hVfin_sum : ∑ x ∈ Vfin, AddChar.FiniteField.stdAddChar F (B s x) = 0 :=
        sum_stdAddChar_toFinset_eq_zero_of_notMem_subsetOrthogonal hs_not_orth
      have hdisj_fin : Disjoint Vfin Ts := Finset.disjoint_left.mpr fun x hxV hxT ↦
        Set.disjoint_left.mp hdisj_VT (Set.mem_toFinset.mp hxV) hxT
      let Us : Finset V := Vfin ∪ Ts
      have hSs_sub : nonOrthNeigh B S s ⊆ Us := fun x hx ↦ by
        rcases mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mp hx with hxR | hxT
        · exact Finset.mem_union_left _ (Set.mem_toFinset.mpr
            (by change x ∈ selfOrthSpan B S s; rw [selfOrthSpan_def]
                exact Submodule.subset_span hxR))
        · exact Finset.mem_union_right _ hxT
      have hUs_card : Us.card = Fintype.card Vs + Ts.card := by
        rw [Finset.card_union_of_disjoint hdisj_fin, Set.toFinset_card (Vs : Set V)]
        exact congrArg (· + Ts.card) (Fintype.card_congr (Equiv.refl _))
      have hsplit : ∑ x ∈ nonOrthNeigh B S s, AddChar.FiniteField.stdAddChar F (B s x) =
          (∑ x ∈ Ts, AddChar.FiniteField.stdAddChar F (B s x)) -
            ∑ x ∈ Us \ nonOrthNeigh B S s, AddChar.FiniteField.stdAddChar F (B s x) := by
        rw [← zero_add (∑ x ∈ Ts, _), ← hVfin_sum, ← Finset.sum_union hdisj_fin]
        exact eq_sub_of_add_eq'
          (Finset.sum_sdiff hSs_sub (f := fun x ↦ AddChar.FiniteField.stdAddChar F (B s x)))
      have hnorm_sdiff :
          ‖∑ x ∈ Us \ nonOrthNeigh B S s, AddChar.FiniteField.stdAddChar F (B s x)‖ ≤
            ((Us \ nonOrthNeigh B S s).card : ℝ) := (norm_sum_le _ _).trans_eq (by simp)
      have hnorm_Ss := (hsplit ▸ norm_sub_le _ _).trans (add_le_add hnorm_Ts hnorm_sdiff)
      have hcard_sdiff_r : ((Us \ nonOrthNeigh B S s).card : ℝ) +
          ((nonOrthNeigh B S s).card : ℝ) = (Fintype.card Vs : ℝ) + (Ts.card : ℝ) := by
        exact_mod_cast (Finset.card_sdiff_add_card_eq_card hSs_sub).trans hUs_card
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      have hSs_eq : nonOrthNeigh B S s = Ts := by
        ext x; rw [mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth]
        change x ∈ Rs ∨ x ∈ Ts ↔ x ∈ Ts; simp [hR]
      have hVs_pos : (1 : ℝ) ≤ (Fintype.card Vs : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Vs)
      rw [hSs_eq]; linarith
  have hVs_card : Fintype.card Vs = Fintype.card F ^ Module.finrank F Vs :=
    Module.card_eq_pow_finrank (K := F) (V := Vs)
  change 2 * Module.finrank F Vs + Ts.card ≤ Module.finrank F V at h2dim
  obtain ⟨m, hm⟩ := hev
  have hnat : Fintype.card Vs + 2 * Ts.card ≤ Fintype.card F ^ (Module.finrank F V / 2) := by
    rw [hVs_card, show Module.finrank F V / 2 = m by omega]
    exact (Nat.add_le_add_left (by omega) _).trans
      (pow_add_four_mul_sub_le_pow hq3 (by omega) (by omega))
  exact hstep1.trans (by exact_mod_cast hnat)

/-- Character-sum quadratic bound on a finite-dimensional vector space $V$ of even dimension at
least $4$ over a finite field $F$ of odd cardinality: for any $(3, 2)$-orthogonal subset
$S \subseteq V$ with respect to a non-degenerate symmetric bilinear form $B$,
$(|S| + 1)^2 \le 2(|S| + 1)|F|^{\dim_F(V)/2} + 2|D|$. -/
theorem sq_card_add_one_le_of_even_finrank {F V : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hev : Even (Module.finrank F V)) (hn4 : 4 ≤ Module.finrank F V)
    {B : BilinForm F V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    {S : Finset V} (hS : IsKLOrthogonal B 3 2 (S : Set V)) :
    (S.card + 1) ^ 2 ≤
      2 * (S.card + 1) * Fintype.card F ^ (Module.finrank F V / 2) +
        2 * (nonSelfOrthSubset B S).card := by
  classical
  have hq3 := three_le_card_of_odd hq
  have _ : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  have h0not : (0 : V) ∉ S := fun h0 ↦ (isKLOrthogonal_iff.mp hS).1 0 h0 rfl
  let S₀ : Finset V := insert 0 S
  have hS₀_card : S₀.card = S.card + 1 := Finset.card_insert_of_notMem h0not
  let N' : V → Finset V := fun s₁ ↦ S₀.filter fun s₂ ↦ B s₁ s₂ ≠ 0
  have hsub_N' : ∀ s₁ : V, N' s₁ ⊆ S₀ := fun s₁ ↦ Finset.filter_subset _ S₀
  have horth_sum : ∀ s₁ ∈ S₀,
      ∑ s₂ ∈ S₀ \ N' s₁, AddChar.FiniteField.stdAddChar F (B s₁ s₂) =
        ((S₀ \ N' s₁).card : ℂ) := fun s₁ _ ↦ by
    calc ∑ s₂ ∈ S₀ \ N' s₁, AddChar.FiniteField.stdAddChar F (B s₁ s₂)
        = ∑ _s₂ ∈ S₀ \ N' s₁, (1 : ℂ) := Finset.sum_congr rfl fun s₂ hs₂ ↦ by
          have hB0 : B s₁ s₂ = 0 := by
            have := (Finset.mem_sdiff.mp hs₂).2
            simp only [N', Finset.mem_filter, not_and, not_not] at this
            exact this (Finset.mem_sdiff.mp hs₂).1
          rw [hB0, (AddChar.FiniteField.stdAddChar F).map_zero_eq_one]
      _ = ((S₀ \ N' s₁).card : ℂ) := by simp
  have hident_c :
      ((∑ s₁ ∈ S₀, (S₀ \ N' s₁).card : ℕ) : ℂ) =
        (∑ s₁ ∈ S₀, ∑ s₂ ∈ S₀, AddChar.FiniteField.stdAddChar F (B s₁ s₂)) -
          ∑ s₁ ∈ S₀, ∑ s₂ ∈ N' s₁, AddChar.FiniteField.stdAddChar F (B s₁ s₂) := by
    rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
    rw [← horth_sum s₁ hs₁]
    exact eq_sub_of_add_eq
      (Finset.sum_sdiff (hsub_N' s₁) (f := fun s₂ ↦ AddChar.FiniteField.stdAddChar F (B s₁ s₂)))
  have hlhs_r :
      ((∑ s₁ ∈ S₀, (S₀ \ N' s₁).card : ℕ) : ℝ) =
        (S₀.card : ℝ) ^ 2 - ∑ s₁ ∈ S₀, ((N' s₁).card : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ s₁ ∈ S₀, ((S₀ \ N' s₁).card : ℝ) = (S₀.card : ℝ) - ((N' s₁).card : ℝ) := by
      intro s₁ _
      have hadd_r : ((S₀ \ N' s₁).card : ℝ) + ((N' s₁).card : ℝ) = (S₀.card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card (hsub_N' s₁)
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sq]
  have htri1 :
      (S₀.card : ℝ) ^ 2 - ∑ s₁ ∈ S₀, ((N' s₁).card : ℝ) ≤
        ‖∑ s₁ ∈ S₀, ∑ s₂ ∈ S₀, AddChar.FiniteField.stdAddChar F (B s₁ s₂)‖ +
          ∑ s₁ ∈ S₀, ‖∑ s₂ ∈ N' s₁, AddChar.FiniteField.stdAddChar F (B s₁ s₂)‖ := by
    have h1 : ((∑ s₁ ∈ S₀, (S₀ \ N' s₁).card : ℕ) : ℝ) ≤
        ‖∑ s₁ ∈ S₀, ∑ s₂ ∈ S₀, AddChar.FiniteField.stdAddChar F (B s₁ s₂)‖ +
          ‖∑ s₁ ∈ S₀, ∑ s₂ ∈ N' s₁, AddChar.FiniteField.stdAddChar F (B s₁ s₂)‖ := by
      rw [← Complex.norm_natCast, hident_c]; exact norm_sub_le _ _
    have h2 := norm_sum_le S₀
      (fun s₁ ↦ ∑ s₂ ∈ N' s₁, AddChar.FiniteField.stdAddChar F (B s₁ s₂))
    linarith
  have hvin :
      ‖∑ s₁ ∈ S₀, ∑ s₂ ∈ S₀, AddChar.FiniteField.stdAddChar F (B s₁ s₂)‖ ≤
        (S₀.card : ℝ) * (Fintype.card F : ℝ) ^ (Module.finrank F V / 2) := by
    refine (norm_sum_stdAddChar_le_of_nondegenerate hBnd S₀ S₀).trans_eq ?_
    obtain ⟨m, hm⟩ := hev
    rw [Module.card_eq_pow_finrank (K := F) (V := V), show Module.finrank F V / 2 = m by omega,
      hm]
    push_cast
    have hsq : (S₀.card : ℝ) * (S₀.card : ℝ) * (Fintype.card F : ℝ) ^ (m + m) =
        ((S₀.card : ℝ) * (Fintype.card F : ℝ) ^ m) ^ 2 := by rw [pow_add]; ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))]
  have hN'_zero : N' 0 = ∅ := by ext x; simp [N']
  have hN'_insert : ∀ {s₁ : V}, s₁ ∈ S → B s₁ s₁ ≠ 0 →
      N' s₁ = insert s₁ (nonOrthNeigh B S s₁) := fun {s₁} hs₁ hself ↦ by
    ext x; simp only [N', S₀, Finset.mem_filter, Finset.mem_insert, mem_nonOrthNeigh_iff]
    constructor
    · rintro ⟨rfl | hxS, hBs₁x⟩
      · simp at hBs₁x
      · by_cases hxs₁ : x = s₁
        · exact Or.inl hxs₁
        · exact Or.inr ⟨hxS, hxs₁, fun h ↦ hBs₁x ((hBsymm.eq s₁ x).trans h)⟩
    · rintro (rfl | ⟨hxS, -, hBxs₁⟩)
      · exact ⟨Or.inr hs₁, hself⟩
      · exact ⟨Or.inr hxS, fun h ↦ hBxs₁ ((hBsymm.eq x _).trans h)⟩
  have hN'_eq : ∀ {s₁ : V}, s₁ ∈ S → B s₁ s₁ = 0 → N' s₁ = nonOrthNeigh B S s₁ :=
    fun {s₁} _ hself ↦ by
      ext x; simp only [N', S₀, Finset.mem_filter, Finset.mem_insert, mem_nonOrthNeigh_iff]
      constructor
      · rintro ⟨rfl | hxS, hBs₁x⟩
        · simp at hBs₁x
        · exact ⟨hxS, fun hxs₁ ↦ hBs₁x (hxs₁ ▸ hself), fun h ↦ hBs₁x ((hBsymm.eq _ x).trans h)⟩
      · rintro ⟨hxS, -, hBxs₁⟩
        exact ⟨Or.inr hxS, fun h ↦ hBxs₁ ((hBsymm.eq x _).trans h)⟩
  let f : V → ℝ := fun s₁ ↦ ((N' s₁).card : ℝ) +
    ‖∑ s₂ ∈ N' s₁, AddChar.FiniteField.stdAddChar F (B s₁ s₂)‖
  have hf_mem : ∀ s₁ ∈ S,
      f s₁ ≤ (Fintype.card F : ℝ) ^ (Module.finrank F V / 2) +
        if s₁ ∈ nonSelfOrthSubset B S then 2 else 0 := fun s₁ hs₁ ↦ by
    have hbase := card_add_norm_sum_nonOrthNeigh_le hq3 hev hn4 hBsymm hBnd hS hs₁
    dsimp only [f]
    by_cases hself : B s₁ s₁ ≠ 0
    · have hs₁D : s₁ ∈ nonSelfOrthSubset B S := mem_nonSelfOrthSubset_iff.mpr ⟨hs₁, hself⟩
      have hs₁_not : s₁ ∉ nonOrthNeigh B S s₁ := by simp
      simp only [hs₁D, ↓reduceIte]
      rw [hN'_insert hs₁ hself, Finset.card_insert_of_notMem hs₁_not, Finset.sum_insert hs₁_not]
      have hnorm1 : ‖AddChar.FiniteField.stdAddChar F (B s₁ s₁)‖ = 1 := by simp
      have htri_ins := (norm_add_le (AddChar.FiniteField.stdAddChar F (B s₁ s₁))
        (∑ x ∈ nonOrthNeigh B S s₁, AddChar.FiniteField.stdAddChar F (B s₁ x))).trans_eq
        (by rw [hnorm1])
      push_cast; linarith
    · push Not at hself
      have hs₁_notD : s₁ ∉ nonSelfOrthSubset B S := by simp [hself]
      simp only [hs₁_notD, ↓reduceIte, add_zero]
      rwa [hN'_eq hs₁ hself]
  have hsum_f :
      ∑ s₁ ∈ S₀, f s₁ ≤
        (S₀.card : ℝ) * (Fintype.card F : ℝ) ^ (Module.finrank F V / 2) +
          2 * ((nonSelfOrthSubset B S).card : ℝ) := by
    rw [Finset.sum_insert h0not, show f 0 = 0 by simp [f, hN'_zero], zero_add]
    have hsum_ite :
        (∑ s₁ ∈ S, if s₁ ∈ nonSelfOrthSubset B S then (2 : ℝ) else 0) =
          2 * ((nonSelfOrthSubset B S).card : ℝ) := by
      have hsubD : nonSelfOrthSubset B S ⊆ S := fun _ hx ↦ (mem_nonSelfOrthSubset_iff.mp hx).1
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsubD,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsum_S : ∑ s₁ ∈ S, f s₁ ≤
        (S.card : ℝ) * (Fintype.card F : ℝ) ^ (Module.finrank F V / 2) +
          2 * ((nonSelfOrthSubset B S).card : ℝ) :=
      (Finset.sum_le_sum hf_mem).trans_eq
        (by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hsum_ite])
    have hq_nonneg : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (Module.finrank F V / 2) :=
      pow_nonneg (Nat.cast_nonneg _) _
    have hS_le_S₀ : (S.card : ℝ) ≤ (S₀.card : ℝ) := by rw [hS₀_card]; push_cast; linarith
    linarith [mul_le_mul_of_nonneg_right hS_le_S₀ hq_nonneg]
  have hcomb_r :
      (S₀.card : ℝ) ^ 2 ≤
        2 * (S₀.card : ℝ) * (Fintype.card F : ℝ) ^ (Module.finrank F V / 2) +
          2 * ((nonSelfOrthSubset B S).card : ℝ) := by
    have hsum_split : ∑ s₁ ∈ S₀, f s₁ =
        (∑ s₁ ∈ S₀, ((N' s₁).card : ℝ)) +
          ∑ s₁ ∈ S₀, ‖∑ s₂ ∈ N' s₁, AddChar.FiniteField.stdAddChar F (B s₁ s₂)‖ :=
      Finset.sum_add_distrib
    linarith
  rw [hS₀_card] at hcomb_r
  exact_mod_cast hcomb_r

/-- Coordinate specialization of `sq_card_add_one_le_of_even_finrank` to $F^n$. -/
theorem sq_card_add_one_le_of_even_pi {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {n : ℕ} (hev : Even n) (hn4 : 4 ≤ n)
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    {S : Finset (Fin n → F)} (hS : IsKLOrthogonal B 3 2 (S : Set (Fin n → F))) :
    (S.card + 1) ^ 2 ≤
      2 * (S.card + 1) * Fintype.card F ^ (n / 2) + 2 * (nonSelfOrthSubset B S).card := by
  simpa [Module.finrank_fin_fun] using
    sq_card_add_one_le_of_even_finrank hq (by simpa [Module.finrank_fin_fun] using hev)
      (by simpa [Module.finrank_fin_fun] using hn4) hBsymm hBnd hS

/-- Non-empty $(3, 2)$-orthogonal subsets $S \subseteq V$ in even dimension $n \ge 4$ over a
finite field $F$ of odd cardinality satisfy
$|S| \le 2 |F|^{\dim_F(V)/2} + \lfloor 2|D|/|S| \rfloor - 1$. -/
theorem card_le_two_mul_pow_add_div_sub_one_finrank {F V : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hev : Even (Module.finrank F V)) (hn4 : 4 ≤ Module.finrank F V)
    {B : BilinForm F V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    {S : Finset V} (hS : IsKLOrthogonal B 3 2 (S : Set V)) (hSne : S.Nonempty) :
    S.card ≤
      2 * Fintype.card F ^ (Module.finrank F V / 2) +
        2 * (nonSelfOrthSubset B S).card / S.card - 1 := by
  have hsq := sq_card_add_one_le_of_even_finrank hq hev hn4 hBsymm hBnd hS
  have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
  have hqpos : 1 ≤ Fintype.card F ^ (Module.finrank F V / 2) :=
    Nat.one_le_pow _ _ Fintype.card_pos
  have hdiv1 : S.card + 1 ≤
      (2 * (S.card + 1) * Fintype.card F ^ (Module.finrank F V / 2) +
        2 * (nonSelfOrthSubset B S).card) / (S.card + 1) := by
    have := Nat.div_le_div_right (c := S.card + 1) hsq
    rwa [sq, Nat.mul_div_cancel _ (by omega)] at this
  have hdiv_eq :
      (2 * (S.card + 1) * Fintype.card F ^ (Module.finrank F V / 2) +
          2 * (nonSelfOrthSubset B S).card) / (S.card + 1) =
        2 * Fintype.card F ^ (Module.finrank F V / 2) +
          2 * (nonSelfOrthSubset B S).card / (S.card + 1) := by
    rw [show 2 * (S.card + 1) * Fintype.card F ^ (Module.finrank F V / 2) =
      (S.card + 1) * (2 * Fintype.card F ^ (Module.finrank F V / 2)) by ring,
      Nat.mul_add_div (by omega)]
  have hdiv_mono := Nat.div_le_div_left (a := 2 * (nonSelfOrthSubset B S).card)
    (b := S.card + 1) (c := S.card) (by omega) hSpos
  omega

/-- Coordinate specialization of `card_le_two_mul_pow_add_div_sub_one_finrank` to $F^n$. -/
theorem card_le_two_mul_pow_add_div_sub_one_pi {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {n : ℕ} (hev : Even n) (hn4 : 4 ≤ n)
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    {S : Finset (Fin n → F)} (hS : IsKLOrthogonal B 3 2 (S : Set (Fin n → F)))
    (hSne : S.Nonempty) :
    S.card ≤
      2 * Fintype.card F ^ (n / 2) + 2 * (nonSelfOrthSubset B S).card / S.card - 1 := by
  simpa [Module.finrank_fin_fun] using
    card_le_two_mul_pow_add_div_sub_one_finrank hq
      (by simpa [Module.finrank_fin_fun] using hev)
      (by simpa [Module.finrank_fin_fun] using hn4) hBsymm hBnd hS hSne

end CharacterSumBound

/-! ### Two-dimensional bound and intermediate $2 q^{n/2} - 1$ bound -/

section IntermediateBounds

/-- In a $2$-dimensional vector space $V$ over a finite field $F$ of odd cardinality, every
$(3, 2)$-orthogonal subset $S \subseteq V$ with respect to any non-degenerate symmetric bilinear
form $B$ has cardinality at most $2(|F| - 1)$. -/
theorem card_le_two_mul_sub_one_of_finrank_two {F V : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hm : Module.finrank F V = 2) {B : BilinForm F V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    {S : Finset V} (hS : IsKLOrthogonal B 3 2 (S : Set V)) :
    S.card ≤ 2 * (Fintype.card F - 1) := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  have hq3 := three_le_card_of_odd hq
  obtain ⟨γ, hγ⟩ := FiniteField.exists_nonsquare (ringChar_ne_two_of_odd_card hq)
  obtain ⟨B', ⟨e⟩, hB'symm, hB'nd, -⟩ := exists_isometryEquiv_pi_of_finrank_eq hm B
  have hS22_eq : maxKLOrthogonalCard B 2 2 = Fintype.card F - 1 ∨
      maxKLOrthogonalCard B 2 2 = 2 := by
    rw [maxKLOrthogonalCard_eq_of_isometryEquiv e 2 2,
      maxKLOrthogonalCard_two_two_eq hγ (by omega) (hB'symm hBsymm) (hB'nd hBnd)]
    have hnot_odd : ¬ Odd 2 := by decide
    simp only [hnot_odd, ↓reduceIte]
    split_ifs <;> norm_num
  by_cases hall_li : ∀ v ∈ S, ∀ w ∈ S, LinearIndependent F ![v, w] → B v w = 0
  · have hAM := card_le_maxKLOrthogonalCard_two_two_add_finrank hS hall_li
    rw [hm] at hAM
    rcases hS22_eq with hS22 | hS22 <;> omega
  · push Not at hall_li
    obtain ⟨v, hvS, w, hwS, hvw_li, hBvw⟩ := hall_li
    have hvw_ne : v ≠ w := fun h ↦ one_ne_zero (Fintype.linearIndependent_iff.mp hvw_li
      ![1, -1] (by rw [Fin.sum_univ_two]; simp [h]) 0)
    have hdec := card_le_firstDecomp_of_ne_zero hBsymm hvS hwS hvw_ne hBvw
    have hSv : (nonOrthNeigh B S v).card ≤ maxKLOrthogonalCard B 2 2 :=
      card_le_maxKLOrthogonalCard
        (isKLOrthogonal_two_two_iff.mpr (isOrthogonalSet_nonOrthNeigh hBsymm hS hvS))
    have hSw : (nonOrthNeigh B S w).card ≤ maxKLOrthogonalCard B 2 2 :=
      card_le_maxKLOrthogonalCard
        (isKLOrthogonal_two_two_iff.mpr (isOrthogonalSet_nonOrthNeigh hBsymm hS hwS))
    have hbot : subsetOrthogonal B ({v, w} : Set V) = ⊥ := Submodule.finrank_eq_zero.mp
      (by have := finrank_subsetOrthogonal_pair hBsymm hBnd hvw_li; omega)
    have hSvw : pairOrthSubset B S v w = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
        obtain ⟨hzS, hzv, hzw⟩ := mem_pairOrthSubset_iff.mp hz
        have hzU : z ∈ subsetOrthogonal B ({v, w} : Set V) :=
          mem_subsetOrthogonal_iff.mpr fun x hx ↦ by
            rcases hx with rfl | rfl <;> assumption
        rw [hbot, Submodule.mem_bot] at hzU
        exact (isKLOrthogonal_iff.mp hS).1 z hzS hzU
    rw [hSvw, Finset.card_empty, add_zero] at hdec
    rcases hS22_eq with hS22 | hS22 <;> omega

/-- Coordinate specialization of `card_le_two_mul_sub_one_of_finrank_two` to $F^2$: for all odd
prime powers $q = |F| \ge 3$ and any non-degenerate symmetric bilinear form $B$ on $F^2$, every
$(3, 2)$-orthogonal subset $S \subseteq F^2$ satisfies $|S| \le 2(q - 1)$. -/
theorem card_le_two_mul_sub_one_dim_two {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {B : BilinForm F (Fin 2 → F)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) {S : Finset (Fin 2 → F)}
    (hS : IsKLOrthogonal B 3 2 (S : Set (Fin 2 → F))) :
    S.card ≤ 2 * (Fintype.card F - 1) :=
  card_le_two_mul_sub_one_of_finrank_two hq (Module.finrank_fin_fun F) hBsymm hBnd hS

/-- Intermediate upper bound $|S| \le 2 |F|^{\dim_F(V)/2} - 1$ for any $(3, 2)$-orthogonal subset
$S \subseteq V$ of a vector space $V$ of even dimension at least $4$ over a finite field $F$ of
odd cardinality. -/
theorem card_le_two_mul_pow_sub_one_of_even_finrank {F V : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hev : Even (Module.finrank F V)) (hn4 : 4 ≤ Module.finrank F V)
    {B : BilinForm F V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    {S : Finset V} (hS : IsKLOrthogonal B 3 2 (S : Set V)) :
    S.card ≤ 2 * Fintype.card F ^ (Module.finrank F V / 2) - 1 := by
  have hq3 := three_le_card_of_odd hq
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · by_cases hlt : 2 * (nonSelfOrthSubset B S).card < S.card
    · have hsp := card_le_two_mul_pow_add_div_sub_one_finrank hq hev hn4 hBsymm hBnd hS hSne
      rwa [Nat.div_eq_of_lt hlt, add_zero] at hsp
    · push Not at hlt
      have hD := card_nonSelfOrthSubset_le_piecewise hBsymm hS
      obtain ⟨m, hm⟩ := hev
      rw [show Module.finrank F V = 2 * m by omega] at hD hn4
      rw [show Module.finrank F V / 2 = m by omega]
      by_cases hm2 : 2 * m ≤ 4
      · simp only [hm2, ↓reduceIte] at hD
        rw [show m = 2 by omega] at hD ⊢
        have hq2 : 9 ≤ Fintype.card F ^ 2 :=
          (by norm_num : 9 ≤ 3 ^ 2).trans (Nat.pow_le_pow_left hq3 2)
        omega
      · simp only [hm2, ↓reduceIte] at hD
        have hdiv2 : 2 * (2 * m * (2 * m + 1) / 2) = (2 * m) * (2 * m + 1) :=
          Nat.mul_div_cancel' ⟨m * (2 * m + 1), by ring⟩
        have hquad := even_quad_sub_two_le_two_mul_pow_sub_one hq3 (m := m) (by omega)
        omega

/-- Coordinate specialization of `card_le_two_mul_pow_sub_one_of_even_finrank` to $F^n$. -/
theorem card_le_two_mul_pow_sub_one_of_even_pi {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {n : ℕ} (hev : Even n) (hn4 : 4 ≤ n)
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    {S : Finset (Fin n → F)} (hS : IsKLOrthogonal B 3 2 (S : Set (Fin n → F))) :
    S.card ≤ 2 * Fintype.card F ^ (n / 2) - 1 := by
  simpa [Module.finrank_fin_fun] using
    card_le_two_mul_pow_sub_one_of_even_finrank hq
      (by simpa [Module.finrank_fin_fun] using hev)
      (by simpa [Module.finrank_fin_fun] using hn4) hBsymm hBnd hS

end IntermediateBounds

/-! ### Maximal $(3, 2)$-orthogonal sets and punctured-line divisibility -/

section MaximalKLOrthogonal

/-- A finite subset $S \subseteq V \setminus \{0\}$ is a maximal $(k, l)$-orthogonal set with
respect to $B$ if $S$ is $(k, l)$-orthogonal and every $(k, l)$-orthogonal finite superset of $S$
coincides with $S$. -/
@[expose]
def IsMaximalKLOrthogonal {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (B : BilinForm F V) (k l : ℕ) (S : Finset V) : Prop :=
  IsKLOrthogonal B k l (S : Set V) ∧
    ∀ T : Finset V, S ⊆ T → IsKLOrthogonal B k l (T : Set V) → T = S

lemma isMaximalKLOrthogonal_def {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (B : BilinForm F V) (k l : ℕ) (S : Finset V) :
    IsMaximalKLOrthogonal B k l S =
      (IsKLOrthogonal B k l (S : Set V) ∧
        ∀ T : Finset V, S ⊆ T → IsKLOrthogonal B k l (T : Set V) → T = S) := rfl

@[simp]
lemma isMaximalKLOrthogonal_iff {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {B : BilinForm F V} {k l : ℕ} {S : Finset V} :
    IsMaximalKLOrthogonal B k l S ↔
      IsKLOrthogonal B k l (S : Set V) ∧
        ∀ T : Finset V, S ⊆ T → IsKLOrthogonal B k l (T : Set V) → T = S := Iff.rfl

/-- Subset $S \setminus D = \{x \in S : B(x, x) = 0\}$ of self-orthogonal elements of $S$. -/
@[expose]
noncomputable def selfOrthSubset {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (B : BilinForm F V) (S : Finset V) : Finset V := by
  classical exact S.filter fun x ↦ B x x = 0

lemma selfOrthSubset_def {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (B : BilinForm F V) (S : Finset V) :
    selfOrthSubset B S = by classical exact S.filter fun x ↦ B x x = 0 := rfl

@[simp]
lemma mem_selfOrthSubset_iff {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {B : BilinForm F V} {S : Finset V} {x : V} :
    x ∈ selfOrthSubset B S ↔ x ∈ S ∧ B x x = 0 := by
  classical simp [selfOrthSubset_def]

lemma card_selfOrthSubset_add_card_nonSelfOrthSubset {F V : Type*} [CommRing F] [AddCommGroup V]
    [Module F V] (B : BilinForm F V) (S : Finset V) :
    (selfOrthSubset B S).card + (nonSelfOrthSubset B S).card = S.card := by
  classical
  have hdisj : Disjoint (selfOrthSubset B S) (nonSelfOrthSubset B S) :=
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      (mem_nonSelfOrthSubset_iff.mp hx₂).2 (mem_selfOrthSubset_iff.mp hx₁).2
  have hunion : selfOrthSubset B S ∪ nonSelfOrthSubset B S = S := by
    ext x; by_cases hxx : B x x = 0 <;> simp [hxx]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

@[simp]
lemma card_selfOrthSubset_eq_sub {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (B : BilinForm F V) (S : Finset V) :
    (selfOrthSubset B S).card = S.card - (nonSelfOrthSubset B S).card := by
  have := card_selfOrthSubset_add_card_nonSelfOrthSubset B S; omega

/-- Every maximal $(3, 2)$-orthogonal subset $S \subseteq V$ with respect to a symmetric bilinear
form $B$ contains all non-zero scalar multiples of each self-orthogonal vector $v \in S$. -/
theorem smul_mem_of_isMaximalKLOrthogonal_three_two {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {B : BilinForm F V} (hBsymm : B.IsSymm) {S : Finset V}
    (hSmax : IsMaximalKLOrthogonal B 3 2 S) {v : V} (hv : v ∈ S) (hvv : B v v = 0)
    {c : F} (hc : c ≠ 0) : c • v ∈ S := by
  classical
  obtain ⟨hS, hmax⟩ := isMaximalKLOrthogonal_iff.mp hSmax
  obtain ⟨hne0, hkl⟩ := isKLOrthogonal_iff.mp hS
  let w := c • v
  have hw0 : w ≠ 0 := smul_ne_zero hc (hne0 v hv)
  have hmk_pair : ∀ {A : Finset V} {p q : V}, p ∈ A → q ∈ A → p ≠ q → B p q = 0 →
      ∃ U ⊆ A, U.card = 2 ∧ (U : Set V).Pairwise fun a b ↦ B a b = 0 :=
    fun {A p q} hpA hqA hpq hBpq ↦ ⟨{p, q}, fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption,
      Finset.card_pair hpq, fun a ha b hb hab ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [(hab rfl).elim, hBpq, (hBsymm.eq _ _).trans hBpq, (hab rfl).elim]⟩
  have hTkl : IsKLOrthogonal B 3 2 ((insert w S : Finset V) : Set V) := by
    refine isKLOrthogonal_iff.mpr ⟨fun z hz ↦ ?_, fun A hAT hAcard ↦ ?_⟩
    · simp only [Finset.coe_insert, Set.mem_insert_iff, SetLike.mem_coe] at hz
      rcases hz with rfl | hzS; exacts [hw0, hne0 z hzS]
    · by_cases hwA : w ∈ A
      · have her_card : (A.erase w).card = 2 := by rw [Finset.card_erase_of_mem hwA]; omega
        obtain ⟨x, y, hxy, her_eq⟩ := Finset.card_eq_two.mp her_card
        have hx_er : x ∈ A.erase w := by simp [her_eq]
        have hy_er : y ∈ A.erase w := by simp [her_eq]
        have hxw : x ≠ w := (Finset.mem_erase.mp hx_er).1
        have hyw : y ≠ w := (Finset.mem_erase.mp hy_er).1
        have hxA : x ∈ A := Finset.erase_subset w A hx_er
        have hyA : y ∈ A := Finset.erase_subset w A hy_er
        have hxS : x ∈ S := (Finset.mem_insert.mp (hAT hxA)).resolve_left hxw
        have hyS : y ∈ S := (Finset.mem_insert.mp (hAT hyA)).resolve_left hyw
        by_cases hx_span : x ∈ F ∙ v
        · obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
          exact hmk_pair hwA hxA hxw.symm (by simp [w, hvv])
        · by_cases hy_span : y ∈ F ∙ v
          · obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy_span
            exact hmk_pair hwA hyA hyw.symm (by simp [w, hvv])
          · have hvx : v ≠ x := fun h ↦ hx_span (h ▸ Submodule.mem_span_singleton_self v)
            have hvy : v ≠ y := fun h ↦ hy_span (h ▸ Submodule.mem_span_singleton_self v)
            let T₀ : Finset V := {v, x, y}
            have hT₀S : (T₀ : Set V) ⊆ (S : Set V) := fun z hz ↦ by
              simp only [T₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            have hT₀card : T₀.card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hvx, hvy]), Finset.card_pair hxy]
            obtain ⟨U₀, hU₀T, hU₀card, hU₀pair⟩ := hkl T₀ hT₀S hT₀card
            obtain ⟨a, b, hab, hU₀eq⟩ := Finset.card_eq_two.mp hU₀card
            have haT : a ∈ T₀ := hU₀T (by simp [hU₀eq])
            have hbT : b ∈ T₀ := hU₀T (by simp [hU₀eq])
            have hBab : B a b = 0 := hU₀pair (by simp [hU₀eq]) (by simp [hU₀eq]) hab
            simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at haT hbT
            rcases haT with rfl | rfl | rfl <;> rcases hbT with rfl | rfl | rfl
            · exact (hab rfl).elim
            · exact hmk_pair hwA hxA hxw.symm (by simp [w, hBab])
            · exact hmk_pair hwA hyA hyw.symm (by simp [w, hBab])
            · exact hmk_pair hwA hxA hxw.symm (by simp [w, (hBsymm.eq _ _).trans hBab])
            · exact (hab rfl).elim
            · exact hmk_pair hxA hyA hab hBab
            · exact hmk_pair hwA hyA hyw.symm (by simp [w, (hBsymm.eq _ _).trans hBab])
            · exact hmk_pair hyA hxA hab hBab
            · exact (hab rfl).elim
      · exact hkl A (fun z hz ↦
          (Finset.mem_insert.mp (hAT hz)).resolve_left fun hzw ↦ hwA (hzw ▸ hz)) hAcard
  rw [← hmax (insert w S) (Finset.subset_insert w S) hTkl]
  exact Finset.mem_insert_self w S

/-- For any maximal $(3, 2)$-orthogonal subset $S \subseteq V$ over a finite field $F$ with
respect to a symmetric bilinear form $B$, the number $|S \setminus D|$ of self-orthogonal vectors
in $S$ is divisible by $|F| - 1$. -/
theorem card_sub_one_dvd_card_selfOrthSubset {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] {B : BilinForm F V} (hBsymm : B.IsSymm) {S : Finset V}
    (hSmax : IsMaximalKLOrthogonal B 3 2 S) :
    (Fintype.card F - 1) ∣ (selfOrthSubset B S).card := by
  classical
  let I : Finset V := selfOrthSubset B S
  have hne0 := (isKLOrthogonal_iff.mp (isMaximalKLOrthogonal_iff.mp hSmax).1).1
  let lineOf : V → Submodule F V := fun v ↦ F ∙ v
  let Lines : Finset (Submodule F V) := I.image lineOf
  have hfiber : ∀ L ∈ Lines, (I.filter fun w ↦ lineOf w = L).card = Fintype.card F - 1 := by
    intro L hL
    obtain ⟨v, hvI, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hvS, hvv⟩ := mem_selfOrthSubset_iff.mp hvI
    have hv0 : v ≠ 0 := hne0 v hvS
    have hinj : Function.Injective (fun u : Fˣ ↦ (u : F) • v) := fun u₁ u₂ h ↦ by
      dsimp only at h
      have hsub : ((u₁ : F) - (u₂ : F)) • v = 0 := by rw [sub_smul, h, sub_self]
      exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv0))
    have hfeq : (I.filter fun w ↦ lineOf w = lineOf v) =
        (Finset.univ : Finset Fˣ).image (fun u : Fˣ ↦ (u : F) • v) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hwI, hline⟩
        have hw0 : w ≠ 0 := hne0 w (mem_selfOrthSubset_iff.mp hwI).1
        have hw_mem : w ∈ F ∙ v := by
          change w ∈ lineOf v; rw [← hline]; exact Submodule.mem_span_singleton_self w
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw_mem
        exact ⟨Units.mk0 c (fun hc0 ↦ hw0 (by simp [hc0])), rfl⟩
      · rintro ⟨u, rfl⟩
        have huS := smul_mem_of_isMaximalKLOrthogonal_three_two hBsymm hSmax hvS hvv u.ne_zero
        exact ⟨mem_selfOrthSubset_iff.mpr ⟨huS, by simp [hvv]⟩,
          Submodule.span_singleton_smul_eq u.isUnit v⟩
    rw [hfeq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_units]
  exact ⟨Lines.card, by
    rw [Finset.card_eq_sum_card_image lineOf I, Finset.sum_congr rfl hfiber,
      Finset.sum_const, smul_eq_mul, mul_comm]⟩

/-- Subtraction-form of `card_sub_one_dvd_card_selfOrthSubset`: for any maximal
$(3, 2)$-orthogonal subset $S \subseteq V$ over $F$, $|F| - 1$ divides $|S| - |D|$. -/
theorem card_sub_one_dvd_card_sub_nonSelfOrthSubset {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] {B : BilinForm F V} (hBsymm : B.IsSymm) {S : Finset V}
    (hSmax : IsMaximalKLOrthogonal B 3 2 S) :
    (Fintype.card F - 1) ∣ S.card - (nonSelfOrthSubset B S).card := by
  rw [← card_selfOrthSubset_eq_sub]
  exact card_sub_one_dvd_card_selfOrthSubset hBsymm hSmax

/-- Coordinate specialization of `card_sub_one_dvd_card_selfOrthSubset` to $F^n$. -/
theorem card_sub_one_dvd_card_selfOrthSubset_pi {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) {S : Finset (Fin n → F)}
    (hSmax : IsMaximalKLOrthogonal B 3 2 S) :
    (Fintype.card F - 1) ∣ (selfOrthSubset B S).card :=
  card_sub_one_dvd_card_selfOrthSubset hBsymm hSmax

end MaximalKLOrthogonal

/-! ### Neighbourhood, restriction, and dichotomy bounds -/

section DichotomyAndHyperplane

private lemma pow_sub_one_add_codim_le {q n d d_max : ℕ} (hq3 : 3 ≤ q) (hle : d ≤ d_max)
    (h2max : 2 * d_max ≤ n) :
    (q ^ d - 1) + (n - 2 * d) ≤ (q ^ d_max - 1) + (n - 2 * d_max) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    have h1 : 1 ≤ q ^ (d + k) := Nat.one_le_pow (d + k) q (by omega)
    have h2 : 3 * q ^ (d + k) ≤ q * q ^ (d + k) := Nat.mul_le_mul_right (q ^ (d + k)) hq3
    have h3 : q ^ (d + (k + 1)) = q * q ^ (d + k) := by rw [← add_assoc, pow_succ']
    omega

private lemma card_selfOrthNeigh_le_pow_sub_one {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {B : BilinForm F V} {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) (s : V) :
    (selfOrthNeigh B S s).card ≤ Fintype.card F ^ Module.finrank F (selfOrthSpan B S s) - 1 := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  let W := selfOrthSpan B S s
  let Wnz : Finset V := (Finset.univ.filter (· ∈ W)).erase 0
  have hsub : selfOrthNeigh B S s ⊆ Wnz := fun r hr ↦ by
    have hr0 : r ≠ 0 := (isKLOrthogonal_iff.mp hS).1 r (mem_selfOrthNeigh_iff.mp hr).1
    have hrW : r ∈ W := by
      change r ∈ selfOrthSpan B S s; rw [selfOrthSpan_def]; exact Submodule.subset_span hr
    exact Finset.mem_erase.mpr ⟨hr0, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrW⟩⟩
  have hle := Finset.card_le_card hsub
  have h0mem : (0 : V) ∈ Finset.univ.filter (· ∈ W) := by simp [W.zero_mem]
  dsimp only [Wnz] at hle
  rwa [Finset.card_erase_of_mem h0mem, (Fintype.card_subtype (· ∈ W)).symm,
    Module.card_eq_pow_finrank (K := F)] at hle

private lemma card_nonOrthNeigh_le_of_nonempty_nonSelfOrthNeigh {F V : Type*} [Field F]
    [Fintype F] (hq3 : 3 ≤ Fintype.card F) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hev : Even (Module.finrank F V)) (hn2 : 2 ≤ Module.finrank F V) {B : BilinForm F V}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {s : V} (hs : s ∈ S)
    (hTs : (nonSelfOrthNeigh B S s).Nonempty) :
    (nonOrthNeigh B S s).card ≤ Fintype.card F ^ (Module.finrank F V / 2 - 1) + 1 := by
  obtain ⟨-, -, -, -, -, h2dim⟩ := nonOrthNeigh_structure hBsymm hBnd hS hs
  have hTpos : 1 ≤ (nonSelfOrthNeigh B S s).card := Finset.card_pos.mpr hTs
  have hR := card_selfOrthNeigh_le_pow_sub_one hS s
  have hadd := card_nonOrthNeigh_eq_add B S s
  obtain ⟨m, hm⟩ := hev
  have hd_le : Module.finrank F (selfOrthSpan B S s) ≤ m - 1 := by omega
  have hstep := pow_sub_one_add_codim_le (n := Module.finrank F V) hq3 hd_le (by omega)
  have hqpos : 1 ≤ Fintype.card F ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  rw [show Module.finrank F V / 2 = m by omega]; omega

private lemma card_nonOrthNeigh_le_of_finrank_le_sub_two {F V : Type*} [Field F] [Fintype F]
    (hq3 : 3 ≤ Fintype.card F) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hev : Even (Module.finrank F V)) (hn4 : 4 ≤ Module.finrank F V) {B : BilinForm F V}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {s : V} (hs : s ∈ S)
    (hdim : Module.finrank F (selfOrthSpan B S s) ≤ Module.finrank F V / 2 - 2) :
    (nonOrthNeigh B S s).card ≤ Fintype.card F ^ (Module.finrank F V / 2 - 2) + 3 := by
  obtain ⟨-, -, -, -, -, h2dim⟩ := nonOrthNeigh_structure hBsymm hBnd hS hs
  have hR := card_selfOrthNeigh_le_pow_sub_one hS s
  have hadd := card_nonOrthNeigh_eq_add B S s
  obtain ⟨m, hm⟩ := hev
  have hm_div : Module.finrank F V / 2 = m := by omega
  rw [hm_div] at hdim ⊢
  have hstep := pow_sub_one_add_codim_le (n := Module.finrank F V) hq3 hdim (by omega)
  have hqpos : 1 ≤ Fintype.card F ^ (m - 2) := Nat.one_le_pow _ _ (by omega)
  omega

private lemma card_nonOrthNeigh_le_of_subspaceEpsilon_eq_one {F V : Type*} [Field F] [Fintype F]
    {γ : F} (hγ : ¬ IsSquare γ) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hev : Even (Module.finrank F V)) (hn2 : 2 ≤ Module.finrank F V) {B : BilinForm F V}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) (heps : subspaceEpsilon γ B = 1) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {s : V} (hs : s ∈ S) :
    (nonOrthNeigh B S s).card ≤ Fintype.card F ^ (Module.finrank F V / 2) - 1 := by
  have _ : Finite V := Module.finite_of_finite F
  obtain ⟨B', ⟨e⟩, hB'symm, hB'nd, heps'⟩ := exists_isometryEquiv_pi_of_finrank_eq rfl B
  have hS22 : maxKLOrthogonalCard B 2 2 = Fintype.card F ^ (Module.finrank F V / 2) - 1 := by
    rw [maxKLOrthogonalCard_eq_of_isometryEquiv e 2 2]
    exact maxKLOrthogonalCard_two_two_of_even_of_epsilon_eq_one hγ hn2 hev (hB'symm hBsymm)
      (hB'nd hBnd) ((heps' γ).symm.trans heps)
  exact hS22 ▸ card_le_maxKLOrthogonalCard
    (isKLOrthogonal_two_two_iff.mpr (isOrthogonalSet_nonOrthNeigh hBsymm hS hs))

private lemma linearIndependent_pair_of_self_eq_zero {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {B : BilinForm F V} {x y : V} (hxy : B x y ≠ 0)
    (hself : B x x = 0 ∨ B y y = 0) : LinearIndependent F ![x, y] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hBy : c 0 * B x y + c 1 * B y y = 0 := by
    simpa [BilinForm.add_left, BilinForm.smul_left] using congr_arg (fun z ↦ B z y) hc
  rcases hself with hxx | hyy
  · by_cases hc1 : c 1 = 0
    · have hc0 : c 0 = 0 := (mul_eq_zero.mp (by simpa [hc1] using hBy)).resolve_right hxy
      fin_cases i <;> assumption
    · exfalso
      have hy_eq : y = -(c 1)⁻¹ • (c 0 • x) := by
        rw [← inv_smul_smul₀ hc1 y, eq_neg_of_add_eq_zero_right hc, smul_neg, neg_smul]
      rw [hy_eq] at hxy; simp [hxx] at hxy
  · have hc0 : c 0 = 0 := (mul_eq_zero.mp (by simpa [hyy] using hBy)).resolve_right hxy
    have hy0 : y ≠ 0 := fun h0 ↦ hxy (by simp [h0])
    have hc1 : c 1 = 0 := (smul_eq_zero.mp (by simpa [hc0] using hc)).resolve_right hy0
    fin_cases i <;> assumption

private lemma card_pairOrthSubset_le_even {F V : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hev : Even (Module.finrank F V)) (hn4 : 4 ≤ Module.finrank F V) {B : BilinForm F V}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {v w : V} (hvw : LinearIndependent F ![v, w])
    (hdet : B v w ^ 2 ≠ B v v * B w w) :
    (pairOrthSubset B S v w).card ≤
      if Module.finrank F V = 4 then 2 * (Fintype.card F - 1)
      else 2 * Fintype.card F ^ (Module.finrank F V / 2 - 1) - 1 := by
  obtain ⟨hndU, hsymmU⟩ := nondegenerate_restrict_subsetOrthogonal_pair hBsymm hBnd hvw hdet
  have hdimU := finrank_subsetOrthogonal_pair hBsymm hBnd hvw
  obtain ⟨S', hS'_card, -, hS'_kl⟩ := exists_finset_subsetOrthogonal_of_pairOrthSubset B S v w
  rw [← hS'_card]
  by_cases hn_eq4 : Module.finrank F V = 4
  · simp only [hn_eq4, ↓reduceIte]
    exact card_le_two_mul_sub_one_of_finrank_two hq (by omega) hsymmU hndU (hS'_kl hS)
  · simp only [hn_eq4, ↓reduceIte]
    obtain ⟨m, hm⟩ := hev
    have hevU : Even (Module.finrank F (subsetOrthogonal B ({v, w} : Set V))) := ⟨m - 1, by omega⟩
    have hle := card_le_two_mul_pow_sub_one_of_even_finrank hq hevU (by omega) hsymmU hndU
      (hS'_kl hS)
    rwa [show Module.finrank F (subsetOrthogonal B ({v, w} : Set V)) / 2 =
      Module.finrank F V / 2 - 1 by omega] at hle

private lemma card_pairOrthSubset_le_two_mul_pow_sub_one {F V : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hev : Even (Module.finrank F V)) (hn4 : 4 ≤ Module.finrank F V) {B : BilinForm F V}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {v w : V} (hvw : LinearIndependent F ![v, w])
    (hdet : B v w ^ 2 ≠ B v v * B w w) :
    (pairOrthSubset B S v w).card ≤ 2 * Fintype.card F ^ (Module.finrank F V / 2 - 1) - 1 := by
  have hp := card_pairOrthSubset_le_even hq hev hn4 hBsymm hBnd hS hvw hdet
  by_cases hm4 : Module.finrank F V = 4
  · simp only [hm4, ↓reduceIte] at hp ⊢; norm_num; omega
  · simpa [hm4] using hp

/-- Three-way dichotomy for a $(3, 2)$-orthogonal subset $S \subseteq V$ of an even-dimensional
vector space $V$ ($\dim_F(V) \ge 4$) over a finite field $F$ with non-square $\gamma$ and
$\varepsilon(B) = 1$: either $|S| \le 2 |F|^{\dim_F(V)/2} - 2$, or $|D| = 2$, or every $v \in S$
has $|T_{\bm{v}}| \le 1$. -/
theorem card_le_or_card_nonSelfOrthSubset_eq_two_or_forall_card_le_one_finrank {F V : Type*}
    [Field F] [Fintype F] {γ : F} (hγ : ¬ IsSquare γ) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hev : Even (Module.finrank F V)) (hn4 : 4 ≤ Module.finrank F V)
    {B : BilinForm F V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    (heps : subspaceEpsilon γ B = 1) {S : Finset V} (hS : IsKLOrthogonal B 3 2 (S : Set V)) :
    S.card ≤ 2 * Fintype.card F ^ (Module.finrank F V / 2) - 2 ∨
      (nonSelfOrthSubset B S).card = 2 ∨
      ∀ v ∈ S, (nonSelfOrthNeigh B S v).card ≤ 1 := by
  classical
  have hq := odd_card_of_not_isSquare hγ
  have hq3 := three_le_card_of_odd hq
  by_cases hD2 : (nonSelfOrthSubset B S).card = 2
  · exact Or.inr (Or.inl hD2)
  by_cases hTv1 : ∀ v ∈ S, (nonSelfOrthNeigh B S v).card ≤ 1
  · exact Or.inr (Or.inr hTv1)
  refine Or.inl ?_
  push Not at hTv1
  obtain ⟨v, hvS, hTv_gt⟩ := hTv1
  obtain ⟨w₁, hw₁T, w₂, hw₂T, hw12⟩ := Finset.one_lt_card.mp hTv_gt
  obtain ⟨hw₁S, hw₁v, hBw₁v, hBw₁⟩ := mem_nonSelfOrthNeigh_iff.mp hw₁T
  obtain ⟨hw₂S, hw₂v, hBw₂v, hBw₂⟩ := mem_nonSelfOrthNeigh_iff.mp hw₂T
  have horth_Sv := (isOrthogonalSet_iff.mp (isOrthogonalSet_nonOrthNeigh hBsymm hS hvS)).2
  have hBw12 : B w₁ w₂ = 0 := horth_Sv
    (mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inr hw₁T))
    (mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inr hw₂T)) hw12
  obtain ⟨m, hm⟩ := hev
  have hm2 : 2 ≤ m := by omega
  have hm_div : Module.finrank F V / 2 = m := by omega
  have hqm1_ge3 : 3 ≤ Fintype.card F ^ (m - 1) := three_le_pow hq3 (by omega)
  have hpow_m : Fintype.card F ^ m = Fintype.card F * Fintype.card F ^ (m - 1) := by
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  have hqm_ge : 3 * Fintype.card F ^ (m - 1) ≤ Fintype.card F ^ m := by
    rw [hpow_m]; exact Nat.mul_le_mul_right _ hq3
  by_cases hvv : B v v ≠ 0
  · have hv_Tw₁ : v ∈ nonSelfOrthNeigh B S w₁ :=
      mem_nonSelfOrthNeigh_iff.mpr ⟨hvS, hw₁v.symm, fun h ↦ hBw₁v ((hBsymm.eq w₁ v).trans h), hvv⟩
    have hv_Tw₂ : v ∈ nonSelfOrthNeigh B S w₂ :=
      mem_nonSelfOrthNeigh_iff.mpr ⟨hvS, hw₂v.symm, fun h ↦ hBw₂v ((hBsymm.eq w₂ v).trans h), hvv⟩
    have hSw₁ := card_nonOrthNeigh_le_of_nonempty_nonSelfOrthNeigh hq3 ⟨m, hm⟩ (by omega)
      hBsymm hBnd hS hw₁S ⟨v, hv_Tw₁⟩
    have hSw₂ := card_nonOrthNeigh_le_of_nonempty_nonSelfOrthNeigh hq3 ⟨m, hm⟩ (by omega)
      hBsymm hBnd hS hw₂S ⟨v, hv_Tw₂⟩
    have hv_inter : v ∈ nonOrthNeigh B S w₁ ∩ nonOrthNeigh B S w₂ :=
      Finset.mem_inter.mpr
        ⟨mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inr hv_Tw₁),
          mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inr hv_Tw₂)⟩
    have hunion12 : (nonOrthNeigh B S w₁ ∪ nonOrthNeigh B S w₂).card ≤
        2 * Fintype.card F ^ (m - 1) + 1 := by
      have hcard_u := Finset.card_union_add_card_inter (nonOrthNeigh B S w₁) (nonOrthNeigh B S w₂)
      have hinter_pos : 1 ≤ (nonOrthNeigh B S w₁ ∩ nonOrthNeigh B S w₂).card :=
        Finset.card_pos.mpr ⟨v, hv_inter⟩
      rw [hm_div] at hSw₁ hSw₂; omega
    have hw12_li : LinearIndependent F ![w₁, w₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      rw [Fin.sum_univ_two] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      fin_cases i
      · have h1 : B (c 0 • w₁ + c 1 • w₂) w₁ = 0 := by rw [hc, BilinForm.zero_left]
        simp only [BilinForm.add_left, BilinForm.smul_left, (hBsymm.eq w₂ w₁).trans hBw12,
          mul_zero, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right hBw₁
      · have h2 : B (c 0 • w₁ + c 1 • w₂) w₂ = 0 := by rw [hc, BilinForm.zero_left]
        simp only [BilinForm.add_left, BilinForm.smul_left, hBw12, mul_zero, zero_add] at h2
        exact (mul_eq_zero.mp h2).resolve_right hBw₂
    have hw12_det : B w₁ w₂ ^ 2 ≠ B w₁ w₁ * B w₂ w₂ := by
      rw [hBw12, zero_pow (by omega)]; exact (mul_ne_zero hBw₁ hBw₂).symm
    have hSsub : S ⊆ (nonOrthNeigh B S w₁ ∪ nonOrthNeigh B S w₂) ∪
        pairOrthSubset B S w₁ w₂ ∪ {w₁, w₂} := fun z hz ↦ by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      have := (mem_firstDecomp_iff B hw₁S hw₂S z).mp hz; tauto
    have hScard_le : S.card ≤ (nonOrthNeigh B S w₁ ∪ nonOrthNeigh B S w₂).card +
        (pairOrthSubset B S w₁ w₂).card + 2 := by
      have h1 := Finset.card_le_card hSsub
      have h2 := Finset.card_union_le
        ((nonOrthNeigh B S w₁ ∪ nonOrthNeigh B S w₂) ∪ pairOrthSubset B S w₁ w₂) {w₁, w₂}
      have h3 := Finset.card_union_le (nonOrthNeigh B S w₁ ∪ nonOrthNeigh B S w₂)
        (pairOrthSubset B S w₁ w₂)
      have h4 : ({w₁, w₂} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    rw [hm_div]
    by_cases hm_eq2 : m = 2
    · have hp := card_pairOrthSubset_le_two_mul_pow_sub_one hq ⟨m, hm⟩ hn4 hBsymm hBnd hS
        hw12_li hw12_det
      rw [hm_div] at hp
      rw [hm_eq2] at hunion12 hp ⊢
      norm_num at hunion12 hp ⊢
      have hq_sq : 4 * Fintype.card F + 3 ≤ 2 * Fintype.card F ^ 2 := by nlinarith
      omega
    · obtain ⟨hndU, hsymmU⟩ := nondegenerate_restrict_subsetOrthogonal_pair hBsymm hBnd
        hw12_li hw12_det
      have hdimU := finrank_subsetOrthogonal_pair hBsymm hBnd hw12_li
      obtain ⟨S', hS'_card, -, hS'_kl⟩ :=
        exists_finset_subsetOrthogonal_of_pairOrthSubset B S w₁ w₂
      have hp : (pairOrthSubset B S w₁ w₂).card ≤ 3 * Fintype.card F ^ (m - 1) := by
        rw [← hS'_card]
        have h3 := card_le_three_mul_pow_half_finrank hq hsymmU hndU (hS'_kl hS)
        rwa [show Module.finrank F (subsetOrthogonal B ({w₁, w₂} : Set V)) / 2 = m - 1 by omega]
          at h3
      have hqm1_ge9 : 9 ≤ Fintype.card F ^ (m - 1) :=
        ((by norm_num : 9 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
          (Nat.pow_le_pow_left hq3 _)
      omega
  · push Not at hvv
    have hpair_sub : ({w₁, w₂} : Finset V) ⊆ nonSelfOrthSubset B S := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [mem_nonSelfOrthSubset_iff.mpr ⟨hw₁S, hBw₁⟩,
        mem_nonSelfOrthSubset_iff.mpr ⟨hw₂S, hBw₂⟩]
    have hD_ge3 : 3 ≤ (nonSelfOrthSubset B S).card := by
      have hle2 := Finset.card_le_card hpair_sub
      rw [Finset.card_pair hw12] at hle2; omega
    have hsdiff_pos : 0 < (nonSelfOrthSubset B S \ {w₁, w₂}).card := by
      have h := Finset.card_sdiff_add_card_eq_card hpair_sub
      rw [Finset.card_pair hw12] at h; omega
    obtain ⟨w₃, hw₃_sdiff⟩ := Finset.card_pos.mp hsdiff_pos
    have hw₃D : w₃ ∈ nonSelfOrthSubset B S := (Finset.mem_sdiff.mp hw₃_sdiff).1
    have hw₃_not : w₃ ∉ ({w₁, w₂} : Finset V) := (Finset.mem_sdiff.mp hw₃_sdiff).2
    obtain ⟨hw₃S, hBw₃⟩ := mem_nonSelfOrthSubset_iff.mp hw₃D
    have hw₃w₁ : w₃ ≠ w₁ := fun h ↦ hw₃_not (by simp [h])
    have hw₃w₂ : w₃ ≠ w₂ := fun h ↦ hw₃_not (by simp [h])
    let B₀ : Finset V := selfOrthNeigh B S v ∪ {w₁, w₂}
    have hB₀_sub : B₀ ⊆ nonOrthNeigh B S v := fun z hz ↦ by
      simp only [B₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzR | rfl | rfl
      exacts [mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inl hzR),
        mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inr hw₁T),
        mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inr hw₂T)]
    by_cases hex_u : ∃ u ∈ B₀, B w₃ u ≠ 0
    · obtain ⟨u, hu_mem, hBw₃u⟩ := hex_u
      obtain ⟨huS, huv_ne, hBuv⟩ := mem_nonOrthNeigh_iff.mp (hB₀_sub hu_mem)
      have hw₃u_ne : w₃ ≠ u := by
        simp only [B₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with huR | rfl | rfl
        exacts [fun h ↦ hBw₃ (h ▸ (mem_selfOrthNeigh_iff.mp huR).2.2.2), hw₃w₁, hw₃w₂]
      have hw₃_Tu : w₃ ∈ nonSelfOrthNeigh B S u :=
        mem_nonSelfOrthNeigh_iff.mpr ⟨hw₃S, hw₃u_ne, hBw₃u, hBw₃⟩
      have hSu := card_nonOrthNeigh_le_of_nonempty_nonSelfOrthNeigh hq3 ⟨m, hm⟩ (by omega)
        hBsymm hBnd hS huS ⟨w₃, hw₃_Tu⟩
      have hSv := card_nonOrthNeigh_le_of_nonempty_nonSelfOrthNeigh hq3 ⟨m, hm⟩ (by omega)
        hBsymm hBnd hS hvS ⟨w₁, hw₁T⟩
      have huv_li := linearIndependent_pair_of_self_eq_zero hBuv (Or.inr hvv)
      have huv_det : B u v ^ 2 ≠ B u u * B v v := by rw [hvv, mul_zero]; exact pow_ne_zero 2 hBuv
      have hp := card_pairOrthSubset_le_two_mul_pow_sub_one hq ⟨m, hm⟩ hn4 hBsymm hBnd hS
        huv_li huv_det
      have hdec := card_le_firstDecomp_of_ne_zero hBsymm huS hvS huv_ne hBuv
      rw [hm_div] at hSu hSv hp ⊢
      omega
    · push Not at hex_u
      let A : Finset V := insert w₃ B₀
      have hne0 := (isKLOrthogonal_iff.mp hS).1
      have hA_orth : IsOrthogonalSet B (A : Set V) := by
        refine isOrthogonalSet_iff.mpr ⟨fun a ha ↦ ?_, fun a₁ ha₁ a₂ ha₂ ha12 ↦ ?_⟩
        · rcases Finset.mem_insert.mp ha with rfl | haB
          exacts [hne0 a hw₃S, hne0 a (mem_nonOrthNeigh_iff.mp (hB₀_sub haB)).1]
        · rcases Finset.mem_insert.mp ha₁ with rfl | ha₁B <;>
            rcases Finset.mem_insert.mp ha₂ with rfl | ha₂B
          · exact (ha12 rfl).elim
          · exact hex_u a₂ ha₂B
          · exact (hBsymm.eq a₁ a₂).trans (hex_u a₁ ha₁B)
          · exact horth_Sv (hB₀_sub ha₁B) (hB₀_sub ha₂B) ha12
      have hstruct := orthogonalSet_span_structure hBnd hA_orth
      have hset_self : {z : V | z ∈ A ∧ B z z = 0} = (selfOrthNeigh B S v : Set V) := by
        ext z
        simp only [A, B₀, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
          Set.mem_ofPred_eq, SetLike.mem_coe]
        exact ⟨by rintro ⟨rfl | hzR | rfl | rfl, hz0⟩
                  exacts [(hBw₃ hz0).elim, hzR, (hBw₁ hz0).elim, (hBw₂ hz0).elim],
          fun hzR ↦ ⟨Or.inr (Or.inl hzR), (mem_selfOrthNeigh_iff.mp hzR).2.2.2⟩⟩
      have hTA_eq : nonSelfOrthSubset B A = {w₃, w₁, w₂} := by
        ext z
        simp only [mem_nonSelfOrthSubset_iff, A, B₀, Finset.mem_insert, Finset.mem_union,
          Finset.mem_singleton]
        exact ⟨by rintro ⟨rfl | hzR | rfl | rfl, hzne⟩
                  exacts [Or.inl rfl, (hzne (mem_selfOrthNeigh_iff.mp hzR).2.2.2).elim,
                    Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)],
          by rintro (rfl | rfl | rfl)
             exacts [⟨Or.inl rfl, hBw₃⟩, ⟨Or.inr (Or.inr (Or.inl rfl)), hBw₁⟩,
               ⟨Or.inr (Or.inr (Or.inr rfl)), hBw₂⟩]⟩
      have hTA_card : ({w₃, w₁, w₂} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem hw₃_not, Finset.card_pair hw12]
      dsimp only at hstruct
      rw [hset_self, ← selfOrthSpan_def, hTA_eq, hTA_card] at hstruct
      have h2dim_A := hstruct.2.2.2.2.2.2
      have hSv := card_nonOrthNeigh_le_of_finrank_le_sub_two hq3 ⟨m, hm⟩ hn4 hBsymm hBnd hS
        hvS (by omega)
      have hSw₁ := card_nonOrthNeigh_le_of_subspaceEpsilon_eq_one hγ ⟨m, hm⟩ (by omega)
        hBsymm hBnd heps hS hw₁S
      have hw₁v_li := linearIndependent_pair_of_self_eq_zero hBw₁v (Or.inr hvv)
      have hw₁v_det : B w₁ v ^ 2 ≠ B w₁ w₁ * B v v := by
        rw [hvv, mul_zero]; exact pow_ne_zero 2 hBw₁v
      have hp := card_pairOrthSubset_le_even hq ⟨m, hm⟩ hn4 hBsymm hBnd hS hw₁v_li hw₁v_det
      have hdec := card_le_firstDecomp_of_ne_zero hBsymm hw₁S hvS hw₁v hBw₁v
      rw [hm_div] at hSv hSw₁ hp ⊢
      by_cases hm4 : Module.finrank F V = 4
      · simp only [hm4, ↓reduceIte] at hp
        have hm_val : m = 2 := by omega
        rw [hm_val] at hSv hSw₁ ⊢
        norm_num at hSv ⊢
        have hq_quad : Fintype.card F ^ 2 + 2 * Fintype.card F + 3 ≤ 2 * Fintype.card F ^ 2 := by
          nlinarith
        omega
      · simp only [hm4, ↓reduceIte] at hp
        have hm3 : 3 ≤ m := by omega
        have hqm2_ge3 : 3 ≤ Fintype.card F ^ (m - 2) := three_le_pow hq3 (by omega)
        have hpow1 : Fintype.card F ^ (m - 1) = Fintype.card F * Fintype.card F ^ (m - 2) := by
          rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
        have hpow2 : Fintype.card F ^ m = Fintype.card F ^ 2 * Fintype.card F ^ (m - 2) := by
          rw [← pow_add, show 2 + (m - 2) = m by omega]
        rw [hpow2] at hSw₁ ⊢
        rw [hpow1] at hp
        have hgap : 2 * Fintype.card F + 2 ≤ Fintype.card F ^ 2 := by nlinarith
        have hprod := Nat.mul_le_mul_right (Fintype.card F ^ (m - 2)) hgap
        rw [add_mul, mul_assoc] at hprod
        have hqp_pos : 1 ≤ Fintype.card F * Fintype.card F ^ (m - 2) :=
          Nat.mul_pos (by omega) (by omega)
        omega

/-- Coordinate specialization of
`card_le_or_card_nonSelfOrthSubset_eq_two_or_forall_card_le_one_finrank` to $F^n$. -/
theorem card_le_or_card_nonSelfOrthSubset_eq_two_or_forall_card_le_one_pi {F : Type*} [Field F]
    [Fintype F] {γ : F} (hγ : ¬ IsSquare γ) {n : ℕ} (hev : Even n) (hn4 : 4 ≤ n)
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    (heps : epsilon γ B = 1) {S : Finset (Fin n → F)}
    (hS : IsKLOrthogonal B 3 2 (S : Set (Fin n → F))) :
    S.card ≤ 2 * Fintype.card F ^ (n / 2) - 2 ∨
      (nonSelfOrthSubset B S).card = 2 ∨
      ∀ v ∈ S, (nonSelfOrthNeigh B S v).card ≤ 1 := by
  simpa [Module.finrank_fin_fun] using
    card_le_or_card_nonSelfOrthSubset_eq_two_or_forall_card_le_one_finrank hγ
      (by simpa [Module.finrank_fin_fun] using hev)
      (by simpa [Module.finrank_fin_fun] using hn4) hBsymm hBnd
      (by simpa using heps) hS

/-- If $S \subseteq \{z\}^\perp$ is a $(3, 2)$-orthogonal subset of an even-dimensional vector
space $V$ ($\dim_F(V) \ge 4$) over a finite field $F$ of odd cardinality and $B(z, z) \neq 0$,
then $|S| \le 3 |F|^{\dim_F(V)/2 - 1} \le 2 |F|^{\dim_F(V)/2} - 2$. -/
theorem card_le_three_mul_pow_pred_of_subset_orthogonal_singleton_finrank {F V : Type*} [Field F]
    [Fintype F] (hq : Odd (Fintype.card F)) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hev : Even (Module.finrank F V)) (hn4 : 4 ≤ Module.finrank F V) {B : BilinForm F V}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {z : V} (hz : B z z ≠ 0)
    (hSz : (S : Set V) ⊆ (subsetOrthogonal B ({z} : Set V) : Set V)) :
    S.card ≤ 3 * Fintype.card F ^ (Module.finrank F V / 2 - 1) ∧
      3 * Fintype.card F ^ (Module.finrank F V / 2 - 1) ≤
        2 * Fintype.card F ^ (Module.finrank F V / 2) - 2 := by
  have hq3 := three_le_card_of_odd hq
  have hpz : pairOrthSubset B S z z = S := by
    ext v
    simp only [mem_pairOrthSubset_iff, and_self, and_iff_left_iff_imp]
    exact fun hv ↦ mem_subsetOrthogonal_iff.mp (hSz hv) z (Set.mem_singleton z)
  have hzz := exists_finset_subsetOrthogonal_of_pairOrthSubset B S z z
  rw [Set.pair_eq_singleton, hpz] at hzz
  obtain ⟨S', hS'_card, -, hS'_kl⟩ := hzz
  obtain ⟨hndU, hdimU⟩ := nondegenerate_restrict_subsetOrthogonal_singleton hBsymm hBnd hz
  have h3 := card_le_three_mul_pow_half_finrank hq
    (isSymm_restrict hBsymm (subsetOrthogonal B ({z} : Set V))) hndU (hS'_kl hS)
  obtain ⟨m, hm⟩ := hev
  rw [hS'_card, show Module.finrank F (subsetOrthogonal B ({z} : Set V)) / 2 =
    Module.finrank F V / 2 - 1 by omega] at h3
  have hqm1_ge3 : 3 ≤ Fintype.card F ^ (Module.finrank F V / 2 - 1) :=
    three_le_pow hq3 (by omega)
  have hpow_m : Fintype.card F ^ (Module.finrank F V / 2) =
      Fintype.card F * Fintype.card F ^ (Module.finrank F V / 2 - 1) := by
    rw [← pow_succ', show Module.finrank F V / 2 - 1 + 1 = Module.finrank F V / 2 by omega]
  have hmul : 6 * Fintype.card F ^ (Module.finrank F V / 2 - 1) ≤
      2 * Fintype.card F ^ (Module.finrank F V / 2) := by
    rw [hpow_m]
    have := Nat.mul_le_mul_right (Fintype.card F ^ (Module.finrank F V / 2 - 1)) hq3
    omega
  exact ⟨h3, by omega⟩

/-- Coordinate specialization of
`card_le_three_mul_pow_pred_of_subset_orthogonal_singleton_finrank` to $F^n$. -/
theorem card_le_three_mul_pow_pred_of_subset_orthogonal_singleton_pi {F : Type*} [Field F]
    [Fintype F] (hq : Odd (Fintype.card F)) {n : ℕ} (hev : Even n) (hn4 : 4 ≤ n)
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    {S : Finset (Fin n → F)} (hS : IsKLOrthogonal B 3 2 (S : Set (Fin n → F)))
    {z : Fin n → F} (hz : B z z ≠ 0)
    (hSz : (S : Set (Fin n → F)) ⊆ (subsetOrthogonal B ({z} : Set (Fin n → F)) :
      Set (Fin n → F))) :
    S.card ≤ 3 * Fintype.card F ^ (n / 2 - 1) ∧
      3 * Fintype.card F ^ (n / 2 - 1) ≤ 2 * Fintype.card F ^ (n / 2) - 2 := by
  simpa [Module.finrank_fin_fun] using
    card_le_three_mul_pow_pred_of_subset_orthogonal_singleton_finrank hq
      (by simpa [Module.finrank_fin_fun] using hev)
      (by simpa [Module.finrank_fin_fun] using hn4) hBsymm hBnd hS hz hSz

end DichotomyAndHyperplane

/-! ### Sharp all-odd-$q$ bound for even dimension and $\varepsilon(\mathcal{B}) = 1$ -/

section MainEvenEpsilonOneTheorem

private lemma even_card_of_fixed_point_free_involution {α : Type*} (g : α → α) :
    ∀ (n : ℕ) (D : Finset α), D.card = n →
      (∀ x ∈ D, g x ∈ D ∧ g x ≠ x ∧ g (g x) = x) → Even D.card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hDcard hinv
    rcases D.eq_empty_or_nonempty with rfl | ⟨x, hxD⟩
    · simp
    · obtain ⟨hgxD, hgx_ne, hg_gx⟩ := hinv x hxD
      let y := g x
      let D' := (D.erase x).erase y
      have hy_er : y ∈ D.erase x := Finset.mem_erase.mpr ⟨hgx_ne, hgxD⟩
      have hcard_D' : D'.card + 2 = D.card := by
        dsimp only [D']
        rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hxD]
        have hpos : 2 ≤ D.card := by
          have := Finset.card_le_card (show ({x, y} : Finset α) ⊆ D from fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption)
          rwa [Finset.card_pair hgx_ne.symm] at this
        omega
      have hinv' : ∀ z ∈ D', g z ∈ D' ∧ g z ≠ z ∧ g (g z) = z := by
        intro z hzD'
        have hzy : z ≠ y := (Finset.mem_erase.mp hzD').1
        have hz_er : z ∈ D.erase x := (Finset.mem_erase.mp hzD').2
        have hzx : z ≠ x := (Finset.mem_erase.mp hz_er).1
        obtain ⟨hgzD, hgz_ne, hg_gz⟩ := hinv z (Finset.mem_erase.mp hz_er).2
        have hgz_ne_x : g z ≠ x := fun h ↦ hzy (by rw [← hg_gz, h])
        have hgz_ne_y : g z ≠ y := fun h ↦ hzx (by rw [← hg_gz, h]; exact hg_gx)
        exact ⟨Finset.mem_erase.mpr ⟨hgz_ne_y, Finset.mem_erase.mpr ⟨hgz_ne_x, hgzD⟩⟩,
          hgz_ne, hg_gz⟩
      obtain ⟨k, hk⟩ := ih D'.card (by omega) D' rfl hinv'
      exact ⟨k + 1, by omega⟩

/-- Sharp upper bound for all odd prime powers $q = |F| \ge 3$ and all even dimensions: on any
finite-dimensional vector space $V$ over $F$ of even dimension, if $\gamma \in F$ is a non-square
and $\varepsilon(B) = 1$ for a non-degenerate symmetric bilinear form $B$, then every
$(3, 2)$-orthogonal subset $S \subseteq V$ satisfies $|S| \le 2 |F|^{\dim_F(V)/2} - 2$. -/
theorem card_le_of_even_subspaceEpsilon_eq_one {F V : Type*} [Field F] [Fintype F] {γ : F}
    (hγ : ¬ IsSquare γ) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hev : Even (Module.finrank F V)) {B : BilinForm F V} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) (heps : subspaceEpsilon γ B = 1) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) :
    S.card ≤ 2 * Fintype.card F ^ (Module.finrank F V / 2) - 2 := by
  classical
  have hq := odd_card_of_not_isSquare hγ
  have hq3 := three_le_card_of_odd hq
  obtain ⟨m, hm⟩ := hev
  have hm_div : Module.finrank F V / 2 = m := by omega
  rcases m with _ | _ | m'
  · have hn0 : Module.finrank F V = 0 := by omega
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hn0
    have hSempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (isKLOrthogonal_iff.mp hS).1 x hx (Subsingleton.elim x 0)
    simp [hSempty, hm_div]
  · have hn2 : Module.finrank F V = 2 := by omega
    have h2 := card_le_two_mul_sub_one_of_finrank_two hq hn2 hBsymm hBnd hS
    rw [hm_div, pow_one]; omega
  · set m := m' + 2
    have hn4 : 4 ≤ Module.finrank F V := by omega
    have hevV : Even (Module.finrank F V) := ⟨m, hm⟩
    have hmax_all : ∀ T : Finset V, IsKLOrthogonal B 3 2 (T : Set V) →
        T.card ≤ 2 * Fintype.card F ^ m - 1 := fun T hT ↦ by
      simpa [hm_div] using card_le_two_mul_pow_sub_one_of_even_finrank hq hevV hn4 hBsymm hBnd hT
    rw [hm_div]
    by_contra! hgt
    have hle1 := hmax_all S hS
    have hq_pow_ge9 : 9 ≤ Fintype.card F ^ m :=
      ((by norm_num : 9 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
        (Nat.pow_le_pow_left hq3 m)
    have hScard : S.card = 2 * Fintype.card F ^ m - 1 := by omega
    have hSmax : IsMaximalKLOrthogonal B 3 2 S :=
      isMaximalKLOrthogonal_iff.mpr ⟨hS, fun T hST hT ↦
        (Finset.eq_of_subset_of_card_le hST (by have := hmax_all T hT; omega)).symm⟩
    obtain ⟨c, hc⟩ := card_sub_one_dvd_card_selfOrthSubset hBsymm hSmax
    obtain ⟨r, hr⟩ := id hq
    have hev_self : Even (selfOrthSubset B S).card := ⟨r * c, by
      rw [hc, hr, show 2 * r + 1 - 1 = 2 * r by omega]; ring⟩
    have hsum_SD := card_selfOrthSubset_add_card_nonSelfOrthSubset B S
    have hnot_even_D : ¬ Even (nonSelfOrthSubset B S).card := by
      rintro ⟨d, hd⟩; obtain ⟨e, he⟩ := hev_self; omega
    have hpow_m : Fintype.card F ^ m = Fintype.card F * Fintype.card F ^ (m - 1) := by
      rw [← pow_succ', show m - 1 + 1 = m by omega]
    have hmul3 : 3 * Fintype.card F ^ (m - 1) ≤ Fintype.card F ^ m := by
      rw [hpow_m]; exact Nat.mul_le_mul_right _ hq3
    have hcov : ∀ w ∈ nonSelfOrthSubset B S, ∃ v ∈ S, w ∈ nonSelfOrthNeigh B S v := by
      intro w hwD
      obtain ⟨hwS, hBw⟩ := mem_nonSelfOrthSubset_iff.mp hwD
      by_contra hno
      push Not at hno
      have her_sub : ((S.erase w : Finset V) : Set V) ⊆
          (subsetOrthogonal B ({w} : Set V) : Set V) := by
        intro v hv_er
        obtain ⟨hvw, hvS⟩ := Finset.mem_erase.mp hv_er
        rw [SetLike.mem_coe, mem_subsetOrthogonal_iff]
        rintro x hx
        rw [Set.mem_singleton_iff.mp hx]
        by_contra hBvw
        exact hno v hvS (mem_nonSelfOrthNeigh_iff.mpr
          ⟨hwS, hvw.symm, fun h ↦ hBvw ((hBsymm.eq v w).trans h), hBw⟩)
      have her_kl : IsKLOrthogonal B 3 2 ((S.erase w : Finset V) : Set V) :=
        hS.mono (Finset.erase_subset w S)
      obtain ⟨hle3, -⟩ := card_le_three_mul_pow_pred_of_subset_orthogonal_singleton_finrank
        hq hevV hn4 hBsymm hBnd her_kl hBw her_sub
      rw [hm_div] at hle3
      have her_card : (S.erase w).card + 1 = S.card := Finset.card_erase_add_one hwS
      have hqm1_ge3 : 3 ≤ Fintype.card F ^ (m - 1) := three_le_pow hq3 (by omega)
      omega
    rcases card_le_or_card_nonSelfOrthSubset_eq_two_or_forall_card_le_one_finrank
        hγ hevV hn4 hBsymm hBnd heps hS with hle2 | hD2 | hTv1
    · rw [hm_div] at hle2; omega
    · exact hnot_even_D ⟨1, by omega⟩
    · have hv_in_D : ∀ {w v : V}, w ∈ nonSelfOrthSubset B S → v ∈ S →
          w ∈ nonSelfOrthNeigh B S v → v ∈ nonSelfOrthSubset B S := by
        intro w v _ hvS hw_Tv
        by_contra hv_notD
        have hvv : B v v = 0 := by
          by_contra hvv_ne; exact hv_notD (mem_nonSelfOrthSubset_iff.mpr ⟨hvS, hvv_ne⟩)
        obtain ⟨hwS, hwv_ne, hBwv, -⟩ := mem_nonSelfOrthNeigh_iff.mp hw_Tv
        have hBvw : B v w ≠ 0 := fun h ↦ hBwv ((hBsymm.eq w v).trans h)
        have hTv_le1 := hTv1 v hvS
        have hTv_pos : 1 ≤ (nonSelfOrthNeigh B S v).card := Finset.card_pos.mpr ⟨w, hw_Tv⟩
        obtain ⟨-, -, -, -, -, h2dim⟩ := nonOrthNeigh_structure hBsymm hBnd hS hvS
        have hd_le : Module.finrank F (selfOrthSpan B S v) ≤ m - 1 := by omega
        have hRv_le := card_selfOrthNeigh_le_pow_sub_one hS v
        have hpow_le : Fintype.card F ^ Module.finrank F (selfOrthSpan B S v) ≤
            Fintype.card F ^ (m - 1) := Nat.pow_le_pow_right (by omega) hd_le
        have hqpos_d : 1 ≤ Fintype.card F ^ Module.finrank F (selfOrthSpan B S v) :=
          Nat.one_le_pow _ _ (by omega)
        have hSv_le : (nonOrthNeigh B S v).card ≤ Fintype.card F ^ (m - 1) := by
          have := card_nonOrthNeigh_eq_add B S v; omega
        have hSw_le := card_nonOrthNeigh_le_of_subspaceEpsilon_eq_one hγ hevV (by omega)
          hBsymm hBnd heps hS hwS
        have hvw_li := linearIndependent_pair_of_self_eq_zero hBvw (Or.inl hvv)
        have hvw_det : B v w ^ 2 ≠ B v v * B w w := by
          rw [hvv, zero_mul]; exact pow_ne_zero 2 hBvw
        have hp := card_pairOrthSubset_le_two_mul_pow_sub_one hq hevV hn4 hBsymm hBnd hS
          hvw_li hvw_det
        have hdec := card_le_firstDecomp_of_ne_zero hBsymm hvS hwS hwv_ne.symm hBvw
        rw [hm_div] at hSw_le hp
        omega
      have hTw_nonempty : ∀ w ∈ nonSelfOrthSubset B S, (nonSelfOrthNeigh B S w).Nonempty := by
        intro w hwD
        obtain ⟨v, hvS, hw_Tv⟩ := hcov w hwD
        have hvD := hv_in_D hwD hvS hw_Tv
        obtain ⟨-, hwv_ne, hBwv, -⟩ := mem_nonSelfOrthNeigh_iff.mp hw_Tv
        exact ⟨v, mem_nonSelfOrthNeigh_iff.mpr ⟨hvS, hwv_ne.symm,
          fun h ↦ hBwv ((hBsymm.eq w v).trans h), (mem_nonSelfOrthSubset_iff.mp hvD).2⟩⟩
      let partner : V → V := fun w ↦
        if hw : w ∈ nonSelfOrthSubset B S then (hTw_nonempty w hw).choose else w
      have hpartner_mem : ∀ w ∈ nonSelfOrthSubset B S, partner w ∈ nonSelfOrthNeigh B S w := by
        intro w hwD
        dsimp only [partner]
        rw [dite_eq_left_of_eq_true (eq_true hwD)]
        exact (hTw_nonempty w hwD).choose_spec
      have hinv : ∀ w ∈ nonSelfOrthSubset B S,
          partner w ∈ nonSelfOrthSubset B S ∧ partner w ≠ w ∧ partner (partner w) = w := by
        intro w hwD
        obtain ⟨hpS, hpw_ne, hBpw, hp_ani⟩ := mem_nonSelfOrthNeigh_iff.mp (hpartner_mem w hwD)
        have hpD : partner w ∈ nonSelfOrthSubset B S :=
          mem_nonSelfOrthSubset_iff.mpr ⟨hpS, hp_ani⟩
        have hw_in_Tp : w ∈ nonSelfOrthNeigh B S (partner w) :=
          mem_nonSelfOrthNeigh_iff.mpr ⟨(mem_nonSelfOrthSubset_iff.mp hwD).1, hpw_ne.symm,
            fun h ↦ hBpw ((hBsymm.eq (partner w) w).trans h),
            (mem_nonSelfOrthSubset_iff.mp hwD).2⟩
        have heq_w : partner (partner w) = w :=
          Finset.card_le_one.mp (hTv1 (partner w) hpS) (partner (partner w))
            (hpartner_mem (partner w) hpD) w hw_in_Tp
        exact ⟨hpD, hpw_ne, heq_w⟩
      exact hnot_even_D (even_card_of_fixed_point_free_involution partner _
        (nonSelfOrthSubset B S) rfl hinv)

/-- Coordinate specialization of `card_le_of_even_subspaceEpsilon_eq_one` to $\mathbb{F}_q^n$:
for all odd prime powers $q = |F| \ge 3$ and all even $n \ge 0$, if $\gamma \in F$ is a non-square
and $\varepsilon(B) = 1$ for a non-degenerate symmetric bilinear form $B$ on $F^n$, then every
$(3, 2)$-orthogonal subset $S \subseteq F^n$ satisfies $|S| \le 2 q^{n/2} - 2$. -/
theorem card_le_of_even_epsilon_eq_one_all_odd {F : Type*} [Field F] [Fintype F] {γ : F}
    (hγ : ¬ IsSquare γ) {n : ℕ} (hev : Even n) {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) (heps : epsilon γ B = 1) {S : Finset (Fin n → F)}
    (hS : IsKLOrthogonal B 3 2 (S : Set (Fin n → F))) :
    S.card ≤ 2 * Fintype.card F ^ (n / 2) - 2 := by
  simpa [Module.finrank_fin_fun] using
    card_le_of_even_subspaceEpsilon_eq_one hγ
      (by simpa [Module.finrank_fin_fun] using hev) hBsymm hBnd (by simpa using heps) hS

/-- Extremal upper bound $\mathcal{S}_{3, 2}(B) \le 2 |F|^{\dim_F(V)/2} - 2$ on any
even-dimensional vector space $V$ over a finite field $F$ of odd cardinality when
$\varepsilon(B) = 1$. -/
theorem maxKLOrthogonalCard_three_two_even_subspaceEpsilon_one_le {F V : Type*} [Field F]
    [Fintype F] {γ : F} (hγ : ¬ IsSquare γ) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hev : Even (Module.finrank F V)) {B : BilinForm F V} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) (heps : subspaceEpsilon γ B = 1) :
    maxKLOrthogonalCard B 3 2 ≤ 2 * Fintype.card F ^ (Module.finrank F V / 2) - 2 := by
  have _ : Finite V := Module.finite_of_finite F
  rw [maxKLOrthogonalCard_le_iff (by omega)]
  exact fun _ hS ↦ card_le_of_even_subspaceEpsilon_eq_one hγ hev hBsymm hBnd heps hS

/-- Extremal upper bound $\mathcal{S}_{3, 2}(q, n, B) \le 2 q^{n/2} - 2$ on $F^n$ for all odd
prime powers $q = |F| \ge 3$ and all even $n \ge 0$ when $\varepsilon(B) = 1$. -/
theorem maxKLOrthogonalCard_three_two_even_epsilon_one_le {F : Type*} [Field F] [Fintype F]
    {γ : F} (hγ : ¬ IsSquare γ) {n : ℕ} (hev : Even n) {B : BilinForm F (Fin n → F)}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) (heps : epsilon γ B = 1) :
    maxKLOrthogonalCard B 3 2 ≤ 2 * Fintype.card F ^ (n / 2) - 2 := by
  rw [maxKLOrthogonalCard_le_iff (by omega)]
  exact fun _ hS ↦ card_le_of_even_epsilon_eq_one_all_odd hγ hev hBsymm hBnd heps hS

end MainEvenEpsilonOneTheorem

end Papers.arxiv_2101_09597

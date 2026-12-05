module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Dongre, Benjamin Drabkin, Josiah
   Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu, Tingting Tang, "Computing
   real powers of monomial ideals", arXiv:2101.10462, https://arxiv.org/abs/2101.10462. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10462.JumpingNumbers

/-!
# Rationality, Vertex Multiples, and Facet Submonoids of Jumping Numbers

This module formalizes Theorem 5.9 (1)–(5) and the two post-theorem remarks of
Dongre–Drabkin–Lim–Partida–Roy–Ruff–Seceleanu–Tang (`arXiv:2101.10462`), establishing under
standard Lean axioms that every jumping number is rational, every real power equals a real power
at a rational jumping number, jumping numbers are closed under natural-number scaling and arise
from normalized extreme points, and the set of jumping numbers decomposes as a finite union of
scaled submonoids inside facet numerical semigroups.

## Main declarations

- `isRational_of_isJumpingNumber`: every jumping number is rational (Theorem 5.9 (1)).
- `exists_rat_realPower_eq`, `exists_rat_jumpingNumber_realPower_eq`: every real power is realized
  by a rational exponent, and by a rational jumping number for proper nonzero monomial ideals
  (Theorem 5.9 (2)).
- `isJumpingNumber_natCast_mul`: natural-number multiples of jumping numbers are jumping numbers
  (Theorem 5.9 (3)).
- `isJumpingNumber_div_rowFinsetGcd_of_mem_extremePoints`,
  `exists_expToReal_eq_isJumpingNumber_of_mem_extremePoints`: normalized extreme points of
  `NP(I)` yield jumping numbers `n / gcd(v₁, ..., v_d)` (Theorem 5.9 (4)).
- `jumpingFacetSubmonoid`, `jumpingFacetSubmonoid_le_closure`,
  `jumpingNumbers_eq_iUnion_jumpingFacetSubmonoid`,
  `exists_jumpingFacetSubmonoid_presentation`: finite union of scaled submonoids of facet
  numerical semigroups (Theorem 5.9 (5)).
- `isJumpingNumber_single_var_pow`, `exists_isMonomialIdeal_isJumpingNumber_of_rat`,
  `range_realPower_eq_image_rat_jumpingNumbers`, `injOn_realPower_rat_jumpingNumbers`:
  post-theorem remarks characterizing all nonnegative rational jumping numbers and the distinct
  real-power image.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.10462`):
- Section 5 (`\label{s:jumping}`), Theorem 5.9 (`\label{thm:jumpingrational}`), items (1)–(5),
  and the two remarks immediately following Theorem 5.9 (`main.tex:1465-1471`).

## Formalization notes

In Theorem 5.9 (`\label{thm:jumpingrational}`), items (2), (4), and (5) require excluding the
degenerate ideals `⊥` and `⊤` (`⊥` and `⊤` have no jumping numbers, and `NP(⊤)` has vertex
`0` with `rowFinsetGcd = 0`; see `ErrataCounterexamples.thm_5_9_counterexamples_bot_top`). The
formalized theorems state `I ≠ ⊥ ∧ I ≠ ⊤` explicitly where required (items (1) and (3) hold for
all monomial ideals).
-/

public section

namespace Papers.arxiv_2101_10462

open MvPolynomial
open scoped Pointwise Matrix BigOperators

section Helpers

variable {d s : ℕ} {K : Type*} [CommRing K]

private lemma newtonPolyhedron_idealOfUpperSet_monomialUpperSet [Nontrivial K]
    (I : Ideal (MvPolynomial (Fin d) K)) :
    newtonPolyhedron (idealOfUpperSet K (monomialUpperSet I)) = newtonPolyhedron I := by
  rw [newtonPolyhedron_def, newtonPolyhedron_def, monomialUpperSet_idealOfUpperSet]

private lemma realPower_idealOfUpperSet_monomialUpperSet [Nontrivial K]
    (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    realPower (idealOfUpperSet K (monomialUpperSet I)) r = realPower I r := by
  rw [realPower_def, realPower_def, newtonPolyhedron_idealOfUpperSet_monomialUpperSet]

private lemma realPowerGt_idealOfUpperSet_monomialUpperSet [Nontrivial K]
    (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    realPowerGt (idealOfUpperSet K (monomialUpperSet I)) r = realPowerGt I r := by
  simp only [realPowerGt_def, realPower_idealOfUpperSet_monomialUpperSet]

private lemma isJumpingNumber_idealOfUpperSet_monomialUpperSet [Nontrivial K]
    (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    IsJumpingNumber (idealOfUpperSet K (monomialUpperSet I)) r ↔ IsJumpingNumber I r := by
  rw [isJumpingNumber_iff, isJumpingNumber_iff, realPower_idealOfUpperSet_monomialUpperSet,
    realPowerGt_idealOfUpperSet_monomialUpperSet]

end Helpers

/-! ### 1. Rationality and realization of real powers (Theorem 5.9 (1)–(3)) -/

section RationalityAndScaling

variable {d : ℕ} {K : Type*} [CommRing K]

/-- Every jumping number of an ideal in `K[x₁, ..., x_d]` is rational. -/
theorem isRational_of_isJumpingNumber {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    (hr : IsJumpingNumber I r) : ∃ q : ℚ, (q : ℝ) = r := by
  obtain ⟨hr_nonneg, hr_ne⟩ := isJumpingNumber_iff.mp hr
  rcases subsingleton_or_nontrivial K with _ | _
  · exact (hr_ne (Subsingleton.elim _ _)).elim
  · rcases hr_nonneg.eq_or_lt with rfl | hr_pos
    · exact ⟨0, by simp⟩
    · let I' : Ideal (MvPolynomial (Fin d) K) := idealOfUpperSet K (monomialUpperSet I)
      have hI' : IsMonomialIdeal I' := isMonomialIdeal_idealOfUpperSet_monomialUpperSet I
      have hr' : IsJumpingNumber I' r :=
        (isJumpingNumber_idealOfUpperSet_monomialUpperSet I r).mpr hr
      have hne_bot : I' ≠ ⊥ := by
        intro hbot
        have hmem : r ∈ jumpingNumbers I' := mem_jumpingNumbers_iff.mpr hr'
        rw [hbot, jumpingNumbers_bot] at hmem
        exact hmem
      obtain ⟨s, A, c, hpres, _, _, _⟩ := exists_irredundant_nonnegMatrixPresentation hI' hne_bot
      obtain ⟨i, hci, α, heq, _⟩ :=
        (isJumpingNumber_iff_exists_facet_eq_of_pos hpres hr_pos).mp hr'
      let m : ℕ := ∑ j : Fin d, A i j * α j
      have hmR : (m : ℝ) = r * (c i : ℝ) := by
        simpa [m, dotProduct] using heq
      have hciR : (c i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hci
      refine ⟨(m : ℚ) / (c i : ℚ), ?_⟩
      push_cast
      rw [hmR, mul_div_cancel_right₀ _ hciR]

/-- For a proper nonzero monomial ideal `I`, every nonnegative real power `realPower I r` equals
`realPower I q` for some rational jumping number `q` of `I`. -/
theorem exists_rat_jumpingNumber_realPower_eq [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) (hne_bot : I ≠ ⊥)
    (hne_top : I ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    ∃ q : ℚ, IsJumpingNumber I (q : ℝ) ∧ realPower I r = realPower I (q : ℝ) := by
  by_cases hr_jump : IsJumpingNumber I r
  · obtain ⟨q, hq⟩ := isRational_of_isJumpingNumber hr_jump
    exact ⟨q, hq ▸ hr_jump, hq ▸ rfl⟩
  · let S : Set ℝ := {u : ℝ | r < u ∧ IsJumpingNumber I u}
    have hS_ne : S.Nonempty := by
      obtain ⟨s, A, c, hpres, _, _, hmem⟩ :=
        exists_irredundant_nonnegMatrixPresentation hI hne_bot
      obtain ⟨i₀, hci₀⟩ := exists_pos_entry_of_isNonnegMatrixPresentation_of_ne_top hne_top hpres
      obtain ⟨α, _, hα_facet⟩ := hmem i₀
      obtain ⟨_, heq0, hle0⟩ := mem_newtonFacet_iff.mp hα_facet
      obtain ⟨n, hn⟩ := exists_nat_gt r
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
        rw [hn0, Nat.cast_zero] at hn
        linarith
      have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hjump_n : IsJumpingNumber I (n : ℝ) := by
        rw [isJumpingNumber_iff_exists_facet_eq_of_pos hpres hnR_pos]
        refine ⟨i₀, hci₀, n • α, ?_, fun j _ ↦ ?_⟩
        · rw [expToReal_nsmul, dotProduct_smul, smul_eq_mul, heq0]
        · rw [expToReal_nsmul, dotProduct_smul, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hle0 j) hnR_pos.le
      exact ⟨(n : ℝ), hn, hjump_n⟩
    have hS_bdd : BddBelow S := ⟨r, fun _ hu ↦ hu.1.le⟩
    let r' : ℝ := sInf S
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_Ioc_realPower_eq_realPowerGt I hr
    have hrp_eq : realPower I r = realPowerGt I r := by
      by_contra hne
      exact hr_jump (isJumpingNumber_iff.mpr ⟨hr, hne⟩)
    have hno_Ioo : ∀ u : ℝ, r < u → u < r + δ → ¬ IsJumpingNumber I u := by
      intro u hu_gt hu_lt hu_jump
      have hu_Ioc : u ∈ Set.Ioc r (r + δ) := ⟨hu_gt, hu_lt.le⟩
      have hδ_Ioc : r + δ ∈ Set.Ioc r (r + δ) := ⟨lt_add_of_pos_right r hδ_pos, le_rfl⟩
      have hle_gt : realPower I (r + δ) ≤ realPowerGt I u := realPower_le_realPowerGt hu_lt
      have heq_gt : realPower I u = realPowerGt I u := by
        refine le_antisymm ?_ (realPowerGt_le_realPower (hr.trans hu_gt.le))
        calc realPower I u = realPowerGt I r := hδ u hu_Ioc
          _ = realPower I (r + δ) := (hδ (r + δ) hδ_Ioc).symm
          _ ≤ realPowerGt I u := hle_gt
      exact (isJumpingNumber_iff.mp hu_jump).2 heq_gt
    have hr'_ge : r + δ ≤ r' := by
      refine le_csInf hS_ne fun u ⟨hu_gt, hu_jump⟩ ↦ ?_
      by_contra hlt
      push Not at hlt
      exact hno_Ioo u hu_gt hlt hu_jump
    have hr_lt_r' : r < r' := by linarith
    have hr'_nonneg : 0 ≤ r' := hr.trans hr_lt_r'.le
    have hr'_jump : IsJumpingNumber I r' := by
      by_contra hr'_not
      have hr'_nmem : r' ∉ S := fun hmem ↦ hr'_not hmem.2
      have hr'_gt : ∀ u ∈ S, r' < u := fun u hu ↦
        lt_of_le_of_ne (csInf_le hS_bdd hu) fun heq ↦ hr'_nmem (heq ▸ hu)
      obtain ⟨δ', hδ'_pos, hδ'⟩ := exists_pos_forall_Ioc_realPower_eq_realPowerGt I hr'_nonneg
      obtain ⟨u₁, hu₁_S, hu₁_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right r' hδ'_pos)
      have hu₁_gt : r' < u₁ := hr'_gt u₁ hu₁_S
      obtain ⟨u₂, hu₂_S, hu₂_lt⟩ := exists_lt_of_csInf_lt hS_ne hu₁_gt
      have hu₂_gt : r' < u₂ := hr'_gt u₂ hu₂_S
      have hu₁_Ioc : u₁ ∈ Set.Ioc r' (r' + δ') := ⟨hu₁_gt, hu₁_lt.le⟩
      have hu₂_Ioc : u₂ ∈ Set.Ioc r' (r' + δ') := ⟨hu₂_gt, (hu₂_lt.trans hu₁_lt).le⟩
      have heq_rp : realPower I u₂ = realPower I u₁ :=
        (hδ' u₂ hu₂_Ioc).trans (hδ' u₁ hu₁_Ioc).symm
      exact realPower_ne_of_isJumpingNumber_lt I hu₂_S.2 hu₂_lt heq_rp
    obtain ⟨q, hq⟩ := isRational_of_isJumpingNumber hr'_jump
    have hno_between : ∀ u : ℝ, r < u → u < r' → ¬ IsJumpingNumber I u := by
      intro u hu_gt hu_lt hu_jump
      exact hu_lt.not_ge (csInf_le hS_bdd ⟨hu_gt, hu_jump⟩)
    have hconst := realPower_eqOn_Ioc_of_no_jumpingNumbers I hr hr_lt_r' hno_between
    let s : ℝ := r + δ
    have hs_Ioc_r' : s ∈ Set.Ioc r r' := ⟨lt_add_of_pos_right r hδ_pos, hr'_ge⟩
    have hs_Ioc_δ : s ∈ Set.Ioc r (r + δ) := ⟨lt_add_of_pos_right r hδ_pos, le_rfl⟩
    have hr_eq_r' : realPower I r = realPower I r' :=
      hrp_eq.trans ((hδ s hs_Ioc_δ).symm.trans (hconst s hs_Ioc_r'))
    exact ⟨q, hq ▸ hr'_jump, hq ▸ hr_eq_r'⟩

/-- Every nonnegative real power of an ideal in `K[x₁, ..., x_d]` agrees with a nonnegative
rational power. -/
theorem exists_rat_realPower_eq (I : Ideal (MvPolynomial (Fin d) K)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ q : ℚ, 0 ≤ q ∧ realPower I r = realPower I (q : ℝ) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact ⟨0, le_rfl, Subsingleton.elim _ _⟩
  · let I' : Ideal (MvPolynomial (Fin d) K) := idealOfUpperSet K (monomialUpperSet I)
    have hI' : IsMonomialIdeal I' := isMonomialIdeal_idealOfUpperSet_monomialUpperSet I
    by_cases hbot : I' = ⊥
    · refine ⟨0, le_rfl, ?_⟩
      rw [← realPower_idealOfUpperSet_monomialUpperSet I r,
        ← realPower_idealOfUpperSet_monomialUpperSet I ((0 : ℚ) : ℝ)]
      change realPower I' r = realPower I' ((0 : ℚ) : ℝ)
      rw [hbot, realPower_bot, realPower_bot]
    · by_cases htop : I' = ⊤
      · refine ⟨0, le_rfl, ?_⟩
        rw [← realPower_idealOfUpperSet_monomialUpperSet I r,
          ← realPower_idealOfUpperSet_monomialUpperSet I ((0 : ℚ) : ℝ)]
        change realPower I' r = realPower I' ((0 : ℚ) : ℝ)
        rw [htop, realPower_top r, realPower_top ((0 : ℚ) : ℝ)]
      · obtain ⟨q, hq_jump, hq_eq⟩ := exists_rat_jumpingNumber_realPower_eq hI' hbot htop hr
        have hq_nonneg : 0 ≤ q := Rat.cast_nonneg.mp (isJumpingNumber_iff.mp hq_jump).1
        refine ⟨q, hq_nonneg, ?_⟩
        rw [← realPower_idealOfUpperSet_monomialUpperSet I r,
          ← realPower_idealOfUpperSet_monomialUpperSet I (q : ℝ)]
        exact hq_eq

/-- Any natural-number multiple of a jumping number is again a jumping number. -/
theorem isJumpingNumber_natCast_mul {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ}
    (hr : IsJumpingNumber I r) (n : ℕ) : IsJumpingNumber I ((n : ℝ) * r) := by
  obtain ⟨hr_nonneg, hr_ne⟩ := isJumpingNumber_iff.mp hr
  rcases subsingleton_or_nontrivial K with _ | _
  · exact (hr_ne (Subsingleton.elim _ _)).elim
  · let I' : Ideal (MvPolynomial (Fin d) K) := idealOfUpperSet K (monomialUpperSet I)
    have hI' : IsMonomialIdeal I' := isMonomialIdeal_idealOfUpperSet_monomialUpperSet I
    have hr' : IsJumpingNumber I' r :=
      (isJumpingNumber_idealOfUpperSet_monomialUpperSet I r).mpr hr
    have hne_bot : I' ≠ ⊥ := by
      intro hbot
      have hmem : r ∈ jumpingNumbers I' := mem_jumpingNumbers_iff.mpr hr'
      rw [hbot, jumpingNumbers_bot] at hmem
      exact hmem
    have hne_top : I' ≠ ⊤ := by
      intro htop
      have hmem : r ∈ jumpingNumbers I' := mem_jumpingNumbers_iff.mpr hr'
      rw [htop, jumpingNumbers_top] at hmem
      exact hmem
    rw [← isJumpingNumber_idealOfUpperSet_monomialUpperSet I ((n : ℝ) * r)]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simpa using zero_mem_jumpingNumbers hI' hne_bot hne_top
    · rcases hr_nonneg.eq_or_lt with rfl | hr_pos
      · simpa using zero_mem_jumpingNumbers hI' hne_bot hne_top
      · obtain ⟨s, A, c, hpres, _, _, _⟩ :=
          exists_irredundant_nonnegMatrixPresentation hI' hne_bot
        obtain ⟨i, hci, α, heq, hle⟩ :=
          (isJumpingNumber_iff_exists_facet_eq_of_pos hpres hr_pos).mp hr'
        have hnr_pos : 0 < (n : ℝ) * r := mul_pos (Nat.cast_pos.mpr hn_pos) hr_pos
        rw [isJumpingNumber_iff_exists_facet_eq_of_pos hpres hnr_pos]
        refine ⟨i, hci, n • α, ?_, fun j hj ↦ ?_⟩
        · rw [expToReal_nsmul, dotProduct_smul, smul_eq_mul, heq, mul_assoc]
        · rw [expToReal_nsmul, dotProduct_smul, smul_eq_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hle j hj) (Nat.cast_nonneg n)

end RationalityAndScaling

/-! ### 2. Jumping numbers from extreme points (Theorem 5.9 (4)) -/

section ExtremePoints

variable {d : ℕ} {K : Type*} [CommRing K]

/-- Every extreme point `expToReal α` of `NP(I)` (for a proper monomial ideal `I`) generates
jumping numbers `n / gcd(α₀, ..., α_{d-1})` for all `n : ℕ`. -/
theorem isJumpingNumber_div_rowFinsetGcd_of_mem_extremePoints [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) (hne_top : I ≠ ⊤)
    {α : Fin d →₀ ℕ} (hv : expToReal α ∈ Set.extremePoints ℝ (newtonPolyhedron I)) (n : ℕ) :
    IsJumpingNumber I ((n : ℝ) / (rowFinsetGcd (fun j ↦ α j) : ℝ)) := by
  have hne_bot : I ≠ ⊥ := (newtonPolyhedron_nonempty_iff hI).mp ⟨expToReal α, hv.1⟩
  let g : ℕ := rowFinsetGcd (fun j ↦ α j)
  have hg_pos : 0 < g := rowFinsetGcd_pos_of_mem_extremePoints_of_ne_top hne_top hv
  have hgR_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simpa using zero_mem_jumpingNumbers hI hne_bot hne_top
  · have hr_pos : 0 < (n : ℝ) / (g : ℝ) := div_pos (Nat.cast_pos.mpr hn_pos) hgR_pos
    obtain ⟨s, A, c, hpres, _, _, _⟩ := exists_irredundant_nonnegMatrixPresentation hI hne_bot
    obtain ⟨i, hci, hfacet⟩ := exists_facet_of_mem_extremePoints hne_top hpres hv
    obtain ⟨_, heq, hle⟩ := mem_newtonFacet_iff.mp hfacet
    let β : Fin d →₀ ℕ := α.mapRange (fun a ↦ n * (a / g)) (by simp)
    have hβ_eq : expToReal β = ((n : ℝ) / (g : ℝ)) • expToReal α := by
      ext j
      have hdvd : g ∣ α j := rowFinsetGcd_dvd (fun k ↦ α k) j
      have hmul : g * (α j / g) = α j := Nat.mul_div_cancel' hdvd
      have hdiv : ((α j / g : ℕ) : ℝ) = (α j : ℝ) / (g : ℝ) := by
        apply eq_div_of_mul_eq hgR_pos.ne'
        exact_mod_cast (mul_comm (α j / g) g).trans hmul
      simp only [expToReal_apply, β, Finsupp.mapRange_apply, Nat.cast_mul, hdiv, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [isJumpingNumber_iff_exists_facet_eq_of_pos hpres hr_pos]
    refine ⟨i, hci, β, ?_, fun j _ ↦ ?_⟩
    · rw [hβ_eq, dotProduct_smul, smul_eq_mul, heq]
    · rw [hβ_eq, dotProduct_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hle j) hr_pos.le

/-- Any vertex `v` of `NP(I)` (for a proper monomial ideal `I`) is an integer exponent vector
whose coordinatewise gcd yields jumping numbers `n / gcd(v₁, ..., v_d)` for all `n : ℕ`. -/
theorem exists_expToReal_eq_isJumpingNumber_of_mem_extremePoints [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) (hne_top : I ≠ ⊤)
    {v : Fin d → ℝ} (hv : v ∈ Set.extremePoints ℝ (newtonPolyhedron I)) (n : ℕ) :
    ∃ α : Fin d →₀ ℕ, expToReal α = v ∧ 0 < rowFinsetGcd (fun j ↦ α j) ∧
      IsJumpingNumber I ((n : ℝ) / (rowFinsetGcd (fun j ↦ α j) : ℝ)) := by
  obtain ⟨α, _, rfl⟩ := extremePoints_newtonPolyhedron_subset_minimalMonomialExponents hv
  exact ⟨α, rfl, rowFinsetGcd_pos_of_mem_extremePoints_of_ne_top hne_top hv,
    isJumpingNumber_div_rowFinsetGcd_of_mem_extremePoints hI hne_top hv n⟩

end ExtremePoints

/-! ### 3. Facet submonoid decomposition (Theorem 5.9 (5)) -/

section FacetSubmonoids

variable {d s : ℕ} {K : Type*} [CommRing K]

/-- The additive submonoid `S_i ⊆ ℕ` associated with the `i`-th facet of `(A, c)`, consisting of
values `m = ∑ j, A i j * x j` for `x : Fin d → ℕ` satisfying `m * c l ≤ c i * ∑ j, A l j * x j`
for all `l`. -/
def jumpingFacetSubmonoid (A : Matrix (Fin s) (Fin d) ℕ) (c : Fin s → ℕ) (i : Fin s) :
    AddSubmonoid ℕ where
  carrier := {m : ℕ | ∃ x : Fin d → ℕ,
    (∑ j : Fin d, A i j * x j = m) ∧ ∀ l : Fin s, m * c l ≤ c i * ∑ j : Fin d, A l j * x j}
  zero_mem' := ⟨fun _ ↦ 0, by simp, fun _ ↦ by simp⟩
  add_mem' := by
    rintro m₁ m₂ ⟨x₁, hx₁, hle₁⟩ ⟨x₂, hx₂, hle₂⟩
    refine ⟨fun j ↦ x₁ j + x₂ j, ?_, fun l ↦ ?_⟩
    · simp only [mul_add, Finset.sum_add_distrib, hx₁, hx₂]
    · simp only [add_mul, mul_add, Finset.sum_add_distrib]
      exact add_le_add (hle₁ l) (hle₂ l)

lemma jumpingFacetSubmonoid_def (A : Matrix (Fin s) (Fin d) ℕ) (c : Fin s → ℕ) (i : Fin s) :
    (jumpingFacetSubmonoid A c i : Set ℕ) =
      {m : ℕ | ∃ x : Fin d → ℕ,
        (∑ j : Fin d, A i j * x j = m) ∧
          ∀ l : Fin s, m * c l ≤ c i * ∑ j : Fin d, A l j * x j} := by
  rfl

@[simp]
lemma mem_jumpingFacetSubmonoid_iff {A : Matrix (Fin s) (Fin d) ℕ} {c : Fin s → ℕ} {i : Fin s}
    {m : ℕ} :
    m ∈ jumpingFacetSubmonoid A c i ↔
      ∃ x : Fin d → ℕ,
        (∑ j : Fin d, A i j * x j = m) ∧
          ∀ l : Fin s, m * c l ≤ c i * ∑ j : Fin d, A l j * x j := by
  rfl

/-- Every facet submonoid `jumpingFacetSubmonoid A c i` lies inside the additive submonoid of `ℕ`
generated by the entries of the `i`-th row of `A`. -/
theorem jumpingFacetSubmonoid_le_closure (A : Matrix (Fin s) (Fin d) ℕ) (c : Fin s → ℕ)
    (i : Fin s) :
    jumpingFacetSubmonoid A c i ≤ AddSubmonoid.closure (Set.range (A i)) := by
  rintro m hm
  obtain ⟨x, rfl, _⟩ := (mem_jumpingFacetSubmonoid_iff).mp hm
  refine sum_mem fun j _ ↦ ?_
  rw [mul_comm, ← smul_eq_mul]
  exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self j)) (x j)

/-- For any nonnegative matrix presentation `(A, c)` of a nonzero monomial ideal `I`, the set of
jumping numbers equals the finite union of scaled facet submonoids over `c i ≠ 0`. -/
theorem jumpingNumbers_eq_iUnion_jumpingFacetSubmonoid [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) (hne_bot : I ≠ ⊥)
    {A : Matrix (Fin s) (Fin d) ℕ} {c : Fin s → ℕ}
    (hpres : IsNonnegMatrixPresentation I A c) :
    jumpingNumbers I =
      ⋃ i : {i : Fin s // c i ≠ 0},
        (fun m : ℕ ↦ (m : ℝ) / (c i.1 : ℝ)) '' (jumpingFacetSubmonoid A c i.1 : Set ℕ) := by
  ext r
  rw [mem_jumpingNumbers_iff, Set.mem_iUnion]
  constructor
  · intro hr_jump
    obtain ⟨hr_nonneg, _⟩ := isJumpingNumber_iff.mp hr_jump
    obtain ⟨i, hci, α, heq, hle⟩ :=
      (isJumpingNumber_iff_exists_facet_eq hI hne_bot hpres hr_nonneg).mp hr_jump
    let x : Fin d → ℕ := fun j ↦ α j
    let m : ℕ := ∑ j : Fin d, A i j * x j
    have hmR : (m : ℝ) = r * (c i : ℝ) := by
      simpa [m, x, dotProduct] using heq
    have hciR : (0 : ℝ) < (c i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hci)
    refine ⟨⟨i, hci⟩, m, ?_, ?_⟩
    · refine (mem_jumpingFacetSubmonoid_iff).mpr ⟨x, rfl, fun l ↦ ?_⟩
      by_cases hli : l = i
      · subst hli; exact (mul_comm m (c l)).le
      · have hmul : (m : ℝ) * (c l : ℝ) ≤ (c i : ℝ) * ∑ j : Fin d, (A l j : ℝ) * (x j : ℝ) := by
          have h1 : r * (c l : ℝ) ≤ (fun k ↦ (A l k : ℝ)) ⬝ᵥ expToReal α := hle l hli
          have h2 := mul_le_mul_of_nonneg_left h1 hciR.le
          simpa [hmR, dotProduct, x, mul_comm, mul_left_comm, mul_assoc] using h2
        exact_mod_cast hmul
    · dsimp only
      rw [hmR, mul_div_cancel_right₀ _ hciR.ne']
  · rintro ⟨⟨i, hci⟩, m, hm_mem, rfl⟩
    have hr_nonneg : 0 ≤ (m : ℝ) / (c i : ℝ) := by positivity
    rw [isJumpingNumber_iff_exists_facet_eq hI hne_bot hpres hr_nonneg]
    obtain ⟨x, hx_eq, hx_le⟩ := (mem_jumpingFacetSubmonoid_iff).mp hm_mem
    let α : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm x
    have hα_apply : ∀ j : Fin d, α j = x j := fun j ↦
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply x) j
    have hciR : (0 : ℝ) < (c i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hci)
    refine ⟨i, hci, α, ?_, fun l _ ↦ ?_⟩
    · have hmR : (m : ℝ) = ∑ j : Fin d, (A i j : ℝ) * (α j : ℝ) := by
        exact_mod_cast (by simpa [hα_apply] using hx_eq.symm)
      rw [dotProduct]
      simp only [expToReal_apply]
      rw [← hmR, div_mul_cancel₀ _ hciR.ne']
    · have hle_nat : m * c l ≤ c i * ∑ j : Fin d, A l j * α j := by
        simpa [hα_apply] using hx_le l
      have hle_R : (m : ℝ) * (c l : ℝ) ≤ (c i : ℝ) * ∑ j : Fin d, (A l j : ℝ) * (α j : ℝ) := by
        exact_mod_cast hle_nat
      rw [dotProduct]
      simp only [expToReal_apply]
      rw [div_mul_eq_mul_div, div_le_iff₀ hciR]
      linarith

/-- Every nonzero monomial ideal admits an irredundant nonnegative presentation `(A, c)` with all
`c i > 0` such that each row generates a numerical semigroup containing `jumpingFacetSubmonoid`,
and `jumpingNumbers I` is the finite union of the scaled facet submonoids. -/
theorem exists_jumpingFacetSubmonoid_presentation [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) (hne_bot : I ≠ ⊥) :
    ∃ (s : ℕ) (A : Matrix (Fin s) (Fin d) ℕ) (c : Fin s → ℕ),
      IsNonnegMatrixPresentation I A c ∧
      (∀ i, 0 < c i) ∧
      (∀ i, jumpingFacetSubmonoid A c i ≤ AddSubmonoid.closure (Set.range (A i))) ∧
      (∀ i, (AddSubmonoid.closure (Set.range (A i))).IsNumericalSemigroup) ∧
      jumpingNumbers I =
        ⋃ i : Fin s,
          (fun m : ℕ ↦ (m : ℝ) / (c i : ℝ)) '' (jumpingFacetSubmonoid A c i : Set ℕ) := by
  obtain ⟨s, A, c, hpres, hc_pos, hprim, hmem⟩ :=
    exists_irredundant_nonnegMatrixPresentation hI hne_bot
  refine ⟨s, A, c, hpres, hc_pos, fun i ↦ jumpingFacetSubmonoid_le_closure A c i, fun i ↦ ?_, ?_⟩
  · obtain ⟨α, _, hα⟩ := hmem i
    exact isNumericalSemigroup_closure_row_of_exists_mem_newtonFacet (hprim i) ⟨α, hα⟩
  · rw [jumpingNumbers_eq_iUnion_jumpingFacetSubmonoid hI hne_bot hpres]
    ext r
    simp only [Set.mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨i, _, hr⟩ ↦ ⟨i, hr⟩, fun ⟨i, hr⟩ ↦ ⟨i, (hc_pos i).ne', hr⟩⟩

end FacetSubmonoids

/-! ### 4. Post-theorem remarks (`main.tex:1465-1471`) -/

section PostTheoremRemarks

variable {d : ℕ} {K : Type*} [CommRing K]

/-- Every nonnegative rational `p / q` (`q ≠ 0`) is a jumping number of the principal monomial
ideal `(x₁^q)` when `0 < d`. -/
theorem isJumpingNumber_single_var_pow [Nontrivial K] (hd : 0 < d) (p : ℕ) {q : ℕ}
    (hq : q ≠ 0) :
    IsJumpingNumber (Ideal.span {monomial (Finsupp.single ⟨0, hd⟩ q) (1 : K)})
      ((p : ℝ) / (q : ℝ)) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let γ : Fin d →₀ ℕ := Finsupp.single i₀ q
  let I : Ideal (MvPolynomial (Fin d) K) := Ideal.span {monomial γ (1 : K)}
  change IsJumpingNumber I ((p : ℝ) / (q : ℝ))
  let U : UpperSet (Fin d →₀ ℕ) := ⟨{α : Fin d →₀ ℕ | γ ≤ α}, fun _ _ h hα ↦ hα.trans h⟩
  have hU_mem : ∀ α : Fin d →₀ ℕ, α ∈ (U : Set (Fin d →₀ ℕ)) ↔ γ ≤ α := fun _ ↦ Iff.rfl
  have hI_eq_upper : I = idealOfUpperSet K U := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, idealOfUpperSet_def]
      exact Ideal.subset_span ⟨γ, (hU_mem γ).mpr le_rfl, rfl⟩
    · rw [idealOfUpperSet_def, Ideal.span_le]
      rintro _ ⟨α, hα, rfl⟩
      exact monomial_one_mem_of_le ((hU_mem α).mp hα) (Ideal.subset_span (Set.mem_singleton _))
  have hI : IsMonomialIdeal I := by
    rw [hI_eq_upper]
    exact isMonomialIdeal_idealOfUpperSet K _
  have hupper : monomialUpperSet I = U := by
    rw [hI_eq_upper, monomialUpperSet_idealOfUpperSet]
  have hne_bot : I ≠ ⊥ := by
    intro hbot
    have hmem : γ ∈ monomialUpperSet I := by rw [hupper]; exact (hU_mem γ).mpr le_rfl
    rw [hbot, monomialUpperSet_bot] at hmem
    exact hmem
  let A : Matrix (Fin 1) (Fin d) ℕ := Matrix.of fun _ j ↦ if j = i₀ then 1 else 0
  let c : Fin 1 → ℕ := fun _ ↦ q
  have hdot_apply : ∀ (i : Fin 1) (x : Fin d → ℝ),
      (fun j ↦ (A i j : ℝ)) ⬝ᵥ x = x i₀ := fun _ x ↦ by
    simp [A, dotProduct]
  have hpres : IsNonnegMatrixPresentation I A c := by
    rw [isNonnegMatrixPresentation_iff]
    refine Set.Subset.antisymm ?_ ?_
    · rw [newtonPolyhedron_def]
      refine convexHull_min ?_ ?_
      · rintro _ ⟨α, hα, rfl⟩
        refine ⟨mem_nonnegOrthant_iff.mpr (expToReal_nonneg α), fun i ↦ ?_⟩
        rw [hdot_apply]
        have hle_γ : γ ≤ α := (hU_mem α).mp (hupper ▸ hα)
        have hle_i₀ : q ≤ α i₀ := by simpa [γ] using hle_γ i₀
        have hc_eq : (c i : ℝ) = (q : ℝ) := rfl
        rw [hc_eq, expToReal_apply]
        exact_mod_cast hle_i₀
      · intro x hx y hy a b ha hb hab
        refine ⟨convex_nonnegOrthant d hx.1 hy.1 ha hb hab, fun i ↦ ?_⟩
        rw [hdot_apply]
        have hxi : (c i : ℝ) ≤ x i₀ := by simpa [hdot_apply] using hx.2 i
        have hyi : (c i : ℝ) ≤ y i₀ := by simpa [hdot_apply] using hy.2 i
        calc (c i : ℝ) = a * (c i : ℝ) + b * (c i : ℝ) := by
              rw [← add_mul, hab, one_mul]
          _ ≤ a * x i₀ + b * y i₀ :=
              add_le_add (mul_le_mul_of_nonneg_left hxi ha) (mul_le_mul_of_nonneg_left hyi hb)
    · rintro x ⟨hx_orth, hAx⟩
      have hγ_mem : expToReal γ ∈ newtonPolyhedron I :=
        expToReal_mem_newtonPolyhedron (hupper ▸ (hU_mem γ).mpr le_rfl)
      refine newtonPolyhedron_upward_closed hγ_mem fun j ↦ ?_
      by_cases hj : j = i₀
      · subst hj
        have h0 := hAx 0
        rw [hdot_apply] at h0
        simpa [γ, c] using h0
      · simpa [γ, hj] using mem_nonnegOrthant_iff.mp hx_orth j
  have hr_nonneg : 0 ≤ (p : ℝ) / (q : ℝ) := by positivity
  rw [isJumpingNumber_iff_exists_facet_eq hI hne_bot hpres hr_nonneg]
  refine ⟨0, hq, Finsupp.single i₀ p, ?_, fun l hl ↦ (hl (Fin.eq_zero l)).elim⟩
  rw [hdot_apply]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  simp [c, div_mul_cancel₀ _ hqR]

/-- Every nonnegative rational number is a jumping number for some monomial ideal when `0 < d`. -/
theorem exists_isMonomialIdeal_isJumpingNumber_of_rat [Nontrivial K] (hd : 0 < d) {q : ℚ}
    (hq : 0 ≤ q) :
    ∃ I : Ideal (MvPolynomial (Fin d) K), IsMonomialIdeal I ∧ IsJumpingNumber I (q : ℝ) := by
  let p : ℕ := q.num.toNat
  have hp_int : (p : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have hq_cast : (q : ℝ) = (p : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, ← hp_int]
    simp
  let I : Ideal (MvPolynomial (Fin d) K) :=
    Ideal.span {monomial (Finsupp.single ⟨0, hd⟩ q.den) (1 : K)}
  refine ⟨I, ?_, ?_⟩
  · have hS : ({monomial (Finsupp.single ⟨0, hd⟩ q.den) (1 : K)} :
        Set (MvPolynomial (Fin d) K)) =
        (fun α : Fin d →₀ ℕ ↦ monomial α (1 : K)) '' {Finsupp.single ⟨0, hd⟩ q.den} := by
      simp
    change IsMonomialIdeal (Ideal.span _)
    rw [hS]
    exact isMonomialIdeal_span_monomial_image _
  · rw [hq_cast]
    exact isJumpingNumber_single_var_pow hd p q.den_nz

/-- For a proper nonzero monomial ideal `I`, the set of all nonnegative real powers of `I`
coincides with the image of `{q : ℚ | IsJumpingNumber I q}` under `q ↦ realPower I q`. -/
theorem range_realPower_eq_image_rat_jumpingNumbers [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) (hne_bot : I ≠ ⊥)
    (hne_top : I ≠ ⊤) :
    {J : Ideal (MvPolynomial (Fin d) K) | ∃ r : ℝ, 0 ≤ r ∧ realPower I r = J} =
      (fun q : ℚ ↦ realPower I (q : ℝ)) '' {q : ℚ | IsJumpingNumber I (q : ℝ)} := by
  ext J
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨q, hq_jump, hq_eq⟩ := exists_rat_jumpingNumber_realPower_eq hI hne_bot hne_top hr
    exact ⟨q, hq_jump, hq_eq.symm⟩
  · rintro ⟨q, hq_jump, rfl⟩
    exact ⟨(q : ℝ), (isJumpingNumber_iff.mp hq_jump).1, rfl⟩

/-- The real-power map is injective on rational jumping numbers of `I`. -/
theorem injOn_realPower_rat_jumpingNumbers (I : Ideal (MvPolynomial (Fin d) K)) :
    Set.InjOn (fun q : ℚ ↦ realPower I (q : ℝ)) {q : ℚ | IsJumpingNumber I (q : ℝ)} := by
  intro q₁ hq₁ q₂ hq₂ heq
  rcases lt_trichotomy q₁ q₂ with hlt | rfl | hlt
  · exact (realPower_ne_of_isJumpingNumber_lt I hq₁ (Rat.cast_lt.mpr hlt) heq).elim
  · rfl
  · exact (realPower_ne_of_isJumpingNumber_lt I hq₂ (Rat.cast_lt.mpr hlt) heq.symm).elim

end PostTheoremRemarks

end Papers.arxiv_2101_10462

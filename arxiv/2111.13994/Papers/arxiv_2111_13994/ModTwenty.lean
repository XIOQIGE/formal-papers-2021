module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, "Bressoud's identities
   for even moduli. New companions and related positivity results", arXiv:2111.13994,
   https://arxiv.org/abs/2111.13994, DOI: https://doi.org/10.1016/j.disc.2022.113104. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.BressoudLimits
public import Papers.arxiv_2111_13994.AnalyticTransforms
public import Papers.arxiv_2111_13994.VariantPolynomials

/-!
# Ten Rogers–Ramanujan–Bressoud Type Identities Modulo $20$

This module formalizes Section 4 (`lines 541–602`, equations `\eqref{3.1}`–`\eqref{3.10}`) of
Alexander Berkovich, *Bressoud's identities for even moduli. New companions and related positivity
results*, `arXiv:2111.13994` (`main.tex`) under standard Lean
axioms.

Combining the Section 3 polynomial evaluations (`\eqref{2.3}`, `\eqref{2.5}`, `\eqref{2.7}`,
`\eqref{2.13}`, `\eqref{2.14}`, `\eqref{2.18}`, `\eqref{2.19}`, `\eqref{2.21}`, and `Theorem 3.1`
`\eqref{2.23}`) with the analytic $W$- and $O$-transformation limits (`\eqref{2.i63i}` and
`\eqref{2.i65i}`) and the square-base Jacobi triple product (`\eqref{1.14JTP}`), we establish
summability and infinite-product evaluations for all ten double-sum $q$-series identities modulo
$20$ over any complete normed field `𝕜` with $\lVert q \rVert < 1$:

## Main declarations

- **Odd-index $W$-transformation identities (`\eqref{3.1}`–`\eqref{3.3}`)**:
  - `Papers.arxiv_2111_13994.summable_mod_twenty_3_1`,
    `Papers.arxiv_2111_13994.mod_twenty_3_1`: modulus-$20$ residue $\pm 1$ identity `\eqref{3.1}`.
  - `Papers.arxiv_2111_13994.summable_mod_twenty_3_2`,
    `Papers.arxiv_2111_13994.mod_twenty_3_2`: modulus-$20$ residue $\pm 2$ identity `\eqref{3.2}`.
  - `Papers.arxiv_2111_13994.summable_mod_twenty_3_3_first`,
    `Papers.arxiv_2111_13994.summable_mod_twenty_3_3_second`,
    `Papers.arxiv_2111_13994.mod_twenty_3_3`: modulus-$20$ residue $\pm 3$ two-sum identity
    `\eqref{3.3}`.
- **Even-index $O$-transformation identities (`\eqref{3.4}`–`\eqref{3.7}`)**:
  - `Papers.arxiv_2111_13994.summable_mod_twenty_3_4`,
    `Papers.arxiv_2111_13994.mod_twenty_3_4`: modulus-$20$ residue $\pm 4$ identity `\eqref{3.4}`.
  - `Papers.arxiv_2111_13994.summable_mod_twenty_3_5`,
    `Papers.arxiv_2111_13994.mod_twenty_3_5`: modulus-$20$ residue $\pm 5$ identity `\eqref{3.5}`.
  - `Papers.arxiv_2111_13994.summable_mod_twenty_3_6`,
    `Papers.arxiv_2111_13994.mod_twenty_3_6`: modulus-$20$ residue $\pm 6$ identity `\eqref{3.6}`.
  - `Papers.arxiv_2111_13994.summable_mod_twenty_3_7_first`,
    `Papers.arxiv_2111_13994.summable_mod_twenty_3_7_second`,
    `Papers.arxiv_2111_13994.mod_twenty_3_7`: modulus-$20$ residue $\pm 7$ two-sum identity
    `\eqref{3.7}`.
- **Even-index $W$-transformation identities (`\eqref{3.8}`–`\eqref{3.10}`) and real witness**:
  - `Papers.arxiv_2111_13994.summable_mod_twenty_3_8`,
    `Papers.arxiv_2111_13994.mod_twenty_3_8`: modulus-$20$ residue $\pm 8$ identity `\eqref{3.8}`.
  - `Papers.arxiv_2111_13994.summable_mod_twenty_3_9`,
    `Papers.arxiv_2111_13994.mod_twenty_3_9`: modulus-$20$ residue $\pm 9$ identity `\eqref{3.9}`.
  - `Papers.arxiv_2111_13994.summable_mod_twenty_3_10`,
    `Papers.arxiv_2111_13994.mod_twenty_3_10`: modulus-$20$ residue $10$ identity `\eqref{3.10}`.
  - `Papers.arxiv_2111_13994.mod_twenty_real_pos_witness`: joint strict-positivity witness on
    $(0, 1) \subset \mathbb{R}$.

## Source correspondence

Coverage of `main.tex` (`arXiv:2111.13994`) Section 4:
- `\eqref{3.1}` (`lines 547–551`): `Papers.arxiv_2111_13994.summable_mod_twenty_3_1`,
  `Papers.arxiv_2111_13994.mod_twenty_3_1`.
- `\eqref{3.2}` (`lines 552–556`): `Papers.arxiv_2111_13994.summable_mod_twenty_3_2`,
  `Papers.arxiv_2111_13994.mod_twenty_3_2`.
- `\eqref{3.3}` (`lines 557–563`): `Papers.arxiv_2111_13994.summable_mod_twenty_3_3_first`,
  `Papers.arxiv_2111_13994.summable_mod_twenty_3_3_second`,
  `Papers.arxiv_2111_13994.mod_twenty_3_3`.
- `\eqref{3.4}` (`lines 564–568`): `Papers.arxiv_2111_13994.summable_mod_twenty_3_4`,
  `Papers.arxiv_2111_13994.mod_twenty_3_4`.
- `\eqref{3.5}` (`lines 569–573`): `Papers.arxiv_2111_13994.summable_mod_twenty_3_5`,
  `Papers.arxiv_2111_13994.mod_twenty_3_5`.
- `\eqref{3.6}` (`lines 574–578`): `Papers.arxiv_2111_13994.summable_mod_twenty_3_6`,
  `Papers.arxiv_2111_13994.mod_twenty_3_6`.
- `\eqref{3.7}` (`lines 579–584`): `Papers.arxiv_2111_13994.summable_mod_twenty_3_7_first`,
  `Papers.arxiv_2111_13994.summable_mod_twenty_3_7_second`,
  `Papers.arxiv_2111_13994.mod_twenty_3_7`.
- `\eqref{3.8}` (`lines 585–590`): `Papers.arxiv_2111_13994.summable_mod_twenty_3_8`,
  `Papers.arxiv_2111_13994.mod_twenty_3_8`.
- `\eqref{3.9}` (`lines 591–595`): `Papers.arxiv_2111_13994.summable_mod_twenty_3_9`,
  `Papers.arxiv_2111_13994.mod_twenty_3_9`.
- `\eqref{3.10}` (`lines 596–601`): `Papers.arxiv_2111_13994.summable_mod_twenty_3_10`,
  `Papers.arxiv_2111_13994.mod_twenty_3_10`.

## Formalization Notes

None (in `\eqref{3.8}`, the finite $q$-Pochhammer factor $(-1 / q; q^2)_k$ implicitly requires
$q \ne 0$; in `\eqref{3.3}`, `\eqref{3.7}`, and `\eqref{3.9}`, division by $2$ requires
characteristic zero, recorded via `[CharZero 𝕜]`).
-/

public section

namespace Papers.arxiv_2111_13994

open QAnalogue QSeries

section ModTwentyHelpers

private lemma quad_two_nonneg {c : ℤ} (hc1 : -2 ≤ c) (hc2 : c ≤ 2) (j : ℤ) :
    0 ≤ 2 * j * j + c * j := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · rcases lt_or_gt_of_ne hj with hj_neg | hj_pos
    · have : (-j) * (-2 * j - c) = 2 * j * j + c * j := by ring
      have : 1 ≤ -j := by omega
      nlinarith
    · have : j * (2 * j + c) = 2 * j * j + c * j := by ring
      have : 1 ≤ j := by omega
      nlinarith

private lemma quad_ten_nonneg {B : ℤ} (hB : -10 < B ∧ B < 10) (j : ℤ) :
    0 ≤ 10 * j * j + B * j := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · rcases lt_or_gt_of_ne hj with hj_neg | hj_pos
    · have : (-j) * (-10 * j - B) = 10 * j * j + B * j := by ring
      have : 1 ≤ -j := by omega
      nlinarith
    · have : j * (10 * j + B) = 10 * j * j + B * j := by ring
      have : 1 ≤ j := by omega
      nlinarith

private lemma one_sub_pow_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) {n : ℕ}
    (hn : 1 ≤ n) : 1 - q ^ n ≠ 0 := by
  intro h
  have hqn : q ^ n = 1 := sub_eq_zero.mp h |>.symm
  have hnorm : ‖q ^ n‖ < 1 := by
    rw [norm_pow]
    exact (pow_le_pow_of_le_one (norm_nonneg q) hq.le hn).trans_lt (by simpa using hq)
  rw [hqn, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma one_add_pow_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) {n : ℕ}
    (hn : 1 ≤ n) : 1 + q ^ n ≠ 0 := by
  intro h
  have hqn : q ^ n = -1 := eq_neg_of_add_eq_zero_right h
  have hnorm : ‖q ^ n‖ < 1 := by
    rw [norm_pow]
    exact (pow_le_pow_of_le_one (norm_nonneg q) hq.le hn).trans_lt (by simpa using hq)
  rw [hqn, norm_neg, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma norm_inv_one_add_pow_le {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖(1 + q ^ (k + 1))⁻¹‖ ≤ (1 - ‖q‖)⁻¹ := by
  have hqk : ‖q ^ (k + 1)‖ ≤ ‖q‖ := by
    rw [norm_pow]
    exact (pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.succ_pos k)).trans_eq (pow_one _)
  have h1 : 1 - ‖q‖ ≤ ‖1 + q ^ (k + 1)‖ := by
    have htri : ‖(1 : 𝕜)‖ ≤ ‖1 + q ^ (k + 1)‖ + ‖q ^ (k + 1)‖ := by
      simpa using norm_sub_le (1 + q ^ (k + 1)) (q ^ (k + 1))
    rw [norm_one] at htri
    linarith
  rw [norm_inv]
  exact inv_anti₀ (sub_pos.mpr hq) h1

private lemma qPochhammer_two_mul_succ_eq {𝕜 : Type*} [CommRing 𝕜] (q : 𝕜) (k : ℕ) :
    TauCeti.qPochhammer q q (2 * (k + 1)) =
      TauCeti.qPochhammer q q (2 * k + 1) * (1 - q ^ (k + 1)) * (1 + q ^ (k + 1)) := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, TauCeti.qPochhammer_succ,
    show q * q ^ (2 * k + 1) = q ^ (k + 1) * q ^ (k + 1) by
      rw [← pow_succ', ← pow_add, show (k + 1) + (k + 1) = 2 * k + 2 by omega]]
  ring

private lemma qPochhammer_two_mul_add_one_eq {𝕜 : Type*} [CommRing 𝕜] (q : 𝕜) (k : ℕ) :
    TauCeti.qPochhammer q q (2 * k + 1) =
      TauCeti.qPochhammer q q (2 * k) * (1 - q ^ (2 * k + 1)) := by
  rw [TauCeti.qPochhammer_succ, pow_succ']

private lemma qPochhammer_zero_self {𝕜 : Type*} [CommRing 𝕜] (n : ℕ) :
    TauCeti.qPochhammer (0 : 𝕜) 0 n = 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [TauCeti.qPochhammer_succ, ih]; simp

private lemma exists_norm_qPochhammer_sq_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ‖TauCeti.qPochhammer a (q ^ 2) k‖ ≤ M := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hlim := (TauCeti.tendsto_qPochhammer hq2 a).norm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds _ one_pos))
  let M0 : ℝ := ‖TauCeti.qPochhammerInf a (q ^ 2)‖ + 1
  let M : ℝ := max M0 (Finset.sup' (Finset.range (N + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun k ↦ ‖TauCeti.qPochhammer a (q ^ 2) k‖)
  refine ⟨M, lt_of_lt_of_le (by positivity : (0 : ℝ) < M0) (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : k < N + 1
  · exact le_trans (Finset.le_sup' (fun n ↦ ‖TauCeti.qPochhammer a (q ^ 2) n‖)
      (Finset.mem_range.mpr hk)) (le_max_right _ _)
  · have hball := hN k (by omega)
    rw [Real.dist_eq] at hball
    exact le_trans (by linarith [(abs_lt.mp hball).2] : ‖TauCeti.qPochhammer a (q ^ 2) k‖ ≤ M0)
      (le_max_left _ _)

private lemma summable_double_qSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (e : ℕ → ℕ → ℕ)
    (he : ∀ m k, m + k ≤ e m k) (s : ℕ → ℕ) (g : ℕ → 𝕜) {M : ℝ} (hg : ∀ k, ‖g k‖ ≤ M) :
    Summable fun p : ℕ × ℕ ↦
      q ^ e p.1 p.2 / (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (s p.2)) * g p.2 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_inv_qPochhammer_le hq
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    ((summable_pow_mul (norm_nonneg q) hq).mul_left (C * C * M))
  rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_pow, norm_mul]
  have hqp : ‖q‖ ^ e p.1 p.2 ≤ ‖q‖ ^ (p.1 + p.2) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (he p.1 p.2)
  calc
    ‖q‖ ^ e p.1 p.2 * (‖(TauCeti.qPochhammer q q p.1)⁻¹‖ *
        ‖(TauCeti.qPochhammer q q (s p.2))⁻¹‖) * ‖g p.2‖
      ≤ ‖q‖ ^ (p.1 + p.2) * (C * C) * M := by
          gcongr
          · exact hC p.1
          · exact hC (s p.2)
          · exact hg p.2
    _ = (C * C * M) * ‖q‖ ^ (p.1 + p.2) := by ring

private lemma theta_mod20_term_eq {𝕜 : Type*} [Field 𝕜] (q : 𝕜) {B : ℤ}
    (hB : -10 < B ∧ B < 10) (j : ℤ) :
    (-1 : 𝕜) ^ j.natAbs * q ^ (10 * j * j + B * j).natAbs =
      (-1 : 𝕜) ^ j * q ^ ((10 : ℤ) * j ^ 2 + B * j) := by
  have hnn := quad_ten_nonneg hB j
  have hcast : (((10 * j * j + B * j).natAbs : ℕ) : ℤ) = (10 : ℤ) * j ^ 2 + B * j := by
    rw [Int.natAbs_of_nonneg hnn]; ring
  rw [QSeries.neg_one_pow_natAbs_eq_zpow, ← zpow_natCast q, hcast]

private lemma inv_qPochhammerInf_mul_tsum_theta_mod20 {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) {B : ℤ} (hB : -10 < B ∧ B < 10) :
    (TauCeti.qPochhammerInf q q)⁻¹ *
        (∑' j : ℤ, (-1 : 𝕜) ^ j.natAbs * q ^ (10 * j * j + B * j).natAbs) =
      (TauCeti.qPochhammerInf (q ^ 20) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ (10 - B).toNat) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ (10 + B).toNat) (q ^ 20)) /
        TauCeti.qPochhammerInf q q := by
  simp_rw [theta_mod20_term_eq q hB]
  have hts := tsum_neg_one_pow_pow_quad_eq_qPochhammerInf (q := q) hq (by decide : 0 < 10) B hB
  simp only [Nat.cast_ofNat] at hts
  rw [hts, show 2 * 10 = 20 by decide, inv_mul_eq_div]

/-! ### Parity-supported reindexing and the three master transformation lemmas -/

private def evenCoeff {𝕜 : Type*} [Zero 𝕜] (β : ℤ → 𝕜) (r : ℤ) : 𝕜 :=
  if r % 2 = 0 then β (r / 2) else 0

private def oddCoeff {𝕜 : Type*} [Zero 𝕜] (β : ℤ → 𝕜) (r : ℤ) : 𝕜 :=
  if r % 2 = 0 then 0 else β ((r - 1) / 2)

private lemma mul_two_injective : Function.Injective (fun j : ℤ ↦ 2 * j) :=
  fun _ _ h ↦ by dsimp at h; omega

private lemma mul_two_add_one_injective : Function.Injective (fun j : ℤ ↦ 2 * j + 1) :=
  fun _ _ h ↦ by dsimp at h; omega

private lemma evenCoeff_two_mul {𝕜 : Type*} [Zero 𝕜] (β : ℤ → 𝕜) (j : ℤ) :
    evenCoeff β (2 * j) = β j := by
  dsimp [evenCoeff]
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))), show 2 * j / 2 = j by omega]

private lemma oddCoeff_two_mul_add_one {𝕜 : Type*} [Zero 𝕜] (β : ℤ → 𝕜) (j : ℤ) :
    oddCoeff β (2 * j + 1) = β j := by
  dsimp [oddCoeff]
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), show (2 * j + 1 - 1) / 2 = j by omega]

private lemma evenCoeff_eq_zero_of_notMem_range {𝕜 : Type*} [Zero 𝕜] (β : ℤ → 𝕜) {r : ℤ}
    (hr : r ∉ Set.range (fun j : ℤ ↦ 2 * j)) : evenCoeff β r = 0 := by
  dsimp [evenCoeff]
  refine ite_eq_right_iff.mpr fun hmod ↦ False.elim (hr ⟨r / 2, by dsimp; omega⟩)

private lemma oddCoeff_eq_zero_of_notMem_range {𝕜 : Type*} [Zero 𝕜] (β : ℤ → 𝕜) {r : ℤ}
    (hr : r ∉ Set.range (fun j : ℤ ↦ 2 * j + 1)) : oddCoeff β r = 0 := by
  dsimp [oddCoeff]
  refine ite_eq_left_iff.mpr fun hmod ↦ False.elim (hr ⟨(r - 1) / 2, by dsimp; omega⟩)

private lemma finsum_comp_inj_of_zero {α β M : Type*} [AddCommMonoid M] {f : α → β}
    (hf : Function.Injective f) (g : β → M) (hg : ∀ b ∉ Set.range f, g b = 0) :
    (∑ᶠ a : α, g (f a)) = ∑ᶠ b : β, g b := by
  classical
  have hg_supp : Function.support g ⊆ Set.range f := fun b hb ↦ by
    by_contra hnot
    exact hb (hg b hnot)
  have hf_pre : (Function.support (g ∘ f)).Finite ↔ (Function.support g).Finite := by
    constructor
    · intro hfin
      have himg : Function.support g = f '' Function.support (g ∘ f) := by
        ext b
        simp only [Function.mem_support, Set.mem_image, Function.comp_def]
        constructor
        · intro hb
          obtain ⟨a, rfl⟩ := hg_supp hb
          exact ⟨a, hb, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          exact ha
      rw [himg]
      exact hfin.image f
    · intro hfin
      exact hfin.preimage hf.injOn
  by_cases hfin : (Function.support g).Finite
  · have hfin' : (Function.support (fun a ↦ g (f a))).Finite := hf_pre.mpr hfin
    rw [finsum_eq_sum (f := fun a ↦ g (f a)) hfin', finsum_eq_sum (f := g) hfin]
    refine (Finset.sum_image (f := g) (fun x _ y _ h ↦ hf h)).symm.trans ?_
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext b
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, Function.mem_support]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hb; obtain ⟨a, rfl⟩ := hg_supp hb; exact ⟨a, hb, rfl⟩
  · have hinf' : ¬ (Function.support (fun a ↦ g (f a))).Finite := fun h ↦ hfin (hf_pre.mp h)
    rw [finsum_of_infinite_support hinf', finsum_of_infinite_support hfin]

private lemma finsum_evenCoeff_mul {𝕜 : Type*} [Ring 𝕜] (β w : ℤ → 𝕜) :
    (∑ᶠ r : ℤ, evenCoeff β r * w r) = ∑ᶠ j : ℤ, β j * w (2 * j) := by
  rw [← finsum_comp_inj_of_zero mul_two_injective (fun r ↦ evenCoeff β r * w r) fun r hr ↦ by
    rw [evenCoeff_eq_zero_of_notMem_range β hr, zero_mul]]
  exact finsum_congr fun j ↦ by rw [evenCoeff_two_mul]

private lemma finsum_oddCoeff_mul {𝕜 : Type*} [Ring 𝕜] (β w : ℤ → 𝕜) :
    (∑ᶠ r : ℤ, oddCoeff β r * w r) = ∑ᶠ j : ℤ, β j * w (2 * j + 1) := by
  rw [← finsum_comp_inj_of_zero mul_two_add_one_injective
    (fun r ↦ oddCoeff β r * w r) fun r hr ↦ by
      rw [oddCoeff_eq_zero_of_notMem_range β hr, zero_mul]]
  exact finsum_congr fun j ↦ by rw [oddCoeff_two_mul_add_one]

end ModTwentyHelpers

section ModTwentyIdentities

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Master lemma 1 (`\eqref{2.i63i}` on odd bilateral indices $r = 2 j + 1$, used for
`\eqref{3.1}`, `\eqref{3.2}`, and `\eqref{3.3}`). -/
private theorem odd_wTransform_mod20 {q : 𝕜} (hq : ‖q‖ < 1) {c : ℤ}
    (hc1 : -1 ≤ c) (hc2 : c ≤ 1) (F h : ℕ → 𝕜) (hF0 : F 0 = 0)
    (hF : ∀ K : ℕ, F K = ∑ᶠ j : ℤ,
      (-1 : 𝕜) ^ j.natAbs * q ^ (2 * j * j + c * j).natAbs *
        qBinomZ q (2 * (K : ℤ)) ((K : ℤ) - 2 * j - 1))
    (hh : ∀ k : ℕ,
      F (k + 1) / TauCeti.qPochhammer q q (2 * (k + 1)) =
        h k / TauCeti.qPochhammer q q (2 * k + 1)) :
    Summable (fun p : ℕ × ℕ ↦
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + 2 * (p.1 + 2 * p.2)) /
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) * h p.2) ∧
    (∑' p : ℕ × ℕ,
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + 2 * (p.1 + 2 * p.2)) /
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) * h p.2) =
      (TauCeti.qPochhammerInf (q ^ 20) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ (2 - c).toNat) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ (18 + c).toNat) (q ^ 20)) /
        TauCeti.qPochhammerInf q q := by
  let β : ℤ → 𝕜 := fun j ↦ (-1 : 𝕜) ^ j.natAbs * q ^ (2 * j * j + c * j).natAbs
  let α : ℤ → 𝕜 := oddCoeff β
  have hB : -10 < 8 + c ∧ 8 + c < 10 := ⟨by omega, by omega⟩
  have hexp_rhs : ∀ j : ℤ,
      (2 * j * j + c * j).natAbs + (2 * (2 * j + 1) * (2 * j + 1)).natAbs =
        2 + (10 * j * j + (8 + c) * j).natAbs := fun j ↦ by
    have h1 := quad_two_nonneg (by omega : -2 ≤ c) (by omega : c ≤ 2) j
    have h2 : 0 ≤ 2 * (2 * j + 1) * (2 * j + 1) := by nlinarith [sq_nonneg (2 * j + 1)]
    have h3 := quad_ten_nonneg hB j
    have hid : (2 * j * j + c * j) + 2 * (2 * j + 1) * (2 * j + 1) =
        2 + (10 * j * j + (8 + c) * j) := by ring
    omega
  have hα : Summable fun r : ℤ ↦ ‖α r‖ * ‖q‖ ^ (2 * r * r).natAbs := by
    rw [← (Function.Injective.summable_iff mul_two_add_one_injective fun r hr ↦ by
      dsimp [α]; rw [oddCoeff_eq_zero_of_notMem_range β hr, norm_zero, zero_mul])]
    refine ((summable_norm_pow_quad_add_linear hq (by decide : 0 < 10) (8 + c)).mul_left
      (‖q‖ ^ 2)).congr fun j ↦ ?_
    dsimp [Function.comp_def, α, β]
    rw [oddCoeff_two_mul_add_one, ← theta_mod20_term_eq q hB j, norm_mul, norm_mul, norm_pow,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, ← pow_add,
      show 2 + (10 * j * j + (8 + c) * j).natAbs =
        (2 * j * j + c * j).natAbs + (2 * (2 * j + 1) * (2 * j + 1)).natAbs from
        (hexp_rhs j).symm,
      pow_add]
    ring_nf
  have hF' : ∀ K : ℕ, F K = ∑ᶠ r : ℤ, α r * qBinomZ q (2 * (K : ℤ)) ((K : ℤ) - r) := fun K ↦ by
    dsimp [α]
    rw [finsum_oddCoeff_mul, hF K]
    exact finsum_congr fun j ↦ by rw [show (K : ℤ) - (2 * j + 1) = (K : ℤ) - 2 * j - 1 by ring]
  let G : ℕ × ℕ → 𝕜 := fun p ↦
    q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + 2 * (p.1 + 2 * p.2)) /
      (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) * h p.2
  by_cases hq0 : q = 0
  · subst hq0
    have hF1 : F 1 = 1 := by
      rw [hF 1, finsum_eq_single _ 0]
      · simp
      · intro j hj
        have hpos : (2 * j * j + c * j).natAbs ≠ 0 := by
          rcases lt_or_gt_of_ne hj with hlt | hgt
          · have : (-j) * (-2 * j - c) = 2 * j * j + c * j := by ring
            have : 1 ≤ -j := by omega
            have : 1 ≤ 2 * j * j + c * j := by nlinarith
            omega
          · have : j * (2 * j + c) = 2 * j * j + c * j := by ring
            have : 1 ≤ j := by omega
            have : 1 ≤ 2 * j * j + c * j := by nlinarith
            omega
        rw [zero_pow hpos, mul_zero, zero_mul]
    have hh0 : h 0 = 1 := by
      have h0 := hh 0
      rw [zero_add, mul_zero, zero_add, qPochhammer_zero_self, qPochhammer_zero_self, div_one,
        div_one, hF1] at h0
      exact h0.symm
    have hG0 : ∀ p : ℕ × ℕ, p ≠ (0, 0) → G p = 0 := fun p hp ↦ by
      have hexp : p.2 ^ 2 + (p.1 + p.2) ^ 2 + 2 * (p.1 + 2 * p.2) ≠ 0 := by
        intro hz
        exact hp (Prod.ext (by omega) (by omega))
      dsimp [G]
      rw [zero_pow hexp, zero_div, zero_mul]
    refine ⟨summable_of_ne_finset_zero (s := {(0, 0)}) fun p hp ↦
      hG0 p (by simpa using hp), ?_⟩
    rw [tsum_eq_single (0, 0) hG0]
    dsimp [G]
    have hc_sub : (2 - c).toNat ≠ 0 := by omega
    have hc_add : (18 + c).toNat ≠ 0 := by omega
    simp [hh0, zero_pow hc_sub, zero_pow hc_add]
  · have hW_summ := summable_wTransform_finsum hq α F hα hF'
    have hW_eq := tsum_wTransform_finsum_eq hq α F hα hF'
    let succSnd : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, p.2 + 1)
    have hinj : Function.Injective succSnd := by
      rintro ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ hp
      simp only [succSnd, Prod.mk.injEq, Nat.succ.injEq] at hp
      exact Prod.ext hp.1 hp.2
    have hout : Function.support (fun P : ℕ × ℕ ↦
        q ^ ((P.1 + P.2) ^ 2 + P.2 ^ 2) *
          (TauCeti.qPochhammer q q P.1 * TauCeti.qPochhammer q q (2 * P.2))⁻¹ * F P.2) ⊆
        Set.range succSnd := by
      intro P hP
      rw [Function.mem_support] at hP
      rcases P with ⟨m, _ | k⟩
      · exact False.elim (hP (by simp [hF0]))
      · exact ⟨(m, k), rfl⟩
    have hterm : ∀ p : ℕ × ℕ,
        q ^ ((p.1 + (p.2 + 1)) ^ 2 + (p.2 + 1) ^ 2) *
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * (p.2 + 1)))⁻¹ *
          F (p.2 + 1) = q ^ 2 * G p := fun p ↦ by
      have hexp : (p.1 + (p.2 + 1)) ^ 2 + (p.2 + 1) ^ 2 =
          2 + (p.2 ^ 2 + (p.1 + p.2) ^ 2 + 2 * (p.1 + 2 * p.2)) := by ring
      have hh_p := hh p.2
      simp only [div_eq_mul_inv] at hh_p
      dsimp [G]
      rw [hexp, pow_add, div_eq_mul_inv, mul_inv, mul_inv]
      linear_combination
        q ^ 2 * q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + 2 * (p.1 + 2 * p.2)) *
          (TauCeti.qPochhammer q q p.1)⁻¹ * hh_p
    have hq2G_summ : Summable fun p : ℕ × ℕ ↦ q ^ 2 * G p :=
      ((hinj.summable_iff fun P hP ↦ Function.notMem_support.mp fun hm ↦ hP (hout hm)).mpr
        hW_summ).congr fun p ↦ hterm p
    have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    have hG_summ : Summable G :=
      (hq2G_summ.mul_left (q ^ 2)⁻¹).congr fun p ↦ inv_mul_cancel_left₀ hq2_ne (G p)
    refine ⟨hG_summ, mul_left_cancel₀ hq2_ne ?_⟩
    rw [← tsum_mul_left]
    have hL : (∑' p : ℕ × ℕ, q ^ 2 * G p) =
        ∑' P : ℕ × ℕ, q ^ ((P.1 + P.2) ^ 2 + P.2 ^ 2) *
          (TauCeti.qPochhammer q q P.1 * TauCeti.qPochhammer q q (2 * P.2))⁻¹ * F P.2 := by
      rw [← Function.Injective.tsum_eq hinj hout]
      exact tsum_congr fun p ↦ (hterm p).symm
    have hR : (∑' r : ℤ, α r * q ^ (2 * r * r).natAbs) =
        q ^ 2 * ∑' j : ℤ, (-1 : 𝕜) ^ j.natAbs * q ^ (10 * j * j + (8 + c) * j).natAbs := by
      have hout_r : Function.support (fun r : ℤ ↦ α r * q ^ (2 * r * r).natAbs) ⊆
          Set.range (fun j : ℤ ↦ 2 * j + 1) := by
        intro r hr
        rw [Function.mem_support] at hr
        by_contra hnot
        exact hr (by dsimp [α]; rw [oddCoeff_eq_zero_of_notMem_range β hnot, zero_mul])
      rw [← Function.Injective.tsum_eq mul_two_add_one_injective hout_r, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      dsimp [α, β]
      rw [oddCoeff_two_mul_add_one, mul_assoc, ← pow_add, hexp_rhs j, pow_add]
      ring
    rw [hL, hW_eq, hR, mul_left_comm (TauCeti.qPochhammerInf q q)⁻¹ (q ^ 2),
      inv_qPochhammerInf_mul_tsum_theta_mod20 hq hB,
      show (10 - (8 + c)).toNat = (2 - c).toNat by omega,
      show (10 + (8 + c)).toNat = (18 + c).toNat by omega]

/-- Master lemma 2 (`\eqref{2.i65i}` on even bilateral indices $r = 2 j$, used for
`\eqref{3.4}`, `\eqref{3.5}`, `\eqref{3.6}`, and `\eqref{3.7}`). -/
private theorem even_oTransform_mod20 {q : 𝕜} (hq : ‖q‖ < 1) {c : ℤ}
    (hc1 : -2 ≤ c) (hc2 : c ≤ 2) (F : ℕ → 𝕜)
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ,
      (-1 : 𝕜) ^ j.natAbs * q ^ (2 * j * j + c * j).natAbs *
        qBinomZ q (2 * (k : ℤ) + 1) ((k : ℤ) - 2 * j)) :
    Summable (fun p : ℕ × ℕ ↦
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 2 * p.2)) /
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) * F p.2) ∧
    (∑' p : ℕ × ℕ,
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 2 * p.2)) /
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) * F p.2) =
      (TauCeti.qPochhammerInf (q ^ 20) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ (6 - c).toNat) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ (14 + c).toNat) (q ^ 20)) /
        TauCeti.qPochhammerInf q q := by
  let β : ℤ → 𝕜 := fun j ↦ (-1 : 𝕜) ^ j.natAbs * q ^ (2 * j * j + c * j).natAbs
  let α : ℤ → 𝕜 := evenCoeff β
  have hB : -10 < 4 + c ∧ 4 + c < 10 := ⟨by omega, by omega⟩
  have hexp_rhs : ∀ j : ℤ,
      (2 * j * j + c * j).natAbs + 4 * (triInt (2 * j)).natAbs =
        (10 * j * j + (4 + c) * j).natAbs := fun j ↦ by
    have h1 := quad_two_nonneg hc1 hc2 j
    have h2 : 0 ≤ triInt (2 * j) := triInt_nonneg (2 * j)
    have h2tr : 4 * triInt (2 * j) = 8 * j * j + 4 * j := by
      have ht := two_mul_triInt (2 * j); linarith
    have h3 := quad_ten_nonneg hB j
    have hid : (2 * j * j + c * j) + 4 * triInt (2 * j) = 10 * j * j + (4 + c) * j := by
      linarith
    omega
  have hα : Summable fun r : ℤ ↦ ‖α r‖ * ‖q‖ ^ (4 * (triInt r).natAbs) := by
    rw [← (Function.Injective.summable_iff mul_two_injective fun r hr ↦ by
      dsimp [α]; rw [evenCoeff_eq_zero_of_notMem_range β hr, norm_zero, zero_mul])]
    refine (summable_norm_pow_quad_add_linear hq (by decide : 0 < 10) (4 + c)).congr fun j ↦ ?_
    dsimp [Function.comp_def, α, β]
    rw [evenCoeff_two_mul, ← theta_mod20_term_eq q hB j, norm_mul, norm_mul, norm_pow, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, norm_pow,
      show (10 * j * j + (4 + c) * j).natAbs =
        (2 * j * j + c * j).natAbs + 4 * (triInt (2 * j)).natAbs from (hexp_rhs j).symm,
      pow_add]
    ring_nf
  have hF' : ∀ k : ℕ, F k = ∑ᶠ r : ℤ, α r * qBinomZ q (2 * (k : ℤ) + 1) ((k : ℤ) - r) := fun k ↦ by
    dsimp [α]; rw [finsum_evenCoeff_mul, hF k]
  have hexp_lhs : ∀ p : ℕ × ℕ,
      (p.1 + p.2) * (p.1 + p.2 + 1) + p.2 * (p.2 + 1) =
        p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 2 * p.2) := fun p ↦ by ring
  have hsumm := (summable_oTransform_finsum hq α F hα hF').congr fun p ↦ by
    rw [hexp_lhs p, ← div_eq_mul_inv]
  have heq := tsum_oTransform_finsum_eq hq α F hα hF'
  refine ⟨hsumm, ?_⟩
  trans (∑' p : ℕ × ℕ,
      q ^ ((p.1 + p.2) * (p.1 + p.2 + 1) + p.2 * (p.2 + 1)) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1))⁻¹ * F p.2)
  · exact tsum_congr fun p ↦ by rw [hexp_lhs p, div_eq_mul_inv]
  · rw [heq]
    have hR : (∑' r : ℤ, α r * q ^ (4 * (triInt r).natAbs)) =
        ∑' j : ℤ, (-1 : 𝕜) ^ j.natAbs * q ^ (10 * j * j + (4 + c) * j).natAbs := by
      have hout_r : Function.support (fun r : ℤ ↦ α r * q ^ (4 * (triInt r).natAbs)) ⊆
          Set.range (fun j : ℤ ↦ 2 * j) := by
        intro r hr
        rw [Function.mem_support] at hr
        by_contra hnot
        exact hr (by dsimp [α]; rw [evenCoeff_eq_zero_of_notMem_range β hnot, zero_mul])
      rw [← Function.Injective.tsum_eq mul_two_injective hout_r]
      refine tsum_congr fun j ↦ ?_
      dsimp [α, β]
      rw [evenCoeff_two_mul, mul_assoc, ← pow_add, hexp_rhs j]
    rw [hR, inv_qPochhammerInf_mul_tsum_theta_mod20 hq hB,
      show (10 - (4 + c)).toNat = (6 - c).toNat by omega,
      show (10 + (4 + c)).toNat = (14 + c).toNat by omega]

/-- Master lemma 3 (`\eqref{2.i63i}` on even bilateral indices $r = 2 j$, used for
`\eqref{3.8}`, `\eqref{3.9}`, and `\eqref{3.10}`). -/
private theorem even_wTransform_mod20 {q : 𝕜} (hq : ‖q‖ < 1) {c : ℤ}
    (hc1 : -2 ≤ c) (hc2 : c ≤ 2) (F : ℕ → 𝕜)
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ,
      (-1 : 𝕜) ^ j.natAbs * q ^ (2 * j * j + c * j).natAbs *
        qBinomZ q (2 * (k : ℤ)) ((k : ℤ) - 2 * j)) :
    Summable (fun p : ℕ × ℕ ↦
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2) /
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2)) * F p.2) ∧
    (∑' p : ℕ × ℕ,
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2) /
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2)) * F p.2) =
      (TauCeti.qPochhammerInf (q ^ 20) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ (10 - c).toNat) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ (10 + c).toNat) (q ^ 20)) /
        TauCeti.qPochhammerInf q q := by
  let β : ℤ → 𝕜 := fun j ↦ (-1 : 𝕜) ^ j.natAbs * q ^ (2 * j * j + c * j).natAbs
  let α : ℤ → 𝕜 := evenCoeff β
  have hB : -10 < c ∧ c < 10 := ⟨by omega, by omega⟩
  have hexp_rhs : ∀ j : ℤ,
      (2 * j * j + c * j).natAbs + (2 * (2 * j) * (2 * j)).natAbs =
        (10 * j * j + c * j).natAbs := fun j ↦ by
    have h1 := quad_two_nonneg hc1 hc2 j
    have h2 : 0 ≤ 2 * (2 * j) * (2 * j) := by nlinarith [sq_nonneg j]
    have h3 := quad_ten_nonneg hB j
    have hid : (2 * j * j + c * j) + 2 * (2 * j) * (2 * j) = 10 * j * j + c * j := by ring
    omega
  have hα : Summable fun r : ℤ ↦ ‖α r‖ * ‖q‖ ^ (2 * r * r).natAbs := by
    rw [← (Function.Injective.summable_iff mul_two_injective fun r hr ↦ by
      dsimp [α]; rw [evenCoeff_eq_zero_of_notMem_range β hr, norm_zero, zero_mul])]
    refine (summable_norm_pow_quad_add_linear hq (by decide : 0 < 10) c).congr fun j ↦ ?_
    dsimp [Function.comp_def, α, β]
    rw [evenCoeff_two_mul, ← theta_mod20_term_eq q hB j, norm_mul, norm_mul, norm_pow, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, norm_pow,
      show (10 * j * j + c * j).natAbs =
        (2 * j * j + c * j).natAbs + (2 * (2 * j) * (2 * j)).natAbs from (hexp_rhs j).symm,
      pow_add]
    ring_nf
  have hF' : ∀ k : ℕ, F k = ∑ᶠ r : ℤ, α r * qBinomZ q (2 * (k : ℤ)) ((k : ℤ) - r) := fun k ↦ by
    dsimp [α]; rw [finsum_evenCoeff_mul, hF k]
  have hsumm := (summable_wTransform_finsum hq α F hα hF').congr fun p ↦ by
    rw [add_comm ((p.1 + p.2) ^ 2) (p.2 ^ 2), ← div_eq_mul_inv]
  have heq := tsum_wTransform_finsum_eq hq α F hα hF'
  refine ⟨hsumm, ?_⟩
  trans (∑' p : ℕ × ℕ,
      q ^ ((p.1 + p.2) ^ 2 + p.2 ^ 2) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2))⁻¹ * F p.2)
  · exact tsum_congr fun p ↦ by rw [add_comm (p.2 ^ 2) ((p.1 + p.2) ^ 2), div_eq_mul_inv]
  · rw [heq]
    have hR : (∑' r : ℤ, α r * q ^ (2 * r * r).natAbs) =
        ∑' j : ℤ, (-1 : 𝕜) ^ j.natAbs * q ^ (10 * j * j + c * j).natAbs := by
      have hout_r : Function.support (fun r : ℤ ↦ α r * q ^ (2 * r * r).natAbs) ⊆
          Set.range (fun j : ℤ ↦ 2 * j) := by
        intro r hr
        rw [Function.mem_support] at hr
        by_contra hnot
        exact hr (by dsimp [α]; rw [evenCoeff_eq_zero_of_notMem_range β hnot, zero_mul])
      rw [← Function.Injective.tsum_eq mul_two_injective hout_r]
      refine tsum_congr fun j ↦ ?_
      dsimp [α, β]
      rw [evenCoeff_two_mul, mul_assoc, ← pow_add, hexp_rhs j]
    rw [hR, inv_qPochhammerInf_mul_tsum_theta_mod20 hq hB]

/-! ### Identities `\eqref{3.1}`, `\eqref{3.2}`, and `\eqref{3.3}` -/

omit [CompleteSpace 𝕜] in
private lemma variantY_succ_div_eq {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    variantY q (k + 1) / TauCeti.qPochhammer q q (2 * (k + 1)) =
      (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k / (1 + q ^ (k + 1))) /
        TauCeti.qPochhammer q q (2 * k + 1) := by
  have hp_ne := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * k + 1)
  have hsub_ne := one_sub_pow_ne_zero hq (Nat.succ_pos k)
  have hadd_ne := one_add_pow_ne_zero hq (Nat.succ_pos k)
  rw [variantY_eq_of_pos q (Nat.succ_pos k), Nat.succ_sub_one, qAnalogue_qPochhammer_eq_tauCeti,
    qPochhammer_two_mul_succ_eq]
  field_simp [hp_ne, hsub_ne, hadd_ne]

/-- Summability of the double series in `\eqref{3.1}` (`lines 548–550`) over any complete normed
field `𝕜` for $\lVert q \rVert < 1$. -/
theorem summable_mod_twenty_3_1 {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + 2 * (p.1 + 2 * p.2)) /
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) *
        (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) p.2 / (1 + q ^ (p.2 + 1))) :=
  (odd_wTransform_mod20 hq (c := 1) (by decide) (by decide) (variantY q)
    (fun k ↦ TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k / (1 + q ^ (k + 1)))
    (variantY_zero q)
    (fun K ↦ by simpa only [one_mul] using variantY_def q K)
    (variantY_succ_div_eq hq)).1

/-- First modulo-$20$ identity `\eqref{3.1}` (`lines 548–550`): for $\lVert q \rVert < 1$,
$$\sum_{(m, k) \in \mathbb{N}^2}
  \frac{q^{k^2 + (m + k)^2 + 2 (m + 2 k)}}{(q; q)_m (q; q)_{2 k + 1}}
  \frac{(-q^2; q^2)_k}{1 + q^{k + 1}}
  = \frac{(q^{20}, q^1, q^{19}; q^{20})_\infty}{(q; q)_\infty}.$$ -/
theorem mod_twenty_3_1 {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + 2 * (p.1 + 2 * p.2)) /
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) *
          (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) p.2 / (1 + q ^ (p.2 + 1)))) =
      (TauCeti.qPochhammerInf (q ^ 20) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 1) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 19) (q ^ 20)) /
        TauCeti.qPochhammerInf q q :=
  (odd_wTransform_mod20 hq (c := 1) (by decide) (by decide) (variantY q)
    (fun k ↦ TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k / (1 + q ^ (k + 1)))
    (variantY_zero q)
    (fun K ↦ by simpa only [one_mul] using variantY_def q K)
    (variantY_succ_div_eq hq)).2

omit [CompleteSpace 𝕜] in
private lemma variantA_succ_div_eq {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    variantA q (k + 1) / TauCeti.qPochhammer q q (2 * (k + 1)) =
      TauCeti.qPochhammer (-q) (q ^ 2) k / TauCeti.qPochhammer q q (2 * k + 1) := by
  have hp_ne := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * k + 1)
  have hsub_ne := one_sub_pow_ne_zero hq (Nat.succ_pos k)
  have hadd_ne := one_add_pow_ne_zero hq (Nat.succ_pos k)
  rw [variantA_eq_of_pos q (Nat.succ_pos k), Nat.succ_sub_one, qAnalogue_qPochhammer_eq_tauCeti,
    qPochhammer_two_mul_succ_eq,
    show 1 - q ^ (2 * (k + 1)) = (1 - q ^ (k + 1)) * (1 + q ^ (k + 1)) by
      rw [show 2 * (k + 1) = (k + 1) + (k + 1) by omega, pow_add]; ring]
  field_simp [hp_ne, hsub_ne, hadd_ne]

/-- Summability of the double series in `\eqref{3.2}` (`lines 553–555`) over any complete normed
field `𝕜` for $\lVert q \rVert < 1$. -/
theorem summable_mod_twenty_3_2 {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + 2 * (p.1 + 2 * p.2)) *
        TauCeti.qPochhammer (-q) (q ^ 2) p.2 /
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) := by
  refine (odd_wTransform_mod20 hq (c := 0) (by decide) (by decide) (variantA q)
    (fun k ↦ TauCeti.qPochhammer (-q) (q ^ 2) k)
    (variantA_zero q)
    (fun K ↦ by simpa only [zero_mul, add_zero] using variantA_def q K)
    (variantA_succ_div_eq hq)).1.congr fun p ↦ by rw [div_mul_eq_mul_div]

/-- Second modulo-$20$ identity `\eqref{3.2}` (`lines 553–555`): for $\lVert q \rVert < 1$,
$$\sum_{(m, k) \in \mathbb{N}^2}
  \frac{q^{k^2 + (m + k)^2 + 2 (m + 2 k)} (-q; q^2)_k}{(q; q)_m (q; q)_{2 k + 1}}
  = \frac{(q^{20}, q^2, q^{18}; q^{20})_\infty}{(q; q)_\infty}.$$ -/
theorem mod_twenty_3_2 {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + 2 * (p.1 + 2 * p.2)) *
          TauCeti.qPochhammer (-q) (q ^ 2) p.2 /
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1))) =
      (TauCeti.qPochhammerInf (q ^ 20) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 18) (q ^ 20)) /
        TauCeti.qPochhammerInf q q := by
  have heq := (odd_wTransform_mod20 hq (c := 0) (by decide) (by decide) (variantA q)
    (fun k ↦ TauCeti.qPochhammer (-q) (q ^ 2) k)
    (variantA_zero q)
    (fun K ↦ by simpa only [zero_mul, add_zero] using variantA_def q K)
    (variantA_succ_div_eq hq)).2
  exact (tsum_congr fun p ↦ by rw [← div_mul_eq_mul_div]).trans heq

omit [CompleteSpace 𝕜] in
private lemma variantC_succ_div_eq [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    variantC q (k + 1) / TauCeti.qPochhammer q q (2 * (k + 1)) =
      ((1 + q ^ (k + 1)) * TauCeti.qPochhammer (-1) (q ^ 2) k / 2 +
          q ^ k * (1 + q ^ 2) * TauCeti.qPochhammer (-1) (q ^ 2) k /
            (2 * (1 + q ^ (k + 1)))) /
        TauCeti.qPochhammer q q (2 * k + 1) := by
  have h2_ne : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hp_ne := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * k + 1)
  have hsub_ne := one_sub_pow_ne_zero hq (Nat.succ_pos k)
  have hadd_ne := one_add_pow_ne_zero hq (Nat.succ_pos k)
  have hC := two_mul_variantC_succ_eq q k
  rw [qAnalogue_qPochhammer_eq_tauCeti,
    show 1 - q ^ (2 * k + 2) = (1 - q ^ (k + 1)) * (1 + q ^ (k + 1)) by
      rw [show 2 * k + 2 = (k + 1) + (k + 1) by omega, pow_add]; ring] at hC
  have hCk : variantC q (k + 1) =
      TauCeti.qPochhammer (-1) (q ^ 2) k *
        ((1 + q ^ (k + 1)) * ((1 - q ^ (k + 1)) * (1 + q ^ (k + 1))) +
          q ^ k * (1 - q ^ (k + 1)) * (1 + q ^ 2)) / 2 := by
    refine eq_div_of_mul_eq h2_ne ?_
    linear_combination hC
  rw [hCk, qPochhammer_two_mul_succ_eq]
  field_simp [h2_ne, hp_ne, hsub_ne, hadd_ne]

/-- Summability of the first double series on the left-hand side of `\eqref{3.3}` (`line 559`)
over any complete normed field `𝕜` for $\lVert q \rVert < 1$ (see `mod_twenty_3_3` for
`[CharZero 𝕜]`). -/
theorem summable_mod_twenty_3_3_first {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + 2 * (p.1 + 2 * p.2)) *
        (1 + q ^ (p.2 + 1)) * TauCeti.qPochhammer (-1) (q ^ 2) p.2 /
        (2 * TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_norm_qPochhammer_sq_le hq (-1 : 𝕜)
  have hs := summable_double_qSeries hq
    (fun m k ↦ k ^ 2 + (m + k) ^ 2 + 2 * (m + 2 * k))
    (fun m k ↦ by omega) (fun k ↦ 2 * k + 1)
    (fun k ↦ (1 + q ^ (k + 1)) * TauCeti.qPochhammer (-1) (q ^ 2) k / 2)
    (M := 2 * M * ‖(2 : 𝕜)⁻¹‖) fun k ↦ by
      rw [div_eq_mul_inv, norm_mul, norm_mul]
      have h1 : ‖1 + q ^ (k + 1)‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_pow]
        have hp : ‖q‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        linarith
      exact mul_le_mul (mul_le_mul h1 (hM k) (norm_nonneg _) zero_le_two) le_rfl
        (norm_nonneg _) (by positivity)
  refine hs.congr fun p ↦ ?_
  ring

/-- Summability of the second double series on the left-hand side of `\eqref{3.3}` (`line 560`)
over any complete normed field `𝕜` for $\lVert q \rVert < 1$ (see `mod_twenty_3_3` for
`[CharZero 𝕜]`). -/
theorem summable_mod_twenty_3_3_second {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + 2 * (p.1 + 2 * p.2) + p.2) *
        (1 + q ^ 2) * TauCeti.qPochhammer (-1) (q ^ 2) p.2 /
        (2 * TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1) *
          (1 + q ^ (p.2 + 1))) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_norm_qPochhammer_sq_le hq (-1 : 𝕜)
  have hinv_pos : 0 ≤ (1 - ‖q‖)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hq.le)
  have hs := summable_double_qSeries hq
    (fun m k ↦ k ^ 2 + (m + k) ^ 2 + 2 * (m + 2 * k) + k)
    (fun m k ↦ by omega) (fun k ↦ 2 * k + 1)
    (fun k ↦ (1 + q ^ 2) * TauCeti.qPochhammer (-1) (q ^ 2) k * (2 : 𝕜)⁻¹ *
      (1 + q ^ (k + 1))⁻¹)
    (M := ‖1 + q ^ 2‖ * M * ‖(2 : 𝕜)⁻¹‖ * (1 - ‖q‖)⁻¹) fun k ↦ by
      rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _)) le_rfl
          (norm_nonneg _) (by positivity))
        (norm_inv_one_add_pow_le hq k) (norm_nonneg _) (by positivity)
  refine hs.congr fun p ↦ ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Third modulo-$20$ identity `\eqref{3.3}` (`lines 558–562`) over any characteristic-zero
complete normed field `𝕜` for $\lVert q \rVert < 1$:
$$\sum_{(m, k) \in \mathbb{N}^2}
    \frac{q^{k^2 + (m + k)^2 + 2 (m + 2 k)} (1 + q^{k + 1}) (-1; q^2)_k}
      {2 (q; q)_m (q; q)_{2 k + 1}}
  + \sum_{(m, k) \in \mathbb{N}^2}
    \frac{q^{k^2 + (m + k)^2 + 2 (m + 2 k) + k} (1 + q^2) (-1; q^2)_k}
      {2 (q; q)_m (q; q)_{2 k + 1} (1 + q^{k + 1})}
  = \frac{(q^{20}, q^3, q^{17}; q^{20})_\infty}{(q; q)_\infty}.$$ -/
theorem mod_twenty_3_3 [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + 2 * (p.1 + 2 * p.2)) *
          (1 + q ^ (p.2 + 1)) * TauCeti.qPochhammer (-1) (q ^ 2) p.2 /
          (2 * TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1))) +
      (∑' p : ℕ × ℕ,
        q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + 2 * (p.1 + 2 * p.2) + p.2) *
          (1 + q ^ 2) * TauCeti.qPochhammer (-1) (q ^ 2) p.2 /
          (2 * TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1) *
            (1 + q ^ (p.2 + 1)))) =
      (TauCeti.qPochhammerInf (q ^ 20) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 17) (q ^ 20)) /
        TauCeti.qPochhammerInf q q := by
  rw [← (summable_mod_twenty_3_3_first hq).tsum_add (summable_mod_twenty_3_3_second hq)]
  have heq := (odd_wTransform_mod20 hq (c := -1) (by decide) (by decide) (variantC q)
    (fun k ↦ (1 + q ^ (k + 1)) * TauCeti.qPochhammer (-1) (q ^ 2) k / 2 +
      q ^ k * (1 + q ^ 2) * TauCeti.qPochhammer (-1) (q ^ 2) k / (2 * (1 + q ^ (k + 1))))
    (variantC_zero q)
    (fun K ↦ by simpa only [neg_mul, one_mul, sub_eq_add_neg] using variantC_def q K)
    (variantC_succ_div_eq hq)).2
  refine (tsum_congr fun p ↦ ?_).trans heq
  rw [pow_add q (p.2 ^ 2 + (p.1 + p.2) ^ 2 + 2 * (p.1 + 2 * p.2)) p.2]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-! ### Identities `\eqref{3.4}`, `\eqref{3.5}`, `\eqref{3.6}`, and `\eqref{3.7}` -/

/-- Summability of the double series in `\eqref{3.4}` (`lines 565–567`) over any complete normed
field `𝕜` for $\lVert q \rVert < 1$. -/
theorem summable_mod_twenty_3_4 {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 3 * p.2)) /
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) *
        TauCeti.qPochhammer (-q) (q ^ 2) p.2 := by
  have hs := (even_oTransform_mod20 hq (c := 2) (by decide) (by decide)
    (fun k ↦ q ^ k * TauCeti.qPochhammer (-q) (q ^ 2) k) fun k ↦ by
      rw [← qAnalogue_qPochhammer_eq_tauCeti]
      exact finsum_pow_two_sq_add_two_qBinomZ_eq q k).1
  refine hs.congr fun p ↦ ?_
  rw [show p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 3 * p.2) =
      (p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 2 * p.2)) + p.2 by omega, pow_add]
  ring

/-- Fourth modulo-$20$ identity `\eqref{3.4}` (`lines 565–567`): for $\lVert q \rVert < 1$,
$$\sum_{(m, k) \in \mathbb{N}^2}
  \frac{q^{k^2 + (m + k)^2 + (m + 3 k)}}{(q; q)_m (q; q)_{2 k + 1}} (-q; q^2)_k
  = \frac{(q^{20}, q^4, q^{16}; q^{20})_\infty}{(q; q)_\infty}.$$ -/
theorem mod_twenty_3_4 {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 3 * p.2)) /
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) *
          TauCeti.qPochhammer (-q) (q ^ 2) p.2) =
      (TauCeti.qPochhammerInf (q ^ 20) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 4) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 20)) /
        TauCeti.qPochhammerInf q q := by
  have heq := (even_oTransform_mod20 hq (c := 2) (by decide) (by decide)
    (fun k ↦ q ^ k * TauCeti.qPochhammer (-q) (q ^ 2) k) fun k ↦ by
      rw [← qAnalogue_qPochhammer_eq_tauCeti]
      exact finsum_pow_two_sq_add_two_qBinomZ_eq q k).2
  refine (tsum_congr fun p ↦ ?_).trans heq
  rw [show p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 3 * p.2) =
      (p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 2 * p.2)) + p.2 by omega, pow_add]
  ring

/-- Summability of the double series in `\eqref{3.5}` (`lines 570–572`) over any complete normed
field `𝕜` for $\lVert q \rVert < 1$. -/
theorem summable_mod_twenty_3_5 {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 2 * p.2)) /
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) *
        TauCeti.qPochhammer (-q ^ 2) (q ^ 2) p.2 :=
  (even_oTransform_mod20 hq (c := 1) (by decide) (by decide)
    (fun k ↦ TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k) fun k ↦ by
      rw [← qAnalogue_qPochhammer_eq_tauCeti, ← variantFtilde_eq_qPochhammer, variantFtilde_def]
      exact finsum_congr fun j ↦ by simp).1

/-- Fifth modulo-$20$ identity `\eqref{3.5}` (`lines 570–572`): for $\lVert q \rVert < 1$,
$$\sum_{(m, k) \in \mathbb{N}^2}
  \frac{q^{k^2 + (m + k)^2 + (m + 2 k)}}{(q; q)_m (q; q)_{2 k + 1}} (-q^2; q^2)_k
  = \frac{(q^{20}, q^5, q^{15}; q^{20})_\infty}{(q; q)_\infty}.$$ -/
theorem mod_twenty_3_5 {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 2 * p.2)) /
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) *
          TauCeti.qPochhammer (-q ^ 2) (q ^ 2) p.2) =
      (TauCeti.qPochhammerInf (q ^ 20) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 5) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 15) (q ^ 20)) /
        TauCeti.qPochhammerInf q q :=
  (even_oTransform_mod20 hq (c := 1) (by decide) (by decide)
    (fun k ↦ TauCeti.qPochhammer (-q ^ 2) (q ^ 2) k) fun k ↦ by
      rw [← qAnalogue_qPochhammer_eq_tauCeti, ← variantFtilde_eq_qPochhammer, variantFtilde_def]
      exact finsum_congr fun j ↦ by simp).2

/-- Summability of the double series in `\eqref{3.6}` (`lines 575–577`) over any complete normed
field `𝕜` for $\lVert q \rVert < 1$. -/
theorem summable_mod_twenty_3_6 {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 2 * p.2)) /
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) *
        TauCeti.qPochhammer (-q) (q ^ 2) p.2 :=
  (even_oTransform_mod20 hq (c := 0) (by decide) (by decide)
    (fun k ↦ TauCeti.qPochhammer (-q) (q ^ 2) k) fun k ↦ by
      rw [← qAnalogue_qPochhammer_eq_tauCeti, qPochhammer_neg_q_sq_eq_finsum_odd]
      exact finsum_congr fun j ↦ by simp).1

/-- Sixth modulo-$20$ identity `\eqref{3.6}` (`lines 575–577`): for $\lVert q \rVert < 1$,
$$\sum_{(m, k) \in \mathbb{N}^2}
  \frac{q^{k^2 + (m + k)^2 + (m + 2 k)}}{(q; q)_m (q; q)_{2 k + 1}} (-q; q^2)_k
  = \frac{(q^{20}, q^6, q^{14}; q^{20})_\infty}{(q; q)_\infty}.$$ -/
theorem mod_twenty_3_6 {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 2 * p.2)) /
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) *
          TauCeti.qPochhammer (-q) (q ^ 2) p.2) =
      (TauCeti.qPochhammerInf (q ^ 20) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 6) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 20)) /
        TauCeti.qPochhammerInf q q :=
  (even_oTransform_mod20 hq (c := 0) (by decide) (by decide)
    (fun k ↦ TauCeti.qPochhammer (-q) (q ^ 2) k) fun k ↦ by
      rw [← qAnalogue_qPochhammer_eq_tauCeti, qPochhammer_neg_q_sq_eq_finsum_odd]
      exact finsum_congr fun j ↦ by simp).2

/-- Summability of the first double series on the left-hand side of `\eqref{3.7}` (`line 581`)
over any complete normed field `𝕜` for $\lVert q \rVert < 1$ (see `mod_twenty_3_7` for
`[CharZero 𝕜]`). -/
theorem summable_mod_twenty_3_7_first {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 2 * p.2)) /
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2)) *
        (TauCeti.qPochhammer (-1) (q ^ 2) p.2 / 2) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_norm_qPochhammer_sq_le hq (-1 : 𝕜)
  exact summable_double_qSeries hq
    (fun m k ↦ k ^ 2 + (m + k) ^ 2 + (m + 2 * k))
    (fun m k ↦ by omega) (fun k ↦ 2 * k)
    (fun k ↦ TauCeti.qPochhammer (-1) (q ^ 2) k / 2)
    (M := M * ‖(2 : 𝕜)⁻¹‖) fun k ↦ by
      rw [div_eq_mul_inv, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _)

/-- Summability of the second double series on the left-hand side of `\eqref{3.7}` (`line 582`)
over any complete normed field `𝕜` for $\lVert q \rVert < 1$ (see `mod_twenty_3_7` for
`[CharZero 𝕜]`). -/
theorem summable_mod_twenty_3_7_second {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 3 * p.2)) /
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) *
        (TauCeti.qPochhammer (-1) (q ^ 2) p.2 / 2) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_norm_qPochhammer_sq_le hq (-1 : 𝕜)
  exact summable_double_qSeries hq
    (fun m k ↦ k ^ 2 + (m + k) ^ 2 + (m + 3 * k))
    (fun m k ↦ by omega) (fun k ↦ 2 * k + 1)
    (fun k ↦ TauCeti.qPochhammer (-1) (q ^ 2) k / 2)
    (M := M * ‖(2 : 𝕜)⁻¹‖) fun k ↦ by
      rw [div_eq_mul_inv, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _)

/-- Seventh modulo-$20$ identity `\eqref{3.7}` (`lines 580–583`) over any characteristic-zero
complete normed field `𝕜` for $\lVert q \rVert < 1$:
$$\sum_{(m, k) \in \mathbb{N}^2}
    \frac{q^{k^2 + (m + k)^2 + (m + 2 k)}}{(q; q)_m (q; q)_{2 k}} \frac{(-1; q^2)_k}{2}
  + (1 + q) \sum_{(m, k) \in \mathbb{N}^2}
    \frac{q^{k^2 + (m + k)^2 + (m + 3 k)}}{(q; q)_m (q; q)_{2 k + 1}} \frac{(-1; q^2)_k}{2}
  = \frac{(q^{20}, q^7, q^{13}; q^{20})_\infty}{(q; q)_\infty}.$$ -/
theorem mod_twenty_3_7 [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 2 * p.2)) /
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2)) *
          (TauCeti.qPochhammer (-1) (q ^ 2) p.2 / 2)) +
      (1 + q) *
        (∑' p : ℕ × ℕ,
          q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 3 * p.2)) /
            (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2 + 1)) *
            (TauCeti.qPochhammer (-1) (q ^ 2) p.2 / 2)) =
      (TauCeti.qPochhammerInf (q ^ 20) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 7) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 13) (q ^ 20)) /
        TauCeti.qPochhammerInf q q := by
  rw [← tsum_mul_left,
    ← (summable_mod_twenty_3_7_first hq).tsum_add
      ((summable_mod_twenty_3_7_second hq).mul_left (1 + q))]
  have heq := (even_oTransform_mod20 hq (c := -1) (by decide) (by decide) (variantZ q) fun k ↦ by
    simpa only [neg_mul, one_mul, sub_eq_add_neg] using variantZ_def q k).2
  refine (tsum_congr fun p ↦ ?_).trans heq
  have hp_m := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq p.1
  have hp_2k := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * p.2)
  have hsub_ne := one_sub_pow_ne_zero hq (by omega : 1 ≤ 2 * p.2 + 1)
  have h2_ne : (2 : 𝕜) ≠ 0 := two_ne_zero
  rw [variantZ_eq_div_two q p.2, qAnalogue_qPochhammer_eq_tauCeti, qPochhammer_two_mul_add_one_eq,
    show p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 3 * p.2) =
      (p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 2 * p.2)) + p.2 by omega,
    pow_add q (p.2 ^ 2 + (p.1 + p.2) ^ 2 + (p.1 + 2 * p.2)) p.2,
    pow_succ' q p.2]
  field_simp [hp_m, hp_2k, hsub_ne, h2_ne]
  ring

/-! ### Identities `\eqref{3.8}`, `\eqref{3.9}`, `\eqref{3.10}`, and real positivity witness -/

/-- Summability of the double series in `\eqref{3.8}` (`lines 586–588`) over any complete normed
field `𝕜` for $\lVert q \rVert < 1$ and $q \ne 0$. -/
theorem summable_mod_twenty_3_8 {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable fun p : ℕ × ℕ ↦
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + p.2) /
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2)) *
        TauCeti.qPochhammer (-1 / q) (q ^ 2) p.2 := by
  have hs := (even_wTransform_mod20 hq (c := -2) (by decide) (by decide) (variantB q) fun k ↦ by
    simpa only [neg_mul, sub_eq_add_neg] using variantB_def q k).1
  refine hs.congr fun p ↦ ?_
  rw [variantB_eq_qPochhammer_inv hq0 p.2, qAnalogue_qPochhammer_eq_tauCeti,
    pow_add q (p.2 ^ 2 + (p.1 + p.2) ^ 2) p.2]
  ring

/-- Eighth modulo-$20$ identity `\eqref{3.8}` (`lines 586–588`): for $\lVert q \rVert < 1$ and
$q \ne 0$,
$$\sum_{(m, k) \in \mathbb{N}^2}
  \frac{q^{k^2 + (m + k)^2 + k}}{(q; q)_m (q; q)_{2 k}} (-1 / q; q^2)_k
  = \frac{(q^{20}, q^8, q^{12}; q^{20})_\infty}{(q; q)_\infty}.$$ -/
theorem mod_twenty_3_8 {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' p : ℕ × ℕ,
        q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2 + p.2) /
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2)) *
          TauCeti.qPochhammer (-1 / q) (q ^ 2) p.2) =
      (TauCeti.qPochhammerInf (q ^ 20) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 8) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 12) (q ^ 20)) /
        TauCeti.qPochhammerInf q q := by
  have heq := (even_wTransform_mod20 hq (c := -2) (by decide) (by decide) (variantB q) fun k ↦ by
    simpa only [neg_mul, sub_eq_add_neg] using variantB_def q k).2
  refine (tsum_congr fun p ↦ ?_).trans (heq.trans ?_)
  · rw [variantB_eq_qPochhammer_inv hq0 p.2, qAnalogue_qPochhammer_eq_tauCeti,
      pow_add q (p.2 ^ 2 + (p.1 + p.2) ^ 2) p.2]
    ring
  · dsimp
    ring

/-- Summability of the double series in `\eqref{3.9}` (`lines 592–594`) over any
characteristic-zero complete normed field `𝕜` for $\lVert q \rVert < 1$. -/
theorem summable_mod_twenty_3_9 [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2) /
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2)) *
        ((1 + q ^ p.2) / 2) *
        TauCeti.qPochhammer (-1) (q ^ 2) p.2 := by
  have hs := (even_wTransform_mod20 hq (c := -1) (by decide) (by decide) (variantX q) fun k ↦ by
    simpa only [neg_mul, one_mul, sub_eq_add_neg] using variantX_def q k).1
  refine hs.congr fun p ↦ ?_
  rw [variantX_eq_div_two q p.2, qAnalogue_qPochhammer_eq_tauCeti, mul_assoc]

/-- Ninth modulo-$20$ identity `\eqref{3.9}` (`lines 592–594`) over any characteristic-zero
complete normed field `𝕜` for $\lVert q \rVert < 1$:
$$\sum_{(m, k) \in \mathbb{N}^2}
  \frac{q^{k^2 + (m + k)^2}}{(q; q)_m (q; q)_{2 k}} \frac{1 + q^k}{2} (-1; q^2)_k
  = \frac{(q^{20}, q^9, q^{11}; q^{20})_\infty}{(q; q)_\infty}.$$ -/
theorem mod_twenty_3_9 [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2) /
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2)) *
          ((1 + q ^ p.2) / 2) *
          TauCeti.qPochhammer (-1) (q ^ 2) p.2) =
      (TauCeti.qPochhammerInf (q ^ 20) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 9) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 11) (q ^ 20)) /
        TauCeti.qPochhammerInf q q := by
  have heq := (even_wTransform_mod20 hq (c := -1) (by decide) (by decide) (variantX q) fun k ↦ by
    simpa only [neg_mul, one_mul, sub_eq_add_neg] using variantX_def q k).2
  refine (tsum_congr fun p ↦ ?_).trans (heq.trans ?_)
  · rw [variantX_eq_div_two q p.2, qAnalogue_qPochhammer_eq_tauCeti, mul_assoc]
  · dsimp
    ring

/-- Summability of the double series in `\eqref{3.10}` (`lines 597–599`) over any complete normed
field `𝕜` for $\lVert q \rVert < 1$. -/
theorem summable_mod_twenty_3_10 {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2) /
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2)) *
        TauCeti.qPochhammer (-q) (q ^ 2) p.2 :=
  (even_wTransform_mod20 hq (c := 0) (by decide) (by decide)
    (fun k ↦ TauCeti.qPochhammer (-q) (q ^ 2) k) fun k ↦ by
      rw [← qAnalogue_qPochhammer_eq_tauCeti, qPochhammer_neg_q_sq_eq_finsum_even]
      exact finsum_congr fun j ↦ by simp).1

/-- Tenth modulo-$20$ identity `\eqref{3.10}` (`lines 597–599`): for $\lVert q \rVert < 1$,
$$\sum_{(m, k) \in \mathbb{N}^2}
  \frac{q^{k^2 + (m + k)^2}}{(q; q)_m (q; q)_{2 k}} (-q; q^2)_k
  = \frac{(q^{20}, q^{10}, q^{10}; q^{20})_\infty}{(q; q)_\infty}.$$ -/
theorem mod_twenty_3_10 {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ (p.2 ^ 2 + (p.1 + p.2) ^ 2) /
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q (2 * p.2)) *
          TauCeti.qPochhammer (-q) (q ^ 2) p.2) =
      (TauCeti.qPochhammerInf (q ^ 20) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 20) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 20)) /
        TauCeti.qPochhammerInf q q :=
  (even_wTransform_mod20 hq (c := 0) (by decide) (by decide)
    (fun k ↦ TauCeti.qPochhammer (-q) (q ^ 2) k) fun k ↦ by
      rw [← qAnalogue_qPochhammer_eq_tauCeti, qPochhammer_neg_q_sq_eq_finsum_even]
      exact finsum_congr fun j ↦ by simp).2

end ModTwentyIdentities

section RealPositivityWitness

/-- Joint domain and strict-positivity witness on $(0, 1) \subset \mathbb{R}$: for every real
$q \in (0, 1)$, all domain hypotheses ($\lVert q \rVert < 1$, $q \ne 0$, and `[CharZero ℝ]`) hold
simultaneously and every modulo-$20$ infinite-product right-hand side $(1 \le r \le 10)$ is
strictly positive. -/
theorem mod_twenty_real_pos_witness {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 19) :
    ‖q‖ < 1 ∧ q ≠ 0 ∧
      0 < (TauCeti.qPochhammerInf (q ^ 20) (q ^ 20) *
            TauCeti.qPochhammerInf (q ^ r) (q ^ 20) *
            TauCeti.qPochhammerInf (q ^ (20 - r)) (q ^ 20)) /
          TauCeti.qPochhammerInf q q := by
  have hnorm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  have hq20_nn : 0 ≤ q ^ 20 := pow_nonneg hq0.le 20
  have hq20_lt : q ^ 20 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hqr_lt : q ^ r < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hqsub_lt : q ^ (20 - r) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  refine ⟨hnorm, hq0.ne', div_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_⟩
  · exact QSeries.qPochhammerInf_pos_of_lt_one hq20_lt hq20_nn hq20_lt
  · exact QSeries.qPochhammerInf_pos_of_lt_one hqr_lt hq20_nn hq20_lt
  · exact QSeries.qPochhammerInf_pos_of_lt_one hqsub_lt hq20_nn hq20_lt
  · exact QSeries.qPochhammerInf_pos_of_lt_one hq1 hq0.le hq1

end RealPositivityWitness

end Papers.arxiv_2111_13994

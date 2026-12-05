module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zur Luria, Michael Simkin, "A lower bound
   for the $n$-queens problem", arXiv:2105.11431 (v2), https://arxiv.org/abs/2105.11431.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11431.RGAStoppedProcess
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total Availability and Supermartingale Drift for the RGA Process

Total availability concentration (`abs_card_rgaAvail_sub_le`), off-line attacker bounds, and
supermartingale proofs for the shifted processes `shiftedUpperProc` and `shiftedLowerProc` in
Luria and Simkin (`arXiv:2105.11431v2`, Section 3).

## Source correspondence

* `torus.tex`:
  - Section `` (`torus.tex:274-332`): total availability estimate
    `` (`abs_card_rgaAvail_sub_le`) and supermartingale property of
    $S_\ell^+(t)$ (`supermartingale_shiftedUpperProc`) and $S_\ell^-(t)$
    (`supermartingale_shiftedLowerProc`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_11431

open MeasureTheory Filter
open scoped BigOperators

/-! ### Supermartingale Drift Estimates and Proofs -/

/-- Exact total-availability identity (`torus.tex:276`): for $t < \tau$ along a valid trajectory,
$||\mathcal{A}(t)| - n^2 p(t)^4| \le n p(t) \varepsilon(t)$. -/
theorem abs_card_rgaAvail_sub_le {n T : ℕ} (hn : IsLargeRGAN n) (hT : T ≤ rgaHorizon n)
    {ω : RGATraj n T} (hω : IsValidRGATraj ω) {t : ℕ} (ht : t ≤ T) (hlt : t < rgaStopTime ω) :
    |((rgaAvail ω t).card : ℝ) - (n : ℝ) ^ 2 * (rgaProbFrac n t) ^ 4| ≤
      (n : ℝ) * rgaProbFrac n t * rgaEps n t := by
  have hn1 : 1 ≤ n := by have := ((isLargeRGAN_def n).mp hn).1; omega
  have htor := isPartialToroidalNQueens_rgaBoard hω t
  have hno_abort : ∀ s : Fin T, s.val < t → (ω s).isSome := by
    have h_ind : ∀ m ≤ t, ∀ i : Fin T, i.val < m → (ω i).isSome := by
      intro m hm; induction m with
      | zero => intro i hi; omega
      | succ m ih =>
        intro i hi; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt' | heq
        · exact ih (Nat.le_of_lt hm) i hlt'
        · have hm_lt_T : m < T := lt_of_lt_of_le (Nat.lt_of_succ_le hm) ht
          have hcard_m := card_rgaBoard_of_nonAbort hω hm_lt_T.le (ih (Nat.le_of_lt hm))
          have hm_lt_n : m < n := lt_of_lt_of_le (lt_of_lt_of_le hm_lt_T hT) (rgaHorizon_le n)
          obtain ⟨r, hr⟩ : ∃ r : Fin n, ¬rgaLineOccupied ω m (.row, r) := by
            by_contra hall; push Not at hall
            have hsub : (Finset.univ : Finset (Fin n)) ⊆ (rgaBoard ω m).image Prod.fst :=
              fun r _ =>
                let ⟨q, hqℓ, hqB⟩ :=
                  Finset.not_disjoint_iff.mp ((rgaLineOccupied_def _ _ _).mp (hall r))
                Finset.mem_image.mpr ⟨q, hqB, mem_lineSquares_row.mp hqℓ⟩
            have := (by simp : n = (Finset.univ : Finset (Fin n)).card).trans_le
              ((Finset.card_le_card hsub).trans Finset.card_image_le)
            omega
          have hband :
              |(rgaLineAvail ω m (.row, r) : ℝ) - expectedLineAvail n m| ≤ rgaEps n m :=
            by_contra fun hgt => (lt_rgaStopTime_iff ht).mp hlt m (Nat.lt_of_succ_le hm).le
              ((rgaBadAt_def _ _).mpr ⟨(.row, r), hr, not_le.mp hgt⟩)
          have hm_le_H := le_trans hm_lt_T.le hT
          have hexp_pos : 0 < expectedLineAvail n m := by
            rw [expectedLineAvail_def]
            have := rgaProbFrac_pos_of_le_horizon hn1 hm_le_H; positivity
          have hrat := (div_le_iff₀ hexp_pos).mp (eps_div_expected_le hn hm_le_H)
          rw [abs_le] at hband
          have hcard_pos : 0 < rgaLineAvail ω m (.row, r) := by
            exact_mod_cast (by linarith : 0 < (rgaLineAvail ω m (.row, r) : ℝ))
          rw [rgaLineAvail_def, availableCountOnLine_def] at hcard_pos
          obtain ⟨q, hq⟩ := Finset.card_pos.mp hcard_pos
          rw [show i = ⟨m, hm_lt_T⟩ from Fin.ext heq]
          rcases (isValidRGATraj_def ω).mp hω ⟨m, hm_lt_T⟩ with ⟨_, _, _, hqeq⟩ | ⟨hAe, _⟩
          · simp [hqeq]
          · rw [rgaAvail_def] at hAe
            exact absurd hAe (Finset.Nonempty.ne_empty ⟨q, (Finset.mem_inter.mp hq).2⟩)
    exact fun s hs => h_ind t le_rfl s hs
  let unoccRows : Finset (Fin n) := Finset.univ.filter fun r => ¬rgaLineOccupied ω t (.row, r)
  have hcard_unocc : unoccRows.card = n - t := by
    have himg : (Finset.univ.filter fun r : Fin n => rgaLineOccupied ω t (.row, r)) =
        (rgaBoard ω t).image Prod.fst := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rgaLineOccupied_def,
        Finset.not_disjoint_iff, mem_lineSquares_row, Finset.mem_image]
      exact ⟨fun ⟨q, h1, h2⟩ => ⟨q, h2, h1⟩, fun ⟨q, h1, h2⟩ => ⟨q, h2, h1⟩⟩
    have hcard_occ :
        (Finset.univ.filter fun r : Fin n => rgaLineOccupied ω t (.row, r)).card = t := by
      rw [himg, Finset.card_image_of_injOn (fun _ hp _ hq => htor.isPartialNQueens.inj_fst hp hq),
        card_rgaBoard_of_nonAbort hω ht hno_abort]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun r => rgaLineOccupied ω t (.row, r))
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have htn : t ≤ n := le_trans (le_trans ht hT) (rgaHorizon_le n)
    change _ + unoccRows.card = n at hsum; omega
  have hsum_rows : (rgaAvail ω t).card = ∑ r ∈ unoccRows, rgaLineAvail ω t (.row, r) := by
    have hpart : (rgaAvail ω t).card = ∑ r : Fin n, rgaLineAvail ω t (.row, r) := by
      have h1 : ∀ r : Fin n, rgaLineAvail ω t (.row, r) =
          ((rgaAvail ω t).filter fun q : Board n => q.1 = r).card := fun r => by
        rw [rgaLineAvail_def, availableCountOnLine_def, rgaAvail_def]
        congr 1; ext q; simp [and_comm]
      simp_rw [h1]; rw [← Finset.card_biUnion]
      · congr 1; ext q; simp
      · intro r₁ _ r₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro q h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    rw [hpart]; symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
    simp only [unoccRows, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
    rw [rgaLineAvail_def]
    exact availableCountOnLine_eq_zero_of_occupied ((rgaLineOccupied_def _ _ _).mp hr)
  have hband : ∀ r ∈ unoccRows, |(rgaLineAvail ω t (.row, r) : ℝ) - expectedLineAvail n t| ≤
      rgaEps n t := fun r hr => by
    simp only [unoccRows, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact by_contra fun hgt => (lt_rgaStopTime_iff ht).mp hlt t le_rfl
      ((rgaBadAt_def _ _).mpr ⟨(.row, r), hr, not_le.mp hgt⟩)
  have hnt : ((n - t : ℕ) : ℝ) = (n : ℝ) * rgaProbFrac n t := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (le_trans (le_trans ht hT) (rgaHorizon_le n)), rgaProbFrac_def]; field_simp
  calc |((rgaAvail ω t).card : ℝ) - (n : ℝ) ^ 2 * (rgaProbFrac n t) ^ 4|
      = |∑ r ∈ unoccRows, ((rgaLineAvail ω t (.row, r) : ℝ) - expectedLineAvail n t)| := by
        rw [hsum_rows, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          hcard_unocc, hnt, expectedLineAvail_def]; ring_nf
    _ ≤ ∑ r ∈ unoccRows, |(rgaLineAvail ω t (.row, r) : ℝ) - expectedLineAvail n t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ unoccRows, rgaEps n t := Finset.sum_le_sum hband
    _ = (n : ℝ) * rgaProbFrac n t * rgaEps n t := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_unocc, hnt]

private theorem card_attackers_off_line_bounds {n T : ℕ} {ω : RGATraj n T} {t : ℕ} (ht : t ≤ T)
    (hlt : t < rgaStopTime ω) {ℓ : Line n} {p : Board n}
    (hpℓ : p ∈ lineSquares n ℓ) (hpA : p ∈ rgaAvail ω t) :
    let attackers := (rgaAvail ω t \ lineSquares n ℓ).filter fun q => ShareLine p q
    |((attackers.card : ℝ) - 3 * expectedLineAvail n t)| ≤ 3 * rgaEps n t + 12 := by
  intro attackers
  let otherLines := (linesOfSquare p).erase ℓ
  have hcard_other : otherLines.card = 3 := by
    rw [Finset.card_erase_of_mem (mem_lineSquares_iff_mem_linesOfSquare.mp hpℓ), card_linesOfSquare]
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, h12, h13, h23, h3eq⟩ := Finset.card_eq_three.mp hcard_other
  let B : Line n → Finset (Board n) :=
    fun ℓ' => (lineSquares n ℓ' ∩ rgaAvail ω t) \ lineSquares n ℓ
  have h1m : ℓ₁ ∈ otherLines := by rw [h3eq]; simp
  have h2m : ℓ₂ ∈ otherLines := by rw [h3eq]; simp
  have h3m : ℓ₃ ∈ otherLines := by rw [h3eq]; simp
  have hcov : attackers = B ℓ₁ ∪ B ℓ₂ ∪ B ℓ₃ := by
    ext q; simp only [attackers, B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_inter]
    constructor
    · rintro ⟨⟨hqA, hqnotℓ⟩, hshare⟩
      obtain ⟨ℓ', hpℓ', hqℓ'⟩ := (shareLine_iff_exists_line p q).mp hshare
      have hℓ' : ℓ' ∈ otherLines := Finset.mem_erase.mpr
        ⟨fun h => hqnotℓ (h ▸ hqℓ'), mem_lineSquares_iff_mem_linesOfSquare.mp hpℓ'⟩
      rw [h3eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hℓ'
      rcases hℓ' with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨⟨hqℓ', hqA⟩, hqnotℓ⟩)
      · exact Or.inl (Or.inr ⟨⟨hqℓ', hqA⟩, hqnotℓ⟩)
      · exact Or.inr ⟨⟨hqℓ', hqA⟩, hqnotℓ⟩
    · rintro ((⟨⟨hqℓ', hqA⟩, hqnotℓ⟩ | ⟨⟨hqℓ', hqA⟩, hqnotℓ⟩) | ⟨⟨hqℓ', hqA⟩, hqnotℓ⟩)
      · exact ⟨⟨hqA, hqnotℓ⟩, (shareLine_iff_exists_line p q).mpr
          ⟨ℓ₁, mem_lineSquares_iff_mem_linesOfSquare.mpr (Finset.mem_erase.mp h1m).2, hqℓ'⟩⟩
      · exact ⟨⟨hqA, hqnotℓ⟩, (shareLine_iff_exists_line p q).mpr
          ⟨ℓ₂, mem_lineSquares_iff_mem_linesOfSquare.mpr (Finset.mem_erase.mp h2m).2, hqℓ'⟩⟩
      · exact ⟨⟨hqA, hqnotℓ⟩, (shareLine_iff_exists_line p q).mpr
          ⟨ℓ₃, mem_lineSquares_iff_mem_linesOfSquare.mpr (Finset.mem_erase.mp h3m).2, hqℓ'⟩⟩
  have hB_int : ∀ a b : Line n, a ∈ otherLines → b ∈ otherLines → a ≠ b →
      (B a ∩ B b).card ≤ 1 := fun a b ha hb hab => by
    have hpa := mem_lineSquares_iff_mem_linesOfSquare.mpr (Finset.mem_erase.mp ha).2
    have hpb := mem_lineSquares_iff_mem_linesOfSquare.mpr (Finset.mem_erase.mp hb).2
    have hsub : B a ∩ B b ⊆ (lineSquares n a ∩ lineSquares n b).erase p := fun q hq => by
      simp only [B, Finset.mem_inter, Finset.mem_sdiff] at hq ⊢
      exact Finset.mem_erase.mpr
        ⟨fun h => hq.1.2 (h ▸ hpℓ), Finset.mem_inter.mpr ⟨hq.1.1.1, hq.2.1.1⟩⟩
    have := (Finset.card_le_card hsub).trans
      (Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hpa, hpb⟩)).le
    have := card_inter_lineSquares_le hab; omega
  have hu1 := Finset.card_union_add_card_inter (B ℓ₁) (B ℓ₂)
  have hu2 := Finset.card_union_add_card_inter (B ℓ₁ ∪ B ℓ₂) (B ℓ₃)
  have hi3 : ((B ℓ₁ ∪ B ℓ₂) ∩ B ℓ₃).card ≤ 2 := by
    have hsub3 : (B ℓ₁ ∪ B ℓ₂) ∩ B ℓ₃ ⊆ (B ℓ₁ ∩ B ℓ₃) ∪ (B ℓ₂ ∩ B ℓ₃) := fun q hq => by
      simp only [Finset.mem_inter, Finset.mem_union] at hq ⊢; tauto
    have := hB_int ℓ₁ ℓ₃ h1m h3m h13; have := hB_int ℓ₂ ℓ₃ h2m h3m h23
    exact (Finset.card_le_card hsub3).trans ((Finset.card_union_le _ _).trans (by omega))
  have hi12 := hB_int ℓ₁ ℓ₂ h1m h2m h12
  have hB_ge : ∀ ℓ' ∈ otherLines, rgaLineAvail ω t ℓ' ≤ (B ℓ').card + 2 := fun ℓ' hℓ' => by
    have h1 : rgaLineAvail ω t ℓ' =
        (B ℓ').card + ((lineSquares n ℓ' ∩ rgaAvail ω t) ∩ lineSquares n ℓ).card := by
      rw [rgaLineAvail_def, availableCountOnLine_def]; dsimp [B]; rw [rgaAvail_def]
      exact (Finset.card_sdiff_add_card_inter _ _).symm
    have h2 : ((lineSquares n ℓ' ∩ rgaAvail ω t) ∩ lineSquares n ℓ).card ≤ 2 :=
      (Finset.card_le_card (fun q hq => Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hq).1).1, (Finset.mem_inter.mp hq).2⟩)).trans
        (card_inter_lineSquares_le (Finset.mem_erase.mp hℓ').1)
    omega
  have hB_le : ∀ ℓ' : Line n, (B ℓ').card ≤ rgaLineAvail ω t ℓ' := fun ℓ' => by
    rw [rgaLineAvail_def, availableCountOnLine_def]; dsimp [B]; rw [rgaAvail_def]
    exact Finset.card_le_card Finset.sdiff_subset
  have hsum_eq : ∑ ℓ' ∈ otherLines, rgaLineAvail ω t ℓ' =
      rgaLineAvail ω t ℓ₁ + rgaLineAvail ω t ℓ₂ + rgaLineAvail ω t ℓ₃ := by
    rw [h3eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]; ring
  have hub_card : attackers.card ≤ ∑ ℓ' ∈ otherLines, rgaLineAvail ω t ℓ' := by
    rw [hcov, hsum_eq]; have := hB_le ℓ₁; have := hB_le ℓ₂; have := hB_le ℓ₃; omega
  have hlb_card : ∑ ℓ' ∈ otherLines, rgaLineAvail ω t ℓ' ≤ attackers.card + 12 := by
    rw [hcov, hsum_eq]; have := hB_ge ℓ₁ h1m; have := hB_ge ℓ₂ h2m; have := hB_ge ℓ₃ h3m; omega
  have hsum_band : |((∑ ℓ' ∈ otherLines, rgaLineAvail ω t ℓ' : ℕ) : ℝ) -
      3 * expectedLineAvail n t| ≤ 3 * rgaEps n t := by
    have h3 : (3 : ℝ) * expectedLineAvail n t = ∑ _ ∈ otherLines, expectedLineAvail n t := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard_other]; norm_num
    rw [Nat.cast_sum, h3, ← Finset.sum_sub_distrib]
    calc |∑ ℓ' ∈ otherLines, ((rgaLineAvail ω t ℓ' : ℝ) - expectedLineAvail n t)|
        ≤ ∑ ℓ' ∈ otherLines, |(rgaLineAvail ω t ℓ' : ℝ) - expectedLineAvail n t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ otherLines, rgaEps n t := Finset.sum_le_sum fun ℓ' hℓ' => by
          have hunocc : ¬rgaLineOccupied ω t ℓ' := by
            rw [rgaLineOccupied_def, not_not]
            rw [rgaAvail_def] at hpA
            exact (mem_availablePositions_iff_disjoint_lines.mp hpA) ℓ'
              (Finset.mem_erase.mp hℓ').2
          exact by_contra fun hgt =>
            (lt_rgaStopTime_iff ht).mp hlt t le_rfl
              ((rgaBadAt_def _ _).mpr ⟨ℓ', hunocc, not_le.mp hgt⟩)
      _ = 3 * rgaEps n t := by rw [Finset.sum_const, nsmul_eq_mul, hcard_other]; norm_num
  have hub' : (attackers.card : ℝ) ≤ ((∑ ℓ' ∈ otherLines, rgaLineAvail ω t ℓ' : ℕ) : ℝ) := by
    exact_mod_cast hub_card
  have hlb' : ((∑ ℓ' ∈ otherLines, rgaLineAvail ω t ℓ' : ℕ) : ℝ) ≤ (attackers.card : ℝ) + 12 := by
    exact_mod_cast hlb_card
  rw [abs_le] at hsum_band ⊢; exact ⟨by linarith, by linarith⟩

private theorem real_drift_alg_nonpos {n p s ε A B L Sdiff sStep epsStep sumAtt sgn : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) (hε4 : 4 ≤ ε) (hB_nn : 0 ≤ B)
    (hs : s = n * p ^ 3) (hn_pos : 0 < n) (hnp4 : 4 ≤ n * p) (hεs : ε ≤ s / 10000)
    (hB_eq : B = A - L) (hA : |A - n ^ 2 * p ^ 4| ≤ n * p * ε)
    (hL : |L - s| ≤ ε) (hSdiff : Sdiff = -sumAtt) (hatt : |sumAtt - L * (3 * s)| ≤ L * (4 * ε))
    (hsStep : |sStep + 3 * p ^ 2| ≤ 4 / n) (h4n : 4 / n ≤ ε / (n * p))
    (hepsStep : (49 / 2 : ℝ) * (ε / (n * p)) ≤ epsStep / 2) (hsgn : |sgn| = 1) :
    sgn * (Sdiff - B * sStep) - B * (epsStep / 2) ≤ 0 := by
  have hs_pos : 0 < s := by rw [hs]; positivity
  have hp2 : p ^ 2 ≤ 1 := by
    rw [sq]; exact (mul_le_mul_of_nonneg_left hp1 hp.le).trans (by linarith)
  have hL_le : L ≤ (5 / 4 : ℝ) * s := by rw [abs_le] at hL; linarith
  have hB_band : |B - n ^ 2 * p ^ 4| ≤ 2 * n * p * ε := by
    rw [hB_eq]; rw [abs_le] at hA hL ⊢
    have hnp_nn : 0 ≤ n * p := by positivity
    have hs_np : s ≤ n * p := by
      calc s = n * p * p ^ 2 := by rw [hs]; ring
        _ ≤ n * p * 1 := mul_le_mul_of_nonneg_left hp2 hnp_nn
        _ = n * p := mul_one _
    have := mul_le_mul_of_nonneg_left hε4 hnp_nn
    have := mul_le_mul_of_nonneg_right hnp4 hε.le; exact ⟨by linarith, by linarith⟩
  have ht1 : |sumAtt - L * (3 * s)| ≤ 5 * s * ε :=
    hatt.trans (by linarith [mul_le_mul_of_nonneg_right hL_le (by positivity : 0 ≤ 4 * ε)])
  have ht2 : |L * (3 * s) - 3 * s ^ 2| ≤ 3 * s * ε := by
    rw [show L * (3 * s) - 3 * s ^ 2 = (L - s) * (3 * s) by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 3 * s)]
    linarith [mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ 3 * s)]
  have ht3 : |3 * s ^ 2 - 3 * p ^ 2 * B| ≤ 6 * s * ε := by
    rw [show 3 * s ^ 2 - 3 * p ^ 2 * B = -(3 * p ^ 2 * (B - n ^ 2 * p ^ 4)) by rw [hs]; ring,
      abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * p ^ 2)]
    exact (mul_le_mul_of_nonneg_left hB_band (by positivity)).trans_eq (by rw [hs]; ring)
  have htri : |Sdiff + 3 * p ^ 2 * B| ≤ 14 * s * ε := by
    rw [hSdiff, show -sumAtt + 3 * p ^ 2 * B = -(((sumAtt - L * (3 * s)) +
      (L * (3 * s) - 3 * s ^ 2)) + (3 * s ^ 2 - 3 * p ^ 2 * B)) by ring, abs_neg]
    have h1 := abs_add_le ((sumAtt - L * (3 * s)) + (L * (3 * s) - 3 * s ^ 2))
      (3 * s ^ 2 - 3 * p ^ 2 * B)
    have h2 := abs_add_le (sumAtt - L * (3 * s)) (L * (3 * s) - 3 * s ^ 2); linarith
  have hB_lb : (14 / 15 : ℝ) * (n ^ 2 * p ^ 4) ≤ B := by
    rw [abs_le] at hB_band
    have h1 : 2 * n * p * ε ≤ (1 / 15 : ℝ) * (n ^ 2 * p ^ 4) := by
      calc 2 * n * p * ε ≤ 2 * n * p * (s / 10000) := mul_le_mul_of_nonneg_left hεs (by positivity)
        _ = (1 / 5000 : ℝ) * (n ^ 2 * p ^ 4) := by rw [hs]; ring
        _ ≤ (1 / 15 : ℝ) * (n ^ 2 * p ^ 4) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have h14_15 : 14 * s * ε ≤ 15 * B * (ε / (n * p)) := by
    rw [← show 15 * ((14 / 15 : ℝ) * (n ^ 2 * p ^ 4)) * (ε / (n * p)) = 14 * s * ε by
      rw [hs]; field_simp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_lb (by norm_num)) (by positivity)
  have hmain : |sgn * (Sdiff - B * sStep)| ≤ B * (16 * (ε / (n * p))) := by
    rw [show Sdiff - B * sStep = (Sdiff + 3 * p ^ 2 * B) - B * (sStep + 3 * p ^ 2) by ring,
      abs_mul, hsgn, one_mul]
    have h_abs : |(Sdiff + 3 * p ^ 2 * B) - B * (sStep + 3 * p ^ 2)| ≤
        |Sdiff + 3 * p ^ 2 * B| + B * |sStep + 3 * p ^ 2| :=
      (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hB_nn])
    have := mul_le_mul_of_nonneg_left hsStep hB_nn
    have := mul_le_mul_of_nonneg_left h4n hB_nn; linarith
  have := (le_abs_self (sgn * (Sdiff - B * sStep))).trans hmain
  have := mul_le_mul_of_nonneg_left hepsStep hB_nn
  have := mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ ε / (n * p) by positivity] :
    16 * (ε / (n * p)) ≤ 49 / 2 * (ε / (n * p))) hB_nn
  linarith

private theorem oneStep_drift_nonpos {n T t : ℕ} (hn : IsLargeRGAN n) (hT : T ≤ rgaHorizon n)
    (ht : t < T) (ℓ : Line n) {ω : RGATraj n T} (hω : IsValidRGATraj ω)
    (hlt : t < rgaStopTime ω) (hunocc : ¬rgaLineOccupied ω t ℓ) (sgn : ℝ) (hsgn : |sgn| = 1) :
    let B := rgaAvail ω t \ lineSquares n ℓ
    ∑ q ∈ B, (sgn * (((availableCountOnLine (insert q (rgaBoard ω t)) ℓ : ℝ) -
        (rgaLineAvail ω t ℓ : ℝ)) - (expectedLineAvail n (t + 1) - expectedLineAvail n t)) -
      (rgaEps n (t + 1) - rgaEps n t) / 2) ≤ 0 := by
  intro B
  have hn1 : 1 ≤ n := by have := ((isLargeRGAN_def n).mp hn).1; omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have ht_le_T := ht.le; have ht_lt_H := lt_of_lt_of_le ht hT; have ht_le_H := ht_lt_H.le
  have hp_pos := rgaProbFrac_pos_of_le_horizon hn1 ht_le_H
  have hp_le := rgaProbFrac_le_one n t
  have heps_pos := rgaEps_pos_of_le_horizon hn1 ht_le_H
  have hS_band : |(rgaLineAvail ω t ℓ : ℝ) - expectedLineAvail n t| ≤ rgaEps n t :=
    by_contra fun hgt => (lt_rgaStopTime_iff ht_le_T).mp hlt t le_rfl
      ((rgaBadAt_def _ _).mpr ⟨ℓ, hunocc, not_le.mp hgt⟩)
  have hA_band := abs_card_rgaAvail_sub_le hn hT hω ht_le_T hlt
  let L_avail : Finset (Board n) := lineSquares n ℓ ∩ rgaAvail ω t
  have hL_card : L_avail.card = rgaLineAvail ω t ℓ := by
    dsimp [L_avail]; rw [rgaLineAvail_def, availableCountOnLine_def, rgaAvail_def]
  have hdouble :
      ∑ q ∈ B, ((availableCountOnLine (insert q (rgaBoard ω t)) ℓ : ℝ) -
          (rgaLineAvail ω t ℓ : ℝ)) =
        - ∑ p_sq ∈ L_avail, ((B.filter fun q => ShareLine p_sq q).card : ℝ) := by
    have hq_elim : ∀ q ∈ B,
        (availableCountOnLine (insert q (rgaBoard ω t)) ℓ : ℝ) - (rgaLineAvail ω t ℓ : ℝ) =
          -((L_avail.filter fun p_sq => ShareLine p_sq q).card : ℝ) := fun q _ => by
      have hsub : lineSquares n ℓ ∩ availablePositions (insert q (rgaBoard ω t)) =
          L_avail.filter fun p_sq => ¬ShareLine p_sq q := by
        ext p_sq; simp only [L_avail, rgaAvail_def, Finset.mem_inter, Finset.mem_filter,
          mem_availablePositions_iff, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun r hr => h2 r (Or.inr hr)⟩, h2 q (Or.inl rfl)⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun r hr => hr.elim (· ▸ h3) (h2 r)⟩⟩
      have hsum_card : ((L_avail.filter fun p_sq => ShareLine p_sq q).card : ℝ) +
          ((L_avail.filter fun p_sq => ¬ShareLine p_sq q).card : ℝ) = (L_avail.card : ℝ) := by
        exact_mod_cast Finset.card_filter_add_card_filter_not
          (s := L_avail) (p := fun p_sq => ShareLine p_sq q)
      rw [availableCountOnLine_def, hsub, ← hL_card]; linarith
    rw [Finset.sum_congr rfl hq_elim, Finset.sum_neg_distrib]; congr 1
    simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hB_card : (B.card : ℝ) = ((rgaAvail ω t).card : ℝ) - (rgaLineAvail ω t ℓ : ℝ) := by
    have hcard : B.card + L_avail.card = (rgaAvail ω t).card := by
      simpa [B, L_avail, Finset.inter_comm] using
        Finset.card_sdiff_add_card_inter (rgaAvail ω t) (lineSquares n ℓ)
    rw [hL_card] at hcard
    have : (B.card : ℝ) + (rgaLineAvail ω t ℓ : ℝ) = ((rgaAvail ω t).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hs_pos : 0 < expectedLineAvail n t := by rw [expectedLineAvail_def]; positivity
  have hε_le_s : rgaEps n t ≤ expectedLineAvail n t / 10000 := by
    have := (div_le_iff₀ hs_pos).mp (eps_div_expected_le hn ht_le_H); linarith
  have h12_le_eps : (12 : ℝ) ≤ rgaEps n t := by
    have hle := ((isLargeRGAN_def n).mp hn).2.1
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hn_pos.le,
      inv_le_comm₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num : (0 : ℝ) < 1 / 100)] at hle
    norm_num at hle
    have hhalf := hle.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
      (by norm_num : (1 : ℝ) / 2 ≤ 51 / 100))
    have hp50 : (1 : ℝ) ≤ ((rgaProbFrac n t) ^ 50)⁻¹ :=
      (one_le_inv₀ (pow_pos hp_pos 50)).mpr (pow_le_one₀ hp_pos.le hp_le)
    rw [rgaEps_def]; nlinarith
  have hsum_att_band : |∑ p_sq ∈ L_avail, ((B.filter fun q => ShareLine p_sq q).card : ℝ) -
        (rgaLineAvail ω t ℓ : ℝ) * (3 * expectedLineAvail n t)| ≤
      (rgaLineAvail ω t ℓ : ℝ) * (4 * rgaEps n t) := by
    rw [show (rgaLineAvail ω t ℓ : ℝ) * (3 * expectedLineAvail n t) =
        ∑ _ ∈ L_avail, (3 * expectedLineAvail n t) by
      rw [Finset.sum_const, nsmul_eq_mul, hL_card], ← Finset.sum_sub_distrib]
    calc |∑ p_sq ∈ L_avail,
            (((B.filter fun q => ShareLine p_sq q).card : ℝ) - 3 * expectedLineAvail n t)|
        ≤ ∑ p_sq ∈ L_avail,
            |((B.filter fun q => ShareLine p_sq q).card : ℝ) - 3 * expectedLineAvail n t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ L_avail, (4 * rgaEps n t) := Finset.sum_le_sum fun p_sq hp_sq => by
          have := card_attackers_off_line_bounds ht_le_T hlt
            (Finset.mem_inter.mp hp_sq).1 (Finset.mem_inter.mp hp_sq).2
          linarith
      _ = (rgaLineAvail ω t ℓ : ℝ) * (4 * rgaEps n t) := by
          rw [Finset.sum_const, nsmul_eq_mul, hL_card]
  have hnp : 10000 ≤ (n : ℝ) * rgaProbFrac n t := by
    have := inv_n_mul_p_le hn ht_le_H; rw [inv_le_iff_one_le_mul₀ (mul_pos hn_pos hp_pos)] at this
    linarith
  have h4n_le : (4 : ℝ) / n ≤ rgaEps n t / ((n : ℝ) * rgaProbFrac n t) :=
    (div_le_div_of_nonneg_right (by norm_num) hn_pos.le).trans
      (twenty_div_n_le_eps_div_np hn ht_le_H)
  have heps_lb : (49 / 2 : ℝ) * (rgaEps n t / ((n : ℝ) * rgaProbFrac n t)) ≤
      (rgaEps n (t + 1) - rgaEps n t) / 2 := by
    have h := (rgaEps_step_bounds hn ht_lt_H).1
    rw [show 49 * rgaEps n t / ((n : ℝ) * rgaProbFrac n t) =
      49 * (rgaEps n t / ((n : ℝ) * rgaProbFrac n t)) by ring] at h
    linarith
  have hsum_c : ∀ c : ℝ, ∑ _ ∈ B, c = (B.card : ℝ) * c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [show ∑ q ∈ B, (sgn * (((availableCountOnLine (insert q (rgaBoard ω t)) ℓ : ℝ) -
        (rgaLineAvail ω t ℓ : ℝ)) - (expectedLineAvail n (t + 1) - expectedLineAvail n t)) -
      (rgaEps n (t + 1) - rgaEps n t) / 2) =
      sgn * ((∑ q ∈ B, ((availableCountOnLine (insert q (rgaBoard ω t)) ℓ : ℝ) -
          (rgaLineAvail ω t ℓ : ℝ))) -
        (B.card : ℝ) * (expectedLineAvail n (t + 1) - expectedLineAvail n t)) -
      (B.card : ℝ) * ((rgaEps n (t + 1) - rgaEps n t) / 2) by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_c]]
  exact real_drift_alg_nonpos hp_pos hp_le heps_pos (by linarith) (Nat.cast_nonneg _)
    (expectedLineAvail_def n t) hn_pos (by linarith) hε_le_s hB_card hA_band hS_band hdouble
    hsum_att_band (abs_expectedLineAvail_step_sub hn1 ht_le_H) h4n_le heps_lb hsgn

private theorem supermartingale_shiftedSignedProc {n T : ℕ} (sgn : ℝ) (hsgn : |sgn| = 1)
    (hn : IsLargeRGAN n) (hT : T ≤ rgaHorizon n) (ℓ : Line n) :
    Supermartingale (shiftedSignedProc (n := n) (T := T) sgn ℓ)
      (rgaFiltration n T) (rgaMeasure n T) := by
  have _ := discreteMeasurableSpace_rgaTraj n T
  refine supermartingale_nat (fun t => stronglyMeasurable_rgaFiltration_iff
      fun _ _ h => shiftedSignedProc_eq_of_prefixProj_eq sgn ℓ t h)
    (fun _ => Integrable.of_finite) fun t => ?_
  by_cases ht : t < T
  · have hcond := condExp_rgaMeasure_eq_full ht (shiftedSignedProc sgn ℓ (t + 1))
      (stronglyMeasurable_rgaFiltration_iff fun _ _ h =>
        shiftedSignedProc_eq_of_prefixProj_eq sgn ℓ (t + 1) h)
    filter_upwards [ae_isValidRGATraj n T, hcond] with ω hω hcond_ω
    rw [hcond_ω]
    have hproj_fn : ∀ x, rgaPrefixProj t (Function.update ω ⟨t, ht⟩ x) = rgaPrefixProj t ω :=
      fun x => by
        funext i; have hne : (⟨i.1, lt_of_lt_of_le i.2 (min_le_right _ _)⟩ : Fin T) ≠ ⟨t, ht⟩ := by
          have := lt_of_lt_of_le i.isLt (min_le_left _ _)
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [rgaPrefixProj_def, Function.update_of_ne hne]
    by_cases hA : (rgaAvail ω t).Nonempty
    · rw [ite_eq_left hA]
      by_cases hact : t < rgaStopTime ω ∧ ¬rgaLineOccupied ω t ℓ
      · rcases hact with ⟨hlt, hunocc⟩
        have hstop_t : t ≤ rgaLineStopTime ω ℓ :=
          (le_rgaLineStopTime_iff ht.le).mpr ⟨hlt.le, hunocc⟩
        rw [inv_mul_le_iff₀ (by exact_mod_cast hA.card_pos)]
        suffices hsub : ∑ q ∈ rgaAvail ω t,
            (shiftedSignedProc sgn ℓ (t + 1) (Function.update ω ⟨t, ht⟩ (some q)) -
              shiftedSignedProc sgn ℓ t ω) ≤ 0 by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsub; linarith
        have hterm : ∀ q ∈ rgaAvail ω t,
            shiftedSignedProc sgn ℓ (t + 1) (Function.update ω ⟨t, ht⟩ (some q)) -
              shiftedSignedProc sgn ℓ t ω =
            if q ∈ lineSquares n ℓ then 0 else
              sgn * (((availableCountOnLine (insert q (rgaBoard ω t)) ℓ : ℝ) -
                  (rgaLineAvail ω t ℓ : ℝ)) -
                  (expectedLineAvail n (t + 1) - expectedLineAvail n t)) -
                (rgaEps n (t + 1) - rgaEps n t) / 2 := fun q _ => by
          let ω' := Function.update ω ⟨t, ht⟩ (some q); have hproj_eq := hproj_fn (some q)
          have hbd_t := rgaBoard_eq_of_prefixProj_eq hproj_eq
          have hbd_t1 : rgaBoard ω' (t + 1) = insert q (rgaBoard ω t) := by
            rw [rgaBoard_succ ω' ht, hbd_t]; simp [ω', Finset.union_comm]
          have hX_t := shiftedSignedProc_eq_of_prefixProj_eq sgn ℓ t hproj_eq
          have hlt' : t < rgaStopTime ω' := (lt_rgaStopTime_iff ht.le).mpr fun s hs =>
            mt (rgaBadAt_iff_of_prefixProj_eq hs hproj_eq).mp
              ((lt_rgaStopTime_iff ht.le).mp hlt s hs)
          split_ifs with hqℓ
          · have hnot : ¬(t + 1 ≤ rgaLineStopTime ω' ℓ) := by
              rw [succ_le_rgaLineStopTime_iff ht]
              exact fun h => h.2 ((rgaLineOccupied_def _ _ _).mpr
                (Finset.not_disjoint_iff.mpr ⟨q, hqℓ, hbd_t1 ▸ Finset.mem_insert_self _ _⟩))
            rw [shiftedSignedProc_succ, ite_eq_right hnot, hX_t, sub_self]
          · have hunocc' : ¬rgaLineOccupied ω' (t + 1) ℓ := by
              rw [rgaLineOccupied_def] at hunocc ⊢
              rw [hbd_t1, not_not, Finset.disjoint_insert_right]
              exact ⟨hqℓ, not_not.mp hunocc⟩
            have hle' := (succ_le_rgaLineStopTime_iff ht).mpr ⟨hlt', hunocc'⟩
            rw [shiftedSignedProc_eq_of_le sgn ℓ hle',
              shiftedSignedProc_eq_of_le sgn ℓ hstop_t, rgaLineAvail_def, hbd_t1]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add,
          ← Finset.sdiff_eq_filter]
        exact oneStep_drift_nonpos hn hT ht ℓ hω hlt hunocc sgn hsgn
      · have hfreeze : ∀ q ∈ rgaAvail ω t,
            shiftedSignedProc sgn ℓ (t + 1) (Function.update ω ⟨t, ht⟩ (some q)) =
              shiftedSignedProc sgn ℓ t ω := fun q _ => by
          let ω' := Function.update ω ⟨t, ht⟩ (some q); have hproj_eq := hproj_fn (some q)
          have hnot : ¬(t + 1 ≤ rgaLineStopTime ω' ℓ) := by
            rw [succ_le_rgaLineStopTime_iff ht]; rintro ⟨hlt', hunocc'⟩; apply hact
            refine ⟨(lt_rgaStopTime_iff ht.le).mpr fun s hs =>
              mt (rgaBadAt_iff_of_prefixProj_eq hs hproj_eq).mpr
                ((lt_rgaStopTime_iff ht.le).mp hlt' s hs),
              fun hocc => hunocc' (rgaLineOccupied_mono (Nat.le_succ t)
                ((rgaLineOccupied_def _ _ _).mpr ?_))⟩
            rw [rgaBoard_eq_of_prefixProj_eq hproj_eq]
            exact (rgaLineOccupied_def _ _ _).mp hocc
          rw [shiftedSignedProc_succ, ite_eq_right hnot,
            shiftedSignedProc_eq_of_prefixProj_eq sgn ℓ t hproj_eq]
        rw [Finset.sum_congr rfl hfreeze, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by exact_mod_cast hA.card_ne_zero), one_mul]
    · rw [ite_eq_right hA]
      let ω' := Function.update ω ⟨t, ht⟩ none; have hproj_eq := hproj_fn none
      have hnot : ¬(t + 1 ≤ rgaLineStopTime ω' ℓ) := by
        rw [succ_le_rgaLineStopTime_iff ht]; rintro ⟨hlt', _⟩
        have hlt_w : t < rgaStopTime ω := (lt_rgaStopTime_iff ht.le).mpr fun s hs =>
          mt (rgaBadAt_iff_of_prefixProj_eq hs hproj_eq).mpr
            ((lt_rgaStopTime_iff ht.le).mp hlt' s hs)
        have hA_band := abs_card_rgaAvail_sub_le hn hT hω ht.le hlt_w
        have hn1 : 1 ≤ n := by have := ((isLargeRGAN_def n).mp hn).1; omega
        have ht_le_H := (lt_of_lt_of_le ht hT).le
        have hp_pos := rgaProbFrac_pos_of_le_horizon hn1 ht_le_H
        have hexp_pos : 0 < expectedLineAvail n t := by rw [expectedLineAvail_def]; positivity
        have heps_lt : rgaEps n t ≤ expectedLineAvail n t / 10000 := by
          have := (div_le_iff₀ hexp_pos).mp (eps_div_expected_le hn ht_le_H); linarith
        rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty, Nat.cast_zero, zero_sub,
          abs_neg, abs_of_pos (by positivity)] at hA_band
        have hnp_eps : (n : ℝ) * rgaProbFrac n t * rgaEps n t ≤
            ((n : ℝ) ^ 2 * (rgaProbFrac n t) ^ 4) / 10000 :=
          (mul_le_mul_of_nonneg_left heps_lt (by positivity)).trans_eq
            (by rw [expectedLineAvail_def]; ring)
        linarith [show 0 < (n : ℝ) ^ 2 * (rgaProbFrac n t) ^ 4 by positivity]
      rw [shiftedSignedProc_succ, ite_eq_right hnot,
        shiftedSignedProc_eq_of_prefixProj_eq sgn ℓ t hproj_eq]
  · have heq : shiftedSignedProc (n := n) (T := T) sgn ℓ (t + 1) = shiftedSignedProc sgn ℓ t :=
      funext fun ω => by
        rw [shiftedSignedProc_succ, ite_eq_right (by have := rgaLineStopTime_le ω ℓ; omega)]
    have _ : IsFiniteMeasure ((rgaMeasure n T).trim ((rgaFiltration n T).le t)) := inferInstance
    rw [heq, condExp_of_stronglyMeasurable ((rgaFiltration n T).le t)
      (stronglyMeasurable_rgaFiltration_iff fun _ _ h =>
        shiftedSignedProc_eq_of_prefixProj_eq sgn ℓ t h)
      Integrable.of_finite]

/-- Supermartingale property for `shiftedUpperProc`. -/
theorem supermartingale_shiftedUpperProc {n T : ℕ} (hn : IsLargeRGAN n) (hT : T ≤ rgaHorizon n)
    (ℓ : Line n) :
    Supermartingale (shiftedUpperProc (n := n) (T := T) ℓ)
      (rgaFiltration n T) (rgaMeasure n T) := by
  rw [show shiftedUpperProc (n := n) (T := T) ℓ = shiftedSignedProc 1 ℓ from
    funext fun _ => funext fun _ => shiftedUpperProc_def _ _ _]
  exact supermartingale_shiftedSignedProc 1 (by norm_num) hn hT ℓ

/-- Supermartingale property for `shiftedLowerProc`. -/
theorem supermartingale_shiftedLowerProc {n T : ℕ} (hn : IsLargeRGAN n) (hT : T ≤ rgaHorizon n)
    (ℓ : Line n) :
    Supermartingale (shiftedLowerProc (n := n) (T := T) ℓ)
      (rgaFiltration n T) (rgaMeasure n T) := by
  rw [show shiftedLowerProc (n := n) (T := T) ℓ = shiftedSignedProc (-1) ℓ from
    funext fun _ => funext fun _ => shiftedLowerProc_def _ _ _]
  exact supermartingale_shiftedSignedProc (-1) (by norm_num) hn hT ℓ

end Papers.arxiv_2105_11431

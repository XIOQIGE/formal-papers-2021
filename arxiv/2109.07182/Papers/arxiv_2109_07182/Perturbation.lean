module

public import Papers.arxiv_2109_07182.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Analysis.Polynomial.RootLocation
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Root-Counting Perturbation Toolkit

This module provides reusable analytic and algebraic perturbation lemmas for univariate real
polynomials:

- `realizes_of_bounds`: deducing full realization `Realizes a σ pos neg` (including simplicity of
  all real roots) from a root-count upper bound `P.roots.card ≤ pos + neg` together with `pos`
  distinct positive roots and `neg` distinct negative roots.
- `exists_small_perturbation_nonreal_ge` and `exists_small_perturbation_roots_le`: Rouché-based
  persistence of non-real complex roots under small perturbations $P_0 + t R$, yielding the upper
  bound $(P_0 + t R).\mathrm{roots}.\mathrm{card} \le k$.
- `exists_small_perturbation_nonreal_ge_of_double_barrier`: persistence of non-real roots when an
  even-order real root $x_0$ of $P_0$ is lifted off the real axis by $t R$ with $P_0 \le 0$ near
  $x_0$ and $R(x_0) < 0$.
- IVT root-existence lemmas for sign changes (`exists_root_Ioo_of_mul_neg`,
  `exists_small_perturbation_root_Ioo`) and double-root splittings
  (`exists_small_perturbation_two_roots_of_lt`, `exists_small_perturbation_two_roots_of_gt`).
- Coefficient sign-pattern preservation helpers (`exists_small_perturbation_hasSignPattern`,
  `exists_small_add_poly_hasSignPattern`).

## Source correspondence

- `disconnect.tex` (`arXiv:2109.07182`):
  Sections 3–5 (`\label{secprtmbasic}`, `\label{secprtm21}`, `\label{secprtmD}`).
-/

namespace Papers.arxiv_2109_07182

open Polynomial Metric Set

public section

/-! ### Realizability from root bounds and root witnesses -/

private lemma multiset_card_eq_countP_pos_add_not_pos (s : Multiset ℝ) :
    s.card = s.countP (0 < ·) + s.countP (· ≤ 0) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.card_cons, Multiset.countP_cons]
    by_cases ha : 0 < a
    · simp [ha, not_le.mpr ha]
      omega
    · simp [ha, not_lt.mp ha]
      omega

/-- If `P ≠ 0` and `P.eval 0 ≠ 0`, then `P.roots.card = posRoots P + negRoots P`. -/
theorem roots_card_eq_posRoots_add_negRoots {P : ℝ[X]} (hP : P ≠ 0) (h0 : P.eval 0 ≠ 0) :
    P.roots.card = posRoots P + negRoots P := by
  rw [posRoots_def, negRoots_def, multiset_card_eq_countP_pos_add_not_pos P.roots]
  congr 1
  rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
  congr 1
  rw [Multiset.ext]
  intro r
  by_cases hr0 : r = 0
  · subst hr0
    have hnotMem : (0 : ℝ) ∉ P.roots := fun hm ↦ h0 ((mem_roots hP).mp hm)
    simp [Multiset.count_eq_zero.mpr hnotMem]
  · have hiff : r ≤ 0 ↔ r < 0 :=
      ⟨fun hle ↦ lt_of_le_of_ne hle hr0, fun hlt ↦ hlt.le⟩
    by_cases hlt : r < 0
    · simp only [Multiset.count_filter, hiff, hlt, ↓reduceIte]
    · simp only [Multiset.count_filter, hiff, hlt, ↓reduceIte]

/-- If `P ≠ 0` and `P.roots.card ≤ pos + neg` while `P` admits `pos` distinct positive roots and
`neg` distinct negative roots, then `P` has no multiple real roots and exact counts `pos`, `neg`. -/
theorem simple_and_counts_of_bounds {P : ℝ[X]} (hP : P ≠ 0) (h0 : P.eval 0 ≠ 0)
    {pos neg : ℕ} (hcard : P.roots.card ≤ pos + neg)
    (Spos : Finset ℝ) (hSpos_card : Spos.card = pos)
    (hSpos : ∀ r ∈ Spos, 0 < r ∧ P.IsRoot r)
    (Sneg : Finset ℝ) (hSneg_card : Sneg.card = neg)
    (hSneg : ∀ r ∈ Sneg, r < 0 ∧ P.IsRoot r) :
    (∀ r : ℝ, P.rootMultiplicity r ≤ 1) ∧ posRoots P = pos ∧ negRoots P = neg := by
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    linarith [(hSpos r hr1).1, (hSneg r hr2).1]
  have hsub : (Spos ∪ Sneg).val ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro r
    have hnodup : (Spos ∪ Sneg).val.Nodup := Finset.nodup _
    by_cases hmem : r ∈ Spos ∪ Sneg
    · rw [Multiset.count_eq_one_of_mem hnodup hmem, count_roots]
      rcases Finset.mem_union.mp hmem with hp | hn
      · exact (Polynomial.rootMultiplicity_pos hP).mpr (hSpos r hp).2
      · exact (Polynomial.rootMultiplicity_pos hP).mpr (hSneg r hn).2
    · rw [Multiset.count_eq_zero_of_notMem hmem]
      exact Nat.zero_le _
  have hunion_card : (Spos ∪ Sneg).card = pos + neg := by
    rw [Finset.card_union_of_disjoint hdisj, hSpos_card, hSneg_card]
  have heq_multiset : (Spos ∪ Sneg).val = P.roots := by
    refine Multiset.eq_of_le_of_card_le hsub ?_
    rw [Finset.card_val, hunion_card]
    exact hcard
  have hmult : ∀ r : ℝ, P.rootMultiplicity r ≤ 1 := by
    intro r
    rw [← count_roots, ← heq_multiset]
    exact Multiset.nodup_iff_count_le_one.mp (Finset.nodup _) r
  have hpos_ge : pos ≤ posRoots P := by
    rw [posRoots_def, ← heq_multiset, Multiset.countP_eq_card_filter]
    have hsub_pos : Spos.val ≤ (Spos ∪ Sneg).val.filter (0 < ·) := by
      rw [Multiset.le_iff_count]
      intro r
      by_cases hr : r ∈ Spos
      · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hr,
          Multiset.count_filter_of_pos (hSpos r hr).1,
          Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_union_left _ hr)]
      · rw [Multiset.count_eq_zero_of_notMem hr]
        exact Nat.zero_le _
    have hle := Multiset.card_le_card hsub_pos
    rw [Finset.card_val, hSpos_card] at hle
    exact hle
  have hneg_ge : neg ≤ negRoots P := by
    rw [negRoots_def, ← heq_multiset, Multiset.countP_eq_card_filter]
    have hsub_neg : Sneg.val ≤ (Spos ∪ Sneg).val.filter (· < 0) := by
      rw [Multiset.le_iff_count]
      intro r
      by_cases hr : r ∈ Sneg
      · have hlt : r < 0 := (hSneg r hr).1
        simp only [Multiset.count_filter, hlt, ↓reduceIte,
          Multiset.count_eq_one_of_mem (Finset.nodup _) hr,
          Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_union_right _ hr), le_rfl]
      · rw [Multiset.count_eq_zero_of_notMem hr]
        exact Nat.zero_le _
    have hle := Multiset.card_le_card hsub_neg
    rw [Finset.card_val, hSneg_card] at hle
    exact hle
  have htot := roots_card_eq_posRoots_add_negRoots hP h0
  have hcard_eq : P.roots.card = pos + neg := by
    rw [← heq_multiset, Finset.card_val, hunion_card]
  exact ⟨hmult, by omega, by omega⟩

/-- Criterion for `Realizes a σ pos neg`: coefficient sign pattern `σ`, root count upper bound
`(polyOf a).roots.card ≤ pos + neg`, and witnesses of `pos` positive and `neg` negative roots. -/
theorem realizes_of_bounds {d : ℕ} {a : Fin d → ℝ} {σ : SignPattern d} {pos neg : ℕ}
    (hsign : HasSignPattern a σ) (hcard : (polyOf a).roots.card ≤ pos + neg)
    (Spos : Finset ℝ) (hSpos_card : Spos.card = pos)
    (hSpos : ∀ r ∈ Spos, 0 < r ∧ (polyOf a).IsRoot r)
    (Sneg : Finset ℝ) (hSneg_card : Sneg.card = neg)
    (hSneg : ∀ r ∈ Sneg, r < 0 ∧ (polyOf a).IsRoot r) :
    Realizes a σ pos neg := by
  have h0 : (polyOf a).eval 0 ≠ 0 := by
    rcases d with _ | d
    · simp
    · rw [eval_polyOf, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, zero_pow (Nat.succ_ne_zero _),
        mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      exact (hasSignPattern_iff.mp hsign 0).1
  obtain ⟨hmult, hpos, hneg⟩ := simple_and_counts_of_bounds (polyOf_ne_zero a) h0 hcard
    Spos hSpos_card hSpos Sneg hSneg_card hSneg
  exact realizes_iff.mpr
    ⟨mem_R3_iff.mpr ⟨hmult, fun j ↦ (hasSignPattern_iff.mp hsign j).1⟩, hsign, hpos, hneg⟩

/-! ### Complex root-count bounds -/

private noncomputable def toComplexPoly (P : ℝ[X]) : ℂ[X] :=
  P.map (algebraMap ℝ ℂ)

private lemma toComplexPoly_ne_zero {P : ℝ[X]} (hP : P ≠ 0) : toComplexPoly P ≠ 0 :=
  Polynomial.map_ne_zero hP

private lemma rootMultiplicity_toComplexPoly (P : ℝ[X]) (r : ℝ) :
    (toComplexPoly P).rootMultiplicity (algebraMap ℝ ℂ r) = P.rootMultiplicity r := by
  by_cases hP : P = 0
  · simp [toComplexPoly, hP]
  have hPc : toComplexPoly P ≠ 0 := toComplexPoly_ne_zero hP
  refine le_antisymm ?_ ?_
  · rw [Polynomial.rootMultiplicity_le_iff hPc]
    intro hdvd
    have hmon : ((X - C r) ^ (P.rootMultiplicity r + 1)).Monic := (monic_X_sub_C r).pow _
    have h1 : ((X - C r) ^ (P.rootMultiplicity r + 1)).map (algebraMap ℝ ℂ) ∣
        P.map (algebraMap ℝ ℂ) := by
      simpa [toComplexPoly] using hdvd
    have h2 : (X - C r) ^ (P.rootMultiplicity r + 1) ∣ P :=
      (Polynomial.map_dvd_map (algebraMap ℝ ℂ) (RingHom.injective _) hmon).mp h1
    exact (Polynomial.rootMultiplicity_le_iff hP _ _).mp le_rfl h2
  · have hdvd : (X - C r) ^ P.rootMultiplicity r ∣ P := pow_rootMultiplicity_dvd P r
    have hmap := Polynomial.map_dvd (algebraMap ℝ ℂ) hdvd
    simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      at hmap
    exact (Polynomial.le_rootMultiplicity_iff hPc).mpr hmap

/-- The number of real roots plus the number of non-real complex roots (both counted with
multiplicity) is at most `P.natDegree`. -/
theorem roots_card_add_nonreal_le_natDegree {P : ℝ[X]} (hP : P ≠ 0) :
    P.roots.card + ((P.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card ≤
      P.natDegree := by
  have hPc : toComplexPoly P ≠ 0 := toComplexPoly_ne_zero hP
  have hsub : P.roots.map (algebraMap ℝ ℂ) +
      ((toComplexPoly P).roots.filter fun z : ℂ ↦ z.im ≠ 0) ≤ (toComplexPoly P).roots := by
    rw [Multiset.le_iff_count]
    intro z
    rw [Multiset.count_add]
    by_cases him : z.im = 0
    · obtain ⟨r, rfl⟩ : ∃ r : ℝ, algebraMap ℝ ℂ r = z := ⟨z.re, Complex.ext rfl him.symm⟩
      rw [Multiset.count_filter_of_neg (by simp), add_zero]
      rw [Multiset.count_map_eq_count' (algebraMap ℝ ℂ) P.roots (RingHom.injective _) r,
        count_roots, count_roots, rootMultiplicity_toComplexPoly]
    · have hcnt0 : Multiset.count z (P.roots.map (algebraMap ℝ ℂ)) = 0 := by
        rw [Multiset.count_eq_zero]
        intro hz
        rcases Multiset.mem_map.mp hz with ⟨r, _, rfl⟩
        exact him (Complex.ofReal_im r)
      rw [hcnt0, zero_add, Multiset.count_filter_of_pos (p := fun z : ℂ ↦ z.im ≠ 0) him]
  have hcard1 := Multiset.card_le_card hsub
  rw [Multiset.card_add, Multiset.card_map] at hcard1
  have hcard2 : (toComplexPoly P).roots.card ≤ P.natDegree := by
    calc (toComplexPoly P).roots.card ≤ (toComplexPoly P).natDegree := Polynomial.card_roots' _
      _ = P.natDegree := Polynomial.natDegree_map_eq_of_injective (RingHom.injective _) P
  exact hcard1.trans hcard2

/-- If `P ≠ 0`, `P.natDegree = d`, `k ≤ d`, and `P` has at least `d - k` non-real complex roots
counted with multiplicity, then `P.roots.card ≤ k`. -/
theorem roots_card_le_of_nonreal_ge {P : ℝ[X]} (hP : P ≠ 0) {d k : ℕ} (hdeg : P.natDegree = d)
    (hk : k ≤ d)
    (hnonreal : d - k ≤ ((P.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card) :
    P.roots.card ≤ k := by
  have h := roots_card_add_nonreal_le_natDegree hP
  omega

/-! ### Rouché-based persistence of non-real roots -/

private lemma analyticOnNhd_eval_poly (p : ℂ[X]) (s : Set ℂ) :
    AnalyticOnNhd ℂ (fun z ↦ p.eval z) s := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    have hadd : (fun z ↦ (p₁ + p₂).eval z) = (fun z ↦ p₁.eval z) + (fun z ↦ p₂.eval z) := by
      ext z
      simp [eval_add]
    rw [hadd]
    exact ih₁.add ih₂
  | monomial n c =>
    simpa [eval_monomial] using
      (analyticOnNhd_const (v := c)).mul ((analyticOnNhd_id (𝕜 := ℂ)).pow n)

private lemma multiset_count_le_card_filter {α : Type*} [DecidableEq α] (s : Multiset α)
    (p : α → Prop) [DecidablePred p] {x : α} (hx : p x) :
    s.count x ≤ (s.filter p).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.count_cons, Multiset.filter_cons]
    split_ifs with hxa hpa
    · subst hxa
      simp [ih]
    · exact False.elim (hpa (hxa ▸ hx))
    · simp
      omega
    · simp [ih]

private lemma multiset_filter_card_congr {α : Type*} (m : Multiset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) :
    (@Multiset.filter α p d₁ m).card = (@Multiset.filter α p d₂ m).card := by
  rw [Subsingleton.elim d₁ d₂]

private lemma multiset_sum_filter_le_filter_exists {α : Type*} (m : Multiset α)
    (W : Finset α) (P : α → α → Prop)
    {d₁ : ∀ w, DecidablePred (P w)} {d₂ : DecidablePred fun z ↦ ∃ w ∈ W, P w z}
    (hdisj : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ z, ¬ (P w₁ z ∧ P w₂ z)) :
    (∑ w ∈ W, (@Multiset.filter α (P w) (d₁ w) m).card) ≤
      (@Multiset.filter α (fun z ↦ ∃ w ∈ W, P w z) d₂ m).card := by
  classical
  have h1 : (∑ w ∈ W, (m.filter (P w)).card) ≤ (m.filter fun z ↦ ∃ w ∈ W, P w z).card := by
    induction W using Finset.induction with
    | empty => simp
    | @insert w₀ W' hw₀ ih =>
      rw [Finset.sum_insert hw₀]
      have hdisj' : ∀ w₁ ∈ W', ∀ w₂ ∈ W', w₁ ≠ w₂ → ∀ z, ¬ (P w₁ z ∧ P w₂ z) :=
        fun w₁ hw₁ w₂ hw₂ hne z ↦
          hdisj w₁ (Finset.mem_insert_of_mem hw₁) w₂ (Finset.mem_insert_of_mem hw₂) hne z
      have hsub : m.filter (P w₀) + (m.filter fun z ↦ ∃ w ∈ W', P w z) ≤
          m.filter fun z ↦ ∃ w ∈ insert w₀ W', P w z := by
        rw [Multiset.le_iff_count]
        intro z
        rw [Multiset.count_add]
        by_cases hp0 : P w₀ z
        · have hnotW' : ¬ (∃ w ∈ W', P w z) := by
            rintro ⟨w, hw, hpw⟩
            exact hdisj w₀ (Finset.mem_insert_self _ _) w (Finset.mem_insert_of_mem hw)
              (fun h ↦ hw₀ (h ▸ hw)) z ⟨hp0, hpw⟩
          have hins : ∃ w ∈ insert w₀ W', P w z := ⟨w₀, Finset.mem_insert_self _ _, hp0⟩
          simp only [Multiset.count_filter, hp0, hnotW', hins, ↓reduceIte, add_zero, le_rfl]
        · by_cases hpW' : ∃ w ∈ W', P w z
          · obtain ⟨w, hw, hpw⟩ := hpW'
            have hpW' : ∃ w ∈ W', P w z := ⟨w, hw, hpw⟩
            have hins : ∃ w ∈ insert w₀ W', P w z := ⟨w, Finset.mem_insert_of_mem hw, hpw⟩
            simp only [Multiset.count_filter, hp0, hpW', hins, ↓reduceIte, zero_add, le_rfl]
          · have hnotIns : ¬ (∃ w ∈ insert w₀ W', P w z) := by
              rintro ⟨w, hw, hpw⟩
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact hp0 hpw
              · exact hpW' ⟨w, hw', hpw⟩
            simp only [Multiset.count_filter, hp0, hpW', hnotIns, ↓reduceIte, zero_add, le_rfl]
      have hcard_le := Multiset.card_le_card hsub
      rw [Multiset.card_add] at hcard_le
      have hih : ∑ w ∈ W', (m.filter (P w)).card ≤
          (m.filter fun z ↦ ∃ w ∈ W', P w z).card := ih hdisj'
      linarith
  have hL : (∑ w ∈ W, (@Multiset.filter α (P w) (d₁ w) m).card) =
      ∑ w ∈ W, (m.filter (P w)).card :=
    Finset.sum_congr rfl fun w _ ↦ multiset_filter_card_congr _ _ _ _
  have hR : (m.filter fun z ↦ ∃ w ∈ W, P w z).card =
      (@Multiset.filter α (fun z ↦ ∃ w ∈ W, P w z) d₂ m).card :=
    multiset_filter_card_congr _ _ _ _
  exact le_of_eq_of_le hL (h1.trans hR.le)

private lemma exists_ball_rouche_at {p q : ℂ[X]} (hp : p ≠ 0) (w : ℂ) {rmax : ℝ}
    (hrmax : 0 < rmax) :
    ∃ r > 0, 2 * r < rmax ∧
      (∀ u ∈ p.roots, u ≠ w → 2 * r ≤ dist u w) ∧
      ∃ δ > 0, ∀ t : ℝ, |t| < δ →
        p.rootMultiplicity w ≤
          ((p + C (algebraMap ℝ ℂ t) * q).roots.filter fun z ↦ dist z w < r).card := by
  let S : Finset ℂ := p.roots.toFinset.erase w
  have hpos_r : ∃ r > 0, 2 * r < rmax ∧ ∀ u ∈ S, 2 * r ≤ dist u w := by
    by_cases hS : S.Nonempty
    · let dmin : ℝ := S.inf' hS fun u ↦ dist u w
      refine ⟨min (rmax / 3) (dmin / 2), ?_, ?_, ?_⟩
      · refine lt_min (by linarith) (half_pos ?_)
        refine (Finset.lt_inf'_iff hS).mpr fun u hu ↦ ?_
        have hu' := Finset.mem_erase.mp hu
        exact dist_pos.mpr hu'.1
      · have hmin1 : min (rmax / 3) (dmin / 2) ≤ rmax / 3 := min_le_left _ _
        linarith
      · intro u hu
        have hle : dmin ≤ dist u w := Finset.inf'_le (fun u ↦ dist u w) hu
        have hmin_le : min (rmax / 3) (dmin / 2) ≤ dmin / 2 := min_le_right _ _
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨rmax / 3, by linarith, by linarith, ?_⟩
      simp [hS]
  obtain ⟨r, hr_pos, hr_lt, hr_sep⟩ := hpos_r
  have hsphere_ne : ∀ z ∈ sphere w r, p.eval z ≠ 0 := by
    intro z hz hev
    have hz_mem : z ∈ p.roots := (mem_roots hp).mpr hev
    have hzw : z ≠ w := by
      intro h
      subst h
      rw [mem_sphere, dist_self] at hz
      linarith
    have hmemS : z ∈ S := Finset.mem_erase.mpr ⟨hzw, Multiset.mem_toFinset.mpr hz_mem⟩
    have hdist : dist z w = r := mem_sphere.mp hz
    have hle := hr_sep z hmemS
    rw [hdist] at hle
    linarith
  have hcomp : IsCompact (sphere w r) := isCompact_sphere w r
  have hne_sph : (sphere w r).Nonempty := NormedSpace.sphere_nonempty.mpr hr_pos.le
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    hcomp.exists_isMinOn hne_sph (continuous_norm.comp p.continuous).continuousOn
  have hm_pos : 0 < ‖p.eval z₀‖ := norm_pos_iff.mpr (hsphere_ne z₀ hz₀_mem)
  obtain ⟨z₁, _, hz₁_max⟩ :=
    hcomp.exists_isMaxOn hne_sph (continuous_norm.comp q.continuous).continuousOn
  let M : ℝ := max (‖q.eval z₁‖) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨r, hr_pos, hr_lt, ?_, ‖p.eval z₀‖ / M, div_pos hm_pos hM_pos, ?_⟩
  · intro u hu huw
    exact hr_sep u (Finset.mem_erase.mpr ⟨huw, Multiset.mem_toFinset.mpr hu⟩)
  · intro t ht
    have hdom : ∀ z ∈ sphere w r, ‖(C (algebraMap ℝ ℂ t) * q).eval z‖ < ‖p.eval z‖ := by
      intro z hz
      have hq_le : ‖q.eval z‖ ≤ M := le_trans (hz₁_max hz) (le_max_left _ _)
      have hp_ge : ‖p.eval z₀‖ ≤ ‖p.eval z‖ := hz₀_min hz
      have hmul : ‖(C (algebraMap ℝ ℂ t) * q).eval z‖ = |t| * ‖q.eval z‖ := by
        simp [eval_mul, eval_C, Complex.norm_real]
      rw [hmul]
      have h1 : |t| * ‖q.eval z‖ ≤ |t| * M := mul_le_mul_of_nonneg_left hq_le (abs_nonneg t)
      have h2 : |t| * M < ‖p.eval z₀‖ := (lt_div_iff₀ hM_pos).mp ht
      linarith
    have hp_add_ne : p + C (algebraMap ℝ ℂ t) * q ≠ 0 := by
      intro heq
      have hev0 : (p + C (algebraMap ℝ ℂ t) * q).eval z₀ = 0 := by rw [heq, eval_zero]
      have hlt := hdom z₀ hz₀_mem
      rw [eval_add] at hev0
      have hnorm_eq : ‖p.eval z₀‖ = ‖(C (algebraMap ℝ ℂ t) * q).eval z₀‖ := by
        have : p.eval z₀ = -((C (algebraMap ℝ ℂ t) * q).eval z₀) := eq_neg_of_add_eq_zero_left hev0
        rw [this, norm_neg]
      linarith
    have hrouche := TauCeti.rouche_add
      (analyticOnNhd_eval_poly p (closedBall w r))
      (analyticOnNhd_eval_poly (C (algebraMap ℝ ℂ t) * q) (closedBall w r))
      hdom
    have hev_fn : (fun z ↦ p.eval z + (C (algebraMap ℝ ℂ t) * q).eval z) =
        fun z ↦ (p + C (algebraMap ℝ ℂ t) * q).eval z := by
      ext z
      rw [eval_add]
    rw [hev_fn, Polynomial.finsum_analyticOrderNatAt_eval_ball hp w r,
      Polynomial.finsum_analyticOrderNatAt_eval_ball hp_add_ne w r] at hrouche
    rw [← hrouche, ← count_roots]
    exact multiset_count_le_card_filter p.roots (fun z ↦ dist z w < r) (by simp [hr_pos])

private lemma exists_nonzero_perturbation_bound (P₀ Q : ℝ[X]) (hP₀ : P₀ ≠ 0) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → P₀ + C t * Q ≠ 0 := by
  by_cases hQ : Q = 0
  · refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
    simpa [hQ] using hP₀
  · have hdegP : P₀.coeff P₀.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀
    by_cases hq : Q.coeff P₀.natDegree = 0
    · refine ⟨1, zero_lt_one, fun t _ heq ↦ ?_⟩
      have hc := congrArg (fun R : ℝ[X] ↦ R.coeff P₀.natDegree) heq
      simp only [coeff_add, coeff_C_mul, hq, mul_zero, add_zero, coeff_zero] at hc
      exact hdegP hc
    · refine ⟨|P₀.coeff P₀.natDegree| / |Q.coeff P₀.natDegree|,
        div_pos (abs_pos.mpr hdegP) (abs_pos.mpr hq), fun t ht heq ↦ ?_⟩
      have hc := congrArg (fun R : ℝ[X] ↦ R.coeff P₀.natDegree) heq
      simp only [coeff_add, coeff_C_mul, coeff_zero] at hc
      have hmul : |t| * |Q.coeff P₀.natDegree| < |P₀.coeff P₀.natDegree| :=
        (lt_div_iff₀ (abs_pos.mpr hq)).mp ht
      have habs : |P₀.coeff P₀.natDegree| = |t * Q.coeff P₀.natDegree| := by
        have : P₀.coeff P₀.natDegree = -(t * Q.coeff P₀.natDegree) := by linarith
        rw [this, abs_neg]
      rw [abs_mul] at habs
      linarith

/-- Under a sufficiently small real perturbation `P₀ + C t * Q`, the number of non-real complex
roots (counted with multiplicity) cannot decrease. -/
theorem exists_small_perturbation_nonreal_ge (P₀ Q : ℝ[X]) (hP₀ : P₀ ≠ 0) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      P₀ + C t * Q ≠ 0 ∧
      ((P₀.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card ≤
        (((P₀ + C t * Q).map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card := by
  classical
  let p := toComplexPoly P₀
  let q := toComplexPoly Q
  have hp : p ≠ 0 := toComplexPoly_ne_zero hP₀
  let W : Finset ℂ := (p.roots.filter fun z : ℂ ↦ z.im ≠ 0).toFinset
  have hw_ex : ∀ w ∈ W, ∃ r > 0, 2 * r < |w.im| ∧
      (∀ u ∈ p.roots, u ≠ w → 2 * r ≤ dist u w) ∧
      ∃ δ > 0, ∀ t : ℝ, |t| < δ →
        p.rootMultiplicity w ≤
          ((p + C (algebraMap ℝ ℂ t) * q).roots.filter fun z ↦ dist z w < r).card := by
    intro w hw
    have hw_im : w.im ≠ 0 := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw)).2
    exact exists_ball_rouche_at hp w (abs_pos.mpr hw_im)
  choose r hr_pos hr_im hr_sep δw hδw_pos hδw_bound using hw_ex
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ne⟩ := exists_nonzero_perturbation_bound P₀ Q hP₀
  let δwfn : ℂ → ℝ := fun w ↦ if hw : w ∈ W then δw w hw else 1
  let δ : ℝ := min δ₀ (if hW : W.Nonempty then W.inf' hW δwfn else 1)
  have hδ_pos : 0 < δ := by
    refine lt_min hδ₀_pos ?_
    split_ifs with hW
    · exact (Finset.lt_inf'_iff hW).mpr fun w hw ↦ by simpa [δwfn, hw] using hδw_pos w hw
    · exact zero_lt_one
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have ht0 : |t| < δ₀ := lt_of_lt_of_le ht (min_le_left _ _)
  refine ⟨hδ₀_ne t ht0, ?_⟩
  have hmap_add : (P₀ + C t * Q).map (algebraMap ℝ ℂ) = p + C (algebraMap ℝ ℂ t) * q := by
    simp [p, q, toComplexPoly]
  rw [hmap_add]
  let Ppred : ℂ → ℂ → Prop := fun w z ↦ if hw : w ∈ W then dist z w < r w hw else False
  have hdisj : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ z, ¬ (Ppred w₁ z ∧ Ppred w₂ z) := by
    intro w₁ hw₁ w₂ hw₂ hne z ⟨hz₁, hz₂⟩
    have hz₁' : dist z w₁ < r w₁ hw₁ := by simpa [Ppred, hw₁] using hz₁
    have hz₂' : dist z w₂ < r w₂ hw₂ := by simpa [Ppred, hw₂] using hz₂
    have hw₁_mem : w₁ ∈ p.roots := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw₁)).1
    have hw₂_mem : w₂ ∈ p.roots := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw₂)).1
    have hd1 : 2 * r w₁ hw₁ ≤ dist w₁ w₂ := by
      rw [dist_comm]
      exact hr_sep w₁ hw₁ w₂ hw₂_mem hne.symm
    have hd2 : 2 * r w₂ hw₂ ≤ dist w₁ w₂ := hr_sep w₂ hw₂ w₁ hw₁_mem hne
    have htri : dist w₁ w₂ ≤ dist z w₁ + dist z w₂ := by
      rw [← dist_comm w₁ z]
      exact dist_triangle w₁ z w₂
    linarith
  have hsub_nonreal : ((p + C (algebraMap ℝ ℂ t) * q).roots.filter fun z ↦ ∃ w ∈ W, Ppred w z) ≤
      (p + C (algebraMap ℝ ℂ t) * q).roots.filter fun z ↦ z.im ≠ 0 := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hz : ∃ w ∈ W, Ppred w z
    · obtain ⟨w, hw, hpw⟩ := hz
      have hpw' : dist z w < r w hw := by simpa [Ppred, hw] using hpw
      have hzim : z.im ≠ 0 := by
        intro h0
        have habs : |w.im| ≤ dist z w := by
          have h1' : |w.im| = |z.im - w.im| := by simp [h0]
          rw [h1']
          simpa [Complex.dist_eq] using Complex.abs_im_le_norm (z - w)
        have hlt := hr_im w hw
        have hr_pos' := hr_pos w hw
        linarith
      rw [Multiset.count_filter_of_pos ⟨w, hw, hpw⟩,
        Multiset.count_filter_of_pos (p := fun z : ℂ ↦ z.im ≠ 0) hzim]
    · rw [Multiset.count_filter_of_neg (p := fun z ↦ ∃ w ∈ W, Ppred w z) hz]
      exact Nat.zero_le _
  have hsum_le : (∑ w ∈ W, ((p + C (algebraMap ℝ ℂ t) * q).roots.filter (Ppred w)).card) ≤
      ((p + C (algebraMap ℝ ℂ t) * q).roots.filter fun z ↦ z.im ≠ 0).card :=
    (multiset_sum_filter_le_filter_exists _ _ _ hdisj).trans (Multiset.card_le_card hsub_nonreal)
  have hcard_p : ((P₀.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card =
      ∑ w ∈ W, p.rootMultiplicity w := by
    change (p.roots.filter fun z : ℂ ↦ z.im ≠ 0).card = ∑ w ∈ W, p.rootMultiplicity w
    rw [← Multiset.toFinset_sum_count_eq (p.roots.filter fun z : ℂ ↦ z.im ≠ 0)]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw_im : w.im ≠ 0 := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw)).2
    rw [Multiset.count_filter_of_pos (p := fun z : ℂ ↦ z.im ≠ 0) hw_im, count_roots]
  rw [hcard_p]
  refine (Finset.sum_le_sum fun w hw ↦ ?_).trans hsum_le
  have hW_ne : W.Nonempty := ⟨w, hw⟩
  have htw : |t| < δw w hw := by
    have h1 : δ ≤ W.inf' hW_ne δwfn := by
      simpa [δ, hW_ne] using min_le_right δ₀ (W.inf' hW_ne δwfn)
    have h2 : W.inf' hW_ne δwfn ≤ δwfn w := Finset.inf'_le δwfn hw
    have h3 : δ ≤ δw w hw := by simpa [δwfn, hw] using h1.trans h2
    linarith
  have hfilter_eq : (p + C (algebraMap ℝ ℂ t) * q).roots.filter (Ppred w) =
      (p + C (algebraMap ℝ ℂ t) * q).roots.filter fun z ↦ dist z w < r w hw := by
    refine Multiset.filter_congr fun z _ ↦ ?_
    simp [Ppred, hw]
  rw [hfilter_eq]
  exact hδw_bound w hw t htw

/-- If `P₀` of degree `d` has at least `d - k` non-real roots, then for sufficiently small `t`,
any degree-`d` perturbation `P₀ + C t * Q` has at most `k` real roots (counted with
multiplicity). -/
theorem exists_small_perturbation_roots_le (P₀ Q : ℝ[X]) (hP₀ : P₀ ≠ 0) {d k : ℕ}
    (_hdeg : P₀.natDegree = d) (hk : k ≤ d)
    (hnonreal : d - k ≤ ((P₀.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → (P₀ + C t * Q).natDegree = d →
      (P₀ + C t * Q).roots.card ≤ k := by
  obtain ⟨δ, hδ_pos, hpert⟩ := exists_small_perturbation_nonreal_ge P₀ Q hP₀
  refine ⟨δ, hδ_pos, fun t ht hdeg_t ↦ ?_⟩
  obtain ⟨hne_t, hnonreal_t⟩ := hpert t ht
  exact roots_card_le_of_nonreal_ge hne_t hdeg_t hk (hnonreal.trans hnonreal_t)

/-- If `P₀ ≤ 0` on `[x₀ - r₀, x₀ + r₀]` (`r₀ > 0`) and `Q(x₀) < 0`, then for sufficiently small
`t > 0`, the real root multiplicity `P₀.rootMultiplicity x₀` converts into additional non-real
complex roots of `P₀ + C t * Q` (in addition to all existing non-real roots of `P₀`). -/
theorem exists_small_perturbation_nonreal_ge_of_double_barrier (P₀ Q : ℝ[X]) (hP₀ : P₀ ≠ 0)
    (x₀ : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hP₀_le : ∀ x ∈ Icc (x₀ - r₀) (x₀ + r₀), P₀.eval x ≤ 0)
    (hQ_lt : Q.eval x₀ < 0) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      P₀ + C t * Q ≠ 0 ∧
      ((P₀.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card +
        P₀.rootMultiplicity x₀ ≤
        (((P₀ + C t * Q).map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card := by
  classical
  have hQ_cont : ContinuousAt (fun x : ℝ ↦ Q.eval x) x₀ := Q.continuous.continuousAt
  obtain ⟨rQ, hrQ_pos, hrQ_lt⟩ :=
    Metric.continuousAt_iff.mp hQ_cont (-Q.eval x₀ / 2) (half_pos (neg_pos.mpr hQ_lt))
  let r₁ : ℝ := min r₀ rQ
  have hr₁_pos : 0 < r₁ := lt_min hr₀ hrQ_pos
  let p := toComplexPoly P₀
  let q := toComplexPoly Q
  have hp : p ≠ 0 := toComplexPoly_ne_zero hP₀
  let w₀ : ℂ := algebraMap ℝ ℂ x₀
  have hw₀_im : w₀.im = 0 := Complex.ofReal_im x₀
  let W : Finset ℂ := (p.roots.filter fun z : ℂ ↦ z.im ≠ 0).toFinset
  have hw₀_notMem : w₀ ∉ W := by
    simp [W, hw₀_im]
  let rmax₀ : ℝ :=
    if hW : W.Nonempty then min r₁ (W.inf' hW fun w ↦ |w.im|) else r₁
  have hrmax₀_pos : 0 < rmax₀ := by
    dsimp [rmax₀]
    split_ifs with hW
    · refine lt_min hr₁_pos ((Finset.lt_inf'_iff hW).mpr fun w hw ↦ ?_)
      have hw_im : w.im ≠ 0 := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw)).2
      exact abs_pos.mpr hw_im
    · exact hr₁_pos
  obtain ⟨r₀', hr₀'_pos, hr₀'_lt_max, hr₀'_sep, δ₀', hδ₀'_pos, hδ₀'_bound⟩ :=
    exists_ball_rouche_at (q := q) hp w₀ hrmax₀_pos
  have hr₀'_lt : r₀' < r₁ := by
    have h1 : 2 * r₀' < r₁ := by
      dsimp [rmax₀] at hr₀'_lt_max
      split_ifs at hr₀'_lt_max with hW
      · exact lt_of_lt_of_le hr₀'_lt_max (min_le_left _ _)
      · exact hr₀'_lt_max
    linarith
  have hw_ex : ∀ w ∈ W, ∃ r > 0, 2 * r < |w.im| ∧
      (∀ u ∈ p.roots, u ≠ w → 2 * r ≤ dist u w) ∧
      ∃ δ > 0, ∀ t : ℝ, |t| < δ →
        p.rootMultiplicity w ≤
          ((p + C (algebraMap ℝ ℂ t) * q).roots.filter fun z ↦ dist z w < r).card := by
    intro w hw
    have hw_im : w.im ≠ 0 := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw)).2
    exact exists_ball_rouche_at hp w (abs_pos.mpr hw_im)
  choose r hr_pos hr_im hr_sep δw hδw_pos hδw_bound using hw_ex
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ne⟩ := exists_nonzero_perturbation_bound P₀ Q hP₀
  let W' : Finset ℂ := insert w₀ W
  let r' : ∀ w ∈ W', ℝ := fun w hw ↦
    if h : w = w₀ then r₀' else r w ((Finset.mem_insert.mp hw).resolve_left h)
  let δ' : ∀ w ∈ W', ℝ := fun w hw ↦
    if h : w = w₀ then δ₀' else δw w ((Finset.mem_insert.mp hw).resolve_left h)
  have hδ'_pos : ∀ w (hw : w ∈ W'), 0 < δ' w hw := by
    intro w hw
    dsimp [δ']
    split_ifs with h
    · exact hδ₀'_pos
    · exact hδw_pos w _
  let δfn : ℂ → ℝ := fun w ↦ if hw : w ∈ W' then δ' w hw else 1
  have hW'_ne : W'.Nonempty := ⟨w₀, Finset.mem_insert_self _ _⟩
  let δ : ℝ := min δ₀ (W'.inf' hW'_ne δfn)
  have hδ_pos : 0 < δ := by
    refine lt_min hδ₀_pos ?_
    exact (Finset.lt_inf'_iff hW'_ne).mpr fun w hw ↦ by simpa [δfn, hw] using hδ'_pos w hw
  refine ⟨δ, hδ_pos, fun t ht_pos ht_lt ↦ ?_⟩
  have htabs : |t| < δ := by rwa [abs_of_pos ht_pos]
  have ht0 : |t| < δ₀ := lt_of_lt_of_le htabs (min_le_left _ _)
  refine ⟨hδ₀_ne t ht0, ?_⟩
  have hmap_add : (P₀ + C t * Q).map (algebraMap ℝ ℂ) = p + C (algebraMap ℝ ℂ t) * q := by
    simp [p, q, toComplexPoly]
  rw [hmap_add]
  let Ppred : ℂ → ℂ → Prop := fun w z ↦ if hw : w ∈ W' then dist z w < r' w hw else False
  have hdisj : ∀ w₁ ∈ W', ∀ w₂ ∈ W', w₁ ≠ w₂ → ∀ z, ¬ (Ppred w₁ z ∧ Ppred w₂ z) := by
    intro w₁ hw₁ w₂ hw₂ hne z ⟨hz₁, hz₂⟩
    have hz₁' : dist z w₁ < r' w₁ hw₁ := by simpa [Ppred, hw₁] using hz₁
    have hz₂' : dist z w₂ < r' w₂ hw₂ := by simpa [Ppred, hw₂] using hz₂
    have hw₁_mem : w₁ ∈ p.roots ∨ w₁ = w₀ := by
      rcases Finset.mem_insert.mp hw₁ with rfl | hw
      · exact Or.inr rfl
      · exact Or.inl (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw)).1
    have hw₂_mem : w₂ ∈ p.roots ∨ w₂ = w₀ := by
      rcases Finset.mem_insert.mp hw₂ with rfl | hw
      · exact Or.inr rfl
      · exact Or.inl (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw)).1
    have htri : dist w₁ w₂ ≤ dist z w₁ + dist z w₂ := by
      rw [← dist_comm w₁ z]
      exact dist_triangle w₁ z w₂
    simp only [r'] at hz₁' hz₂'
    split_ifs at hz₁' hz₂' with h1 h2 h2
    · exact hne (h1.trans h2.symm)
    · subst h1
      have hw2_W : w₂ ∈ W := (Finset.mem_insert.mp hw₂).resolve_left h2
      have hW_ne : W.Nonempty := ⟨w₂, hw2_W⟩
      have h2r0 : 2 * r₀' ≤ |w₂.im| := by
        have hle1 : rmax₀ ≤ W.inf' hW_ne fun w ↦ |w.im| := by
          simpa [rmax₀, hW_ne] using min_le_right r₁ (W.inf' hW_ne fun w ↦ |w.im|)
        have hle2 : (W.inf' hW_ne fun w ↦ |w.im|) ≤ |w₂.im| :=
          Finset.inf'_le (fun w ↦ |w.im|) hw2_W
        linarith
      have h2r2 : 2 * r w₂ hw2_W < |w₂.im| := hr_im w₂ hw2_W
      have habs : |w₂.im| ≤ dist w₀ w₂ := by
        have h2' : |w₂.im| = |w₀.im - w₂.im| := by simp [hw₀_im]
        rw [h2']
        simpa [Complex.dist_eq] using Complex.abs_im_le_norm (w₀ - w₂)
      linarith
    · subst h2
      have hw1_W : w₁ ∈ W := (Finset.mem_insert.mp hw₁).resolve_left h1
      have hW_ne : W.Nonempty := ⟨w₁, hw1_W⟩
      have h2r0 : 2 * r₀' ≤ |w₁.im| := by
        have hle1 : rmax₀ ≤ W.inf' hW_ne fun w ↦ |w.im| := by
          simpa [rmax₀, hW_ne] using min_le_right r₁ (W.inf' hW_ne fun w ↦ |w.im|)
        have hle2 : (W.inf' hW_ne fun w ↦ |w.im|) ≤ |w₁.im| :=
          Finset.inf'_le (fun w ↦ |w.im|) hw1_W
        linarith
      have h2r1 : 2 * r w₁ hw1_W < |w₁.im| := hr_im w₁ hw1_W
      have habs : |w₁.im| ≤ dist w₁ w₀ := by
        have h1' : |w₁.im| = |w₁.im - w₀.im| := by simp [hw₀_im]
        rw [h1']
        simpa [Complex.dist_eq] using Complex.abs_im_le_norm (w₁ - w₀)
      linarith
    · have hw1_W : w₁ ∈ W := (Finset.mem_insert.mp hw₁).resolve_left h1
      have hw2_W : w₂ ∈ W := (Finset.mem_insert.mp hw₂).resolve_left h2
      have hw1_p : w₁ ∈ p.roots := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw1_W)).1
      have hw2_p : w₂ ∈ p.roots := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw2_W)).1
      have hd1 : 2 * r w₁ hw1_W ≤ dist w₁ w₂ := by
        rw [dist_comm]
        exact hr_sep w₁ hw1_W w₂ hw2_p hne.symm
      have hd2 : 2 * r w₂ hw2_W ≤ dist w₁ w₂ := hr_sep w₂ hw2_W w₁ hw1_p hne
      linarith
  have hsub_nonreal : ((p + C (algebraMap ℝ ℂ t) * q).roots.filter fun z ↦ ∃ w ∈ W', Ppred w z) ≤
      (p + C (algebraMap ℝ ℂ t) * q).roots.filter fun z ↦ z.im ≠ 0 := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hmem : z ∈ (p + C (algebraMap ℝ ℂ t) * q).roots
    · by_cases hz : ∃ w ∈ W', Ppred w z
      · obtain ⟨w, hw, hpw⟩ := hz
        have hpw' : dist z w < r' w hw := by simpa [Ppred, hw] using hpw
        have hzim : z.im ≠ 0 := by
          simp only [r'] at hpw'
          split_ifs at hpw' with hw_eq
          · subst hw_eq
            intro h0
            obtain ⟨x, rfl⟩ : ∃ x : ℝ, algebraMap ℝ ℂ x = z := ⟨z.re, Complex.ext rfl h0.symm⟩
            have hdist_x : |x - x₀| < r₁ := by
              have hd : dist (algebraMap ℝ ℂ x) (algebraMap ℝ ℂ x₀) = |x - x₀| := by
                simp [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
              rw [← hd]
              exact hpw'.trans hr₀'_lt
            have hx_r0 : x ∈ Icc (x₀ - r₀) (x₀ + r₀) := by
              have hle : |x - x₀| ≤ r₀ := le_trans hdist_x.le (min_le_left _ _)
              rw [abs_le] at hle
              exact ⟨by linarith, by linarith⟩
            have hx_rQ : dist x x₀ < rQ := by
              rw [Real.dist_eq]
              exact lt_of_lt_of_le hdist_x (min_le_right _ _)
            have hQx : Q.eval x < 0 := by
              have hdiff := hrQ_lt hx_rQ
              rw [Real.dist_eq, abs_lt] at hdiff
              linarith
            have hP₀x : P₀.eval x ≤ 0 := hP₀_le x hx_r0
            have hev_neg : (P₀ + C t * Q).eval x < 0 := by
              simp only [eval_add, eval_mul, eval_C]
              nlinarith
            have hpc_ne : p + C (algebraMap ℝ ℂ t) * q ≠ 0 := by
              have hm : (P₀ + C t * Q).map (algebraMap ℝ ℂ) = p + C (algebraMap ℝ ℂ t) * q := by
                simp [p, q, toComplexPoly]
              rw [← hm]
              exact toComplexPoly_ne_zero (hδ₀_ne t ht0)
            have hev_c : (p + C (algebraMap ℝ ℂ t) * q).eval (algebraMap ℝ ℂ x) = 0 :=
              (mem_roots hpc_ne).mp hmem
            have hev_r : algebraMap ℝ ℂ ((P₀ + C t * Q).eval x) = 0 := by
              have hm : (P₀ + C t * Q).map (algebraMap ℝ ℂ) = p + C (algebraMap ℝ ℂ t) * q := by
                simp [p, q, toComplexPoly]
              rw [← hm, Polynomial.eval_map, Polynomial.eval₂_hom] at hev_c
              exact hev_c
            have hev_zero : (P₀ + C t * Q).eval x = 0 :=
              (algebraMap ℝ ℂ).injective (by simpa using hev_r)
            linarith
          · have hw_W : w ∈ W := (Finset.mem_insert.mp hw).resolve_left hw_eq
            intro h0
            have habs : |w.im| ≤ dist z w := by
              have h1' : |w.im| = |z.im - w.im| := by simp [h0]
              rw [h1']
              simpa [Complex.dist_eq] using Complex.abs_im_le_norm (z - w)
            have hlt := hr_im w hw_W
            have hr_pos' := hr_pos w hw_W
            linarith
        rw [Multiset.count_filter_of_pos ⟨w, hw, hpw⟩,
          Multiset.count_filter_of_pos (p := fun z : ℂ ↦ z.im ≠ 0) hzim]
      · rw [Multiset.count_filter_of_neg (p := fun z ↦ ∃ w ∈ W', Ppred w z) hz]
        exact Nat.zero_le _
    · have hcnt0 : Multiset.count z
          ((p + C (algebraMap ℝ ℂ t) * q).roots.filter fun z ↦ ∃ w ∈ W', Ppred w z) = 0 := by
        rw [Multiset.count_eq_zero]
        intro hm
        exact hmem (Multiset.mem_filter.mp hm).1
      rw [hcnt0]
      exact Nat.zero_le _
  have hsum_le : (∑ w ∈ W', ((p + C (algebraMap ℝ ℂ t) * q).roots.filter (Ppred w)).card) ≤
      ((p + C (algebraMap ℝ ℂ t) * q).roots.filter fun z ↦ z.im ≠ 0).card :=
    (multiset_sum_filter_le_filter_exists _ _ _ hdisj).trans (Multiset.card_le_card hsub_nonreal)
  have hsum_split : (∑ w ∈ W', ((p + C (algebraMap ℝ ℂ t) * q).roots.filter (Ppred w)).card) =
      ((p + C (algebraMap ℝ ℂ t) * q).roots.filter (Ppred w₀)).card +
        ∑ w ∈ W, ((p + C (algebraMap ℝ ℂ t) * q).roots.filter (Ppred w)).card := by
    simp [W', Finset.sum_insert hw₀_notMem]
  have hcard_p : ((P₀.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card =
      ∑ w ∈ W, p.rootMultiplicity w := by
    change (p.roots.filter fun z : ℂ ↦ z.im ≠ 0).card = ∑ w ∈ W, p.rootMultiplicity w
    rw [← Multiset.toFinset_sum_count_eq (p.roots.filter fun z : ℂ ↦ z.im ≠ 0)]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw_im : w.im ≠ 0 := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw)).2
    rw [Multiset.count_filter_of_pos (p := fun z : ℂ ↦ z.im ≠ 0) hw_im, count_roots]
  have hmult0 : P₀.rootMultiplicity x₀ = p.rootMultiplicity w₀ :=
    (rootMultiplicity_toComplexPoly P₀ x₀).symm
  have hinf_le : ∀ w (hw : w ∈ W'), δ ≤ δ' w hw := by
    intro w hw
    have h1 : δ ≤ W'.inf' hW'_ne δfn := min_le_right _ _
    have h2 : W'.inf' hW'_ne δfn ≤ δfn w := Finset.inf'_le δfn hw
    simpa [δfn, hw] using h1.trans h2
  have hb0 : p.rootMultiplicity w₀ ≤
      ((p + C (algebraMap ℝ ℂ t) * q).roots.filter (Ppred w₀)).card := by
    have htw₀ : |t| < δ₀' := by
      have h2 := hinf_le w₀ (Finset.mem_insert_self w₀ W)
      simp only [δ', ↓reduceDIte] at h2
      linarith
    have hw₀' : w₀ ∈ W' := Finset.mem_insert_self w₀ W
    have hfeq : (p + C (algebraMap ℝ ℂ t) * q).roots.filter (Ppred w₀) =
        (p + C (algebraMap ℝ ℂ t) * q).roots.filter fun z ↦ dist z w₀ < r₀' := by
      refine Multiset.filter_congr fun z _ ↦ ?_
      simp [Ppred, hw₀', r']
    rw [hfeq]
    exact hδ₀'_bound t htw₀
  have hbW : (∑ w ∈ W, p.rootMultiplicity w) ≤
      ∑ w ∈ W, ((p + C (algebraMap ℝ ℂ t) * q).roots.filter (Ppred w)).card := by
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hw' : w ∈ W' := Finset.mem_insert_of_mem hw
    have hw_ne : w ≠ w₀ := fun h ↦ hw₀_notMem (h ▸ hw)
    have htw : |t| < δw w hw := by
      have h2 := hinf_le w hw'
      simp only [δ', hw_ne, ↓reduceDIte] at h2
      linarith
    have hfeq : (p + C (algebraMap ℝ ℂ t) * q).roots.filter (Ppred w) =
        (p + C (algebraMap ℝ ℂ t) * q).roots.filter fun z ↦ dist z w < r w hw := by
      refine Multiset.filter_congr fun z _ ↦ ?_
      simp [Ppred, hw', r', hw_ne]
    rw [hfeq]
    exact hδw_bound w hw t htw
  linarith

/-! ### Intermediate Value Theorem root-finding helpers -/

/-- If `a < b` and `P.eval a * P.eval b < 0`, then `P` has a root in `(a, b)`. -/
theorem exists_root_Ioo_of_mul_neg (P : ℝ[X]) {a b : ℝ} (hab : a < b)
    (hmul : P.eval a * P.eval b < 0) :
    ∃ x ∈ Ioo a b, P.eval x = 0 := by
  rcases mul_neg_iff.mp hmul with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
  · have hmem : (0 : ℝ) ∈ Ioo (P.eval b) (P.eval a) := ⟨hb_neg, ha_pos⟩
    exact intermediate_value_Ioo' hab.le P.continuous.continuousOn hmem
  · have hmem : (0 : ℝ) ∈ Ioo (P.eval a) (P.eval b) := ⟨ha_neg, hb_pos⟩
    exact intermediate_value_Ioo hab.le P.continuous.continuousOn hmem

/-- If `a < b` and `P₀.eval a * P₀.eval b < 0`, then for all sufficiently small `t`,
`P₀ + C t * Q` has a root in `(a, b)`. -/
theorem exists_small_perturbation_root_Ioo (P₀ Q : ℝ[X]) {a b : ℝ} (hab : a < b)
    (hmul : P₀.eval a * P₀.eval b < 0) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∃ x ∈ Ioo a b, (P₀ + C t * Q).eval x = 0 := by
  let f : ℝ → ℝ := fun t ↦ (P₀ + C t * Q).eval a * (P₀ + C t * Q).eval b
  have hf_cont : Continuous f := by
    simp only [f, eval_add, eval_mul, eval_C]
    fun_prop
  have hf0 : f 0 < 0 := by simpa [f] using hmul
  obtain ⟨δ, hδ_pos, hδ_lt⟩ :=
    Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := 0)) (-f 0 / 2)
      (half_pos (neg_pos.mpr hf0))
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have hft : f t < 0 := by
    have hdiff := hδ_lt (by simpa [Real.dist_eq] using ht)
    rw [Real.dist_eq, abs_lt] at hdiff
    linarith
  exact exists_root_Ioo_of_mul_neg (P₀ + C t * Q) hab hft

/-- Splitting a local-minimum root `x₀` (`P₀(a) > 0`, `P₀(x₀) = 0`, `P₀(b) > 0`) into two simple
roots in `(a, x₀)` and `(x₀, b)` under `P₀ + C t * Q` (`t > 0` small) when `Q(x₀) < 0`. -/
theorem exists_small_perturbation_two_roots_of_lt (P₀ Q : ℝ[X]) {a x₀ b : ℝ}
    (hax : a < x₀) (hxb : x₀ < b)
    (ha : 0 < P₀.eval a) (hx₀ : P₀.eval x₀ = 0) (hb : 0 < P₀.eval b)
    (hQ : Q.eval x₀ < 0) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      ∃ x₁ ∈ Ioo a x₀, ∃ x₂ ∈ Ioo x₀ b,
        (P₀ + C t * Q).eval x₁ = 0 ∧ (P₀ + C t * Q).eval x₂ = 0 := by
  let δa : ℝ := if h : Q.eval a = 0 then 1 else P₀.eval a / (2 * |Q.eval a|)
  let δb : ℝ := if h : Q.eval b = 0 then 1 else P₀.eval b / (2 * |Q.eval b|)
  have hδa_pos : 0 < δa := by
    dsimp [δa]
    split_ifs with h
    · exact zero_lt_one
    · exact div_pos ha (mul_pos two_pos (abs_pos.mpr h))
  have hδb_pos : 0 < δb := by
    dsimp [δb]
    split_ifs with h
    · exact zero_lt_one
    · exact div_pos hb (mul_pos two_pos (abs_pos.mpr h))
  refine ⟨min δa δb, lt_min hδa_pos hδb_pos, fun t ht_pos ht_lt ↦ ?_⟩
  have hta : 0 < (P₀ + C t * Q).eval a := by
    simp only [eval_add, eval_mul, eval_C]
    dsimp [δa] at ht_lt
    split_ifs at ht_lt with hQa
    · rw [hQa, mul_zero, add_zero]
      exact ha
    · have ht1 : t < P₀.eval a / (2 * |Q.eval a|) := lt_of_lt_of_le ht_lt (min_le_left _ _)
      have h1 : t * |Q.eval a| < P₀.eval a / 2 := by
        have := (lt_div_iff₀ (mul_pos two_pos (abs_pos.mpr hQa))).mp ht1
        linarith
      have h2 : -(t * |Q.eval a|) ≤ t * Q.eval a := by
        have := neg_abs_le (Q.eval a)
        nlinarith
      linarith
  have htb : 0 < (P₀ + C t * Q).eval b := by
    simp only [eval_add, eval_mul, eval_C]
    dsimp [δb] at ht_lt
    split_ifs at ht_lt with hQb
    · rw [hQb, mul_zero, add_zero]
      exact hb
    · have ht1 : t < P₀.eval b / (2 * |Q.eval b|) := lt_of_lt_of_le ht_lt (min_le_right _ _)
      have h1 : t * |Q.eval b| < P₀.eval b / 2 := by
        have := (lt_div_iff₀ (mul_pos two_pos (abs_pos.mpr hQb))).mp ht1
        linarith
      have h2 : -(t * |Q.eval b|) ≤ t * Q.eval b := by
        have := neg_abs_le (Q.eval b)
        nlinarith
      linarith
  have htx₀ : (P₀ + C t * Q).eval x₀ < 0 := by
    simp only [eval_add, eval_mul, eval_C, hx₀, zero_add]
    exact mul_neg_of_pos_of_neg ht_pos hQ
  obtain ⟨x₁, hx₁_mem, hx₁_ev⟩ :=
    exists_root_Ioo_of_mul_neg (P₀ + C t * Q) hax (mul_neg_of_pos_of_neg hta htx₀)
  obtain ⟨x₂, hx₂_mem, hx₂_ev⟩ :=
    exists_root_Ioo_of_mul_neg (P₀ + C t * Q) hxb (mul_neg_of_neg_of_pos htx₀ htb)
  exact ⟨x₁, hx₁_mem, x₂, hx₂_mem, hx₁_ev, hx₂_ev⟩

/-- Splitting a local-maximum root `x₀` (`P₀(a) < 0`, `P₀(x₀) = 0`, `P₀(b) < 0`) into two simple
roots in `(a, x₀)` and `(x₀, b)` under `P₀ + C t * Q` (`t > 0` small) when `Q(x₀) > 0`. -/
theorem exists_small_perturbation_two_roots_of_gt (P₀ Q : ℝ[X]) {a x₀ b : ℝ}
    (hax : a < x₀) (hxb : x₀ < b)
    (ha : P₀.eval a < 0) (hx₀ : P₀.eval x₀ = 0) (hb : P₀.eval b < 0)
    (hQ : 0 < Q.eval x₀) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      ∃ x₁ ∈ Ioo a x₀, ∃ x₂ ∈ Ioo x₀ b,
        (P₀ + C t * Q).eval x₁ = 0 ∧ (P₀ + C t * Q).eval x₂ = 0 := by
  obtain ⟨δ, hδ, h⟩ := exists_small_perturbation_two_roots_of_lt (-P₀) (-Q) hax hxb
    (by simpa using neg_pos.mpr ha) (by simp [hx₀]) (by simpa using neg_pos.mpr hb)
    (by simpa using neg_neg_of_pos hQ)
  refine ⟨δ, hδ, fun t ht1 ht2 ↦ ?_⟩
  obtain ⟨x₁, hx₁, x₂, hx₂, hev₁, hev₂⟩ := h t ht1 ht2
  have hneg_poly : -P₀ + C t * -Q = -(P₀ + C t * Q) := by ring
  rw [hneg_poly, eval_neg, neg_eq_zero] at hev₁ hev₂
  exact ⟨x₁, hx₁, x₂, hx₂, hev₁, hev₂⟩

/-! ### Coefficient sign-pattern preservation helpers -/

/-- Small perturbations preserve a strict coefficient sign pattern `HasSignPattern a σ`. -/
theorem exists_small_perturbation_hasSignPattern {d : ℕ} {a : Fin d → ℝ} {σ : SignPattern d}
    (ha : HasSignPattern a σ) (b : Fin d → ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → HasSignPattern (fun j ↦ a j + t * b j) σ := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, fun _ _ ↦ ?_⟩
    rw [hasSignPattern_iff]
    intro j
    exact Fin.elim0 j
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  let j₀ : Fin d := ⟨0, hd_pos⟩
  have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  let δ : ℝ := Finset.univ.inf' huniv_ne fun j ↦ |a j| / (|b j| + 1)
  have hδ_pos : 0 < δ := by
    refine (Finset.lt_inf'_iff huniv_ne).mpr fun j _ ↦ ?_
    exact div_pos (abs_pos.mpr (hasSignPattern_iff.mp ha j).1) (by linarith [abs_nonneg (b j)])
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  rw [hasSignPattern_iff]
  intro j
  have htj : |t| < |a j| / (|b j| + 1) :=
    lt_of_lt_of_le ht (Finset.inf'_le (fun j ↦ |a j| / (|b j| + 1)) (Finset.mem_univ j))
  have hbound : |t * b j| < |a j| := by
    rw [abs_mul]
    have h1 : |t| * (|b j| + 1) < |a j| :=
      (lt_div_iff₀ (by linarith [abs_nonneg (b j)])).mp htj
    nlinarith [abs_nonneg t, abs_nonneg (b j)]
  have hj_ne : a j ≠ 0 := (hasSignPattern_iff.mp ha j).1
  have hj_dec : decide (0 < a j) = σ.signs j.castSucc := (hasSignPattern_iff.mp ha j).2
  rcases lt_trichotomy (a j) 0 with hjn | h0 | hjp
  · have hneg : a j + t * b j < 0 := by
      rw [abs_of_neg hjn] at hbound
      have := le_abs_self (t * b j)
      linarith
    refine ⟨hneg.ne, ?_⟩
    rw [← hj_dec]
    simp [not_lt.mpr hjn.le, not_lt.mpr hneg.le]
  · exact False.elim (hj_ne h0)
  · have hpos : 0 < a j + t * b j := by
      rw [abs_of_pos hjp] at hbound
      have := neg_abs_le (t * b j)
      linarith
    refine ⟨hpos.ne', ?_⟩
    rw [← hj_dec]
    simp [hjp, hpos]

/-- Adding `t * polyOf a` (`t > 0` small) to a polynomial `P₀` whose nonzero coefficients already
agree with `σ` yields coefficient tuple `coeffsOf d (P₀ + C t * polyOf a)` with
`HasSignPattern _ σ`. -/
theorem exists_small_add_poly_hasSignPattern {d : ℕ} (P₀ : ℝ[X]) {a : Fin d → ℝ}
    {σ : SignPattern d}
    (hP₀_signs : ∀ j : Fin d, P₀.coeff j.val ≠ 0 → decide (0 < P₀.coeff j.val) = σ.signs j.castSucc)
    (ha : HasSignPattern a σ) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → HasSignPattern (coeffsOf d (P₀ + C t * polyOf a)) σ := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, fun _ _ _ ↦ ?_⟩
    rw [hasSignPattern_iff]
    intro j
    exact Fin.elim0 j
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  let j₀ : Fin d := ⟨0, hd_pos⟩
  have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  let f : Fin d → ℝ := fun j ↦
    if P₀.coeff j.val = 0 then 1 else |P₀.coeff j.val| / (|a j| + 1)
  let δ : ℝ := Finset.univ.inf' huniv_ne f
  have hδ_pos : 0 < δ := by
    refine (Finset.lt_inf'_iff huniv_ne).mpr fun j _ ↦ ?_
    dsimp [f]
    split_ifs with hz
    · exact zero_lt_one
    · exact div_pos (abs_pos.mpr hz) (by linarith [abs_nonneg (a j)])
  refine ⟨δ, hδ_pos, fun t ht_pos ht_lt ↦ ?_⟩
  rw [hasSignPattern_iff]
  intro j
  rw [coeffsOf_apply, coeff_add, coeff_C_mul, coeff_polyOf_of_lt a j.2]
  have hj_ne : a j ≠ 0 := (hasSignPattern_iff.mp ha j).1
  have hj_dec : decide (0 < a j) = σ.signs j.castSucc := (hasSignPattern_iff.mp ha j).2
  by_cases hz : P₀.coeff j.val = 0
  · rw [hz, zero_add]
    refine ⟨mul_ne_zero ht_pos.ne' hj_ne, ?_⟩
    rw [← hj_dec]
    simp [mul_pos_iff_of_pos_left ht_pos]
  · have htj : t < |P₀.coeff j.val| / (|a j| + 1) := by
      have h1 : δ ≤ f j := Finset.inf'_le f (Finset.mem_univ j)
      simpa [f, hz] using lt_of_lt_of_le ht_lt h1
    have hbound : |t * a j| < |P₀.coeff j.val| := by
      rw [abs_mul, abs_of_pos ht_pos]
      have h1 : t * (|a j| + 1) < |P₀.coeff j.val| :=
        (lt_div_iff₀ (by linarith [abs_nonneg (a j)])).mp htj
      nlinarith [abs_nonneg (a j)]
    have hP₀_dec : decide (0 < P₀.coeff j.val) = σ.signs j.castSucc := hP₀_signs j hz
    rcases lt_trichotomy (P₀.coeff j.val) 0 with hpn | h0 | hpp
    · have hneg : P₀.coeff j.val + t * a j < 0 := by
        rw [abs_of_neg hpn] at hbound
        have := le_abs_self (t * a j)
        linarith
      refine ⟨hneg.ne, ?_⟩
      rw [← hP₀_dec]
      simp [not_lt.mpr hpn.le, not_lt.mpr hneg.le]
    · exact False.elim (hz h0)
    · have hpos : 0 < P₀.coeff j.val + t * a j := by
        rw [abs_of_pos hpp] at hbound
        have := neg_abs_le (t * a j)
        linarith
      refine ⟨hpos.ne', ?_⟩
      rw [← hP₀_dec]
      simp [hpp, hpos]

end

end Papers.arxiv_2109_07182

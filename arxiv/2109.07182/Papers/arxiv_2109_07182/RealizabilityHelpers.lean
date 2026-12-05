module

public import Papers.arxiv_2109_07182.Defs
public import Papers.arxiv_2109_07182.Perturbation
public import Papers.arxiv_2109_07182.Z2Action
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RuleOfSigns

/-!
# Shared Realizability, Parity, and Perturbation Helpers

This module provides shared helper lemmas used in the proofs of Theorems 2, 3, 4, and 5:

- `stdWitness`, `hasSignPattern_stdWitness`: canonical $\pm 1$ coefficient vector realizing a
  sign pattern $\sigma$.
- `even_signChanges_iff_signs_zero`, `compat_even_deg_sum_two`, `compat_two_one`: parity of sign
  changes vs. constant-term sign and structural characterizations of Descartes compatibility for
  $pos + neg = 2$ (even degree) and $(2, 1)$.
- `normalizeMonic`, `realizes_add_stdWitness`: perturbing a degree-$d$ polynomial whose nonzero
  coefficients match $\sigma$ by $\eta \cdot \mathrm{polyOf}(\mathrm{stdWitness}\,\sigma)$ to
  realize $(\sigma, (pos, neg))$.
- `roots_card_le_three_of_three_monotone`, `roots_card_le_two_of_two_monotone`: real-root count
  upper bounds from monotonicity intervals and non-vanishing derivative at roots.
- `eval_sub_eval_neg_of_even`, `eval_sub_eval_neg_of_odd`: parity decomposition of `polyOf a`.

## Source correspondence

- `disconnect.tex` (`arXiv:2109.07182`, CC0 1.0):
  Sections 2 and 4–5 (`\label{tm2realroots}`, `\label{tm21}`, `\label{tmD}`).
-/

namespace Papers.arxiv_2109_07182

open Polynomial Metric Set

public section

/-! ### Canonical $\pm 1$ sign-pattern witness and normalization -/

/-- Canonical coefficient vector with entries $\pm 1$ matching a sign pattern `σ`. -/
@[expose]
noncomputable def stdWitness {d : ℕ} (σ : SignPattern d) : Fin d → ℝ :=
  fun j ↦ if σ.signs j.castSucc then 1 else -1

theorem hasSignPattern_stdWitness {d : ℕ} (σ : SignPattern d) :
    HasSignPattern (stdWitness σ) σ := by
  rw [hasSignPattern_iff]
  intro j
  by_cases h : σ.signs j.castSucc = true <;> simp [stdWitness, h]

/-- Rescale a nonzero polynomial by its leading coefficient so that it becomes monic. -/
@[expose]
noncomputable def normalizeMonic (P : ℝ[X]) : ℝ[X] :=
  C (P.leadingCoeff)⁻¹ * P

theorem normalizeMonic_monic {P : ℝ[X]} (hP : P ≠ 0) :
    (normalizeMonic P).Monic := by
  rw [Monic, normalizeMonic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hP)]

theorem normalizeMonic_natDegree {P : ℝ[X]} (hP : P ≠ 0) :
    (normalizeMonic P).natDegree = P.natDegree := by
  rw [normalizeMonic,
    Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP))]

theorem normalizeMonic_eval {P : ℝ[X]} (x : ℝ) :
    (normalizeMonic P).eval x = (P.leadingCoeff)⁻¹ * P.eval x := by
  simp [normalizeMonic]

theorem normalizeMonic_roots {P : ℝ[X]} (hP : P ≠ 0) :
    (normalizeMonic P).roots = P.roots := by
  rw [normalizeMonic,
    Polynomial.roots_C_mul _ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP))]

theorem hasSignPattern_coeffsOf_normalizeMonic {d : ℕ} {P : ℝ[X]} {σ : SignPattern d}
    (hlc : 0 < P.leadingCoeff) (ha : HasSignPattern (coeffsOf d P) σ) :
    HasSignPattern (coeffsOf d (normalizeMonic P)) σ := by
  rw [hasSignPattern_iff] at ha ⊢
  intro j
  rw [coeffsOf_apply, normalizeMonic, coeff_C_mul]
  have hinv : 0 < (P.leadingCoeff)⁻¹ := inv_pos.mpr hlc
  have hj := ha j
  rw [coeffsOf_apply] at hj
  refine ⟨mul_ne_zero hinv.ne' hj.1, ?_⟩
  have hdec : decide (0 < (P.leadingCoeff)⁻¹ * P.coeff j.val) = decide (0 < P.coeff j.val) := by
    rw [decide_eq_decide]
    exact mul_pos_iff_of_pos_left hinv
  rw [hdec]
  exact hj.2

/-- Adding small `η * polyOf (stdWitness σ)` (`η > 0`) to a degree-`d` polynomial `P₀`
(`0 < P₀.leadingCoeff`, nonzero coefficients matching `σ`, `d - (pos + neg)` non-real roots,
and `pos`/`neg` simple sign-change intervals) produces a monic realization of `(σ, (pos, neg))`
with roots preserved inside the given intervals. -/
theorem exists_realizes_of_intervals {d pos neg : ℕ} (P₀ : ℝ[X]) (σ : SignPattern d)
    (hdeg : P₀.natDegree = d) (hlc : 0 < P₀.leadingCoeff)
    (hP₀_signs : ∀ j : Fin d, P₀.coeff j.val ≠ 0 →
      decide (0 < P₀.coeff j.val) = σ.signs j.castSucc)
    (hnr : d - (pos + neg) ≤
      ((P₀.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card)
    (aP bP : Fin pos → ℝ)
    (haP_pos : ∀ i, 0 < aP i) (habP : ∀ i, aP i < bP i)
    (hP_disj : ∀ i j, i ≠ j → bP i ≤ aP j ∨ bP j ≤ aP i)
    (hP_mul : ∀ i, P₀.eval (aP i) * P₀.eval (bP i) < 0)
    (aN bN : Fin neg → ℝ)
    (hbN_neg : ∀ i, bN i < 0) (habN : ∀ i, aN i < bN i)
    (hN_disj : ∀ i j, i ≠ j → bN i ≤ aN j ∨ bN j ≤ aN i)
    (hN_mul : ∀ i, P₀.eval (aN i) * P₀.eval (bN i) < 0) :
    ∃ a : Fin d → ℝ,
      Realizes a σ pos neg ∧
      (∀ i : Fin pos, ∃ x ∈ Ioo (aP i) (bP i), (polyOf a).eval x = 0) ∧
      (∀ i : Fin neg, ∃ x ∈ Ioo (aN i) (bN i), (polyOf a).eval x = 0) := by
  classical
  have hP₀_ne : P₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hlc.ne'
  let Q : ℝ[X] := polyOf (stdWitness σ)
  obtain ⟨δ_s, hδ_s_pos, hs⟩ :=
    exists_small_add_poly_hasSignPattern P₀ hP₀_signs (hasSignPattern_stdWitness σ)
  obtain ⟨δ_nr, hδ_nr_pos, hnr_pert⟩ := exists_small_perturbation_nonreal_ge P₀ Q hP₀_ne
  have hP_ivl : ∀ i : Fin pos, ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      ∃ x ∈ Ioo (aP i) (bP i), (P₀ + C t * Q).eval x = 0 :=
    fun i ↦ exists_small_perturbation_root_Ioo P₀ Q (habP i) (hP_mul i)
  have hN_ivl : ∀ i : Fin neg, ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      ∃ x ∈ Ioo (aN i) (bN i), (P₀ + C t * Q).eval x = 0 :=
    fun i ↦ exists_small_perturbation_root_Ioo P₀ Q (habN i) (hN_mul i)
  choose δ_P hδ_P_pos hP_pert using hP_ivl
  choose δ_N hδ_N_pos hN_pert using hN_ivl
  let δP_min : ℝ := if h : 0 < pos then
    Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ δ_P else 1
  have hδP_min_pos : 0 < δP_min := by
    dsimp [δP_min]
    split_ifs with h
    · exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_P_pos i
    · exact zero_lt_one
  let δN_min : ℝ := if h : 0 < neg then
    Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ δ_N else 1
  have hδN_min_pos : 0 < δN_min := by
    dsimp [δN_min]
    split_ifs with h
    · exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_N_pos i
    · exact zero_lt_one
  let η : ℝ := min (min δ_s δ_nr) (min δP_min δN_min) / 2
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < min (min δ_s δ_nr) (min δP_min δN_min) := half_lt_self (by positivity)
  let R : ℝ[X] := P₀ + C η * Q
  have hR_coeff_d : R.coeff d = P₀.leadingCoeff + η := by
    simp only [R, Q, coeff_add, coeff_C_mul, coeff_polyOf_self, mul_one]
    rw [← hdeg, leadingCoeff]
  have hR_coeff_d_pos : 0 < R.coeff d := by linarith
  have hR_deg : R.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
    · simp only [R, Q, coeff_add, coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt (by omega : P₀.natDegree < k),
        coeff_polyOf_of_gt _ hk, mul_zero, add_zero]
    · exact le_natDegree_of_ne_zero hR_coeff_d_pos.ne'
  have hR_lc : 0 < R.leadingCoeff := by rwa [leadingCoeff, hR_deg]
  have hR_ne : R ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hR_lc.ne'
  have hR_sign : HasSignPattern (coeffsOf d R) σ :=
    hs η hη_pos (lt_of_lt_of_le hη_lt (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hη_nr : |η| < δ_nr := by
    rw [abs_of_pos hη_pos]
    exact lt_of_lt_of_le hη_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  obtain ⟨_, hnr_R⟩ := hnr_pert η hη_nr
  let M : ℝ[X] := normalizeMonic R
  let a : Fin d → ℝ := coeffsOf d M
  have hM_mon : M.Monic := normalizeMonic_monic hR_ne
  have hM_deg : M.natDegree = d := by rw [normalizeMonic_natDegree hR_ne, hR_deg]
  have ha_poly : polyOf a = M := polyOf_coeffsOf hM_mon hM_deg
  have ha_sign : HasSignPattern a σ := hasSignPattern_coeffsOf_normalizeMonic hR_lc hR_sign
  have hR_card_le : R.roots.card ≤ pos + neg := by
    by_cases hsum : pos + neg ≤ d
    · exact roots_card_le_of_nonreal_ge hR_ne hR_deg hsum (hnr.trans hnr_R)
    · calc R.roots.card ≤ R.natDegree := Polynomial.card_roots' R
        _ = d := hR_deg
        _ ≤ pos + neg := by omega
  have ha_card_le : (polyOf a).roots.card ≤ pos + neg := by
    rwa [ha_poly, normalizeMonic_roots hR_ne]
  have hP_roots : ∀ i : Fin pos, ∃ x ∈ Ioo (aP i) (bP i), R.eval x = 0 := fun i ↦ by
    have hhi : 0 < pos := Fin.pos i
    have h1 : η < δP_min :=
      lt_of_lt_of_le hη_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : δP_min ≤ δ_P i := by
      dsimp [δP_min]
      split_ifs
      exact Finset.inf'_le δ_P (Finset.mem_univ i)
    exact hP_pert i η (by rw [abs_of_pos hη_pos]; linarith)
  have hN_roots : ∀ i : Fin neg, ∃ x ∈ Ioo (aN i) (bN i), R.eval x = 0 := fun i ↦ by
    have hhi : 0 < neg := Fin.pos i
    have h1 : η < δN_min :=
      lt_of_lt_of_le hη_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 : δN_min ≤ δ_N i := by
      dsimp [δN_min]
      split_ifs
      exact Finset.inf'_le δ_N (Finset.mem_univ i)
    exact hN_pert i η (by rw [abs_of_pos hη_pos]; linarith)
  choose xP hxP_mem hxP_ev using hP_roots
  choose xN hxN_mem hxN_ev using hN_roots
  have hxP_inj : Function.Injective xP := by
    intro i j heq
    by_contra hne
    have h1 := hxP_mem i
    have h2 := hxP_mem j
    rcases hP_disj i j hne with hle | hle <;> linarith [h1.1, h1.2, h2.1, h2.2, heq]
  have hxN_inj : Function.Injective xN := by
    intro i j heq
    by_contra hne
    have h1 := hxN_mem i
    have h2 := hxN_mem j
    rcases hN_disj i j hne with hle | hle <;> linarith [h1.1, h1.2, h2.1, h2.2, heq]
  have hreal : Realizes a σ pos neg := by
    refine realizes_of_bounds ha_sign ha_card_le (Finset.univ.image xP) ?_ ?_
      (Finset.univ.image xN) ?_ ?_
    · rw [Finset.card_image_of_injective _ hxP_inj, Finset.card_fin]
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
      refine ⟨(haP_pos i).trans (hxP_mem i).1, ?_⟩
      rw [ha_poly, IsRoot.def, normalizeMonic_eval, hxP_ev i, mul_zero]
    · rw [Finset.card_image_of_injective _ hxN_inj, Finset.card_fin]
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
      refine ⟨(hxN_mem i).2.trans (hbN_neg i), ?_⟩
      rw [ha_poly, IsRoot.def, normalizeMonic_eval, hxN_ev i, mul_zero]
  refine ⟨a, hreal, ?_, ?_⟩
  · intro i
    refine ⟨xP i, hxP_mem i, ?_⟩
    rw [ha_poly, normalizeMonic_eval, hxP_ev i, mul_zero]
  · intro i
    refine ⟨xN i, hxN_mem i, ?_⟩
    rw [ha_poly, normalizeMonic_eval, hxN_ev i, mul_zero]

/-! ### Asymptotic signs and sign-pattern parity -/

theorem exists_large_pos_same_sign_leadingCoeff (P : ℝ[X]) (hP : P ≠ 0) :
    ∃ M > 0, 0 < P.leadingCoeff * P.eval M := by
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  by_cases hdeg : P.natDegree = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, eval_C, Polynomial.leadingCoeff_C]
    exact mul_self_pos.mpr (by simpa [leadingCoeff, hdeg] using hlc)
  · let B : ℝ := ∑ k ∈ Finset.range P.natDegree, |P.coeff k|
    let M : ℝ := max 1 (1 + B / |P.leadingCoeff|)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    refine ⟨M, hMpos, ?_⟩
    have heval : P.eval M = P.leadingCoeff * M ^ P.natDegree +
        ∑ k ∈ Finset.range P.natDegree, P.coeff k * M ^ k := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      rfl
    have hrem_abs : |∑ k ∈ Finset.range P.natDegree, P.coeff k * M ^ k| ≤
        B * M ^ (P.natDegree - 1) := by
      calc |∑ k ∈ Finset.range P.natDegree, P.coeff k * M ^ k|
          ≤ ∑ k ∈ Finset.range P.natDegree, |P.coeff k * M ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range P.natDegree, |P.coeff k| * M ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_of_pos (pow_pos hMpos k)]
        _ ≤ ∑ k ∈ Finset.range P.natDegree, |P.coeff k| * M ^ (P.natDegree - 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : k ≤ P.natDegree - 1 := by
              have := Finset.mem_range.mp hk
              omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hk_le) (abs_nonneg _)
        _ = B * M ^ (P.natDegree - 1) := (Finset.sum_mul _ _ _).symm
    have hdom : B * M ^ (P.natDegree - 1) < |P.leadingCoeff| * M ^ P.natDegree := by
      have hpow_eq : M ^ P.natDegree = M * M ^ (P.natDegree - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hdeg)]
        rw [pow_succ']
      rw [hpow_eq, ← mul_assoc]
      refine mul_lt_mul_of_pos_right ?_ (pow_pos hMpos _)
      have hMgt : B / |P.leadingCoeff| < M := by
        have hle : 1 + B / |P.leadingCoeff| ≤ M := le_max_right _ _
        linarith
      have hlt := (div_lt_iff₀ (abs_pos.mpr hlc)).mp hMgt
      rwa [mul_comm] at hlt
    have habs_lt : |∑ k ∈ Finset.range P.natDegree, P.coeff k * M ^ k| <
        |P.leadingCoeff| * M ^ P.natDegree := lt_of_le_of_lt hrem_abs hdom
    rw [heval, mul_add]
    have hmain : 0 < P.leadingCoeff * (P.leadingCoeff * M ^ P.natDegree) := by
      have : P.leadingCoeff * (P.leadingCoeff * M ^ P.natDegree) =
          (P.leadingCoeff * P.leadingCoeff) * M ^ P.natDegree := by ring
      rw [this]
      exact mul_pos (mul_self_pos.mpr hlc) (pow_pos hMpos _)
    have hcross : |P.leadingCoeff * ∑ k ∈ Finset.range P.natDegree, P.coeff k * M ^ k| <
        P.leadingCoeff * (P.leadingCoeff * M ^ P.natDegree) := by
      rw [abs_mul]
      have h1 : |P.leadingCoeff| * |∑ k ∈ Finset.range P.natDegree, P.coeff k * M ^ k| <
          |P.leadingCoeff| * (|P.leadingCoeff| * M ^ P.natDegree) :=
        mul_lt_mul_of_pos_left habs_lt (abs_pos.mpr hlc)
      have h2 : |P.leadingCoeff| * (|P.leadingCoeff| * M ^ P.natDegree) =
          P.leadingCoeff * (P.leadingCoeff * M ^ P.natDegree) := by
        rw [← mul_assoc, ← sq, sq_abs]
        ring
      linarith
    linarith [neg_abs_le (P.leadingCoeff * ∑ k ∈ Finset.range P.natDegree, P.coeff k * M ^ k)]

theorem even_countP_pos_roots_iff :
    ∀ (n : ℕ) (P : ℝ[X]), P ≠ 0 → P.eval 0 ≠ 0 → P.roots.countP (0 < ·) = n →
      (Even n ↔ (0 < P.leadingCoeff ↔ 0 < P.eval 0))
  | 0, P, hP, h0, hcnt => by
    have hno_pos : ∀ x : ℝ, 0 < x → P.eval x ≠ 0 := by
      intro x hx hev
      have hmem : x ∈ P.roots := (mem_roots hP).mpr hev
      have hpos : 0 < P.roots.countP (0 < ·) :=
        Multiset.countP_pos.mpr ⟨x, hmem, hx⟩
      rw [hcnt] at hpos
      omega
    obtain ⟨M, hMpos, hMsign⟩ := exists_large_pos_same_sign_leadingCoeff P hP
    have h0M : 0 < P.eval 0 * P.eval M := by
      by_contra hle
      push Not at hle
      have hlt : P.eval 0 * P.eval M < 0 := by
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        rcases mul_eq_zero.mp heq with h0' | hM'
        · exact h0 h0'
        · exact hno_pos M hMpos hM'
      obtain ⟨r, hr_mem, hr_ev⟩ := exists_root_Ioo_of_mul_neg P hMpos hlt
      exact hno_pos r hr_mem.1 hr_ev
    simp only [Even.zero, true_iff]
    constructor
    · intro hlc
      have hM : 0 < P.eval M := by
        rcases mul_pos_iff.mp hMsign with ⟨_, h⟩ | ⟨hneg, _⟩
        · exact h
        · linarith
      rcases mul_pos_iff.mp h0M with ⟨h0', _⟩ | ⟨_, hM'⟩
      · exact h0'
      · linarith
    · intro hev0
      have hM : 0 < P.eval M := by
        rcases mul_pos_iff.mp h0M with ⟨_, h⟩ | ⟨_, _⟩
        · exact h
        · linarith
      rcases mul_pos_iff.mp hMsign with ⟨hlc, _⟩ | ⟨_, hM'⟩
      · exact hlc
      · linarith
  | n + 1, P, hP, h0, hcnt => by
    have hpos_ex : ∃ r ∈ P.roots, 0 < r :=
      Multiset.countP_pos.mp (by rw [hcnt]; omega)
    obtain ⟨r, hr_mem, hr_pos⟩ := hpos_ex
    have hr_root : P.IsRoot r := (mem_roots hP).mp hr_mem
    obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hr_root
    have hQ : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ hP)
    have hQ0 : Q.eval 0 ≠ 0 := by
      intro hQ0
      apply h0
      rw [hPQ, eval_mul, hQ0, mul_zero]
    have hroots_eq : P.roots = r ::ₘ Q.roots := by
      rw [hPQ, Polynomial.roots_mul (by rwa [← hPQ])]
      simp [Polynomial.roots_X_sub_C]
    have hcntQ : Q.roots.countP (0 < ·) = n := by
      rw [hroots_eq, Multiset.countP_cons_of_pos _ hr_pos] at hcnt
      exact Nat.succ_inj.mp hcnt
    have ih := even_countP_pos_roots_iff n Q hQ hQ0 hcntQ
    have hlc_eq : P.leadingCoeff = Q.leadingCoeff := by
      rw [hPQ, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C, one_mul]
    have hev0_eq : P.eval 0 = -r * Q.eval 0 := by
      rw [hPQ, eval_mul, eval_sub, eval_X, eval_C]
      ring
    have hparity : Even (n + 1) ↔ ¬ Even n := Nat.even_add_one
    rw [hparity, ih, hlc_eq, hev0_eq]
    have hQ0_pos : 0 < -r * Q.eval 0 ↔ Q.eval 0 < 0 := by
      constructor
      · intro h
        rcases mul_pos_iff.mp h with ⟨_, hq⟩ | ⟨_, hq⟩
        · linarith
        · exact hq
      · intro h
        exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr_pos) h
    rw [hQ0_pos]
    constructor
    · intro hneg_iff
      constructor
      · intro hlc
        have hnotQ0 : ¬ (0 < Q.eval 0) := fun hq ↦ hneg_iff ⟨fun _ ↦ hq, fun _ ↦ hlc⟩
        exact lt_of_le_of_ne (not_lt.mp hnotQ0) hQ0
      · intro hq_neg
        by_contra hnot_lc
        have hlc_neg : Q.leadingCoeff < 0 :=
          lt_of_le_of_ne (not_lt.mp hnot_lc) (Polynomial.leadingCoeff_ne_zero.mpr hQ)
        exact hneg_iff ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · intro hiff hQiff
      by_cases hlc : 0 < Q.leadingCoeff
      · have h1 := hQiff.mp hlc
        have h2 := hiff.mp hlc
        linarith
      · have hlc_neg : Q.leadingCoeff < 0 :=
          lt_of_le_of_ne (not_lt.mp hlc) (Polynomial.leadingCoeff_ne_zero.mpr hQ)
        have hq_neg : Q.eval 0 < 0 := by
          by_contra hq_nonneg
          have hq_pos : 0 < Q.eval 0 := lt_of_le_of_ne (not_lt.mp hq_nonneg) hQ0.symm
          linarith [hQiff.mpr hq_pos]
        linarith [hiff.mpr hq_neg]

theorem eval_polyOf_zero_of_pos {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) :
    (polyOf a).eval 0 = a ⟨0, hd⟩ := by
  rcases d with _ | d
  · omega
  · rw [eval_polyOf, Fin.sum_univ_succ]
    simp

theorem even_signChanges_iff_signs_zero {d : ℕ} (σ : SignPattern d) :
    Even σ.signChanges ↔ σ.signs 0 = true := by
  rcases d with _ | d
  · have hP : polyOf (stdWitness σ) = 1 := by rw [polyOf_def]; simp
    have hc0 : σ.signChanges = 0 := by
      rw [← signVariations_polyOf_eq (hasSignPattern_stdWitness σ), hP, ← C_1,
        ← monomial_zero_left, Polynomial.signVariations_monomial]
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [hc0, h0, σ.leading_pos]
    simp
  · let P := polyOf (stdWitness σ)
    have hP_ne : P ≠ 0 := polyOf_ne_zero _
    have hP0 : P.eval 0 ≠ 0 := by
      rw [eval_polyOf_zero_of_pos (Nat.succ_pos d)]
      exact (hasSignPattern_iff.mp (hasSignPattern_stdWitness σ) ⟨0, Nat.succ_pos d⟩).1
    have hdesc := Polynomial.descartes_rule_of_signs P
    rw [signVariations_polyOf_eq (hasSignPattern_stdWitness σ)] at hdesc
    have hparity : Even σ.signChanges ↔ Even (P.roots.countP (0 < ·)) := by
      have hsub := Nat.even_sub hdesc.1
      rw [hsub] at hdesc
      tauto
    rw [hparity, even_countP_pos_roots_iff _ P hP_ne hP0 rfl]
    have hlc : 0 < P.leadingCoeff := by
      rw [(monic_polyOf _).leadingCoeff]
      exact zero_lt_one
    simp only [hlc, true_iff]
    rw [eval_polyOf_zero_of_pos (Nat.succ_pos d)]
    by_cases h0 : σ.signs 0 = true <;> simp [stdWitness, h0]

theorem compat_even_deg_sum_two {d : ℕ} {σ : SignPattern d} {pos neg : ℕ}
    (hsum : pos + neg = 2) (hcompat : IsCompatible σ pos neg) :
    2 ≤ d ∧
      ((σ.signs 0 = true ∧ ((pos = 2 ∧ neg = 0 ∧ 2 ≤ σ.signChanges) ∨
        (pos = 0 ∧ neg = 2 ∧ 2 ≤ σ.signPreservations))) ∨
       (σ.signs 0 = false ∧ pos = 1 ∧ neg = 1 ∧ 1 ≤ σ.signChanges ∧
         1 ≤ σ.signPreservations)) := by
  rw [isCompatible_iff] at hcompat
  rcases hcompat with ⟨hpos_le, hpos_even, hneg_le, hneg_even⟩
  have hcp := σ.signChanges_add_signPreservations
  have hparity : Even pos ↔ Even σ.signChanges := by
    have hsub := Nat.even_sub hpos_le
    rw [hsub] at hpos_even
    tauto
  have h0iff := even_signChanges_iff_signs_zero σ
  cases h0 : σ.signs 0
  · have hnot_even_c : ¬ Even σ.signChanges := by
      rw [h0iff, h0]
      simp
    have hnot_even_pos : ¬ Even pos := fun hp ↦ hnot_even_c (hparity.mp hp)
    have hpos1 : pos = 1 := by
      rcases Nat.even_or_odd pos with he | ⟨k, rfl⟩
      · exact False.elim (hnot_even_pos he)
      · omega
    have hneg1 : neg = 1 := by omega
    have hc1 : 1 ≤ σ.signChanges := by omega
    have hp1 : 1 ≤ σ.signPreservations := by omega
    refine ⟨by linarith, Or.inr ⟨rfl, hpos1, hneg1, hc1, hp1⟩⟩
  · have heven_c : Even σ.signChanges := h0iff.mpr h0
    have heven_pos : Even pos := hparity.mpr heven_c
    have hcases : (pos = 2 ∧ neg = 0) ∨ (pos = 0 ∧ neg = 2) := by
      rcases heven_pos with ⟨k, hk⟩
      omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by linarith, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, hpos_le⟩⟩⟩
    · refine ⟨by linarith, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl, hneg_le⟩⟩⟩

theorem compat_two_one {d : ℕ} {σ : SignPattern d} (hcompat : IsCompatible σ 2 1) :
    Odd d ∧ 3 ≤ d ∧ σ.signs 0 = true ∧ 2 ≤ σ.signChanges ∧ 1 ≤ σ.signPreservations := by
  rw [isCompatible_iff] at hcompat
  rcases hcompat with ⟨hpos_le, hpos_even, hneg_le, hneg_even⟩
  have hcp := σ.signChanges_add_signPreservations
  have heven_c : Even σ.signChanges := by
    have hsub := Nat.even_sub hpos_le
    rw [hsub] at hpos_even
    exact hpos_even.mpr even_two
  have hodd_p : Odd σ.signPreservations := by
    have hsub := Nat.even_sub hneg_le
    rw [hsub] at hneg_even
    by_cases hp : Even σ.signPreservations
    · exact absurd (hneg_even.mp hp) Nat.not_even_one
    · exact Nat.not_even_iff_odd.mp hp
  have hodd_d : Odd d := by
    rw [← hcp]
    exact heven_c.add_odd hodd_p
  have h0 : σ.signs 0 = true := (even_signChanges_iff_signs_zero σ).mp heven_c
  exact ⟨hodd_d, by linarith, h0, hpos_le, hneg_le⟩

private lemma signVariations_sum_X_pow_eq_zero :
    ∀ d : ℕ, (X ^ d + ∑ j : Fin d, (X : ℝ[X]) ^ j.val).signVariations = 0
  | 0 => by
    simp [← C_1, ← monomial_zero_left, Polynomial.signVariations_monomial]
  | n + 1 => by
    let P : ℝ[X] := X ^ (n + 1) + ∑ j : Fin (n + 1), (X : ℝ[X]) ^ j.val
    have hP_eq : P = polyOf (fun _ : Fin (n + 1) ↦ (1 : ℝ)) := by
      dsimp [P]
      rw [polyOf_def]
      simp
    have hP_ne : P ≠ 0 := by rw [hP_eq]; exact polyOf_ne_zero _
    have herase : P.eraseLead = X ^ n + ∑ j : Fin n, (X : ℝ[X]) ^ j.val := by
      rw [hP_eq]
      ext k
      rw [Polynomial.eraseLead_coeff, natDegree_polyOf]
      split_ifs with hkn
      · subst hkn
        rw [coeff_add, coeff_X_pow, ite_eq_right_iff.mpr (by omega), zero_add,
          Polynomial.finsetSum_coeff]
        refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
        rw [coeff_X_pow, ite_eq_right_iff.mpr (by omega)]
      · rcases lt_trichotomy k (n + 1) with hlt | rfl | hgt
        · rw [coeff_polyOf_of_lt _ hlt, coeff_add, coeff_X_pow]
          rcases lt_trichotomy k n with hkn' | hkn_eq | hkn'
          · rw [ite_eq_right_iff.mpr (by omega), zero_add, Polynomial.finsetSum_coeff]
            rw [Finset.sum_eq_single ⟨k, hkn'⟩]
            · simp
            · intro j _ hne
              have : k ≠ j.val := fun h ↦ hne (Fin.ext h.symm)
              simp [this]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ _))
          · subst k
            rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), Polynomial.finsetSum_coeff]
            have hsum0 : ∑ j : Fin n, ((X : ℝ[X]) ^ j.val).coeff n = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              rw [coeff_X_pow, ite_eq_right_iff.mpr (by omega)]
            rw [hsum0, add_zero]
          · omega
        · exact False.elim (hkn rfl)
        · rw [coeff_polyOf_of_gt _ hgt, coeff_add, coeff_X_pow, ite_eq_right_iff.mpr (by omega),
            zero_add, Polynomial.finsetSum_coeff]
          refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
          rw [coeff_X_pow, ite_eq_right_iff.mpr (by omega)]
    rw [Polynomial.signVariations_eq_eraseLead_add_ite hP_ne, herase,
      signVariations_sum_X_pow_eq_zero n, zero_add]
    have hlc1 : P.leadingCoeff = 1 := by
      rw [hP_eq]
      exact (monic_polyOf _).leadingCoeff
    have hlc2 : (X ^ n + ∑ j : Fin n, (X : ℝ[X]) ^ j.val).leadingCoeff = 1 := by
      have : X ^ n + ∑ j : Fin n, (X : ℝ[X]) ^ j.val = polyOf (fun _ : Fin n ↦ (1 : ℝ)) := by
        rw [polyOf_def]
        simp
      rw [this]
      exact (monic_polyOf _).leadingCoeff
    simp [hlc1, hlc2]

theorem exists_false_of_two_signChanges {d : ℕ} {σ : SignPattern d}
    (hc : 2 ≤ σ.signChanges) :
    ∃ j : Fin d, σ.signs j.castSucc = false := by
  by_contra hall
  push Not at hall
  have hw : polyOf (stdWitness σ) = X ^ d + ∑ j : Fin d, (X : ℝ[X]) ^ j.val := by
    rw [polyOf_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : σ.signs j.castSucc = true := by
      cases h : σ.signs j.castSucc
      · exact False.elim (hall j h)
      · rfl
    simp [stdWitness, hj]
  have hc0 : σ.signChanges = 0 := by
    rw [← signVariations_polyOf_eq (hasSignPattern_stdWitness σ), hw,
      signVariations_sum_X_pow_eq_zero]
  omega

/-! ### Even/odd decomposition and monotone root-count bounds -/

theorem eval_sub_eval_neg_of_even {d : ℕ} (hd : Even d) (a : Fin d → ℝ) (x : ℝ) :
    (polyOf a).eval x - (polyOf a).eval (-x) =
      2 * ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ Odd j.val), a j * x ^ j.val := by
  simp only [eval_polyOf, hd.neg_pow]
  have hsum : (∑ j : Fin d, a j * x ^ j.val) - (∑ j : Fin d, a j * (-x) ^ j.val) =
      2 * ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ Odd j.val), a j * x ^ j.val := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Nat.even_or_odd j.val with hj | hj
    · have hnot : ¬ Odd j.val := Nat.not_odd_iff_even.mpr hj
      simp [hj.neg_pow, hnot]
    · simp only [hj.neg_pow, hj, ↓reduceIte]
      ring
  linarith

theorem eval_sub_eval_neg_of_odd {d : ℕ} (hd : Odd d) (a : Fin d → ℝ) (x : ℝ) :
    (polyOf a).eval x - (polyOf a).eval (-x) =
      2 * (x ^ d + ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ Odd j.val), a j * x ^ j.val) := by
  simp only [eval_polyOf, hd.neg_pow]
  have hsum : (∑ j : Fin d, a j * x ^ j.val) - (∑ j : Fin d, a j * (-x) ^ j.val) =
      2 * ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ Odd j.val), a j * x ^ j.val := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Nat.even_or_odd j.val with hj | hj
    · have hnot : ¬ Odd j.val := Nat.not_odd_iff_even.mpr hj
      simp [hj.neg_pow, hnot]
    · simp only [hj.neg_pow, hj, ↓reduceIte]
      ring
  linarith

theorem rootMultiplicity_le_one_of_deriv_ne_zero {P : ℝ[X]} {r : ℝ}
    (hderiv : (derivative P).eval r ≠ 0) :
    P.rootMultiplicity r ≤ 1 := by
  by_contra hgt
  have hge : 2 ≤ P.rootMultiplicity r := by omega
  obtain ⟨Q, hQ⟩ := dvd_trans (pow_dvd_pow (X - C r) hge) (pow_rootMultiplicity_dvd P r)
  have hd : derivative P = C 2 * (X - C r) * Q + (X - C r) ^ 2 * derivative Q := by
    rw [hQ, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, sub_zero, mul_one]
  apply hderiv
  rw [hd]
  simp

theorem roots_card_le_three_of_three_monotone {P : ℝ[X]} (hP : P ≠ 0) {a b : ℝ}
    (h1 : StrictMonoOn (fun x ↦ P.eval x) (Iic a))
    (h2 : StrictAntiOn (fun x ↦ P.eval x) (Icc a b))
    (h3 : StrictMonoOn (fun x ↦ P.eval x) (Ici b))
    (hsimple : ∀ r : ℝ, P.eval r = 0 → (derivative P).eval r ≠ 0) :
    P.roots.card ≤ 3 := by
  have hnodup : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    rw [count_roots]
    by_cases hr : P.eval r = 0
    · exact rootMultiplicity_le_one_of_deriv_ne_zero (hsimple r hr)
    · rw [Polynomial.rootMultiplicity_eq_zero hr]
      exact zero_le_one
  rw [← Multiset.toFinset_card_of_nodup hnodup]
  let S := P.roots.toFinset
  have hsub : S ⊆ (S.filter (· ∈ Iic a)) ∪ (S.filter (· ∈ Icc a b)) ∪
      (S.filter (· ∈ Ici b)) := by
    intro r hr
    simp only [Finset.mem_union, Finset.mem_filter, hr, true_and, mem_Iic, mem_Icc, mem_Ici]
    rcases le_total r a with hra | har
    · exact Or.inl (Or.inl hra)
    · rcases le_total r b with hrb | hbr
      · exact Or.inl (Or.inr ⟨har, hrb⟩)
      · exact Or.inr hbr
  have hc1 : (S.filter (· ∈ Iic a)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    simp only [S, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP] at hx hy
    exact h1.injOn hx.2 hy.2 (hx.1.trans hy.1.symm)
  have hc2 : (S.filter (· ∈ Icc a b)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    simp only [S, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP] at hx hy
    exact h2.injOn hx.2 hy.2 (hx.1.trans hy.1.symm)
  have hc3 : (S.filter (· ∈ Ici b)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    simp only [S, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP] at hx hy
    exact h3.injOn hx.2 hy.2 (hx.1.trans hy.1.symm)
  calc S.card ≤ ((S.filter (· ∈ Iic a)) ∪ (S.filter (· ∈ Icc a b)) ∪
          (S.filter (· ∈ Ici b))).card := Finset.card_le_card hsub
    _ ≤ ((S.filter (· ∈ Iic a)) ∪ (S.filter (· ∈ Icc a b))).card +
          (S.filter (· ∈ Ici b)).card := Finset.card_union_le _ _
    _ ≤ (S.filter (· ∈ Iic a)).card + (S.filter (· ∈ Icc a b)).card +
          (S.filter (· ∈ Ici b)).card := by
        linarith [Finset.card_union_le (S.filter (· ∈ Iic a)) (S.filter (· ∈ Icc a b))]
    _ ≤ 3 := by omega

theorem roots_card_le_two_of_two_monotone {P : ℝ[X]} (hP : P ≠ 0) (a : ℝ)
    (h1 : StrictAntiOn (fun x ↦ P.eval x) (Iic a))
    (h2 : StrictMonoOn (fun x ↦ P.eval x) (Ici a))
    (hsimple : ∀ r : ℝ, P.eval r = 0 → (derivative P).eval r ≠ 0) :
    P.roots.card ≤ 2 := by
  have hnodup : P.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    rw [count_roots]
    by_cases hr : P.eval r = 0
    · exact rootMultiplicity_le_one_of_deriv_ne_zero (hsimple r hr)
    · rw [Polynomial.rootMultiplicity_eq_zero hr]
      exact zero_le_one
  rw [← Multiset.toFinset_card_of_nodup hnodup]
  let S := P.roots.toFinset
  have hsub : S ⊆ (S.filter (· ∈ Iic a)) ∪ (S.filter (· ∈ Ici a)) := by
    intro r hr
    simp only [Finset.mem_union, Finset.mem_filter, hr, true_and, mem_Iic, mem_Ici]
    exact le_total r a
  have hc1 : (S.filter (· ∈ Iic a)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    simp only [S, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP] at hx hy
    exact h1.injOn hx.2 hy.2 (hx.1.trans hy.1.symm)
  have hc2 : (S.filter (· ∈ Ici a)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    simp only [S, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP] at hx hy
    exact h2.injOn hx.2 hy.2 (hx.1.trans hy.1.symm)
  calc S.card ≤ ((S.filter (· ∈ Iic a)) ∪ (S.filter (· ∈ Ici a))).card := Finset.card_le_card hsub
    _ ≤ (S.filter (· ∈ Iic a)).card + (S.filter (· ∈ Ici a)).card := Finset.card_union_le _ _
    _ ≤ 2 := by omega

end

end Papers.arxiv_2109_07182

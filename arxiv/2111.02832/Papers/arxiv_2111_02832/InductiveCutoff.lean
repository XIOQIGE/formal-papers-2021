module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Automating John P. D'Angelo's method to study Complete Polynomial Sequences",
   arXiv:2111.02832, https://arxiv.org/abs/2111.02832. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02832.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# D'Angelo's Inductive Cutoff Method (`arXiv:2111.02832`)

Formalizes the inductive cutoff reduction and termination proof from Shalosh B. Ekhad and
Doron Zeilberger, *Automating John P. D'Angelo's method to study Complete Polynomial Sequences*
(`main.tex`, `arXiv:2111.02832`, Section *Formalizing John
D'Angelo's algorithm*):

- `Papers.arxiv_2111_02832.distinctWaysFrom_sub_le` and
  `Papers.arxiv_2111_02832.isRepresentableAtLeast_of_sub_mem`: appending `p(m)` (`m ≥ j₀`) to
  distinct-value representations of `y - p(m)` preserves distinctness whenever `y - p(m) < p(m)`.
- `Papers.arxiv_2111_02832.existsUnique_interval_index`: for `y > p(N₁)` with `p` strictly
  increasing on `[N₁, ∞)`, there exists a unique `N ≥ N₁` such that `p(N) < y ≤ p(N + 1)`.
- `Papers.arxiv_2111_02832.dangelo_inductive_step` and
  `Papers.arxiv_2111_02832.dangelo_cutoff_induction`: strong induction showing that if
  `p(N) - p(N - 3) ≥ N₀` and `2 p(N - 3) - p(N + 1) > 0` for all `N ≥ N₁ ≥ j₀ + 3`, and `S(y)`
  holds for all base cases `N₀ < y ≤ p(N₁)`, then `S(y)` holds for all `y > N₀`.
- `Papers.arxiv_2111_02832.exists_dangelo_cutoff`: existence of an explicit cutoff `N₁` for every
  integer-valued polynomial `f` of degree `≥ 2` with positive leading coefficient.

## Main declarations

- `Papers.arxiv_2111_02832.distinctWaysFrom_sub_le`
- `Papers.arxiv_2111_02832.isRepresentableAtLeast_of_sub_mem`
- `Papers.arxiv_2111_02832.existsUnique_interval_index`
- `Papers.arxiv_2111_02832.dangelo_step_bounds`
- `Papers.arxiv_2111_02832.dangelo_inductive_step`
- `Papers.arxiv_2111_02832.dangelo_cutoff_induction`
- `Papers.arxiv_2111_02832.largestExceptionalValue_eq_of_dangelo_cutoff`
- `Papers.arxiv_2111_02832.exists_dangelo_cutoff`

## Source correspondence

- `main.tex` (Section *Formalizing John D'Angelo's algorithm*):
  - Unique interval `p(N) < y ≤ p(N + 1)`: `existsUnique_interval_index`.
  - Decomposition `y = (y - p(N - 3)) + p(N - 3)` and uniqueness preservation:
    `distinctWaysFrom_sub_le`, `isRepresentableAtLeast_of_sub_mem`, `dangelo_step_bounds`,
    `dangelo_inductive_step`.
  - Cutoff `N₁` for `p(N) - p(N - 3) ≥ N₀` and `2 p(N - 3) - p(N + 1) > 0` and finite base-case
    reduction `N₀ < y ≤ p(N₁)`: `dangelo_cutoff_induction`,
    `largestExceptionalValue_eq_of_dangelo_cutoff`, `exists_dangelo_cutoff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02832

open Polynomial PaperLib PaperLib.Polynomial

/-! ### 1. Distinct-Value Summand Insertion -/

/-- If `0 < evalInt f j` for all `j ≥ j₀`, `j₀ ≤ m`, `p(m) ≤ y`, and `y - p(m) < p(m)` (where
`p(m) = (evalInt f m).toNat`), then inserting `p(m)` injects distinct-value representations of
`y - p(m)` into those of `y`, so `distinctWaysFrom f j₀ (y - p(m)) ≤ distinctWaysFrom f j₀ y`. -/
theorem distinctWaysFrom_sub_le {f : intValued ℤ ℚ} {j₀ m y : ℕ}
    (hpos : ∀ j : ℕ, j₀ ≤ j → 0 < evalInt f (j : ℤ)) (hm : j₀ ≤ m)
    (hpm_le : (evalInt f (m : ℤ)).toNat ≤ y)
    (hlt : y - (evalInt f (m : ℤ)).toNat < (evalInt f (m : ℤ)).toNat) :
    distinctWaysFrom f j₀ (y - (evalInt f (m : ℤ)).toNat) ≤ distinctWaysFrom f j₀ y := by
  have hpos_seq : ∀ k : ℕ, 0 < polyNatSeq f j₀ k := fun k ↦ by
    rw [polyNatSeq_apply, ← Nat.cast_add]
    exact Int.pos_iff_toNat_pos.mp (hpos (j₀ + k) (Nat.le_add_right j₀ k))
  have hseq_m : polyNatSeq f j₀ (m - j₀) = (evalInt f (m : ℤ)).toNat := by
    simp only [polyNatSeq_apply]; congr 2; omega
  have hbound := Nat.distinctValueSumCount_le_distinctValueSumCount_add hpos_seq
    (k := m - j₀) (m := y - (evalInt f (m : ℤ)).toNat) (by rwa [hseq_m])
  rw [hseq_m, Nat.sub_add_cancel hpm_le] at hbound
  exact hbound

/-- Under the hypotheses of `distinctWaysFrom_sub_le`, `S(y - p(m))` implies `S(y)`. -/
theorem isRepresentableAtLeast_of_sub_mem {f : intValued ℤ ℚ} {j₀ C m y : ℕ}
    (hpos : ∀ j : ℕ, j₀ ≤ j → 0 < evalInt f (j : ℤ)) (hm : j₀ ≤ m)
    (hpm_le : (evalInt f (m : ℤ)).toNat ≤ y)
    (hlt : y - (evalInt f (m : ℤ)).toNat < (evalInt f (m : ℤ)).toNat)
    (hsub : IsRepresentableAtLeast f j₀ C (y - (evalInt f (m : ℤ)).toNat)) :
    IsRepresentableAtLeast f j₀ C y :=
  hsub.trans (distinctWaysFrom_sub_le hpos hm hpm_le hlt)

/-! ### 2. Unique Interval Index and D'Angelo Inductive Reduction -/

private lemma natVal_strictMonoOn {f : intValued ℤ ℚ} {N₁ : ℕ}
    (hpos : ∀ n : ℕ, N₁ ≤ n → 0 < evalInt f (n : ℤ))
    (hmono : StrictMonoOn (evalInt f) (Set.Ici (N₁ : ℤ))) :
    StrictMonoOn (fun n : ℕ ↦ (evalInt f (n : ℤ)).toNat) (Set.Ici N₁) := by
  intro a ha b hb hab
  have ha_pos : 0 < evalInt f (a : ℤ) := hpos a (Set.mem_Ici.mp ha)
  have hb_pos : 0 < evalInt f (b : ℤ) := hpos b (Set.mem_Ici.mp hb)
  have hlt : evalInt f (a : ℤ) < evalInt f (b : ℤ) :=
    hmono (Set.mem_Ici.mpr (by exact_mod_cast Set.mem_Ici.mp ha))
      (Set.mem_Ici.mpr (by exact_mod_cast Set.mem_Ici.mp hb)) (by exact_mod_cast hab)
  exact_mod_cast (show ((evalInt f (a : ℤ)).toNat : ℤ) < ((evalInt f (b : ℤ)).toNat : ℤ) by
    rw [Int.toNat_of_nonneg ha_pos.le, Int.toNat_of_nonneg hb_pos.le]; exact hlt)

private lemma natVal_add_le {f : intValued ℤ ℚ} {N₁ : ℕ}
    (hpos : ∀ n : ℕ, N₁ ≤ n → 0 < evalInt f (n : ℤ))
    (hmono : StrictMonoOn (evalInt f) (Set.Ici (N₁ : ℤ))) (k : ℕ) :
    (evalInt f (N₁ : ℤ)).toNat + k ≤ (evalInt f ((N₁ + k : ℕ) : ℤ)).toNat := by
  have hm := natVal_strictMonoOn hpos hmono
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hm (Set.mem_Ici.mpr (Nat.le_add_right N₁ k))
      (Set.mem_Ici.mpr (Nat.le_add_right N₁ (k + 1))) (by omega : N₁ + k < N₁ + (k + 1))
    dsimp only at hstep
    omega

/-- Given `y > p(N₁)` with `p` positive and strictly increasing on `[N₁, ∞)`, there exists a
unique integer `N ≥ N₁` such that `p(N) < y ≤ p(N + 1)`. -/
theorem existsUnique_interval_index {f : intValued ℤ ℚ} {N₁ y : ℕ}
    (hpos : ∀ n : ℕ, N₁ ≤ n → 0 < evalInt f (n : ℤ))
    (hmono : StrictMonoOn (evalInt f) (Set.Ici (N₁ : ℤ)))
    (hy : (evalInt f (N₁ : ℤ)).toNat < y) :
    ∃! N : ℕ, N₁ ≤ N ∧ (evalInt f (N : ℤ)).toNat < y ∧
      y ≤ (evalInt f ((N + 1 : ℕ) : ℤ)).toNat := by
  classical
  have hex : ∃ k : ℕ, y ≤ (evalInt f ((N₁ + k : ℕ) : ℤ)).toNat :=
    ⟨y, le_trans (Nat.le_add_left y _) (natVal_add_le hpos hmono y)⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀_spec : y ≤ (evalInt f ((N₁ + k₀ : ℕ) : ℤ)).toNat := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, add_zero] at hk₀_spec
    omega
  let k : ℕ := k₀ - 1
  have hk_succ : k + 1 = k₀ := Nat.sub_add_cancel hk₀_pos
  have hk_lt : (evalInt f ((N₁ + k : ℕ) : ℤ)).toNat < y :=
    not_le.mp (Nat.find_min hex (by omega : k < k₀))
  refine ⟨N₁ + k, ⟨Nat.le_add_right N₁ k, hk_lt, by rwa [Nat.add_assoc, hk_succ]⟩, ?_⟩
  rintro N' ⟨hN', hlo', hhi'⟩
  have hm := natVal_strictMonoOn hpos hmono
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (evalInt f ((N' + 1 : ℕ) : ℤ)).toNat ≤ (evalInt f ((N₁ + k : ℕ) : ℤ)).toNat := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
      · have heq' : N' + 1 = N₁ + k := heq
        rw [heq']
      · exact (hm (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (Nat.le_add_right N₁ k)) hlt').le
    omega
  · have hle : (evalInt f ((N₁ + k + 1 : ℕ) : ℤ)).toNat ≤ (evalInt f (N' : ℤ)).toNat := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
      · have heq' : N₁ + k + 1 = N' := heq
        rw [heq']
      · exact (hm (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr hN') hlt').le
    rw [Nat.add_assoc, hk_succ] at hle
    omega

/-- Arithmetic inequalities for D'Angelo's step `y = (y - p(N - 3)) + p(N - 3)`: if
`p(N) < y ≤ p(N + 1)`, `p(N) - p(N - 3) ≥ N₀`, and `2 p(N - 3) - p(N + 1) > 0`, then
`N₀ < y - p(N - 3) < y` and `y - p(N - 3) < p(N - 3)`. -/
theorem dangelo_step_bounds {f : intValued ℤ ℚ} {j₀ N₀ N y : ℕ}
    (hpos : ∀ j : ℕ, j₀ ≤ j → 0 < evalInt f (j : ℤ)) (hN : j₀ + 3 ≤ N)
    (hy_lo : (evalInt f (N : ℤ)).toNat < y)
    (hy_hi : y ≤ (evalInt f ((N + 1 : ℕ) : ℤ)).toNat)
    (hdiff₁ : (N₀ : ℤ) ≤ evalInt f (N : ℤ) - evalInt f ((N - 3 : ℕ) : ℤ))
    (hdiff₂ : 0 < 2 * evalInt f ((N - 3 : ℕ) : ℤ) - evalInt f ((N + 1 : ℕ) : ℤ)) :
    let pN3 := (evalInt f ((N - 3 : ℕ) : ℤ)).toNat
    N₀ < y - pN3 ∧ y - pN3 < y ∧ pN3 ≤ y ∧ y - pN3 < pN3 := by
  dsimp only
  have hpos_N3 : 0 < evalInt f ((N - 3 : ℕ) : ℤ) := hpos (N - 3) (by omega)
  have hpos_N : 0 < evalInt f (N : ℤ) := hpos N (by omega)
  have hpos_N1 : 0 < evalInt f ((N + 1 : ℕ) : ℤ) := hpos (N + 1) (by omega)
  have hc_N3 : (((evalInt f ((N - 3 : ℕ) : ℤ)).toNat : ℕ) : ℤ) = evalInt f ((N - 3 : ℕ) : ℤ) :=
    Int.toNat_of_nonneg hpos_N3.le
  have hc_N : (((evalInt f (N : ℤ)).toNat : ℕ) : ℤ) = evalInt f (N : ℤ) :=
    Int.toNat_of_nonneg hpos_N.le
  have hc_N1 : (((evalInt f ((N + 1 : ℕ) : ℤ)).toNat : ℕ) : ℤ) = evalInt f ((N + 1 : ℕ) : ℤ) :=
    Int.toNat_of_nonneg hpos_N1.le
  have h0_pN3 : 0 < (evalInt f ((N - 3 : ℕ) : ℤ)).toNat := Int.pos_iff_toNat_pos.mp hpos_N3
  have hd1_nat : N₀ + (evalInt f ((N - 3 : ℕ) : ℤ)).toNat ≤ (evalInt f (N : ℤ)).toNat := by
    exact_mod_cast (show (N₀ : ℤ) + ((evalInt f ((N - 3 : ℕ) : ℤ)).toNat : ℤ) ≤
      ((evalInt f (N : ℤ)).toNat : ℤ) by rw [hc_N3, hc_N]; linarith)
  have hd2_nat : (evalInt f ((N + 1 : ℕ) : ℤ)).toNat < 2 * (evalInt f ((N - 3 : ℕ) : ℤ)).toNat := by
    exact_mod_cast (show (((evalInt f ((N + 1 : ℕ) : ℤ)).toNat : ℕ) : ℤ) <
      2 * (((evalInt f ((N - 3 : ℕ) : ℤ)).toNat : ℕ) : ℤ) by rw [hc_N3, hc_N1]; linarith)
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- D'Angelo's single inductive step: if `N ≥ j₀ + 3`, `p(N) < y ≤ p(N + 1)`,
`p(N) - p(N - 3) ≥ N₀`, and `2 p(N - 3) - p(N + 1) > 0`, then `S(y - p(N - 3))` implies `S(y)`. -/
theorem dangelo_inductive_step {f : intValued ℤ ℚ} {j₀ C N₀ N y : ℕ}
    (hpos : ∀ j : ℕ, j₀ ≤ j → 0 < evalInt f (j : ℤ)) (hN : j₀ + 3 ≤ N)
    (hy_lo : (evalInt f (N : ℤ)).toNat < y)
    (hy_hi : y ≤ (evalInt f ((N + 1 : ℕ) : ℤ)).toNat)
    (hdiff₁ : (N₀ : ℤ) ≤ evalInt f (N : ℤ) - evalInt f ((N - 3 : ℕ) : ℤ))
    (hdiff₂ : 0 < 2 * evalInt f ((N - 3 : ℕ) : ℤ) - evalInt f ((N + 1 : ℕ) : ℤ))
    (hIH : IsRepresentableAtLeast f j₀ C (y - (evalInt f ((N - 3 : ℕ) : ℤ)).toNat)) :
    IsRepresentableAtLeast f j₀ C y := by
  obtain ⟨_, _, hle, hlt⟩ := dangelo_step_bounds hpos hN hy_lo hy_hi hdiff₁ hdiff₂
  exact isRepresentableAtLeast_of_sub_mem hpos (by omega : j₀ ≤ N - 3) hle hlt hIH

/-- **D'Angelo's Cutoff Induction Theorem**: if for all `N ≥ N₁` (`N₁ ≥ j₀ + 3`) we have
`p(N) - p(N - 3) ≥ N₀` and `2 p(N - 3) - p(N + 1) > 0`, and `S(y)` holds for every base case
`N₀ < y ≤ p(N₁)`, then `S(y)` holds for **every** integer `y > N₀`. -/
theorem dangelo_cutoff_induction {f : intValued ℤ ℚ} {j₀ C N₀ N₁ : ℕ}
    (hpos : ∀ j : ℕ, j₀ ≤ j → 0 < evalInt f (j : ℤ))
    (hmono : StrictMonoOn (evalInt f) (Set.Ici (N₁ : ℤ)))
    (hN₁ : j₀ + 3 ≤ N₁)
    (hcutoff₁ : ∀ N : ℕ, N₁ ≤ N → (N₀ : ℤ) ≤ evalInt f (N : ℤ) - evalInt f ((N - 3 : ℕ) : ℤ))
    (hcutoff₂ : ∀ N : ℕ, N₁ ≤ N → 0 < 2 * evalInt f ((N - 3 : ℕ) : ℤ) - evalInt f ((N + 1 : ℕ) : ℤ))
    (hbase : ∀ y : ℕ, N₀ < y → y ≤ (evalInt f (N₁ : ℤ)).toNat → IsRepresentableAtLeast f j₀ C y) :
    ∀ y : ℕ, N₀ < y → IsRepresentableAtLeast f j₀ C y := by
  intro y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro hyN₀
    by_cases hy_base : y ≤ (evalInt f (N₁ : ℤ)).toNat
    · exact hbase y hyN₀ hy_base
    · have hpos₁ : ∀ n : ℕ, N₁ ≤ n → 0 < evalInt f (n : ℤ) :=
        fun n hn ↦ hpos n (by omega)
      obtain ⟨N, ⟨hNN₁, hy_lo, hy_hi⟩, _⟩ :=
        existsUnique_interval_index hpos₁ hmono (Nat.lt_of_not_le hy_base)
      obtain ⟨hsub_gt, hsub_lt, _, _⟩ := dangelo_step_bounds hpos (by omega : j₀ + 3 ≤ N)
        hy_lo hy_hi (hcutoff₁ N hNN₁) (hcutoff₂ N hNN₁)
      exact dangelo_inductive_step hpos (by omega : j₀ + 3 ≤ N) hy_lo hy_hi
        (hcutoff₁ N hNN₁) (hcutoff₂ N hNN₁) (ih _ hsub_lt hsub_gt)

/-- Exact determination of `λ_{j₀, C}(p) = N₀` from D'Angelo's cutoff conditions,
non-representability of `N₀`, and finite base-case verification on `(N₀, p(N₁)]`. -/
theorem largestExceptionalValue_eq_of_dangelo_cutoff {f : intValued ℤ ℚ} {j₀ C N₀ N₁ : ℕ}
    (hpos : ∀ j : ℕ, j₀ ≤ j → 0 < evalInt f (j : ℤ))
    (hmono : StrictMonoOn (evalInt f) (Set.Ici (N₁ : ℤ)))
    (hN₁ : j₀ + 3 ≤ N₁)
    (hcutoff₁ : ∀ N : ℕ, N₁ ≤ N → (N₀ : ℤ) ≤ evalInt f (N : ℤ) - evalInt f ((N - 3 : ℕ) : ℤ))
    (hcutoff₂ : ∀ N : ℕ, N₁ ≤ N → 0 < 2 * evalInt f ((N - 3 : ℕ) : ℤ) - evalInt f ((N + 1 : ℕ) : ℤ))
    (hN₀ : ¬ IsRepresentableAtLeast f j₀ C N₀)
    (hbase : ∀ y : ℕ, N₀ < y → y ≤ (evalInt f (N₁ : ℤ)).toNat → IsRepresentableAtLeast f j₀ C y) :
    largestExceptionalValue f j₀ C = N₀ :=
  largestExceptionalValue_eq_of_not_isRepresentableAtLeast_of_forall_gt hN₀
    (dangelo_cutoff_induction hpos hmono hN₁ hcutoff₁ hcutoff₂ hbase)

/-! ### 3. Termination Guarantee: Existence of Cutoff `N₁` for Degree `≥ 2` -/

/-- For every integer-valued polynomial `f` of degree `≥ 2` with positive leading coefficient and
any `j₀, N₀ : ℕ`, there exists an explicit cutoff `N₁ ≥ j₀ + 3` such that `evalInt f` is strictly
increasing on `[N₁, ∞)` and both `p(N) - p(N - 3) ≥ N₀` and `2 p(N - 3) - p(N + 1) > 0` hold for
all `N ≥ N₁`. -/
theorem exists_dangelo_cutoff {f : intValued ℤ ℚ} (hd : 2 ≤ (f : ℚ[X]).natDegree)
    (hlc : 0 < (f : ℚ[X]).leadingCoeff) (j₀ N₀ : ℕ) :
    ∃ N₁ : ℕ, j₀ + 3 ≤ N₁ ∧ StrictMonoOn (evalInt f) (Set.Ici (N₁ : ℤ)) ∧
      (∀ N : ℕ, N₁ ≤ N → (N₀ : ℤ) ≤ evalInt f (N : ℤ) - evalInt f ((N - 3 : ℕ) : ℤ)) ∧
      (∀ N : ℕ, N₁ ≤ N → 0 < 2 * evalInt f ((N - 3 : ℕ) : ℤ) - evalInt f ((N + 1 : ℕ) : ℤ)) := by
  let q₁ : ℚ[X] := ((f : ℚ[X]).comp (X - C 3)).comp (X + C 3) - (f : ℚ[X]).comp (X - C 3)
  have hq_shift_deg : ((f : ℚ[X]).comp (X - C 3)).natDegree = (f : ℚ[X]).natDegree := by
    rw [sub_eq_add_neg, ← C_neg, natDegree_comp, natDegree_X_add_C, mul_one]
  have hq_shift_lc : ((f : ℚ[X]).comp (X - C 3)).leadingCoeff = (f : ℚ[X]).leadingCoeff := by
    rw [sub_eq_add_neg, ← C_neg,
      leadingCoeff_comp (by rw [natDegree_X_add_C]; omega), leadingCoeff_X_add_C, one_pow, mul_one]
  have hq₁_deg : 1 ≤ q₁.natDegree := by
    dsimp only [q₁]
    rw [natDegree_comp_X_add_C_sub (by omega) (by norm_num), hq_shift_deg]
    omega
  have hq₁_lc : 0 < q₁.leadingCoeff := by
    dsimp only [q₁]
    rw [leadingCoeff_comp_X_add_C_sub (by omega) (by norm_num), hq_shift_deg, hq_shift_lc]
    have hd_pos : (0 : ℚ) < ((f : ℚ[X]).natDegree : ℚ) := by exact_mod_cast (show 0 < _ by omega)
    positivity
  obtain ⟨M₁, hM₁⟩ := exists_int_forall_ge_le_eval hq₁_deg hq₁_lc (N₀ : ℚ)
  let q₂ : ℚ[X] := 2 * (f : ℚ[X]).comp (X + C (-3)) - (f : ℚ[X]).comp (X + C 1)
  have hq₂_lc : 0 < q₂.leadingCoeff := by
    dsimp only [q₂]; rwa [leadingCoeff_two_mul_comp_sub_comp]
  obtain ⟨M₂, hM₂⟩ := exists_int_forall_ge_eval_pos hq₂_lc
  obtain ⟨M₃, _, hM₃_mono⟩ := exists_nat_strictMonoOn_evalInt (by omega) hlc
  let N₁ : ℕ := max (max (j₀ + 3) M₃) (max M₁.toNat M₂.toNat)
  have hN₁_j₀ : j₀ + 3 ≤ N₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hN₁_M₃ : M₃ ≤ N₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hN₁_M₁ : M₁ ≤ (N₁ : ℤ) :=
    (Int.self_le_toNat M₁).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
  have hN₁_M₂ : M₂ ≤ (N₁ : ℤ) :=
    (Int.self_le_toNat M₂).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  refine ⟨N₁, hN₁_j₀, hM₃_mono.mono (Set.Ici_subset_Ici.mpr (by exact_mod_cast hN₁_M₃)),
    fun N hN ↦ ?_, fun N hN ↦ ?_⟩
  · have hQ := hM₁ (N : ℤ) (hN₁_M₁.trans (by exact_mod_cast hN))
    rw [Int.cast_natCast] at hQ
    have heval_q₁ : q₁.eval (N : ℚ) =
        ((evalInt f (N : ℤ) - evalInt f ((N - 3 : ℕ) : ℤ) : ℤ) : ℚ) := by
      simp only [q₁, eval_sub, eval_comp, eval_add, eval_X, eval_C]
      rw [Int.cast_sub, ratCast_evalInt, ratCast_evalInt]
      congr 1
      · congr 1; push_cast; ring
      · congr 1; have : 3 ≤ N := by omega
        push_cast [Nat.cast_sub this]; ring
    rw [heval_q₁] at hQ
    exact_mod_cast hQ
  · have hQ := hM₂ (N : ℤ) (hN₁_M₂.trans (by exact_mod_cast hN))
    rw [Int.cast_natCast] at hQ
    have heval_q₂ : q₂.eval (N : ℚ) =
        ((2 * evalInt f ((N - 3 : ℕ) : ℤ) - evalInt f ((N + 1 : ℕ) : ℤ) : ℤ) : ℚ) := by
      simp only [q₂, eval_sub, eval_mul, eval_ofNat, eval_comp, eval_add, eval_X, eval_C]
      rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ratCast_evalInt, ratCast_evalInt]
      congr 1
      · congr 2; have : 3 ≤ N := by omega
        push_cast [Nat.cast_sub this]; ring
      · congr 1; push_cast; ring
    rw [heval_q₂] at hQ
    exact_mod_cast hQ

end Papers.arxiv_2111_02832

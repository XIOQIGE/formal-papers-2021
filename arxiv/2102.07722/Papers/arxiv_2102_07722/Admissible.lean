module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino,
   "Expansions in Cantor real bases", arXiv:2102.07722, https://arxiv.org/abs/2102.07722, DOI:
   https://doi.org/10.1007/s00605-021-01598-6. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07722.QuasiGreedy
public import PaperLib.Combinatorics.Words.InfiniteWord

/-!
# Admissible Sequences and Generalized Parry Theorem for Cantor Real Bases

Parry's comparison and boundary lemmas (`lem:Parry1` and `lem:Parry2`), the generalized Parry
characterization of `D_β` (`thm:Parry`), and the characterization of `d_β(x)` among
`β`-representations of `x ∈ [0, 1]` (`cor:Parry1`), using canonical `InfiniteWord.infSlice` from
`PaperLib.Combinatorics.Words.InfiniteWord`, following Section 5 of Émilie Charlier and Célia
Cisternino, *Expansions in Cantor real bases* (`arXiv:2102.07722`).

## Main declarations

* `Papers.arxiv_2102_07722.CantorRealBase.finVal_infSlice_le_of_toLex_lt`,
  `CantorRealBase.ennrealVal_shift_le_of_toLex_lt`, `CantorRealBase.val_shift_le_of_toLex_lt`:
  Lemma `lem:Parry1`.
* `CantorRealBase.isRep_shift_le_one_of_forall_shift_lt`,
  `CantorRealBase.shift_val_eq_one_iff_of_forall_shift_lt`,
  `CantorRealBase.shift_val_lt_one_iff_of_forall_shift_lt`: Lemma `lem:Parry2`.
* `CantorRealBase.mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne`: Theorem `thm:Parry`.
* `CantorRealBase.greedy_eq_iff_forall_shift_lt_quasiGreedyOne`: Corollary `cor:Parry1`.

## Source correspondence

Corresponds to `CharlierCisternino2020.tex` (`arXiv:2102.07722`),
Section ``:
* Lemma ``, Eqs. ``, ``:
  `finVal_infSlice_le_of_toLex_lt`, `ennrealVal_shift_le_of_toLex_lt`,
  `val_shift_le_of_toLex_lt`.
* Lemma ``: `isRep_shift_le_one_of_forall_shift_lt`,
  `shift_val_eq_one_iff_of_forall_shift_lt`, `shift_val_lt_one_iff_of_forall_shift_lt`.
* Theorem ``: `mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne`.
* Corollary ``: `greedy_eq_iff_forall_shift_lt_quasiGreedyOne`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2102_07722

namespace CantorRealBase

/-! ### Finite values and lexicographic order on infinite-word slices -/

private lemma infSlice_succ (a : ℕ → ℕ) (k ℓ : ℕ) :
    InfiniteWord.infSlice a k (ℓ + 1) = a k :: InfiniteWord.infSlice a (k + 1) ℓ := by
  rw [Nat.add_comm ℓ 1, InfiniteWord.infSlice_add, InfiniteWord.infSlice_one]
  rfl

private lemma infSlice_succ_right (a : ℕ → ℕ) (k ℓ : ℕ) :
    InfiniteWord.infSlice a k (ℓ + 1) = InfiniteWord.infSlice a k ℓ ++ [a (k + ℓ)] := by
  rw [InfiniteWord.infSlice_add, InfiniteWord.infSlice_one]

/-- Finite value of `InfiniteWord.infSlice a m ℓ` under `β.shift k`, expanded as a
`Finset.range` sum. -/
theorem finVal_shift_infSlice_eq_sum_range (β : CantorRealBase) (a : ℕ → ℕ) (k m ℓ : ℕ) :
    (β.shift k).finVal (InfiniteWord.infSlice a m ℓ) =
      ∑ i ∈ range ℓ, (a (m + i) : ℝ) / (β.shift k).partialProd (i + 1) := by
  have h : InfiniteWord.infSlice a m ℓ =
      List.ofFn fun i : Fin ℓ ↦ SymbolicDynamics.FullShift.shift m a i := by
    simp [InfiniteWord.infSlice_def, SymbolicDynamics.FullShift.shift_apply]
  rw [h, finVal_ofFn_eq_sum_range]
  simp [SymbolicDynamics.FullShift.shift_apply]

/-- Finite value of `InfiniteWord.infSlice a k ℓ` expanded as a `Finset.range` sum. -/
theorem finVal_infSlice_eq_sum_range (β : CantorRealBase) (a : ℕ → ℕ) (k ℓ : ℕ) :
    (β.shift k).finVal (InfiniteWord.infSlice a k ℓ) =
      ∑ i ∈ range ℓ, (a (k + i) : ℝ) / (β.shift k).partialProd (i + 1) :=
  finVal_shift_infSlice_eq_sum_range β a k k ℓ

/-- Splitting `(β.shift k).finVal (InfiniteWord.infSlice a m (r + 1))` at the right end. -/
theorem finVal_shift_infSlice_succ_right (β : CantorRealBase) (a : ℕ → ℕ) (k m r : ℕ) :
    (β.shift k).finVal (InfiniteWord.infSlice a m (r + 1)) =
      (β.shift k).finVal (InfiniteWord.infSlice a m r) +
        (a (m + r) : ℝ) / (β.shift k).partialProd (r + 1) := by
  rw [finVal_shift_infSlice_eq_sum_range, finVal_shift_infSlice_eq_sum_range,
    Finset.sum_range_succ]

/-- Splitting `(β.shift k).finVal (InfiniteWord.infSlice a k (m + 1))` at the right end. -/
theorem finVal_infSlice_succ_right (β : CantorRealBase) (a : ℕ → ℕ) (k m : ℕ) :
    (β.shift k).finVal (InfiniteWord.infSlice a k (m + 1)) =
      (β.shift k).finVal (InfiniteWord.infSlice a k m) +
        (a (k + m) : ℝ) / (β.shift k).partialProd (m + 1) :=
  finVal_shift_infSlice_succ_right β a k k m

/-- Nonnegativity of `finVal`. -/
theorem finVal_nonneg (β : CantorRealBase) (w : List ℕ) : 0 ≤ β.finVal w := by
  rw [finVal_def]
  exact Finset.sum_nonneg fun i _ ↦ div_nonneg (Nat.cast_nonneg _) (β.partialProd_pos _).le

/-- Splitting `(β.shift k).finVal (InfiniteWord.infSlice a m (ℓ + 1))` at the first digit
`a m`. -/
theorem finVal_shift_infSlice_succ (β : CantorRealBase) (a : ℕ → ℕ) (k m ℓ : ℕ) :
    (β.shift k).finVal (InfiniteWord.infSlice a m (ℓ + 1)) =
      (a m : ℝ) / β k +
        (β.shift (k + 1)).finVal (InfiniteWord.infSlice a (m + 1) ℓ) / β k := by
  rw [infSlice_succ, finVal_cons, shift_apply, add_zero, shift_shift]

/-- Splitting `(β.shift k).finVal (InfiniteWord.infSlice a k (ℓ + 1))` at the first digit
`a k`. -/
theorem finVal_infSlice_succ (β : CantorRealBase) (a : ℕ → ℕ) (k ℓ : ℕ) :
    (β.shift k).finVal (InfiniteWord.infSlice a k (ℓ + 1)) =
      (a k : ℝ) / β k +
        (β.shift (k + 1)).finVal (InfiniteWord.infSlice a (k + 1) ℓ) / β k :=
  finVal_shift_infSlice_succ β a k k ℓ

/-- Lexicographic order of zero-padded slices of equal length `ℓ`. -/
theorem toLex_padZero_infSlice_lt_iff {a b : ℕ → ℕ} {k m ℓ : ℕ} :
    toLex (padZero (InfiniteWord.infSlice a k ℓ)) <
        toLex (padZero (InfiniteWord.infSlice b m ℓ)) ↔
      ∃ i < ℓ, (∀ j < i, a (k + j) = b (m + j)) ∧ a (k + i) < b (m + i) := by
  constructor
  · intro h
    obtain ⟨i, hpre, hlt⟩ := toLex_lt_iff.1 h
    have hi : i < ℓ := by
      by_contra hge
      have hle : ℓ ≤ i := Nat.le_of_not_lt hge
      have ha0 : padZero (InfiniteWord.infSlice a k ℓ) i = 0 := padZero_apply_of_le (by simp [hle])
      have hb0 : padZero (InfiniteWord.infSlice b m ℓ) i = 0 := padZero_apply_of_le (by simp [hle])
      omega
    refine ⟨i, hi, fun j hj ↦ ?_, ?_⟩
    · have h1 := hpre j hj
      rw [padZero_apply_of_lt (by simp; omega), padZero_apply_of_lt (by simp; omega),
        InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice] at h1
      exact h1
    · rwa [padZero_apply_of_lt (by simp [hi]), padZero_apply_of_lt (by simp [hi]),
        InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice] at hlt
  · rintro ⟨i, hi, hpre, hlt⟩
    refine toLex_lt_iff.2 ⟨i, fun j hj ↦ ?_, ?_⟩
    · rw [padZero_apply_of_lt (by simp; omega), padZero_apply_of_lt (by simp; omega),
        InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice]
      exact hpre j hj
    · rw [padZero_apply_of_lt (by simp [hi]), padZero_apply_of_lt (by simp [hi]),
        InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice]
      exact hlt

/-- If `toLex (shift k a) ≤ toLex (shift m b)`, then every prefix slice satisfies
`toLex (padZero (InfiniteWord.infSlice a k ℓ)) ≤ toLex (padZero (InfiniteWord.infSlice b m ℓ))`. -/
theorem toLex_padZero_infSlice_le_of_le {a b : ℕ → ℕ} {k m : ℕ}
    (h : toLex (SymbolicDynamics.FullShift.shift k a) ≤
      toLex (SymbolicDynamics.FullShift.shift m b)) (ℓ : ℕ) :
    toLex (padZero (InfiniteWord.infSlice a k ℓ)) ≤
      toLex (padZero (InfiniteWord.infSlice b m ℓ)) := by
  rcases eq_or_lt_of_le h with heq | hlt
  · have hs := toLex_inj.1 heq
    have hws : InfiniteWord.infSlice a k ℓ = InfiniteWord.infSlice b m ℓ := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      have := congrFun hs i
      simpa [SymbolicDynamics.FullShift.shift_apply] using this
    rw [hws]
  · obtain ⟨i, hpre, hlti⟩ := toLex_lt_iff.1 hlt
    rcases lt_or_ge i ℓ with hi | hi
    · exact le_of_lt (toLex_padZero_infSlice_lt_iff.2 ⟨i, hi, fun j hj ↦ by
        simpa [SymbolicDynamics.FullShift.shift_apply] using hpre j hj,
        by simpa [SymbolicDynamics.FullShift.shift_apply] using hlti⟩)
    · have hws : InfiniteWord.infSlice a k ℓ = InfiniteWord.infSlice b m ℓ := by
        refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
        have hjℓ : j < ℓ := by simpa using hj
        simpa [SymbolicDynamics.FullShift.shift_apply] using hpre j (hjℓ.trans_le hi)
      rw [hws]

/-! ### Lemma `lem:Parry1` -/

private lemma finVal_infSlice_le_aux (β : CantorRealBase) (a : ℕ → ℕ) (b : ℕ → ℕ → ℕ)
    (hb : ∀ n : ℕ, (β.shift n).IsRep (b n) 1)
    (hle : ∀ n : ℕ, toLex (SymbolicDynamics.FullShift.shift n a) ≤ toLex (b n)) :
    ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ k m n : ℕ,
      toLex (padZero (InfiniteWord.infSlice a k ℓ)) <
        toLex (padZero (InfiniteWord.infSlice (b n) m ℓ)) →
      (β.shift k).finVal (InfiniteWord.infSlice a k ℓ) ≤
        (β.shift k).finVal (InfiniteWord.infSlice (b n) m ℓ) := by
  intro ℓ hℓ
  induction ℓ with
  | zero => omega
  | succ r ih =>
    intro k m n hlt
    cases r with
    | zero =>
      obtain ⟨i, hi, _, hlt0⟩ := toLex_padZero_infSlice_lt_iff.1 hlt
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [Nat.add_zero] at hlt0
      simp only [Nat.zero_add, InfiniteWord.infSlice_one, finVal_singleton, shift_apply, add_zero]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 hlt0.le) (β.pos k).le
    | succ r' =>
      obtain ⟨i, hi, hpre, hlti⟩ := toLex_padZero_infSlice_lt_iff.1 hlt
      rw [finVal_infSlice_succ β a k (r' + 1), finVal_shift_infSlice_succ β (b n) k m (r' + 1)]
      cases i with
      | zero =>
        simp only [Nat.add_zero] at hlti
        have hslice_le : toLex (padZero (InfiniteWord.infSlice a (k + 1) (r' + 1))) ≤
            toLex (padZero (InfiniteWord.infSlice (b (k + 1)) 0 (r' + 1))) :=
          toLex_padZero_infSlice_le_of_le
            (by simpa only [SymbolicDynamics.FullShift.shift_zero] using hle (k + 1)) (r' + 1)
        have hfin_le : (β.shift (k + 1)).finVal (InfiniteWord.infSlice a (k + 1) (r' + 1)) ≤
            (β.shift (k + 1)).finVal (InfiniteWord.infSlice (b (k + 1)) 0 (r' + 1)) := by
          rcases lt_or_eq_of_le hslice_le with hslt | hseq
          · exact ih (by omega) (k + 1) 0 (k + 1) hslt
          · have hws : InfiniteWord.infSlice a (k + 1) (r' + 1) =
                InfiniteWord.infSlice (b (k + 1)) 0 (r' + 1) := by
              have hpad := toLex_inj.1 hseq
              refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
              have hj' : j < r' + 1 := by simpa using hj
              have hcon := congrFun hpad j
              rw [padZero_apply_of_lt (by simp [hj']), padZero_apply_of_lt (by simp [hj']),
                InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice] at hcon
              simpa using hcon
            rw [hws]
        have hb_le1 :
            (β.shift (k + 1)).finVal (InfiniteWord.infSlice (b (k + 1)) 0 (r' + 1)) ≤ 1 := by
          rw [InfiniteWord.infSlice_def]
          simpa only [Nat.zero_add] using
            (β.shift (k + 1)).finVal_le_val_of_isRep (hb (k + 1)) (r' + 1)
        have ha_succ : (a k : ℝ) + 1 ≤ (b n m : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlti
        have hnum_le :
            (a k : ℝ) + (β.shift (k + 1)).finVal (InfiniteWord.infSlice a (k + 1) (r' + 1)) ≤
              (b n m : ℝ) +
                (β.shift (k + 1)).finVal (InfiniteWord.infSlice (b n) (m + 1) (r' + 1)) := by
          have hnn :=
            (β.shift (k + 1)).finVal_nonneg (InfiniteWord.infSlice (b n) (m + 1) (r' + 1))
          linarith [hfin_le, hb_le1, ha_succ, hnn]
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right hnum_le (β.pos k).le
      | succ i' =>
        have h0 : a k = b n m := by simpa using hpre 0 (Nat.zero_lt_succ i')
        have hlt_tail : toLex (padZero (InfiniteWord.infSlice a (k + 1) (r' + 1))) <
            toLex (padZero (InfiniteWord.infSlice (b n) (m + 1) (r' + 1))) := by
          refine toLex_padZero_infSlice_lt_iff.2 ⟨i', by omega, fun j hj ↦ ?_, ?_⟩
          · have hj' := hpre (j + 1) (by omega)
            rwa [show k + (j + 1) = k + 1 + j by omega,
              show m + (j + 1) = m + 1 + j by omega] at hj'
          · rwa [show k + (i' + 1) = k + 1 + i' by omega,
              show m + (i' + 1) = m + 1 + i' by omega] at hlti
        have hrec := ih (by omega) (k + 1) (m + 1) n hlt_tail
        rw [h0]
        exact add_le_add le_rfl (div_le_div_of_nonneg_right hrec (β.pos k).le)

/-- Lemma `lem:Parry1` (`eq:lemParry1`): finite-prefix value comparison under shiftwise
lexicographic domination by `β^(n)`-representations of `1`. -/
theorem finVal_infSlice_le_of_toLex_lt {β : CantorRealBase} {a : ℕ → ℕ} {b : ℕ → ℕ → ℕ}
    (hb : ∀ n : ℕ, (β.shift n).IsRep (b n) 1)
    (hle : ∀ n : ℕ, toLex (SymbolicDynamics.FullShift.shift n a) ≤ toLex (b n))
    {k ℓ m n : ℕ} (hℓ : 1 ≤ ℓ)
    (hlt : toLex (padZero (InfiniteWord.infSlice a k ℓ)) <
      toLex (padZero (InfiniteWord.infSlice (b n) m ℓ))) :
    (β.shift k).finVal (InfiniteWord.infSlice a k ℓ) ≤
      (β.shift k).finVal (InfiniteWord.infSlice (b n) m ℓ) :=
  finVal_infSlice_le_aux β a b hb hle ℓ hℓ k m n hlt

/-- Lemma `lem:Parry1` (`eq:lemParry2`, `ennrealVal` form): infinite-word comparison of shifted
`ENNReal` values. -/
theorem ennrealVal_shift_le_of_toLex_lt {β : CantorRealBase} {a : ℕ → ℕ} {b : ℕ → ℕ → ℕ}
    (hb : ∀ n : ℕ, (β.shift n).IsRep (b n) 1)
    (hle : ∀ n : ℕ, toLex (SymbolicDynamics.FullShift.shift n a) ≤ toLex (b n))
    {k m n : ℕ}
    (hlt : toLex (SymbolicDynamics.FullShift.shift k a) <
      toLex (SymbolicDynamics.FullShift.shift m (b n))) :
    (β.shift k).ennrealVal (SymbolicDynamics.FullShift.shift k a) ≤
      (β.shift k).ennrealVal (SymbolicDynamics.FullShift.shift m (b n)) := by
  obtain ⟨i₀, hpre, hlt_i₀⟩ := toLex_lt_iff.1 hlt
  have hfin : ∀ ℓ : ℕ,
      (β.shift k).finVal (List.ofFn fun i : Fin ℓ ↦ SymbolicDynamics.FullShift.shift k a i) ≤
      (β.shift k).finVal
        (List.ofFn fun i : Fin ℓ ↦ SymbolicDynamics.FullShift.shift m (b n) i) := by
    intro ℓ
    have hL : (List.ofFn fun i : Fin ℓ ↦ SymbolicDynamics.FullShift.shift k a i) =
        InfiniteWord.infSlice a k ℓ := by
      simp [InfiniteWord.infSlice_def, SymbolicDynamics.FullShift.shift_apply]
    have hR : (List.ofFn fun i : Fin ℓ ↦ SymbolicDynamics.FullShift.shift m (b n) i) =
        InfiniteWord.infSlice (b n) m ℓ := by
      simp [InfiniteWord.infSlice_def, SymbolicDynamics.FullShift.shift_apply]
    rw [hL, hR]
    rcases le_or_gt ℓ i₀ with hℓi | hiℓ
    · have hws : InfiniteWord.infSlice a k ℓ = InfiniteWord.infSlice (b n) m ℓ := by
        refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
        have hj' : j < ℓ := by simpa using hj
        have hp := hpre j (hj'.trans_le hℓi)
        simpa [SymbolicDynamics.FullShift.shift_apply] using hp
      rw [hws]
    · refine finVal_infSlice_le_of_toLex_lt hb hle (by omega) ?_
      refine toLex_padZero_infSlice_lt_iff.2 ⟨i₀, hiℓ, fun j hj ↦ ?_, ?_⟩
      · simpa [SymbolicDynamics.FullShift.shift_apply] using hpre j hj
      · simpa [SymbolicDynamics.FullShift.shift_apply] using hlt_i₀
  rw [ennrealVal_eq_iSup_finVal, ennrealVal_eq_iSup_finVal]
  exact iSup_mono fun ℓ ↦ ENNReal.ofReal_le_ofReal (hfin ℓ)

/-- Real-valued corollary of `ennrealVal_shift_le_of_toLex_lt` when the right-hand side is
convergent. -/
theorem val_shift_le_of_toLex_lt {β : CantorRealBase} {a : ℕ → ℕ} {b : ℕ → ℕ → ℕ}
    (hb : ∀ n : ℕ, (β.shift n).IsRep (b n) 1)
    (hle : ∀ n : ℕ, toLex (SymbolicDynamics.FullShift.shift n a) ≤ toLex (b n))
    {k m n : ℕ} {y : ℝ}
    (hy : (β.shift k).IsRep (SymbolicDynamics.FullShift.shift m (b n)) y)
    (hlt : toLex (SymbolicDynamics.FullShift.shift k a) <
      toLex (SymbolicDynamics.FullShift.shift m (b n))) :
    ∃ x ≤ y, (β.shift k).IsRep (SymbolicDynamics.FullShift.shift k a) x := by
  have henn : (β.shift k).ennrealVal (SymbolicDynamics.FullShift.shift k a) ≤ ENNReal.ofReal y := by
    rw [← hy.ennrealVal_eq]
    exact ennrealVal_shift_le_of_toLex_lt hb hle hlt
  obtain ⟨x, hxrep⟩ := ennrealVal_lt_top_iff.1 (henn.trans_lt ENNReal.ofReal_lt_top)
  rw [hxrep.ennrealVal_eq, ENNReal.ofReal_le_ofReal_iff hy.nonneg] at henn
  exact ⟨x, henn, hxrep⟩

/-! ### Lemma `lem:Parry2` -/

/-- First part of Lemma `lem:Parry2`: if `σ^n(a) <_{lex} b^(n)` for all `n`, then every
`σ^n(a)` is a `β^(n)`-representation of a real number `≤ 1`. -/
theorem isRep_shift_le_one_of_forall_shift_lt {β : CantorRealBase} {a : ℕ → ℕ} {b : ℕ → ℕ → ℕ}
    (hb : ∀ n : ℕ, (β.shift n).IsRep (b n) 1)
    (hlt : ∀ n : ℕ, toLex (SymbolicDynamics.FullShift.shift n a) < toLex (b n)) (n : ℕ) :
    (β.shift n).IsRep (SymbolicDynamics.FullShift.shift n a)
      ((β.shift n).val (SymbolicDynamics.FullShift.shift n a)) ∧
      (β.shift n).val (SymbolicDynamics.FullShift.shift n a) ≤ 1 := by
  have hle : ∀ m, toLex (SymbolicDynamics.FullShift.shift m a) ≤ toLex (b m) := fun m ↦
    (hlt m).le
  have hrep_b : (β.shift n).IsRep (SymbolicDynamics.FullShift.shift 0 (b n)) 1 := by
    simpa [SymbolicDynamics.FullShift.shift_zero] using hb n
  have hlt_n : toLex (SymbolicDynamics.FullShift.shift n a) <
      toLex (SymbolicDynamics.FullShift.shift 0 (b n)) := by
    simpa [SymbolicDynamics.FullShift.shift_zero] using hlt n
  obtain ⟨x, hx1, hxrep⟩ := val_shift_le_of_toLex_lt hb hle hrep_b hlt_n
  have hval_x := hxrep.val_eq
  rw [← hval_x] at hxrep hx1
  exact ⟨hxrep, hx1⟩

/-- Equality characterization in Lemma `lem:Parry2`: under `∀ n, σ^n(a) <_{lex} b^(n)`, we have
`val_{β^(n)}(σ^n(a)) = 1` iff `b^(n)` is finite of length `ℓ ≥ 1`, `a` matches `b^(n)` on
`ℓ - 1` digits, drops by `1` at `ℓ - 1`, and `val_{β^(n+ℓ)}(σ^{n+ℓ}(a)) = 1`. -/
theorem shift_val_eq_one_iff_of_forall_shift_lt {β : CantorRealBase} {a : ℕ → ℕ} {b : ℕ → ℕ → ℕ}
    (hb : ∀ n : ℕ, (β.shift n).IsRep (b n) 1)
    (hlt : ∀ n : ℕ, toLex (SymbolicDynamics.FullShift.shift n a) < toLex (b n)) (n : ℕ) :
    (β.shift n).val (SymbolicDynamics.FullShift.shift n a) = 1 ↔
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ IsFiniteWord (b n) ∧ finiteLen (b n) = ℓ ∧
        0 < b n (ℓ - 1) ∧ InfiniteWord.infSlice a n (ℓ - 1) =
          InfiniteWord.infSlice (b n) 0 (ℓ - 1) ∧
        a (n + ℓ - 1) = b n (ℓ - 1) - 1 ∧
        (β.shift (n + ℓ)).IsRep (SymbolicDynamics.FullShift.shift (n + ℓ) a) 1 := by
  constructor
  · intro hval1
    obtain ⟨i, hpre, hlt_i⟩ := toLex_lt_iff.1 (hlt n)
    simp only [SymbolicDynamics.FullShift.shift_apply] at hpre hlt_i
    let ℓ := i + 1
    have hℓ : 1 ≤ ℓ := Nat.succ_pos i
    have hrep_n := (isRep_shift_le_one_of_forall_shift_lt hb hlt n).1
    have hrep_tail := isRep_shift_le_one_of_forall_shift_lt hb hlt (n + ℓ)
    have hsplit_a : (β.shift n).val (SymbolicDynamics.FullShift.shift n a) =
        (β.shift n).finVal (InfiniteWord.infSlice a n ℓ) +
          (β.shift (n + ℓ)).val (SymbolicDynamics.FullShift.shift (n + ℓ) a) /
            (β.shift n).partialProd ℓ := by
      have hv := (β.shift n).val_eq_fin_add_shift hrep_n.summable ℓ
      have hsh : (β.shift n).shift ℓ = β.shift (n + ℓ) := shift_shift β n ℓ
      have hsh_a : SymbolicDynamics.FullShift.shift ℓ (SymbolicDynamics.FullShift.shift n a) =
          SymbolicDynamics.FullShift.shift (n + ℓ) a := by
        rw [← SymbolicDynamics.FullShift.shift_add, Nat.add_comm]
      have hws : (List.ofFn fun j : Fin ℓ ↦ SymbolicDynamics.FullShift.shift n a j) =
          InfiniteWord.infSlice a n ℓ := by
        simp [InfiniteWord.infSlice_def, SymbolicDynamics.FullShift.shift_apply]
      rwa [hsh, hsh_a, hws] at hv
    have hws_pre : InfiniteWord.infSlice a n (ℓ - 1) = InfiniteWord.infSlice (b n) 0 (ℓ - 1) := by
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      have hj' : j < i := by simpa [ℓ] using hj
      simpa [InfiniteWord.getElem_infSlice] using hpre j hj'
    have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
    have hsplit_fin : (β.shift n).finVal (InfiniteWord.infSlice a n ℓ) =
        (β.shift n).finVal (InfiniteWord.infSlice (b n) 0 (ℓ - 1)) +
          (a (n + (ℓ - 1)) : ℝ) / (β.shift n).partialProd ℓ := by
      conv_lhs => rw [← hℓ1, finVal_infSlice_succ_right, hℓ1, hws_pre]
    have hsplit_b : (β.shift n).finVal (InfiniteWord.infSlice (b n) 0 ℓ) =
        (β.shift n).finVal (InfiniteWord.infSlice (b n) 0 (ℓ - 1)) +
          (b n (ℓ - 1) : ℝ) / (β.shift n).partialProd ℓ := by
      conv_lhs => rw [← hℓ1, finVal_shift_infSlice_succ_right, hℓ1, Nat.zero_add]
    have hpos_b : 1 ≤ b n (ℓ - 1) := by
      have hlt_i' : a (n + (ℓ - 1)) < b n (ℓ - 1) := hlt_i
      omega
    have ha_le_b : (a (n + (ℓ - 1)) : ℝ) ≤ (b n (ℓ - 1) : ℝ) - 1 := by
      have hle_nat : a (n + (ℓ - 1)) ≤ b n (ℓ - 1) - 1 := by
        have hlt_i' : a (n + (ℓ - 1)) < b n (ℓ - 1) := hlt_i
        omega
      have := (Nat.cast_le (α := ℝ)).2 hle_nat
      rwa [Nat.cast_sub hpos_b, Nat.cast_one] at this
    have hp_pos : 0 < (β.shift n).partialProd ℓ := (β.shift n).partialProd_pos ℓ
    have hb_fin_le : (β.shift n).finVal (InfiniteWord.infSlice (b n) 0 ℓ) ≤ 1 := by
      rw [InfiniteWord.infSlice_def]
      simpa only [Nat.zero_add] using (β.shift n).finVal_le_val_of_isRep (hb n) ℓ
    have hdiv_tail : (β.shift (n + ℓ)).val (SymbolicDynamics.FullShift.shift (n + ℓ) a) /
        (β.shift n).partialProd ℓ ≤ 1 / (β.shift n).partialProd ℓ :=
      div_le_div_of_nonneg_right hrep_tail.2 hp_pos.le
    have hdiv_digit : (a (n + (ℓ - 1)) : ℝ) / (β.shift n).partialProd ℓ ≤
        ((b n (ℓ - 1) : ℝ) - 1) / (β.shift n).partialProd ℓ :=
      div_le_div_of_nonneg_right ha_le_b hp_pos.le
    have htail_eq1 : (β.shift (n + ℓ)).val (SymbolicDynamics.FullShift.shift (n + ℓ) a) = 1 := by
      have hle_sum : (β.shift n).val (SymbolicDynamics.FullShift.shift n a) ≤
          (β.shift n).finVal (InfiniteWord.infSlice (b n) 0 ℓ) := by
        have hle1 : (β.shift n).finVal (InfiniteWord.infSlice a n ℓ) +
            (β.shift (n + ℓ)).val (SymbolicDynamics.FullShift.shift (n + ℓ) a) /
              (β.shift n).partialProd ℓ ≤
            (β.shift n).finVal (InfiniteWord.infSlice (b n) 0 (ℓ - 1)) +
              (b n (ℓ - 1) : ℝ) / (β.shift n).partialProd ℓ := by
          rw [hsplit_fin, sub_div] at *
          linarith [hdiv_tail, hdiv_digit]
        linarith [hsplit_a, hsplit_b, hle1]
      by_contra hne
      have hlt_tail : (β.shift (n + ℓ)).val (SymbolicDynamics.FullShift.shift (n + ℓ) a) < 1 :=
        lt_of_le_of_ne hrep_tail.2 hne
      have hdiv_lt : (β.shift (n + ℓ)).val (SymbolicDynamics.FullShift.shift (n + ℓ) a) /
          (β.shift n).partialProd ℓ < 1 / (β.shift n).partialProd ℓ :=
        div_lt_div_of_pos_right hlt_tail hp_pos
      have hlt_main : (β.shift n).val (SymbolicDynamics.FullShift.shift n a) <
          (β.shift n).finVal (InfiniteWord.infSlice (b n) 0 ℓ) := by
        rw [hsplit_a, hsplit_fin, hsplit_b]
        rw [sub_div] at hdiv_digit
        linarith [hdiv_lt, hdiv_digit]
      linarith [hval1, hb_fin_le, hlt_main]
    have hdigit_eq : a (n + ℓ - 1) = b n (ℓ - 1) - 1 := by
      have heq_real : (a (n + (ℓ - 1)) : ℝ) = (b n (ℓ - 1) : ℝ) - 1 := by
        have hsum_le : (β.shift n).finVal (InfiniteWord.infSlice (b n) 0 ℓ) ≤ 1 := hb_fin_le
        have hdiv_eq : (a (n + (ℓ - 1)) : ℝ) / (β.shift n).partialProd ℓ =
            ((b n (ℓ - 1) : ℝ) - 1) / (β.shift n).partialProd ℓ := by
          rw [hsplit_a, hsplit_fin, htail_eq1] at hval1
          rw [hsplit_b] at hsum_le
          rw [sub_div] at hdiv_digit ⊢
          linarith
        exact (div_left_inj₀ hp_pos.ne').1 hdiv_eq
      have hcast : (a (n + (ℓ - 1)) : ℝ) = ((b n (ℓ - 1) - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hpos_b, Nat.cast_one]; exact heq_real
      have hnat : a (n + (ℓ - 1)) = b n (ℓ - 1) - 1 := by exact_mod_cast hcast
      simpa [ℓ, Nat.add_sub_cancel] using hnat
    have hfin_b1 : (β.shift n).finVal (InfiniteWord.infSlice (b n) 0 ℓ) = 1 := by
      have h1 : (a (n + (ℓ - 1)) : ℝ) = (b n (ℓ - 1) : ℝ) - 1 := by
        have hd : a (n + (ℓ - 1)) = b n (ℓ - 1) - 1 := by
          simpa [ℓ, Nat.add_sub_cancel] using hdigit_eq
        rw [hd, Nat.cast_sub hpos_b, Nat.cast_one]
      rw [hsplit_a, hsplit_fin, htail_eq1, h1, sub_div] at hval1
      rw [hsplit_b]
      linarith
    have hbz : ∀ j ≥ ℓ, b n j = 0 := by
      intro j hj
      by_contra hnz
      have hjpos : 0 < b n j := Nat.pos_of_ne_zero hnz
      have hlt_b := (β.shift n).finVal_lt_val_of_isRep_of_pos (hb n) hj hjpos
      have hfin_b1' : (β.shift n).finVal (List.ofFn fun i : Fin ℓ ↦ b n i) = 1 := by
        simpa [InfiniteWord.infSlice_def] using hfin_b1
      rw [hfin_b1'] at hlt_b
      exact lt_irrefl 1 hlt_b
    have hbfin : IsFiniteWord (b n) := isFiniteWord_iff.2 ⟨ℓ, hbz⟩
    have hblen : finiteLen (b n) = ℓ :=
      (finiteLen_eq_iff hbfin).2 ⟨hbz, fun _ ↦ hpos_b⟩
    refine ⟨ℓ, hℓ, hbfin, hblen, hpos_b, hws_pre, hdigit_eq, ?_⟩
    exact htail_eq1 ▸ hrep_tail.1
  · rintro ⟨ℓ, hℓ, hbfin, rfl, hpos_b, hpre, hdigit, hrep_tail⟩
    have hrep_n := (isRep_shift_le_one_of_forall_shift_lt hb hlt n).1
    have hpad_b : b n = padZero (InfiniteWord.infSlice (b n) 0 (finiteLen (b n))) := by
      simpa [InfiniteWord.infSlice_def] using (padZero_prefix_finiteLen_eq hbfin).symm
    have hval_b : (β.shift n).finVal (InfiniteWord.infSlice (b n) 0 (finiteLen (b n))) = 1 := by
      have hv := (hb n).val_eq
      conv_lhs at hv => rw [hpad_b, val_padZero_eq_finVal]
      exact hv
    have hsplit_a : (β.shift n).val (SymbolicDynamics.FullShift.shift n a) =
        (β.shift n).finVal (InfiniteWord.infSlice a n (finiteLen (b n))) +
          (β.shift (n + finiteLen (b n))).val
            (SymbolicDynamics.FullShift.shift (n + finiteLen (b n)) a) /
            (β.shift n).partialProd (finiteLen (b n)) := by
      have hv := (β.shift n).val_eq_fin_add_shift hrep_n.summable (finiteLen (b n))
      have hsh : (β.shift n).shift (finiteLen (b n)) = β.shift (n + finiteLen (b n)) :=
        shift_shift β n (finiteLen (b n))
      have hsh_a : SymbolicDynamics.FullShift.shift (finiteLen (b n))
            (SymbolicDynamics.FullShift.shift n a) =
          SymbolicDynamics.FullShift.shift (n + finiteLen (b n)) a := by
        rw [← SymbolicDynamics.FullShift.shift_add, Nat.add_comm]
      have hws : (List.ofFn fun j : Fin (finiteLen (b n)) ↦
            SymbolicDynamics.FullShift.shift n a j) =
          InfiniteWord.infSlice a n (finiteLen (b n)) := by
        simp [InfiniteWord.infSlice_def, SymbolicDynamics.FullShift.shift_apply]
      rwa [hsh, hsh_a, hws] at hv
    have hfin_a_eq : (β.shift n).finVal (InfiniteWord.infSlice a n (finiteLen (b n))) =
        1 - ((β.shift n).partialProd (finiteLen (b n)))⁻¹ := by
      let ℓ := finiteLen (b n)
      have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
      have hfin_a : (β.shift n).finVal (InfiniteWord.infSlice a n ℓ) =
          (β.shift n).finVal (InfiniteWord.infSlice a n (ℓ - 1)) +
            (a (n + (ℓ - 1)) : ℝ) / (β.shift n).partialProd ℓ := by
        conv_lhs => rw [← hℓ1, finVal_infSlice_succ_right, hℓ1]
      have hfin_b : (β.shift n).finVal (InfiniteWord.infSlice (b n) 0 ℓ) =
          (β.shift n).finVal (InfiniteWord.infSlice (b n) 0 (ℓ - 1)) +
            (b n (ℓ - 1) : ℝ) / (β.shift n).partialProd ℓ := by
        conv_lhs => rw [← hℓ1, finVal_shift_infSlice_succ_right, hℓ1, Nat.zero_add]
      have ha_real : (a (n + (ℓ - 1)) : ℝ) = (b n (ℓ - 1) : ℝ) - 1 := by
        have hd : a (n + (ℓ - 1)) = b n (ℓ - 1) - 1 := by
          dsimp only [ℓ]
          simpa [show n + finiteLen (b n) - 1 = n + (finiteLen (b n) - 1) by omega] using hdigit
        rw [hd, Nat.cast_sub hpos_b, Nat.cast_one]
      rw [hfin_a, hpre, ha_real, sub_div, inv_eq_one_div]
      linarith [hval_b, hfin_b]
    rw [hsplit_a, hfin_a_eq, hrep_tail.val_eq, inv_eq_one_div]
    ring

/-- Strict inequality characterization in Lemma `lem:Parry2`: `(β.shift n).val (shift n a) < 1`
iff no finite-truncation boundary match occurs. -/
theorem shift_val_lt_one_iff_of_forall_shift_lt {β : CantorRealBase} {a : ℕ → ℕ} {b : ℕ → ℕ → ℕ}
    (hb : ∀ n : ℕ, (β.shift n).IsRep (b n) 1)
    (hlt : ∀ n : ℕ, toLex (SymbolicDynamics.FullShift.shift n a) < toLex (b n)) (n : ℕ) :
    (β.shift n).val (SymbolicDynamics.FullShift.shift n a) < 1 ↔
      ¬ ∃ ℓ : ℕ, 1 ≤ ℓ ∧ IsFiniteWord (b n) ∧ finiteLen (b n) = ℓ ∧
        0 < b n (ℓ - 1) ∧ InfiniteWord.infSlice a n (ℓ - 1) =
          InfiniteWord.infSlice (b n) 0 (ℓ - 1) ∧
        a (n + ℓ - 1) = b n (ℓ - 1) - 1 ∧
        (β.shift (n + ℓ)).IsRep (SymbolicDynamics.FullShift.shift (n + ℓ) a) 1 := by
  have hle := (isRep_shift_le_one_of_forall_shift_lt hb hlt n).2
  rw [← shift_val_eq_one_iff_of_forall_shift_lt hb hlt n]
  exact ⟨fun h1 heq ↦ h1.ne heq, fun hne ↦ lt_of_le_of_ne hle hne⟩

/-! ### Theorem `thm:Parry` and Corollary `cor:Parry1` -/

/-- Theorem `thm:Parry`: an infinite word `a : ℕ → ℕ` belongs to `D_β` iff
`σ^n(a) <_{lex} d_{β^(n)}^*(1)` for all `n : ℕ`. -/
theorem mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne (β : CantorRealBase)
    {a : ℕ → ℕ} :
    a ∈ β.greedyExpansions ↔
      ∀ n : ℕ,
        toLex (SymbolicDynamics.FullShift.shift n a) < toLex ((β.shift n).quasiGreedyOne) := by
  rw [β.mem_greedyExpansions_iff]
  constructor
  · intro h n
    exact (β.shift n).toLex_lt_quasiGreedyOne_of_ennrealVal_lt_one (h n)
  · intro h n
    have hb : ∀ k, (β.shift k).IsRep ((β.shift k).quasiGreedyOne) 1 := fun k ↦
      (β.shift k).isRep_quasiGreedyOne
    have hrep := (isRep_shift_le_one_of_forall_shift_lt hb h n).1
    have hlt1 : (β.shift n).val (SymbolicDynamics.FullShift.shift n a) < 1 := by
      refine (shift_val_lt_one_iff_of_forall_shift_lt hb h n).2 ?_
      rintro ⟨_, _, hfin, _⟩
      exact (isInfiniteWord_iff.1 ((β.shift n).isInfiniteWord_quasiGreedyOne)) hfin
    rw [hrep.ennrealVal_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hlt1

/-- Corollary `cor:Parry1`: a `β`-representation `a` of `x ∈ [0, 1]` is the greedy `β`-expansion
`d_β(x)` iff `σ^n(a) <_{lex} d_{β^(n)}^*(1)` for all `n ≥ 1`. -/
theorem greedy_eq_iff_forall_shift_lt_quasiGreedyOne (β : CantorRealBase) {a : ℕ → ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (ha : β.IsRep a x) :
    a = β.greedy x ↔
      ∀ n : ℕ, 1 ≤ n →
        toLex (SymbolicDynamics.FullShift.shift n a) < toLex ((β.shift n).quasiGreedyOne) := by
  rw [β.greedy_eq_iff_shift_one_mem hx ha,
    (β.shift 1).mem_greedyExpansions_iff_forall_shift_lt_quasiGreedyOne]
  constructor
  · intro h n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hk := h k
    rw [shift_shift, ← SymbolicDynamics.FullShift.shift_add, Nat.add_comm 1 k] at hk
    exact hk
  · intro h k
    have hk := h (k + 1) (by omega)
    rwa [shift_shift, ← SymbolicDynamics.FullShift.shift_add, Nat.add_comm 1 k]

end CantorRealBase

end Papers.arxiv_2102_07722

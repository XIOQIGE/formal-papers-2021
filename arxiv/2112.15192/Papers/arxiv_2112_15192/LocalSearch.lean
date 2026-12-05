module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Cook, Stephan Held, Keld Helsgaun,
   "Constrained Local Search for Last-Mile Routing", arXiv:2112.15192,
   https://arxiv.org/abs/2112.15192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15192.LocalSearchCore

/-!
# Orientation-Preserving k-opt Moves, Iterated Local Search, and Multi-Run Objective

Formalization under standard Lean axioms of Sections 3.4–3.6 of William Cook, Stephan Held, and
Keld Helsgaun, *Constrained Local Search for Last-Mile Routing*, `arXiv:2112.15192`:

1. **Orientation-Preserving Special 3-opt and 4-opt Moves**:
   impossibility of pure non-reversing 2-opt moves (`no_pure_nonReversing_2opt`) and fixed-edge
   reversal obstruction (`twoOpt_reverses_or_disconnects`,
   `reversed_segment_breaks_fixed_orientation`), unique non-reversing pure 3-opt reconnection
   (`special3OptPerm`, `unique_pure_nonReversing_3opt`, `special3OptTour`) with fixed-edge
   preservation, exact length reduction, and cyclic existence of a positive-gain search start
   (`exists_positive_gain_rotation_3opt`), and unique non-reversing pure 4-opt double-bridge
   reconnection (`special4OptPerm`, `unique_pure_nonReversing_4opt`, `special4OptTour`) with
   fixed-edge preservation and exact length change.
2. **Iterated Local Search, Iterative Partial Transcription, and Multi-Run Objective
   ()**:
   trial budget `iteratedLocalSearchTrials n = 8 * n`, Rohe long-edge excess (`roheExcess`) with
   nearest-neighbor nonnegativity, Iterative Partial Transcription segment replacement
   (`iptReplace`) with permutation/validity preservation and exact common-endpoint path/tour length
   change, trial best-tour update (`ilsTrialUpdate`) with validity/feasibility preservation and
   monotone `(len, pen)` descent, and the multi-run objective (`multiRunValue`,
   `defaultPenaltyMultiplier = 1500`) with `Improves`-monotonicity and feasibility-threshold
   separation.
3. **Concrete Non-Vacuity Witnesses**:
   explicit asymmetric 6-stop ATSP instance lifted to 12 doubled nodes exhibiting genuine
   constraint-preserving, fixed-edge-preserving improving special 3-opt (with positive step-1 and
   step-2 gain), double-bridge 4-opt, and common-endpoint Iterative Partial Transcription moves.

## Main declarations

- `Papers.arxiv_2112_15192.no_pure_nonReversing_2opt`,
  `Papers.arxiv_2112_15192.twoOpt_reverses_or_disconnects`,
  `Papers.arxiv_2112_15192.reversed_segment_breaks_fixed_orientation`,
  `Papers.arxiv_2112_15192.isPureNonReversingKOpt`,
  `Papers.arxiv_2112_15192.unique_pure_nonReversing_3opt`,
  `Papers.arxiv_2112_15192.special3OptTour`,
  `Papers.arxiv_2112_15192.isValidDoubledTour_special3OptTour`,
  `Papers.arxiv_2112_15192.doubledTourLength_special3OptTour`,
  `Papers.arxiv_2112_15192.exists_positive_gain_rotation_3opt`,
  `Papers.arxiv_2112_15192.unique_pure_nonReversing_4opt`,
  `Papers.arxiv_2112_15192.special4OptTour`,
  `Papers.arxiv_2112_15192.isValidDoubledTour_special4OptTour`,
  `Papers.arxiv_2112_15192.doubledTourLength_special4OptTour`
- `Papers.arxiv_2112_15192.roheExcess`, `Papers.arxiv_2112_15192.roheExcess_nonneg`,
  `Papers.arxiv_2112_15192.iptReplace`, `Papers.arxiv_2112_15192.iptReplace_perm`,
  `Papers.arxiv_2112_15192.isValidDoubledTour_iptReplace`,
  `Papers.arxiv_2112_15192.isValidDoubledTour_iptReplace_of_nonFixed_cuts`,
  `Papers.arxiv_2112_15192.pathEdgeLength_iptReplace`,
  `Papers.arxiv_2112_15192.cyclicTourLength_iptReplace`,
  `Papers.arxiv_2112_15192.doubledTourLength_iptReplace`,
  `Papers.arxiv_2112_15192.ilsTrialUpdate`,
  `Papers.arxiv_2112_15192.ilsTrialUpdate_preserves`,
  `Papers.arxiv_2112_15192.len_ilsTrialUpdate_le`,
  `Papers.arxiv_2112_15192.multiRunValue`,
  `Papers.arxiv_2112_15192.multiRunValue_lt_of_improves`,
  `Papers.arxiv_2112_15192.multiRunValue_feasible_of_le_threshold`
- `Papers.arxiv_2112_15192.exists_improving_special3Opt_doubled_fin6`,
  `Papers.arxiv_2112_15192.exists_improving_special4Opt_doubled_fin6`,
  `Papers.arxiv_2112_15192.exists_improving_ipt_doubled_fin6`

## Source correspondence

- `jpt.tex`:
  - Section 3.4 (Figures , ): lines 261–308
  - Section 3.5: lines 311–326
  - Section 3.6: lines 328–334

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_15192

/-! ### §3.4 Orientation-Preserving Special 3-opt and 4-opt Moves -/

section KOptMoves

private lemma list_getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by
  subst h; rfl

private def IsSegmentFixedValid {V : Type*} (P : List (DoubledNode V)) : Prop :=
  ∀ (k : ℕ) (hk : k < P.length) (i : V),
    P[k]'hk = Sum.inl i → ∃ hk1 : k + 1 < P.length, P[k + 1]'hk1 = Sum.inr i

private theorem isSegmentFixedValid_append {V : Type*} {A B : List (DoubledNode V)}
    (hA : IsSegmentFixedValid A) (hB : IsSegmentFixedValid B) :
    IsSegmentFixedValid (A ++ B) := by
  intro k hk i hki
  by_cases hkA : k < A.length
  · have hAk : A[k]'hkA = Sum.inl i := by
      simpa [List.getElem_append_left hkA] using hki
    obtain ⟨hk1, hnext⟩ := hA k hkA i hAk
    refine ⟨by simp; omega, ?_⟩
    simpa [List.getElem_append_left hk1] using hnext
  · have hkB : k - A.length < B.length := by simp at hk; omega
    have hBk : B[k - A.length]'hkB = Sum.inl i := by
      simpa [List.getElem_append_right (Nat.le_of_not_lt hkA)] using hki
    obtain ⟨hk1, hnext⟩ := hB (k - A.length) hkB i hBk
    refine ⟨by simp; omega, ?_⟩
    have hge : A.length ≤ k + 1 := by omega
    have hget : (A ++ B)[k + 1]'(by simp; omega) = B[k + 1 - A.length]'(by omega) :=
      List.getElem_append_right hge
    have hidx : B[k + 1 - A.length]'(by omega) = B[k - A.length + 1]'hk1 := by
      congr 1; omega
    exact hget.trans (hidx.trans hnext)

private theorem isValidDoubledTour_of_isSegmentFixedValid {V : Type*} [Fintype V]
    {D : List (DoubledNode V)} (hne : D ≠ []) (hnd : D.Nodup)
    (hlen : D.length = 2 * Fintype.card V) (hseg : IsSegmentFixedValid D) :
    IsValidDoubledTour D := by
  refine ⟨hne, hnd, hlen, fun k hk i hki ↦ ?_⟩
  obtain ⟨hk1, hnext⟩ := hseg k hk i hki
  have hmod : (k + 1) % D.length = k + 1 := Nat.mod_eq_of_lt hk1
  simpa only [hmod] using hnext

private theorem isSegmentFixedValid_prefix_of_nonFixed_cut {V : Type*} [Fintype V]
    {A B : List (DoubledNode V)} (hD : IsValidDoubledTour (A ++ B))
    (hA : A ≠ []) (hB : B ≠ []) (hcut : ¬ isFixedDoubledEdge (A.getLast hA) (B.head hB)) :
    IsSegmentFixedValid A := by
  intro k hkA i hki
  have hkAB : k < (A ++ B).length := by simp; omega
  have hABk : (A ++ B)[k]'hkAB = Sum.inl i := by
    simpa [List.getElem_append_left hkA] using hki
  have hsucc := hD.2.2.2 k hkAB i hABk
  by_cases hlast : k + 1 = A.length
  · exfalso
    have hmod : (k + 1) % (A ++ B).length = A.length := by
      rw [hlast]
      exact Nat.mod_eq_of_lt (by simp [List.length_pos_of_ne_nil hB])
    have hB0 : (A ++ B)[(k + 1) % (A ++ B).length]'(Nat.mod_lt _ (by omega)) = B.head hB := by
      simp only [hmod, List.getElem_append_right le_rfl, Nat.sub_self, List.head_eq_getElem_zero]
    rw [hB0] at hsucc
    have hAlast : A.getLast hA = Sum.inl i := by
      rw [List.getLast_eq_getElem]
      have : A.length - 1 = k := by omega
      simpa [this] using hki
    exact hcut ⟨i, Or.inl ⟨hAlast, hsucc⟩⟩
  · have hk1 : k + 1 < A.length := by omega
    refine ⟨hk1, ?_⟩
    have hmod : (k + 1) % (A ++ B).length = k + 1 := Nat.mod_eq_of_lt (by simp; omega)
    have hAnext :
        (A ++ B)[(k + 1) % (A ++ B).length]'(Nat.mod_lt _ (by omega)) = A[k + 1]'hk1 := by
      simp only [hmod, List.getElem_append_left hk1]
    exact hAnext.symm.trans hsucc

private theorem isSegmentFixedValid_suffix_of_nonFixed_cut {V : Type*} [Fintype V]
    {A B : List (DoubledNode V)} (hD : IsValidDoubledTour (A ++ B))
    (hA : A ≠ []) (hB : B ≠ []) (hcut : ¬ isFixedDoubledEdge (B.getLast hB) (A.head hA)) :
    IsSegmentFixedValid B := by
  intro k hkB i hki
  have hkAB : A.length + k < (A ++ B).length := by simp; omega
  have hABk : (A ++ B)[A.length + k]'hkAB = Sum.inl i := by
    have hget : (A ++ B)[A.length + k]'hkAB = B[A.length + k - A.length]'(by omega) :=
      List.getElem_append_right (Nat.le_add_right _ _)
    have hsub : B[A.length + k - A.length]'(by omega) = B[k]'hkB := by congr 1; omega
    exact hget.trans (hsub.trans hki)
  have hsucc := hD.2.2.2 (A.length + k) hkAB i hABk
  by_cases hlast : k + 1 = B.length
  · exfalso
    have hmod : (A.length + k + 1) % (A ++ B).length = 0 := by
      have : A.length + k + 1 = (A ++ B).length := by simp; omega
      rw [this, Nat.mod_self]
    have hA0 : (A ++ B)[(A.length + k + 1) % (A ++ B).length]'(Nat.mod_lt _ (by omega)) =
        A.head hA := by
      simp only [hmod, List.getElem_append_left (List.length_pos_of_ne_nil hA),
        List.head_eq_getElem_zero]
    rw [hA0] at hsucc
    have hBlast : B.getLast hB = Sum.inl i := by
      rw [List.getLast_eq_getElem]
      have : B.length - 1 = k := by omega
      simpa [this] using hki
    exact hcut ⟨i, Or.inl ⟨hBlast, hsucc⟩⟩
  · have hk1 : k + 1 < B.length := by omega
    refine ⟨hk1, ?_⟩
    have hmod : (A.length + k + 1) % (A ++ B).length = A.length + (k + 1) :=
      Nat.mod_eq_of_lt (by simp; omega)
    have hBnext : (A ++ B)[(A.length + k + 1) % (A ++ B).length]'(Nat.mod_lt _ (by omega)) =
        B[k + 1]'hk1 := by
      simp only [hmod, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hBnext.symm.trans hsucc

private theorem isSegmentFixedValid_middle_of_nonFixed_cut {V : Type*} [Fintype V]
    {A B C : List (DoubledNode V)} (hD : IsValidDoubledTour (A ++ B ++ C))
    (hB : B ≠ []) (hC : C ≠ []) (hcut : ¬ isFixedDoubledEdge (B.getLast hB) (C.head hC)) :
    IsSegmentFixedValid B := by
  have hD' : IsValidDoubledTour ((A ++ B) ++ C) := by simpa [List.append_assoc] using hD
  have hAB : A ++ B ≠ [] := by simp [hB]
  have hAlast : (A ++ B).getLast hAB = B.getLast hB := List.getLast_append_of_ne_nil hAB hB
  have hsegAB := isSegmentFixedValid_prefix_of_nonFixed_cut hD' hAB hC (hAlast ▸ hcut)
  intro k hkB i hki
  have hkAB : A.length + k < (A ++ B).length := by simp; omega
  have hABk : (A ++ B)[A.length + k]'hkAB = Sum.inl i := by
    have hget : (A ++ B)[A.length + k]'hkAB = B[A.length + k - A.length]'(by omega) :=
      List.getElem_append_right (Nat.le_add_right _ _)
    have hsub : B[A.length + k - A.length]'(by omega) = B[k]'hkB := by congr 1; omega
    exact hget.trans (hsub.trans hki)
  obtain ⟨hk1, hnext⟩ := hsegAB (A.length + k) hkAB i hABk
  have hk1' : k + 1 < B.length := by simp at hk1; omega
  refine ⟨hk1', ?_⟩
  have hget : (A ++ B)[A.length + k + 1]'hk1 = B[A.length + k + 1 - A.length]'(by omega) :=
    List.getElem_append_right (by omega : A.length ≤ A.length + k + 1)
  have hsub : B[A.length + k + 1 - A.length]'(by omega) = B[k + 1]'hk1' := by congr 1; omega
  exact (hget.trans hsub).symm.trans hnext

/-- A permutation `σ : Equiv.Perm (Fin k)` of `k` oriented tour segments represents a pure
non-reversing `k`-opt reconnection if it forms a single cycle and reuses none of the `k` deleted
transitions `m ↦ (m + 1) mod k`. -/
def isPureNonReversingKOpt {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) : Prop :=
  (∀ m : Fin k, ∃ r < k, (σ^[r]) ⟨0, hk⟩ = m) ∧
    ∀ m : Fin k, σ m ≠ ⟨(m.1 + 1) % k, Nat.mod_lt _ hk⟩

theorem isPureNonReversingKOpt_def {k : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) :
    isPureNonReversingKOpt hk σ =
      ((∀ m : Fin k, ∃ r < k, (σ^[r]) ⟨0, hk⟩ = m) ∧
        ∀ m : Fin k, σ m ≠ ⟨(m.1 + 1) % k, Nat.mod_lt _ hk⟩) := rfl

/-- **Impossibility of non-reversing 2-opt moves**: there is no pure non-reversing 2-opt
reconnection of two oriented tour segments. -/
theorem no_pure_nonReversing_2opt :
    ¬ ∃ σ : Equiv.Perm (Fin 2), isPureNonReversingKOpt (by decide : 0 < 2) σ := by
  rintro ⟨σ, hcyc, hpure⟩
  obtain ⟨r, hr, hr1⟩ := hcyc 1
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · simp at hr1
  · simp only [Function.iterate_one] at hr1
    exact hpure 0 hr1

/-- Explicit 2-opt dichotomy on two oriented tour segments: without segment reversal, the only two
reconnections are the identity tour `σ = swap 0 1` or the disconnected two-subtour `σ = 1`. -/
theorem twoOpt_reverses_or_disconnects (σ : Equiv.Perm (Fin 2)) :
    σ = Equiv.swap 0 1 ∨ (σ 0 = 0 ∧ σ 1 = 1) := by
  rcases Fin.eq_zero_or_eq_succ (σ 0) with h0 | ⟨j, hj⟩
  · right
    refine ⟨h0, ?_⟩
    rcases Fin.eq_zero_or_eq_succ (σ 1) with h1 | ⟨j', hj'⟩
    · exfalso
      have h01 : (0 : Fin 2) = 1 := σ.injective (h0.trans h1.symm)
      cases h01
    · fin_cases j'; exact hj'
  · fin_cases j
    left
    ext x
    fin_cases x
    · simp [hj]
    · rcases Fin.eq_zero_or_eq_succ (σ 1) with h1 | ⟨j', hj'⟩
      · simp [h1]
      · fin_cases j'
        exfalso
        have h10 : (1 : Fin 2) = 0 := σ.injective (hj'.trans hj.symm)
        cases h10

/-- Reversing any tour segment `P₂` containing a fixed edge `[Sum.inl i, Sum.inr i]` on an instance
with `2 ≤ Fintype.card V` violates `IsValidDoubledTour`. -/
theorem reversed_segment_breaks_fixed_orientation {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (P₁ P₂ q₁ q₂ : List (DoubledNode V)) (i : V)
    (hP₂ : P₂ = q₁ ++ [Sum.inl i, Sum.inr i] ++ q₂) :
    ¬ IsValidDoubledTour (P₁ ++ P₂.reverse) := by
  intro hval
  have hrev : P₂.reverse = q₂.reverse ++ [Sum.inr i, Sum.inl i] ++ q₁.reverse := by
    subst hP₂
    simp [List.reverse_append, List.append_assoc]
  let D := P₁ ++ P₂.reverse
  have hD : D = (P₁ ++ q₂.reverse) ++ [Sum.inr i, Sum.inl i] ++ q₁.reverse := by
    simp [D, hrev, List.append_assoc]
  let k := (P₁ ++ q₂.reverse).length + 1
  have hk : k < D.length := by rw [hD]; simp [k]; omega
  have hDk : D[k]'hk = Sum.inl i := by
    let pre := (P₁ ++ q₂.reverse) ++ [Sum.inr i]
    have hpre : pre.length = k := by simp [pre, k]; omega
    have hDsplit : D = pre ++ (Sum.inl i :: q₁.reverse) := by
      simp [pre, hD, List.append_assoc]
    have hDget := list_getElem_eq_of_eq hDsplit hk (by simp [hpre])
    have hget : (pre ++ (Sum.inl i :: q₁.reverse))[k]'(by simp [hpre]) =
        (Sum.inl i :: q₁.reverse)[k - pre.length]'(by simp [hpre]) :=
      List.getElem_append_right (by rw [hpre])
    have hzero : (Sum.inl i :: q₁.reverse)[k - pre.length]'(by simp [hpre]) = Sum.inl i := by
      simp [hpre]
    exact hDget.trans (hget.trans hzero)
  have hsucc := hval.2.2.2 k hk i hDk
  have hk_prev : (P₁ ++ q₂.reverse).length < D.length := by
    rw [hD]; simp [List.append_assoc]
  have hDprev : D[(P₁ ++ q₂.reverse).length]'hk_prev = Sum.inr i := by
    let pre := P₁ ++ q₂.reverse
    have hDsplit : D = pre ++ (Sum.inr i :: Sum.inl i :: q₁.reverse) := by
      simp [pre, hD, List.append_assoc]
    have hDget := list_getElem_eq_of_eq hDsplit hk_prev (by simp [pre])
    have hget : (pre ++ (Sum.inr i :: Sum.inl i :: q₁.reverse))[pre.length]'(by simp) =
        (Sum.inr i :: Sum.inl i :: q₁.reverse)[pre.length - pre.length]'(by simp) :=
      List.getElem_append_right le_rfl
    have hzero :
        (Sum.inr i :: Sum.inl i :: q₁.reverse)[pre.length - pre.length]'(by simp) = Sum.inr i := by
      simp
    exact hDget.trans (hget.trans hzero)
  have heq_idx : (k + 1) % D.length = (P₁ ++ q₂.reverse).length :=
    (List.Nodup.getElem_inj_iff hval.2.1).mp (hsucc.trans hDprev.symm)
  have hlen_eq_two : D.length = 2 := by
    by_cases hlast : k + 1 = D.length
    · rw [hlast, Nat.mod_self] at heq_idx; omega
    · rw [Nat.mod_eq_of_lt (by omega : k + 1 < D.length)] at heq_idx; omega
  have hlen_ge_four : 4 ≤ D.length := by
    have : D.length = 2 * Fintype.card V := hval.2.2.1
    omega
  omega

/-- The unique pure non-reversing 3-opt segment permutation on `Fin 3`: `0 ↦ 2 ↦ 1 ↦ 0`. -/
def special3OptPerm : Equiv.Perm (Fin 3) where
  toFun := fun m ↦ ⟨(m.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
  invFun := fun m ↦ ⟨(m.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
  left_inv := fun m ↦ by fin_cases m <;> decide
  right_inv := fun m ↦ by fin_cases m <;> decide

@[simp, grind =]
theorem special3OptPerm_zero : special3OptPerm 0 = 2 := rfl

@[simp, grind =]
theorem special3OptPerm_one : special3OptPerm 1 = 0 := rfl

@[simp, grind =]
theorem special3OptPerm_two : special3OptPerm 2 = 1 := rfl

theorem isPureNonReversingKOpt_special3OptPerm :
    isPureNonReversingKOpt (by decide : 0 < 3) special3OptPerm := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · fin_cases m
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  · fin_cases m <;> decide

/-- **Uniqueness of the special 3-opt move**. -/
theorem unique_pure_nonReversing_3opt (σ : Equiv.Perm (Fin 3)) :
    isPureNonReversingKOpt (by decide : 0 < 3) σ ↔ σ = special3OptPerm := by
  refine ⟨fun ⟨hcyc, hpure⟩ ↦ ?_, fun hEq ↦ hEq ▸ isPureNonReversingKOpt_special3OptPerm⟩
  have h0_ne_0 : σ 0 ≠ 0 := by
    intro h0
    obtain ⟨r, _, hr1⟩ := hcyc 1
    have hfix : ∀ n : ℕ, (σ^[n]) (0 : Fin 3) = 0 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, h0]
    have hz : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    rw [hz, hfix r] at hr1
    cases hr1
  have h0_ne_1 : σ 0 ≠ 1 := hpure 0
  have hσ0 : σ 0 = 2 := by
    rcases Fin.eq_zero_or_eq_succ (σ 0) with h | ⟨j, hj⟩
    · exact (h0_ne_0 h).elim
    · fin_cases j
      · exact (h0_ne_1 hj).elim
      · exact hj
  have h2_ne_0 : σ 2 ≠ 0 := hpure 2
  have h2_ne_2 : σ 2 ≠ 2 := fun h ↦ absurd (σ.injective (h.trans hσ0.symm)) (by decide)
  have hσ2 : σ 2 = 1 := by
    rcases Fin.eq_zero_or_eq_succ (σ 2) with h | ⟨j, hj⟩
    · exact (h2_ne_0 h).elim
    · fin_cases j
      · exact hj
      · exact (h2_ne_2 hj).elim
  have hσ1 : σ 1 = 0 := by
    rcases Fin.eq_zero_or_eq_succ (σ 1) with h | ⟨j, hj⟩
    · exact h
    · fin_cases j
      · exact absurd (σ.injective (hj.trans hσ2.symm)) (by decide)
      · exact absurd (σ.injective (hj.trans hσ0.symm)) (by decide)
  ext m
  fin_cases m <;> simp [hσ0, hσ1, hσ2]

/-- Result of applying the orientation-preserving special 3-opt move: `P₀ ++ P₂ ++ P₁`. -/
def special3OptTour {α : Type*} (P₀ P₁ P₂ : List α) : List α :=
  P₀ ++ P₂ ++ P₁

theorem special3OptTour_def {α : Type*} (P₀ P₁ P₂ : List α) :
    special3OptTour P₀ P₁ P₂ = P₀ ++ P₂ ++ P₁ := rfl

/-- `special3OptTour P₀ P₁ P₂` preserves `IsValidDoubledTour` when the three cuts are non-fixed. -/
theorem isValidDoubledTour_special3OptTour {V : Type*} [Fintype V]
    {P₀ P₁ P₂ : List (DoubledNode V)}
    (hD : IsValidDoubledTour (P₀ ++ P₁ ++ P₂))
    (h₀ : P₀ ≠ []) (h₁ : P₁ ≠ []) (h₂ : P₂ ≠ [])
    (hcut01 : ¬ isFixedDoubledEdge (P₀.getLast h₀) (P₁.head h₁))
    (hcut12 : ¬ isFixedDoubledEdge (P₁.getLast h₁) (P₂.head h₂))
    (hcut20 : ¬ isFixedDoubledEdge (P₂.getLast h₂) (P₀.head h₀)) :
    IsValidDoubledTour (special3OptTour P₀ P₁ P₂) := by
  have hD0 : IsValidDoubledTour (P₀ ++ (P₁ ++ P₂)) := by simpa [List.append_assoc] using hD
  have hP₁₂_ne : P₁ ++ P₂ ≠ [] := by simp [h₁]
  have hP₁₂_head : (P₁ ++ P₂).head hP₁₂_ne = P₁.head h₁ := List.head_append_of_ne_nil h₁
  have hseg0 : IsSegmentFixedValid P₀ :=
    isSegmentFixedValid_prefix_of_nonFixed_cut hD0 h₀ hP₁₂_ne (hP₁₂_head ▸ hcut01)
  have hseg1 : IsSegmentFixedValid P₁ :=
    isSegmentFixedValid_middle_of_nonFixed_cut hD h₁ h₂ hcut12
  have hP₀₁_ne : P₀ ++ P₁ ≠ [] := by simp [h₀]
  have hP₀₁_head : (P₀ ++ P₁).head hP₀₁_ne = P₀.head h₀ := List.head_append_of_ne_nil h₀
  have hseg2 : IsSegmentFixedValid P₂ :=
    isSegmentFixedValid_suffix_of_nonFixed_cut hD hP₀₁_ne h₂ (hP₀₁_head ▸ hcut20)
  have hsegNew : IsSegmentFixedValid (special3OptTour P₀ P₁ P₂) :=
    isSegmentFixedValid_append (isSegmentFixedValid_append hseg0 hseg2) hseg1
  have hperm : (special3OptTour P₀ P₁ P₂).Perm (P₀ ++ P₁ ++ P₂) := by
    rw [special3OptTour_def, List.append_assoc, List.append_assoc]
    exact List.Perm.append_left P₀ List.perm_append_comm
  refine isValidDoubledTour_of_isSegmentFixedValid (by simp [special3OptTour_def, h₀])
    (hperm.nodup_iff.mpr hD.2.1) (by rw [hperm.length_eq, hD.2.2.1]) hsegNew

/-- First-step positive gain `w t₁ t₂ - w t₂ t₃` for special 3-opt search. -/
def gain3Step1 {α : Type*} (w : α → α → ℝ) (t₁ t₂ t₃ : α) : ℝ :=
  w t₁ t₂ - w t₂ t₃

/-- Second-step cumulative positive gain for special 3-opt search. -/
def gain3Step2 {α : Type*} (w : α → α → ℝ) (t₁ t₂ t₃ t₄ t₅ : α) : ℝ :=
  (w t₁ t₂ + w t₃ t₄) - (w t₂ t₃ + w t₄ t₅)

/-- Full 3-opt objective gain when deleting `(t₁, t₂), (t₃, t₄), (t₅, t₆)` and adding
`(t₂, t₃), (t₄, t₅), (t₆, t₁)`. -/
def gain3Full {α : Type*} (w : α → α → ℝ) (t₁ t₂ t₃ t₄ t₅ t₆ : α) : ℝ :=
  (w t₁ t₂ + w t₃ t₄ + w t₅ t₆) - (w t₂ t₃ + w t₄ t₅ + w t₆ t₁)

theorem gain3Step1_def {α : Type*} (w : α → α → ℝ) (t₁ t₂ t₃ : α) :
    gain3Step1 w t₁ t₂ t₃ = w t₁ t₂ - w t₂ t₃ := rfl

theorem gain3Step2_def {α : Type*} (w : α → α → ℝ) (t₁ t₂ t₃ t₄ t₅ : α) :
    gain3Step2 w t₁ t₂ t₃ t₄ t₅ = (w t₁ t₂ + w t₃ t₄) - (w t₂ t₃ + w t₄ t₅) := rfl

theorem gain3Full_def {α : Type*} (w : α → α → ℝ) (t₁ t₂ t₃ t₄ t₅ t₆ : α) :
    gain3Full w t₁ t₂ t₃ t₄ t₅ t₆ =
      (w t₁ t₂ + w t₃ t₄ + w t₅ t₆) - (w t₂ t₃ + w t₄ t₅ + w t₆ t₁) := rfl

/-- Exact symmetric cyclic tour-length change for `special3OptTour P₀ P₁ P₂`. -/
theorem cyclicTourLength_special3OptTour {α : Type*} {w : α → α → ℝ}
    (hsym : ∀ x y, w x y = w y x)
    {P₀ P₁ P₂ : List α} (h₀ : P₀ ≠ []) (h₁ : P₁ ≠ []) (h₂ : P₂ ≠ []) :
    cyclicTourLength w (special3OptTour P₀ P₁ P₂) =
      cyclicTourLength w (P₀ ++ P₁ ++ P₂) -
        gain3Full w (P₂.getLast h₂) (P₀.head h₀) (P₁.getLast h₁)
          (P₂.head h₂) (P₀.getLast h₀) (P₁.head h₁) := by
  have hP₀₁ : P₀ ++ P₁ ≠ [] := by simp [h₀]
  have hP₀₂ : P₀ ++ P₂ ≠ [] := by simp [h₀]
  have hP₀₁₂ : P₀ ++ P₁ ++ P₂ ≠ [] := by simp [h₀]
  have hP₀₂₁ : P₀ ++ P₂ ++ P₁ ≠ [] := by simp [h₀]
  rw [special3OptTour_def,
    cyclicTourLength_eq_pathEdgeLength_add_closing w hP₀₂₁,
    cyclicTourLength_eq_pathEdgeLength_add_closing w hP₀₁₂,
    pathEdgeLength_append w hP₀₂ h₁, pathEdgeLength_append w h₀ h₂,
    pathEdgeLength_append w hP₀₁ h₂, pathEdgeLength_append w h₀ h₁]
  have h1 : (P₀ ++ P₂).getLast hP₀₂ = P₂.getLast h₂ := List.getLast_append_of_ne_nil hP₀₂ h₂
  have h2 : (P₀ ++ P₁).getLast hP₀₁ = P₁.getLast h₁ := List.getLast_append_of_ne_nil hP₀₁ h₁
  have h3 : (P₀ ++ P₂ ++ P₁).getLast hP₀₂₁ = P₁.getLast h₁ :=
    List.getLast_append_of_ne_nil hP₀₂₁ h₁
  have h4 : (P₀ ++ P₁ ++ P₂).getLast hP₀₁₂ = P₂.getLast h₂ :=
    List.getLast_append_of_ne_nil hP₀₁₂ h₂
  have h5 : (P₀ ++ P₂ ++ P₁).head hP₀₂₁ = P₀.head h₀ := by
    have hR : ((P₀ ++ P₂) ++ P₁).head hP₀₂₁ = (P₀ ++ (P₂ ++ P₁)).head (by simp [h₀]) := by
      congr 1; exact List.append_assoc ..
    exact hR.trans (List.head_append_of_ne_nil h₀)
  have h6 : (P₀ ++ P₁ ++ P₂).head hP₀₁₂ = P₀.head h₀ := by
    have hR : ((P₀ ++ P₁) ++ P₂).head hP₀₁₂ = (P₀ ++ (P₁ ++ P₂)).head (by simp [h₀]) := by
      congr 1; exact List.append_assoc ..
    exact hR.trans (List.head_append_of_ne_nil h₀)
  rw [h1, h2, h3, h4, h5, h6, gain3Full_def]
  rw [hsym (P₁.getLast h₁) (P₀.head h₀), hsym (P₀.getLast h₀) (P₂.head h₂),
    hsym (P₂.getLast h₂) (P₁.head h₁)]
  ring

theorem doubledTourLength_special3OptTour {V : Type*} (cost : V → V → ℝ) (M : ℝ)
    {P₀ P₁ P₂ : List (DoubledNode V)} (h₀ : P₀ ≠ []) (h₁ : P₁ ≠ []) (h₂ : P₂ ≠ []) :
    doubledTourLength cost M (special3OptTour P₀ P₁ P₂) =
      doubledTourLength cost M (P₀ ++ P₁ ++ P₂) -
        gain3Full (doubledEdgeCost cost M) (P₂.getLast h₂) (P₀.head h₀) (P₁.getLast h₁)
          (P₂.head h₂) (P₀.getLast h₀) (P₁.head h₁) :=
  cyclicTourLength_special3OptTour (doubledEdgeCost_symm cost M) h₀ h₁ h₂

theorem doubledTourLength_special3OptTour_lt_iff {V : Type*} (cost : V → V → ℝ) (M : ℝ)
    {P₀ P₁ P₂ : List (DoubledNode V)} (h₀ : P₀ ≠ []) (h₁ : P₁ ≠ []) (h₂ : P₂ ≠ []) :
    doubledTourLength cost M (special3OptTour P₀ P₁ P₂) <
        doubledTourLength cost M (P₀ ++ P₁ ++ P₂) ↔
      0 < gain3Full (doubledEdgeCost cost M) (P₂.getLast h₂) (P₀.head h₀) (P₁.getLast h₁)
        (P₂.head h₂) (P₀.getLast h₀) (P₁.head h₁) := by
  rw [doubledTourLength_special3OptTour cost M h₀ h₁ h₂]
  constructor <;> intro h <;> linarith

/-- **Positive-gain prefix theorem for special 3-opt moves**. -/
theorem exists_positive_gain_rotation_3opt {α : Type*} (w : α → α → ℝ)
    (t₁ t₂ t₃ t₄ t₅ t₆ : α) (hpos : 0 < gain3Full w t₁ t₂ t₃ t₄ t₅ t₆) :
    (0 < gain3Step1 w t₁ t₂ t₃ ∧ 0 < gain3Step2 w t₁ t₂ t₃ t₄ t₅ ∧
        0 < gain3Full w t₁ t₂ t₃ t₄ t₅ t₆) ∨
      (0 < gain3Step1 w t₃ t₄ t₅ ∧ 0 < gain3Step2 w t₃ t₄ t₅ t₆ t₁ ∧
        0 < gain3Full w t₃ t₄ t₅ t₆ t₁ t₂) ∨
      (0 < gain3Step1 w t₅ t₆ t₁ ∧ 0 < gain3Step2 w t₅ t₆ t₁ t₂ t₃ ∧
        0 < gain3Full w t₅ t₆ t₁ t₂ t₃ t₄) := by
  simp only [gain3Step1_def, gain3Step2_def, gain3Full_def] at hpos ⊢
  by_cases h1 : 0 < w t₁ t₂ - w t₂ t₃
  · by_cases h12 : 0 < w t₁ t₂ + w t₃ t₄ - (w t₂ t₃ + w t₄ t₅)
    · exact Or.inl ⟨h1, h12, hpos⟩
    · right; right
      exact ⟨by linarith, by linarith, by linarith⟩
  · by_cases h2 : 0 < w t₃ t₄ - w t₄ t₅
    · by_cases h23 : 0 < w t₃ t₄ + w t₅ t₆ - (w t₄ t₅ + w t₆ t₁)
      · exact Or.inr (Or.inl ⟨h2, h23, by linarith⟩)
      · right; right
        exact ⟨by linarith, by linarith, by linarith⟩
    · right; right
      exact ⟨by linarith, by linarith, by linarith⟩

/-- The unique pure non-reversing 4-opt double-bridge segment permutation on `Fin 4`. -/
def special4OptPerm : Equiv.Perm (Fin 4) where
  toFun := fun m ↦ ⟨(m.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩
  invFun := fun m ↦ ⟨(m.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
  left_inv := fun m ↦ by fin_cases m <;> decide
  right_inv := fun m ↦ by fin_cases m <;> decide

@[simp, grind =]
theorem special4OptPerm_zero : special4OptPerm 0 = 3 := rfl

@[simp, grind =]
theorem special4OptPerm_one : special4OptPerm 1 = 0 := rfl

@[simp, grind =]
theorem special4OptPerm_two : special4OptPerm 2 = 1 := rfl

@[simp, grind =]
theorem special4OptPerm_three : special4OptPerm 3 = 2 := rfl

theorem isPureNonReversingKOpt_special4OptPerm :
    isPureNonReversingKOpt (by decide : 0 < 4) special4OptPerm := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · fin_cases m
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  · fin_cases m <;> decide

/-- **Uniqueness of the special 4-opt double-bridge move**. -/
theorem unique_pure_nonReversing_4opt (σ : Equiv.Perm (Fin 4)) :
    isPureNonReversingKOpt (by decide : 0 < 4) σ ↔ σ = special4OptPerm := by
  refine ⟨fun ⟨hcyc, hpure⟩ ↦ ?_, fun hEq ↦ hEq ▸ isPureNonReversingKOpt_special4OptPerm⟩
  have hz : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
  have h0_ne_0 : σ 0 ≠ 0 := by
    intro h0
    obtain ⟨r, _, hr1⟩ := hcyc 1
    have hfix : ∀ n : ℕ, (σ^[n]) (0 : Fin 4) = 0 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, h0]
    rw [hz, hfix r] at hr1
    cases hr1
  have h0_ne_1 : σ 0 ≠ 1 := hpure 0
  have hσ0_cases : σ 0 = 2 ∨ σ 0 = 3 := by
    rcases Fin.eq_zero_or_eq_succ (σ 0) with h | ⟨j, hj⟩
    · exact (h0_ne_0 h).elim
    · fin_cases j
      · exact (h0_ne_1 hj).elim
      · exact Or.inl hj
      · exact Or.inr hj
  have hσ0 : σ 0 = 3 := by
    rcases hσ0_cases with h2 | h3
    · exfalso
      have h2_ne_2 : σ 2 ≠ 2 := fun h ↦ absurd (σ.injective (h.trans h2.symm)) (by decide)
      have h2_ne_3 : σ 2 ≠ 3 := hpure 2
      have h2_ne_0 : σ 2 ≠ 0 := by
        intro h20
        obtain ⟨r, _, hr1⟩ := hcyc 1
        have hsub : ∀ n : ℕ, (σ^[n]) (0 : Fin 4) = 0 ∨ (σ^[n]) (0 : Fin 4) = 2 := fun n ↦ by
          induction n with
          | zero => exact Or.inl rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply']
            rcases ih with h | h <;> simp [h, h2, h20]
        rw [hz] at hr1
        rcases hsub r with h | h <;> rw [h] at hr1 <;> cases hr1
      have hσ2 : σ 2 = 1 := by
        rcases Fin.eq_zero_or_eq_succ (σ 2) with h | ⟨j, hj⟩
        · exact (h2_ne_0 h).elim
        · fin_cases j
          · exact hj
          · exact (h2_ne_2 hj).elim
          · exact (h2_ne_3 hj).elim
      have h3_ne_0 : σ 3 ≠ 0 := hpure 3
      have h3_ne_2 : σ 3 ≠ 2 := fun h ↦ absurd (σ.injective (h.trans h2.symm)) (by decide)
      have h3_ne_1 : σ 3 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans hσ2.symm)) (by decide)
      have hσ3 : σ 3 = 3 := by
        rcases Fin.eq_zero_or_eq_succ (σ 3) with h | ⟨j, hj⟩
        · exact (h3_ne_0 h).elim
        · fin_cases j
          · exact (h3_ne_1 hj).elim
          · exact (h3_ne_2 hj).elim
          · exact hj
      obtain ⟨r, _, hr3⟩ := hcyc 3
      have hsub : ∀ n : ℕ, (σ^[n]) (0 : Fin 4) ≠ 3 := fun n ↦ by
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          intro heq
          exact ih (σ.injective (heq.trans hσ3.symm))
      rw [hz] at hr3
      exact hsub r hr3
    · exact h3
  have h3_ne_0 : σ 3 ≠ 0 := hpure 3
  have h3_ne_3 : σ 3 ≠ 3 := fun h ↦ absurd (σ.injective (h.trans hσ0.symm)) (by decide)
  have hσ3_cases : σ 3 = 1 ∨ σ 3 = 2 := by
    rcases Fin.eq_zero_or_eq_succ (σ 3) with h | ⟨j, hj⟩
    · exact (h3_ne_0 h).elim
    · fin_cases j
      · exact Or.inl hj
      · exact Or.inr hj
      · exact (h3_ne_3 hj).elim
  have hσ3 : σ 3 = 2 := by
    rcases hσ3_cases with h31 | h32
    · exfalso
      have h1_ne_2 : σ 1 ≠ 2 := hpure 1
      have h1_ne_3 : σ 1 ≠ 3 := fun h ↦ absurd (σ.injective (h.trans hσ0.symm)) (by decide)
      have h1_ne_1 : σ 1 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h31.symm)) (by decide)
      have hσ1 : σ 1 = 0 := by
        rcases Fin.eq_zero_or_eq_succ (σ 1) with h | ⟨j, hj⟩
        · exact h
        · fin_cases j
          · exact (h1_ne_1 hj).elim
          · exact (h1_ne_2 hj).elim
          · exact (h1_ne_3 hj).elim
      obtain ⟨r, _, hr2⟩ := hcyc 2
      have hsub : ∀ n : ℕ,
          (σ^[n]) (0 : Fin 4) = 0 ∨ (σ^[n]) (0 : Fin 4) = 3 ∨ (σ^[n]) (0 : Fin 4) = 1 :=
        fun n ↦ by
          induction n with
          | zero => exact Or.inl rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply']
            rcases ih with h | h | h <;> simp [h, hσ0, h31, hσ1]
      rw [hz] at hr2
      rcases hsub r with h | h | h <;> rw [h] at hr2 <;> cases hr2
    · exact h32
  have h2_ne_3 : σ 2 ≠ 3 := hpure 2
  have h2_ne_2 : σ 2 ≠ 2 := fun h ↦ absurd (σ.injective (h.trans hσ3.symm)) (by decide)
  have h2_ne_0 : σ 2 ≠ 0 := by
    intro h20
    obtain ⟨r, _, hr1⟩ := hcyc 1
    have hsub : ∀ n : ℕ,
        (σ^[n]) (0 : Fin 4) = 0 ∨ (σ^[n]) (0 : Fin 4) = 3 ∨ (σ^[n]) (0 : Fin 4) = 2 :=
      fun n ↦ by
        induction n with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with h | h | h <;> simp [h, hσ0, hσ3, h20]
    rw [hz] at hr1
    rcases hsub r with h | h | h <;> rw [h] at hr1 <;> cases hr1
  have hσ2 : σ 2 = 1 := by
    rcases Fin.eq_zero_or_eq_succ (σ 2) with h | ⟨j, hj⟩
    · exact (h2_ne_0 h).elim
    · fin_cases j
      · exact hj
      · exact (h2_ne_2 hj).elim
      · exact (h2_ne_3 hj).elim
  have hσ1 : σ 1 = 0 := by
    rcases Fin.eq_zero_or_eq_succ (σ 1) with h | ⟨j, hj⟩
    · exact h
    · fin_cases j
      · exact absurd (σ.injective (hj.trans hσ2.symm)) (by decide)
      · exact absurd (σ.injective (hj.trans hσ3.symm)) (by decide)
      · exact absurd (σ.injective (hj.trans hσ0.symm)) (by decide)
  ext m
  fin_cases m <;> simp [hσ0, hσ1, hσ2, hσ3]

/-- Result of applying the orientation-preserving special 4-opt double-bridge move. -/
def special4OptTour {α : Type*} (P₀ P₁ P₂ P₃ : List α) : List α :=
  P₀ ++ P₃ ++ P₂ ++ P₁

theorem special4OptTour_def {α : Type*} (P₀ P₁ P₂ P₃ : List α) :
    special4OptTour P₀ P₁ P₂ P₃ = P₀ ++ P₃ ++ P₂ ++ P₁ := rfl

/-- `special4OptTour P₀ P₁ P₂ P₃` preserves `IsValidDoubledTour` when the four cut edges are
non-fixed. -/
theorem isValidDoubledTour_special4OptTour {V : Type*} [Fintype V]
    {P₀ P₁ P₂ P₃ : List (DoubledNode V)}
    (hD : IsValidDoubledTour (P₀ ++ P₁ ++ P₂ ++ P₃))
    (h₀ : P₀ ≠ []) (h₁ : P₁ ≠ []) (h₂ : P₂ ≠ []) (h₃ : P₃ ≠ [])
    (hcut01 : ¬ isFixedDoubledEdge (P₀.getLast h₀) (P₁.head h₁))
    (hcut12 : ¬ isFixedDoubledEdge (P₁.getLast h₁) (P₂.head h₂))
    (hcut23 : ¬ isFixedDoubledEdge (P₂.getLast h₂) (P₃.head h₃))
    (hcut30 : ¬ isFixedDoubledEdge (P₃.getLast h₃) (P₀.head h₀)) :
    IsValidDoubledTour (special4OptTour P₀ P₁ P₂ P₃) := by
  have hD0 : IsValidDoubledTour (P₀ ++ (P₁ ++ P₂ ++ P₃)) := by
    simpa [List.append_assoc] using hD
  have hP₁₂₃_ne : P₁ ++ P₂ ++ P₃ ≠ [] := by simp [h₁]
  have hP₁₂₃_head : (P₁ ++ P₂ ++ P₃).head hP₁₂₃_ne = P₁.head h₁ := by
    have hR : ((P₁ ++ P₂) ++ P₃).head hP₁₂₃_ne = (P₁ ++ (P₂ ++ P₃)).head (by simp [h₁]) := by
      congr 1; exact List.append_assoc ..
    exact hR.trans (List.head_append_of_ne_nil h₁)
  have hseg0 : IsSegmentFixedValid P₀ :=
    isSegmentFixedValid_prefix_of_nonFixed_cut hD0 h₀ hP₁₂₃_ne (hP₁₂₃_head ▸ hcut01)
  have hD1 : IsValidDoubledTour (P₀ ++ P₁ ++ (P₂ ++ P₃)) := by
    simpa [List.append_assoc] using hD
  have hP₂₃_ne : P₂ ++ P₃ ≠ [] := by simp [h₂]
  have hP₂₃_head : (P₂ ++ P₃).head hP₂₃_ne = P₂.head h₂ := List.head_append_of_ne_nil h₂
  have hseg1 : IsSegmentFixedValid P₁ :=
    isSegmentFixedValid_middle_of_nonFixed_cut hD1 h₁ hP₂₃_ne (hP₂₃_head ▸ hcut12)
  have hD2 : IsValidDoubledTour ((P₀ ++ P₁) ++ P₂ ++ P₃) := by
    simpa [List.append_assoc] using hD
  have hseg2 : IsSegmentFixedValid P₂ :=
    isSegmentFixedValid_middle_of_nonFixed_cut hD2 h₂ h₃ hcut23
  have hP₀₁₂_ne : P₀ ++ P₁ ++ P₂ ≠ [] := by simp [h₀]
  have hP₀₁₂_head : (P₀ ++ P₁ ++ P₂).head hP₀₁₂_ne = P₀.head h₀ := by
    have hR : ((P₀ ++ P₁) ++ P₂).head hP₀₁₂_ne = (P₀ ++ (P₁ ++ P₂)).head (by simp [h₀]) := by
      congr 1; exact List.append_assoc ..
    exact hR.trans (List.head_append_of_ne_nil h₀)
  have hseg3 : IsSegmentFixedValid P₃ :=
    isSegmentFixedValid_suffix_of_nonFixed_cut hD hP₀₁₂_ne h₃ (hP₀₁₂_head ▸ hcut30)
  have hsegNew : IsSegmentFixedValid (special4OptTour P₀ P₁ P₂ P₃) :=
    isSegmentFixedValid_append
      (isSegmentFixedValid_append (isSegmentFixedValid_append hseg0 hseg3) hseg2) hseg1
  have hmid : (P₃ ++ (P₂ ++ P₁)).Perm (P₁ ++ (P₂ ++ P₃)) :=
    (List.perm_append_comm (l₁ := P₃)).trans
      ((List.Perm.append_right P₃ List.perm_append_comm).trans
        (by rw [List.append_assoc]))
  have hperm : (special4OptTour P₀ P₁ P₂ P₃).Perm (P₀ ++ P₁ ++ P₂ ++ P₃) := by
    rw [special4OptTour_def, List.append_assoc, List.append_assoc, List.append_assoc,
      List.append_assoc]
    exact List.Perm.append_left P₀ hmid
  refine isValidDoubledTour_of_isSegmentFixedValid (by simp [special4OptTour_def, h₀])
    (hperm.nodup_iff.mpr hD.2.1) (by rw [hperm.length_eq, hD.2.2.1]) hsegNew

/-- Full 4-opt double-bridge objective gain when exchanging four edges. -/
def gain4Full {α : Type*} (w : α → α → ℝ) (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ : α) : ℝ :=
  (w t₁ t₂ + w t₃ t₄ + w t₅ t₆ + w t₇ t₈) - (w t₂ t₃ + w t₁ t₄ + w t₅ t₈ + w t₆ t₇)

theorem gain4Full_def {α : Type*} (w : α → α → ℝ) (t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ : α) :
    gain4Full w t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ =
      (w t₁ t₂ + w t₃ t₄ + w t₅ t₆ + w t₇ t₈) - (w t₂ t₃ + w t₁ t₄ + w t₅ t₈ + w t₆ t₇) := rfl

/-- Exact symmetric cyclic tour-length change for `special4OptTour P₀ P₁ P₂ P₃`. -/
theorem cyclicTourLength_special4OptTour {α : Type*} {w : α → α → ℝ}
    (hsym : ∀ x y, w x y = w y x)
    {P₀ P₁ P₂ P₃ : List α} (h₀ : P₀ ≠ []) (h₁ : P₁ ≠ []) (h₂ : P₂ ≠ []) (h₃ : P₃ ≠ []) :
    cyclicTourLength w (special4OptTour P₀ P₁ P₂ P₃) =
      cyclicTourLength w (P₀ ++ P₁ ++ P₂ ++ P₃) -
        gain4Full w (P₃.getLast h₃) (P₀.head h₀) (P₁.getLast h₁) (P₂.head h₂)
          (P₀.getLast h₀) (P₁.head h₁) (P₂.getLast h₂) (P₃.head h₃) := by
  have hP₀₁ : P₀ ++ P₁ ≠ [] := by simp [h₀]
  have hP₀₁₂ : P₀ ++ P₁ ++ P₂ ≠ [] := by simp [h₀]
  have hP₀₁₂₃ : P₀ ++ P₁ ++ P₂ ++ P₃ ≠ [] := by simp [h₀]
  have hP₀₃ : P₀ ++ P₃ ≠ [] := by simp [h₀]
  have hP₀₃₂ : P₀ ++ P₃ ++ P₂ ≠ [] := by simp [h₀]
  have hP₀₃₂₁ : P₀ ++ P₃ ++ P₂ ++ P₁ ≠ [] := by simp [h₀]
  rw [special4OptTour_def,
    cyclicTourLength_eq_pathEdgeLength_add_closing w hP₀₃₂₁,
    cyclicTourLength_eq_pathEdgeLength_add_closing w hP₀₁₂₃,
    pathEdgeLength_append w hP₀₃₂ h₁, pathEdgeLength_append w hP₀₃ h₂,
    pathEdgeLength_append w h₀ h₃,
    pathEdgeLength_append w hP₀₁₂ h₃, pathEdgeLength_append w hP₀₁ h₂,
    pathEdgeLength_append w h₀ h₁]
  have ha1 : (P₀ ++ P₃).getLast hP₀₃ = P₃.getLast h₃ := List.getLast_append_of_ne_nil hP₀₃ h₃
  have ha2 : (P₀ ++ P₃ ++ P₂).getLast hP₀₃₂ = P₂.getLast h₂ :=
    List.getLast_append_of_ne_nil hP₀₃₂ h₂
  have ha3 : (P₀ ++ P₃ ++ P₂ ++ P₁).getLast hP₀₃₂₁ = P₁.getLast h₁ :=
    List.getLast_append_of_ne_nil hP₀₃₂₁ h₁
  have hb1 : (P₀ ++ P₁).getLast hP₀₁ = P₁.getLast h₁ := List.getLast_append_of_ne_nil hP₀₁ h₁
  have hb2 : (P₀ ++ P₁ ++ P₂).getLast hP₀₁₂ = P₂.getLast h₂ :=
    List.getLast_append_of_ne_nil hP₀₁₂ h₂
  have hb3 : (P₀ ++ P₁ ++ P₂ ++ P₃).getLast hP₀₁₂₃ = P₃.getLast h₃ :=
    List.getLast_append_of_ne_nil hP₀₁₂₃ h₃
  have hc1 : (P₀ ++ P₃ ++ P₂ ++ P₁).head hP₀₃₂₁ = P₀.head h₀ := by
    have hR : (((P₀ ++ P₃) ++ P₂) ++ P₁).head hP₀₃₂₁ =
        (P₀ ++ (P₃ ++ P₂ ++ P₁)).head (by simp [h₀]) := by
      congr 1; simp [List.append_assoc]
    exact hR.trans (List.head_append_of_ne_nil h₀)
  have hc2 : (P₀ ++ P₁ ++ P₂ ++ P₃).head hP₀₁₂₃ = P₀.head h₀ := by
    have hR : (((P₀ ++ P₁) ++ P₂) ++ P₃).head hP₀₁₂₃ =
        (P₀ ++ (P₁ ++ P₂ ++ P₃)).head (by simp [h₀]) := by
      congr 1; simp [List.append_assoc]
    exact hR.trans (List.head_append_of_ne_nil h₀)
  rw [ha1, ha2, ha3, hb1, hb2, hb3, hc1, hc2, gain4Full_def]
  rw [hsym (P₁.getLast h₁) (P₀.head h₀), hsym (P₂.getLast h₂) (P₁.head h₁)]
  ring

theorem doubledTourLength_special4OptTour {V : Type*} (cost : V → V → ℝ) (M : ℝ)
    {P₀ P₁ P₂ P₃ : List (DoubledNode V)}
    (h₀ : P₀ ≠ []) (h₁ : P₁ ≠ []) (h₂ : P₂ ≠ []) (h₃ : P₃ ≠ []) :
    doubledTourLength cost M (special4OptTour P₀ P₁ P₂ P₃) =
      doubledTourLength cost M (P₀ ++ P₁ ++ P₂ ++ P₃) -
        gain4Full (doubledEdgeCost cost M) (P₃.getLast h₃) (P₀.head h₀) (P₁.getLast h₁)
          (P₂.head h₂) (P₀.getLast h₀) (P₁.head h₁) (P₂.getLast h₂) (P₃.head h₃) :=
  cyclicTourLength_special4OptTour (doubledEdgeCost_symm cost M) h₀ h₁ h₂ h₃

end KOptMoves

/-! ### §3.5 & §3.6 Iterated Local Search, IPT, and Multi-Run Combined Objective -/

section IteratedAndMultiRun

/-- Default number of trials (`8n`) per iterated local search run. -/
def iteratedLocalSearchTrials (n : ℕ) : ℕ := 8 * n

@[simp, grind =]
theorem iteratedLocalSearchTrials_def (n : ℕ) : iteratedLocalSearchTrials n = 8 * n := rfl

/-- Default random-walk length (`50` steps) in the Rohe long-edge kick rule. -/
def roheWalkSteps : ℕ := 50

@[simp, grind =]
theorem roheWalkSteps_eq : roheWalkSteps = 50 := rfl

/-- Rohe long-edge excess score `length(v, next(v)) - length(v, near(v))`. -/
def roheExcess {V : Type*} (cost : V → V → ℝ) (next near : V → V) (v : V) : ℝ :=
  cost v (next v) - cost v (near v)

theorem roheExcess_def {V : Type*} (cost : V → V → ℝ) (next near : V → V) (v : V) :
    roheExcess cost next near v = cost v (next v) - cost v (near v) := rfl

theorem roheExcess_nonneg {V : Type*} (cost : V → V → ℝ) {next near : V → V} {v : V}
    (hne : next v ≠ v) (hnear : ∀ u, u ≠ v → cost v (near v) ≤ cost v u) :
    0 ≤ roheExcess cost next near v :=
  sub_nonneg.mpr (hnear (next v) hne)

theorem roheExcess_pos_of_lt {V : Type*} (cost : V → V → ℝ) {next near : V → V} {v : V}
    (hlt : cost v (near v) < cost v (next v)) : 0 < roheExcess cost next near v :=
  sub_pos.mpr hlt

/-- Iterative Partial Transcription (IPT) segment replacement: replaces the middle segment of a
decomposed tour `pre ++ seg ++ suf` by a candidate segment `segStar` from the reference tour. -/
def iptReplace {α : Type*} (pre segStar suf : List α) : List α :=
  pre ++ segStar ++ suf

theorem iptReplace_def {α : Type*} (pre segStar suf : List α) :
    iptReplace pre segStar suf = pre ++ segStar ++ suf := rfl

/-- Replacing `seg` by a permutation-equivalent segment `segStar` produces a permutation of the
original tour `pre ++ seg ++ suf`. -/
theorem iptReplace_perm {α : Type*} {pre segStar seg suf : List α}
    (hperm : segStar.Perm seg) :
    (iptReplace pre segStar suf).Perm (pre ++ seg ++ suf) :=
  List.Perm.append_right suf (List.Perm.append_left pre hperm)

/-- `iptReplace` preserves duplicate-freeness whenever `segStar` is a permutation of `seg`. -/
theorem nodup_iptReplace_iff {α : Type*} {pre segStar seg suf : List α}
    (hperm : segStar.Perm seg) :
    (iptReplace pre segStar suf).Nodup ↔ (pre ++ seg ++ suf).Nodup :=
  (iptReplace_perm hperm).nodup_iff

/-- `iptReplace` preserves tour length (cardinality) whenever `segStar` is a permutation of
`seg`. -/
theorem length_iptReplace {α : Type*} (pre : List α) {segStar seg : List α} (suf : List α)
    (hperm : segStar.Perm seg) :
    (iptReplace pre segStar suf).length = (pre ++ seg ++ suf).length :=
  (iptReplace_perm hperm).length_eq

private lemma getElem_three_mid {α : Type*} (A B C : List α) {m : ℕ} (hm : m < B.length) :
    (A ++ B ++ C)[A.length + m]'(by simp; omega) = B[m]'hm := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (Nat.le_add_right _ _)]
  congr 1; omega

private lemma ipt_boundary_getElem_eq {α : Type*} {pre segStar seg suf : List α}
    (hlen : segStar.length = seg.length) (hsegStar : segStar ≠ []) (hseg : seg ≠ [])
    (hhead : segStar.head hsegStar = seg.head hseg)
    (hlast : segStar.getLast hsegStar = seg.getLast hseg)
    {j : ℕ} (hj' : j < (pre ++ segStar ++ suf).length) (hj : j < (pre ++ seg ++ suf).length)
    (hbnd : j ≤ pre.length ∨ pre.length + segStar.length - 1 ≤ j) :
    (pre ++ segStar ++ suf)[j]'hj' = (pre ++ seg ++ suf)[j]'hj := by
  have hj'_len : j < pre.length + (segStar.length + suf.length) := by simpa using hj'
  have hj_len : j < pre.length + (seg.length + suf.length) := by simpa using hj
  have h0' : 0 < segStar.length := List.length_pos_of_ne_nil hsegStar
  have h0 : 0 < seg.length := List.length_pos_of_ne_nil hseg
  by_cases hlt : j < pre.length
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt,
      List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
  · by_cases heq_pre : j = pre.length
    · subst heq_pre
      have hhd : segStar[0]'h0' = seg[0]'h0 := by simpa [List.head_eq_getElem_zero] using hhead
      simpa only [add_zero] using (getElem_three_mid pre segStar suf h0').trans
        (hhd.trans (getElem_three_mid pre seg suf h0).symm)
    · by_cases hge_suf : pre.length + segStar.length ≤ j
      · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        congr 1; simp [hlen]
      · have hj_last : j = pre.length + (segStar.length - 1) := by omega
        subst hj_last
        have hm' : segStar.length - 1 < segStar.length := by omega
        have hm : segStar.length - 1 < seg.length := by omega
        have hlst : segStar[segStar.length - 1]'hm' = seg[segStar.length - 1]'hm := by
          have h1 : seg[segStar.length - 1]'hm = seg[seg.length - 1]'(by omega) := by
            congr 1; omega
          exact (List.getLast_eq_getElem hsegStar).symm.trans
            (hlast.trans ((List.getLast_eq_getElem hseg).trans h1.symm))
        exact (getElem_three_mid pre segStar suf hm').trans
          (hlst.trans (getElem_three_mid pre seg suf hm).symm)

/-- Common-endpoint Iterative Partial Transcription preserves `IsValidDoubledTour`: replacing a
nonempty segment `seg` of a valid doubled tour `pre ++ seg ++ suf` by a permutation-equivalent
segment `segStar` of a valid doubled tour `preStar ++ segStar ++ sufStar` with matching first and
last nodes yields a valid doubled tour. -/
theorem isValidDoubledTour_iptReplace {V : Type*} [Fintype V]
    {pre seg suf preStar segStar sufStar : List (DoubledNode V)}
    (hD : IsValidDoubledTour (pre ++ seg ++ suf))
    (hDStar : IsValidDoubledTour (preStar ++ segStar ++ sufStar))
    (hperm : segStar.Perm seg) (hsegStar : segStar ≠ []) (hseg : seg ≠ [])
    (hhead : segStar.head hsegStar = seg.head hseg)
    (hlast : segStar.getLast hsegStar = seg.getLast hseg) :
    IsValidDoubledTour (iptReplace pre segStar suf) := by
  have hperm_all : (iptReplace pre segStar suf).Perm (pre ++ seg ++ suf) := iptReplace_perm hperm
  have hlen_seg : segStar.length = seg.length := hperm.length_eq
  rw [iptReplace_def] at hperm_all ⊢
  have hlen_eq : (pre ++ segStar ++ suf).length = (pre ++ seg ++ suf).length :=
    hperm_all.length_eq
  refine ⟨by simp [hsegStar], hperm_all.nodup_iff.mpr hD.2.1,
    hlen_eq.trans hD.2.2.1, fun k hk i hki ↦ ?_⟩
  by_cases hint : pre.length ≤ k ∧ k + 1 < pre.length + segStar.length
  · let m := k - pre.length
    have hm : m < segStar.length := by omega
    have hm1 : m + 1 < segStar.length := by omega
    have hseg_m : segStar[m]'hm = Sum.inl i := by
      have hidx : (pre ++ segStar ++ suf)[pre.length + m]'(by simp; omega) =
          (pre ++ segStar ++ suf)[k]'hk := by congr 1; omega
      exact (getElem_three_mid pre segStar suf hm).symm.trans (hidx.trans hki)
    have hkStar : preStar.length + m < (preStar ++ segStar ++ sufStar).length := by simp; omega
    have hsuccStar := hDStar.2.2.2 (preStar.length + m) hkStar i
      ((getElem_three_mid preStar segStar sufStar hm).trans hseg_m)
    have hkStar1 : preStar.length + m + 1 < (preStar ++ segStar ++ sufStar).length := by
      simp; omega
    have hStarNext :
        (preStar ++ segStar ++ sufStar)[
          (preStar.length + m + 1) % (preStar ++ segStar ++ sufStar).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt hkStar)) = segStar[m + 1]'hm1 := by
      refine Eq.trans ?_ (getElem_three_mid preStar segStar sufStar hm1)
      congr 1; rw [Nat.mod_eq_of_lt hkStar1]; omega
    have hk1_lt : k + 1 < (pre ++ segStar ++ suf).length := by simp; omega
    have hD'Next :
        (pre ++ segStar ++ suf)[(k + 1) % (pre ++ segStar ++ suf).length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) =
        (pre ++ segStar ++ suf)[pre.length + (m + 1)]'(by simp; omega) := by
      congr 1; rw [Nat.mod_eq_of_lt hk1_lt]; omega
    exact hD'Next.trans ((getElem_three_mid pre segStar suf hm1).trans
      (hStarNext.symm.trans hsuccStar))
  · have hkD : k < (pre ++ seg ++ suf).length := hlen_eq ▸ hk
    have hDk : (pre ++ seg ++ suf)[k]'hkD = Sum.inl i :=
      (ipt_boundary_getElem_eq hlen_seg hsegStar hseg hhead hlast hk hkD (by omega)).symm.trans hki
    have hsucc := hD.2.2.2 k hkD i hDk
    let j := (k + 1) % (pre ++ segStar ++ suf).length
    have hj' : j < (pre ++ segStar ++ suf).length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk)
    have hj : j < (pre ++ seg ++ suf).length := hlen_eq ▸ hj'
    have hj_bnd : j ≤ pre.length ∨ pre.length + segStar.length - 1 ≤ j := by
      have h0' : 0 < segStar.length := List.length_pos_of_ne_nil hsegStar
      have hk_len : k < pre.length + (segStar.length + suf.length) := by simpa using hk
      by_cases hk_lt : k < pre.length
      · left; dsimp [j]; rw [Nat.mod_eq_of_lt (by simp; omega)]; omega
      · by_cases hwrap : k + 1 = (pre ++ segStar ++ suf).length
        · left; dsimp [j]; rw [hwrap, Nat.mod_self]; exact Nat.zero_le _
        · right; dsimp [j]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hbnd := ipt_boundary_getElem_eq hlen_seg hsegStar hseg hhead hlast hj' hj hj_bnd
    refine hbnd.trans (Eq.trans ?_ hsucc)
    congr 1; simp [j, hlen_seg]

/-- `iptReplace pre segStar suf` also preserves `IsValidDoubledTour` whenever `pre ++ seg ++ suf`
is cut at non-fixed boundary edges and `segStar` is extracted from a valid doubled tour at a
non-fixed trailing cut. -/
theorem isValidDoubledTour_iptReplace_of_nonFixed_cuts {V : Type*} [Fintype V]
    {pre seg suf preStar segStar sufStar : List (DoubledNode V)}
    (hD : IsValidDoubledTour (pre ++ seg ++ suf))
    (hDStar : IsValidDoubledTour (preStar ++ segStar ++ sufStar))
    (hperm : segStar.Perm seg)
    (hpre : pre ≠ []) (hseg : seg ≠ []) (hsuf : suf ≠ [])
    (hsegStar : segStar ≠ []) (hsufStar : sufStar ≠ [])
    (hcut_pre : ¬ isFixedDoubledEdge (pre.getLast hpre) (seg.head hseg))
    (hcut_suf : ¬ isFixedDoubledEdge (suf.getLast hsuf) (pre.head hpre))
    (hcut_star : ¬ isFixedDoubledEdge (segStar.getLast hsegStar) (sufStar.head hsufStar)) :
    IsValidDoubledTour (iptReplace pre segStar suf) := by
  have hD0 : IsValidDoubledTour (pre ++ (seg ++ suf)) := by simpa [List.append_assoc] using hD
  have hseg_suf_ne : seg ++ suf ≠ [] := by simp [hseg]
  have hseg_suf_head : (seg ++ suf).head hseg_suf_ne = seg.head hseg :=
    List.head_append_of_ne_nil hseg
  have hseg_pre : IsSegmentFixedValid pre :=
    isSegmentFixedValid_prefix_of_nonFixed_cut hD0 hpre hseg_suf_ne (hseg_suf_head ▸ hcut_pre)
  have hseg_star : IsSegmentFixedValid segStar :=
    isSegmentFixedValid_middle_of_nonFixed_cut hDStar hsegStar hsufStar hcut_star
  have hpre_seg_ne : pre ++ seg ≠ [] := by simp [hpre]
  have hpre_seg_head : (pre ++ seg).head hpre_seg_ne = pre.head hpre :=
    List.head_append_of_ne_nil hpre
  have hseg_suf : IsSegmentFixedValid suf :=
    isSegmentFixedValid_suffix_of_nonFixed_cut hD hpre_seg_ne hsuf (hpre_seg_head ▸ hcut_suf)
  have hsegNew : IsSegmentFixedValid (iptReplace pre segStar suf) :=
    isSegmentFixedValid_append (isSegmentFixedValid_append hseg_pre hseg_star) hseg_suf
  have hperm_all : (iptReplace pre segStar suf).Perm (pre ++ seg ++ suf) := iptReplace_perm hperm
  exact isValidDoubledTour_of_isSegmentFixedValid (by simp [iptReplace_def, hpre])
    (hperm_all.nodup_iff.mpr hD.2.1) (by rw [hperm_all.length_eq, hD.2.2.1]) hsegNew

/-- Exact open-path travel-length change under Iterative Partial Transcription when replacing `seg`
by a common-endpoint segment `segStar`. -/
theorem pathEdgeLength_iptReplace {α : Type*} (w : α → α → ℝ) (pre : List α)
    {segStar seg : List α} (suf : List α) (hsegStar : segStar ≠ []) (hseg : seg ≠ [])
    (hhead : segStar.head hsegStar = seg.head hseg)
    (hlast : segStar.getLast hsegStar = seg.getLast hseg) :
    pathEdgeLength w (iptReplace pre segStar suf) =
      pathEdgeLength w (pre ++ seg ++ suf) -
        (pathEdgeLength w seg - pathEdgeLength w segStar) := by
  rw [iptReplace_def]
  by_cases hpre : pre = []
  · subst hpre
    by_cases hsuf : suf = []
    · subst hsuf; simp only [List.nil_append, List.append_nil]; ring
    · simp only [List.nil_append]
      rw [pathEdgeLength_append w hsegStar hsuf, pathEdgeLength_append w hseg hsuf, hlast]; ring
  · by_cases hsuf : suf = []
    · subst hsuf; simp only [List.append_nil]
      rw [pathEdgeLength_append w hpre hsegStar, pathEdgeLength_append w hpre hseg, hhead]; ring
    · have hps' : pre ++ segStar ≠ [] := by simp [hpre]
      have hps : pre ++ seg ≠ [] := by simp [hpre]
      rw [pathEdgeLength_append w hps' hsuf, pathEdgeLength_append w hpre hsegStar,
        pathEdgeLength_append w hps hsuf, pathEdgeLength_append w hpre hseg,
        List.getLast_append_of_ne_nil hps' hsegStar,
        List.getLast_append_of_ne_nil hps hseg, hhead, hlast]
      ring

/-- Exact cyclic tour-length change under Iterative Partial Transcription when replacing `seg` by a
common-endpoint segment `segStar`. -/
theorem cyclicTourLength_iptReplace {α : Type*} (w : α → α → ℝ) (pre : List α)
    {segStar seg : List α} (suf : List α) (hsegStar : segStar ≠ []) (hseg : seg ≠ [])
    (hhead : segStar.head hsegStar = seg.head hseg)
    (hlast : segStar.getLast hsegStar = seg.getLast hseg) :
    cyclicTourLength w (iptReplace pre segStar suf) =
      cyclicTourLength w (pre ++ seg ++ suf) -
        (pathEdgeLength w seg - pathEdgeLength w segStar) := by
  have hT' : iptReplace pre segStar suf ≠ [] := by simp [iptReplace_def, hsegStar]
  have hT : pre ++ seg ++ suf ≠ [] := by simp [hseg]
  have hhd_eq : (iptReplace pre segStar suf).head hT' = (pre ++ seg ++ suf).head hT := by
    by_cases hpre : pre = []
    · subst hpre
      have hL : ([] ++ segStar ++ suf).head (by simp [hsegStar]) = segStar.head hsegStar :=
        List.head_append_of_ne_nil hsegStar
      have hR : ([] ++ seg ++ suf).head (by simp [hseg]) = seg.head hseg :=
        List.head_append_of_ne_nil hseg
      simpa [iptReplace_def] using hL.trans (hhead.trans hR.symm)
    · have hps' : pre ++ segStar ≠ [] := by simp [hpre]
      have hps : pre ++ seg ≠ [] := by simp [hpre]
      exact ((List.head_append_of_ne_nil hps').trans (List.head_append_of_ne_nil hpre)).trans
        ((List.head_append_of_ne_nil hps).trans (List.head_append_of_ne_nil hpre)).symm
  have hlst_eq : (iptReplace pre segStar suf).getLast hT' = (pre ++ seg ++ suf).getLast hT := by
    by_cases hsuf : suf = []
    · subst hsuf
      have hps' : pre ++ segStar ≠ [] := by simp [hsegStar]
      have hps : pre ++ seg ≠ [] := by simp [hseg]
      have hL := List.getLast_append_of_ne_nil hps' hsegStar
      have hR := List.getLast_append_of_ne_nil hps hseg
      simpa [iptReplace_def] using hL.trans (hlast.trans hR.symm)
    · exact (List.getLast_append_of_ne_nil hT' hsuf).trans
        (List.getLast_append_of_ne_nil hT hsuf).symm
  rw [cyclicTourLength_eq_pathEdgeLength_add_closing w hT',
    cyclicTourLength_eq_pathEdgeLength_add_closing w hT,
    hhd_eq, hlst_eq, pathEdgeLength_iptReplace w pre suf hsegStar hseg hhead hlast]
  ring

/-- Replacing `seg` by a common-endpoint segment `segStar` strictly decreases cyclic tour length if
and only if `segStar` has strictly smaller open-path length than `seg`. -/
theorem cyclicTourLength_iptReplace_lt_iff {α : Type*} (w : α → α → ℝ) (pre : List α)
    {segStar seg : List α} (suf : List α) (hsegStar : segStar ≠ []) (hseg : seg ≠ [])
    (hhead : segStar.head hsegStar = seg.head hseg)
    (hlast : segStar.getLast hsegStar = seg.getLast hseg) :
    cyclicTourLength w (iptReplace pre segStar suf) <
        cyclicTourLength w (pre ++ seg ++ suf) ↔
      pathEdgeLength w segStar < pathEdgeLength w seg := by
  rw [cyclicTourLength_iptReplace w pre suf hsegStar hseg hhead hlast]
  constructor <;> intro h <;> linarith

/-- Exact ATSP tour-length change under common-endpoint Iterative Partial Transcription. -/
theorem atspTourLength_iptReplace {V : Type*} (cost : V → V → ℝ) (pre : List V)
    {segStar seg : List V} (suf : List V) (hsegStar : segStar ≠ []) (hseg : seg ≠ [])
    (hhead : segStar.head hsegStar = seg.head hseg)
    (hlast : segStar.getLast hsegStar = seg.getLast hseg) :
    atspTourLength cost (iptReplace pre segStar suf) =
      atspTourLength cost (pre ++ seg ++ suf) -
        (pathEdgeLength cost seg - pathEdgeLength cost segStar) :=
  cyclicTourLength_iptReplace cost pre suf hsegStar hseg hhead hlast

/-- Exact doubled-node TSP tour-length change under common-endpoint Iterative Partial
Transcription. -/
theorem doubledTourLength_iptReplace {V : Type*} (cost : V → V → ℝ) (M : ℝ)
    (pre : List (DoubledNode V)) {segStar seg : List (DoubledNode V)}
    (suf : List (DoubledNode V)) (hsegStar : segStar ≠ []) (hseg : seg ≠ [])
    (hhead : segStar.head hsegStar = seg.head hseg)
    (hlast : segStar.getLast hsegStar = seg.getLast hseg) :
    doubledTourLength cost M (iptReplace pre segStar suf) =
      doubledTourLength cost M (pre ++ seg ++ suf) -
        (pathEdgeLength (doubledEdgeCost cost M) seg -
          pathEdgeLength (doubledEdgeCost cost M) segStar) :=
  cyclicTourLength_iptReplace (doubledEdgeCost cost M) pre suf hsegStar hseg hhead hlast

/-- Common-endpoint Iterative Partial Transcription on `DoubledNode V` strictly decreases
`doubledTourLength` if and only if `segStar` has strictly smaller open-path length than `seg`. -/
theorem doubledTourLength_iptReplace_lt_iff {V : Type*} (cost : V → V → ℝ) (M : ℝ)
    (pre : List (DoubledNode V)) {segStar seg : List (DoubledNode V)}
    (suf : List (DoubledNode V)) (hsegStar : segStar ≠ []) (hseg : seg ≠ [])
    (hhead : segStar.head hsegStar = seg.head hseg)
    (hlast : segStar.getLast hsegStar = seg.getLast hseg) :
    doubledTourLength cost M (iptReplace pre segStar suf) <
        doubledTourLength cost M (pre ++ seg ++ suf) ↔
      pathEdgeLength (doubledEdgeCost cost M) segStar <
        pathEdgeLength (doubledEdgeCost cost M) seg :=
  cyclicTourLength_iptReplace_lt_iff (doubledEdgeCost cost M) pre suf hsegStar hseg hhead hlast

/-- Iterated local search trial best-tour update: replaces the incumbent best tour `bestTour` by
the trial tour `trialTour` (possibly refined by Iterative Partial Transcription) if `trialTour`
improves `bestTour` under `Improves len pen`, and retains `bestTour` otherwise. -/
noncomputable def ilsTrialUpdate {X : Type*} (len pen : X → ℝ) (bestTour trialTour : X) : X := by
  classical exact if Improves len pen trialTour bestTour then trialTour else bestTour

theorem ilsTrialUpdate_def {X : Type*} (len pen : X → ℝ) (bestTour trialTour : X) :
    ilsTrialUpdate len pen bestTour trialTour =
      (by classical exact if Improves len pen trialTour bestTour then trialTour else bestTour) :=
  rfl

@[grind =]
theorem ilsTrialUpdate_of_improves {X : Type*} {len pen : X → ℝ} {bestTour trialTour : X}
    (h : Improves len pen trialTour bestTour) :
    ilsTrialUpdate len pen bestTour trialTour = trialTour := by
  classical rw [ilsTrialUpdate_def]; split_ifs; rfl

@[grind =]
theorem ilsTrialUpdate_of_not_improves {X : Type*} {len pen : X → ℝ} {bestTour trialTour : X}
    (h : ¬ Improves len pen trialTour bestTour) :
    ilsTrialUpdate len pen bestTour trialTour = bestTour := by
  classical rw [ilsTrialUpdate_def]; split_ifs; rfl

theorem ilsTrialUpdate_eq_or {X : Type*} (len pen : X → ℝ) (bestTour trialTour : X) :
    ilsTrialUpdate len pen bestTour trialTour = trialTour ∨
      ilsTrialUpdate len pen bestTour trialTour = bestTour := by
  classical rw [ilsTrialUpdate_def]; split_ifs <;> simp

/-- `ilsTrialUpdate` preserves any tour validity predicate `P` satisfied by both `bestTour` and
`trialTour`. -/
theorem ilsTrialUpdate_preserves {X : Type*} {P : X → Prop} (len pen : X → ℝ)
    {bestTour trialTour : X} (hbest : P bestTour) (htrial : P trialTour) :
    P (ilsTrialUpdate len pen bestTour trialTour) := by
  rcases ilsTrialUpdate_eq_or len pen bestTour trialTour with h | h <;> simp [h, hbest, htrial]

/-- Under an exact penalty `pen` for `Feas`, `ilsTrialUpdate` preserves feasibility of `bestTour`
for every candidate `trialTour`. -/
theorem ilsTrialUpdate_preserves_feasibility {X : Type*} {Feas : X → Prop} {len pen : X → ℝ}
    (hexact : IsExactPenaltyFor Feas pen) {bestTour : X} (hFeas : Feas bestTour) (trialTour : X) :
    Feas (ilsTrialUpdate len pen bestTour trialTour) := by
  classical rw [ilsTrialUpdate_def]; split_ifs with h
  · exact h.preserves_feasibility hexact hFeas
  · exact hFeas

/-- `ilsTrialUpdate` never increases the constraint penalty `pen`. -/
theorem pen_ilsTrialUpdate_le {X : Type*} (len pen : X → ℝ) (bestTour trialTour : X) :
    pen (ilsTrialUpdate len pen bestTour trialTour) ≤ pen bestTour := by
  classical rw [ilsTrialUpdate_def]; split_ifs with h; exacts [h.pen_le, le_rfl]

/-- `ilsTrialUpdate` never increases the tour travel length `len`. -/
theorem len_ilsTrialUpdate_le {X : Type*} (len pen : X → ℝ) (bestTour trialTour : X) :
    len (ilsTrialUpdate len pen bestTour trialTour) ≤ len bestTour := by
  classical rw [ilsTrialUpdate_def]; split_ifs with h; exacts [le_of_lt h.len_lt, le_rfl]

/-- Whenever `trialTour` improves `bestTour`, `ilsTrialUpdate` strictly decreases `len`. -/
theorem len_ilsTrialUpdate_lt_of_improves {X : Type*} {len pen : X → ℝ} {bestTour trialTour : X}
    (h : Improves len pen trialTour bestTour) :
    len (ilsTrialUpdate len pen bestTour trialTour) < len bestTour := by
  rw [ilsTrialUpdate_of_improves h]; exact h.len_lt

/-- The updated incumbent improves the prior incumbent if and only if `trialTour` improves
`bestTour`. -/
@[grind =]
theorem improves_ilsTrialUpdate_iff {X : Type*} (len pen : X → ℝ) (bestTour trialTour : X) :
    Improves len pen (ilsTrialUpdate len pen bestTour trialTour) bestTour ↔
      Improves len pen trialTour bestTour := by
  classical rw [ilsTrialUpdate_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ h⟩
  · exact ⟨fun hc ↦ (not_improves_self len pen bestTour hc).elim, fun hc ↦ (h hc).elim⟩

/-- Default multi-run penalty multiplier (`1500`) used in the Amazon routing tests. -/
def defaultPenaltyMultiplier : ℝ := 1500

@[simp, grind =]
theorem defaultPenaltyMultiplier_eq : defaultPenaltyMultiplier = 1500 := rfl

/-- Multi-run evaluation function `v(T) = PenaltyMultiplier * pen(T) + len(T)`. -/
def multiRunValue {X : Type*} (mult : ℝ) (len pen : X → ℝ) (T : X) : ℝ :=
  mult * pen T + len T

theorem multiRunValue_def {X : Type*} (mult : ℝ) (len pen : X → ℝ) (T : X) :
    multiRunValue mult len pen T = mult * pen T + len T := rfl

@[simp, grind =]
theorem multiRunValue_eq_len_of_pen_zero {X : Type*} (mult : ℝ) {len pen : X → ℝ} {T : X}
    (h0 : pen T = 0) : multiRunValue mult len pen T = len T := by
  simp [multiRunValue_def, h0]

theorem multiRunValue_lt_of_improves {X : Type*} {mult : ℝ} (hmult : 0 ≤ mult)
    {len pen : X → ℝ} {T' T : X} (h : Improves len pen T' T) :
    multiRunValue mult len pen T' < multiRunValue mult len pen T := by
  rw [multiRunValue_def, multiRunValue_def]
  have hmul : mult * pen T' ≤ mult * pen T := mul_le_mul_of_nonneg_left h.pen_le hmult
  linarith [h.len_lt]

theorem multiRunValue_ilsTrialUpdate_le {X : Type*} {mult : ℝ} (hmult : 0 ≤ mult)
    (len pen : X → ℝ) (bestTour trialTour : X) :
    multiRunValue mult len pen (ilsTrialUpdate len pen bestTour trialTour) ≤
      multiRunValue mult len pen bestTour := by
  classical rw [ilsTrialUpdate_def]; split_ifs with h
  · exact le_of_lt (multiRunValue_lt_of_improves hmult h)
  · exact le_rfl

theorem multiRunValue_feasible_of_le_threshold {X : Type*} {len pen : X → ℝ}
    {L_min pen_min mult : ℝ} {T₀ T : X}
    (hL : ∀ x, L_min ≤ len x)
    (hpen_pos : 0 < pen_min)
    (hpen_gap : ∀ x, pen x = 0 ∨ pen_min ≤ pen x)
    (hT₀ : pen T₀ = 0)
    (hmult : (len T₀ - L_min) / pen_min < mult)
    (hle : multiRunValue mult len pen T ≤ multiRunValue mult len pen T₀) :
    pen T = 0 := by
  rcases hpen_gap T with h0 | hgap
  · exact h0
  · exfalso
    have hL₀ : L_min ≤ len T₀ := hL T₀
    have hmult_pos : 0 < mult := by
      have hnn : 0 ≤ (len T₀ - L_min) / pen_min := div_nonneg (sub_nonneg.mpr hL₀) hpen_pos.le
      exact lt_of_le_of_lt hnn hmult
    have hmul_gap : len T₀ - L_min < mult * pen_min := (div_lt_iff₀ hpen_pos).mp hmult
    have hmul_T : mult * pen_min ≤ mult * pen T := mul_le_mul_of_nonneg_left hgap hmult_pos.le
    have hval₀ : multiRunValue mult len pen T₀ = len T₀ := multiRunValue_eq_len_of_pen_zero mult hT₀
    have hLT : L_min ≤ len T := hL T
    rw [hval₀, multiRunValue_def] at hle
    linarith

end IteratedAndMultiRun

/-! ### Concrete Non-Vacuity Witnesses on a 6-Stop ATSP Instance -/

section Witnesses

/-- Asymmetric 6-stop benchmark travel-time matrix for 3-opt and 4-opt witnesses. -/
def witnessCost6 (i j : Fin 6) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 4) ∨ (i = 5 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨
      (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 3) ∨ (i = 4 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
  else if i = 3 ∧ j = 4 then 5
  else if i = j then 0
  else 10

@[simp]
private lemma witnessCost6_apply (i j : Fin 6) :
    witnessCost6 i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 4) ∨ (i = 5 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨
          (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 3) ∨ (i = 4 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
      else if i = 3 ∧ j = 4 then 5
      else if i = j then 0
      else 10 := rfl

theorem witnessCost6_asymmetric : witnessCost6 0 1 ≠ witnessCost6 1 0 := by
  norm_num [witnessCost6_apply]

/-- Initial 6-stop ATSP tour `[0, 1, 2, 3, 4, 5]`. -/
def witnessATSP6 : List (Fin 6) := [0, 1, 2, 3, 4, 5]

/-- Feasibility predicate requiring stop `0` to precede stop `1` in the doubled tour. -/
def witnessFeas6 (D : List (DoubledNode (Fin 6))) : Prop :=
  tourRank D (Sum.inr 0) < tourRank D (Sum.inr 1)

theorem exists_improving_special3Opt_doubled_fin6 :
    ∃ (P₀ P₁ P₂ : List (DoubledNode (Fin 6)))
      (h₀ : P₀ ≠ []) (h₁ : P₁ ≠ []) (h₂ : P₂ ≠ []),
      P₀ ++ P₁ ++ P₂ = liftATSPTour witnessATSP6 ∧
      IsValidDoubledTour (P₀ ++ P₁ ++ P₂) ∧
      IsValidDoubledTour (special3OptTour P₀ P₁ P₂) ∧
      projectDoubledTour (special3OptTour P₀ P₁ P₂) = [0, 1, 4, 5, 2, 3] ∧
      0 < gain3Step1 (doubledEdgeCost witnessCost6 100)
        (P₂.getLast h₂) (P₀.head h₀) (P₁.getLast h₁) ∧
      0 < gain3Step2 (doubledEdgeCost witnessCost6 100)
        (P₂.getLast h₂) (P₀.head h₀) (P₁.getLast h₁) (P₂.head h₂) (P₀.getLast h₀) ∧
      Improves (doubledTourLength witnessCost6 100) (unitViolationPenalty witnessFeas6)
        (special3OptTour P₀ P₁ P₂) (P₀ ++ P₁ ++ P₂) ∧
      multiRunValue defaultPenaltyMultiplier (doubledTourLength witnessCost6 100)
        (unitViolationPenalty witnessFeas6) (special3OptTour P₀ P₁ P₂) <
      multiRunValue defaultPenaltyMultiplier (doubledTourLength witnessCost6 100)
        (unitViolationPenalty witnessFeas6) (P₀ ++ P₁ ++ P₂) := by
  let P₀ : List (DoubledNode (Fin 6)) := liftATSPTour [0, 1]
  let P₁ : List (DoubledNode (Fin 6)) := liftATSPTour [2, 3]
  let P₂ : List (DoubledNode (Fin 6)) := liftATSPTour [4, 5]
  have h₀ : P₀ ≠ [] := by simp [P₀]
  have h₁ : P₁ ≠ [] := by simp [P₁]
  have h₂ : P₂ ≠ [] := by simp [P₂]
  have hcat : P₀ ++ P₁ ++ P₂ = liftATSPTour witnessATSP6 := by
    simp [P₀, P₁, P₂, witnessATSP6]
  have hval₀ : IsValidDoubledTour (P₀ ++ P₁ ++ P₂) := by
    rw [hcat]
    exact isValidDoubledTour_liftATSPTour (by decide) (by decide) (by decide)
  have hspec_eq : special3OptTour P₀ P₁ P₂ = liftATSPTour [0, 1, 4, 5, 2, 3] := by
    simp [special3OptTour_def, P₀, P₁, P₂]
  have hval_new : IsValidDoubledTour (special3OptTour P₀ P₁ P₂) := by
    rw [hspec_eq]
    exact isValidDoubledTour_liftATSPTour (by decide) (by decide) (by decide)
  have hproj : projectDoubledTour (special3OptTour P₀ P₁ P₂) = [0, 1, 4, 5, 2, 3] := by
    rw [hspec_eq, projectDoubledTour_liftATSPTour]
  have hlen_old : doubledTourLength witnessCost6 100 (P₀ ++ P₁ ++ P₂) = 46 := by
    rw [hcat, doubledTourLength_liftATSPTour witnessCost6 100 (by decide) (by decide)]
    simp [atspTourLength_def, cyclicTourLength_def, Finset.sum_range_succ, witnessATSP6,
      witnessCost6_apply]
    norm_num
  have hlen_new : doubledTourLength witnessCost6 100 (special3OptTour P₀ P₁ P₂) = 24 := by
    rw [hspec_eq, doubledTourLength_liftATSPTour witnessCost6 100 (by decide) (by decide)]
    simp [atspTourLength_def, cyclicTourLength_def, Finset.sum_range_succ, witnessCost6_apply]
    norm_num
  have hfeas_old : witnessFeas6 (P₀ ++ P₁ ++ P₂) := by
    rw [hcat]; simp [witnessFeas6, tourRank_def, witnessATSP6, liftATSPTour_def]
  have hfeas_new : witnessFeas6 (special3OptTour P₀ P₁ P₂) := by
    rw [hspec_eq]; simp [witnessFeas6, tourRank_def, liftATSPTour_def]
  have himp : Improves (doubledTourLength witnessCost6 100) (unitViolationPenalty witnessFeas6)
      (special3OptTour P₀ P₁ P₂) (P₀ ++ P₁ ++ P₂) := by
    rw [improves_iff, hlen_new, hlen_old, unitViolationPenalty_of_true hfeas_new,
      unitViolationPenalty_of_true hfeas_old]
    norm_num
  have hP₀head : P₀.head h₀ = Sum.inl 0 := rfl
  have hP₀last : P₀.getLast h₀ = Sum.inr 1 := rfl
  have hP₁last : P₁.getLast h₁ = Sum.inr 3 := rfl
  have hP₂head : P₂.head h₂ = Sum.inl 4 := rfl
  have hP₂last : P₂.getLast h₂ = Sum.inr 5 := rfl
  have hgain1 : 0 < gain3Step1 (doubledEdgeCost witnessCost6 100)
      (P₂.getLast h₂) (P₀.head h₀) (P₁.getLast h₁) := by
    rw [hP₂last, hP₀head, hP₁last, gain3Step1_def,
      doubledEdgeCost_inr_inl_of_ne witnessCost6 100 (by decide),
      doubledEdgeCost_inl_inr_of_ne witnessCost6 100 (by decide)]
    norm_num [witnessCost6_apply]
  have hgain2 : 0 < gain3Step2 (doubledEdgeCost witnessCost6 100)
      (P₂.getLast h₂) (P₀.head h₀) (P₁.getLast h₁) (P₂.head h₂) (P₀.getLast h₀) := by
    rw [hP₂last, hP₀head, hP₁last, hP₂head, hP₀last, gain3Step2_def,
      doubledEdgeCost_inr_inl_of_ne witnessCost6 100 (by decide),
      doubledEdgeCost_inr_inl_of_ne witnessCost6 100 (by decide),
      doubledEdgeCost_inl_inr_of_ne witnessCost6 100 (by decide),
      doubledEdgeCost_inl_inr_of_ne witnessCost6 100 (by decide)]
    norm_num [witnessCost6_apply]
  exact ⟨P₀, P₁, P₂, h₀, h₁, h₂, hcat, hval₀, hval_new, hproj, hgain1, hgain2, himp,
    multiRunValue_lt_of_improves (by norm_num [defaultPenaltyMultiplier]) himp⟩

theorem exists_improving_special4Opt_doubled_fin6 :
    ∃ (Q₀ Q₁ Q₂ Q₃ : List (DoubledNode (Fin 6))),
      Q₀ ≠ [] ∧ Q₁ ≠ [] ∧ Q₂ ≠ [] ∧ Q₃ ≠ [] ∧
      Q₀ ++ Q₁ ++ Q₂ ++ Q₃ = liftATSPTour witnessATSP6 ∧
      IsValidDoubledTour (Q₀ ++ Q₁ ++ Q₂ ++ Q₃) ∧
      IsValidDoubledTour (special4OptTour Q₀ Q₁ Q₂ Q₃) ∧
      projectDoubledTour (special4OptTour Q₀ Q₁ Q₂ Q₃) = [0, 1, 5, 3, 4, 2] ∧
      Improves (doubledTourLength witnessCost6 100) (unitViolationPenalty witnessFeas6)
        (special4OptTour Q₀ Q₁ Q₂ Q₃) (Q₀ ++ Q₁ ++ Q₂ ++ Q₃) ∧
      multiRunValue defaultPenaltyMultiplier (doubledTourLength witnessCost6 100)
        (unitViolationPenalty witnessFeas6) (special4OptTour Q₀ Q₁ Q₂ Q₃) <
      multiRunValue defaultPenaltyMultiplier (doubledTourLength witnessCost6 100)
        (unitViolationPenalty witnessFeas6) (Q₀ ++ Q₁ ++ Q₂ ++ Q₃) := by
  let Q₀ : List (DoubledNode (Fin 6)) := liftATSPTour [0, 1]
  let Q₁ : List (DoubledNode (Fin 6)) := liftATSPTour [2]
  let Q₂ : List (DoubledNode (Fin 6)) := liftATSPTour [3, 4]
  let Q₃ : List (DoubledNode (Fin 6)) := liftATSPTour [5]
  have hcat : Q₀ ++ Q₁ ++ Q₂ ++ Q₃ = liftATSPTour witnessATSP6 := by
    simp [Q₀, Q₁, Q₂, Q₃, witnessATSP6]
  have hval₀ : IsValidDoubledTour (Q₀ ++ Q₁ ++ Q₂ ++ Q₃) := by
    rw [hcat]
    exact isValidDoubledTour_liftATSPTour (by decide) (by decide) (by decide)
  have hspec_eq : special4OptTour Q₀ Q₁ Q₂ Q₃ = liftATSPTour [0, 1, 5, 3, 4, 2] := by
    simp [special4OptTour_def, Q₀, Q₁, Q₂, Q₃]
  have hval_new : IsValidDoubledTour (special4OptTour Q₀ Q₁ Q₂ Q₃) := by
    rw [hspec_eq]
    exact isValidDoubledTour_liftATSPTour (by decide) (by decide) (by decide)
  have hproj : projectDoubledTour (special4OptTour Q₀ Q₁ Q₂ Q₃) = [0, 1, 5, 3, 4, 2] := by
    rw [hspec_eq, projectDoubledTour_liftATSPTour]
  have hlen_old : doubledTourLength witnessCost6 100 (Q₀ ++ Q₁ ++ Q₂ ++ Q₃) = 46 := by
    rw [hcat, doubledTourLength_liftATSPTour witnessCost6 100 (by decide) (by decide)]
    simp [atspTourLength_def, cyclicTourLength_def, Finset.sum_range_succ, witnessATSP6,
      witnessCost6_apply]
    norm_num
  have hlen_new : doubledTourLength witnessCost6 100 (special4OptTour Q₀ Q₁ Q₂ Q₃) = 10 := by
    rw [hspec_eq, doubledTourLength_liftATSPTour witnessCost6 100 (by decide) (by decide)]
    simp [atspTourLength_def, cyclicTourLength_def, Finset.sum_range_succ, witnessCost6_apply]
    norm_num
  have hfeas_old : witnessFeas6 (Q₀ ++ Q₁ ++ Q₂ ++ Q₃) := by
    rw [hcat]; simp [witnessFeas6, tourRank_def, witnessATSP6, liftATSPTour_def]
  have hfeas_new : witnessFeas6 (special4OptTour Q₀ Q₁ Q₂ Q₃) := by
    rw [hspec_eq]; simp [witnessFeas6, tourRank_def, liftATSPTour_def]
  have himp : Improves (doubledTourLength witnessCost6 100) (unitViolationPenalty witnessFeas6)
      (special4OptTour Q₀ Q₁ Q₂ Q₃) (Q₀ ++ Q₁ ++ Q₂ ++ Q₃) := by
    rw [improves_iff, hlen_new, hlen_old, unitViolationPenalty_of_true hfeas_new,
      unitViolationPenalty_of_true hfeas_old]
    norm_num
  exact ⟨Q₀, Q₁, Q₂, Q₃, by simp [Q₀], by simp [Q₁], by simp [Q₂], by simp [Q₃],
    hcat, hval₀, hval_new, hproj, himp,
    multiRunValue_lt_of_improves (by norm_num [defaultPenaltyMultiplier]) himp⟩

theorem exists_improving_ipt_doubled_fin6 :
    ∃ (pre seg suf preStar segStar : List (DoubledNode (Fin 6)))
      (hsegStar : segStar ≠ []) (hseg : seg ≠ []),
      segStar.Perm seg ∧ segStar ≠ seg ∧
      segStar.head hsegStar = seg.head hseg ∧
      segStar.getLast hsegStar = seg.getLast hseg ∧
      IsValidDoubledTour (pre ++ seg ++ suf) ∧
      IsValidDoubledTour (preStar ++ segStar ++ []) ∧
      IsValidDoubledTour (iptReplace pre segStar suf) ∧
      ¬ Improves (doubledTourLength witnessCost6 100) (unitViolationPenalty witnessFeas6)
          (pre ++ seg ++ suf) (preStar ++ segStar ++ []) ∧
      Improves (doubledTourLength witnessCost6 100) (unitViolationPenalty witnessFeas6)
        (iptReplace pre segStar suf) (preStar ++ segStar ++ []) ∧
      ilsTrialUpdate (doubledTourLength witnessCost6 100) (unitViolationPenalty witnessFeas6)
        (preStar ++ segStar ++ []) (iptReplace pre segStar suf) = iptReplace pre segStar suf := by
  let pre : List (DoubledNode (Fin 6)) := liftATSPTour [4, 2]
  let seg : List (DoubledNode (Fin 6)) := liftATSPTour [0, 5, 1, 3]
  let preStar : List (DoubledNode (Fin 6)) := liftATSPTour [2, 4]
  let segStar : List (DoubledNode (Fin 6)) := liftATSPTour [0, 1, 5, 3]
  have hsegStar : segStar ≠ [] := by simp [segStar]
  have hseg : seg ≠ [] := by simp [seg]
  have hperm : segStar.Perm seg := by decide
  have hD_eq : pre ++ seg ++ [] = liftATSPTour [4, 2, 0, 5, 1, 3] := by simp [pre, seg]
  have hDStar_eq : preStar ++ segStar ++ [] = liftATSPTour [2, 4, 0, 1, 5, 3] := by
    simp [preStar, segStar]
  have hipt_eq : iptReplace pre segStar [] = liftATSPTour [4, 2, 0, 1, 5, 3] := by
    simp [iptReplace_def, pre, segStar]
  have hD : IsValidDoubledTour (pre ++ seg ++ []) := by
    rw [hD_eq]; exact isValidDoubledTour_liftATSPTour (by decide) (by decide) (by decide)
  have hDStar : IsValidDoubledTour (preStar ++ segStar ++ []) := by
    rw [hDStar_eq]; exact isValidDoubledTour_liftATSPTour (by decide) (by decide) (by decide)
  have hlenD : doubledTourLength witnessCost6 100 (pre ++ seg ++ []) = 37 := by
    rw [hD_eq, doubledTourLength_liftATSPTour witnessCost6 100 (by decide) (by decide)]
    simp [atspTourLength_def, cyclicTourLength_def, Finset.sum_range_succ, witnessCost6_apply]
    norm_num
  have hlenStar : doubledTourLength witnessCost6 100 (preStar ++ segStar ++ []) = 33 := by
    rw [hDStar_eq, doubledTourLength_liftATSPTour witnessCost6 100 (by decide) (by decide)]
    simp [atspTourLength_def, cyclicTourLength_def, Finset.sum_range_succ, witnessCost6_apply]
    norm_num
  have hlenIpt : doubledTourLength witnessCost6 100 (iptReplace pre segStar []) = 10 := by
    rw [hipt_eq, doubledTourLength_liftATSPTour witnessCost6 100 (by decide) (by decide)]
    simp [atspTourLength_def, cyclicTourLength_def, Finset.sum_range_succ, witnessCost6_apply]
    norm_num
  have hfeasStar : witnessFeas6 (preStar ++ segStar ++ []) := by
    rw [hDStar_eq]; simp [witnessFeas6, tourRank_def, liftATSPTour_def]
  have hfeasIpt : witnessFeas6 (iptReplace pre segStar []) := by
    rw [hipt_eq]; simp [witnessFeas6, tourRank_def, liftATSPTour_def]
  have hnimp : ¬ Improves (doubledTourLength witnessCost6 100) (unitViolationPenalty witnessFeas6)
      (pre ++ seg ++ []) (preStar ++ segStar ++ []) := by
    rw [improves_iff, hlenD, hlenStar]; intro ⟨hlt, _⟩; linarith
  have himp : Improves (doubledTourLength witnessCost6 100) (unitViolationPenalty witnessFeas6)
      (iptReplace pre segStar []) (preStar ++ segStar ++ []) := by
    rw [improves_iff, hlenIpt, hlenStar, unitViolationPenalty_of_true hfeasIpt,
      unitViolationPenalty_of_true hfeasStar]; norm_num
  exact ⟨pre, seg, [], preStar, segStar, hsegStar, hseg, hperm, by decide, rfl, rfl, hD, hDStar,
    isValidDoubledTour_iptReplace hD hDStar hperm hsegStar hseg rfl rfl,
    hnimp, himp, ilsTrialUpdate_of_improves himp⟩

end Witnesses

end Papers.arxiv_2112_15192

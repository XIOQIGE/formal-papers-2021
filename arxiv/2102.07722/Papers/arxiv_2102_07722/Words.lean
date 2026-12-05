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

public import PaperLib.Combinatorics.Words.Christoffel
public import PaperLib.Dynamics.SymbolicDynamics.Repetition
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Order.PiLex

import Mathlib.Topology.DiscreteSubset

/-!
# Words, Padding, Periodicity, and Lexicographic Order Helpers

Infinite words over `ℕ` and general alphabets, finite/infinite word classification, longest nonzero
prefix length, zero padding, periodic and ultimately periodic words, and lexicographic order
lemmas supporting the formalization of Émilie Charlier and Célia Cisternino, *Expansions in Cantor
real bases* (`arXiv:2102.07722`).

## Main declarations

* `Papers.arxiv_2102_07722.toLex_lt_iff`, `toLex_le_iff`, `toLex_lt_of_prefix_eq_of_shift_lt`,
  `toLex_shift_lt_of_prefix_eq`, `toLex_prependWord_lt_iff`, `toLex_le_of_tendsto`,
  `le_toLex_of_tendsto`: lexicographic order characterizations and topological limit preservation.
* `Papers.arxiv_2102_07722.IsFiniteWord`, `IsInfiniteWord`, `finiteLen`, `padZero`,
  `tendsto_truncate_zero`, `toLex_padZero_lt_of_isInfiniteWord`: finite vs. infinite words, minimal
  zero-tail length, and zero-padded truncations.
* `Papers.arxiv_2102_07722.ultPeriodicWord`: ultimately periodic words `u w^ω` built from
  `List.periodicWord`, with `IsEventuallyPeriodic` and `IsInfiniteWord` bridges.

## Source correspondence

Corresponds to `CharlierCisternino2020.tex` (`arXiv:2102.07722`):
* Section `` & Section `` word
  terminology (`IsFiniteWord`, `IsInfiniteWord`, `finiteLen`, `padZero`, `List.periodicWord`,
  `ultPeriodicWord`) and lexicographic/topological word properties.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2102_07722

/-! ### Lexicographic order helpers on `ℕ → ℕ` -/

/-- Strict lexicographic order characterization on `ℕ → ℕ`. -/
theorem toLex_lt_iff {a b : ℕ → ℕ} :
    toLex a < toLex b ↔ ∃ i, (∀ j < i, a j = b j) ∧ a i < b i := Iff.rfl

/-- Non-strict lexicographic order characterization on `ℕ → ℕ`. -/
theorem toLex_le_iff {a b : ℕ → ℕ} :
    toLex a ≤ toLex b ↔ a = b ∨ ∃ i, (∀ j < i, a j = b j) ∧ a i < b i := by
  rw [le_iff_eq_or_lt, toLex_inj]
  rfl

/-- If `a` and `b` agree on `Finset.range k` and `shift k a < shift k b` lexicographically,
then `a < b` lexicographically. -/
theorem toLex_lt_of_prefix_eq_of_shift_lt {a b : ℕ → ℕ} {k : ℕ}
    (hpre : ∀ j < k, a j = b j)
    (hlt : toLex (SymbolicDynamics.FullShift.shift k a) <
      toLex (SymbolicDynamics.FullShift.shift k b)) :
    toLex a < toLex b := by
  obtain ⟨i, hi, hlti⟩ := toLex_lt_iff.1 hlt
  refine toLex_lt_iff.2 ⟨k + i, fun j hj ↦ ?_, hlti⟩
  rcases lt_or_ge j k with hjk | hkj
  · exact hpre j hjk
  · have hsub : j - k < i := by omega
    have := hi (j - k) hsub
    simp only [SymbolicDynamics.FullShift.shift_apply, Nat.add_sub_cancel' hkj] at this
    exact this

/-- If `a` and `b` agree on `Finset.range k`, then `a < b` lexicographically iff
`shift k a < shift k b` lexicographically. -/
theorem toLex_shift_lt_of_prefix_eq {a b : ℕ → ℕ} {k : ℕ} (hpre : ∀ j < k, a j = b j) :
    toLex (SymbolicDynamics.FullShift.shift k a) <
      toLex (SymbolicDynamics.FullShift.shift k b) ↔
    toLex a < toLex b := by
  refine ⟨toLex_lt_of_prefix_eq_of_shift_lt hpre, fun hlt ↦ ?_⟩
  obtain ⟨i, hi, hlti⟩ := toLex_lt_iff.1 hlt
  have hki : k ≤ i := by
    by_contra hlt'
    exact (hlti.ne (hpre i (Nat.lt_of_not_ge hlt'))).elim
  refine toLex_lt_iff.2 ⟨i - k, fun j hj ↦ ?_, ?_⟩
  · simp only [SymbolicDynamics.FullShift.shift_apply]
    exact hi (k + j) (by omega)
  · simp only [SymbolicDynamics.FullShift.shift_apply, Nat.add_sub_cancel' hki]
    exact hlti

/-- If `a` and `b` agree on `Finset.range k`, then `shift k a ≤ shift k b` lexicographically iff
`a ≤ b` lexicographically. -/
theorem toLex_shift_le_of_prefix_eq {a b : ℕ → ℕ} {k : ℕ} (hpre : ∀ j < k, a j = b j) :
    toLex (SymbolicDynamics.FullShift.shift k a) ≤
      toLex (SymbolicDynamics.FullShift.shift k b) ↔
    toLex a ≤ toLex b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_or_eq_of_le h with hlt | heq
    · exact le_of_lt ((toLex_shift_lt_of_prefix_eq hpre).1 hlt)
    · have heq' : SymbolicDynamics.FullShift.shift k a = SymbolicDynamics.FullShift.shift k b :=
        toLex_inj.1 heq
      have hab : a = b := funext fun n ↦ by
        rcases lt_or_ge n k with hnk | hkn
        · exact hpre n hnk
        · have := congrFun heq' (n - k)
          simpa [SymbolicDynamics.FullShift.shift_apply, Nat.add_sub_cancel' hkn] using this
      exact le_of_eq (toLex_inj.2 hab)
  · rcases lt_or_eq_of_le h with hlt | heq
    · exact le_of_lt ((toLex_shift_lt_of_prefix_eq hpre).2 hlt)
    · have heq' : a = b := toLex_inj.1 heq
      exact le_of_eq (toLex_inj.2 (congrArg (SymbolicDynamics.FullShift.shift k) heq'))

/-- Prepending a common finite prefix preserves strict lexicographic order. -/
theorem toLex_prependWord_lt_iff (w : List ℕ) (a b : ℕ → ℕ) :
    toLex (PiNat.prependWord w a) < toLex (PiNat.prependWord w b) ↔
      toLex a < toLex b := by
  have hpre : ∀ j < w.length, PiNat.prependWord w a j = PiNat.prependWord w b j := fun j hj ↦ by
    rw [PiNat.prependWord_apply_of_lt hj, PiNat.prependWord_apply_of_lt hj]
  rw [← toLex_shift_lt_of_prefix_eq hpre]
  have h1 : SymbolicDynamics.FullShift.shift w.length (PiNat.prependWord w a) = a := by
    ext n; simp [PiNat.prependWord_apply_length_add]
  have h2 : SymbolicDynamics.FullShift.shift w.length (PiNat.prependWord w b) = b := by
    ext n; simp [PiNat.prependWord_apply_length_add]
  rw [h1, h2]

/-- Prepending a common finite prefix preserves non-strict lexicographic order. -/
theorem toLex_prependWord_le_iff (w : List ℕ) (a b : ℕ → ℕ) :
    toLex (PiNat.prependWord w a) ≤ toLex (PiNat.prependWord w b) ↔
      toLex a ≤ toLex b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_or_eq_of_le h with hlt | heq
    · exact le_of_lt ((toLex_prependWord_lt_iff w a b).1 hlt)
    · exact le_of_eq (toLex_inj.2 ((PiNat.prependWord_inj).1 (toLex_inj.1 heq)))
  · rcases lt_or_eq_of_le h with hlt | heq
    · exact le_of_lt ((toLex_prependWord_lt_iff w a b).2 hlt)
    · exact le_of_eq (toLex_inj.2 (congrArg (PiNat.prependWord w) (toLex_inj.1 heq)))

private lemma eventually_eq_prefix_of_tendsto {ι : Type*} {l : Filter ι} {f : ι → ℕ → ℕ}
    {a : ℕ → ℕ} (hf : Tendsto f l (𝓝 a)) (k : ℕ) :
    ∀ᶠ i in l, ∀ j ≤ k, f i j = a j := by
  have hfin : ∀ j ∈ Finset.range (k + 1), ∀ᶠ i in l, f i j = a j := fun j _ ↦ by
    have htj := (tendsto_pi_nhds.1 hf) j
    rw [nhds_discrete, tendsto_pure] at htj
    exact htj
  exact ((Finset.eventually_all (Finset.range (k + 1))).2 hfin).mono fun i hi j hj ↦
    hi j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

/-- Lexicographic upper bounds are preserved under pointwise convergence in the product topology on
`ℕ → ℕ` (with the discrete topology on `ℕ`). -/
theorem toLex_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℕ → ℕ} {a b : ℕ → ℕ}
    (hf : Tendsto f l (𝓝 a)) (hle : ∀ᶠ i in l, toLex (f i) ≤ toLex b) :
    toLex a ≤ toLex b := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, hk, hbk⟩ : ∃ k, (∀ j < k, b j = a j) ∧ b k < a k := hlt
  obtain ⟨i, hfi, hlei⟩ := ((eventually_eq_prefix_of_tendsto hf k).and hle).exists
  have hgt : toLex b < toLex (f i) :=
    toLex_lt_iff.2 ⟨k, fun j hj ↦ (hk j hj).trans (hfi j hj.le).symm,
      (hfi k le_rfl).symm ▸ hbk⟩
  exact hgt.not_ge hlei

/-- Lexicographic lower bounds are preserved under pointwise convergence in the product topology on
`ℕ → ℕ` (with the discrete topology on `ℕ`). -/
theorem le_toLex_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℕ → ℕ} {a b : ℕ → ℕ}
    (hf : Tendsto f l (𝓝 a)) (hle : ∀ᶠ i in l, toLex b ≤ toLex (f i)) :
    toLex b ≤ toLex a := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, hk, hak⟩ : ∃ k, (∀ j < k, a j = b j) ∧ a k < b k := hlt
  obtain ⟨i, hfi, hlei⟩ := ((eventually_eq_prefix_of_tendsto hf k).and hle).exists
  have hlti : toLex (f i) < toLex b :=
    toLex_lt_iff.2 ⟨k, fun j hj ↦ (hfi j hj.le).trans (hk j hj), (hfi k le_rfl).symm ▸ hak⟩
  exact hlti.not_ge hlei

/-! ### Finite vs. infinite words, minimal length, and zero padding -/

/-- An infinite word `a : ℕ → ℕ` is *finite* (ends in `0^ω`) if all sufficiently large digits are
zero. -/
def IsFiniteWord (a : ℕ → ℕ) : Prop := ∃ N : ℕ, ∀ n ≥ N, a n = 0

/-- Definitional expansion of `IsFiniteWord`. -/
theorem isFiniteWord_def (a : ℕ → ℕ) : IsFiniteWord a = ∃ N : ℕ, ∀ n ≥ N, a n = 0 := by rfl

/-- Characterization of `IsFiniteWord`. -/
@[simp, grind =]
theorem isFiniteWord_iff {a : ℕ → ℕ} : IsFiniteWord a ↔ ∃ N : ℕ, ∀ n ≥ N, a n = 0 := by rfl

/-- An infinite word `a : ℕ → ℕ` is *infinite* (does not end in `0^ω`) if it is not finite. -/
def IsInfiniteWord (a : ℕ → ℕ) : Prop := ¬ IsFiniteWord a

/-- Definitional expansion of `IsInfiniteWord`. -/
theorem isInfiniteWord_def (a : ℕ → ℕ) : IsInfiniteWord a = ¬ IsFiniteWord a := by rfl

/-- Characterization of `IsInfiniteWord`. -/
@[simp, grind =]
theorem isInfiniteWord_iff {a : ℕ → ℕ} : IsInfiniteWord a ↔ ¬ IsFiniteWord a := by rfl

/-- A word is infinite iff it has arbitrarily large strictly positive digits. -/
theorem isInfiniteWord_iff_forall_exists_pos {a : ℕ → ℕ} :
    IsInfiniteWord a ↔ ∀ N : ℕ, ∃ n ≥ N, 0 < a n := by
  rw [isInfiniteWord_iff, isFiniteWord_iff]; push Not; simp only [Nat.pos_iff_ne_zero]

/-- Finiteness of a word is invariant under shifting. -/
theorem isFiniteWord_shift_iff {a : ℕ → ℕ} (k : ℕ) :
    IsFiniteWord (SymbolicDynamics.FullShift.shift k a) ↔ IsFiniteWord a := by
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨k + N, fun n hn ↦ ?_⟩, fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  · have hle : k ≤ n := by omega
    simpa only [SymbolicDynamics.FullShift.shift_apply, Nat.add_sub_cancel' hle] using
      hN (n - k) (by omega)
  · exact hN (k + n) (by omega)

/-- Infiniteness of a word is invariant under shifting. -/
theorem isInfiniteWord_shift_iff {a : ℕ → ℕ} (k : ℕ) :
    IsInfiniteWord (SymbolicDynamics.FullShift.shift k a) ↔ IsInfiniteWord a :=
  not_congr (isFiniteWord_shift_iff k)

/-- The length of a finite word `a : ℕ → ℕ`, i.e., the length of its longest prefix ending in a
nonzero digit (and `0` if `a = 0^ω` or if `a` is infinite). -/
noncomputable def finiteLen (a : ℕ → ℕ) : ℕ := by
  classical
  exact if h : IsFiniteWord a then Nat.find (isFiniteWord_iff.1 h) else 0

/-- All digits at indices `n ≥ finiteLen a` vanish for a finite word `a`. -/
theorem apply_eq_zero_of_finiteLen_le {a : ℕ → ℕ} (ha : IsFiniteWord a) {n : ℕ}
    (hn : finiteLen a ≤ n) : a n = 0 := by
  classical
  have hfin : finiteLen a = Nat.find (isFiniteWord_iff.1 ha) := by
    change (if h : IsFiniteWord a then Nat.find (isFiniteWord_iff.1 h) else 0) = _
    split_ifs; rfl
  rw [hfin] at hn
  exact Nat.find_spec (isFiniteWord_iff.1 ha) n hn

/-- If a finite word `a` has `0 < finiteLen a`, then `a (finiteLen a - 1)` is positive. -/
theorem pos_finiteLen_sub_one {a : ℕ → ℕ} (ha : IsFiniteWord a) (hpos : 0 < finiteLen a) :
    0 < a (finiteLen a - 1) := by
  classical
  have hfin : finiteLen a = Nat.find (isFiniteWord_iff.1 ha) := by
    change (if h : IsFiniteWord a then Nat.find (isFiniteWord_iff.1 h) else 0) = _
    split_ifs; rfl
  rw [hfin] at hpos ⊢
  by_contra h0
  have hz : ∀ n ≥ Nat.find (isFiniteWord_iff.1 ha) - 1, a n = 0 := fun n hn ↦ by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact Nat.eq_zero_of_not_pos h0
    · exact Nat.find_spec (isFiniteWord_iff.1 ha) n (by omega)
  exact Nat.find_min (isFiniteWord_iff.1 ha) (Nat.sub_lt hpos zero_lt_one) hz

/-- If a finite word `a` has a positive digit, then `0 < finiteLen a`. -/
theorem finiteLen_pos_of_pos {a : ℕ → ℕ} (ha : IsFiniteWord a) {k : ℕ} (hk : 0 < a k) :
    0 < finiteLen a := by
  by_contra h0
  have hle : finiteLen a ≤ k := by omega
  have := apply_eq_zero_of_finiteLen_le ha hle
  omega

/-- Uniqueness characterization of `finiteLen a` for finite words `a`. -/
theorem finiteLen_eq_iff {a : ℕ → ℕ} (ha : IsFiniteWord a) {ℓ : ℕ} :
    finiteLen a = ℓ ↔ (∀ n ≥ ℓ, a n = 0) ∧ (0 < ℓ → 0 < a (ℓ - 1)) := by
  refine ⟨?_, fun ⟨hz, hlast⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨fun n hn ↦ apply_eq_zero_of_finiteLen_le ha hn, pos_finiteLen_sub_one ha⟩
  · apply le_antisymm
    · classical
      have hfin : finiteLen a = Nat.find (isFiniteWord_iff.1 ha) := by
        change (if h : IsFiniteWord a then Nat.find (isFiniteWord_iff.1 h) else 0) = _
        split_ifs; rfl
      rw [hfin]
      exact Nat.find_min' (isFiniteWord_iff.1 ha) hz
    · by_contra hlt
      have hℓ : 0 < ℓ := by omega
      have h0 := apply_eq_zero_of_finiteLen_le ha (by omega : finiteLen a ≤ ℓ - 1)
      exact (hlast hℓ).ne' h0

/-- Pad a finite word `w : List ℕ` with infinitely many trailing zeros (`w 0^ω`). -/
def padZero (w : List ℕ) : ℕ → ℕ := PiNat.prependWord w (fun _ ↦ 0)

/-- Definitional expansion of `padZero`. -/
theorem padZero_def (w : List ℕ) : padZero w = PiNat.prependWord w (fun _ ↦ 0) := by rfl

@[simp] theorem padZero_nil : padZero [] = fun _ ↦ 0 := by simp [padZero_def]

/-- Below `w.length`, `padZero w` returns the digits of `w`. -/
@[simp, grind =]
theorem padZero_apply_of_lt {w : List ℕ} {n : ℕ} (h : n < w.length) : padZero w n = w[n] := by
  rw [padZero_def, PiNat.prependWord_apply_of_lt h]

/-- At or above `w.length`, `padZero w` is zero. -/
theorem padZero_apply_of_le {w : List ℕ} {n : ℕ} (h : w.length ≤ n) : padZero w n = 0 := by
  rw [padZero_def, PiNat.prependWord_apply_of_le h]

/-- Every zero-padded finite word is finite. -/
theorem isFiniteWord_padZero (w : List ℕ) : IsFiniteWord (padZero w) :=
  ⟨w.length, fun _ h ↦ padZero_apply_of_le h⟩

/-- Every finite word `a` equals `padZero` of its prefix of length `finiteLen a`. -/
theorem padZero_prefix_finiteLen_eq {a : ℕ → ℕ} (ha : IsFiniteWord a) :
    padZero (List.ofFn fun i : Fin (finiteLen a) ↦ a i) = a := by
  ext n
  rcases lt_or_ge n (finiteLen a) with hn | hn
  · rw [padZero_apply_of_lt (by simp [hn])]; simp
  · rw [padZero_apply_of_le (by simp [hn]), apply_eq_zero_of_finiteLen_le ha hn]

/-- The zero-padded prefixes of `a` converge to `a` in the product topology on `ℕ → ℕ`. -/
theorem tendsto_truncate_zero (a : ℕ → ℕ) :
    Tendsto (fun k ↦ padZero (List.ofFn fun i : Fin k ↦ a i)) atTop (𝓝 a) := by
  rw [tendsto_pi_nhds]; intro n; rw [nhds_discrete, tendsto_pure]
  refine eventually_atTop.2 ⟨n + 1, fun k hk ↦ ?_⟩
  rw [padZero_apply_of_lt (by simp; omega)]; simp

/-- If `a` is an infinite word, every zero-padded prefix of `a` is strictly smaller than `a`
lexicographically. -/
theorem toLex_padZero_lt_of_isInfiniteWord {a : ℕ → ℕ} (ha : IsInfiniteWord a) (k : ℕ) :
    toLex (padZero (List.ofFn fun i : Fin k ↦ a i)) < toLex a := by
  obtain ⟨m, hkm, hpos⟩ := isInfiniteWord_iff_forall_exists_pos.1 ha k
  classical
  let P : ℕ → Prop := fun j ↦ k ≤ j ∧ 0 < a j
  have hP : ∃ j, P j := ⟨m, hkm, hpos⟩
  let j₀ := Nat.find hP
  have hj₀ : P j₀ := Nat.find_spec hP
  refine toLex_lt_iff.2 ⟨j₀, fun j hj ↦ ?_, ?_⟩
  · rcases lt_or_ge j k with hjk | hkj
    · rw [padZero_apply_of_lt (by simp [hjk])]; simp
    · rw [padZero_apply_of_le (by simp [hkj])]
      have : ¬ 0 < a j := fun h ↦ Nat.find_min hP hj ⟨hkj, h⟩
      omega
  · rw [padZero_apply_of_le (by simp [hj₀.1])]; exact hj₀.2

/-! ### Periodic and ultimately periodic infinite words -/

/-- Shifting `List.periodicWord w hw` by `w.length` leaves it unchanged. -/
theorem shift_length_periodicWord {α : Type*} (w : List α) (hw : w ≠ []) :
    SymbolicDynamics.FullShift.shift w.length (List.periodicWord w hw) =
      List.periodicWord w hw := by
  ext n
  simp only [SymbolicDynamics.FullShift.shift_apply, List.periodicWord_def, Nat.add_mod_left]

/-- Ultimately periodic infinite word `u w^ω` with preperiod `u` and nonempty period `w`. -/
def ultPeriodicWord {α : Type*} (u w : List α) (hw : w ≠ []) : ℕ → α :=
  PiNat.prependWord u (List.periodicWord w hw)

/-- Definitional expansion of `ultPeriodicWord`. -/
theorem ultPeriodicWord_def {α : Type*} (u w : List α) (hw : w ≠ []) :
    ultPeriodicWord u w hw = PiNat.prependWord u (List.periodicWord w hw) := by rfl

/-- Below `u.length`, `ultPeriodicWord u w hw` returns `u[n]`. -/
@[simp]
theorem ultPeriodicWord_apply_of_lt {α : Type*} {u w : List α} (hw : w ≠ []) {n : ℕ}
    (h : n < u.length) : ultPeriodicWord u w hw n = u[n] := by
  rw [ultPeriodicWord_def, PiNat.prependWord_apply_of_lt h]

/-- At `u.length + n`, `ultPeriodicWord u w hw` returns `List.periodicWord w hw n`. -/
@[simp]
theorem ultPeriodicWord_apply_add {α : Type*} (u w : List α) (hw : w ≠ []) (n : ℕ) :
    ultPeriodicWord u w hw (u.length + n) = List.periodicWord w hw n := by
  rw [ultPeriodicWord_def, PiNat.prependWord_apply_length_add]

/-- Shifting `ultPeriodicWord u w hw` by `u.length` gives `List.periodicWord w hw`. -/
@[simp]
theorem shift_length_ultPeriodicWord {α : Type*} (u w : List α) (hw : w ≠ []) :
    SymbolicDynamics.FullShift.shift u.length (ultPeriodicWord u w hw) =
      List.periodicWord w hw := by
  ext n; simp [SymbolicDynamics.FullShift.shift_apply]

/-- Every periodic word `List.periodicWord w hw` is eventually periodic. -/
theorem isEventuallyPeriodic_periodicWord {α : Type*} (w : List α) (hw : w ≠ []) :
    SymbolicDynamics.FullShift.IsEventuallyPeriodic (List.periodicWord w hw) :=
  SymbolicDynamics.FullShift.isEventuallyPeriodic_iff.2
    ⟨w.length, List.length_pos_iff.2 hw, 0, fun n _ ↦ List.periodicWord_add_length w hw n⟩

/-- Every ultimately periodic word `ultPeriodicWord u w hw` is eventually periodic. -/
theorem isEventuallyPeriodic_ultPeriodicWord {α : Type*} (u w : List α) (hw : w ≠ []) :
    SymbolicDynamics.FullShift.IsEventuallyPeriodic (ultPeriodicWord u w hw) := by
  rw [← SymbolicDynamics.FullShift.isEventuallyPeriodic_shift_iff _ u.length,
    shift_length_ultPeriodicWord]
  exact isEventuallyPeriodic_periodicWord w hw

/-- Every eventually periodic word can be decomposed as `ultPeriodicWord u w hw` with
`u.length = m` and `w.length = n`. -/
theorem exists_ultPeriodicWord_of_isEventuallyPeriodic {α : Type*} {a : ℕ → α}
    (ha : SymbolicDynamics.FullShift.IsEventuallyPeriodic a) :
    ∃ (u w : List α) (hw : w ≠ []), a = ultPeriodicWord u w hw := by
  obtain ⟨p, hp, N, hN⟩ := SymbolicDynamics.FullShift.isEventuallyPeriodic_iff.1 ha
  let u : List α := List.ofFn fun i : Fin N ↦ a i
  let w : List α := List.ofFn fun j : Fin p ↦ a (N + j)
  have hw : w ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [w] at this
    omega
  refine ⟨u, w, hw, ?_⟩
  ext k
  rcases lt_or_ge k N with hk | hk
  · rw [ultPeriodicWord_apply_of_lt hw (by simp [u, hk])]
    simp [u]
  · obtain ⟨q, r, hr, hkr⟩ : ∃ q r : ℕ, r < p ∧ k = N + (p * q + r) :=
      ⟨(k - N) / p, (k - N) % p, Nat.mod_lt _ hp, by
        have := Nat.div_add_mod (k - N) p
        omega⟩
    have hper : ∀ m : ℕ, a (N + (p * m + r)) = a (N + r) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, show N + (p * m + p + r) = (N + (p * m + r)) + p by omega,
          hN _ (by omega), ih]
    have hulen : u.length = N := by simp [u]
    have hwlen : w.length = p := by simp [w]
    rw [hkr, ← hulen, ultPeriodicWord_apply_add, List.periodicWord_def]
    simp only [hwlen, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]
    rw [hulen, hper q]
    simp [w]

/-- A periodic word `w^ω` is infinite (does not end in `0^ω`) iff `w` has a positive digit. -/
theorem isInfiniteWord_periodicWord_iff {w : List ℕ} (hw : w ≠ []) :
    IsInfiniteWord (List.periodicWord w hw) ↔ ∃ d ∈ w, 0 < d := by
  rw [isInfiniteWord_iff_forall_exists_pos]
  refine ⟨fun h ↦ ?_, fun ⟨d, hdw, hd⟩ N ↦ ?_⟩
  · obtain ⟨n, _, hn⟩ := h 0
    exact ⟨List.periodicWord w hw n, List.getElem_mem _, hn⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hdw
    refine ⟨N * w.length + i,
      le_trans (Nat.le_mul_of_pos_right N (List.length_pos_iff.2 hw)) (Nat.le_add_right _ _), ?_⟩
    simpa [List.periodicWord_def, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi] using hd

/-- An ultimately periodic word `u w^ω` is infinite iff `w` has a positive digit. -/
theorem isInfiniteWord_ultPeriodicWord_iff {u w : List ℕ} (hw : w ≠ []) :
    IsInfiniteWord (ultPeriodicWord u w hw) ↔ ∃ d ∈ w, 0 < d := by
  rw [← isInfiniteWord_shift_iff u.length, shift_length_ultPeriodicWord,
    isInfiniteWord_periodicWord_iff]

end Papers.arxiv_2102_07722

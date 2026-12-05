module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan,
   Bin-Shun Sun, Yuan-Ting Huang, "On the Refinement of Certain Statistics on Alternating
   Words", arXiv:2106.06864v1, https://arxiv.org/abs/2106.06864. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2106_06864.Defs
public import Papers.arxiv_2106_06864.PathCountDecomposition
import Mathlib.Tactic

/-!
# Closed Form of Last-Plate Reflection Path Counts

This module formalizes Section 2 of Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan, Bin-Shun Sun, and
Yuan-Ting Huang, *"On the Refinement of Certain Statistics on Alternating Words"*
(`arXiv:2106.06864v1`), under standard Lean axioms, building on `Defs` and
`PathCountDecomposition`.

## Main declarations

* `Papers.arxiv_2106_06864.totalPathCount_eq_sum_lastPlatePathCount`: partition identity
  `a^n_m = ∑_j a^n_{m,j}` for `m ≥ 1` (Section 2, Definition 2.1).
* `Papers.arxiv_2106_06864.lastPlatePathCount_even`,
  `Papers.arxiv_2106_06864.lastPlatePathCount_odd`: even- and odd-length recurrences for
  `a^n_{m,j}` (Section 2, p. 3).
* `Papers.arxiv_2106_06864.sec2AuxSeq`: auxiliary binomial recurrence sequence `a_ℓ`.
* `Papers.arxiv_2106_06864.lastPlatePathCount_one_firstPlate_counterexample`: boundary
  counterexample showing `a^n_{1,1} = 0 ≠ 1` at `(m, j.val) = (1, 0)`.
* `Papers.arxiv_2106_06864.lastPlatePathCount_closed_form`: sharp closed-form formula for
  `a^n_{m,j}` for all `n ≥ 2`, `m ≥ 1`, and `(m, j.val) ≠ (1, 0)` (Section 2, Theorem 2.2).
-/

public section

namespace Papers.arxiv_2106_06864

/-! ### Section 2: Closed Form of `a^n_{m,j}` and Boundary Counterexample -/

instance instFiniteLastPlatePath (n m : ℕ) (j : Fin n) :
    Finite {P : GlassPath n //
      P.StartsAtFirstPlate ∧ ∑ k, P.reflectionVec k = (m : ℤ) ∧
        P.plates.getLast? = some j} :=
  Finite.of_injective
    (fun P ↦ (⟨P.1, P.2.1, P.2.2.1⟩ :
      {P : GlassPath n // P.StartsAtFirstPlate ∧ ∑ k, P.reflectionVec k = (m : ℤ)}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private instance instFiniteLastPlateLength (n m : ℕ) (j : Fin n) :
    Finite {P : GlassPath n //
      P.StartsAtFirstPlate ∧ P.length = m ∧ P.plates.getLast? = some j} :=
  Finite.of_injective
    (fun P ↦ (⟨P.1, P.2.2.1⟩ : {P : GlassPath n // P.length = m}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private lemma lastPlatePathCount_eq_card_length (n m : ℕ) (j : Fin n) :
    lastPlatePathCount n m j =
      Nat.card {P : GlassPath n //
        P.StartsAtFirstPlate ∧ P.length = m ∧ P.plates.getLast? = some j} := by
  rw [lastPlatePathCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun P ↦ ?_)
  rw [P.sum_reflectionVec]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩⟩

/-- Partitioning paths of length `m ≥ 1` according to the plate of their last reflection gives
`a^n_m = ∑_j a^n_{m,j}`. -/
theorem totalPathCount_eq_sum_lastPlatePathCount {n m : ℕ} (hm : 1 ≤ m) :
    totalPathCount n m = ∑ j : Fin n, lastPlatePathCount n m j := by
  classical
  rw [totalPathCount_def]
  let LastType (j : Fin n) :=
    {P : GlassPath n // P.StartsAtFirstPlate ∧ P.length = m ∧ P.plates.getLast? = some j}
  have e : {P : GlassPath n // P.StartsAtFirstPlate ∧ ∑ k, P.reflectionVec k = (m : ℤ)} ≃
      Σ j : Fin n, LastType j :=
    { toFun := fun ⟨P, hs, hsum⟩ ↦
        have hlen : P.length = m := by rw [P.sum_reflectionVec] at hsum; omega
        have hne : P.plates ≠ [] := fun hnil ↦ by simp [GlassPath.length_def, hnil] at hlen; omega
        ⟨P.plates.getLast hne, ⟨P, hs, hlen, List.getLast?_eq_some_getLast hne⟩⟩
      invFun := fun ⟨_, ⟨P, hs, hlen, _⟩⟩ ↦ ⟨P, hs, by rw [P.sum_reflectionVec, hlen]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨j, ⟨P, hs, hlen, hlast⟩⟩ ↦ by
        dsimp only
        have hne : P.plates ≠ [] := fun hnil ↦ by simp [hnil] at hlast
        have hj : P.plates.getLast hne = j :=
          Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
        refine Sigma.ext hj ?_; subst hj; rfl }
  let _ (j : Fin n) := Fintype.ofFinite (LastType j)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lastPlatePathCount_eq_card_length, Nat.card_eq_fintype_card]

private lemma lastPlatePathCount_succ {n m : ℕ} (hm : 1 ≤ m) (j : Fin n) :
    lastPlatePathCount n (m + 1) j =
      ∑ j' : Fin n with (if Even m then j' < j else j < j'),
        lastPlatePathCount n m j' := by
  classical
  rw [lastPlatePathCount_eq_card_length]
  let PredType (j' : {j' : Fin n // if Even m then j' < j else j < j'}) :=
    {Q : GlassPath n // Q.StartsAtFirstPlate ∧ Q.length = m ∧ Q.plates.getLast? = some j'.1}
  let fwd : {P : GlassPath n //
      P.StartsAtFirstPlate ∧ P.length = m + 1 ∧ P.plates.getLast? = some j} →
      Σ j' : {j' : Fin n // if Even m then j' < j else j < j'}, PredType j' :=
    fun ⟨P, hs, hlen, hlast⟩ ↦
      have hne : P.plates ≠ [] := fun h ↦ by simp [h] at hlast
      let w' := P.plates.dropLast
      have hw_eq : w' ++ [j] = P.plates := by
        have hb : P.plates.getLast hne = j :=
          Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
        rw [← hb]; exact List.dropLast_append_getLast hne
      have hw'_len : w'.length = m := by
        have hl := congr_arg List.length hw_eq
        simp only [List.length_append, List.length_singleton, GlassPath.length_def] at hl hlen
        omega
      have hw'_ne : w' ≠ [] := fun h ↦ by simp [h] at hw'_len; omega
      have hw'_alt := (isAlternatingWord_concat_iff w' j).mp (hw_eq ▸ P.isAlternating)
      let j' := w'.getLast hw'_ne
      have hj'_last : w'.getLast? = some j' := List.getLast?_eq_some_getLast hw'_ne
      have hj'_rel : if Even m then j' < j else j < j' := by
        simpa [hw'_len] using hw'_alt.2 j' (by simp [hj'_last])
      have hQ_start : (GlassPath.mk w' hw'_alt.1).StartsAtFirstPlate :=
        (GlassPath.startsAtFirstPlate_mk _ _).mpr fun x hx ↦
          (GlassPath.startsAtFirstPlate_def P).mp hs x
            (by rw [← hw_eq, List.head?_append_of_ne_nil _ hw'_ne]; exact hx)
      ⟨⟨j', hj'_rel⟩, ⟨⟨w', hw'_alt.1⟩, hQ_start,
        (GlassPath.length_mk w' hw'_alt.1).trans hw'_len, hj'_last⟩⟩
  let bwd : (Σ j' : {j' : Fin n // if Even m then j' < j else j < j'}, PredType j') →
      {P : GlassPath n //
        P.StartsAtFirstPlate ∧ P.length = m + 1 ∧ P.plates.getLast? = some j} :=
    fun ⟨⟨j', hj'⟩, ⟨Q, hQs, hQlen, hQlast⟩⟩ ↦
      have hQne : Q.plates ≠ [] := fun h ↦ by simp [h] at hQlast
      have hQlen' : Q.plates.length = m := Q.length_def.symm.trans hQlen
      have halt : IsAlternatingWord (Q.plates ++ [j]) := by
        rw [isAlternatingWord_concat_iff]
        refine ⟨Q.isAlternating, fun a ha ↦ ?_⟩
        rw [hQlast, Option.mem_def, Option.some.injEq] at ha; subst ha
        simpa [hQlen'] using hj'
      have hP_start : (GlassPath.mk (Q.plates ++ [j]) halt).StartsAtFirstPlate :=
        (GlassPath.startsAtFirstPlate_mk _ _).mpr fun x hx ↦ by
          rw [GlassPath.startsAtFirstPlate_def] at hQs
          simp only [List.head?_append_of_ne_nil _ hQne] at hx; exact hQs x hx
      ⟨⟨Q.plates ++ [j], halt⟩, hP_start, by simp [GlassPath.length_def, hQlen'], by simp⟩
  have e : {P : GlassPath n //
      P.StartsAtFirstPlate ∧ P.length = m + 1 ∧ P.plates.getLast? = some j} ≃
      Σ j' : {j' : Fin n // if Even m then j' < j else j < j'}, PredType j' :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun ⟨P, _, _, hlast⟩ ↦ by
        apply Subtype.ext; apply GlassPath.ext
        have hne : P.plates ≠ [] := fun h ↦ by simp [h] at hlast
        have hb : P.plates.getLast hne = j :=
          Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
        change P.plates.dropLast ++ [j] = P.plates
        rw [← hb]; exact List.dropLast_append_getLast hne
      right_inv := fun x ↦ by
        rcases x with ⟨⟨j', hj'⟩, ⟨Q, hQs, hQlen, hQlast⟩⟩
        have hdrop : (bwd ⟨⟨j', hj'⟩, ⟨Q, hQs, hQlen, hQlast⟩⟩).1.plates.dropLast = Q.plates :=
          List.dropLast_concat
        have hf1 : (fwd (bwd ⟨⟨j', hj'⟩, ⟨Q, hQs, hQlen, hQlast⟩⟩)).1 = ⟨j', hj'⟩ := by
          apply Subtype.ext
          have h1 :
              (bwd ⟨⟨j', hj'⟩, ⟨Q, hQs, hQlen, hQlast⟩⟩).1.plates.dropLast.getLast? =
                some (fwd (bwd ⟨⟨j', hj'⟩, ⟨Q, hQs, hQlen, hQlast⟩⟩)).1.1 :=
            List.getLast?_eq_some_getLast _
          have h2 : Q.plates.getLast? =
              some (fwd (bwd ⟨⟨j', hj'⟩, ⟨Q, hQs, hQlen, hQlast⟩⟩)).1.1 := by
            simpa [hdrop] using h1
          exact Option.some.inj (h2.symm.trans hQlast)
        have hf2 : (fwd (bwd ⟨⟨j', hj'⟩, ⟨Q, hQs, hQlen, hQlast⟩⟩)).2.1 = Q :=
          GlassPath.ext hdrop
        rcases hy : fwd (bwd ⟨⟨j', hj'⟩, ⟨Q, hQs, hQlen, hQlast⟩⟩) with ⟨j1, Q1⟩
        rw [hy] at hf1 hf2
        subst hf1
        exact congr_arg (Sigma.mk _) (Subtype.ext hf2) }
  let _ := Fintype.ofFinite {j' : Fin n // if Even m then j' < j else j < j'}
  let _ (j' : {j' : Fin n // if Even m then j' < j else j < j'}) :=
    Fintype.ofFinite (PredType j')
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hcard : ∀ j' : {j' : Fin n // if Even m then j' < j else j < j'},
      Fintype.card (PredType j') = lastPlatePathCount n m j'.1 := fun j' ↦ by
    rw [lastPlatePathCount_eq_card_length, Nat.card_eq_fintype_card]
  simp_rw [hcard]; symm
  exact Finset.sum_subtype
    (Finset.univ.filter (fun j' : Fin n ↦ if Even m then j' < j else j < j'))
    (fun _ ↦ by simp) _

/-- Even-length last-plate recurrence: `a^n_{2i,j} = ∑_{j < j'} a^n_{2i - 1, j'}` for `i ≥ 1`. -/
theorem lastPlatePathCount_even {n i : ℕ} (hi : 1 ≤ i) (j : Fin n) :
    lastPlatePathCount n (2 * i) j =
      ∑ j' : Fin n with j < j', lastPlatePathCount n (2 * i - 1) j' := by
  have hm : 2 * i = (2 * i - 1) + 1 := by omega
  have hodd : ¬ Even (2 * i - 1) := by rintro ⟨r, hr⟩; omega
  rw [hm, lastPlatePathCount_succ (by omega)]; simp [hodd]

/-- Odd-length last-plate recurrence: `a^n_{2i + 1, j} = ∑_{j' < j} a^n_{2i, j'}` for `i ≥ 1`. -/
theorem lastPlatePathCount_odd {n i : ℕ} (hi : 1 ≤ i) (j : Fin n) :
    lastPlatePathCount n (2 * i + 1) j =
      ∑ j' : Fin n with j' < j, lastPlatePathCount n (2 * i) j' := by
  have hev : Even (2 * i) := ⟨i, by omega⟩
  rw [lastPlatePathCount_succ (by omega)]; simp [hev]

/-- Base value of `lastPlatePathCount` at `m = 1`: `1` if `0 < j.val`, and `0` at plate `0`. -/
theorem lastPlatePathCount_one (n : ℕ) (j : Fin n) :
    lastPlatePathCount n 1 j = if 0 < j.val then 1 else 0 := by
  rw [lastPlatePathCount_eq_card_length]
  split_ifs with hj
  · have _ : Unique {P : GlassPath n //
        P.StartsAtFirstPlate ∧ P.length = 1 ∧ P.plates.getLast? = some j} :=
      { default := ⟨GlassPath.singleton j, by simp [hj], GlassPath.length_singleton j, by simp⟩
        uniq := fun ⟨P, _, hlen, hlast⟩ ↦ by
          apply Subtype.ext; apply GlassPath.ext
          cases hw : P.plates with
          | nil => simp [GlassPath.length_def, hw] at hlen
          | cons a rest =>
            cases rest with
            | nil =>
              simp only [hw, List.getLast?_singleton, Option.some.injEq] at hlast
              simp [hlast]
            | cons b tail => simp [GlassPath.length_def, hw] at hlen }
    exact Nat.card_unique
  · refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨P, hs, hlen, hlast⟩ ↦ hj ?_⟩)
    cases hw : P.plates with
    | nil => simp [GlassPath.length_def, hw] at hlen
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [hw, List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast; exact (GlassPath.startsAtFirstPlate_def P).mp hs a (by simp [hw])
      | cons b tail => simp [GlassPath.length_def, hw] at hlen

/-- Base value of `lastPlatePathCount` at `m = 2`: `n - 1 - j.val` for every `j : Fin n`. -/
theorem lastPlatePathCount_two (n : ℕ) (j : Fin n) :
    lastPlatePathCount n 2 j = n - 1 - j.val := by
  have h2 := lastPlatePathCount_even (n := n) (i := 1) le_rfl j
  simp only [Nat.mul_one] at h2; rw [h2]
  have h1 : ∀ j' ∈ Finset.univ.filter (fun j' : Fin n ↦ j < j'),
      lastPlatePathCount n 1 j' = 1 := fun j' hj' ↦ by
    rw [Finset.mem_filter] at hj'
    have hpos : 0 < j'.val := Nat.lt_of_le_of_lt (Nat.zero_le j.val) hj'.2
    simp [lastPlatePathCount_one, hpos]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hbij : (Finset.univ.filter (fun j' : Fin n ↦ j < j')).card =
      (Finset.range (n - 1 - j.val)).card := by
    refine Finset.card_bij (fun j' _ ↦ j'.val - j.val - 1) ?_ ?_ ?_
    · intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj'
      simp only [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj₁ hj₂
      exact Fin.ext (by omega)
    · intro k hk; rw [Finset.mem_range] at hk
      refine ⟨⟨j.val + 1 + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Fin.lt_def]; dsimp; omega
      · dsimp; omega
  simpa using hbij

/-- Auxiliary integer sequence `a_ℓ` appearing in the closed form of `a^n_{m,j}`, defined by
`a_0 = 1` and `a_ℓ = ∑_{i=1}^ℓ (-1)^{i + 1} C(n + i - 1, 2i) a_{ℓ - i}` for `ℓ ≥ 1`. -/
def sec2AuxSeq (n : ℕ) : ℕ → ℤ
  | 0 => 1
  | ℓ + 1 =>
    (Finset.Icc 1 (ℓ + 1)).attach.sum fun ⟨i, hi⟩ ↦
      have : ℓ + 1 - i < ℓ + 1 := by have := (Finset.mem_Icc.mp hi).1; omega
      (-1 : ℤ) ^ (i + 1) * (Nat.choose (n + i - 1) (2 * i) : ℤ) *
        sec2AuxSeq n (ℓ + 1 - i)

@[simp, grind =]
lemma sec2AuxSeq_zero (n : ℕ) : sec2AuxSeq n 0 = 1 := by simp [sec2AuxSeq]

@[simp, grind =]
lemma sec2AuxSeq_succ (n ℓ : ℕ) :
    sec2AuxSeq n (ℓ + 1) =
      ∑ i ∈ Finset.Icc 1 (ℓ + 1),
        (-1 : ℤ) ^ (i + 1) * (Nat.choose (n + i - 1) (2 * i) : ℤ) *
          sec2AuxSeq n (ℓ + 1 - i) := by
  rw [sec2AuxSeq]
  exact Finset.sum_attach (Finset.Icc 1 (ℓ + 1))
    (fun i ↦ (-1 : ℤ) ^ (i + 1) * (Nat.choose (n + i - 1) (2 * i) : ℤ) *
      sec2AuxSeq n (ℓ + 1 - i))

lemma sec2AuxSeq_pos (n : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    sec2AuxSeq n ℓ =
      ∑ i ∈ Finset.Icc 1 ℓ,
        (-1 : ℤ) ^ (i + 1) * (Nat.choose (n + i - 1) (2 * i) : ℤ) *
          sec2AuxSeq n (ℓ - i) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  exact sec2AuxSeq_succ n k

/-- Boundary counterexample at `(m, j) = (1, ⟨0, _⟩)`: no path starting at the first plate can
have its first (and only) reflection at the first plate, so `lastPlatePathCount n 1 ⟨0, _⟩ = 0`,
whereas the unguarded closed-form expression evaluates to `1`. -/
theorem lastPlatePathCount_one_firstPlate_counterexample {n : ℕ} (hn : 2 ≤ n) :
    (lastPlatePathCount n 1 ⟨0, by omega⟩ : ℤ) = 0 ∧
      (∑ ℓ ∈ Finset.range ((1 - 1) / 2 + 1),
        (-1 : ℤ) ^ (ℓ + (1 - 1) / 2) * sec2AuxSeq n ℓ *
          (Nat.choose (n - 1 - 0 + (1 - 1) / 2 - ℓ) (1 - 1 - 2 * ℓ) : ℤ)) = 1 :=
  ⟨by simp [lastPlatePathCount_one], by simp⟩

private lemma hockey_stick (M K : ℕ) :
    (∑ t ∈ Finset.range M, Nat.choose t K) = Nat.choose M (K + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, add_comm, ← Nat.choose_succ_succ]

private lemma sum_gt_choose_even {n : ℕ} (j : Fin n) (d : ℕ) :
    (∑ j' : Fin n with j < j', Nat.choose (n - 1 - j'.val + d) (2 * d)) =
      Nat.choose (n - 1 - j.val + d) (2 * d + 1) := by
  have hbij : (∑ j' : Fin n with j < j', Nat.choose (n - 1 - j'.val + d) (2 * d)) =
      ∑ s ∈ Finset.range (n - 1 - j.val), Nat.choose (s + d) (2 * d) := by
    refine Finset.sum_bij (fun j' _ ↦ n - 1 - j'.val) ?_ ?_ ?_ ?_
    · intro j' hj'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj'
      simp only [Finset.mem_range]; omega
    · intro j₁ _ j₂ _ heq; exact Fin.ext (by omega)
    · intro s hs; rw [Finset.mem_range] at hs
      refine ⟨⟨n - 1 - s, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
    · intro _ _; rfl
  rw [hbij, ← hockey_stick, show n - 1 - j.val + d = d + (n - 1 - j.val) by omega,
    Finset.sum_range_add]
  have hzero : (∑ x ∈ Finset.range d, Nat.choose x (2 * d)) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hx; omega)
  rw [hzero, zero_add]
  exact Finset.sum_congr rfl fun s _ ↦ congr_arg (Nat.choose · (2 * d)) (add_comm s d)

private lemma sum_lt_choose_odd {n : ℕ} (j : Fin n) (d : ℕ) :
    (∑ j' : Fin n with j' < j, (Nat.choose (n - 1 - j'.val + d) (2 * d + 1) : ℤ)) =
      (Nat.choose (n + d) (2 * d + 2) : ℤ) -
        (Nat.choose (n - j.val + d) (2 * d + 2) : ℤ) := by
  have hbij : (∑ j' : Fin n with j' < j, Nat.choose (n - 1 - j'.val + d) (2 * d + 1)) =
      ∑ p ∈ Finset.range j.val, Nat.choose (n - j.val + d + p) (2 * d + 1) := by
    refine Finset.sum_bij (fun j' _ ↦ j.val - 1 - j'.val) ?_ ?_ ?_ ?_
    · intro j' hj'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj'
      simp only [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj₁ hj₂
      exact Fin.ext (by omega)
    · intro p hp; rw [Finset.mem_range] at hp
      refine ⟨⟨j.val - 1 - p, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
    · intro j' hj'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj'
      congr 1; omega
  have hadd : (n - j.val + d) + j.val = n + d := by omega
  have hfull := hockey_stick ((n - j.val + d) + j.val) (2 * d + 1)
  rw [Finset.sum_range_add, hockey_stick, hadd] at hfull
  have hnat : (∑ j' : Fin n with j' < j, Nat.choose (n - 1 - j'.val + d) (2 * d + 1)) +
      Nat.choose (n - j.val + d) (2 * d + 2) = Nat.choose (n + d) (2 * d + 2) := by
    rw [hbij, ← hfull, add_comm]
  have hz : ((∑ j' : Fin n with j' < j, Nat.choose (n - 1 - j'.val + d) (2 * d + 1) : ℕ) : ℤ) +
      (Nat.choose (n - j.val + d) (2 * d + 2) : ℤ) = (Nat.choose (n + d) (2 * d + 2) : ℤ) := by
    exact_mod_cast hnat
  push_cast at hz; linarith

private lemma lastPlatePathCount_closed_form_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∀ {m : ℕ}, 2 ≤ m → ∀ j : Fin n,
      (lastPlatePathCount n m j : ℤ) =
        ∑ ℓ ∈ Finset.range ((m - 1) / 2 + 1),
          (-1 : ℤ) ^ (ℓ + (m - 1) / 2) * sec2AuxSeq n ℓ *
            (Nat.choose (n - 1 - j.val + (m - 1) / 2 - ℓ) (m - 1 - 2 * ℓ) : ℤ) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro j; simp [lastPlatePathCount_two]
  | succ m hm ih =>
    intro j
    have hm1_sub : m + 1 - 1 = m := by omega
    rw [hm1_sub]
    rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hr2 : 2 ≤ r := by omega
      have hm_eq : m = 2 * r - 1 := by omega
      have hm1 : m + 1 = 2 * r := by omega
      rw [hm1, lastPlatePathCount_even (by omega) j, Nat.cast_sum]
      simp_rw [← hm_eq, ih]; rw [Finset.sum_comm]
      have hdiv1 : (m - 1) / 2 = r - 1 := by omega
      have hdiv2 : m / 2 = r - 1 := by omega
      have hr1 : r - 1 + 1 = r := by omega
      rw [hdiv1, hdiv2, hr1]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_range] at hℓ; rw [← Finset.mul_sum]; congr 1
      have hd1 : ∀ j' : Fin n,
          n - 1 - j'.val + (r - 1) - ℓ = n - 1 - j'.val + (r - 1 - ℓ) := fun _ ↦ by omega
      have hd2 : m - 1 - 2 * ℓ = 2 * (r - 1 - ℓ) := by omega
      have hd3 : m - 2 * ℓ = 2 * (r - 1 - ℓ) + 1 := by omega
      simp_rw [hd1, hd2, hd3]
      exact_mod_cast sum_gt_choose_even j (r - 1 - ℓ)
    · have hr1 : 1 ≤ r := by omega
      have hm_eq : m = 2 * r := by omega
      rw [hr, lastPlatePathCount_odd hr1 j, Nat.cast_sum]
      simp_rw [← hm_eq, ih]; rw [Finset.sum_comm]
      have hdiv1 : (m - 1) / 2 = r - 1 := by omega
      have hdiv2 : m / 2 = r := by omega
      have hr_succ : r - 1 + 1 = r := by omega
      rw [hdiv1, hdiv2, hr_succ]
      have hterm : ∀ ℓ ∈ Finset.range r,
          (-1 : ℤ) ^ (ℓ + (r - 1)) * sec2AuxSeq n ℓ *
              (∑ x : Fin n with x < j,
                (Nat.choose (n - 1 - x.val + (r - 1) - ℓ) (m - 1 - 2 * ℓ) : ℤ)) =
            (-1 : ℤ) ^ (ℓ + r) * sec2AuxSeq n ℓ *
                (Nat.choose (n - 1 - j.val + r - ℓ) (m - 2 * ℓ) : ℤ) +
              (-1 : ℤ) ^ ((r - ℓ) + 1) *
                (Nat.choose (n + (r - ℓ) - 1) (2 * (r - ℓ)) : ℤ) * sec2AuxSeq n ℓ := by
        intro ℓ hℓ; rw [Finset.mem_range] at hℓ
        have hd1 : ∀ x : Fin n,
            n - 1 - x.val + (r - 1) - ℓ = n - 1 - x.val + (r - 1 - ℓ) := fun _ ↦ by omega
        have hd2 : m - 1 - 2 * ℓ = 2 * (r - 1 - ℓ) + 1 := by omega
        simp_rw [hd1, hd2]; rw [sum_lt_choose_odd j (r - 1 - ℓ)]
        have hc1 : n + (r - 1 - ℓ) = n + (r - ℓ) - 1 := by omega
        have hc2 : 2 * (r - 1 - ℓ) + 2 = 2 * (r - ℓ) := by omega
        have hc3 : n - j.val + (r - 1 - ℓ) = n - 1 - j.val + r - ℓ := by omega
        have hc4 : 2 * (r - ℓ) = m - 2 * ℓ := by omega
        rw [hc1, hc2, hc3]
        have hsgn1 : (-1 : ℤ) ^ (ℓ + r) = -((-1 : ℤ) ^ (ℓ + (r - 1))) := by
          rw [show ℓ + r = (ℓ + (r - 1)) + 1 by omega, pow_succ]; ring
        have hsgn2 : (-1 : ℤ) ^ (ℓ + (r - 1)) = (-1 : ℤ) ^ ((r - ℓ) + 1) := by
          have hmul : (-1 : ℤ) ^ (ℓ + (r - 1)) * (-1 : ℤ) ^ ((r - ℓ) + 1) = 1 := by
            rw [← pow_add, show (ℓ + (r - 1)) + ((r - ℓ) + 1) = 2 * r by omega, pow_mul]; norm_num
          have hsq : (-1 : ℤ) ^ ((r - ℓ) + 1) * (-1 : ℤ) ^ ((r - ℓ) + 1) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          linear_combination (-1 : ℤ) ^ ((r - ℓ) + 1) * hmul - (-1 : ℤ) ^ (ℓ + (r - 1)) * hsq
        rw [hsgn1, hsgn2, ← hc4]; ring
      simp_rw [← Finset.mul_sum]; rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have haux :
          (∑ ℓ ∈ Finset.range r,
            (-1 : ℤ) ^ ((r - ℓ) + 1) *
              (Nat.choose (n + (r - ℓ) - 1) (2 * (r - ℓ)) : ℤ) * sec2AuxSeq n ℓ) =
            sec2AuxSeq n r := by
        rw [sec2AuxSeq_pos n hr1]
        refine Finset.sum_bij (fun ℓ _ ↦ r - ℓ) ?_ ?_ ?_ ?_
        · intro ℓ hℓ; rw [Finset.mem_range] at hℓ; rw [Finset.mem_Icc]; omega
        · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq; rw [Finset.mem_range] at hℓ₁ hℓ₂; omega
        · intro i hi; rw [Finset.mem_Icc] at hi
          exact ⟨r - i, Finset.mem_range.mpr (by omega), by omega⟩
        · intro ℓ hℓ; rw [Finset.mem_range] at hℓ
          rw [show r - (r - ℓ) = ℓ by omega]
      rw [haux, Finset.sum_range_succ]
      have hpow : (-1 : ℤ) ^ (r + r) = 1 := by rw [← two_mul, pow_mul]; norm_num
      simp [hm_eq, hpow]

/-- Closed-form formula for `lastPlatePathCount` (`a^n_{m,j}`) for all `n ≥ 2`, `m ≥ 1`, and
`j : Fin n` excluding the boundary pair `(m, j.val) = (1, 0)`. -/
theorem lastPlatePathCount_closed_form {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (j : Fin n)
    (hmj : m ≠ 1 ∨ j.val ≠ 0) :
    (lastPlatePathCount n m j : ℤ) =
      ∑ ℓ ∈ Finset.range ((m - 1) / 2 + 1),
        (-1 : ℤ) ^ (ℓ + (m - 1) / 2) * sec2AuxSeq n ℓ *
          (Nat.choose (n - 1 - j.val + (m - 1) / 2 - ℓ) (m - 1 - 2 * ℓ) : ℤ) := by
  by_cases hm1 : m = 1
  · subst hm1
    have hj0 : 0 < j.val := by
      rcases hmj with h | h
      · exact absurd rfl h
      · exact Nat.pos_of_ne_zero h
    simp [lastPlatePathCount_one, hj0]
  · exact lastPlatePathCount_closed_form_of_two_le hn (by omega) j

end Papers.arxiv_2106_06864

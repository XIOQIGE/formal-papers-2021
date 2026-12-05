module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Raja, Sumukha Bharadwaj G V, "On the
   Hardness of the Determinant: Sum of Regular Set-Multilinear Circuits", arXiv:2109.10094,
   https://arxiv.org/abs/2109.10094. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10094.CayleyReduction
public import Papers.arxiv_2109_10094.Restriction
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Combinatorics.ErdosSzekeres
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Hardness of the Determinant for Sums of Regular Set-Multilinear Circuits

This module proves the main theorems of `arXiv:2109.10094` (*On the Hardness of the Determinant:
Sum of Regular Set-Multilinear Circuits*, by S. Raja and Sumukha Bharadwaj G V), unconditionally
under standard Lean axioms:

* **Theorem 1 (Erdős–Szekeres Theorem, `main.tex:210-212`)**: Directly recalls
  `exists_strictMonoOn_or_strictAntiOn_of_mul_lt` from
  `CslibFrontier.Foundations.Combinatorics.ErdosSzekeres`, plus the permutation square-root form
  `perm_exists_monotone_subseq`.
* **Theorem 4 (`main.tex:355-357`)**: If `DET_n` is computed by a sum of `k ≥ 1` regular
  set-multilinear circuits of inner size `s` (and total size `t`), then there exists `d` with
  `n ≤ d ^ (2 ^ (k - 1))` (`d = n ^ ε` for some `ε ≥ 1 / 2 ^ (k - 1)` when `n ≥ 1`) and a
  single regular set-multilinear circuit of `innerSize ≤ s + 1` (and `size ≤ t + 2`) computing
  `DET_d`.
* **Theorem 3 (`main.tex:325-327`)**: If `DET_n` is computed by a sum of two regular
  set-multilinear circuits of size `s`, then `PERM_{⌊√n / 2⌋}` is computed by a regular
  set-multilinear circuit of size polynomial in `n` and `s`.
* **Corollary 1 (`main.tex:391-394`)**: If `DET_n` is computed by a sum of `k ≥ 1` regular
  set-multilinear circuits of size `s`, then `PERM_{⌊n ^ (1 / 2 ^ (k - 1)) / 2⌋}` is computed by
  a regular set-multilinear circuit of size polynomial in `n` and `s`.
* **VP Complexity Implication (`main.tex:115, 397`)**: If `detFamily K` is computed by a
  polynomial-size family of sums of a constant number `k ≥ 1` of regular set-multilinear
  circuits, then `permFamily K ∈ VP K`.
* **Non-vacuity witnesses**: Explicit non-degenerate witnesses over `ℚ` inhabiting all hypotheses
  of Theorem 2 (Theorem 10 of [AS10]), Theorem 3, Theorem 4, and Corollary 1.

## Main results

* `Papers.arxiv_2109_10094.erdos_szekeres`: Erdős–Szekeres theorem (`main.tex:210-212`).
* `Papers.arxiv_2109_10094.theorem4_sum_of_k_regular_det`,
  `Papers.arxiv_2109_10094.theorem4_sum_of_k_regular_det_real`: Theorem 4 (`main.tex:355-357`).
* `Papers.arxiv_2109_10094.theorem3_sum_of_two_regular_det_to_perm`: Theorem 3
  (`main.tex:325-327`).
* `Papers.arxiv_2109_10094.corollary1_sum_of_k_regular_det_to_perm`: Corollary 1
  (`main.tex:391-394`).
* `Papers.arxiv_2109_10094.permFamily_mem_VP_of_sum_regular_det`: `VP` consequence for constant
  `k`.
* `Papers.arxiv_2109_10094.nonvacuity_two_regular_det`,
  `Papers.arxiv_2109_10094.nonvacuity_cayleyDet_circuit`: concrete joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2109_10094

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Erdős–Szekeres Theorem (Theorem 1, `main.tex:210-212`) -/

section ErdosSzekeres

/-- **Theorem 1 (Erdős–Szekeres Theorem, [ES35], `main.tex:210-212`)**: Every injective sequence of
integers of length at least `n ^ 2 + 1` has a strictly increasing or strictly decreasing
subsequence of length `n + 1`. -/
theorem erdos_szekeres {n m : ℕ} (hm : n ^ 2 + 1 ≤ m) {S : Fin m → ℤ}
    (hS : Function.Injective S) :
    (∃ t : Finset (Fin m), t.card = n + 1 ∧ StrictMonoOn S t) ∨
      ∃ t : Finset (Fin m), t.card = n + 1 ∧ StrictAntiOn S t := by
  have hlt : n * n < m := by nlinarith
  rcases exists_strictMonoOn_or_strictAntiOn_of_mul_lt hS hlt with ⟨t, ht, hmono⟩ | ⟨t, ht, hanti⟩
  · obtain ⟨t', ht'sub, ht'card⟩ := Finset.exists_subset_card_eq ht
    exact Or.inl ⟨t', ht'card, hmono.mono (Finset.coe_subset.mpr ht'sub)⟩
  · obtain ⟨t', ht'sub, ht'card⟩ := Finset.exists_subset_card_eq ht
    exact Or.inr ⟨t', ht'card, hanti.mono (Finset.coe_subset.mpr ht'sub)⟩

/-- Square-root Erdős–Szekeres lemma for permutations: every permutation `σ ∈ S_n` (`n ≥ 1`) has
a nonempty monotone subsequence on a set `P` of positions with `n ≤ P.card ^ 2`. -/
theorem perm_exists_monotone_subseq {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    ∃ P : Finset (Fin n), P.Nonempty ∧ n ≤ P.card ^ 2 ∧
      (StrictMonoOn σ (P : Set (Fin n)) ∨ StrictAntiOn σ (P : Set (Fin n))) := by
  let r := Nat.sqrt (n - 1)
  have hmul : r * r < n := by
    have hsq : r * r ≤ n - 1 := Nat.sqrt_le (n - 1)
    omega
  have hge : n ≤ (r + 1) ^ 2 := by
    have hlt : n - 1 < (r + 1) * (r + 1) := Nat.lt_succ_sqrt (n - 1)
    have hle : n ≤ (r + 1) * (r + 1) := by omega
    simpa [sq] using hle
  rcases exists_strictMonoOn_or_strictAntiOn_of_mul_lt σ.injective hmul with
    ⟨P, hP, hmono⟩ | ⟨P, hP, hanti⟩
  · refine ⟨P, Finset.card_pos.mp (by omega), ?_, Or.inl hmono⟩
    exact hge.trans (Nat.pow_le_pow_left hP 2)
  · refine ⟨P, Finset.card_pos.mp (by omega), ?_, Or.inr hanti⟩
    exact hge.trans (Nat.pow_le_pow_left hP 2)

end ErdosSzekeres

/-! ### Theorem 4: Collapsing a Sum of `k` Regular Set-Multilinear Circuits (`main.tex:355-357`) -/

section Theorem3

variable {K : Type*} [CommRing K]

/-- Evaluate an `Option (RegularCircuit K d)` to its polynomial (`none ↦ 0`). -/
private noncomputable def optRegularPoly {d : ℕ} :
    Option (RegularCircuit K d) → MvPolynomial (Fin (d * d)) K
  | none => 0
  | some C => C.circuit.polynomial 0

/-- Restrict a family of `k` optional regular circuits to a nonempty subset `A : Finset (Fin d)`. -/
private theorem restrictOptFamily {d k : ℕ} (Cs : Fin k → Option (RegularCircuit K d))
    (A : Finset (Fin d)) (hA : A.Nonempty) :
    ∃ Cs' : Fin k → Option (RegularCircuit K A.card),
      (∑ r : Fin k, optRegularPoly (Cs' r) =
        projection (submatrixSubst K A) (∑ r : Fin k, optRegularPoly (Cs r))) ∧
      (∀ r C', Cs' r = some C' → ∃ C, Cs r = some C ∧
        C'.perm = inducedPerm C.perm A ∧
        C'.circuit.size ≤ C.circuit.size ∧
        C'.circuit.innerSize ≤ C.circuit.innerSize) := by
  have hstep : ∀ r : Fin k, ∃ C'? : Option (RegularCircuit K A.card),
      optRegularPoly C'? = projection (submatrixSubst K A) (optRegularPoly (Cs r)) ∧
      (∀ C', C'? = some C' → ∃ C, Cs r = some C ∧
        C'.perm = inducedPerm C.perm A ∧
        C'.circuit.size ≤ C.circuit.size ∧
        C'.circuit.innerSize ≤ C.circuit.innerSize) := by
    intro r
    cases hr : Cs r with
    | none =>
      exact ⟨none, by simp [optRegularPoly], fun _ h ↦ nomatch h⟩
    | some C =>
      obtain ⟨C'?, hC'?⟩ := restrictRegularCircuit C A hA
      cases C'? with
      | none =>
        exact ⟨none, by simp [optRegularPoly, hC'?], fun _ h ↦ nomatch h⟩
      | some C' =>
        rcases hC'? with ⟨hp, hpoly, hsize, hinner⟩
        exact ⟨some C', hpoly, fun _ h ↦ by
          obtain rfl := Option.some.inj h
          exact ⟨C, rfl, hp, hsize, hinner⟩⟩
  choose Cs' hpoly hrel using hstep
  refine ⟨Cs', ?_, hrel⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ hpoly r

/-- Inductive loop of Theorem 3 (`main.tex:365-386`): after `m` iterations (`m < k`), we have a
degree `d` with `n ≤ d ^ (2 ^ m)` and `d ≤ n`, and `k` optional regular circuits whose first
`m + 1` components all have permutation `1`, summing to `s • DET_d`, with no size increase. -/
private theorem collapse_loop {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Cs₀ : Fin k → RegularCircuit K n) (s : ℤˣ)
    (h0_perm : (Cs₀ ⟨0, hk⟩).perm = 1)
    (hdet : ∑ r : Fin k, (Cs₀ r).circuit.polynomial 0 = s • (genericMatrix K n).det) :
    ∀ m : ℕ, m < k →
      ∃ (d : ℕ) (Cs : Fin k → Option (RegularCircuit K d)),
        1 ≤ d ∧ d ≤ n ∧ n ≤ d ^ (2 ^ m) ∧
        (∑ r : Fin k, optRegularPoly (Cs r) = s • (genericMatrix K d).det) ∧
        (∀ r : Fin k, r.val ≤ m → ∀ C, Cs r = some C → C.perm = 1) ∧
        (∀ r : Fin k, ∀ C, Cs r = some C →
          C.circuit.size ≤ (Cs₀ r).circuit.size ∧
          C.circuit.innerSize ≤ (Cs₀ r).circuit.innerSize)
  | 0, _ => by
    refine ⟨n, fun r ↦ some (Cs₀ r), hn, le_rfl, by simp, ?_, ?_, ?_⟩
    · simpa [optRegularPoly] using hdet
    · intro r hr C hC
      obtain rfl := Option.some.inj hC
      have hr0 : r = ⟨0, hk⟩ := Fin.ext (by change r.val = 0; omega)
      rw [hr0]
      exact h0_perm
    · intro r C hC
      obtain rfl := Option.some.inj hC
      exact ⟨le_rfl, le_rfl⟩
  | m + 1, hm => by
    obtain ⟨d, Cs, hd, hdn, hpow, hsum, hident, hsz⟩ :=
      collapse_loop hn hk Cs₀ s h0_perm hdet m (by omega)
    let r_next : Fin k := ⟨m + 1, hm⟩
    cases hnext : Cs r_next with
    | none =>
      refine ⟨d, Cs, hd, hdn, ?_, hsum, ?_, hsz⟩
      · have hsq : d ^ (2 ^ m) ≤ (d ^ (2 ^ m)) ^ 2 := by
          have hpos : 1 ≤ d ^ (2 ^ m) := Nat.one_le_pow _ _ hd
          nlinarith
        calc n ≤ d ^ (2 ^ m) := hpow
          _ ≤ (d ^ (2 ^ m)) ^ 2 := hsq
          _ = d ^ (2 ^ (m + 1)) := by rw [← pow_mul, pow_succ]
      · intro r hr C hC
        rcases Nat.lt_or_eq_of_le hr with hlt | heq
        · exact hident r (by omega) C hC
        · have hreq : r = r_next := Fin.ext heq
          rw [hreq, hnext] at hC
          nomatch hC
    | some C_next =>
      obtain ⟨P, hPne, hPsq, hmono | hanti⟩ := perm_exists_monotone_subseq hd C_next.perm
      · -- Case 1: strictly increasing subsequence on `P`.
        let A : Finset (Fin d) := P.image C_next.perm
        have hAcard : A.card = P.card :=
          Finset.card_image_of_injective P C_next.perm.injective
        have hAne : A.Nonempty := hPne.image _
        have hPeq : activePositions C_next.perm A = P := by
          ext p
          simp only [mem_activePositions, A, Finset.mem_image]
          constructor
          · rintro ⟨q, hq, hqp⟩
            rwa [← C_next.perm.injective hqp]
          · intro hp
            exact ⟨p, hp, rfl⟩
        obtain ⟨Cs', hsum', hrel'⟩ := restrictOptFamily Cs A hAne
        refine ⟨A.card, Cs', Finset.card_pos.mpr hAne,
          ((Finset.card_le_univ A).trans_eq (Fintype.card_fin d)).trans hdn, ?_, ?_, ?_, ?_⟩
        · calc n ≤ d ^ (2 ^ m) := hpow
            _ ≤ (A.card ^ 2) ^ (2 ^ m) := Nat.pow_le_pow_left (hAcard ▸ hPsq) _
            _ = A.card ^ (2 ^ (m + 1)) := by rw [← pow_mul, mul_comm, pow_succ]
        · rw [hsum', hsum, Units.smul_def, Units.smul_def, map_zsmul,
            projection_submatrixSubst_det]
        · intro r hr C' hC'
          obtain ⟨C, hCs_r, hC'perm, _, _⟩ := hrel' r C' hC'
          rcases Nat.lt_or_eq_of_le hr with hlt | heq
          · have hC1 := hident r (by omega) C hCs_r
            rw [hC'perm, hC1, inducedPerm_one]
          · have hreq : r = r_next := Fin.ext heq
            rw [hreq, hnext] at hCs_r
            obtain rfl := Option.some.inj hCs_r
            rw [hC'perm]
            exact inducedPerm_eq_one_of_strictMonoOn C_next.perm A (hPeq.symm ▸ hmono)
        · intro r C' hC'
          obtain ⟨C, hCs_r, _, h1, h2⟩ := hrel' r C' hC'
          obtain ⟨h3, h4⟩ := hsz r C hCs_r
          exact ⟨h1.trans h3, h2.trans h4⟩
      · -- Case 2: strictly decreasing subsequence on `P`; reverse `C_next` via Lemma 1.
        obtain ⟨C_rev, hrev_perm, hrev_poly, hrev_size, hrev_inner⟩ := reversal_lemma C_next
        let Cs_mid : Fin k → Option (RegularCircuit K d) :=
          fun r ↦ if r = r_next then some C_rev else Cs r
        have hsum_mid : ∑ r : Fin k, optRegularPoly (Cs_mid r) = s • (genericMatrix K d).det := by
          rw [← hsum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hr : r = r_next
          · subst hr
            simp [Cs_mid, hnext, optRegularPoly, hrev_poly]
          · simp [Cs_mid, hr]
        let P_rev : Finset (Fin d) := P.image Fin.rev
        have hPrev_card : P_rev.card = P.card :=
          Finset.card_image_of_injective P Fin.rev_injective
        have hPrev_ne : P_rev.Nonempty := hPne.image _
        have hmono_rev : StrictMonoOn C_rev.perm (P_rev : Set (Fin d)) := by
          intro q₁ hq₁ q₂ hq₂ hlt
          simp only [P_rev, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hq₁ hq₂
          obtain ⟨p₁, hp₁, rfl⟩ := hq₁
          obtain ⟨p₂, hp₂, rfl⟩ := hq₂
          rw [hrev_perm, RegInterval.revPerm_apply, RegInterval.revPerm_apply, Fin.rev_rev,
            Fin.rev_rev]
          exact hanti hp₂ hp₁ (Fin.rev_lt_rev.mp hlt)
        let A : Finset (Fin d) := P_rev.image C_rev.perm
        have hAcard : A.card = P.card :=
          (Finset.card_image_of_injective P_rev C_rev.perm.injective).trans hPrev_card
        have hAne : A.Nonempty := hPrev_ne.image _
        have hPeq : activePositions C_rev.perm A = P_rev := by
          ext p
          simp only [mem_activePositions, A, Finset.mem_image]
          constructor
          · rintro ⟨q, hq, hqp⟩
            rwa [← C_rev.perm.injective hqp]
          · intro hp
            exact ⟨p, hp, rfl⟩
        obtain ⟨Cs', hsum', hrel'⟩ := restrictOptFamily Cs_mid A hAne
        refine ⟨A.card, Cs', Finset.card_pos.mpr hAne,
          ((Finset.card_le_univ A).trans_eq (Fintype.card_fin d)).trans hdn, ?_, ?_, ?_, ?_⟩
        · calc n ≤ d ^ (2 ^ m) := hpow
            _ ≤ (A.card ^ 2) ^ (2 ^ m) := Nat.pow_le_pow_left (hAcard ▸ hPsq) _
            _ = A.card ^ (2 ^ (m + 1)) := by rw [← pow_mul, mul_comm, pow_succ]
        · rw [hsum', hsum_mid, Units.smul_def, Units.smul_def, map_zsmul,
            projection_submatrixSubst_det]
        · intro r hr C' hC'
          obtain ⟨C, hCs_r, hC'perm, _, _⟩ := hrel' r C' hC'
          rcases Nat.lt_or_eq_of_le hr with hlt | heq
          · have hne : r ≠ r_next := fun h ↦ by
              have := congrArg Fin.val h; dsimp only [r_next] at this; omega
            simp only [Cs_mid, ite_eq_right hne] at hCs_r
            have hC1 := hident r (by omega) C hCs_r
            rw [hC'perm, hC1, inducedPerm_one]
          · have hreq : r = r_next := Fin.ext heq
            subst hreq
            simp only [Cs_mid, ite_eq_left rfl, Option.some.injEq] at hCs_r
            subst hCs_r
            rw [hC'perm]
            exact inducedPerm_eq_one_of_strictMonoOn C_rev.perm A (hPeq.symm ▸ hmono_rev)
        · intro r C' hC'
          obtain ⟨C, hCs_r, _, h1, h2⟩ := hrel' r C' hC'
          by_cases hr : r = r_next
          · subst hr
            simp only [Cs_mid, ite_eq_left rfl, Option.some.injEq] at hCs_r
            subst hCs_r
            obtain ⟨h3, h4⟩ := hsz r_next C_next hnext
            exact ⟨h1.trans (hrev_size.le.trans h3), h2.trans (hrev_inner.le.trans h4)⟩
          · simp only [Cs_mid, ite_eq_right hr] at hCs_r
            obtain ⟨h3, h4⟩ := hsz r C hCs_r
            exact ⟨h1.trans h3, h2.trans h4⟩

private theorem filterMap_id_sum_poly {d : ℕ} (l : List (Option (RegularCircuit K d))) :
    ((l.filterMap id).map fun c ↦ c.circuit.polynomial 0).sum =
      (l.map optRegularPoly).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | none =>
      rw [List.filterMap_cons_none (f := id) rfl]
      simp only [List.map_cons, List.sum_cons, optRegularPoly, zero_add, ih]
    | some C =>
      rw [List.filterMap_cons_some (f := id) rfl]
      simp only [List.map_cons, List.sum_cons, optRegularPoly, ih]

private theorem filterMap_id_length_le {α : Type*} (l : List (Option α)) :
    (l.filterMap id).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | none =>
      rw [List.filterMap_cons_none (f := id) rfl]
      simp only [List.length_cons]
      omega
    | some a =>
      rw [List.filterMap_cons_some (f := id) rfl]
      simp only [List.length_cons]
      omega

private theorem filterMap_id_sum_le {α : Type*} (f : α → ℕ) (g : Option α → ℕ)
    (hfg : ∀ a, f a ≤ g (some a)) (l : List (Option α)) :
    ((l.filterMap id).map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | none =>
      rw [List.filterMap_cons_none (f := id) rfl]
      simp only [List.map_cons, List.sum_cons]
      omega
    | some a =>
      rw [List.filterMap_cons_some (f := id) rfl]
      simp only [List.map_cons, List.sum_cons]
      have ha := hfg a
      omega

/-- **Theorem 4 (`main.tex:355-357`)**: If `DET_n` is computed by a sum of `k ≥ 1` regular
set-multilinear circuits of inner size `s = sumInnerSize Cs` (and total size `t = sumTotalSize Cs`),
then there exists `d` with `n ≤ d ^ (2 ^ (k - 1))` and `d ≤ n`, and a single regular
set-multilinear circuit `C'` w.r.t. `1 ∈ S_d` computing `DET_d` with `C'.circuit.innerSize ≤ s + 1`
and `C'.circuit.size ≤ t + 2`. -/
theorem theorem4_sum_of_k_regular_det {n k : ℕ} (hk : 1 ≤ k) (Cs : Fin k → RegularCircuit K n)
    (hdet : ∑ r : Fin k, (Cs r).circuit.polynomial 0 = (genericMatrix K n).det) :
    ∃ (d : ℕ) (C' : RegularCircuit K d),
      n ≤ d ^ (2 ^ (k - 1)) ∧ d ≤ n ∧
      C'.perm = 1 ∧
      C'.circuit.polynomial 0 = (genericMatrix K d).det ∧
      C'.circuit.innerSize ≤ sumInnerSize Cs + 1 ∧
      C'.circuit.size ≤ sumTotalSize Cs + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let p₀ : Program (arithSignature K) (0 * 0) 1 := Program.empty.gate ⟨.const 1, Fin.elim0⟩
    let c' : Circuit (arithSignature K) (0 * 0) 1 := ⟨p₀, fun _ ↦ .gate (Fin.last 0)⟩
    have hreg : IsRegularSetMultilinear (rowBlock 0) 1 c' := by
      refine ⟨isRegularProgram_gate_iff.mpr ⟨isRegularProgram_empty _ _, by simp⟩, ?_⟩
      change wireInterval (rowBlock 0) 1 p₀ (.gate (Fin.last 0)) = _
      rw [wireInterval_gate_last]
      simp
    refine ⟨0, ⟨1, c', hreg⟩, by simp, le_rfl, rfl, ?_, ?_, ?_⟩
    · rw [Circuit.polynomial, Circuit.eval]
      simp only [c', p₀, Function.comp_apply]
      rw [Program.trace_gateWire, Program.gateFunction_apply, Program.eval_gate_last]
      simp [Line.eval, arithInterpretationWith]
    · change p₀.innerGates.card ≤ _
      rw [card_innerGates_gate_const]
      simp [Program.innerGates]
    · simp [c']
  · let τ : Equiv.Perm (Fin n) := (Cs ⟨0, hk⟩).perm⁻¹
    let Cs₀ : Fin k → RegularCircuit K n := fun r ↦ (Cs r).permuteRows τ
    have h0_perm : (Cs₀ ⟨0, hk⟩).perm = 1 := by
      simp [Cs₀, τ]
    have hdet₀ : ∑ r : Fin k, (Cs₀ r).circuit.polynomial 0 =
        Equiv.Perm.sign τ • (genericMatrix K n).det :=
      composition_lemma_k_signed Cs hdet τ
    obtain ⟨d, Cs_fin, hd, hdn, hpow, hsum, hident, hsz⟩ :=
      collapse_loop hn hk Cs₀ (Equiv.Perm.sign τ) h0_perm hdet₀ (k - 1) (by omega)
    let L : List (RegularCircuit K d) := (List.ofFn Cs_fin).filterMap id
    have hL_poly : (L.map fun c ↦ c.circuit.polynomial 0).sum =
        Equiv.Perm.sign τ • (genericMatrix K d).det := by
      rw [filterMap_id_sum_poly]
      have hlist : (List.ofFn Cs_fin).map optRegularPoly =
          List.ofFn (fun r : Fin k ↦ optRegularPoly (Cs_fin r)) := by
        rw [List.map_ofFn]; rfl
      rw [hlist, List.sum_ofFn, hsum]
    have hL_len : L.length ≤ k := by
      calc L.length ≤ (List.ofFn Cs_fin).length := filterMap_id_length_le _
        _ = k := List.length_ofFn
    have hL_perm : ∀ C ∈ L, C.perm = 1 := by
      intro C hC
      simp only [L, List.mem_filterMap, List.mem_ofFn, id_eq] at hC
      obtain ⟨_, ⟨r, rfl⟩, hCr⟩ := hC
      exact hident r (by omega) C hCr
    have hL_size : (L.map fun c ↦ c.circuit.size).sum ≤ ∑ r : Fin k, (Cs r).circuit.size := by
      have h1 := filterMap_id_sum_le (fun c : RegularCircuit K d ↦ c.circuit.size)
        (fun opt ↦ match opt with | none => 0 | some c => c.circuit.size)
        (fun _ ↦ le_rfl) (List.ofFn Cs_fin)
      have h2 : ((List.ofFn Cs_fin).map fun opt ↦
            match opt with | none => 0 | some c => c.circuit.size).sum =
          ∑ r : Fin k, match Cs_fin r with | none => 0 | some c => c.circuit.size := by
        rw [List.map_ofFn, ← List.sum_ofFn]; rfl
      rw [h2] at h1
      refine h1.trans (Finset.sum_le_sum fun r _ ↦ ?_)
      cases hr : Cs_fin r with
      | none => exact Nat.zero_le _
      | some C => exact (hsz r C hr).1.trans (RegularCircuit.size_permuteRows τ (Cs r)).le
    have hL_inner : (L.map fun c ↦ c.circuit.innerSize).sum ≤
        ∑ r : Fin k, (Cs r).circuit.innerSize := by
      have h1 := filterMap_id_sum_le (fun c : RegularCircuit K d ↦ c.circuit.innerSize)
        (fun opt ↦ match opt with | none => 0 | some c => c.circuit.innerSize)
        (fun _ ↦ le_rfl) (List.ofFn Cs_fin)
      have h2 : ((List.ofFn Cs_fin).map fun opt ↦
            match opt with | none => 0 | some c => c.circuit.innerSize).sum =
          ∑ r : Fin k, match Cs_fin r with | none => 0 | some c => c.circuit.innerSize := by
        rw [List.map_ofFn, ← List.sum_ofFn]; rfl
      rw [h2] at h1
      refine h1.trans (Finset.sum_le_sum fun r _ ↦ ?_)
      cases hr : Cs_fin r with
      | none => exact Nat.zero_le _
      | some C => exact (hsz r C hr).2.trans (RegularCircuit.innerSize_permuteRows τ (Cs r)).le
    cases hL_empty : L with
    | nil =>
      rw [hL_empty] at hL_poly
      simp only [List.map_nil, List.sum_nil] at hL_poly
      have hdet0 : (genericMatrix K d).det = 0 := by
        have h := congrArg (Equiv.Perm.sign τ • ·) hL_poly.symm
        rwa [smul_smul, Int.units_mul_self, one_smul, smul_zero] at h
      have hsub : Subsingleton K := subsingleton_of_det_genericMatrix_eq_zero hdet0
      obtain ⟨C', h1, h3, h4⟩ := trivial_regular_circuit_of_subsingleton (K := K) d
      have hmin0 := sub_one_le_innerSize_of_regular (Cs ⟨0, hk⟩)
      have hsum_ge : (Cs ⟨0, hk⟩).circuit.innerSize ≤ sumInnerSize Cs := by
        rw [sumInnerSize_eq]
        have hle := Finset.single_le_sum (fun r _ ↦ Nat.zero_le (Cs r).circuit.innerSize)
          (Finset.mem_univ (⟨0, hk⟩ : Fin k))
        omega
      have htot_ge : (Cs ⟨0, hk⟩).circuit.size ≤ sumTotalSize Cs := by
        rw [sumTotalSize_eq]
        have hle := Finset.single_le_sum (fun r _ ↦ Nat.zero_le (Cs r).circuit.size)
          (Finset.mem_univ (⟨0, hk⟩ : Fin k))
        omega
      have hle_sz := (Cs ⟨0, hk⟩).circuit.innerSize_le_size
      exact ⟨d, C', hpow, hdn, h1, Subsingleton.elim _ _, by omega, by omega⟩
    | cons C₁ rest =>
      have hne : L ≠ [] := by rw [hL_empty]; exact List.cons_ne_nil _ _
      obtain ⟨D, hDperm, hDpoly, hDsize, hDinner⟩ := sumSamePermRegularCircuits 1 L hne hL_perm
      let s_sign := Equiv.Perm.sign τ
      let C' : RegularCircuit K d :=
        ⟨1, scaleSignCircuit s_sign D.circuit,
          isRegularSetMultilinear_scaleSignCircuit s_sign (hDperm ▸ D.isRegular)⟩
      refine ⟨d, C', hpow, hdn, rfl, ?_, ?_, ?_⟩
      · simp only [C', polynomial_scaleSignCircuit, hDpoly, hL_poly, s_sign, smul_smul,
          Int.units_mul_self, one_smul]
      · have h1 := innerSize_scaleSignCircuit_le s_sign D.circuit
        rw [sumInnerSize_eq]
        change (scaleSignCircuit s_sign D.circuit).innerSize ≤ _
        omega
      · have h1 := size_scaleSignCircuit_le s_sign D.circuit
        rw [sumTotalSize_eq]
        change (scaleSignCircuit s_sign D.circuit).size ≤ _
        omega

/-- Real-exponent form of **Theorem 4 (`main.tex:355-357`)**: for `n ≥ 1` and `k ≥ 1`,
`d = n ^ ε` for some real `ε ≥ 1 / 2 ^ (k - 1)`. -/
theorem theorem4_sum_of_k_regular_det_real {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (Cs : Fin k → RegularCircuit K n)
    (hdet : ∑ r : Fin k, (Cs r).circuit.polynomial 0 = (genericMatrix K n).det) :
    ∃ (d : ℕ) (ε : ℝ) (C' : RegularCircuit K d),
      (1 : ℝ) / 2 ^ (k - 1) ≤ ε ∧
      (d : ℝ) = (n : ℝ) ^ ε ∧
      C'.perm = 1 ∧
      C'.circuit.polynomial 0 = (genericMatrix K d).det ∧
      C'.circuit.innerSize ≤ sumInnerSize Cs + 1 ∧
      C'.circuit.size ≤ sumTotalSize Cs + 2 := by
  obtain ⟨d, C', hpow, hdn, hperm, hpoly, hinner, hsize⟩ :=
    theorem4_sum_of_k_regular_det hk Cs hdet
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hd1 : d = 1 := by
      have : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0
        have hp : 0 < 2 ^ (k - 1) := by positivity
        simp [Nat.zero_pow hp] at hpow
      omega
    subst hd1
    exact ⟨1, (1 : ℝ) / 2 ^ (k - 1), C', le_rfl, by simp, hperm, hpoly, hinner, hsize⟩
  · have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      have hp : 0 < 2 ^ (k - 1) := by positivity
      simp [Nat.zero_pow hp] at hpow
      omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hd_pos_r : (0 : ℝ) < (d : ℝ) := by positivity
    let ε : ℝ := Real.log (d : ℝ) / Real.log (n : ℝ)
    have hpow_r : (n : ℝ) ≤ (d : ℝ) ^ (2 ^ (k - 1)) := by exact_mod_cast hpow
    have hlog_le : Real.log (n : ℝ) ≤ (2 ^ (k - 1) : ℕ) * Real.log (d : ℝ) := by
      calc Real.log (n : ℝ) ≤ Real.log ((d : ℝ) ^ (2 ^ (k - 1))) :=
            Real.log_le_log hn_pos hpow_r
        _ = (2 ^ (k - 1) : ℕ) * Real.log (d : ℝ) := Real.log_pow _ _
    have hε_ge : (1 : ℝ) / 2 ^ (k - 1) ≤ ε := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
      rw [div_le_div_iff₀ h2pos hlog_n_pos, one_mul]
      simpa only [Nat.cast_pow, Nat.cast_ofNat, mul_comm] using hlog_le
    have hpow_eq : (n : ℝ) ^ ε = (d : ℝ) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_div_cancel₀ _ hlog_n_pos.ne', Real.exp_log hd_pos_r]
    exact ⟨d, ε, C', hε_ge, hpow_eq.symm, hperm, hpoly, hinner, hsize⟩

end Theorem3

/-! ### Theorem 3 (`main.tex:325-327`), Corollary 1 (`main.tex:391-394`), and `VP` Implication -/

section MainHardness

variable {K : Type*} [CommRing K]

/-- Floor arithmetic helper: if `n ≤ d ^ p` (`p > 0`), then `2 * ⌊n ^ (1 / p) / 2⌋₊ ≤ d`. -/
private theorem two_mul_floor_rpow_div_two_le {n d p : ℕ} (hp : 0 < p) (hpow : n ≤ d ^ p) :
    2 * ⌊(n : ℝ) ^ ((1 : ℝ) / (p : ℝ)) / 2⌋₊ ≤ d := by
  have hp_r : (0 : ℝ) < (p : ℝ) := by positivity
  have hrpow_le : (n : ℝ) ^ ((1 : ℝ) / (p : ℝ)) ≤ (d : ℝ) := by
    have hn_r : (n : ℝ) ≤ (d : ℝ) ^ (p : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hpow
    calc (n : ℝ) ^ ((1 : ℝ) / (p : ℝ))
        ≤ ((d : ℝ) ^ (p : ℝ)) ^ ((1 : ℝ) / (p : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn_r (by positivity)
      _ = (d : ℝ) ^ ((p : ℝ) * ((1 : ℝ) / (p : ℝ))) :=
          (Real.rpow_mul (Nat.cast_nonneg d) _ _).symm
      _ = (d : ℝ) := by rw [mul_one_div_cancel hp_r.ne', Real.rpow_one]
  have hfl : (⌊(n : ℝ) ^ ((1 : ℝ) / (p : ℝ)) / 2⌋₊ : ℝ) ≤
      (n : ℝ) ^ ((1 : ℝ) / (p : ℝ)) / 2 := Nat.floor_le (by positivity)
  have h2 : ((2 * ⌊(n : ℝ) ^ ((1 : ℝ) / (p : ℝ)) / 2⌋₊ : ℕ) : ℝ) ≤ (d : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h2

/-- **Corollary 1 (`main.tex:391-394`)**: If `DET_n` is computed by a sum of `k ≥ 1` regular
set-multilinear circuits of inner size `s` (and total size `t`), then for
`m = ⌊n ^ (1 / 2 ^ (k - 1)) / 2⌋₊` there exists a regular set-multilinear circuit `C'` w.r.t.
`1 ∈ S_m` computing the permanent `PERM_m`, with size polynomially bounded in `s` and `n`:
`C'.circuit.innerSize ≤ 2 * m ^ 3 * (s + 1) + m` and
`C'.circuit.size ≤ 2 * m ^ 3 * (t + 3) + m + 2`. -/
theorem corollary1_sum_of_k_regular_det_to_perm {n k : ℕ} (hk : 1 ≤ k)
    (Cs : Fin k → RegularCircuit K n)
    (hdet : ∑ r : Fin k, (Cs r).circuit.polynomial 0 = (genericMatrix K n).det) :
    let m := ⌊(n : ℝ) ^ ((1 : ℝ) / (2 ^ (k - 1) : ℕ)) / 2⌋₊
    ∃ C' : RegularCircuit K m,
      C'.perm = 1 ∧
      C'.circuit.polynomial 0 = (genericMatrix K m).permanent ∧
      C'.circuit.innerSize ≤ 2 * m ^ 3 * (sumInnerSize Cs + 1) + m ∧
      C'.circuit.size ≤ 2 * m ^ 3 * (sumTotalSize Cs + 3) + m + 2 := by
  intro m
  obtain ⟨d, D, hpow, _, hDperm, hDpoly, hDinner, hDsize⟩ :=
    theorem4_sum_of_k_regular_det hk Cs hdet
  have h2m : 2 * m ≤ d := two_mul_floor_rpow_div_two_le (by positivity) hpow
  obtain ⟨E, hEperm, hEpoly, hEsize, hEinner⟩ := restrict_regular_det h2m D hDperm hDpoly
  obtain ⟨c', hc'reg, _, hc'poly, hc'size, hc'inner⟩ :=
    regular_cayleyDet_to_cayleyPerm E.circuit (hEperm ▸ E.isRegular) hEpoly
  refine ⟨⟨1, c', hc'reg⟩, rfl, hc'poly, ?_, ?_⟩
  · have h1 : E.circuit.innerSize ≤ sumInnerSize Cs + 1 := hEinner.trans hDinner
    calc c'.innerSize ≤ 2 * m ^ 3 * E.circuit.innerSize + m := hc'inner
      _ ≤ 2 * m ^ 3 * (sumInnerSize Cs + 1) + m := by gcongr
  · have h1 : E.circuit.size ≤ sumTotalSize Cs + 3 := by omega
    calc c'.size ≤ 2 * m ^ 3 * E.circuit.size + m + 2 := hc'size
      _ ≤ 2 * m ^ 3 * (sumTotalSize Cs + 3) + m + 2 := by gcongr

/-- **Theorem 3 (`main.tex:325-327`)**: If `DET_n` is computed by a sum of two regular
set-multilinear circuits `C₁ + C₂`, then for `m = Nat.sqrt n / 2` (`= ⌊√n / 2⌋₊`) there exists a
regular set-multilinear circuit `C'` w.r.t. `1 ∈ S_m` computing the permanent `PERM_m`, with
explicit polynomial size bound in `n` and the size of `C₁ + C₂`. -/
theorem theorem3_sum_of_two_regular_det_to_perm {n : ℕ} (C₁ C₂ : RegularCircuit K n)
    (hdet : C₁.circuit.polynomial 0 + C₂.circuit.polynomial 0 = (genericMatrix K n).det) :
    let m := Nat.sqrt n / 2
    ∃ C' : RegularCircuit K m,
      C'.perm = 1 ∧
      C'.circuit.polynomial 0 = (genericMatrix K m).permanent ∧
      C'.circuit.innerSize ≤ 2 * m ^ 3 * (C₁.circuit.innerSize + C₂.circuit.innerSize + 2) + m ∧
      C'.circuit.size ≤ 2 * m ^ 3 * (C₁.circuit.size + C₂.circuit.size + 4) + m + 2 := by
  intro m
  let Cs : Fin 2 → RegularCircuit K n := fun r ↦ if r = 0 then C₁ else C₂
  have hsum : ∑ r : Fin 2, (Cs r).circuit.polynomial 0 = (genericMatrix K n).det := by
    rw [Fin.sum_univ_two]
    exact hdet
  obtain ⟨d, D, hpow, _, hDperm, hDpoly, hDinner, hDsize⟩ :=
    theorem4_sum_of_k_regular_det (by omega : 1 ≤ 2) Cs hsum
  have hsqrt_le : Nat.sqrt n ≤ d := by
    by_contra hgt
    push Not at hgt
    have h1 : d + 1 ≤ Nat.sqrt n := hgt
    have h2 : (d + 1) * (d + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul h1 h1
    have h3 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h4 : n ≤ d * d := by simpa [sq] using hpow
    nlinarith
  have h2m : 2 * m ≤ d := by omega
  obtain ⟨E, hEperm, hEpoly, hEsize, hEinner⟩ := restrict_regular_det h2m D hDperm hDpoly
  obtain ⟨c', hc'reg, _, hc'poly, hc'size, hc'inner⟩ :=
    regular_cayleyDet_to_cayleyPerm E.circuit (hEperm ▸ E.isRegular) hEpoly
  have hinner_eq : sumInnerSize Cs = C₁.circuit.innerSize + C₂.circuit.innerSize + 1 := by
    rw [sumInnerSize_eq]
    simp [Cs, Fin.sum_univ_two]
  have htotal_eq : sumTotalSize Cs = C₁.circuit.size + C₂.circuit.size + 1 := by
    rw [sumTotalSize_eq]
    simp [Cs, Fin.sum_univ_two]
  refine ⟨⟨1, c', hc'reg⟩, rfl, hc'poly, ?_, ?_⟩
  · have h1 : E.circuit.innerSize ≤ C₁.circuit.innerSize + C₂.circuit.innerSize + 2 := by
      have := hEinner.trans hDinner
      omega
    calc c'.innerSize ≤ 2 * m ^ 3 * E.circuit.innerSize + m := hc'inner
      _ ≤ 2 * m ^ 3 * (C₁.circuit.innerSize + C₂.circuit.innerSize + 2) + m := by gcongr
  · have h1 : E.circuit.size ≤ C₁.circuit.size + C₂.circuit.size + 4 := by omega
    calc c'.size ≤ 2 * m ^ 3 * E.circuit.size + m + 2 := hc'size
      _ ≤ 2 * m ^ 3 * (C₁.circuit.size + C₂.circuit.size + 4) + m + 2 := by gcongr

/-- **Complexity-class implication (`main.tex:115, 397`)**: If for some constant `k ≥ 1`, the
determinant family `detFamily K` is computed by a polynomially-sized family of sums of `k`
regular set-multilinear circuits, then the permanent family `permFamily K` belongs to `VP K`. -/
theorem permFamily_mem_VP_of_sum_regular_det {k : ℕ} (hk : 1 ≤ k) {S : ℕ → ℕ}
    (hS : PolynomiallyBounded S)
    (hdet : ∀ n : ℕ, ∃ Cs : Fin k → RegularCircuit K n,
      (∑ r : Fin k, (Cs r).circuit.polynomial 0 = (genericMatrix K n).det) ∧
      sumTotalSize Cs ≤ S n) :
    permFamily K ∈ VP K := by
  let p : ℕ := 2 ^ (k - 1)
  have hp : 0 < p := by positivity
  have hcirc : ∀ n : ℕ, ∃ c : Circuit (arithSignature K) (n * n) 1,
      c.polynomial 0 = (genericMatrix K n).permanent ∧
      c.size ≤ 2 * n ^ 3 * (S ((2 * n) ^ p) + 3) + n + 2 := by
    intro n
    let N : ℕ := (2 * n) ^ p
    obtain ⟨Cs, hCs_det, hCs_sz⟩ := hdet N
    have hm_eq : ⌊(N : ℝ) ^ ((1 : ℝ) / (p : ℕ)) / 2⌋₊ = n := by
      have hN_r : (N : ℝ) = ((2 * n : ℕ) : ℝ) ^ (p : ℝ) := by
        simp only [N, Nat.cast_pow, Real.rpow_natCast]
      have hp_r : (0 : ℝ) < (p : ℝ) := by positivity
      have hr : (N : ℝ) ^ ((1 : ℝ) / (p : ℕ)) = (2 * n : ℕ) := by
        rw [hN_r, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hp_r.ne', Real.rpow_one]
      rw [hr]
      have hdiv : ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
      rw [hdiv, Nat.floor_natCast]
    have hcor := corollary1_sum_of_k_regular_det_to_perm hk Cs hCs_det
    dsimp only at hcor
    change ∃ C' : RegularCircuit K ⌊(N : ℝ) ^ ((1 : ℝ) / (p : ℕ)) / 2⌋₊, _ at hcor
    rw [hm_eq] at hcor
    obtain ⟨C', _, hpoly, _, hsz⟩ := hcor
    refine ⟨C'.circuit, hpoly, hsz.trans ?_⟩
    gcongr
  choose c hc hsize using hcirc
  have hbound : PolynomiallyBounded (fun n : ℕ ↦ 2 * n ^ 3 * (S ((2 * n) ^ p) + 3) + n + 2) := by
    have hN : PolynomiallyBounded (fun n : ℕ ↦ (2 * n) ^ p) := by fun_prop
    have hSN : PolynomiallyBounded (fun n : ℕ ↦ S ((2 * n) ^ p)) := hS.comp hN
    fun_prop
  exact ⟨isPFamily_permFamily, c, hbound.mono_of_le hsize, hc⟩

end MainHardness

/-! ### Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- **Joint non-vacuity witness for Theorems 3, 4, and Corollary 1**: over `ℚ` at `n = 2`, there
exist two regular set-multilinear circuits with genuinely distinct orderings (`1 ≠ swap 0 1`)
whose sum computes `(genericMatrix ℚ 2).det`. -/
theorem nonvacuity_two_regular_det :
    ∃ C₁ C₂ : RegularCircuit ℚ 2,
      C₁.perm ≠ C₂.perm ∧
      C₁.circuit.polynomial 0 + C₂.circuit.polynomial 0 = (genericMatrix ℚ 2).det := by
  refine ⟨det2PosTerm ℚ, det2NegTerm ℚ, ?_, det2_sum_eq_det ℚ⟩
  intro h
  have h0 := Equiv.congr_fun h 0
  rw [det2PosTerm_perm, det2NegTerm_perm] at h0
  simp at h0

/-- **Joint non-vacuity witness for Theorem 2 (Theorem 10 of [AS10],
`arvind_srinivasan_theorem10`)**: over `ℚ` at `n = 1` (`2 * 1 = 2`), there exists a regular
set-multilinear circuit w.r.t. `1 ∈ S_2` computing both `(genericMatrix ℚ 2).det` and
`cayleyDet ℚ 2`. -/
theorem nonvacuity_cayleyDet_circuit :
    ∃ c : Circuit (arithSignature ℚ) ((2 * 1) * (2 * 1)) 1,
      IsRegularSetMultilinear (rowBlock 2) 1 c ∧
      c.polynomial 0 = (genericMatrix ℚ 2).det ∧
      c.noncommPolynomial 0 = cayleyDet ℚ 2 := by
  let c₁ := (det2PosTerm ℚ).circuit
  let c₂ := reverseMulCircuit (det2NegTerm ℚ).circuit
  have hc₂_reg : IsRegularSetMultilinear (rowBlock 2) 1 c₂ := by
    have h := isRegularSetMultilinear_reverseMulCircuit (det2NegTerm ℚ).isRegular
    have hperm : RegInterval.revPerm (det2NegTerm ℚ).perm = 1 := by
      rw [det2NegTerm_perm]
      ext i
      simp only [RegInterval.revPerm_apply, Equiv.Perm.coe_one, id_eq]
      fin_cases i <;> decide
    rwa [hperm] at h
  let c := addCircuits c₁ c₂
  have hc₁_reg : IsRegularSetMultilinear (rowBlock 2) 1 c₁ :=
    det2PosTerm_perm ℚ ▸ (det2PosTerm ℚ).isRegular
  have hc_reg : IsRegularSetMultilinear (rowBlock 2) 1 c :=
    isRegularSetMultilinear_addCircuits hc₁_reg hc₂_reg
  have hc_det : c.polynomial 0 = (genericMatrix ℚ 2).det := by
    rw [polynomial_addCircuits, polynomial_reverseMulCircuit]
    exact det2_sum_eq_det ℚ
  exact ⟨c, hc_reg, hc_det, hc_reg.noncommPolynomial_eq_cayleyDet hc_det⟩

end NonVacuity

end Papers.arxiv_2109_10094

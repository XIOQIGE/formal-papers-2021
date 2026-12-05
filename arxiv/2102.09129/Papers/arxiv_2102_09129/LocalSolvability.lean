module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Minimally Intersective
   Polynomials with Arbitrarily Many Quadratic Factors", arXiv:2102.09129,
   https://arxiv.org/abs/2102.09129. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09129.MainTheorem

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic

/-!
# Zero-Density Perturbations and Local $p$-adic Solvability

This module provides zero-density perturbation lemmas for natural asymptotic density together
with local congruence solvability modulo prime powers and $p$-adic square characterizations for
polynomials of the form $\prod_{i=1}^n (X^2 - a_i)$.

## Main declarations

* `hasAsymptoticDensity_zero_of_subset`, `hasAsymptoticDensity_diff_of_subset`,
  `hasAsymptoticDensity_congr_density_zero`, `hasAsymptoticDensity_zero_union`,
  `hasAsymptoticDensity_zero_biUnion`: stability of asymptotic natural density under
  zero-density perturbations.
* `hasAsymptoticDensity_sqfreeCore_eq_zero`,
  `hasAsymptoticDensity_zero_or_sqfreeCore_mem_zero`: natural numbers whose square-free core
  lies in a fixed finite set have asymptotic density zero.
* `ModSolvableAt`, `IsPadicSquare`: local congruence solvability modulo all prime powers $p^k$
  ($k \ge 1$) and the $p$-adic square predicate.
* `modSolvableAt_of_dvd`, `modSolvableAt_mul_iff`, `isPadicSquare_two_iff`,
  `isPadicSquare_odd_prime_iff`: divisibility monotonicity, prime-power splitting for product
  polynomials, and valuation/residue characterizations of $p$-adic squares.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_09129

open PaperLib

/-! ### Zero-Density Perturbations and Square-Free Core Exception Sets -/

/-- Any subset of a set of natural numbers with asymptotic density zero also has asymptotic
density zero. -/
theorem hasAsymptoticDensity_zero_of_subset {A B : Set ℕ} (hsub : A ⊆ B)
    (hB : ProbabilityTheory.HasAsymptoticDensity B 0) :
    ProbabilityTheory.HasAsymptoticDensity A 0 := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hB ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
    (fun n ↦ ProbabilityTheory.natInitialDensity_nonneg A n)
    (fun n ↦ ProbabilityTheory.natInitialDensity_mono_set hsub n)

/-- Removing a subset $B \subseteq A$ of asymptotic density $d_B$ from a set $A$ of asymptotic
density $d_A$ leaves a set of asymptotic density $d_A - d_B$. -/
theorem hasAsymptoticDensity_diff_of_subset {A B : Set ℕ} {dA dB : ℝ} (hsub : B ⊆ A)
    (hA : ProbabilityTheory.HasAsymptoticDensity A dA)
    (hB : ProbabilityTheory.HasAsymptoticDensity B dB) :
    ProbabilityTheory.HasAsymptoticDensity (A \ B) (dA - dB) := by
  have hunion : (A \ B) ∪ B = A := Set.sdiff_union_of_subset hsub
  have hdiff_eq : ProbabilityTheory.natInitialDensity (A \ B) =
      fun n ↦ ProbabilityTheory.natInitialDensity A n -
        ProbabilityTheory.natInitialDensity B n := by
    ext n
    have h := ProbabilityTheory.natInitialDensity_union_disjoint
      (disjoint_sdiff_self_left (x := B) (y := A)) n
    rw [hunion] at h
    linarith
  rw [ProbabilityTheory.hasAsymptoticDensity_iff, hdiff_eq]
  exact hA.sub hB

/-- Two sets of natural numbers whose symmetric difference has asymptotic density zero share the
same asymptotic density. -/
theorem hasAsymptoticDensity_congr_density_zero {A B : Set ℕ} {d : ℝ}
    (hAB : ProbabilityTheory.HasAsymptoticDensity (A \ B) 0)
    (hBA : ProbabilityTheory.HasAsymptoticDensity (B \ A) 0)
    (hA : ProbabilityTheory.HasAsymptoticDensity A d) :
    ProbabilityTheory.HasAsymptoticDensity B d := by
  have hAB_dens : ProbabilityTheory.HasAsymptoticDensity (A ∩ B) d := by
    have hunion : (A ∩ B) ∪ (A \ B) = A := Set.inter_union_sdiff A B
    have hdisj : Disjoint (A ∩ B) (A \ B) := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      exact hx₂.2 hx₁.2
    have hdiff_eq : ProbabilityTheory.natInitialDensity (A ∩ B) =
        fun n ↦ ProbabilityTheory.natInitialDensity A n -
          ProbabilityTheory.natInitialDensity (A \ B) n := by
      ext n
      have h := ProbabilityTheory.natInitialDensity_union_disjoint hdisj n
      rw [hunion] at h
      linarith
    rw [ProbabilityTheory.hasAsymptoticDensity_iff, hdiff_eq]
    simpa using hA.sub hAB
  have hunionB : (A ∩ B) ∪ (B \ A) = B := by
    rw [Set.inter_comm]
    exact Set.inter_union_sdiff B A
  have hdisjB : Disjoint (A ∩ B) (B \ A) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hx₂.2 hx₁.1
  rw [← hunionB]
  simpa using hAB_dens.union_disjoint hdisjB hBA

/-- The union of two sets of natural numbers of asymptotic density zero has asymptotic density
zero. -/
theorem hasAsymptoticDensity_zero_union {A B : Set ℕ}
    (hA : ProbabilityTheory.HasAsymptoticDensity A 0)
    (hB : ProbabilityTheory.HasAsymptoticDensity B 0) :
    ProbabilityTheory.HasAsymptoticDensity (A ∪ B) 0 := by
  have hBA : ProbabilityTheory.HasAsymptoticDensity (B \ A) 0 :=
    hasAsymptoticDensity_zero_of_subset Set.sdiff_subset hB
  have hu := hA.union_disjoint disjoint_sdiff_self_right hBA
  have hunion : A ∪ B \ A = A ∪ B := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    tauto
  rw [hunion, add_zero] at hu
  exact hu

/-- A finite union of sets of natural numbers of asymptotic density zero has asymptotic density
zero. -/
theorem hasAsymptoticDensity_zero_biUnion {ι : Type*} (s : Finset ι) {A : ι → Set ℕ}
    (hA : ∀ i ∈ s, ProbabilityTheory.HasAsymptoticDensity (A i) 0) :
    ProbabilityTheory.HasAsymptoticDensity (⋃ i ∈ s, A i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hempty : (⋃ i ∈ (∅ : Finset ι), A i) = ∅ := by
      ext x
      simp
    rw [hempty, ProbabilityTheory.hasAsymptoticDensity_iff]
    have h0 : ProbabilityTheory.natInitialDensity (∅ : Set ℕ) = fun _ ↦ 0 := by
      ext n
      simp [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_def]
    rw [h0]
    exact tendsto_const_nhds
  | insert i s' hi ih =>
    rw [Finset.set_biUnion_insert]
    exact hasAsymptoticDensity_zero_union (hA i (Finset.mem_insert_self i s'))
      (ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))

/-- For any fixed $c \in \mathbb{N}$, the set of nonzero natural numbers with square-free core
equal to $c$ has asymptotic natural density zero. -/
theorem hasAsymptoticDensity_sqfreeCore_eq_zero (c : ℕ) :
    ProbabilityTheory.HasAsymptoticDensity {m : ℕ | m ≠ 0 ∧ Nat.sqfreeCore m = c} 0 := by
  classical
  let S : Set ℕ := {m : ℕ | m ≠ 0 ∧ Nat.sqfreeCore m = c}
  rw [ProbabilityTheory.hasAsymptoticDensity_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (half_pos hε)
  let K : ℕ := K₀ + 1
  have hK_pos : 0 < K := Nat.succ_pos K₀
  have h2K : (2 : ℝ) / (K : ℝ) < ε := by
    have h1 : (1 : ℝ) / (K : ℝ) < ε / 2 := by simpa [K, Nat.cast_add, Nat.cast_one] using hK₀
    have h2 : (2 : ℝ) / (K : ℝ) = 2 * ((1 : ℝ) / (K : ℝ)) := by ring
    linarith
  refine ⟨K ^ 2, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (pow_pos hK_pos 2) hN
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hcount_le : ProbabilityTheory.natInitialCount S N ≤ Nat.sqrt N + 1 := by
    rw [ProbabilityTheory.natInitialCount_eq_card_filter]
    have hmaps : ∀ m ∈ (Finset.range N).filter (· ∈ S),
        Nat.sqfreeRoot m ∈ Finset.range (Nat.sqrt N + 1) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      obtain ⟨hmN, _, _⟩ := hm
      rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_sqrt]
      have hcore_pos : 1 ≤ Nat.sqfreeCore m := Nat.sqfreeCore_pos m
      have hmul : Nat.sqfreeRoot m ^ 2 * Nat.sqfreeCore m = m :=
        Nat.sqfreeRoot_sq_mul_sqfreeCore m
      nlinarith
    have hinj : Set.InjOn Nat.sqfreeRoot ((Finset.range N).filter (· ∈ S)) := by
      intro m₁ hm₁ m₂ hm₂ hroot
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hm₁ hm₂
      have hc₁ : Nat.sqfreeCore m₁ = c := hm₁.2.2
      have hc₂ : Nat.sqfreeCore m₂ = c := hm₂.2.2
      calc m₁ = Nat.sqfreeRoot m₁ ^ 2 * Nat.sqfreeCore m₁ :=
            (Nat.sqfreeRoot_sq_mul_sqfreeCore m₁).symm
        _ = Nat.sqfreeRoot m₂ ^ 2 * Nat.sqfreeCore m₂ := by rw [hroot, hc₁, hc₂]
        _ = m₂ := Nat.sqfreeRoot_sq_mul_sqfreeCore m₂
    simpa using Finset.card_le_card_of_injOn Nat.sqfreeRoot hmaps hinj
  have hsqrt_le : Nat.sqrt N ≤ N / K := by
    rw [Nat.le_div_iff_mul_le hK_pos]
    rcases le_or_gt (Nat.sqrt N) K with hsK | hKs
    · exact le_trans (Nat.mul_le_mul_right K hsK) (by simpa [sq] using hN)
    · exact le_trans (Nat.mul_le_mul_left (Nat.sqrt N) hKs.le) (by simpa [sq] using Nat.sqrt_le N)
  have hsqrt_real : (Nat.sqrt N : ℝ) ≤ (N : ℝ) / (K : ℝ) := by
    exact le_trans (Nat.cast_le.mpr hsqrt_le) (Nat.cast_div_le)
  have hone_real : (1 : ℝ) ≤ (N : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hK_real_pos, one_mul]
    have hKN : K ≤ N := le_trans (by nlinarith) hN
    exact Nat.cast_le.mpr hKN
  have hdens_nonneg : 0 ≤ ProbabilityTheory.natInitialDensity S N :=
    ProbabilityTheory.natInitialDensity_nonneg S N
  have hdens_lt : ProbabilityTheory.natInitialDensity S N < ε := by
    rw [ProbabilityTheory.natInitialDensity_def]
    have hnum : (ProbabilityTheory.natInitialCount S N : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 := by
      exact_mod_cast hcount_le
    calc (ProbabilityTheory.natInitialCount S N : ℝ) / (N : ℝ)
      _ ≤ ((Nat.sqrt N : ℝ) + 1) / (N : ℝ) :=
          div_le_div_of_nonneg_right hnum hN_real_pos.le
      _ ≤ ((N : ℝ) / (K : ℝ) + (N : ℝ) / (K : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (add_le_add hsqrt_real hone_real) hN_real_pos.le
      _ = 2 / (K : ℝ) := by field_simp; ring
      _ < ε := h2K
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdens_nonneg]
  exact hdens_lt

/-- For any finite set $F \subset \mathbb{N}$, the set of natural numbers that are zero or have
square-free core in $F$ has asymptotic natural density zero. -/
theorem hasAsymptoticDensity_zero_or_sqfreeCore_mem_zero (F : Finset ℕ) :
    ProbabilityTheory.HasAsymptoticDensity {m : ℕ | m = 0 ∨ Nat.sqfreeCore m ∈ F} 0 := by
  have heq : {m : ℕ | m = 0 ∨ Nat.sqfreeCore m ∈ F} =
      ({0} : Set ℕ) ∪ ⋃ c ∈ F, {m : ℕ | m ≠ 0 ∧ Nat.sqfreeCore m = c} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (rfl | hmF)
      · exact Or.inl rfl
      · by_cases hm0 : m = 0
        · exact Or.inl hm0
        · exact Or.inr ⟨Nat.sqfreeCore m, hmF, hm0, rfl⟩
    · rintro (rfl | ⟨c, hcF, _, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr hcF
  rw [heq]
  exact hasAsymptoticDensity_zero_union (ProbabilityTheory.hasAsymptoticDensity_singleton 0)
    (hasAsymptoticDensity_zero_biUnion F fun c _ ↦ hasAsymptoticDensity_sqfreeCore_eq_zero c)

/-! ### Local Congruence Solvability and $p$-adic Squares -/

/-- Local congruence solvability of $f(X) \in \mathbb{Z}[X]$ modulo all prime powers $p^k$
($k \ge 1$). -/
@[expose] def ModSolvableAt (f : Polynomial ℤ) (p : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, ((p ^ k : ℕ) : ℤ) ∣ f.eval x

/-- Definitional unfolding of `ModSolvableAt`. -/
theorem modSolvableAt_def (f : Polynomial ℤ) (p : ℕ) :
    ModSolvableAt f p = (∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, ((p ^ k : ℕ) : ℤ) ∣ f.eval x) := rfl

/-- Characterization of `ModSolvableAt`. -/
@[simp, grind =]
theorem modSolvableAt_iff {f : Polynomial ℤ} {p : ℕ} :
    ModSolvableAt f p ↔ ∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, ((p ^ k : ℕ) : ℤ) ∣ f.eval x := Iff.rfl

/-- Local square predicate in $\mathbb{Q}_p$: $X^2 - m$ is solvable modulo $p^k$ for every
$k \ge 1$. -/
@[expose] def IsPadicSquare (p m : ℕ) : Prop :=
  ModSolvableAt (Polynomial.X ^ 2 - Polynomial.C (m : ℤ)) p

/-- Definitional unfolding of `IsPadicSquare`. -/
theorem isPadicSquare_def (p m : ℕ) :
    IsPadicSquare p m = ModSolvableAt (Polynomial.X ^ 2 - Polynomial.C (m : ℤ)) p := rfl

/-- Characterization of `IsPadicSquare`. -/
@[simp, grind =]
theorem isPadicSquare_iff {p m : ℕ} :
    IsPadicSquare p m ↔ ModSolvableAt (Polynomial.X ^ 2 - Polynomial.C (m : ℤ)) p := Iff.rfl

/-- If $f \mid g$ in $\mathbb{Z}[X]$ and $f$ is locally solvable modulo all powers of $p$, then
so is $g$. -/
theorem modSolvableAt_of_dvd {f g : Polynomial ℤ} {p : ℕ} (hdvd : f ∣ g)
    (hf : ModSolvableAt f p) : ModSolvableAt g p := by
  intro k hk
  obtain ⟨x, hx⟩ := hf k hk
  rcases hdvd with ⟨q, rfl⟩
  refine ⟨x, ?_⟩
  rw [Polynomial.eval_mul]
  exact dvd_mul_of_dvd_left hx (q.eval x)

/-- Prime-power splitting for local solvability: for prime $p$, $f g$ is solvable modulo all
powers of $p$ if and only if $f$ or $g$ is. -/
theorem modSolvableAt_mul_iff {f g : Polynomial ℤ} {p : ℕ} (hp : p.Prime) :
    ModSolvableAt (f * g) p ↔ ModSolvableAt f p ∨ ModSolvableAt g p := by
  constructor
  · intro hfg
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨hf, hg⟩ := hnot
    simp only [modSolvableAt_iff, not_forall, not_exists] at hf hg
    obtain ⟨k₁, hk₁, hnot₁⟩ := hf
    obtain ⟨k₂, hk₂, hnot₂⟩ := hg
    obtain ⟨x, hx⟩ := hfg (k₁ + k₂) (by omega)
    rw [Polynomial.eval_mul] at hx
    rcases prime_pow_add_dvd_mul_imp hp hx with h1 | h2
    · exact hnot₁ x h1
    · exact hnot₂ x h2
  · rintro (hf | hg)
    · exact modSolvableAt_of_dvd (dvd_mul_right f g) hf
    · exact modSolvableAt_of_dvd (dvd_mul_left g f) hg

private lemma even_factorization_of_isPadicSquare {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hsq : IsPadicSquare p m) : Even (m.factorization p) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  set v : ℕ := m.factorization p
  obtain ⟨x, hx⟩ := hsq (v + 1) (by omega)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hx
  have hnot_dvd_m : ¬ p ^ (v + 1) ∣ m := by
    rw [hp.pow_dvd_iff_le_factorization hm]
    omega
  by_cases hx0 : x = 0
  · subst hx0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, dvd_neg] at hx
    exact hnot_dvd_m (Int.ofNat_dvd.mp hx)
  · have hxabs0 : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
    set a : ℕ := x.natAbs.factorization p
    have hx2_fac : (x.natAbs ^ 2).factorization p = 2 * a := by
      simp [a, Nat.factorization_pow]
    have hcases : 2 * a + 1 ≤ v ∨ v + 1 ≤ 2 * a := by
      rcases hodd with ⟨k, hk⟩
      omega
    rcases hcases with hlt | hgt
    · have hdvd_m : ((p ^ (2 * a + 1) : ℕ) : ℤ) ∣ (m : ℤ) :=
        Int.ofNat_dvd.mpr ((hp.pow_dvd_iff_le_factorization hm).mpr hlt)
      have hdvd_sub : ((p ^ (2 * a + 1) : ℕ) : ℤ) ∣ x ^ 2 - (m : ℤ) :=
        (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))).trans hx
      have hdvd_x2 : ((p ^ (2 * a + 1) : ℕ) : ℤ) ∣ x ^ 2 := by
        simpa using dvd_add hdvd_sub hdvd_m
      have hdvd_nat : p ^ (2 * a + 1) ∣ x.natAbs ^ 2 := by
        have hdvd_abs : ((p ^ (2 * a + 1) : ℕ) : ℤ) ∣ ((x.natAbs ^ 2 : ℕ) : ℤ) := by
          simpa [Int.natAbs_sq] using hdvd_x2
        exact Int.ofNat_dvd.mp hdvd_abs
      have hle := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hxabs0)).mp hdvd_nat
      omega
    · have hdvd_x2_nat : p ^ (v + 1) ∣ x.natAbs ^ 2 :=
        (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hxabs0)).mpr (by omega)
      have hdvd_x2 : ((p ^ (v + 1) : ℕ) : ℤ) ∣ x ^ 2 := by
        simpa [Int.natAbs_sq] using (Int.ofNat_dvd.mpr hdvd_x2_nat)
      have hdvd_m : ((p ^ (v + 1) : ℕ) : ℤ) ∣ (m : ℤ) := by
        simpa using dvd_sub hdvd_x2 hx
      exact hnot_dvd_m (Int.ofNat_dvd.mp hdvd_m)

private lemma isPadicSquare_pow_two_mul_iff {p : ℕ} (hp : p.Prime) (r u : ℕ) :
    IsPadicSquare p (p ^ (2 * r) * u) ↔ IsPadicSquare p u := by
  simp only [isPadicSquare_iff, modSolvableAt_iff, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  have hp2r : ((p ^ r : ℕ) : ℤ) ^ 2 = ((p ^ (2 * r) : ℕ) : ℤ) := by
    norm_cast
    rw [← pow_mul, mul_comm r 2]
  constructor
  · intro h k hk
    obtain ⟨x, hx⟩ := h (k + 2 * r) (by omega)
    have hp2r_dvd_sub : ((p ^ (2 * r) : ℕ) : ℤ) ∣ x ^ 2 - ((p ^ (2 * r) * u : ℕ) : ℤ) :=
      (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))).trans hx
    have hp2r_dvd_m : ((p ^ (2 * r) : ℕ) : ℤ) ∣ ((p ^ (2 * r) * u : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr (dvd_mul_right _ u)
    have hp2r_dvd_x2 : ((p ^ (2 * r) : ℕ) : ℤ) ∣ x ^ 2 := by
      simpa using dvd_add hp2r_dvd_sub hp2r_dvd_m
    have hpr_dvd_abs : p ^ r ∣ x.natAbs := by
      rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← pow_mul, mul_comm r 2]
      have hdvd_abs : ((p ^ (2 * r) : ℕ) : ℤ) ∣ ((x.natAbs ^ 2 : ℕ) : ℤ) := by
        simpa [Int.natAbs_sq] using hp2r_dvd_x2
      exact Int.ofNat_dvd.mp hdvd_abs
    obtain ⟨y, hy⟩ := Int.ofNat_dvd_left.mpr hpr_dvd_abs
    refine ⟨y, ?_⟩
    have hpow_eq : ((p ^ (k + 2 * r) : ℕ) : ℤ) =
        ((p ^ (2 * r) : ℕ) : ℤ) * ((p ^ k : ℕ) : ℤ) := by
      rw [Nat.add_comm, pow_add, Nat.cast_mul]
    have hsub_eq : x ^ 2 - ((p ^ (2 * r) * u : ℕ) : ℤ) =
        ((p ^ (2 * r) : ℕ) : ℤ) * (y ^ 2 - (u : ℤ)) := by
      rw [hy, mul_pow, hp2r, Nat.cast_mul]
      ring
    rw [hpow_eq, hsub_eq] at hx
    have hpos : ((p ^ (2 * r) : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    exact (mul_dvd_mul_iff_left hpos).mp hx
  · intro h k hk
    obtain ⟨y, hy⟩ := h k hk
    refine ⟨((p ^ r : ℕ) : ℤ) * y, ?_⟩
    have hsub_eq : (((p ^ r : ℕ) : ℤ) * y) ^ 2 - ((p ^ (2 * r) * u : ℕ) : ℤ) =
        ((p ^ (2 * r) : ℕ) : ℤ) * (y ^ 2 - (u : ℤ)) := by
      rw [mul_pow, hp2r, Nat.cast_mul]
      ring
    rw [hsub_eq]
    exact dvd_mul_of_dvd_right hy _

/-- Characterization of $2$-adic squares: a nonzero natural number $m$ is a square in
$\mathbb{Q}_2$ if and only if $v_2(m)$ is even and $(m / 2^{v_2(m)}) \equiv 1 \pmod 8$. -/
theorem isPadicSquare_two_iff {m : ℕ} (hm : m ≠ 0) :
    IsPadicSquare 2 m ↔ Even (m.factorization 2) ∧ (m / 2 ^ (m.factorization 2)) % 8 = 1 := by
  set v : ℕ := m.factorization 2
  set u : ℕ := m / 2 ^ v
  have hv_dvd : 2 ^ v ∣ m := Nat.ordProj_dvd m 2
  have hm_eq : 2 ^ v * u = m := Nat.mul_div_cancel' hv_dvd
  have hu0 : u ≠ 0 := fun h ↦ hm (by rw [← hm_eq, h, mul_zero])
  have hu_odd : ¬ 2 ∣ u := by
    rintro ⟨w, hw⟩
    have hdvd : 2 ^ (v + 1) ∣ m := ⟨w, by rw [← hm_eq, hw, pow_succ]; ring⟩
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hm).mp hdvd
    omega
  constructor
  · intro hsq
    have hev : Even v := even_factorization_of_isPadicSquare Nat.prime_two hm hsq
    refine ⟨hev, ?_⟩
    rcases hev with ⟨r, hr⟩
    have hm_eq' : 2 ^ (2 * r) * u = m := by rw [two_mul, ← hr, hm_eq]
    have hsq_u : IsPadicSquare 2 u := (isPadicSquare_pow_two_mul_iff Nat.prime_two r u).mp
      (by rwa [hm_eq'])
    obtain ⟨x, hx⟩ := hsq_u 3 (by decide)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Nat.reducePow, Nat.cast_ofNat] at hx
    have hmod8 : (x ^ 2 - (u : ℤ)) % 8 = 0 := Int.emod_eq_zero_of_dvd hx
    have hx_sq : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by simp [Int.mul_emod, sq]
    set rem : ℤ := x % 8
    have hrem_lo : 0 ≤ rem := Int.emod_nonneg x (by norm_num)
    have hrem_hi : rem < 8 := Int.emod_lt_of_pos x (by norm_num)
    have hu_int : (u : ℤ) % 8 = 1 := by
      interval_cases rem <;> norm_num at hx_sq <;> omega
    omega
  · rintro ⟨⟨r, hr⟩, humod⟩
    have hm_eq' : 2 ^ (2 * r) * u = m := by rw [two_mul, ← hr, hm_eq]
    rw [← hm_eq', isPadicSquare_pow_two_mul_iff Nat.prime_two r u]
    intro k hk
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    exact exists_dvd_sq_sub_two_pow_of_modEq_eight ⟨(u / 8 : ℕ), by omega⟩ hk

/-- Characterization of $p$-adic squares for odd primes $p$: a nonzero natural number $m$ is a
square in $\mathbb{Q}_p$ if and only if $v_p(m)$ is even and $((m / p^{v_p(m)}) / p) = 1$. -/
theorem isPadicSquare_odd_prime_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {m : ℕ} (hm : m ≠ 0) :
    IsPadicSquare p m ↔
      Even (m.factorization p) ∧
        @legendreSym p ⟨hp⟩ ((m / p ^ (m.factorization p) : ℕ) : ℤ) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set v : ℕ := m.factorization p
  set u : ℕ := m / p ^ v
  have hv_dvd : p ^ v ∣ m := Nat.ordProj_dvd m p
  have hm_eq : p ^ v * u = m := Nat.mul_div_cancel' hv_dvd
  have hpu : ¬ p ∣ u := by
    rintro ⟨w, hw⟩
    have hdvd : p ^ (v + 1) ∣ m := ⟨w, by rw [← hm_eq, hw, pow_succ]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization hm).mp hdvd
    omega
  have hpu_int : ¬ ((p : ℤ) ∣ (u : ℤ)) := fun h ↦ hpu (Int.natCast_dvd.mp h)
  constructor
  · intro hsq
    have hev : Even v := even_factorization_of_isPadicSquare hp hm hsq
    refine ⟨hev, ?_⟩
    rcases hev with ⟨r, hr⟩
    have hm_eq' : p ^ (2 * r) * u = m := by rw [two_mul, ← hr, hm_eq]
    have hsq_u : IsPadicSquare p u :=
      (isPadicSquare_pow_two_mul_iff hp r u).mp (by rwa [hm_eq'])
    rw [← exists_dvd_sq_sub_prime_pow_iff_legendreSym_eq_one hp2 le_rfl hpu_int]
    obtain ⟨x, hx⟩ := hsq_u 1 le_rfl
    exact ⟨x, by simpa using hx⟩
  · rintro ⟨⟨r, hr⟩, hleg⟩
    have hm_eq' : p ^ (2 * r) * u = m := by rw [two_mul, ← hr, hm_eq]
    rw [← hm_eq', isPadicSquare_pow_two_mul_iff hp r u]
    intro k hk
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    exact exists_dvd_sq_sub_prime_pow_of_legendreSym_eq_one hp2 hk hleg

end Papers.arxiv_2102_09129

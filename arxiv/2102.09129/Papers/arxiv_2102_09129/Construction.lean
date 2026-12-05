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

public import Papers.arxiv_2102_09129.Preliminaries

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic

/-!
# Inductive Construction of Quadratic-Factor Sequences and Positive Density

This module formalizes Section 3 of Bhawesh Mishra, *"Minimally Intersective Polynomials with
Arbitrarily Many Quadratic Factors"* (`arXiv:2102.09129`). For every $n \ge 4$, it constructs a
sequence $a_1, a_2, \dots, a_n$ of distinct square-free natural numbers $\ge 2$ defining the
polynomial $f_n(X) = \prod_{i=1}^n (X^2 - a_i)$, and proves that once $a_1, \dots, a_{n-1}$ are
chosen, the set of admissible choices for $a_n$ has strictly positive asymptotic natural density.

## Main declarations

* `quadFactorPoly`, `quadFactorNatPoly`: builders for the product polynomial
  $\prod_{i=1}^n (X^2 - a_i)$.
* `AdmissibleBaseParams`, `AdmissiblePrefix`, `AdmissibleLastTerm`, `AdmissibleSequence`:
  formalization of Steps 1–6 of the inductive construction.
* `exists_admissibleBaseParams`, `exists_admissiblePrefix`: existence of initial odd primes and
  residues and inductive construction of $a_1, \dots, a_{n-1}$ via the Chinese remainder theorem
  and Prachar's theorem.
* `AdmissiblePrefix.squarefree_of_mem_Icc`, `AdmissiblePrefix.two_le_of_mem_Icc`,
  `AdmissiblePrefix.not_isSquare_subprod`, `AdmissiblePrefix.injOn_Icc`,
  `AdmissibleSequence.squarefree_of_mem_Icc`, `AdmissibleSequence.two_le_of_mem_Icc`,
  `AdmissibleSequence.injOn_Icc`: square-freeness, lower bound $a_i \ge 2$, non-squareness of
  subproducts, and pairwise distinctness.
* `admissibleLastTerm_hasPosAsymptoticDensity`, `exists_admissibleLastTerm`,
  `exists_admissibleSequence`: positive asymptotic natural density of the admissible set for
  $a_n$ and existence of full admissible sequences for every $n \ge 4$.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2102_09129

open PaperLib

/-! ### Polynomial Builders -/

/-- The monic product of quadratic factors $\prod_{i=1}^n (X^2 - a_i)$ over $\mathbb{Z}$. -/
noncomputable def quadFactorPoly (n : ℕ) (a : ℕ → ℤ) : Polynomial ℤ :=
  ∏ i ∈ Finset.Icc 1 n, (Polynomial.X ^ 2 - Polynomial.C (a i))

/-- Unfolding formula for `quadFactorPoly`. -/
@[simp, grind =]
theorem quadFactorPoly_def (n : ℕ) (a : ℕ → ℤ) :
    quadFactorPoly n a = ∏ i ∈ Finset.Icc 1 n, (Polynomial.X ^ 2 - Polynomial.C (a i)) := rfl

/-- The monic product of quadratic factors $\prod_{i=1}^n (X^2 - a_i)$ for $a : \mathbb{N} \to
\mathbb{N}$. -/
noncomputable def quadFactorNatPoly (n : ℕ) (a : ℕ → ℕ) : Polynomial ℤ :=
  quadFactorPoly n (fun i ↦ (a i : ℤ))

/-- Unfolding formula for `quadFactorNatPoly`. -/
@[simp, grind =]
theorem quadFactorNatPoly_def (n : ℕ) (a : ℕ → ℕ) :
    quadFactorNatPoly n a = quadFactorPoly n (fun i ↦ (a i : ℤ)) := rfl

/-! ### Section 3 Construction Predicates -/

/-- Step 1 parameters: distinct odd primes $p_1 \neq p_2$ together with nonzero residues
$b_j, c_j \in (\mathbb{Z}/p_j\mathbb{Z})^\times$ ($j = 1, 2$) such that $b_j$ is a quadratic
non-residue modulo $p_j$ and $c_j$ is a quadratic residue modulo $p_j$. -/
def AdmissibleBaseParams (p₁ p₂ : ℕ) (b₁ c₁ b₂ c₂ : ℤ) : Prop :=
  p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ ∧
    ¬ ((p₁ : ℤ) ∣ b₁) ∧
    (∀ hp₁ : p₁.Prime, @legendreSym p₁ ⟨hp₁⟩ b₁ ≠ 1) ∧
    (∀ hp₁ : p₁.Prime, @legendreSym p₁ ⟨hp₁⟩ c₁ = 1) ∧
    ¬ ((p₂ : ℤ) ∣ b₂) ∧
    (∀ hp₂ : p₂.Prime, @legendreSym p₂ ⟨hp₂⟩ b₂ ≠ 1) ∧
    (∀ hp₂ : p₂.Prime, @legendreSym p₂ ⟨hp₂⟩ c₂ = 1)

/-- Definitional unfolding of `AdmissibleBaseParams`. -/
theorem admissibleBaseParams_def (p₁ p₂ : ℕ) (b₁ c₁ b₂ c₂ : ℤ) :
    AdmissibleBaseParams p₁ p₂ b₁ c₁ b₂ c₂ =
      (p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ ∧
        ¬ ((p₁ : ℤ) ∣ b₁) ∧
        (∀ hp₁ : p₁.Prime, @legendreSym p₁ ⟨hp₁⟩ b₁ ≠ 1) ∧
        (∀ hp₁ : p₁.Prime, @legendreSym p₁ ⟨hp₁⟩ c₁ = 1) ∧
        ¬ ((p₂ : ℤ) ∣ b₂) ∧
        (∀ hp₂ : p₂.Prime, @legendreSym p₂ ⟨hp₂⟩ b₂ ≠ 1) ∧
        (∀ hp₂ : p₂.Prime, @legendreSym p₂ ⟨hp₂⟩ c₂ = 1)) := rfl

/-- Steps 1–5 of Section 3: for $n \ge 4$, admissibility of the prefix $a_1, \dots, a_{n-1}$. -/
def AdmissiblePrefix (n : ℕ) (p₁ p₂ : ℕ) (b₁ c₁ b₂ c₂ : ℤ) (a : ℕ → ℕ) : Prop :=
  4 ≤ n ∧
    AdmissibleBaseParams p₁ p₂ b₁ c₁ b₂ c₂ ∧
    a 1 = p₁ * p₂ ∧
    (∀ i ∈ Finset.Icc 2 (n - 3),
      Squarefree (a i) ∧
      ((p₁ : ℤ) ∣ (a i : ℤ) - b₁) ∧
      ((p₂ : ℤ) ∣ (a i : ℤ) - b₂) ∧
      ∀ T ⊆ Finset.Icc 1 i, Nat.sqfreeCore (∏ j ∈ T.erase i, a j) < a i) ∧
    (Squarefree (a (n - 2)) ∧
      ((p₁ : ℤ) ∣ (a (n - 2) : ℤ) - (if Even n then b₁ else c₁)) ∧
      ((p₂ : ℤ) ∣ (a (n - 2) : ℤ) - b₂) ∧
      ∀ T ⊆ Finset.Icc 1 (n - 2), Nat.sqfreeCore (∏ j ∈ T.erase (n - 2), a j) < a (n - 2)) ∧
    a (n - 1) =
      if Even n then Nat.sqfreeCore (∏ j ∈ Finset.Icc 1 (n - 2), a j)
      else Nat.sqfreeCore (∏ j ∈ Finset.Icc 1 (n - 3), a j)

/-- Definitional unfolding of `AdmissiblePrefix`. -/
theorem admissiblePrefix_def (n : ℕ) (p₁ p₂ : ℕ) (b₁ c₁ b₂ c₂ : ℤ) (a : ℕ → ℕ) :
    AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a =
      (4 ≤ n ∧
        AdmissibleBaseParams p₁ p₂ b₁ c₁ b₂ c₂ ∧
        a 1 = p₁ * p₂ ∧
        (∀ i ∈ Finset.Icc 2 (n - 3),
          Squarefree (a i) ∧
          ((p₁ : ℤ) ∣ (a i : ℤ) - b₁) ∧
          ((p₂ : ℤ) ∣ (a i : ℤ) - b₂) ∧
          ∀ T ⊆ Finset.Icc 1 i, Nat.sqfreeCore (∏ j ∈ T.erase i, a j) < a i) ∧
        (Squarefree (a (n - 2)) ∧
          ((p₁ : ℤ) ∣ (a (n - 2) : ℤ) - (if Even n then b₁ else c₁)) ∧
          ((p₂ : ℤ) ∣ (a (n - 2) : ℤ) - b₂) ∧
          ∀ T ⊆ Finset.Icc 1 (n - 2), Nat.sqfreeCore (∏ j ∈ T.erase (n - 2), a j) < a (n - 2)) ∧
        a (n - 1) =
          if Even n then Nat.sqfreeCore (∏ j ∈ Finset.Icc 1 (n - 2), a j)
          else Nat.sqfreeCore (∏ j ∈ Finset.Icc 1 (n - 3), a j)) := rfl

/-- Step 6 of Section 3: admissibility of the final term $a_n$ given $a_1, \dots, a_{n-1}$. -/
def AdmissibleLastTerm (n : ℕ) (p₁ p₂ : ℕ) (b₁ c₁ c₂ : ℤ) (a : ℕ → ℕ) (aₙ : ℕ) : Prop :=
  Squarefree aₙ ∧
    (8 : ℤ) ∣ (aₙ : ℤ) - 1 ∧
    (p₁ : ℤ) ∣ (aₙ : ℤ) - (if Even n then c₁ else b₁) ∧
    (p₂ : ℤ) ∣ (aₙ : ℤ) - c₂ ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ p₁ → q ≠ p₂ →
      (∃ i ∈ Finset.Icc 1 (n - 1), q ∣ a i) →
      ∀ hq : q.Prime, @legendreSym q ⟨hq⟩ (aₙ : ℤ) = 1) ∧
    ∀ S ⊆ Finset.Icc 1 (n - 1), Nat.sqfreeCore (∏ j ∈ S, a j) < aₙ

/-- Definitional unfolding of `AdmissibleLastTerm`. -/
theorem admissibleLastTerm_def (n : ℕ) (p₁ p₂ : ℕ) (b₁ c₁ c₂ : ℤ) (a : ℕ → ℕ) (aₙ : ℕ) :
    AdmissibleLastTerm n p₁ p₂ b₁ c₁ c₂ a aₙ =
      (Squarefree aₙ ∧
        (8 : ℤ) ∣ (aₙ : ℤ) - 1 ∧
        (p₁ : ℤ) ∣ (aₙ : ℤ) - (if Even n then c₁ else b₁) ∧
        (p₂ : ℤ) ∣ (aₙ : ℤ) - c₂ ∧
        (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ p₁ → q ≠ p₂ →
          (∃ i ∈ Finset.Icc 1 (n - 1), q ∣ a i) →
          ∀ hq : q.Prime, @legendreSym q ⟨hq⟩ (aₙ : ℤ) = 1) ∧
        ∀ S ⊆ Finset.Icc 1 (n - 1), Nat.sqfreeCore (∏ j ∈ S, a j) < aₙ) := rfl

/-- Full Section 3 admissibility of $a_1, \dots, a_n$. -/
def AdmissibleSequence (n : ℕ) (p₁ p₂ : ℕ) (b₁ c₁ b₂ c₂ : ℤ) (a : ℕ → ℕ) : Prop :=
  AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a ∧ AdmissibleLastTerm n p₁ p₂ b₁ c₁ c₂ a (a n)

/-- Definitional unfolding of `AdmissibleSequence`. -/
theorem admissibleSequence_def (n : ℕ) (p₁ p₂ : ℕ) (b₁ c₁ b₂ c₂ : ℤ) (a : ℕ → ℕ) :
    AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a =
      (AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a ∧ AdmissibleLastTerm n p₁ p₂ b₁ c₁ c₂ a (a n)) :=
  rfl

/-! ### CRT, Prachar, and Finite-Modification Density Helpers -/

private lemma not_dvd_of_legendreSym_eq_one {p : ℕ} (hp : p.Prime) {z : ℤ}
    (hleg : @legendreSym p ⟨hp⟩ z = 1) : ¬ ((p : ℤ) ∣ z) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hdvd
  have h0 : (z : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mpr hdvd
  rw [(legendreSym.eq_zero_iff p z).mpr h0] at hleg
  norm_num at hleg

private lemma exists_nat_modEq_int_and_coprime {p : ℕ} (hp : p.Prime) {z : ℤ}
    (hz : ¬ ((p : ℤ) ∣ z)) :
    ∃ r : ℕ, Nat.Coprime r p ∧ ∀ x : ℕ, ((p : ℤ) ∣ (x : ℤ) - z) ↔ x ≡ r [MOD p] := by
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let r : ℕ := Int.toNat (z % (p : ℤ))
  have hr_nonneg : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z hp0
  have hr_cast : (r : ℤ) = z % (p : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hr_sub : (p : ℤ) ∣ (r : ℤ) - z := by
    refine ⟨-(z / (p : ℤ)), ?_⟩
    have hdm := Int.emod_add_mul_ediv z (p : ℤ)
    linarith
  have hr_cop : Nat.Coprime r p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hpr
    have hpr_int : (p : ℤ) ∣ (r : ℤ) := Int.natCast_dvd.mpr hpr
    have hpz : (p : ℤ) ∣ z := by
      simpa using dvd_sub hpr_int hr_sub
    exact hz hpz
  refine ⟨r, hr_cop, fun x ↦ ?_⟩
  have hiff_int : ((p : ℤ) ∣ (x : ℤ) - z) ↔ ((p : ℤ) ∣ (x : ℤ) - (r : ℤ)) := by
    constructor
    · intro h
      have h1 := dvd_sub h hr_sub
      simpa using h1
    · intro h
      have h1 := dvd_add h hr_sub
      simpa using h1
  rw [hiff_int, ← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨-k, by linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨-k, by linarith⟩

/-- Simultaneous Chinese remainder theorem over a finite set of pairwise coprime positive moduli:
for any `S : Finset ℕ` of pairwise coprime positive integers and residues `u m` coprime to `m`,
there exists a residue `R < ∏ m ∈ S, m` coprime to `M = ∏ m ∈ S, m` matching `u m` modulo every
`m ∈ S`. -/
theorem exists_crt_coprime_finset (S : Finset ℕ) (hpos : ∀ m ∈ S, 0 < m)
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) (u : ℕ → ℕ)
    (hu : ∀ m ∈ S, Nat.Coprime (u m) m) :
    ∃ R : ℕ,
      let M := ∏ m ∈ S, m
      R < M ∧ M ≠ 0 ∧ Nat.Coprime R M ∧ ∀ m ∈ S, R ≡ u m [MOD m] := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp⟩
  | insert q S' hq_not ih =>
    have hpos' : ∀ m ∈ S', 0 < m := fun m hm ↦ hpos m (Finset.mem_insert_of_mem hm)
    have hcop' : (S' : Set ℕ).Pairwise Nat.Coprime :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert q S'))
    have hu' : ∀ m ∈ S', Nat.Coprime (u m) m := fun m hm ↦ hu m (Finset.mem_insert_of_mem hm)
    obtain ⟨R', _, hM'0, hRM', hR'mod⟩ := ih hpos' hcop' hu'
    set M' : ℕ := ∏ m ∈ S', m
    have hq_pos : 0 < q := hpos q (Finset.mem_insert_self q S')
    have hqM' : Nat.Coprime M' q := by
      refine Nat.Coprime.prod_left fun m hm ↦ ?_
      exact hcop (Finset.mem_insert_of_mem hm) (Finset.mem_insert_self q S')
        (ne_of_mem_of_not_mem hm hq_not)
    let crt := Nat.chineseRemainder hqM' R' (u q)
    have hM_eq : (∏ m ∈ insert q S', m) = q * M' := Finset.prod_insert hq_not
    have hM_pos : 0 < q * M' := Nat.mul_pos hq_pos (Nat.pos_of_ne_zero hM'0)
    refine ⟨crt.1 % (q * M'), ?_⟩
    dsimp only
    rw [hM_eq]
    have hcrt_mod : crt.1 % (q * M') ≡ crt.1 [MOD q * M'] := Nat.mod_modEq crt.1 (q * M')
    have hcrt_M' : crt.1 % (q * M') ≡ R' [MOD M'] :=
      (hcrt_mod.of_dvd (dvd_mul_left M' q)).trans crt.2.1
    have hcrt_q : crt.1 % (q * M') ≡ u q [MOD q] :=
      (hcrt_mod.of_dvd (dvd_mul_right q M')).trans crt.2.2
    refine ⟨Nat.mod_lt _ hM_pos, hM_pos.ne', ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.Coprime, hcrt_q.gcd_eq]
        exact hu q (Finset.mem_insert_self q S')
      · rw [Nat.Coprime, hcrt_M'.gcd_eq]
        exact hRM'
    · intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hcrt_q
      · exact (hcrt_M'.of_dvd (Finset.dvd_prod_of_mem id hm')).trans (hR'mod m hm')

/-- Finite-modification invariance of asymptotic natural density: if `A` and `B` differ on
finitely many elements (`(A \ B).Finite` and `(B \ A).Finite`) and `A` has asymptotic density
`d`, then `B` also has asymptotic density `d`. -/
theorem hasAsymptoticDensity_congr_finite_diff {A B : Set ℕ} {d : ℝ}
    (hAB : (A \ B).Finite) (hBA : (B \ A).Finite)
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
    simpa using hA.sub hAB.hasAsymptoticDensity_zero
  have hunionB : (A ∩ B) ∪ (B \ A) = B := by
    rw [Set.inter_comm]
    exact Set.inter_union_sdiff B A
  have hdisjB : Disjoint (A ∩ B) (B \ A) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hx₂.2 hx₁.1
  rw [← hunionB]
  simpa using hAB_dens.union_disjoint hdisjB hBA.hasAsymptoticDensity_zero

/-- Combined CRT + Prachar existence and density lemma: for any finite set `S` of pairwise coprime
positive moduli and residues `u m` coprime to `m`, there exist `M ≠ 0` and `R` coprime to `M`
such that for every bound `B`, `{x : ℕ | Squarefree x ∧ x ≡ R [MOD M] ∧ B < x}` has positive
asymptotic density `Nat.squarefreeProgressionDensity M R` and contains an element `x > B`
satisfying `x ≡ u m [MOD m]` for all `m ∈ S`. -/
theorem exists_gt_squarefree_and_crt (S : Finset ℕ) (hpos : ∀ m ∈ S, 0 < m)
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) (u : ℕ → ℕ)
    (hu : ∀ m ∈ S, Nat.Coprime (u m) m) (B : ℕ) :
    ∃ x > B, Squarefree x ∧ (∀ m ∈ S, x ≡ u m [MOD m]) ∧
      ∃ M R : ℕ, M ≠ 0 ∧ Nat.Coprime R M ∧
        0 < Nat.squarefreeProgressionDensity M R ∧
        ProbabilityTheory.HasAsymptoticDensity
          {y : ℕ | Squarefree y ∧ y ≡ R [MOD M] ∧ B < y}
          (Nat.squarefreeProgressionDensity M R) := by
  obtain ⟨R, _, hM0, hRM, hRmod⟩ := exists_crt_coprime_finset S hpos hcop u hu
  set M : ℕ := ∏ m ∈ S, m
  have hgcd_sq : Squarefree (Nat.gcd M R) := by
    rw [hRM.symm.gcd_eq_one]
    exact squarefree_one
  obtain ⟨hpos_d, hdens_full⟩ := squarefree_modEq_hasPosAsymptoticDensity hM0 hgcd_sq
  let fullSet : Set ℕ := {y : ℕ | Squarefree y ∧ y ≡ R [MOD M]}
  let tailSet : Set ℕ := {y : ℕ | Squarefree y ∧ y ≡ R [MOD M] ∧ B < y}
  have hAB : (fullSet \ tailSet).Finite := by
    refine (Set.finite_Iic B).subset fun y hy ↦ ?_
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Iic, fullSet, tailSet] at hy ⊢
    obtain ⟨⟨h1, h2⟩, hnot⟩ := hy
    by_contra hgt
    exact hnot ⟨h1, h2, by omega⟩
  have hBA : (tailSet \ fullSet).Finite := by
    have hempty : tailSet \ fullSet = ∅ := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, fullSet,
        tailSet]
      tauto
    rw [hempty]
    exact Set.finite_empty
  have hdens_tail :
      ProbabilityTheory.HasAsymptoticDensity tailSet (Nat.squarefreeProgressionDensity M R) :=
    hasAsymptoticDensity_congr_finite_diff hAB hBA hdens_full
  obtain ⟨x, hxB, hx_sq, hx_mod⟩ := Nat.exists_gt_squarefree_and_modEq B hM0 hgcd_sq
  refine ⟨x, hxB, hx_sq, fun m hm ↦ ?_, M, R, hM0, hRM, hpos_d, hdens_tail⟩
  exact (hx_mod.of_dvd (Finset.dvd_prod_of_mem id hm)).trans (hRmod m hm)

/-! ### Existence of Base Parameters and Admissible Prefixes -/

/-- Step 1 existence: $(p_1, p_2, b_1, c_1, b_2, c_2) = (3, 5, 2, 1, 2, 1)$ is an admissible base
parameter tuple. -/
theorem exists_admissibleBaseParams :
    ∃ p₁ p₂ b₁ c₁ b₂ c₂, AdmissibleBaseParams p₁ p₂ b₁ c₁ b₂ c₂ := by
  refine ⟨3, 5, 2, 1, 2, 1, ?_⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by omega, fun hp₁ ↦ ?_, fun hp₁ ↦ ?_, by omega, fun hp₂ ↦ ?_, fun hp₂ ↦ ?_⟩
  · have : Fact (3 : ℕ).Prime := ⟨hp₁⟩
    intro h1
    rcases (legendreSym.eq_one_iff 3 (by decide +revert : ((2 : ℤ) : ZMod 3) ≠ 0)).mp h1 with
      ⟨x, hx⟩
    fin_cases x <;> exact absurd hx (by decide +revert)
  · have : Fact (3 : ℕ).Prime := ⟨hp₁⟩
    exact legendreSym.at_one 3
  · have : Fact (5 : ℕ).Prime := ⟨hp₂⟩
    intro h1
    rcases (legendreSym.eq_one_iff 5 (by decide +revert : ((2 : ℤ) : ZMod 5) ≠ 0)).mp h1 with
      ⟨x, hx⟩
    fin_cases x <;> exact absurd hx (by decide +revert)
  · have : Fact (5 : ℕ).Prime := ⟨hp₂⟩
    exact legendreSym.at_one 5

private lemma exists_squarefree_mod_two_primes {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp12 : p₁ ≠ p₂) {z₁ z₂ : ℤ} (hz₁ : ¬ ((p₁ : ℤ) ∣ z₁)) (hz₂ : ¬ ((p₂ : ℤ) ∣ z₂))
    (B : ℕ) :
    ∃ x > B, Squarefree x ∧ ((p₁ : ℤ) ∣ (x : ℤ) - z₁) ∧ ((p₂ : ℤ) ∣ (x : ℤ) - z₂) := by
  obtain ⟨r₁, hr₁_cop, hr₁_iff⟩ := exists_nat_modEq_int_and_coprime hp₁ hz₁
  obtain ⟨r₂, hr₂_cop, hr₂_iff⟩ := exists_nat_modEq_int_and_coprime hp₂ hz₂
  let S : Finset ℕ := {p₁, p₂}
  have hpos : ∀ m ∈ S, 0 < m := by
    intro m hm
    rcases Finset.mem_insert.mp hm with hmp₁ | hm'
    · subst hmp₁; exact hp₁.pos
    · rcases Finset.mem_singleton.mp hm' with hmp₂
      subst hmp₂; exact hp₂.pos
  have hcop : (S : Set ℕ).Pairwise Nat.Coprime := by
    intro m₁ hm₁ m₂ hm₂ hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, S] at hm₁ hm₂
    rcases hm₁ with hm₁1 | hm₁2 <;> rcases hm₂ with hm₂1 | hm₂2
    · subst hm₁1; subst hm₂1; exact (hne rfl).elim
    · subst hm₁1; subst hm₂2; exact (Nat.coprime_primes hp₁ hp₂).mpr hne
    · subst hm₁2; subst hm₂1; exact (Nat.coprime_primes hp₂ hp₁).mpr hne
    · subst hm₁2; subst hm₂2; exact (hne rfl).elim
  let u : ℕ → ℕ := fun m ↦ if m = p₁ then r₁ else r₂
  have hu : ∀ m ∈ S, Nat.Coprime (u m) m := by
    intro m hm
    rcases Finset.mem_insert.mp hm with hmp₁ | hm'
    · subst hmp₁; simpa [u] using hr₁_cop
    · rcases Finset.mem_singleton.mp hm' with hmp₂
      subst hmp₂; simpa [u, hp12.symm] using hr₂_cop
  obtain ⟨x, hxB, hx_sq, hx_mod, _⟩ := exists_gt_squarefree_and_crt S hpos hcop u hu B
  refine ⟨x, hxB, hx_sq, (hr₁_iff x).mpr ?_, (hr₂_iff x).mpr ?_⟩
  · have h := hx_mod p₁ (Finset.mem_insert_self p₁ {p₂})
    simpa [u] using h
  · have h := hx_mod p₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂))
    simpa [u, hp12.symm] using h

/-- Inductive existence of Steps 1–5: for every $n \ge 4$ and any admissible base parameters, there
exists a sequence $a : \mathbb{N} \to \mathbb{N}$ satisfying `AdmissiblePrefix`. -/
theorem exists_admissiblePrefix {n : ℕ} (hn : 4 ≤ n) {p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ}
    (hbase : AdmissibleBaseParams p₁ p₂ b₁ c₁ b₂ c₂) :
    ∃ a : ℕ → ℕ, AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a := by
  have hbase_copy := hbase
  obtain ⟨hp₁, _, hp₂, _, hp12, hb₁, _, hc₁, hb₂, _, _⟩ := hbase
  have hprefix_up_to : ∀ k : ℕ, 1 ≤ k → k ≤ n - 3 →
      ∃ a : ℕ → ℕ, a 1 = p₁ * p₂ ∧
        ∀ i ∈ Finset.Icc 2 k,
          Squarefree (a i) ∧
          ((p₁ : ℤ) ∣ (a i : ℤ) - b₁) ∧
          ((p₂ : ℤ) ∣ (a i : ℤ) - b₂) ∧
          ∀ T ⊆ Finset.Icc 1 i, Nat.sqfreeCore (∏ j ∈ T.erase i, a j) < a i := by
    intro k hk1 hkn
    induction k, hk1 using Nat.le_induction with
    | base =>
      refine ⟨fun _ ↦ p₁ * p₂, rfl, fun i hi ↦ ?_⟩
      simp at hi
    | succ m hm1 ih =>
      obtain ⟨a, ha1, ha_ih⟩ := ih (by omega)
      let B : ℕ :=
        (Finset.Icc 1 (m + 1)).powerset.sup
          (fun T ↦ Nat.sqfreeCore (∏ j ∈ T.erase (m + 1), a j))
      obtain ⟨x, hxB, hx_sq, hxp₁, hxp₂⟩ :=
        exists_squarefree_mod_two_primes hp₁ hp₂ hp12 hb₁ hb₂ B
      refine ⟨Function.update a (m + 1) x, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), ha1]
      · intro i hi
        rw [Finset.mem_Icc] at hi
        rcases lt_or_eq_of_le hi.2 with him | rfl
        · have hne : i ≠ m + 1 := by omega
          rw [Function.update_of_ne hne]
          obtain ⟨hsq_i, hp1_i, hp2_i, hgt_i⟩ := ha_ih i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
          refine ⟨hsq_i, hp1_i, hp2_i, fun T hT ↦ ?_⟩
          have hprod_eq :
              (∏ j ∈ T.erase i, Function.update a (m + 1) x j) = ∏ j ∈ T.erase i, a j := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hj_le : j ≤ i := (Finset.mem_Icc.mp (hT (Finset.mem_of_mem_erase hj))).2
            exact Function.update_of_ne (by omega) _ _
          rw [hprod_eq]
          exact hgt_i T hT
        · rw [Function.update_self]
          refine ⟨hx_sq, hxp₁, hxp₂, fun T hT ↦ ?_⟩
          have hprod_eq :
              (∏ j ∈ T.erase (m + 1), Function.update a (m + 1) x j) =
                ∏ j ∈ T.erase (m + 1), a j := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hj_ne : j ≠ m + 1 := (Finset.mem_erase.mp hj).1
            exact Function.update_of_ne hj_ne _ _
          rw [hprod_eq]
          have hle_B : Nat.sqfreeCore (∏ j ∈ T.erase (m + 1), a j) ≤ B :=
            Finset.le_sup (f := fun T ↦ Nat.sqfreeCore (∏ j ∈ T.erase (m + 1), a j))
              (Finset.mem_powerset.mpr hT)
          exact lt_of_le_of_lt hle_B hxB
  obtain ⟨a₀, ha₀1, ha₀_mid⟩ := hprefix_up_to (n - 3) (by omega) le_rfl
  let target₁ : ℤ := if Even n then b₁ else c₁
  have htarget₁ : ¬ ((p₁ : ℤ) ∣ target₁) := by
    dsimp only [target₁]
    split_ifs with hev
    · exact hb₁
    · exact not_dvd_of_legendreSym_eq_one hp₁ (hc₁ hp₁)
  let B₂ : ℕ :=
    (Finset.Icc 1 (n - 2)).powerset.sup
      (fun T ↦ Nat.sqfreeCore (∏ j ∈ T.erase (n - 2), a₀ j))
  obtain ⟨x₂, hx₂B, hx₂_sq, hx₂p₁, hx₂p₂⟩ :=
    exists_squarefree_mod_two_primes hp₁ hp₂ hp12 htarget₁ hb₂ B₂
  let a₁ : ℕ → ℕ := Function.update a₀ (n - 2) x₂
  let x₃ : ℕ :=
    if Even n then Nat.sqfreeCore (∏ j ∈ Finset.Icc 1 (n - 2), a₁ j)
    else Nat.sqfreeCore (∏ j ∈ Finset.Icc 1 (n - 3), a₁ j)
  refine ⟨Function.update a₁ (n - 1) x₃, hn, hbase_copy, ?_, ?_, ?_, ?_⟩
  · dsimp only [a₁]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), ha₀1]
  · intro i hi
    have hi_bounds := Finset.mem_Icc.mp hi
    dsimp only [a₁]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    obtain ⟨hsq_i, hp1_i, hp2_i, hgt_i⟩ := ha₀_mid i hi
    refine ⟨hsq_i, hp1_i, hp2_i, fun T hT ↦ ?_⟩
    have hprod_eq :
        (∏ j ∈ T.erase i, Function.update (Function.update a₀ (n - 2) x₂) (n - 1) x₃ j) =
          ∏ j ∈ T.erase i, a₀ j := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ i := (Finset.mem_Icc.mp (hT (Finset.mem_of_mem_erase hj))).2
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rw [hprod_eq]
    exact hgt_i T hT
  · dsimp only [a₁]
    rw [Function.update_of_ne (by omega), Function.update_self]
    refine ⟨hx₂_sq, hx₂p₁, hx₂p₂, fun T hT ↦ ?_⟩
    have hprod_eq :
        (∏ j ∈ T.erase (n - 2), Function.update (Function.update a₀ (n - 2) x₂) (n - 1) x₃ j) =
          ∏ j ∈ T.erase (n - 2), a₀ j := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_ne : j ≠ n - 2 := (Finset.mem_erase.mp hj).1
      have hj_le : j ≤ n - 2 := (Finset.mem_Icc.mp (hT (Finset.mem_of_mem_erase hj))).2
      rw [Function.update_of_ne (by omega), Function.update_of_ne hj_ne]
    rw [hprod_eq]
    have hle_B₂ : Nat.sqfreeCore (∏ j ∈ T.erase (n - 2), a₀ j) ≤ B₂ :=
      Finset.le_sup (f := fun T ↦ Nat.sqfreeCore (∏ j ∈ T.erase (n - 2), a₀ j))
        (Finset.mem_powerset.mpr hT)
    exact lt_of_le_of_lt hle_B₂ hx₂B
  · rw [Function.update_self]
    dsimp only [x₃]
    split_ifs with hev
    · congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n - 2 := (Finset.mem_Icc.mp hj).2
      exact (Function.update_of_ne (show j ≠ n - 1 by omega) _ a₁).symm
    · congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n - 3 := (Finset.mem_Icc.mp hj).2
      exact (Function.update_of_ne (show j ≠ n - 1 by omega) _ a₁).symm

/-! ### Structural Properties of Admissible Prefixes and Sequences -/

/-- $p_1 \mid a_1$. -/
theorem AdmissiblePrefix.p₁_dvd_one {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) : p₁ ∣ a 1 := by
  rw [hpre.2.2.1]
  exact dvd_mul_right p₁ p₂

/-- $p_2 \mid a_1$. -/
theorem AdmissiblePrefix.p₂_dvd_one {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) : p₂ ∣ a 1 := by
  rw [hpre.2.2.1]
  exact dvd_mul_left p₂ p₁

/-- For every $2 \le i \le n - 2$, $p_1 \nmid a_i$. -/
theorem AdmissiblePrefix.p₁_not_dvd_of_mem_Icc {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) {i : ℕ}
    (hi : i ∈ Finset.Icc 2 (n - 2)) : ¬ p₁ ∣ a i := by
  obtain ⟨hn, ⟨hp₁, _, _, _, _, hb₁, _, hc₁, _, _, _⟩, _, hmid, hpen, _⟩ := hpre
  have hi_bounds := Finset.mem_Icc.mp hi
  intro hp₁_ai
  have hp₁_int : (p₁ : ℤ) ∣ (a i : ℤ) := Int.natCast_dvd.mpr hp₁_ai
  rcases lt_or_eq_of_le hi_bounds.2 with hlt | rfl
  · obtain ⟨_, hp₁_sub, _, _⟩ := hmid i (Finset.mem_Icc.mpr ⟨hi_bounds.1, by omega⟩)
    have hp₁_b₁ : (p₁ : ℤ) ∣ b₁ := by simpa using dvd_sub hp₁_int hp₁_sub
    exact hb₁ hp₁_b₁
  · obtain ⟨_, hp₁_sub, _, _⟩ := hpen
    have hp₁_t : (p₁ : ℤ) ∣ (if Even n then b₁ else c₁) := by
      simpa using dvd_sub hp₁_int hp₁_sub
    split_ifs at hp₁_t with hev
    · exact hb₁ hp₁_t
    · exact not_dvd_of_legendreSym_eq_one hp₁ (hc₁ hp₁) hp₁_t

/-- For every $2 \le i \le n - 2$, $p_2 \nmid a_i$. -/
theorem AdmissiblePrefix.p₂_not_dvd_of_mem_Icc {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) {i : ℕ}
    (hi : i ∈ Finset.Icc 2 (n - 2)) : ¬ p₂ ∣ a i := by
  obtain ⟨hn, ⟨_, _, _, _, _, _, _, _, hb₂, _, _⟩, _, hmid, hpen, _⟩ := hpre
  have hi_bounds := Finset.mem_Icc.mp hi
  intro hp₂_ai
  have hp₂_int : (p₂ : ℤ) ∣ (a i : ℤ) := Int.natCast_dvd.mpr hp₂_ai
  rcases lt_or_eq_of_le hi_bounds.2 with hlt | rfl
  · obtain ⟨_, _, hp₂_sub, _⟩ := hmid i (Finset.mem_Icc.mpr ⟨hi_bounds.1, by omega⟩)
    have hp₂_b₂ : (p₂ : ℤ) ∣ b₂ := by simpa using dvd_sub hp₂_int hp₂_sub
    exact hb₂ hp₂_b₂
  · obtain ⟨_, _, hp₂_sub, _⟩ := hpen
    have hp₂_b₂ : (p₂ : ℤ) ∣ b₂ := by simpa using dvd_sub hp₂_int hp₂_sub
    exact hb₂ hp₂_b₂

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact (hp.not_dvd_one hdvd).elim
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s', h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma prime_dvd_sqfreeCore_prod_Icc {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (f : ℕ → ℕ)
    (hf1 : p ∣ f 1) (hf1_sq : ¬ p ^ 2 ∣ f 1) (hother : ∀ j ∈ Finset.Icc 2 k, ¬ p ∣ f j) :
    p ∣ Nat.sqfreeCore (∏ j ∈ Finset.Icc 1 k, f j) := by
  have h1_mem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
  set P : ℕ := ∏ j ∈ Finset.Icc 1 k, f j
  have hp_dvd_P : p ∣ P := dvd_trans hf1 (Finset.dvd_prod_of_mem f h1_mem)
  by_contra hp_not_core
  have hp_dvd_root_sq : p ∣ (Nat.sqfreeRoot P) ^ 2 := by
    have hmul : p ∣ (Nat.sqfreeRoot P) ^ 2 * Nat.sqfreeCore P := by
      rwa [Nat.sqfreeRoot_sq_mul_sqfreeCore]
    rcases hp.dvd_mul.mp hmul with h1 | h2
    · exact h1
    · exact (hp_not_core h2).elim
  have hp_dvd_root : p ∣ Nat.sqfreeRoot P := hp.dvd_of_dvd_pow hp_dvd_root_sq
  have hp2_dvd_P : p ^ 2 ∣ P := by
    rw [← Nat.sqfreeRoot_sq_mul_sqfreeCore P]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp_dvd_root 2) _
  have herase : (Finset.Icc 1 k).erase 1 = Finset.Icc 2 k := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  have hP_split : P = f 1 * ∏ j ∈ Finset.Icc 2 k, f j := by
    dsimp only [P]
    rw [← Finset.mul_prod_erase (Finset.Icc 1 k) f h1_mem, herase]
  have hp_not_rest : ¬ p ∣ ∏ j ∈ Finset.Icc 2 k, f j := by
    intro hdvd
    obtain ⟨j, hj, hpj⟩ := prime_dvd_finset_prod hp (Finset.Icc 2 k) f hdvd
    exact hother j hj hpj
  have hcop : Nat.Coprime (p ^ 2) (∏ j ∈ Finset.Icc 2 k, f j) :=
    (hp.coprime_iff_not_dvd.mpr hp_not_rest).pow_left 2
  rw [hP_split] at hp2_dvd_P
  exact hf1_sq (hcop.dvd_of_dvd_mul_right hp2_dvd_P)

/-- $p_1 \mid a_{n-1}$. -/
theorem AdmissiblePrefix.p₁_dvd_penult {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) : p₁ ∣ a (n - 1) := by
  have hp₁ : p₁.Prime := hpre.2.1.1
  have hp₂ : p₂.Prime := hpre.2.1.2.2.1
  have hp12 : p₁ ≠ p₂ := hpre.2.1.2.2.2.2.1
  have ha1 : a 1 = p₁ * p₂ := hpre.2.2.1
  have hn : 4 ≤ n := hpre.1
  have hf1_sq : ¬ p₁ ^ 2 ∣ a 1 := by
    rw [ha1, sq]
    intro hdvd
    have hp₁_p₂ : p₁ ∣ p₂ := Nat.mul_dvd_mul_iff_left hp₁.pos |>.mp hdvd
    exact hp12 ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hp₁_p₂)
  rw [hpre.2.2.2.2.2]
  split_ifs with hev
  · exact prime_dvd_sqfreeCore_prod_Icc hp₁ (by omega) a hpre.p₁_dvd_one hf1_sq
      fun j hj ↦ hpre.p₁_not_dvd_of_mem_Icc hj
  · exact prime_dvd_sqfreeCore_prod_Icc hp₁ (by omega) a hpre.p₁_dvd_one hf1_sq
      fun j hj ↦ by
        have hj_b := Finset.mem_Icc.mp hj
        exact hpre.p₁_not_dvd_of_mem_Icc (Finset.mem_Icc.mpr ⟨hj_b.1, by omega⟩)

/-- $p_2 \mid a_{n-1}$. -/
theorem AdmissiblePrefix.p₂_dvd_penult {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) : p₂ ∣ a (n - 1) := by
  have hp₁ : p₁.Prime := hpre.2.1.1
  have hp₂ : p₂.Prime := hpre.2.1.2.2.1
  have hp12 : p₁ ≠ p₂ := hpre.2.1.2.2.2.2.1
  have ha1 : a 1 = p₁ * p₂ := hpre.2.2.1
  have hn : 4 ≤ n := hpre.1
  have hf1_sq : ¬ p₂ ^ 2 ∣ a 1 := by
    rw [ha1, sq, mul_comm p₁ p₂]
    intro hdvd
    have hp₂_p₁ : p₂ ∣ p₁ := Nat.mul_dvd_mul_iff_left hp₂.pos |>.mp hdvd
    exact hp12.symm ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp hp₂_p₁)
  rw [hpre.2.2.2.2.2]
  split_ifs with hev
  · exact prime_dvd_sqfreeCore_prod_Icc hp₂ (by omega) a hpre.p₂_dvd_one hf1_sq
      fun j hj ↦ hpre.p₂_not_dvd_of_mem_Icc hj
  · exact prime_dvd_sqfreeCore_prod_Icc hp₂ (by omega) a hpre.p₂_dvd_one hf1_sq
      fun j hj ↦ by
        have hj_b := Finset.mem_Icc.mp hj
        exact hpre.p₂_not_dvd_of_mem_Icc (Finset.mem_Icc.mpr ⟨hj_b.1, by omega⟩)

/-- Every entry $a_1, \dots, a_{n-1}$ of an admissible prefix is square-free. -/
theorem AdmissiblePrefix.squarefree_of_mem_Icc {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 (n - 1)) : Squarefree (a i) := by
  obtain ⟨hn, ⟨hp₁, _, hp₂, _, hp12, _⟩, ha1, hmid, hpen, hlast⟩ := hpre
  have hi_bounds := Finset.mem_Icc.mp hi
  rcases eq_or_lt_of_le hi_bounds.1 with rfl | hi2
  · rw [ha1]
    exact (Nat.squarefree_mul ((Nat.coprime_primes hp₁ hp₂).mpr hp12)).mpr
      ⟨hp₁.squarefree, hp₂.squarefree⟩
  · rcases lt_or_eq_of_le hi_bounds.2 with hi_lt_pen | rfl
    · rcases lt_or_eq_of_le (by omega : i ≤ n - 2) with hi_le_mid | rfl
      · exact (hmid i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
      · exact hpen.1
    · rw [hlast]
      split_ifs <;> exact Nat.squarefree_sqfreeCore _

/-- Every entry $a_1, \dots, a_{n-1}$ of an admissible prefix satisfies $2 \le a_i$. -/
theorem AdmissiblePrefix.two_le_of_mem_Icc {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 (n - 1)) : 2 ≤ a i := by
  have hsq := hpre.squarefree_of_mem_Icc hi
  have hp₁_pen := hpre.p₁_dvd_penult
  have hne0 : a i ≠ 0 := hsq.ne_zero
  obtain ⟨hn, ⟨hp₁, _, hp₂, _, _, _, _, _, _, hb₂_leg, _⟩, ha1, hmid, hpen, _⟩ := hpre
  have hi_bounds := Finset.mem_Icc.mp hi
  rcases eq_or_lt_of_le hi_bounds.1 with rfl | hi2
  · rw [ha1]
    have := hp₁.two_le
    have := hp₂.two_le
    nlinarith
  · rcases lt_or_eq_of_le hi_bounds.2 with hi_lt_pen | rfl
    · have hp₂_sub : (p₂ : ℤ) ∣ (a i : ℤ) - b₂ := by
        rcases lt_or_eq_of_le (by omega : i ≤ n - 2) with hi_le_mid | rfl
        · exact (hmid i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.2.1
        · exact hpen.2.2.1
      have hne1 : a i ≠ 1 := by
        intro h1
        rw [h1, Nat.cast_one] at hp₂_sub
        have : Fact p₂.Prime := ⟨hp₂⟩
        have hmod : (b₂ : ZMod p₂) = 1 := by
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (1 - b₂) p₂).mpr hp₂_sub
          push_cast at hz
          exact (sub_eq_zero.mp hz).symm
        have h1_leg : quadraticChar (ZMod p₂) (1 : ZMod p₂) = 1 :=
          map_one (quadraticChar (ZMod p₂))
        have hleg1 : legendreSym p₂ b₂ = 1 := by
          rw [legendreSym, hmod]
          exact h1_leg
        exact hb₂_leg hp₂ hleg1
      omega
    · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hp₁_pen
      have := hp₁.two_le
      omega

/-- No nonempty subset $S \subseteq \{1, \dots, n - 2\}$ of an admissible prefix has a square
product $\prod_{j \in S} a_j$. -/
theorem AdmissiblePrefix.not_isSquare_subprod {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 (n - 2)) (hSne : S.Nonempty) :
    ¬ IsSquare (∏ j ∈ S, a j) := by
  intro hsq_prod
  have hn := hpre.1
  have hsq_all : ∀ i ∈ S, Squarefree (a i) := fun i hi ↦
    hpre.squarefree_of_mem_Icc (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp (hS hi)).1, by have := (Finset.mem_Icc.mp (hS hi)).2; omega⟩)
  have hall := (prod_isSquare_iff_forall_eq_sqfreeCore S a hsq_all).mp hsq_prod
  set m : ℕ := S.max' hSne
  have hmS : m ∈ S := Finset.max'_mem S hSne
  have hm_bounds := Finset.mem_Icc.mp (hS hmS)
  have hS_sub : S ⊆ Finset.Icc 1 m := fun j hj ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hj)).1, Finset.le_max' S j hj⟩
  have heq := hall m hmS
  have hlt : Nat.sqfreeCore (∏ j ∈ S.erase m, a j) < a m := by
    rcases eq_or_lt_of_le hm_bounds.1 with hm1 | hm2
    · have herase : S.erase m = ∅ := by
        ext j
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨hjm, hjS⟩
          have hj_ge := (Finset.mem_Icc.mp (hS_sub hjS)).1
          have hj_le := (Finset.mem_Icc.mp (hS_sub hjS)).2
          omega
        · simp
      rw [herase, Finset.prod_empty, Nat.sqfreeCore_one]
      have h2 := hpre.two_le_of_mem_Icc (Finset.mem_Icc.mpr ⟨hm_bounds.1, by omega⟩)
      omega
    · rcases lt_or_eq_of_le hm_bounds.2 with hm_mid | hm_end
      · exact (hpre.2.2.2.1 m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.2.2 S hS_sub
      · rw [hm_end] at hS_sub ⊢
        exact hpre.2.2.2.2.1.2.2.2 S hS_sub
  omega

/-- The entries $a_1, \dots, a_{n-1}$ of an admissible prefix are pairwise distinct. -/
theorem AdmissiblePrefix.injOn_Icc {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) :
    Set.InjOn a (Finset.Icc 1 (n - 1)) := by
  have hn := hpre.1
  have hinj_init : Set.InjOn a (Finset.Icc 1 (n - 2)) := by
    intro i hi j hj hij
    by_contra hne
    have hsq_ij : IsSquare (∏ k ∈ ({i, j} : Finset ℕ), a k) := by
      rw [Finset.prod_pair hne, hij]
      exact ⟨a j, by ring⟩
    have hsub : ({i, j} : Finset ℕ) ⊆ Finset.Icc 1 (n - 2) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hi
      · rcases Finset.mem_singleton.mp hk' with rfl
        exact hj
    exact hpre.not_isSquare_subprod hsub ⟨i, Finset.mem_insert_self i {j}⟩ hsq_ij
  intro i hi j hj hij
  have hi_bounds := Finset.mem_Icc.mp hi
  have hj_bounds := Finset.mem_Icc.mp hj
  have hpen_ne : ∀ k ∈ Finset.Icc 1 (n - 2), a k ≠ a (n - 1) := by
    intro k hk heq
    have hk_bounds := Finset.mem_Icc.mp hk
    rw [hpre.2.2.2.2.2] at heq
    split_ifs at heq with hev
    · set I : Finset ℕ := Finset.Icc 1 (n - 2)
      set P : ℕ := ∏ r ∈ I, a r
      have hk0 : a k ≠ 0 :=
        (hpre.squarefree_of_mem_Icc (Finset.mem_Icc.mpr ⟨hk_bounds.1, by omega⟩)).ne_zero
      have hmul : a k * ∏ r ∈ I.erase k, a r = (Nat.sqfreeRoot P) ^ 2 * a k := by
        dsimp only [P] at *
        rw [Finset.mul_prod_erase I a hk]
        conv_lhs => rw [← Nat.sqfreeRoot_sq_mul_sqfreeCore (∏ r ∈ I, a r)]
        rw [← heq]
      have hsq_erase : IsSquare (∏ r ∈ I.erase k, a r) := by
        refine ⟨Nat.sqfreeRoot P, ?_⟩
        rw [← sq]
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk0) (by linarith)
      have hcard_I : 2 ≤ I.card := by
        dsimp only [I]
        rw [Nat.card_Icc]
        omega
      have hne_erase : (I.erase k).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hk]; omega)
      exact hpre.not_isSquare_subprod (Finset.erase_subset k I) hne_erase hsq_erase
    · set I : Finset ℕ := Finset.Icc 1 (n - 3)
      by_cases hkI : k ∈ I
      · set P : ℕ := ∏ r ∈ I, a r
        have hk0 : a k ≠ 0 :=
          (hpre.squarefree_of_mem_Icc (Finset.mem_Icc.mpr ⟨hk_bounds.1, by omega⟩)).ne_zero
        have hmul : a k * ∏ r ∈ I.erase k, a r = (Nat.sqfreeRoot P) ^ 2 * a k := by
          dsimp only [P] at *
          rw [Finset.mul_prod_erase I a hkI]
          conv_lhs => rw [← Nat.sqfreeRoot_sq_mul_sqfreeCore (∏ r ∈ I, a r)]
          rw [← heq]
        have hsq_erase : IsSquare (∏ r ∈ I.erase k, a r) := by
          refine ⟨Nat.sqfreeRoot P, ?_⟩
          rw [← sq]
          exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk0) (by linarith)
        have hcard_I : 2 ≤ I.card := by
          have hn5 : 5 ≤ n := by
            by_contra hlt5
            have hn4 : n = 4 := by omega
            subst hn4
            exact hev (by decide)
          dsimp only [I]
          rw [Nat.card_Icc]
          omega
        have hne_erase : (I.erase k).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hkI]; omega)
        have hsub_I : I.erase k ⊆ Finset.Icc 1 (n - 2) := fun r hr ↦ by
          have hr_b := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hr)
          exact Finset.mem_Icc.mpr ⟨hr_b.1, by omega⟩
        exact hpre.not_isSquare_subprod hsub_I hne_erase hsq_erase
      · have hk_eq : k = n - 2 := by
          simp only [I, Finset.mem_Icc, not_and_or, not_le] at hkI
          omega
        subst hk_eq
        have herase : (Finset.Icc 1 (n - 2)).erase (n - 2) = Finset.Icc 1 (n - 3) := by
          ext r
          simp only [Finset.mem_erase, Finset.mem_Icc]
          omega
        have hlt := hpre.2.2.2.2.1.2.2.2 (Finset.Icc 1 (n - 2)) (Finset.Subset.refl _)
        rw [herase] at hlt
        dsimp only [I] at heq
        omega
  rcases lt_or_eq_of_le hi_bounds.2 with hi_lt | rfl
  · rcases lt_or_eq_of_le hj_bounds.2 with hj_lt | rfl
    · exact hinj_init (Finset.mem_Icc.mpr ⟨hi_bounds.1, by omega⟩)
        (Finset.mem_Icc.mpr ⟨hj_bounds.1, by omega⟩) hij
    · exact (hpen_ne i (Finset.mem_Icc.mpr ⟨hi_bounds.1, by omega⟩) hij).elim
  · rcases lt_or_eq_of_le hj_bounds.2 with hj_lt | rfl
    · exact (hpen_ne j (Finset.mem_Icc.mpr ⟨hj_bounds.1, by omega⟩) hij.symm).elim
    · rfl

/-- Every entry $a_1, \dots, a_n$ of an admissible sequence is square-free. -/
theorem AdmissibleSequence.squarefree_of_mem_Icc {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hseq : AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 n) : Squarefree (a i) := by
  have hi_bounds := Finset.mem_Icc.mp hi
  rcases lt_or_eq_of_le hi_bounds.2 with hi_lt | rfl
  · exact hseq.1.squarefree_of_mem_Icc (Finset.mem_Icc.mpr ⟨hi_bounds.1, by omega⟩)
  · exact hseq.2.1

/-- Every entry $a_1, \dots, a_n$ of an admissible sequence satisfies $2 \le a_i$. -/
theorem AdmissibleSequence.two_le_of_mem_Icc {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hseq : AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 n) : 2 ≤ a i := by
  have hi_bounds := Finset.mem_Icc.mp hi
  rcases lt_or_eq_of_le hi_bounds.2 with hi_lt | rfl
  · exact hseq.1.two_le_of_mem_Icc (Finset.mem_Icc.mpr ⟨hi_bounds.1, by omega⟩)
  · have hlt := hseq.2.2.2.2.2.2 ∅ (Finset.empty_subset _)
    simp only [Finset.prod_empty, Nat.sqfreeCore_one] at hlt
    omega

/-- All $n$ entries $a_1, \dots, a_n$ of an admissible sequence are pairwise distinct. -/
theorem AdmissibleSequence.injOn_Icc {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hseq : AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a) :
    Set.InjOn a (Finset.Icc 1 n) := by
  have hlt_last : ∀ k ∈ Finset.Icc 1 (n - 1), a k < a n := by
    intro k hk
    have hlt := hseq.2.2.2.2.2.2 {k} (Finset.singleton_subset_iff.mpr hk)
    have hcore := Nat.sqfreeCore_of_squarefree (hseq.1.squarefree_of_mem_Icc hk)
    rw [Finset.prod_singleton, hcore] at hlt
    exact hlt
  intro i hi j hj hij
  have hi_bounds := Finset.mem_Icc.mp hi
  have hj_bounds := Finset.mem_Icc.mp hj
  rcases lt_or_eq_of_le hi_bounds.2 with hi_lt | rfl
  · rcases lt_or_eq_of_le hj_bounds.2 with hj_lt | rfl
    · exact hseq.1.injOn_Icc (Finset.mem_Icc.mpr ⟨hi_bounds.1, by omega⟩)
        (Finset.mem_Icc.mpr ⟨hj_bounds.1, by omega⟩) hij
    · have := hlt_last i (Finset.mem_Icc.mpr ⟨hi_bounds.1, by omega⟩)
      omega
  · rcases lt_or_eq_of_le hj_bounds.2 with hj_lt | rfl
    · have := hlt_last j (Finset.mem_Icc.mpr ⟨hj_bounds.1, by omega⟩)
      omega
    · rfl

/-! ### Positive Asymptotic Density and Existence of $a_n$ -/

private def quadResFinset (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (q - 1)).filter (fun r ↦ ∀ hq : q.Prime, @legendreSym q ⟨hq⟩ (r : ℤ) = 1)

private lemma one_mem_quadResFinset {q : ℕ} (hq : q.Prime) :
    1 ∈ quadResFinset q := by
  simp only [quadResFinset, Finset.mem_filter, Finset.mem_Icc]
  have := hq.two_le
  refine ⟨⟨le_rfl, by omega⟩, fun hq' ↦ ?_⟩
  have : Fact q.Prime := ⟨hq'⟩
  exact legendreSym.at_one q

private lemma coprime_of_mem_quadResFinset {q r : ℕ} (hq : q.Prime) (hr : r ∈ quadResFinset q) :
    Nat.Coprime r q := by
  simp only [quadResFinset, Finset.mem_filter, Finset.mem_Icc] at hr
  rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
  intro hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma legendreSym_eq_one_iff_mod_mem_quadResFinset {q : ℕ} (hq : q.Prime) (aₙ : ℕ) :
    (∀ hq' : q.Prime, @legendreSym q ⟨hq'⟩ (aₙ : ℤ) = 1) ↔ aₙ % q ∈ quadResFinset q := by
  have : Fact q.Prime := ⟨hq⟩
  have hcast : ((aₙ : ℤ) : ZMod q) = (((aₙ % q : ℕ) : ℤ) : ZMod q) := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff aₙ (aₙ % q) q).mpr (Nat.mod_modEq aₙ q).symm
  have hleg_mod : legendreSym q (aₙ : ℤ) = legendreSym q ((aₙ % q : ℕ) : ℤ) := by
    rw [legendreSym, legendreSym, hcast]
  simp only [quadResFinset, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro hall
    have h1 := hall hq
    rw [hleg_mod] at h1
    have hmod_ne0 : aₙ % q ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, legendreSym.at_zero] at h1
      norm_num at h1
    have hmod_lt : aₙ % q < q := Nat.mod_lt aₙ hq.pos
    refine ⟨⟨by omega, by omega⟩, fun _ ↦ ?_⟩
    exact h1
  · rintro ⟨_, h1⟩ _
    rw [hleg_mod]
    exact h1 hq

/-- Step 6 positive density: given any admissible prefix $a_1, \dots, a_{n-1}$, the set of
admissible natural numbers $a_n$ has strictly positive asymptotic natural density. -/
theorem admissibleLastTerm_hasPosAsymptoticDensity {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) :
    ∃ δ > 0, ProbabilityTheory.HasAsymptoticDensity
      {aₙ : ℕ | AdmissibleLastTerm n p₁ p₂ b₁ c₁ c₂ a aₙ} δ := by
  classical
  have hsq_pre : ∀ i ∈ Finset.Icc 1 (n - 1), Squarefree (a i) :=
    fun _ hi ↦ hpre.squarefree_of_mem_Icc hi
  obtain ⟨hn, ⟨hp₁, hp₁2, hp₂, hp₂2, hp12, hb₁, _, hc₁, hb₂, _, hc₂⟩, _, _, _, _⟩ := hpre
  let target₁ : ℤ := if Even n then c₁ else b₁
  have htarget₁ : ¬ ((p₁ : ℤ) ∣ target₁) := by
    dsimp only [target₁]
    split_ifs with hev
    · exact not_dvd_of_legendreSym_eq_one hp₁ (hc₁ hp₁)
    · exact hb₁
  have htarget₂ : ¬ ((p₂ : ℤ) ∣ c₂) := not_dvd_of_legendreSym_eq_one hp₂ (hc₂ hp₂)
  obtain ⟨r₁, hr₁_cop, hr₁_iff⟩ := exists_nat_modEq_int_and_coprime hp₁ htarget₁
  obtain ⟨r₂, hr₂_cop, hr₂_iff⟩ := exists_nat_modEq_int_and_coprime hp₂ htarget₂
  let Pprod : ℕ := ∏ i ∈ Finset.Icc 1 (n - 1), a i
  have hPprod_ne0 : Pprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hsq_pre i hi).ne_zero
  let Q : Finset ℕ := Pprod.primeFactors.filter (fun q ↦ q ≠ 2 ∧ q ≠ p₁ ∧ q ≠ p₂)
  have hQ_spec : ∀ q : ℕ, q ∈ Q ↔
      q.Prime ∧ q ≠ 2 ∧ q ≠ p₁ ∧ q ≠ p₂ ∧ ∃ i ∈ Finset.Icc 1 (n - 1), q ∣ a i := by
    intro q
    simp only [Q, Finset.mem_filter, Nat.mem_primeFactors, ne_eq, hPprod_ne0, not_false_eq_true,
      and_true]
    constructor
    · rintro ⟨⟨hq, hqP⟩, hq2, hqp₁, hqp₂⟩
      obtain ⟨i, hi, hqi⟩ := prime_dvd_finset_prod hq (Finset.Icc 1 (n - 1)) a hqP
      exact ⟨hq, hq2, hqp₁, hqp₂, i, hi, hqi⟩
    · rintro ⟨hq, hq2, hqp₁, hqp₂, i, hi, hqi⟩
      exact ⟨⟨hq, dvd_trans hqi (Finset.dvd_prod_of_mem a hi)⟩, hq2, hqp₁, hqp₂⟩
  let S : Finset ℕ := insert 8 (insert p₁ (insert p₂ Q))
  have hS_pos : ∀ m ∈ S, 0 < m := by
    intro m hm
    simp only [S, Finset.mem_insert] at hm
    rcases hm with hm8 | hmp₁ | hmp₂ | hmQ
    · rw [hm8]; decide
    · rw [hmp₁]; exact hp₁.pos
    · rw [hmp₂]; exact hp₂.pos
    · exact ((hQ_spec m).mp hmQ).1.pos
  have hS_cop : (S : Set ℕ).Pairwise Nat.Coprime := by
    intro m₁ hm₁ m₂ hm₂ hne
    simp only [S, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hm₁ hm₂
    have hprime_cop8 : ∀ q : ℕ, q.Prime → q ≠ 2 → Nat.Coprime 8 q := by
      intro q hq hq2
      rw [show (8 : ℕ) = 2 ^ 3 by decide]
      exact ((Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm).pow_left 3
    rcases hm₁ with hm₁8 | hm₁p₁ | hm₁p₂ | hm₁Q <;> rcases hm₂ with hm₂8 | hm₂p₁ | hm₂p₂ | hm₂Q
    · exact (hne (hm₁8.trans hm₂8.symm)).elim
    · rw [hm₁8, hm₂p₁]; exact hprime_cop8 p₁ hp₁ hp₁2
    · rw [hm₁8, hm₂p₂]; exact hprime_cop8 p₂ hp₂ hp₂2
    · rw [hm₁8]; exact hprime_cop8 m₂ ((hQ_spec m₂).mp hm₂Q).1 ((hQ_spec m₂).mp hm₂Q).2.1
    · rw [hm₁p₁, hm₂8]; exact (hprime_cop8 p₁ hp₁ hp₁2).symm
    · exact (hne (hm₁p₁.trans hm₂p₁.symm)).elim
    · rw [hm₁p₁, hm₂p₂]; exact (Nat.coprime_primes hp₁ hp₂).mpr hp12
    · rw [hm₁p₁]
      have hm₂ := (hQ_spec m₂).mp hm₂Q
      exact (Nat.coprime_primes hp₁ hm₂.1).mpr hm₂.2.2.1.symm
    · rw [hm₁p₂, hm₂8]; exact (hprime_cop8 p₂ hp₂ hp₂2).symm
    · rw [hm₁p₂, hm₂p₁]; exact (Nat.coprime_primes hp₂ hp₁).mpr hp12.symm
    · exact (hne (hm₁p₂.trans hm₂p₂.symm)).elim
    · rw [hm₁p₂]
      have hm₂ := (hQ_spec m₂).mp hm₂Q
      exact (Nat.coprime_primes hp₂ hm₂.1).mpr hm₂.2.2.2.1.symm
    · rw [hm₂8]
      have hm₁ := (hQ_spec m₁).mp hm₁Q
      exact (hprime_cop8 m₁ hm₁.1 hm₁.2.1).symm
    · rw [hm₂p₁]
      have hm₁ := (hQ_spec m₁).mp hm₁Q
      exact (Nat.coprime_primes hm₁.1 hp₁).mpr hm₁.2.2.1
    · rw [hm₂p₂]
      have hm₁ := (hQ_spec m₁).mp hm₁Q
      exact (Nat.coprime_primes hm₁.1 hp₂).mpr hm₁.2.2.2.1
    · have hm₁ := (hQ_spec m₁).mp hm₁Q
      have hm₂ := (hQ_spec m₂).mp hm₂Q
      exact (Nat.coprime_primes hm₁.1 hm₂.1).mpr hne
  let choices : Finset (∀ q : Q, ℕ) := Fintype.piFinset (fun q : Q ↦ quadResFinset q.1)
  have hchoices_ne : choices.Nonempty := by
    refine ⟨fun _ ↦ 1, Fintype.mem_piFinset.mpr fun q ↦ ?_⟩
    have hq := (hQ_spec q.1).mp q.2
    exact one_mem_quadResFinset hq.1
  let uOf (c : ∀ q : Q, ℕ) (m : ℕ) : ℕ :=
    if m = 8 then 1
    else if m = p₁ then r₁
    else if m = p₂ then r₂
    else if hmQ : m ∈ Q then c ⟨m, hmQ⟩ else 1
  have huOf_cop : ∀ c ∈ choices, ∀ m ∈ S, Nat.Coprime (uOf c m) m := by
    intro c hc m hm
    simp only [S, Finset.mem_insert] at hm
    have hprime_ne8 : ∀ q : ℕ, q.Prime → q ≠ 8 :=
      fun q hq h ↦ absurd (h ▸ hq) (by decide)
    rcases hm with hm8 | hmp₁ | hmp₂ | hmQ
    · rw [hm8]; simp [uOf]
    · rw [hmp₁]
      simpa [uOf, hprime_ne8 p₁ hp₁] using hr₁_cop
    · rw [hmp₂]
      simpa [uOf, hprime_ne8 p₂ hp₂, hp12.symm] using hr₂_cop
    · have hm := (hQ_spec m).mp hmQ
      simp only [uOf, hprime_ne8 m hm.1, hm.2.2.1, hm.2.2.2.1, hmQ, ↓reduceIte, ↓reduceDIte]
      exact coprime_of_mem_quadResFinset hm.1 (Fintype.mem_piFinset.mp hc ⟨m, hmQ⟩)
  set M : ℕ := ∏ m ∈ S, m
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm ↦ (hS_pos m hm).ne'
  have hcrt_ex : ∀ c : ∀ q : Q, ℕ, (∀ m ∈ S, Nat.Coprime (uOf c m) m) →
      ∃ R : ℕ, R < M ∧ Nat.Coprime R M ∧ ∀ m ∈ S, R ≡ uOf c m [MOD m] :=
    fun c hc ↦ by
      obtain ⟨R, hRM_lt, _, hRM_cop, hRmod⟩ := exists_crt_coprime_finset S hS_pos hS_cop (uOf c) hc
      exact ⟨R, hRM_lt, hRM_cop, hRmod⟩
  choose R hR_lt hR_cop hR_mod using fun c : ∀ q : Q, ℕ ↦
    fun (hc : c ∈ choices) ↦ hcrt_ex c (huOf_cop c hc)
  let Rtot : (∀ q : Q, ℕ) → ℕ := fun c ↦ if hc : c ∈ choices then R c hc else 0
  have hRtot : ∀ c (hc : c ∈ choices), Rtot c = R c hc := by
    intro c hc
    dsimp only [Rtot]
    split_ifs
    rfl
  let progSet (c : ∀ q : Q, ℕ) : Set ℕ := {aₙ : ℕ | Squarefree aₙ ∧ aₙ ≡ Rtot c [MOD M]}
  have hprog_dens : ∀ c ∈ choices,
      ProbabilityTheory.HasAsymptoticDensity (progSet c)
        (Nat.squarefreeProgressionDensity M (Rtot c)) := by
    intro c hc
    have hgcd_sq : Squarefree (Nat.gcd M (Rtot c)) := by
      rw [hRtot c hc, (hR_cop c hc).symm.gcd_eq_one]
      exact squarefree_one
    exact (squarefree_modEq_hasPosAsymptoticDensity hM0 hgcd_sq).2
  have hprog_disj : (choices : Set (∀ q : Q, ℕ)).PairwiseDisjoint progSet := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (progSet c₁) (progSet c₂)
    rw [Set.disjoint_left]
    intro aₙ ha₁ ha₂
    simp only [Set.mem_ofPred_eq, progSet] at ha₁ ha₂
    apply hne
    funext q
    have hq := (hQ_spec q.1).mp q.2
    have hq8 : q.1 ≠ 8 := fun h ↦ absurd (h ▸ hq.1) (by decide)
    have hq_memS : q.1 ∈ S := by
      simp only [S, Finset.mem_insert]
      exact Or.inr (Or.inr (Or.inr q.2))
    have hmod1 : aₙ ≡ c₁ q [MOD q.1] := by
      have hm1 := (ha₁.2.of_dvd (Finset.dvd_prod_of_mem id hq_memS)).trans
        (hRtot c₁ hc₁ ▸ hR_mod c₁ hc₁ q.1 hq_memS)
      simpa [uOf, hq8, hq.2.2.1, hq.2.2.2.1, q.2] using hm1
    have hmod2 : aₙ ≡ c₂ q [MOD q.1] := by
      have hm2 := (ha₂.2.of_dvd (Finset.dvd_prod_of_mem id hq_memS)).trans
        (hRtot c₂ hc₂ ▸ hR_mod c₂ hc₂ q.1 hq_memS)
      simpa [uOf, hq8, hq.2.2.1, hq.2.2.2.1, q.2] using hm2
    have hmod12 : c₁ q ≡ c₂ q [MOD q.1] := hmod1.symm.trans hmod2
    have hlt1 : c₁ q < q.1 := by
      have hm := Fintype.mem_piFinset.mp hc₁ q
      simp only [quadResFinset, Finset.mem_filter, Finset.mem_Icc] at hm
      have := hq.1.pos
      omega
    have hlt2 : c₂ q < q.1 := by
      have hm := Fintype.mem_piFinset.mp hc₂ q
      simp only [quadResFinset, Finset.mem_filter, Finset.mem_Icc] at hm
      have := hq.1.pos
      omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod12
    exact hmod12
  let δ : ℝ := ∑ c ∈ choices, Nat.squarefreeProgressionDensity M (Rtot c)
  have hδ_pos : 0 < δ := by
    refine Finset.sum_pos (fun c hc ↦ ?_) hchoices_ne
    have hgcd_sq : Squarefree (Nat.gcd M (Rtot c)) := by
      rw [hRtot c hc, (hR_cop c hc).symm.gcd_eq_one]
      exact squarefree_one
    exact (squarefree_modEq_hasPosAsymptoticDensity hM0 hgcd_sq).1
  have hunion_dens :
      ProbabilityTheory.HasAsymptoticDensity (⋃ c ∈ choices, progSet c) δ :=
    ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint choices hprog_disj hprog_dens
  let B : ℕ :=
    (Finset.Icc 1 (n - 1)).powerset.sup (fun T ↦ Nat.sqfreeCore (∏ j ∈ T, a j))
  let targetSet : Set ℕ := {aₙ : ℕ | AdmissibleLastTerm n p₁ p₂ b₁ c₁ c₂ a aₙ}
  let unionSet : Set ℕ := ⋃ c ∈ choices, progSet c
  have hiff_mem : ∀ aₙ : ℕ, aₙ ∈ targetSet ↔ aₙ ∈ unionSet ∧ B < aₙ := by
    intro aₙ
    simp only [targetSet, unionSet, progSet, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    have h8_iff : ((8 : ℤ) ∣ (aₙ : ℤ) - 1) ↔ aₙ ≡ 1 [MOD 8] := by
      rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
      push_cast
      constructor
      · rintro ⟨k, hk⟩; exact ⟨-k, by linarith⟩
      · rintro ⟨k, hk⟩; exact ⟨-k, by linarith⟩
    have hB_iff : (∀ T ⊆ Finset.Icc 1 (n - 1), Nat.sqfreeCore (∏ j ∈ T, a j) < aₙ) ↔ B < aₙ := by
      constructor
      · intro hall
        by_cases hne_a : aₙ = 0
        · subst hne_a
          have h1 := hall ∅ (Finset.empty_subset _)
          simp at h1
        · have hsup_le : B ≤ aₙ - 1 := Finset.sup_le fun T hT ↦
            Nat.le_sub_one_of_lt (hall T (Finset.mem_powerset.mp hT))
          omega
      · intro hB T hT
        exact lt_of_le_of_lt
          (Finset.le_sup (f := fun T ↦ Nat.sqfreeCore (∏ j ∈ T, a j))
            (Finset.mem_powerset.mpr hT)) hB
    constructor
    · rintro ⟨hsq, h8, hp₁_a, hp₂_a, hleg_all, hgt_all⟩
      let c : ∀ q : Q, ℕ := fun q ↦ aₙ % q.1
      have hc : c ∈ choices := by
        rw [Fintype.mem_piFinset]
        intro q
        have hq := (hQ_spec q.1).mp q.2
        exact (legendreSym_eq_one_iff_mod_mem_quadResFinset hq.1 aₙ).mp
          (hleg_all q.1 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2)
      refine ⟨⟨c, hc, hsq, ?_⟩, hB_iff.mp hgt_all⟩
      have hmod_S : ∀ m ∈ S, aₙ ≡ Rtot c [MOD m] := by
        intro m hm
        have hRm' : Rtot c ≡ uOf c m [MOD m] := hRtot c hc ▸ hR_mod c hc m hm
        refine Nat.ModEq.trans ?_ hRm'.symm
        simp only [S, Finset.mem_insert] at hm
        have hprime_ne8 : ∀ q : ℕ, q.Prime → q ≠ 8 :=
          fun q hq h ↦ absurd (h ▸ hq) (by decide)
        rcases hm with hm8 | hmp₁ | hmp₂ | hmQ
        · rw [hm8]; simpa [uOf] using h8_iff.mp h8
        · rw [hmp₁]
          simpa [uOf, hprime_ne8 p₁ hp₁] using (hr₁_iff aₙ).mp hp₁_a
        · rw [hmp₂]
          simpa [uOf, hprime_ne8 p₂ hp₂, hp12.symm] using (hr₂_iff aₙ).mp hp₂_a
        · have hq := (hQ_spec m).mp hmQ
          simp only [uOf, hprime_ne8 m hq.1, hq.2.2.1, hq.2.2.2.1, hmQ, ↓reduceIte, ↓reduceDIte, c]
          exact (Nat.mod_modEq aₙ m).symm
      have hmod_prod : ∀ T : Finset ℕ, (T : Set ℕ).Pairwise Nat.Coprime →
          (∀ m ∈ T, aₙ ≡ Rtot c [MOD m]) → aₙ ≡ Rtot c [MOD ∏ m ∈ T, m] := by
        intro T
        induction T using Finset.induction_on with
        | empty => intros; simp [Nat.modEq_one]
        | insert m S' hm_not ih =>
          intro hT_cop hT_mod
          rw [Finset.prod_insert hm_not]
          have hm_cop_S' : Nat.Coprime m (∏ r ∈ S', r) :=
            Nat.Coprime.prod_right fun r hr ↦
              hT_cop (Finset.mem_insert_self m S') (Finset.mem_insert_of_mem hr)
                (ne_of_mem_of_not_mem hr hm_not).symm
          rw [← Nat.modEq_and_modEq_iff_modEq_mul hm_cop_S']
          exact ⟨hT_mod m (Finset.mem_insert_self m S'),
            ih (hT_cop.mono (Finset.coe_subset.mpr (Finset.subset_insert m S')))
               (fun r hr ↦ hT_mod r (Finset.mem_insert_of_mem hr))⟩
      exact hmod_prod S hS_cop hmod_S
    · rintro ⟨⟨c, hc, hsq, hmodM⟩, hB⟩
      have hprime_ne8 : ∀ q : ℕ, q.Prime → q ≠ 8 :=
        fun q hq h ↦ absurd (h ▸ hq) (by decide)
      have h8S : 8 ∈ S := Finset.mem_insert_self 8 _
      have hp₁S : p₁ ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self p₁ _)
      have hp₂S : p₂ ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self p₂ _))
      have h8 : aₙ ≡ 1 [MOD 8] := by
        have h := (hmodM.of_dvd (Finset.dvd_prod_of_mem id h8S)).trans
          (hRtot c hc ▸ hR_mod c hc 8 h8S)
        simpa [uOf] using h
      have hp₁_mod : aₙ ≡ r₁ [MOD p₁] := by
        have h := (hmodM.of_dvd (Finset.dvd_prod_of_mem id hp₁S)).trans
          (hRtot c hc ▸ hR_mod c hc p₁ hp₁S)
        simpa [uOf, hprime_ne8 p₁ hp₁] using h
      have hp₂_mod : aₙ ≡ r₂ [MOD p₂] := by
        have h := (hmodM.of_dvd (Finset.dvd_prod_of_mem id hp₂S)).trans
          (hRtot c hc ▸ hR_mod c hc p₂ hp₂S)
        simpa [uOf, hprime_ne8 p₂ hp₂, hp12.symm] using h
      refine ⟨hsq, h8_iff.mpr h8, (hr₁_iff aₙ).mpr hp₁_mod, (hr₂_iff aₙ).mpr hp₂_mod,
        fun q hq hq2 hqp₁ hqp₂ hex hq' ↦ ?_, hB_iff.mpr hB⟩
      have hqQ : q ∈ Q := (hQ_spec q).mpr ⟨hq, hq2, hqp₁, hqp₂, hex⟩
      have hqS : q ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem hqQ))
      have hq_mod : aₙ ≡ c ⟨q, hqQ⟩ [MOD q] := by
        have h := (hmodM.of_dvd (Finset.dvd_prod_of_mem id hqS)).trans
          (hRtot c hc ▸ hR_mod c hc q hqS)
        simpa [uOf, hprime_ne8 q hq, hqp₁, hqp₂, hqQ] using h
      have hq_lt : c ⟨q, hqQ⟩ < q := by
        have hm := Fintype.mem_piFinset.mp hc ⟨q, hqQ⟩
        simp only [quadResFinset, Finset.mem_filter, Finset.mem_Icc] at hm
        have := hq.pos
        omega
      have hmod_eq : aₙ % q = c ⟨q, hqQ⟩ := by
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hq_lt] at hq_mod
      have hmem_qr : aₙ % q ∈ quadResFinset q := by
        rw [hmod_eq]
        exact Fintype.mem_piFinset.mp hc ⟨q, hqQ⟩
      exact (legendreSym_eq_one_iff_mod_mem_quadResFinset hq aₙ).mpr hmem_qr hq'
  have hdiff1 : (unionSet \ targetSet).Finite := by
    refine (Set.finite_Iic B).subset fun aₙ haₙ ↦ ?_
    simp only [Set.mem_sdiff, Set.mem_Iic] at haₙ ⊢
    have hnot := (hiff_mem aₙ).not.mp haₙ.2
    push Not at hnot
    exact hnot haₙ.1
  have hdiff2 : (targetSet \ unionSet).Finite := by
    have hempty : targetSet \ unionSet = ∅ := by
      ext aₙ
      simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
      intro h
      exact h.2 ((hiff_mem aₙ).mp h.1).1
    rw [hempty]
    exact Set.finite_empty
  exact ⟨δ, hδ_pos, hasAsymptoticDensity_congr_finite_diff hdiff1 hdiff2 hunion_dens⟩

/-- Step 6 existence: given any admissible prefix $a_1, \dots, a_{n-1}$, there exists an
admissible final term $a_n$. -/
theorem exists_admissibleLastTerm {n p₁ p₂ : ℕ} {b₁ c₁ b₂ c₂ : ℤ} {a : ℕ → ℕ}
    (hpre : AdmissiblePrefix n p₁ p₂ b₁ c₁ b₂ c₂ a) :
    ∃ aₙ : ℕ, AdmissibleLastTerm n p₁ p₂ b₁ c₁ c₂ a aₙ := by
  obtain ⟨δ, hδ_pos, hdens⟩ := admissibleLastTerm_hasPosAsymptoticDensity hpre
  exact (hdens.infinite_of_pos hδ_pos).nonempty

/-- Full Section 3 existence theorem: for every $n \ge 4$, there exist admissible base parameters
$(p_1, p_2, b_1, c_1, b_2, c_2)$ and an admissible sequence $a : \mathbb{N} \to \mathbb{N}$. -/
theorem exists_admissibleSequence {n : ℕ} (hn : 4 ≤ n) :
    ∃ p₁ p₂ b₁ c₁ b₂ c₂ a, AdmissibleSequence n p₁ p₂ b₁ c₁ b₂ c₂ a := by
  obtain ⟨p₁, p₂, b₁, c₁, b₂, c₂, hbase⟩ := exists_admissibleBaseParams
  obtain ⟨a, hpre⟩ := exists_admissiblePrefix hn hbase
  obtain ⟨aₙ, hlast⟩ := exists_admissibleLastTerm hpre
  refine ⟨p₁, p₂, b₁, c₁, b₂, c₂, Function.update a n aₙ, ?_, ?_⟩
  · obtain ⟨hn', hbase', ha1, hmid, hpen, hlast_pre⟩ := hpre
    refine ⟨hn', hbase', ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), ha1]
    · intro i hi
      have hi_b := Finset.mem_Icc.mp hi
      rw [Function.update_of_ne (by omega)]
      obtain ⟨hsq_i, hp1_i, hp2_i, hgt_i⟩ := hmid i hi
      refine ⟨hsq_i, hp1_i, hp2_i, fun T hT ↦ ?_⟩
      have hprod_eq : (∏ j ∈ T.erase i, Function.update a n aₙ j) = ∏ j ∈ T.erase i, a j := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ i := (Finset.mem_Icc.mp (hT (Finset.mem_of_mem_erase hj))).2
        exact Function.update_of_ne (by omega) _ _
      rw [hprod_eq]
      exact hgt_i T hT
    · rw [Function.update_of_ne (by omega)]
      obtain ⟨hsq_p, hp1_p, hp2_p, hgt_p⟩ := hpen
      refine ⟨hsq_p, hp1_p, hp2_p, fun T hT ↦ ?_⟩
      have hprod_eq :
          (∏ j ∈ T.erase (n - 2), Function.update a n aₙ j) = ∏ j ∈ T.erase (n - 2), a j := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ n - 2 := (Finset.mem_Icc.mp (hT (Finset.mem_of_mem_erase hj))).2
        exact Function.update_of_ne (by omega) _ _
      rw [hprod_eq]
      exact hgt_p T hT
    · rw [Function.update_of_ne (by omega), hlast_pre]
      split_ifs with hev
      · congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ n - 2 := (Finset.mem_Icc.mp hj).2
        have hne : j ≠ n := by omega
        exact (Function.update_of_ne hne aₙ a).symm
      · congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ n - 3 := (Finset.mem_Icc.mp hj).2
        have hne : j ≠ n := by omega
        exact (Function.update_of_ne hne aₙ a).symm
  · rw [Function.update_self]
    obtain ⟨hsq, h8, hp₁_a, hp₂_a, hleg_all, hgt_all⟩ := hlast
    refine ⟨hsq, h8, hp₁_a, hp₂_a, fun q hq hq2 hqp₁ hqp₂ ⟨i, hi, hqi⟩ hq' ↦ ?_, fun T hT ↦ ?_⟩
    · have hi_b := Finset.mem_Icc.mp hi
      rw [Function.update_of_ne (by omega)] at hqi
      exact hleg_all q hq hq2 hqp₁ hqp₂ ⟨i, hi, hqi⟩ hq'
    · have hprod_eq : (∏ j ∈ T, Function.update a n aₙ j) = ∏ j ∈ T, a j := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ n - 1 := (Finset.mem_Icc.mp (hT hj)).2
        exact Function.update_of_ne (by omega) _ _
      rw [hprod_eq]
      exact hgt_all T hT

end Papers.arxiv_2102_09129

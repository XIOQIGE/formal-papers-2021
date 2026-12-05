module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Solé, "The covering radius of
   permutation designs", arXiv:2108.04275, https://arxiv.org/abs/2108.04275. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Charlier
public import PaperLib.Combinatorics.Derangements.Rencontre
public import TauCeti.GroupTheory.Perm.MovedNorm

import Mathlib.Analysis.Analytic.Binomial

/-!
# Permutation Metric, Designs, Scalar Products, and Charlier Polynomials

This module develops the foundational objects and identities for permutation $t$-designs and
Charlier polynomials in the symmetric group $\mathrm{Perm}(\alpha)$:

1. **Permutation metric** (`Equiv.Perm.permDist`): the Hamming/fixed-point metric
   $d_S(\sigma, \theta) = |\alpha| - F(\sigma \theta^{-1})$ on `Equiv.Perm α`, its equivalences
   with `hammingDist` and `TauCeti`'s `Equiv.Perm.movedNorm`, metric axioms, absence of distance-$1$
   pairs, and bi-invariance / inversion invariance.
2. **Rencontre generating function & distance relations**: the exponential-type finite identity
   `Equiv.Perm.sum_rencontreNumber_mul_pow`, distance-$i$ relations `Equiv.Perm.permRel`, sphere
   valencies `Equiv.Perm.permSphereValency`, and the exact cardinality formula
   $|E_i| = n! \, w_{n-i}$ (`Equiv.Perm.ncard_permRel_eq_factorial_mul_permSphereValency`).
3. **Covering radius**: point-to-set distance `Equiv.Perm.permSetDist` and covering radius
   `Equiv.Perm.permCoveringRadius` on genuine `Set (Perm α)` subsets, with attainment, bounding
   equivalences, universal code bound, and left-translation invariance.
4. **Frequencies & permutation $t$-designs**: distance frequencies `Equiv.Perm.permFreq`, moment
   characterization `Equiv.Perm.IsPermDesign`, monotonicity, whole-group design, left-translation
   invariance, and subgroup characterization.
5. **Scalar products & half-strength**: design scalar product `Equiv.Perm.permInner`, ambient
   symmetric-group scalar product `Equiv.Perm.permSpaceInner`, design orthogonality agreement up to
   degree $t$, permutation-average identity, and `Equiv.Perm.halfStrength`.
6. **Solé and reversed Charlier polynomials & true EGF**: the monic sign-rescaled Charlier
   polynomials `Polynomial.soleCharlierPoly` and reversed polynomials
   `Polynomial.revSoleCharlierPoly`, descending-Pochhammer expansion, low degrees, evaluations at
   $0$ and $1$, exact degrees, base-change functoriality, exponential generating functions for both
   `Polynomial.charlierPoly` and `Polynomial.soleCharlierPoly`, and the `Fin 3` witness
   `Equiv.Perm.permDesign_defs_witness`.

## Main declarations

- `Equiv.Perm.permDist`, `Equiv.Perm.permDist_def`, `Equiv.Perm.permDist_eq_hammingDist`,
  `Equiv.Perm.permDist_eq_movedNorm`, `Equiv.Perm.permDist_self`, `Equiv.Perm.permDist_comm`,
  `Equiv.Perm.permDist_triangle`, `Equiv.Perm.permDist_eq_zero_iff`, `Equiv.Perm.permDist_le_card`,
  `Equiv.Perm.permDist_ne_one`, `Equiv.Perm.permDist_mul_left`, `Equiv.Perm.permDist_mul_right`,
  `Equiv.Perm.permDist_inv`.
- `Equiv.Perm.sum_rencontreNumber_mul_pow`, `Equiv.Perm.permRel`, `Equiv.Perm.permRel_def`,
  `Equiv.Perm.mem_permRel_iff`, `Equiv.Perm.permRel_eq_empty_of_lt`,
  `Equiv.Perm.permSphereValency`, `Equiv.Perm.permSphereValency_def`,
  `Equiv.Perm.sum_permSphereValency`, `Equiv.Perm.permSphereValency_zero`,
  `Equiv.Perm.ncard_permRel_eq_factorial_mul_permSphereValency`,
  `Equiv.Perm.ncard_permRel_eq_zero_of_lt`.
- `Equiv.Perm.permSetDist`, `Equiv.Perm.permCoveringRadius`, `Equiv.Perm.permSetDist_def`,
  `Equiv.Perm.permCoveringRadius_def`, `Equiv.Perm.permSetDist_le_of_mem`,
  `Equiv.Perm.exists_permDist_eq_permSetDist`, `Equiv.Perm.le_permSetDist_iff`,
  `Equiv.Perm.permSetDist_le_permCoveringRadius`,
  `Equiv.Perm.exists_permSetDist_eq_permCoveringRadius`, `Equiv.Perm.permCoveringRadius_le_iff`,
  `Equiv.Perm.le_permCoveringRadius_iff`, `Equiv.Perm.permCoveringRadius_le_card`,
  `Equiv.Perm.permCoveringRadius_univ`, `Equiv.Perm.permSetDist_leftTranslate`,
  `Equiv.Perm.permCoveringRadius_leftTranslate`.
- `Equiv.Perm.permFreq`, `Equiv.Perm.permFreq_def`, `Equiv.Perm.permFreq_nonneg`,
  `Equiv.Perm.permFreq_eq_zero_of_lt`, `Equiv.Perm.permFreq_one`, `Equiv.Perm.permFreq_zero`,
  `Equiv.Perm.sum_permFreq`, `Equiv.Perm.permFreq_univ`, `Equiv.Perm.permFreq_leftTranslate`,
  `Equiv.Perm.permFreq_subgroup`, `Equiv.Perm.IsPermDesign`, `Equiv.Perm.isPermDesign_def`,
  `Equiv.Perm.IsPermDesign.nonempty`, `Equiv.Perm.IsPermDesign.moment_eq`,
  `Equiv.Perm.IsPermDesign.mono`, `Equiv.Perm.isPermDesign_zero`, `Equiv.Perm.isPermDesign_univ`,
  `Equiv.Perm.IsPermDesign.leftTranslate`, `Equiv.Perm.IsPermDesign.subgroup_iff`.
- `Equiv.Perm.permInner`, `Equiv.Perm.permSpaceInner`, `Equiv.Perm.permInner_def`,
  `Equiv.Perm.permSpaceInner_def`, `Equiv.Perm.permInner_univ`, `Equiv.Perm.permInner_comm`,
  `Equiv.Perm.permInner_leftTranslate`, `Equiv.Perm.permSpaceInner_comm`,
  `Equiv.Perm.permInner_one_mul_eq_permSpaceInner`, `Equiv.Perm.permSpaceInner_eq_perm_avg`,
  `Equiv.Perm.halfStrength`, `Equiv.Perm.halfStrength_def`,
  `Equiv.Perm.two_mul_halfStrength_sub_one_le`, `Equiv.Perm.permDesign_defs_witness`.
- `Polynomial.soleCharlierPoly`, `Polynomial.revSoleCharlierPoly`,
  `Polynomial.soleCharlierPoly_def`, `Polynomial.revSoleCharlierPoly_def`,
  `Polynomial.eval_revSoleCharlierPoly`,
  `Polynomial.soleCharlierPoly_eq_sum_descPochhammer`, `Polynomial.soleCharlierPoly_zero`,
  `Polynomial.soleCharlierPoly_one`, `Polynomial.soleCharlierPoly_two`,
  `Polynomial.eval_zero_soleCharlierPoly`, `Polynomial.eval_one_soleCharlierPoly`,
  `Polynomial.natDegree_soleCharlierPoly`, `Polynomial.soleCharlierPoly_ne_zero`,
  `Polynomial.natDegree_revSoleCharlierPoly`, `Polynomial.revSoleCharlierPoly_ne_zero`,
  `Polynomial.monic_soleCharlierPoly`, `Polynomial.map_soleCharlierPoly`,
  `Polynomial.map_revSoleCharlierPoly`,
  `Polynomial.hasSum_eval_charlierPoly_mul_pow_div_factorial`,
  `Polynomial.hasSum_eval_soleCharlierPoly_mul_pow_div_factorial`.

## Source correspondence

- `main.tex` (Section 2, lines 164–239; half-strength at line 269).

## Formalization notes

- In `main.tex` line 187, the valency of the distance-$i$ relation
  $E_i \subseteq S_n^2$ is written as $v_i = |E_i|$ followed by $v_i = w_{n-i}$; the exact
  cardinality is $|E_i| = n! \, w_{n-i}$
  (`Equiv.Perm.ncard_permRel_eq_factorial_mul_permSphereValency`), with $v_i = w_{n-i}$ acting as
  the normalized sphere valency so that $\frac{v_i}{n!} = \frac{w_{n-i}}{n!}$ matches line 194 and
  the scalar product on line 217.
- In `main.tex` line 226, the exponential generating function for the
  monic polynomials $C_n(x)$ of line 224 (`Polynomial.soleCharlierPoly`) is written as
  $e^t (1 - t)^x$, which corresponds to the Koekoek--Lesky--Swarttouw normalization
  `Polynomial.charlierPoly ℝ 1 n` (`Polynomial.hasSum_eval_charlierPoly_mul_pow_div_factorial`).
  For the sign-rescaled monic polynomials `Polynomial.soleCharlierPoly ℝ n` ($C_n(x)$ of line 224),
  the exponential generating function is $e^{-t} (1 + t)^x$
  (`Polynomial.hasSum_eval_soleCharlierPoly_mul_pow_div_factorial`).
-/

@[expose] public section

namespace Papers.arxiv_2108_04275

open Equiv (Perm)
open Equiv.Perm

section PermMetric

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The permutation Hamming distance $d_S(\sigma, \theta) = |\alpha| - F(\sigma \theta^{-1})$
on `Perm α`. -/
def permDist (σ θ : Perm α) : ℕ :=
  Fintype.card α - (σ * θ⁻¹).fixedPointCount

/-- Definitional unfolding of `Equiv.Perm.permDist`. -/
theorem permDist_def (σ θ : Perm α) :
    permDist σ θ = Fintype.card α - (σ * θ⁻¹).fixedPointCount :=
  rfl

private lemma fixedPointCount_mul_inv (σ θ : Perm α) :
    (σ * θ⁻¹).fixedPointCount = (σ⁻¹ * θ).fixedPointCount := by
  have hconj : (σ * θ⁻¹)⁻¹ = θ * (σ⁻¹ * θ) * θ⁻¹ := by
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
  rw [← fixedPointCount_inv, hconj, fixedPointCount_conj]

/-- `Equiv.Perm.permDist` coincides with `movedNorm α (σ⁻¹ * θ)` when cast to `ℝ`. -/
theorem permDist_eq_movedNorm (σ θ : Perm α) :
    (permDist σ θ : ℝ) = movedNorm α (σ⁻¹ * θ) := by
  rw [permDist_def, fixedPointCount_mul_inv, fixedPointCount_eq_card_sub_card_support,
    Nat.sub_sub_self (Finset.card_le_univ _), movedNorm_apply]

/-- `Equiv.Perm.permDist` coincides with `hammingDist (⇑σ) (⇑θ)`. -/
theorem permDist_eq_hammingDist (σ θ : Perm α) :
    permDist σ θ = hammingDist (⇑σ) (⇑θ) := by
  exact_mod_cast (permDist_eq_movedNorm σ θ).trans (hammingDist_eq_movedNorm σ θ).symm

/-- Every permutation has `permDist` zero from itself. -/
@[simp]
theorem permDist_self (σ : Perm α) :
    permDist σ σ = 0 := by
  rw [permDist_eq_hammingDist, hammingDist_self]

/-- Symmetry of `Equiv.Perm.permDist`. -/
theorem permDist_comm (σ θ : Perm α) :
    permDist σ θ = permDist θ σ := by
  rw [permDist_eq_hammingDist, permDist_eq_hammingDist, hammingDist_comm]

/-- Triangle inequality for `Equiv.Perm.permDist`. -/
theorem permDist_triangle (σ θ ρ : Perm α) :
    permDist σ ρ ≤ permDist σ θ + permDist θ ρ := by
  rw [permDist_eq_hammingDist, permDist_eq_hammingDist, permDist_eq_hammingDist]
  exact hammingDist_triangle ⇑σ ⇑θ ⇑ρ

/-- Two permutations have `permDist` zero if and only if they are equal. -/
@[simp]
theorem permDist_eq_zero_iff {σ θ : Perm α} :
    permDist σ θ = 0 ↔ σ = θ := by
  rw [permDist_eq_hammingDist, hammingDist_eq_zero, DFunLike.coe_injective.eq_iff]

/-- The permutation distance `permDist σ θ` never exceeds `Fintype.card α`. -/
theorem permDist_le_card (σ θ : Perm α) :
    permDist σ θ ≤ Fintype.card α :=
  Nat.sub_le _ _

/-- No two permutations on a finite type have `permDist` equal to `1`. -/
theorem permDist_ne_one (σ θ : Perm α) :
    permDist σ θ ≠ 1 := by
  intro h
  have hne : σ ≠ θ := by
    rintro rfl
    simp at h
  have hmul : σ * θ⁻¹ ≠ 1 := fun heq ↦ hne (mul_inv_eq_one.mp heq)
  have hlt := fixedPointCount_lt_card_sub_one_of_ne_one hmul
  have hle := (σ * θ⁻¹).fixedPointCount_le_card
  rw [permDist_def] at h
  omega

/-- Left-multiplication invariance of `Equiv.Perm.permDist`. -/
theorem permDist_mul_left (γ σ θ : Perm α) :
    permDist (γ * σ) (γ * θ) = permDist σ θ := by
  have h : (γ * σ) * (γ * θ)⁻¹ = γ * (σ * θ⁻¹) * γ⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc, mul_assoc γ σ θ⁻¹]
  rw [permDist_def, permDist_def, h, fixedPointCount_conj]

/-- Right-multiplication invariance of `Equiv.Perm.permDist`. -/
theorem permDist_mul_right (σ θ γ : Perm α) :
    permDist (σ * γ) (θ * γ) = permDist σ θ := by
  rw [permDist_def, permDist_def, mul_inv_rev, ← mul_assoc, mul_assoc σ γ γ⁻¹, mul_inv_cancel,
    mul_one]

/-- Inversion invariance of `Equiv.Perm.permDist`. -/
theorem permDist_inv (σ θ : Perm α) :
    permDist σ⁻¹ θ⁻¹ = permDist σ θ := by
  rw [← permDist_mul_left σ, ← permDist_mul_right _ _ θ, mul_inv_cancel, one_mul, mul_assoc,
    inv_mul_cancel, mul_one, permDist_comm]

end PermMetric

section RencontreRelations

private lemma sum_choose_mul_numDerangements_mul_choose {n j : ℕ} (hjn : j ≤ n) :
    ∑ k ∈ Finset.Icc j n, n.choose k * numDerangements (n - k) * k.choose j =
      n.choose j * (n - j).factorial := by
  have hterm : ∀ k ∈ Finset.Icc j n,
      n.choose k * numDerangements (n - k) * k.choose j =
        n.choose j * ((n - j).choose (k - j) * numDerangements ((n - j) - (k - j))) := by
    intro k hk
    obtain ⟨hjk, hkn⟩ := Finset.mem_Icc.mp hk
    have h1 : n.choose k * k.choose j = n.choose j * (n - j).choose (k - j) :=
      Nat.choose_mul hjk
    rw [show (n - j) - (k - j) = n - k by omega]
    calc n.choose k * numDerangements (n - k) * k.choose j
        = (n.choose k * k.choose j) * numDerangements (n - k) := by ring
      _ = n.choose j * (n - j).choose (k - j) * numDerangements (n - k) := by rw [h1]
      _ = n.choose j * ((n - j).choose (k - j) * numDerangements (n - k)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rw [← Nat.sum_choose_mul_numDerangements_sub (n - j)]
  refine Finset.sum_bij (fun k _ ↦ k - j) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hjk, hkn⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨hjk₁, _⟩ := Finset.mem_Icc.mp hk₁
    obtain ⟨hjk₂, _⟩ := Finset.mem_Icc.mp hk₂
    omega
  · intro m hm
    have hm' : m ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact ⟨j + m, Finset.mem_Icc.mpr ⟨Nat.le_add_right j m, by omega⟩, by omega⟩
  · intro _ _; rfl

/-- Generating polynomial identity for the rencontre numbers over any characteristic-zero field `K`:
$\sum_{k=0}^n e_k(n) u^k = n! \sum_{j=0}^n \frac{(u - 1)^j}{j!}$. -/
theorem sum_rencontreNumber_mul_pow (K : Type*) [Field K] [CharZero K] (n : ℕ) (u : K) :
    ∑ k ∈ Finset.range (n + 1), (n.rencontreNumber k : K) * u ^ k =
      (n.factorial : K) * ∑ j ∈ Finset.range (n + 1), (u - 1) ^ j / (j.factorial : K) := by
  have hsplit : ∀ k ∈ Finset.range (n + 1),
      (n.rencontreNumber k : K) * u ^ k =
        ∑ j ∈ Finset.range (n + 1),
          if j ≤ k then
            ((n.choose k * numDerangements (n - k) * k.choose j : ℕ) : K) * (u - 1) ^ j
          else 0 := by
    intro k hk
    have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
    rw [Nat.rencontreNumber_eq_choose_mul_numDerangements, show u = (u - 1) + 1 by ring,
      add_pow, Finset.mul_sum]
    symm
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (n + 1)).filter (fun j ↦ j ≤ k) = Finset.range (k + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [one_pow, mul_one, Nat.cast_mul]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Finset.mem_range_succ_iff.mp hj
  have hfilt : (Finset.range (n + 1)).filter (fun k ↦ j ≤ k) = Finset.Icc j n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, ← Nat.cast_sum,
    sum_choose_mul_numDerangements_mul_choose hjn, Nat.cast_mul]
  have hjf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hfac : (n.choose j : K) * ((n - j).factorial : K) * (j.factorial : K) =
      (n.factorial : K) := by
    rw [mul_right_comm]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  rw [mul_div_assoc', eq_div_iff hjf]
  calc (n.choose j : K) * ((n - j).factorial : K) * (u - 1) ^ j * (j.factorial : K)
      = ((n.choose j : K) * ((n - j).factorial : K) * (j.factorial : K)) * (u - 1) ^ j := by
        ring
    _ = (n.factorial : K) * (u - 1) ^ j := by rw [hfac]

variable {α : Type*} [Fintype α] [DecidableEq α]

variable (α) in
/-- The distance-$i$ relation $E_i = \{(x, y) \in \mathrm{Perm}(\alpha)^2 \mid d_S(x, y) = i\}$. -/
def permRel (i : ℕ) : Set (Perm α × Perm α) :=
  {p | permDist p.1 p.2 = i}

variable (α) in
/-- Definitional unfolding of `Equiv.Perm.permRel`. -/
theorem permRel_def (i : ℕ) :
    permRel α i = {p | permDist p.1 p.2 = i} :=
  rfl

/-- Membership characterization for `Equiv.Perm.permRel`. -/
@[simp, grind =]
theorem mem_permRel_iff {i : ℕ} {p : Perm α × Perm α} :
    p ∈ permRel α i ↔ permDist p.1 p.2 = i :=
  Iff.rfl

/-- For `Fintype.card α < i`, the distance-$i$ relation `permRel α i` is empty. -/
theorem permRel_eq_empty_of_lt {i : ℕ} (hi : Fintype.card α < i) :
    permRel α i = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_permRel_iff] at hp
  exact (not_le_of_gt hi) (hp ▸ permDist_le_card p.1 p.2)

/-- The sphere valency $v_i = w_{n - i} = e_{n - i}(n)$ at distance `i` in `Perm (Fin n)`. -/
def permSphereValency (n i : ℕ) : ℕ :=
  n.rencontreNumber (n - i)

/-- Definitional unfolding of `Equiv.Perm.permSphereValency`. -/
theorem permSphereValency_def (n i : ℕ) :
    permSphereValency n i = n.rencontreNumber (n - i) :=
  rfl

/-- The sphere valencies `permSphereValency n i` for `0 ≤ i ≤ n` sum to `n!`. -/
theorem sum_permSphereValency (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), permSphereValency n i = n.factorial := by
  simp_rw [permSphereValency_def]
  rw [← Finset.sum_range_reflect]
  have hcongr :
      ∑ i ∈ Finset.range (n + 1), n.rencontreNumber (n - (n + 1 - 1 - i)) =
        ∑ i ∈ Finset.range (n + 1), n.rencontreNumber i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Finset.mem_range_succ_iff.mp hi
    rw [show n - (n + 1 - 1 - i) = i by omega]
  rw [hcongr, Nat.sum_rencontreNumber]

/-- At distance `0`, `permSphereValency n 0 = 1`. -/
@[simp]
theorem permSphereValency_zero (n : ℕ) :
    permSphereValency n 0 = 1 := by
  rw [permSphereValency_def, Nat.sub_zero, Nat.rencontreNumber_self]

private lemma card_rencontres_eq_rencontreNumber (k : ℕ) :
    (rencontres α k).card = (Fintype.card α).rencontreNumber k := by
  rw [card_rencontres_eq_choose_mul_numDerangements,
    Nat.rencontreNumber_eq_choose_mul_numDerangements]

/-- For `i ≤ Fintype.card α`, the cardinality of the distance-$i$ relation `permRel α i` equals
`|\alpha|! * permSphereValency |\alpha| i`. -/
theorem ncard_permRel_eq_factorial_mul_permSphereValency {i : ℕ} (hi : i ≤ Fintype.card α) :
    (permRel α i).ncard = (Fintype.card α).factorial * permSphereValency (Fintype.card α) i := by
  let e : {p : Perm α × Perm α // p ∈ permRel α i} ≃
      Perm α × {z : Perm α // z ∈ rencontres α (Fintype.card α - i)} :=
    { toFun := fun ⟨(x, y), hp⟩ ↦
        ⟨x, ⟨x * y⁻¹, by
          rw [mem_permRel_iff, permDist_def] at hp
          dsimp only at hp
          rw [mem_rencontres_iff]
          have hle := (x * y⁻¹).fixedPointCount_le_card
          omega⟩⟩
      invFun := fun ⟨x, ⟨z, hz⟩⟩ ↦
        ⟨(x, z⁻¹ * x), by
          rw [mem_permRel_iff, permDist_def]
          dsimp only
          rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
          rw [mem_rencontres_iff] at hz
          omega⟩
      left_inv := fun ⟨(x, y), _⟩ ↦ by
        ext <;> simp
      right_inv := fun ⟨x, ⟨z, _⟩⟩ ↦ by
        ext <;> simp }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_rencontres_eq_rencontreNumber, permSphereValency_def]

/-- For `Fintype.card α < i`, `(permRel α i).ncard = 0`. -/
theorem ncard_permRel_eq_zero_of_lt {i : ℕ} (hi : Fintype.card α < i) :
    (permRel α i).ncard = 0 := by
  rw [permRel_eq_empty_of_lt hi, Set.ncard_empty]

end RencontreRelations

section CoveringRadius

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Distance from a permutation `x` to a subset `Y ⊆ Perm α` (defaulting to `0` when `Y = ∅`). -/
noncomputable def permSetDist (x : Perm α) (Y : Set (Perm α)) : ℕ :=
  sInf ((permDist x) '' Y)

/-- Covering radius $\rho(Y) = \max_{x \in \mathrm{Perm}(\alpha)} d_S(x, Y)$ of a subset
`Y ⊆ Perm α` (defaulting to `0` when `Y = ∅`). -/
noncomputable def permCoveringRadius (Y : Set (Perm α)) : ℕ :=
  sSup (Set.range fun x : Perm α ↦ permSetDist x Y)

/-- Definitional unfolding of `Equiv.Perm.permSetDist`. -/
theorem permSetDist_def (x : Perm α) (Y : Set (Perm α)) :
    permSetDist x Y = sInf ((permDist x) '' Y) :=
  rfl

/-- Definitional unfolding of `Equiv.Perm.permCoveringRadius`. -/
theorem permCoveringRadius_def (Y : Set (Perm α)) :
    permCoveringRadius Y = sSup (Set.range fun x : Perm α ↦ permSetDist x Y) :=
  rfl

/-- For every `y ∈ Y`, `permSetDist x Y ≤ permDist x y`. -/
theorem permSetDist_le_of_mem {x y : Perm α} {Y : Set (Perm α)} (hy : y ∈ Y) :
    permSetDist x Y ≤ permDist x y := by
  rw [permSetDist_def]
  exact Nat.sInf_le ⟨y, hy, rfl⟩

/-- If `Y` is nonempty, `permSetDist x Y` is attained by some `y ∈ Y`. -/
theorem exists_permDist_eq_permSetDist (x : Perm α) {Y : Set (Perm α)} (hY : Y.Nonempty) :
    ∃ y ∈ Y, permDist x y = permSetDist x Y := by
  rw [permSetDist_def]
  exact Nat.sInf_mem (hY.image (permDist x))

/-- Lower-bound characterization for `permSetDist x Y` when `Y` is nonempty. -/
theorem le_permSetDist_iff {x : Perm α} {Y : Set (Perm α)} (hY : Y.Nonempty) {r : ℕ} :
    r ≤ permSetDist x Y ↔ ∀ y ∈ Y, r ≤ permDist x y := by
  refine ⟨fun hr y hy ↦ hr.trans (permSetDist_le_of_mem hy), fun hr ↦ ?_⟩
  obtain ⟨y, hy, heq⟩ := exists_permDist_eq_permSetDist x hY
  exact heq ▸ hr y hy

/-- Every permutation `x` satisfies `permSetDist x Y ≤ permCoveringRadius Y`. -/
theorem permSetDist_le_permCoveringRadius (x : Perm α) (Y : Set (Perm α)) :
    permSetDist x Y ≤ permCoveringRadius Y := by
  rw [permCoveringRadius_def]
  exact le_csSup (Set.finite_range _).bddAbove ⟨x, rfl⟩

/-- The covering radius `permCoveringRadius Y` is attained at some permutation `x : Perm α`. -/
theorem exists_permSetDist_eq_permCoveringRadius (Y : Set (Perm α)) :
    ∃ x : Perm α, permSetDist x Y = permCoveringRadius Y := by
  rw [permCoveringRadius_def]
  exact Nat.sSup_mem (Set.range_nonempty _) (Set.finite_range _).bddAbove

/-- Upper-bound characterization of `permCoveringRadius Y` for nonempty `Y`:
`permCoveringRadius Y ≤ R` iff every permutation lies within distance `R` of some `y ∈ Y`. -/
theorem permCoveringRadius_le_iff {Y : Set (Perm α)} (hY : Y.Nonempty) {R : ℕ} :
    permCoveringRadius Y ≤ R ↔ ∀ x : Perm α, ∃ y ∈ Y, permDist x y ≤ R := by
  constructor
  · intro hR x
    obtain ⟨y, hy, heq⟩ := exists_permDist_eq_permSetDist x hY
    exact ⟨y, hy, heq.trans_le ((permSetDist_le_permCoveringRadius x Y).trans hR)⟩
  · intro hR
    rw [permCoveringRadius_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hR x
    exact (permSetDist_le_of_mem hy).trans hxy

/-- Lower-bound characterization of `permCoveringRadius Y` for nonempty `Y`:
`R ≤ permCoveringRadius Y` iff some permutation is at distance at least `R` from every `y ∈ Y`. -/
theorem le_permCoveringRadius_iff {Y : Set (Perm α)} (hY : Y.Nonempty) {R : ℕ} :
    R ≤ permCoveringRadius Y ↔ ∃ x : Perm α, ∀ y ∈ Y, R ≤ permDist x y := by
  constructor
  · intro hR
    obtain ⟨x, hx⟩ := exists_permSetDist_eq_permCoveringRadius Y
    refine ⟨x, fun y hy ↦ ?_⟩
    exact hR.trans (hx ▸ permSetDist_le_of_mem hy)
  · rintro ⟨x, hx⟩
    exact ((le_permSetDist_iff hY).mpr hx).trans (permSetDist_le_permCoveringRadius x Y)

/-- The covering radius of any subset `Y ⊆ Perm α` is at most `Fintype.card α`. -/
theorem permCoveringRadius_le_card (Y : Set (Perm α)) :
    permCoveringRadius Y ≤ Fintype.card α := by
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · rw [permCoveringRadius_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [permSetDist_def, Set.image_empty, Nat.sInf_empty]
    exact Nat.zero_le _
  · rw [permCoveringRadius_le_iff hY]
    obtain ⟨y, hy⟩ := hY
    exact fun x ↦ ⟨y, hy, permDist_le_card x y⟩

/-- The covering radius of the entire group `Set.univ : Set (Perm α)` is `0`. -/
@[simp]
theorem permCoveringRadius_univ :
    permCoveringRadius (_root_.Set.univ : Set (Perm α)) = 0 := by
  rw [← Nat.le_zero, permCoveringRadius_le_iff Set.univ_nonempty]
  exact fun x ↦ ⟨x, Set.mem_univ x, by simp⟩

/-- Left translation shifts `permSetDist x (σ '' Y)` to `permSetDist (σ⁻¹ * x) Y`. -/
theorem permSetDist_leftTranslate (σ x : Perm α) (Y : Set (Perm α)) :
    permSetDist x ((fun y ↦ σ * y) '' Y) = permSetDist (σ⁻¹ * x) Y := by
  rw [permSetDist_def, permSetDist_def]
  congr 1
  ext d
  simp only [Set.mem_image]
  constructor
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨y, hy, ?_⟩
    rw [← permDist_mul_left σ (σ⁻¹ * x) y, mul_inv_cancel_left]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨σ * y, ⟨y, hy, rfl⟩, ?_⟩
    rw [← permDist_mul_left σ (σ⁻¹ * x) y, mul_inv_cancel_left]

/-- Left translation by `σ : Perm α` preserves `permCoveringRadius`. -/
theorem permCoveringRadius_leftTranslate (σ : Perm α) (Y : Set (Perm α)) :
    permCoveringRadius ((fun x ↦ σ * x) '' Y) = permCoveringRadius Y := by
  rw [permCoveringRadius_def, permCoveringRadius_def]
  congr 1
  ext d
  simp only [Set.mem_range, permSetDist_leftTranslate]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨σ⁻¹ * x, hx⟩, fun ⟨z, hz⟩ ↦ ⟨σ * z, by simpa using hz⟩⟩

end CoveringRadius

section FrequenciesAndDesigns

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Distance frequency $f_i = |D^2 \cap E_i| / |D|^2$ of a subset `D ⊆ Perm α`. -/
noncomputable def permFreq (D : Set (Perm α)) (i : ℕ) : ℝ :=
  (Set.ncard {p : Perm α × Perm α | p.1 ∈ D ∧ p.2 ∈ D ∧ permDist p.1 p.2 = i} : ℝ) /
    (Set.ncard D : ℝ) ^ 2

/-- Definitional unfolding of `Equiv.Perm.permFreq`. -/
theorem permFreq_def (D : Set (Perm α)) (i : ℕ) :
    permFreq D i =
      (Set.ncard {p : Perm α × Perm α | p.1 ∈ D ∧ p.2 ∈ D ∧ permDist p.1 p.2 = i} : ℝ) /
        (Set.ncard D : ℝ) ^ 2 :=
  rfl

/-- Nonnegativity of `Equiv.Perm.permFreq`. -/
theorem permFreq_nonneg (D : Set (Perm α)) (i : ℕ) :
    0 ≤ permFreq D i := by
  rw [permFreq_def]
  positivity

/-- For `Fintype.card α < i`, `permFreq D i = 0`. -/
theorem permFreq_eq_zero_of_lt (D : Set (Perm α)) {i : ℕ} (hi : Fintype.card α < i) :
    permFreq D i = 0 := by
  have hemp : {p : Perm α × Perm α | p.1 ∈ D ∧ p.2 ∈ D ∧ permDist p.1 p.2 = i} = ∅ := by
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, hdist⟩
    exact (not_le_of_gt hi) (hdist ▸ permDist_le_card p.1 p.2)
  rw [permFreq_def, hemp, Set.ncard_empty, Nat.cast_zero, zero_div]

private lemma ncard_pos_of_nonempty {β : Type*} [Finite β] {S : Set β} (hS : S.Nonempty) :
    0 < S.ncard :=
  (Set.ncard_pos (Set.toFinite S)).mpr hS

/-- For any nonempty `D ⊆ Perm α`, the distance-`1` frequency `permFreq D 1` vanishes. -/
theorem permFreq_one {D : Set (Perm α)} (hD : D.Nonempty) :
    permFreq D 1 = 0 := by
  have hne : (D.ncard : ℝ) ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (ncard_pos_of_nonempty hD).ne')
  have hemp : {p : Perm α × Perm α | p.1 ∈ D ∧ p.2 ∈ D ∧ permDist p.1 p.2 = 1} = ∅ := by
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, hdist⟩
    exact permDist_ne_one p.1 p.2 hdist
  rw [permFreq_def, hemp, Set.ncard_empty, Nat.cast_zero, div_eq_iff hne, zero_mul]

/-- For any nonempty `D ⊆ Perm α`, `permFreq D 0 = (Set.ncard D : ℝ)⁻¹`. -/
theorem permFreq_zero {D : Set (Perm α)} (hD : D.Nonempty) :
    permFreq D 0 = (Set.ncard D : ℝ)⁻¹ := by
  have hne : (D.ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ncard_pos_of_nonempty hD).ne'
  have himg : {p : Perm α × Perm α | p.1 ∈ D ∧ p.2 ∈ D ∧ permDist p.1 p.2 = 0} =
      (fun x : Perm α ↦ (x, x)) '' D := by
    ext p
    rcases p with ⟨x, y⟩
    simp only [Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, _, hdist⟩
      dsimp only at hdist
      rw [permDist_eq_zero_iff] at hdist
      exact ⟨x, hx, rfl, hdist⟩
    · rintro ⟨z, hz, rfl, rfl⟩
      exact ⟨hz, hz, permDist_self z⟩
  have hinj : Function.Injective (fun x : Perm α ↦ (x, x)) := fun _ _ h ↦ (Prod.mk.inj h).1
  rw [permFreq_def, himg, Set.ncard_image_of_injective D hinj, sq, div_mul_cancel_left₀ hne]

/-- For any nonempty `D ⊆ Perm α`, the frequencies `permFreq D i` for `0 ≤ i ≤ |α|` sum to `1`. -/
theorem sum_permFreq {D : Set (Perm α)} (hD : D.Nonempty) :
    ∑ i ∈ Finset.range (Fintype.card α + 1), permFreq D i = 1 := by
  classical
  have hne : (D.ncard : ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (ncard_pos_of_nonempty hD).ne')
  let S : Finset (Perm α × Perm α) := Finset.univ.filter fun p ↦ p.1 ∈ D ∧ p.2 ∈ D
  have hS_coe : (S : Set (Perm α × Perm α)) = D ×ˢ D := by
    ext p
    simp [S]
  have hS_card : S.card = D.ncard ^ 2 := by
    rw [← Set.ncard_coe_finset S, hS_coe, Set.ncard_prod (s := D) (t := D), sq]
  have hmap : Set.MapsTo (fun p : Perm α × Perm α ↦ permDist p.1 p.2)
      S (Finset.range (Fintype.card α + 1)) := by
    intro p _
    exact Finset.mem_range_succ_iff.mpr (permDist_le_card p.1 p.2)
  have hfib := Finset.card_eq_sum_card_fiberwise hmap
  have hterm : ∀ i ∈ Finset.range (Fintype.card α + 1),
      ((S.filter fun p ↦ permDist p.1 p.2 = i).card : ℝ) =
        (Set.ncard {p : Perm α × Perm α | p.1 ∈ D ∧ p.2 ∈ D ∧ permDist p.1 p.2 = i} : ℝ) := by
    intro i _
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [S, and_assoc]
  simp_rw [permFreq_def, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hne]
  rw [← Finset.sum_congr rfl hterm, ← Nat.cast_sum, ← hfib, hS_card, Nat.cast_pow]

/-- On `Set.univ : Set (Perm α)`, for `i ≤ Fintype.card α`,
`permFreq Set.univ i = permSphereValency |α| i / |α|!`. -/
theorem permFreq_univ {i : ℕ} (hi : i ≤ Fintype.card α) :
    permFreq (_root_.Set.univ : Set (Perm α)) i =
      (permSphereValency (Fintype.card α) i : ℝ) / ((Fintype.card α).factorial : ℝ) := by
  have hset :
      {p : Perm α × Perm α | p.1 ∈ (_root_.Set.univ : Set (Perm α)) ∧
          p.2 ∈ (_root_.Set.univ : Set (Perm α)) ∧ permDist p.1 p.2 = i} = permRel α i := by
    ext p
    simp
  have huniv : (_root_.Set.univ : Set (Perm α)).ncard = (Fintype.card α).factorial := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm]
  have hfac : ((Fintype.card α).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card α).factorial_ne_zero
  rw [permFreq_def, hset, ncard_permRel_eq_factorial_mul_permSphereValency hi, huniv,
    Nat.cast_mul, sq, mul_div_mul_left _ _ hfac]

/-- Left translation preserves distance frequencies `permFreq`. -/
theorem permFreq_leftTranslate (σ : Perm α) (D : Set (Perm α)) (i : ℕ) :
    permFreq ((fun x ↦ σ * x) '' D) i = permFreq D i := by
  have himg :
      {p : Perm α × Perm α | p.1 ∈ (fun x ↦ σ * x) '' D ∧ p.2 ∈ (fun x ↦ σ * x) '' D ∧
          permDist p.1 p.2 = i} =
        Prod.map (fun x ↦ σ * x) (fun x ↦ σ * x) ''
          {p : Perm α × Perm α | p.1 ∈ D ∧ p.2 ∈ D ∧ permDist p.1 p.2 = i} := by
    ext ⟨u, v⟩
    simp only [Set.mem_image, Prod.map_apply, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hdist⟩
      rw [permDist_mul_left] at hdist
      exact ⟨x, y, ⟨hx, hy, hdist⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨hx, hy, hdist⟩, rfl, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, (permDist_mul_left σ x y).trans hdist⟩
  have hinj1 : Function.Injective (fun x : Perm α ↦ σ * x) := mul_right_injective σ
  have hinj2 : Function.Injective (Prod.map (fun x : Perm α ↦ σ * x) (fun x : Perm α ↦ σ * x)) :=
    hinj1.prodMap hinj1
  rw [permFreq_def, permFreq_def, himg, Set.ncard_image_of_injective _ hinj2,
    Set.ncard_image_of_injective _ hinj1]

/-- On a subgroup `G : Subgroup (Perm α)`, `permFreq (G : Set (Perm α)) i` simplifies to a single
fixed-point count ratio over `G`. -/
theorem permFreq_subgroup (G : Subgroup (Perm α)) (i : ℕ) :
    permFreq (G : Set (Perm α)) i =
      (Set.ncard {g : Perm α | g ∈ G ∧ Fintype.card α - g.fixedPointCount = i} : ℝ) /
        (Set.ncard (G : Set (Perm α)) : ℝ) := by
  let S : Set (Perm α × Perm α) :=
    {p : Perm α × Perm α | p.1 ∈ (G : Set (Perm α)) ∧ p.2 ∈ (G : Set (Perm α)) ∧
      permDist p.1 p.2 = i}
  let T : Set (Perm α × Perm α) :=
    (G : Set (Perm α)) ×ˢ {g : Perm α | g ∈ G ∧ Fintype.card α - g.fixedPointCount = i}
  let e : {p : Perm α × Perm α // p ∈ S} ≃ {q : Perm α × Perm α // q ∈ T} :=
    { toFun := fun ⟨(x, y), hx, hy, hdist⟩ ↦
        ⟨(x, x * y⁻¹), ⟨hx, G.mul_mem hx (G.inv_mem hy), by rwa [← permDist_def]⟩⟩
      invFun := fun ⟨(x, g), hx, hg, hdist⟩ ↦
        ⟨(x, g⁻¹ * x), ⟨hx, G.mul_mem (G.inv_mem hg) hx, by
          rw [permDist_def, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
          exact hdist⟩⟩
      left_inv := fun ⟨(x, y), _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨(x, g), _⟩ ↦ by ext <;> simp }
  have hncard : S.ncard = (G : Set (Perm α)).ncard *
      {g : Perm α | g ∈ G ∧ Fintype.card α - g.fixedPointCount = i}.ncard := by
    rw [← Nat.card_coe_set_eq S, Nat.card_congr e, Nat.card_coe_set_eq T, Set.ncard_prod]
  have hGne : ((G : Set (Perm α)).ncard : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ncard_pos_of_nonempty ⟨1, G.one_mem⟩).ne'
  rw [permFreq_def]
  change (S.ncard : ℝ) / ((G : Set (Perm α)).ncard : ℝ) ^ 2 = _
  rw [hncard, Nat.cast_mul, sq, mul_div_mul_left _ _ hGne]

/-- A subset `D ⊆ Perm α` is a permutation $t$-design if it is nonempty and its distance moments
of order `i ∈ {1, …, t}` match those of the full symmetric group `Perm α`. -/
def IsPermDesign (D : Set (Perm α)) (t : ℕ) : Prop :=
  D.Nonempty ∧ ∀ i ∈ Finset.Icc 1 t,
    ∑ j ∈ Finset.range (Fintype.card α + 1), permFreq D j * (j : ℝ) ^ i =
      ∑ j ∈ Finset.range (Fintype.card α + 1),
        (permSphereValency (Fintype.card α) j : ℝ) / ((Fintype.card α).factorial : ℝ) *
          (j : ℝ) ^ i

/-- Definitional unfolding of `Equiv.Perm.IsPermDesign`. -/
theorem isPermDesign_def (D : Set (Perm α)) (t : ℕ) :
    IsPermDesign D t =
      (D.Nonempty ∧ ∀ i ∈ Finset.Icc 1 t,
        ∑ j ∈ Finset.range (Fintype.card α + 1), permFreq D j * (j : ℝ) ^ i =
          ∑ j ∈ Finset.range (Fintype.card α + 1),
            (permSphereValency (Fintype.card α) j : ℝ) / ((Fintype.card α).factorial : ℝ) *
              (j : ℝ) ^ i) :=
  rfl

/-- A permutation $t$-design is nonempty. -/
theorem IsPermDesign.nonempty {D : Set (Perm α)} {t : ℕ} (h : IsPermDesign D t) :
    D.Nonempty :=
  h.1

/-- For every `i ≤ t` (including `i = 0`), the `i`-th distance moment of a $t$-design equals that
of the full symmetric group. -/
theorem IsPermDesign.moment_eq {D : Set (Perm α)} {t : ℕ} (h : IsPermDesign D t)
    {i : ℕ} (hi : i ≤ t) :
    ∑ j ∈ Finset.range (Fintype.card α + 1), permFreq D j * (j : ℝ) ^ i =
      ∑ j ∈ Finset.range (Fintype.card α + 1),
        (permSphereValency (Fintype.card α) j : ℝ) / ((Fintype.card α).factorial : ℝ) *
          (j : ℝ) ^ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · have hfac : ((Fintype.card α).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card α).factorial_ne_zero
    simp only [pow_zero, mul_one, sum_permFreq h.nonempty, ← Finset.sum_div]
    rw [← Nat.cast_sum, sum_permSphereValency, div_self hfac]
  · exact h.2 i (Finset.mem_Icc.mpr ⟨hi_pos, hi⟩)

/-- Every permutation $t_2$-design is also a $t_1$-design for `t₁ ≤ t₂`. -/
theorem IsPermDesign.mono {D : Set (Perm α)} {t₁ t₂ : ℕ}
    (h : IsPermDesign D t₂) (hle : t₁ ≤ t₂) :
    IsPermDesign D t₁ :=
  ⟨h.1, fun i hi ↦ h.2 i (Finset.Icc_subset_Icc_right hle hi)⟩

/-- Every nonempty subset `D ⊆ Perm α` is a `0`-design. -/
theorem isPermDesign_zero {D : Set (Perm α)} (hD : D.Nonempty) :
    IsPermDesign D 0 :=
  ⟨hD, fun i hi ↦ by simp at hi⟩

/-- The full symmetric group `Set.univ : Set (Perm α)` is a $t$-design for every `t`. -/
theorem isPermDesign_univ (t : ℕ) :
    IsPermDesign (_root_.Set.univ : Set (Perm α)) t := by
  refine ⟨Set.univ_nonempty, fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_⟩
  rw [permFreq_univ (Finset.mem_range_succ_iff.mp hj)]

/-- Left translation preserves the $t$-design property. -/
theorem IsPermDesign.leftTranslate {D : Set (Perm α)} {t : ℕ}
    (h : IsPermDesign D t) (σ : Perm α) :
    IsPermDesign ((fun x ↦ σ * x) '' D) t := by
  refine ⟨h.nonempty.image _, fun i hi ↦ ?_⟩
  simp_rw [permFreq_leftTranslate]
  exact h.2 i hi

/-- Characterization of when a subgroup `G : Subgroup (Perm α)` is a permutation $t$-design. -/
theorem IsPermDesign.subgroup_iff (G : Subgroup (Perm α)) (t : ℕ) :
    IsPermDesign (G : Set (Perm α)) t ↔
      ∀ i ∈ Finset.Icc 1 t,
        ∑ j ∈ Finset.range (Fintype.card α + 1),
          (Set.ncard {g : Perm α | g ∈ G ∧ Fintype.card α - g.fixedPointCount = j} : ℝ) /
            (Set.ncard (G : Set (Perm α)) : ℝ) * (j : ℝ) ^ i =
        ∑ j ∈ Finset.range (Fintype.card α + 1),
          (permSphereValency (Fintype.card α) j : ℝ) / ((Fintype.card α).factorial : ℝ) *
            (j : ℝ) ^ i := by
  rw [isPermDesign_def]
  simp_rw [permFreq_subgroup]
  exact and_iff_right ⟨1, G.one_mem⟩

end FrequenciesAndDesigns

section ScalarProductsAndHalfStrength

open scoped Polynomial

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Scalar product on `ℝ[X]` attached to `D ⊆ Perm α`:
$\langle f, g \rangle_D = \sum_{i=0}^{|\alpha|} f_i f(i) g(i)$. -/
noncomputable def permInner (D : Set (Perm α)) (f g : ℝ[X]) : ℝ :=
  ∑ i ∈ Finset.range (Fintype.card α + 1), permFreq D i * f.eval (i : ℝ) * g.eval (i : ℝ)

/-- Ambient symmetric-group scalar product on `ℝ[X]`:
$\langle f, g \rangle_n = \frac{1}{n!} \sum_{k=0}^n w_{n-k} f(k) g(k)$. -/
noncomputable def permSpaceInner (n : ℕ) (f g : ℝ[X]) : ℝ :=
  ((n.factorial : ℝ)⁻¹) *
    ∑ k ∈ Finset.range (n + 1), (permSphereValency n k : ℝ) * f.eval (k : ℝ) * g.eval (k : ℝ)

/-- Definitional unfolding of `Equiv.Perm.permInner`. -/
theorem permInner_def (D : Set (Perm α)) (f g : ℝ[X]) :
    permInner D f g =
      ∑ i ∈ Finset.range (Fintype.card α + 1), permFreq D i * f.eval (i : ℝ) * g.eval (i : ℝ) :=
  rfl

/-- Definitional unfolding of `Equiv.Perm.permSpaceInner`. -/
theorem permSpaceInner_def (n : ℕ) (f g : ℝ[X]) :
    permSpaceInner n f g =
      ((n.factorial : ℝ)⁻¹) *
        ∑ k ∈ Finset.range (n + 1),
          (permSphereValency n k : ℝ) * f.eval (k : ℝ) * g.eval (k : ℝ) :=
  rfl

/-- On `Set.univ : Set (Perm α)`, `permInner` coincides with
`permSpaceInner (Fintype.card α)`. -/
theorem permInner_univ (f g : ℝ[X]) :
    permInner (_root_.Set.univ : Set (Perm α)) f g = permSpaceInner (Fintype.card α) f g := by
  rw [permInner_def, permSpaceInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [permFreq_univ (Finset.mem_range_succ_iff.mp hi), div_eq_inv_mul]
  ring

/-- Symmetry of `Equiv.Perm.permInner`. -/
theorem permInner_comm (D : Set (Perm α)) (f g : ℝ[X]) :
    permInner D f g = permInner D g f := by
  rw [permInner_def, permInner_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _

/-- Left translation preserves `Equiv.Perm.permInner`. -/
theorem permInner_leftTranslate (σ : Perm α) (D : Set (Perm α)) (f g : ℝ[X]) :
    permInner ((fun x ↦ σ * x) '' D) f g = permInner D f g := by
  simp_rw [permInner_def, permFreq_leftTranslate]

/-- Symmetry of `Equiv.Perm.permSpaceInner`. -/
theorem permSpaceInner_comm (n : ℕ) (f g : ℝ[X]) :
    permSpaceInner n f g = permSpaceInner n g f := by
  rw [permSpaceInner_def, permSpaceInner_def]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _

/-- If `D` is a permutation $t$-design and `(f * g).natDegree ≤ t`, then `permInner D f g` equals
the ambient scalar product `permSpaceInner (Fintype.card α) f g`. -/
theorem permInner_one_mul_eq_permSpaceInner {D : Set (Perm α)} {t : ℕ}
    (hD : IsPermDesign D t) {f g : ℝ[X]} (hdeg : (f * g).natDegree ≤ t) :
    permInner D f g = permSpaceInner (Fintype.card α) f g := by
  let p : ℝ[X] := f * g
  have hp : p = f * g := rfl
  have heval : ∀ j : ℕ, f.eval (j : ℝ) * g.eval (j : ℝ) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (j : ℝ) ^ k := by
    intro j
    rw [← Polynomial.eval_mul, ← hp]
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  rw [permInner_def, permSpaceInner_def, Finset.mul_sum]
  calc ∑ j ∈ Finset.range (Fintype.card α + 1),
          permFreq D j * f.eval (j : ℝ) * g.eval (j : ℝ)
      = ∑ j ∈ Finset.range (Fintype.card α + 1),
          permFreq D j * ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (j : ℝ) ^ k := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, heval j]
    _ = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k *
          ∑ j ∈ Finset.range (Fintype.card α + 1), permFreq D j * (j : ℝ) ^ k := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k *
          ∑ j ∈ Finset.range (Fintype.card α + 1),
            (permSphereValency (Fintype.card α) j : ℝ) / ((Fintype.card α).factorial : ℝ) *
              (j : ℝ) ^ k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkt : k ≤ t := (Finset.mem_range_succ_iff.mp hk).trans hdeg
        rw [hD.moment_eq hkt]
    _ = ∑ j ∈ Finset.range (Fintype.card α + 1),
          (permSphereValency (Fintype.card α) j : ℝ) / ((Fintype.card α).factorial : ℝ) *
            ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (j : ℝ) ^ k := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j ∈ Finset.range (Fintype.card α + 1),
          ((Fintype.card α).factorial : ℝ)⁻¹ *
            ((permSphereValency (Fintype.card α) j : ℝ) * f.eval (j : ℝ) * g.eval (j : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← heval j, div_eq_inv_mul]
        ring

/-- Expresses `permSpaceInner (Fintype.card α) 1 f` as the uniform average of
`f (|\alpha| - F(\sigma))` over all permutations `σ : Perm α`. -/
theorem permSpaceInner_eq_perm_avg (f : ℝ[X]) :
    permSpaceInner (Fintype.card α) 1 f =
      ((Fintype.card α).factorial : ℝ)⁻¹ *
        ∑ σ : Perm α, f.eval ((Fintype.card α - σ.fixedPointCount : ℕ) : ℝ) := by
  rw [permSpaceInner_def]
  congr 1
  have hmap : Set.MapsTo (fun σ : Perm α ↦ Fintype.card α - σ.fixedPointCount)
      (Finset.univ : Finset (Perm α)) (Finset.range (Fintype.card α + 1)) := by
    intro σ _
    exact Finset.mem_range_succ_iff.mpr (Nat.sub_le _ _)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ Fintype.card α := Finset.mem_range_succ_iff.mp hk
  have hfilt : (Finset.univ.filter fun σ : Perm α ↦ Fintype.card α - σ.fixedPointCount = k) =
      rencontres α (Fintype.card α - k) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_rencontres_iff]
    have hle := σ.fixedPointCount_le_card
    omega
  have heq : ∑ σ ∈ Finset.univ.filter (fun σ : Perm α ↦ Fintype.card α - σ.fixedPointCount = k),
        f.eval ((Fintype.card α - σ.fixedPointCount : ℕ) : ℝ) =
      ∑ _σ ∈ rencontres α (Fintype.card α - k), f.eval (k : ℝ) := by
    rw [hfilt]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [mem_rencontres_iff] at hσ
    rw [show Fintype.card α - σ.fixedPointCount = k by omega]
  rw [heq, Finset.sum_const, nsmul_eq_mul, card_rencontres_eq_rencontreNumber,
    permSphereValency_def, Polynomial.eval_one, mul_one]

/-- The half-strength $s = \lfloor (t + 1) / 2 \rfloor$ of a permutation $t$-design. -/
def halfStrength (t : ℕ) : ℕ :=
  (t + 1) / 2

/-- Definitional unfolding of `Equiv.Perm.halfStrength`. -/
theorem halfStrength_def (t : ℕ) :
    halfStrength t = (t + 1) / 2 :=
  rfl

/-- For `1 ≤ halfStrength t`, we have `2 * halfStrength t - 1 ≤ t`. -/
theorem two_mul_halfStrength_sub_one_le {t : ℕ} (ht : 1 ≤ halfStrength t) :
    2 * halfStrength t - 1 ≤ t := by
  have h1 : 1 ≤ 2 * halfStrength t := le_trans ht (Nat.le_mul_of_pos_left _ (by decide))
  have h2 : (2 * halfStrength t - 1) + 1 ≤ t + 1 := by
    rw [Nat.sub_add_cancel h1, halfStrength_def]
    omega
  exact Nat.le_of_add_le_add_right h2

/-- Non-vacuity witness on `Fin 3`: `Set.univ : Set (Perm (Fin 3))` is a `2`-design with
`permCoveringRadius = 0` and `permSpaceInner 3 1 X = 2`. -/
theorem permDesign_defs_witness :
    IsPermDesign (_root_.Set.univ : Set (Perm (Fin 3))) 2 ∧
      permCoveringRadius (_root_.Set.univ : Set (Perm (Fin 3))) = 0 ∧
      permSpaceInner 3 1 Polynomial.X = 2 := by
  refine ⟨isPermDesign_univ 2, permCoveringRadius_univ, ?_⟩
  rw [permSpaceInner_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.eval_one, Polynomial.eval_X, mul_one, permSphereValency_def]
  simp only [Nat.reduceSub, Nat.rencontreNumber_three_three, Nat.rencontreNumber_three_two,
    Nat.rencontreNumber_three_one, Nat.rencontreNumber_three_zero]
  norm_num

end ScalarProductsAndHalfStrength

section PolynomialPart

open Finset Polynomial

section SoleCharlier

variable (K : Type*) [Field K]

/-- Solé's sign-rescaled monic Charlier polynomial
$C_k(X) = (-1)^k C_k^{\mathrm{KLS}}(X; 1) = \sum_{i=0}^k (-1)^{k-i} \binom{k}{i} (X)_i$. -/
noncomputable def soleCharlierPoly (k : ℕ) : K[X] :=
  (-1 : K) ^ k • charlierPoly K 1 k

/-- Definitional unfolding of `Polynomial.soleCharlierPoly`. -/
theorem soleCharlierPoly_def (k : ℕ) :
    soleCharlierPoly K k = (-1 : K) ^ k • charlierPoly K 1 k :=
  rfl

/-- Reversed Charlier polynomial $\widehat{C_k}(X) = C_k(n - X)$. -/
noncomputable def revSoleCharlierPoly (n k : ℕ) : K[X] :=
  (soleCharlierPoly K k).comp (C (n : K) - X)

/-- Definitional unfolding of `Polynomial.revSoleCharlierPoly`. -/
theorem revSoleCharlierPoly_def (n k : ℕ) :
    revSoleCharlierPoly K n k = (soleCharlierPoly K k).comp (C (n : K) - X) :=
  rfl

/-- Evaluation of `revSoleCharlierPoly K n k` at `x`:
`(revSoleCharlierPoly K n k).eval x = (soleCharlierPoly K k).eval ((n : K) - x)`. -/
@[simp]
theorem eval_revSoleCharlierPoly (n k : ℕ) (x : K) :
    (revSoleCharlierPoly K n k).eval x = (soleCharlierPoly K k).eval ((n : K) - x) := by
  rw [revSoleCharlierPoly_def, eval_comp, eval_sub, eval_C, eval_X]

private lemma ascPochhammer_comp_neg_X {R : Type*} [CommRing R] (i : ℕ) :
    (ascPochhammer R i).comp (-X) = (-1 : R) ^ i • descPochhammer R i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp, ih,
      descPochhammer_succ_right, pow_succ]
    have hlin : (-X + (i : R[X])) = (-1 : R) • (X - (i : R[X])) := by
      rw [smul_eq_C_mul, map_neg, map_one]
      ring
    rw [hlin, smul_mul_assoc, mul_smul_comm, ← smul_assoc, smul_eq_mul]

/-- Expansion of `soleCharlierPoly K k` in the descending Pochhammer basis:
$C_k(X) = \sum_{i=0}^k (-1)^{k-i} \binom{k}{i} (X)_i$. -/
theorem soleCharlierPoly_eq_sum_descPochhammer (k : ℕ) :
    soleCharlierPoly K k =
      ∑ i ∈ range (k + 1), C ((-1 : K) ^ (k - i) * (k.choose i : K)) * descPochhammer K i := by
  rw [soleCharlierPoly_def, charlierPoly_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Finset.mem_range_succ_iff.mp hi
  rw [ascPochhammer_comp_neg_X, mul_smul_comm, smul_smul, inv_one, one_pow, mul_one,
    smul_eq_C_mul, ← mul_assoc, ← C_mul]
  congr 2
  have hpow : (-1 : K) ^ k * (-1 : K) ^ i = (-1 : K) ^ (k - i) := by
    calc (-1 : K) ^ k * (-1 : K) ^ i
        = (-1 : K) ^ ((k - i) + i) * (-1 : K) ^ i := by rw [Nat.sub_add_cancel hik]
      _ = (-1 : K) ^ (k - i) * ((-1 : K) ^ i * (-1 : K) ^ i) := by rw [pow_add, mul_assoc]
      _ = (-1 : K) ^ (k - i) := by rw [← mul_pow]; norm_num
  rw [← hpow]

/-- The degree-`0` Solé Charlier polynomial is `1`. -/
@[simp]
theorem soleCharlierPoly_zero : soleCharlierPoly K 0 = 1 := by
  rw [soleCharlierPoly_def, pow_zero, one_smul, charlierPoly_zero]

/-- The degree-`1` Solé Charlier polynomial is `X - 1`. -/
theorem soleCharlierPoly_one : soleCharlierPoly K 1 = X - 1 := by
  rw [soleCharlierPoly_def, pow_one, charlierPoly_one, inv_one, C_1, one_mul, neg_one_smul]
  ring

/-- The degree-`2` Solé Charlier polynomial is `X ^ 2 - C 3 * X + 1`. -/
theorem soleCharlierPoly_two : soleCharlierPoly K 2 = X ^ 2 - C 3 * X + 1 := by
  rw [soleCharlierPoly_def, charlierPoly_two, inv_one, one_pow, mul_one,
    show ((-1 : K) ^ 2) = 1 by norm_num, one_smul, show (2 : K) + 1 = 3 by norm_num, C_1]
  ring

/-- Origin evaluation `(soleCharlierPoly K k).eval 0 = (-1 : K) ^ k`. -/
@[simp]
theorem eval_zero_soleCharlierPoly (k : ℕ) :
    (soleCharlierPoly K k).eval 0 = (-1 : K) ^ k := by
  rw [soleCharlierPoly_def, smul_eq_C_mul, eval_mul, eval_C, eval_zero_charlierPoly, mul_one]

/-- Evaluation at `1`: `(soleCharlierPoly K k).eval 1 = (-1 : K) ^ k * (1 - (k : K))`. -/
theorem eval_one_soleCharlierPoly (k : ℕ) :
    (soleCharlierPoly K k).eval 1 = (-1 : K) ^ k * (1 - (k : K)) := by
  rw [soleCharlierPoly_eq_sum_descPochhammer, eval_finsetSum]
  cases k with
  | zero => simp
  | succ m =>
    rw [sum_range_succ', sum_range_succ']
    have htail : ∀ i ∈ range m,
        (C ((-1 : K) ^ (m + 1 - (i + 2)) * ((m + 1).choose (i + 2) : K)) *
          descPochhammer K (i + 2)).eval 1 = 0 := by
      intro i _
      rw [eval_mul, ← Nat.cast_one, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero]
    rw [Finset.sum_congr rfl htail, Finset.sum_const_zero, zero_add]
    simp only [Nat.zero_add, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      eval_mul, eval_C, descPochhammer_zero, Nat.add_sub_cancel, descPochhammer_one, eval_X]
    rw [show (m + 1).choose 1 = m + 1 from Nat.choose_one_right (m + 1),
      pow_succ (-1 : K) m]
    push_cast
    ring

/-- The natural degree of `soleCharlierPoly K k` is `k`. -/
@[simp]
theorem natDegree_soleCharlierPoly (k : ℕ) :
    (soleCharlierPoly K k).natDegree = k := by
  rw [soleCharlierPoly_def, smul_eq_C_mul, natDegree_C_mul (pow_ne_zero k (by norm_num)),
    natDegree_charlierPoly K one_ne_zero k]

/-- Every Solé Charlier polynomial `soleCharlierPoly K k` is nonzero. -/
theorem soleCharlierPoly_ne_zero (k : ℕ) :
    soleCharlierPoly K k ≠ 0 := by
  rw [soleCharlierPoly_def, smul_eq_C_mul]
  exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero k (by norm_num))) (charlierPoly_ne_zero K 1 k)

/-- Every Solé Charlier polynomial `soleCharlierPoly K k` is monic. -/
theorem monic_soleCharlierPoly (k : ℕ) :
    (soleCharlierPoly K k).Monic := by
  rw [Monic, soleCharlierPoly_def, smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_charlierPoly K one_ne_zero k, inv_one, ← mul_pow]
  norm_num

private lemma natDegree_C_sub_X (n : ℕ) :
    (C (n : K) - X).natDegree = 1 := by
  rw [sub_eq_add_neg, add_comm, natDegree_add_C, natDegree_neg, natDegree_X]

/-- The natural degree of `revSoleCharlierPoly K n k` is `k`. -/
@[simp]
theorem natDegree_revSoleCharlierPoly (n k : ℕ) :
    (revSoleCharlierPoly K n k).natDegree = k := by
  rw [revSoleCharlierPoly_def, natDegree_comp, natDegree_soleCharlierPoly, natDegree_C_sub_X,
    mul_one]

/-- Every reversed Solé Charlier polynomial `revSoleCharlierPoly K n k` is nonzero. -/
theorem revSoleCharlierPoly_ne_zero (n k : ℕ) :
    revSoleCharlierPoly K n k ≠ 0 := by
  intro h0
  have hev := congrArg (eval (n : K)) h0
  rw [revSoleCharlierPoly_def, eval_comp, eval_sub, eval_C, eval_X, sub_self,
    eval_zero_soleCharlierPoly, eval_zero] at hev
  exact pow_ne_zero k (by norm_num) hev

end SoleCharlier

/-- Functoriality of `soleCharlierPoly` under field homomorphisms. -/
@[simp]
theorem map_soleCharlierPoly {K L : Type*} [Field K] [Field L] (f : K →+* L) (k : ℕ) :
    (soleCharlierPoly K k).map f = soleCharlierPoly L k := by
  rw [soleCharlierPoly_def, soleCharlierPoly_def, smul_eq_C_mul, smul_eq_C_mul, Polynomial.map_mul,
    map_C, map_pow, map_neg, map_one, map_charlierPoly, map_one]

/-- Functoriality of `revSoleCharlierPoly` under field homomorphisms. -/
@[simp]
theorem map_revSoleCharlierPoly {K L : Type*} [Field K] [Field L] (f : K →+* L) (n k : ℕ) :
    (revSoleCharlierPoly K n k).map f = revSoleCharlierPoly L n k := by
  rw [revSoleCharlierPoly_def, revSoleCharlierPoly_def, Polynomial.map_comp, map_soleCharlierPoly,
    Polynomial.map_sub, map_C, map_natCast, map_X]

section ExponentialGeneratingFunctions

private lemma ring_choose_real_eq (x : ℝ) (k : ℕ) :
    Ring.choose x k = (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (-x) / (k.factorial : ℝ) := by
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hdesc : (descPochhammer ℤ k).smeval x = (descPochhammer ℝ k).eval x := by
    rw [← eval₂_smulOneHom_eq_smeval, ← eval_map, descPochhammer_map]
  have hch := Ring.descPochhammer_eq_factorial_smul_choose x k
  rw [hdesc, nsmul_eq_mul] at hch
  have hasc := ascPochhammer_eval_neg_eq_descPochhammer ℝ x k
  have hneg : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  rw [eq_div_iff hkf, mul_comm, ← hch, hasc, ← mul_assoc, hneg, one_mul]

/-- Exponential generating function for the KLS Charlier polynomials `charlierPoly ℝ a n`:
for `a ≠ 0` and `|t| < |a|`,
$\sum_{n=0}^\infty C_n(x; a) \frac{t^n}{n!} = e^t (1 - a^{-1} t)^x$. -/
theorem hasSum_eval_charlierPoly_mul_pow_div_factorial {a : ℝ} (ha : a ≠ 0) (x t : ℝ)
    (ht : |t| < |a|) :
    HasSum (fun n ↦ (charlierPoly ℝ a n).eval x * t ^ n / (n.factorial : ℝ))
      (Real.exp t * (1 - a⁻¹ * t) ^ x) := by
  let u : ℝ := -a⁻¹ * t
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hu_lt : |u| < 1 := by
    rw [show u = -a⁻¹ * t from rfl, abs_mul, abs_neg, abs_inv]
    exact (inv_mul_lt_one₀ ha_pos).mpr ht
  have hu_ball : u ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg u) |>.mpr hu_lt
  have hu_rad : u ∈ Metric.eball (0 : ℝ) (binomialSeries ℝ x).radius :=
    Metric.eball_subset_eball binomialSeries_radius_ge_one hu_ball
  have hbin_sum : HasSum (fun k ↦ binomialSeries ℝ x k fun _ ↦ u) ((1 + u) ^ x) := by
    simpa using (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := x)).hasSum hu_ball
  have hbin_norm : Summable fun k ↦ ‖binomialSeries ℝ x k fun _ ↦ u‖ :=
    (binomialSeries ℝ x).summable_norm_apply hu_rad
  let f : ℕ → ℝ := fun m ↦ t ^ m / (m.factorial : ℝ)
  let g : ℕ → ℝ := fun k ↦ binomialSeries ℝ x k fun _ ↦ u
  have hf_sum : HasSum f (Real.exp t) := by
    simpa [f, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) t
  have hf_norm : Summable fun m ↦ ‖f m‖ := by
    have hcongr : (fun m ↦ ‖f m‖) = fun m ↦ |t| ^ m / (m.factorial : ℝ) := by
      ext m
      simp only [f, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial)]
    rw [hcongr]
    exact Real.summable_pow_div_factorial |t|
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hbin_norm
  rw [hf_sum.tsum_eq, hbin_sum.tsum_eq] at hcauchy
  have hu1 : 1 + u = 1 - a⁻¹ * t := by
    simp [u, sub_eq_add_neg]
  rw [hu1] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [← Finset.sum_range_reflect (fun k ↦ f k * g (n - k)) (n + 1)]
  have hterm : ∀ k ∈ range (n + 1),
      f (n + 1 - 1 - k) * g (n - (n + 1 - 1 - k)) =
        ((n.choose k : ℝ) * a⁻¹ ^ k * (ascPochhammer ℝ k).eval (-x)) *
          t ^ n / (n.factorial : ℝ) := by
    intro k hk
    have hkn : k ≤ n := mem_range_succ_iff.mp hk
    have hsub1 : n + 1 - 1 - k = n - k := by omega
    have hsub2 : n - (n - k) = k := Nat.sub_sub_self hkn
    rw [hsub1, hsub2]
    simp only [f, g, binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ring_choose_real_eq, u]
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hnkf : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hchoose : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hpow_t : t ^ (n - k) * t ^ k = t ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    have hpow_neg : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul]
      norm_num
    rw [show -a⁻¹ * t = (-1 : ℝ) * a⁻¹ * t by ring, mul_pow, mul_pow]
    field_simp [hkf, hnkf, hnf]
    rw [hpow_neg]
    calc t ^ (n - k) * 1 * (ascPochhammer ℝ k).eval (-x) * t ^ k * (n.factorial : ℝ)
        = (t ^ (n - k) * t ^ k) * (ascPochhammer ℝ k).eval (-x) * (n.factorial : ℝ) := by ring
      _ = t ^ n * (ascPochhammer ℝ k).eval (-x) *
            ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
          rw [hpow_t, ← hchoose]
      _ = ((n - k).factorial : ℝ) * (ascPochhammer ℝ k).eval (-x) * (k.factorial : ℝ) *
            (n.choose k : ℝ) * t ^ n := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.sum_mul, ← eval_charlierPoly]

/-- Exponential generating function for Solé's Charlier polynomials `soleCharlierPoly ℝ n`:
for `|t| < 1`,
$\sum_{n=0}^\infty C_n(x) \frac{t^n}{n!} = e^{-t} (1 + t)^x$. -/
theorem hasSum_eval_soleCharlierPoly_mul_pow_div_factorial (x t : ℝ) (ht : |t| < 1) :
    HasSum (fun n ↦ (soleCharlierPoly ℝ n).eval x * t ^ n / (n.factorial : ℝ))
      (Real.exp (-t) * (1 + t) ^ x) := by
  have h := hasSum_eval_charlierPoly_mul_pow_div_factorial (a := 1) one_ne_zero x (-t)
    (by simpa using ht)
  rw [inv_one, one_mul, sub_neg_eq_add] at h
  refine h.congr_fun fun n ↦ ?_
  rw [soleCharlierPoly_def, smul_eq_C_mul, eval_mul, eval_C, neg_eq_neg_one_mul t, mul_pow]
  ring

end ExponentialGeneratingFunctions

end PolynomialPart

end Papers.arxiv_2108_04275

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Arala, "On the density of a set of
   primes associated to an elliptic curve", arXiv:2111.02562v3, https://arxiv.org/abs/2111.02562,
   DOI: https://doi.org/10.1016/j.jnt.2022.06.007. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02562.Defs
public import Papers.arxiv_2111_02562.MainCount
public import Papers.arxiv_2111_02562.SerreCondition

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Papers.arxiv_2111_02562.Reduction

/-!
# Euler Product Convergence, Bounds, and Conjectures 1.2 and 5.1 for `arXiv:2111.02562v3`

This file formalizes the analytic properties and structural theorems around Conjecture 1.2 /
Conjecture 5.1 (`main.tex:344-352, 631-640`) and the heuristic Euler product
(`main.tex:429-432, 622, 635`) from Nuno Arala's paper
*"On the density of a set of primes associated to an elliptic curve"* (`arXiv:2111.02562v3`,
*Journal of Number Theory*, 2023):

1. **Local factors and Euler-product convergence**: `localDensity` bounds (`1 / 3 ≤ localDensity ℓ`
   and `localDensity ℓ < 1` for primes `ℓ`), `summable_log_localDensity`,
   `multipliable_localDensity`, `aralaConstant_pos`, `one_fifth_lt_aralaConstant`, and
   `aralaConstant_lt_one_fourth`.
2. **Entanglement factor and conjectural density**: `entanglementFactor_pos`,
   `conjecturalDensity_pos`, and `conjecturalDensity_eq_if` matching the 2-case formula of
   Conjectures 1.2 and 5.1.
3. **Finite-`S` limit from Theorem 4.4**: `tendsto_deltaFinset_aralaConstant` and
   `tendsto_maincount_density_conjecturalDensity` showing that the unconditional density proved
   for finite prime sets `S` in Theorem 4.4 converges to `conjecturalDensity E` as `S` expands.
4. **Conjecture equivalence and witness specializations**:
   `aralaConjecture_iff_ramifiedDensityPrimeSet` and explicit specializations to
   `witnessCurve27a1` (`D = -3`, `(10 / 13) * aralaConstant`) and `witnessCurve64a1`
   (`D = -4`, `aralaConstant`).
-/

namespace Papers.arxiv_2111_02562

open Filter TauCeti WeierstrassCurve
open scoped Papers.arxiv_2111_02562 Topology

public section

noncomputable section

/-! ### 1. Local Factors, Euler Product Convergence, and Constant Bounds -/

section EulerProduct

private def localDensityError (ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) / (((ℓ : ℝ) - 1) ^ 2 * ((ℓ : ℝ) + 1))

private lemma localDensity_eq_one_sub (ℓ : ℕ) :
    localDensity ℓ = 1 - localDensityError ℓ := by
  rw [localDensity_def, localDensityError]

private lemma localDensityError_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 0 < localDensityError ℓ := by
  have hx : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hden : 0 < ((ℓ : ℝ) - 1) ^ 2 * ((ℓ : ℝ) + 1) := by
    have h1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (ℓ : ℝ) + 1 := by linarith
    positivity
  exact div_pos (by linarith) hden

private lemma localDensityError_le_two_thirds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    localDensityError ℓ ≤ 2 / 3 := by
  have hx : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hden : 0 < ((ℓ : ℝ) - 1) ^ 2 * ((ℓ : ℝ) + 1) := by
    have h1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (ℓ : ℝ) + 1 := by linarith
    positivity
  rw [localDensityError, div_le_div_iff₀ hden (by norm_num)]
  have hpoly : 0 ≤ ((ℓ : ℝ) - 2) * (2 * (ℓ : ℝ) ^ 2 + 2 * (ℓ : ℝ) - 1) := by nlinarith
  nlinarith

private lemma localDensityError_le_four_div_sq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    localDensityError ℓ ≤ 4 / (ℓ : ℝ) ^ 2 := by
  have hx : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (ℓ : ℝ) + 1 := by linarith
  have hden : 0 < ((ℓ : ℝ) - 1) ^ 2 * ((ℓ : ℝ) + 1) := by positivity
  have hsq : (0 : ℝ) < (ℓ : ℝ) ^ 2 := by positivity
  rw [localDensityError, div_le_div_iff₀ hden hsq]
  have hle : (ℓ : ℝ) ≤ 2 * ((ℓ : ℝ) - 1) := by linarith
  have hsq_le : (ℓ : ℝ) ^ 2 ≤ 4 * ((ℓ : ℝ) - 1) ^ 2 := by nlinarith
  have hcube : (ℓ : ℝ) ^ 3 ≤ 4 * ((ℓ : ℝ) - 1) ^ 2 * ((ℓ : ℝ) + 1) := by nlinarith
  linarith [show (ℓ : ℝ) * (ℓ : ℝ) ^ 2 = (ℓ : ℝ) ^ 3 by ring]

/-- For every `ℓ ≥ 2`, `1 / 3 ≤ localDensity ℓ`. -/
theorem one_third_le_localDensity {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 1 / 3 ≤ localDensity ℓ := by
  rw [localDensity_eq_one_sub]
  linarith [localDensityError_le_two_thirds hℓ]

/-- For every `ℓ ≥ 2`, `localDensity ℓ < 1`. -/
theorem localDensity_lt_one_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : localDensity ℓ < 1 := by
  rw [localDensity_eq_one_sub]
  linarith [localDensityError_pos hℓ]

/-- For every prime `ℓ`, `0 < localDensity ℓ`. -/
theorem localDensity_pos {ℓ : ℕ} (hℓ : ℓ.Prime) : 0 < localDensity ℓ :=
  lt_of_lt_of_le (by norm_num) (one_third_le_localDensity hℓ.two_le)

/-- For every prime `ℓ`, `localDensity ℓ < 1`. -/
theorem localDensity_lt_one {ℓ : ℕ} (hℓ : ℓ.Prime) : localDensity ℓ < 1 :=
  localDensity_lt_one_of_two_le hℓ.two_le

/-- The error terms `ℓ / ((ℓ - 1)² (ℓ + 1))` are summable over primes `ℓ`. -/
theorem summable_localDensityError :
    Summable (fun ℓ : Nat.Primes ↦ (ℓ.1 : ℝ) / (((ℓ.1 : ℝ) - 1) ^ 2 * ((ℓ.1 : ℝ) + 1))) := by
  have hnat : Summable (fun n : ℕ ↦ (4 : ℝ) * ((n : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left 4
  have hpr : Summable (fun ℓ : Nat.Primes ↦ (4 : ℝ) * ((ℓ.1 : ℝ) ^ 2)⁻¹) :=
    hnat.comp_injective Subtype.val_injective
  refine Summable.of_nonneg_of_le (fun ℓ ↦ (localDensityError_pos ℓ.2.two_le).le)
    (fun ℓ ↦ ?_) hpr
  simpa only [localDensityError, div_eq_mul_inv] using localDensityError_le_four_div_sq ℓ.2.two_le

/-- The logarithms `Real.log (localDensity ℓ)` are summable over primes `ℓ`. -/
theorem summable_log_localDensity :
    Summable (fun ℓ : Nat.Primes ↦ Real.log (localDensity (ℓ : ℕ))) := by
  have hneg : Summable (fun ℓ : Nat.Primes ↦ -localDensityError (ℓ : ℕ)) :=
    summable_localDensityError.neg
  have hlog := Real.summable_log_one_add_of_summable hneg
  refine hlog.congr fun ℓ ↦ ?_
  rw [localDensity_eq_one_sub, sub_eq_add_neg]

/-- The Euler product `∏' ℓ : Nat.Primes, localDensity ℓ` is unconditionally multipliable. -/
theorem multipliable_localDensity :
    Multipliable (fun ℓ : Nat.Primes ↦ localDensity (ℓ : ℕ)) :=
  Real.multipliable_of_summable_log (fun ℓ ↦ localDensity_pos ℓ.2) summable_log_localDensity

/-- Exponential-sum representation `C = exp (∑' ℓ, log (localDensity ℓ))`. -/
theorem aralaConstant_eq_exp_tsum_log :
    aralaConstant = Real.exp (∑' ℓ : Nat.Primes, Real.log (localDensity (ℓ : ℕ))) := by
  rw [aralaConstant_def]
  exact (Real.rexp_tsum_eq_tprod (fun ℓ ↦ localDensity_pos ℓ.2) summable_log_localDensity).symm

/-- The Arala constant `C` is strictly positive (`main.tex:346, 431`). -/
theorem aralaConstant_pos : 0 < aralaConstant := by
  rw [aralaConstant_eq_exp_tsum_log]
  exact Real.exp_pos _

/-- Partial products over finite sets of primes bound `aralaConstant` from above. -/
theorem aralaConstant_le_deltaFinset (S : Finset Nat.Primes) :
    aralaConstant ≤ deltaFinset (S.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ))) := by
  have hhas : Tendsto (fun t : Finset Nat.Primes ↦ ∏ ℓ ∈ t, localDensity (ℓ : ℕ))
      atTop (𝓝 aralaConstant) := by
    rw [aralaConstant_def]
    exact multipliable_localDensity.hasProd
  have hprod_eq : deltaFinset (S.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ))) =
      ∏ ℓ ∈ S, localDensity (ℓ : ℕ) := by
    rw [deltaFinset_def, Finset.prod_image (fun a _ b _ h ↦ (Nat.Primes.coe_nat_inj a b).mp h)]
  rw [hprod_eq]
  refine le_of_tendsto hhas ?_
  rw [eventually_atTop]
  refine ⟨S, fun t ht ↦ ?_⟩
  have hsplit : ∏ ℓ ∈ t, localDensity (ℓ : ℕ) =
      (∏ ℓ ∈ S, localDensity (ℓ : ℕ)) * ∏ ℓ ∈ t \ S, localDensity (ℓ : ℕ) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset ht]
  rw [hsplit]
  have hs_nonneg : 0 ≤ ∏ ℓ ∈ S, localDensity (ℓ : ℕ) :=
    Finset.prod_nonneg fun ℓ _ ↦ (localDensity_pos ℓ.2).le
  have htail_le : ∏ ℓ ∈ t \ S, localDensity (ℓ : ℕ) ≤ 1 :=
    Finset.prod_le_one₀ (fun ℓ _ ↦ (localDensity_pos ℓ.2).le)
      (fun ℓ _ ↦ (localDensity_lt_one ℓ.2).le)
  calc (∏ ℓ ∈ S, localDensity (ℓ : ℕ)) * ∏ ℓ ∈ t \ S, localDensity (ℓ : ℕ)
      ≤ (∏ ℓ ∈ S, localDensity (ℓ : ℕ)) * 1 := mul_le_mul_of_nonneg_left htail_le hs_nonneg
    _ = ∏ ℓ ∈ S, localDensity (ℓ : ℕ) := mul_one _

private def mkPrime (n : ℕ) (hn : n.Prime) : Nat.Primes := ⟨n, hn⟩

private def smallPrimesFive : Finset Nat.Primes :=
  {mkPrime 2 Nat.prime_two, mkPrime 3 Nat.prime_three, mkPrime 5 (by decide),
    mkPrime 7 (by decide), mkPrime 11 (by decide)}

private lemma mem_smallPrimesFive (ℓ : Nat.Primes) :
    ℓ ∈ smallPrimesFive ↔
      (ℓ : ℕ) = 2 ∨ (ℓ : ℕ) = 3 ∨ (ℓ : ℕ) = 5 ∨ (ℓ : ℕ) = 7 ∨ (ℓ : ℕ) = 11 := by
  simp only [smallPrimesFive, Finset.mem_insert, Finset.mem_singleton, ← Nat.Primes.coe_nat_inj]
  rfl

private lemma deltaFinset_smallPrimesFive :
    deltaFinset (smallPrimesFive.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ))) =
      395250947 / 1592524800 := by
  have himg : smallPrimesFive.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ)) =
      ({2, 3, 5, 7, 11} : Finset ℕ) := by
    ext n
    simp only [Finset.mem_image, mem_smallPrimesFive, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩; exact hℓ
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨mkPrime 2 Nat.prime_two, Or.inl rfl, rfl⟩
      · exact ⟨mkPrime 3 Nat.prime_three, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨mkPrime 5 (by decide), Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨mkPrime 7 (by decide), Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      · exact ⟨mkPrime 11 (by decide), Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
  rw [himg, deltaFinset_def]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [localDensity_def]
  norm_num

/-- Upper bound `C < 1 / 4` (`main.tex:431`, `C ≈ 0.24238005`). -/
theorem aralaConstant_lt_one_fourth : aralaConstant < 1 / 4 := by
  have hle := aralaConstant_le_deltaFinset smallPrimesFive
  rw [deltaFinset_smallPrimesFive] at hle
  linarith

private def smallPrimesSix : Finset Nat.Primes :=
  insert (mkPrime 13 (by decide)) smallPrimesFive

private lemma mem_smallPrimesSix (ℓ : Nat.Primes) :
    ℓ ∈ smallPrimesSix ↔
      (ℓ : ℕ) = 13 ∨ (ℓ : ℕ) = 2 ∨ (ℓ : ℕ) = 3 ∨ (ℓ : ℕ) = 5 ∨ (ℓ : ℕ) = 7 ∨ (ℓ : ℕ) = 11 := by
  simp only [smallPrimesSix, smallPrimesFive, Finset.mem_insert, Finset.mem_singleton,
    ← Nat.Primes.coe_nat_inj]
  rfl

private lemma deltaFinset_smallPrimesSix :
    deltaFinset (smallPrimesSix.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ))) =
      113098235263 / 458647142400 := by
  have himg : smallPrimesSix.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ)) =
      insert 13 (smallPrimesFive.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ))) := by
    rw [smallPrimesSix, Finset.image_insert]
    rfl
  have h13 : 13 ∉ smallPrimesFive.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ)) := by
    rw [Finset.mem_image]
    rintro ⟨ℓ, hℓ, heq⟩
    rw [mem_smallPrimesFive] at hℓ
    omega
  rw [himg, deltaFinset_def, Finset.prod_insert h13, ← deltaFinset_def, deltaFinset_smallPrimesFive]
  simp only [localDensity_def]
  norm_num

private lemma neg_log_localDensity_le_of_seventeen_le {ℓ : ℕ} (hℓ : 17 ≤ ℓ) :
    -Real.log (localDensity ℓ) ≤ (125 / 99 : ℝ) * ((ℓ : ℝ) ^ 2)⁻¹ := by
  have hx : (17 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : 2 ≤ ℓ := by omega
  have hden : 0 < ((ℓ : ℝ) - 1) ^ 2 * ((ℓ : ℝ) + 1) := by
    have h1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    have h3 : (0 : ℝ) < (ℓ : ℝ) + 1 := by linarith
    positivity
  have herr_le : localDensityError ℓ ≤ (5 / 4 : ℝ) * ((ℓ : ℝ) ^ 2)⁻¹ := by
    rw [localDensityError, ← div_eq_mul_inv, div_div, div_le_div_iff₀ hden (by positivity)]
    have hpoly : 0 ≤ ((ℓ : ℝ) - 6) * ((ℓ : ℝ) ^ 2 + (ℓ : ℝ) + 1) + 11 := by
      have : 0 ≤ (ℓ : ℝ) - 6 := by linarith
      nlinarith
    nlinarith
  have hdens_ge : (99 / 100 : ℝ) ≤ localDensity ℓ := by
    rw [localDensity_eq_one_sub, localDensityError]
    have h100 : 100 * (ℓ : ℝ) ≤ ((ℓ : ℝ) - 1) ^ 2 * ((ℓ : ℝ) + 1) := by
      have hpoly : 0 ≤ ((ℓ : ℝ) - 17) * ((ℓ : ℝ) ^ 2 + 16 * (ℓ : ℝ) + 171) + 2908 := by
        have : 0 ≤ (ℓ : ℝ) - 17 := by linarith
        nlinarith
      nlinarith
    have hle : (ℓ : ℝ) / (((ℓ : ℝ) - 1) ^ 2 * ((ℓ : ℝ) + 1)) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hden (by norm_num)]
      linarith
    linarith
  have hpos : 0 < localDensity ℓ := lt_of_lt_of_le (by norm_num) hdens_ge
  have hpos' : 1 - localDensityError ℓ ≠ 0 := by
    rw [← localDensity_eq_one_sub]
    exact hpos.ne'
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hsub_eq : 1 - (localDensity ℓ)⁻¹ = -(localDensityError ℓ / localDensity ℓ) := by
    rw [localDensity_eq_one_sub]
    field_simp [hpos']
    ring
  rw [hsub_eq] at hlog
  have hbound : localDensityError ℓ / localDensity ℓ ≤ (125 / 99 : ℝ) * ((ℓ : ℝ) ^ 2)⁻¹ := by
    calc localDensityError ℓ / localDensity ℓ
        ≤ localDensityError ℓ / (99 / 100) :=
          div_le_div_of_nonneg_left (localDensityError_pos h2).le (by norm_num) hdens_ge
      _ ≤ ((5 / 4 : ℝ) * ((ℓ : ℝ) ^ 2)⁻¹) / (99 / 100) := by
          gcongr
      _ = (125 / 99 : ℝ) * ((ℓ : ℝ) ^ 2)⁻¹ := by ring
  linarith

private lemma seventeen_le_of_notMem_smallPrimesSix {ℓ : Nat.Primes} (h : ℓ ∉ smallPrimesSix) :
    17 ≤ (ℓ : ℕ) := by
  by_contra! hlt
  have h17 : ∀ n < 17, n.Prime → n = 13 ∨ n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 := by decide
  exact h ((mem_smallPrimesSix ℓ).mpr (h17 ℓ.1 hlt ℓ.2))

/-- Lower bound `1 / 5 < C` (`main.tex:431`, `C ≈ 0.24238005`). -/
theorem one_fifth_lt_aralaConstant : 1 / 5 < aralaConstant := by
  have hsum_tail : ∀ t : Finset Nat.Primes,
      ∑ ℓ ∈ smallPrimesSix, Real.log (localDensity (ℓ : ℕ)) - 125 / 1584 ≤
        ∑ ℓ ∈ t, Real.log (localDensity (ℓ : ℕ)) := by
    intro t
    have hlog_nonpos : ∀ ℓ : Nat.Primes, Real.log (localDensity (ℓ : ℕ)) ≤ 0 := fun ℓ ↦
      Real.log_nonpos (localDensity_pos ℓ.2).le (localDensity_lt_one ℓ.2).le
    have h1 : ∑ ℓ ∈ t, Real.log (localDensity (ℓ : ℕ)) =
        (∑ ℓ ∈ t ∩ smallPrimesSix, Real.log (localDensity (ℓ : ℕ))) +
          ∑ ℓ ∈ t \ smallPrimesSix, Real.log (localDensity (ℓ : ℕ)) := by
      have hunion : (t ∩ smallPrimesSix) ∪ (t \ smallPrimesSix) = t := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.sum_union (disjoint_sdiff_self_right.mono_left Finset.inter_subset_right),
        hunion]
    have h_inter : ∑ ℓ ∈ smallPrimesSix, Real.log (localDensity (ℓ : ℕ)) ≤
        ∑ ℓ ∈ t ∩ smallPrimesSix, Real.log (localDensity (ℓ : ℕ)) := by
      have hsplit : ∑ ℓ ∈ smallPrimesSix, Real.log (localDensity (ℓ : ℕ)) =
          (∑ ℓ ∈ t ∩ smallPrimesSix, Real.log (localDensity (ℓ : ℕ))) +
            ∑ ℓ ∈ smallPrimesSix \ (t ∩ smallPrimesSix), Real.log (localDensity (ℓ : ℕ)) := by
        rw [← Finset.sum_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset Finset.inter_subset_right]
      have hsdiff_nonpos :
          ∑ ℓ ∈ smallPrimesSix \ (t ∩ smallPrimesSix), Real.log (localDensity (ℓ : ℕ)) ≤ 0 :=
        Finset.sum_nonpos fun ℓ _ ↦ hlog_nonpos ℓ
      linarith
    let u := t \ smallPrimesSix
    let M := max 16 (u.sup (fun ℓ : Nat.Primes ↦ (ℓ : ℕ)))
    have hsub_Ioc : u.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ)) ⊆ Finset.Ioc 16 M := by
      intro n hn
      rw [Finset.mem_image] at hn
      obtain ⟨ℓ, hℓu, rfl⟩ := hn
      rw [Finset.mem_Ioc]
      exact ⟨by have := seventeen_le_of_notMem_smallPrimesSix (Finset.mem_sdiff.mp hℓu).2; omega,
        le_trans (Finset.le_sup hℓu) (le_max_right _ _)⟩
    have h_tail : -(125 / 1584 : ℝ) ≤ ∑ ℓ ∈ u, Real.log (localDensity (ℓ : ℕ)) := by
      have hneg_sum : ∑ ℓ ∈ u, -Real.log (localDensity (ℓ : ℕ)) ≤ 125 / 1584 := by
        calc ∑ ℓ ∈ u, -Real.log (localDensity (ℓ : ℕ))
            ≤ ∑ ℓ ∈ u, (125 / 99 : ℝ) * ((ℓ.1 : ℝ) ^ 2)⁻¹ := by
                refine Finset.sum_le_sum fun ℓ hℓu ↦ ?_
                exact neg_log_localDensity_le_of_seventeen_le
                  (seventeen_le_of_notMem_smallPrimesSix (Finset.mem_sdiff.mp hℓu).2)
          _ = (125 / 99 : ℝ) * ∑ ℓ ∈ u, ((ℓ.1 : ℝ) ^ 2)⁻¹ := by rw [← Finset.mul_sum]
          _ = (125 / 99 : ℝ) *
                ∑ n ∈ u.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ)), ((n : ℝ) ^ 2)⁻¹ := by
                rw [Finset.sum_image (fun a _ b _ h ↦ (Nat.Primes.coe_nat_inj a b).mp h)]
          _ ≤ (125 / 99 : ℝ) * ∑ n ∈ Finset.Ioc 16 M, ((n : ℝ) ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc (fun _ _ _ ↦ by positivity))
                  (by norm_num)
          _ ≤ (125 / 99 : ℝ) * ((16 : ℝ)⁻¹ - (M : ℝ)⁻¹) := by
                gcongr
                exact sum_Ioc_inv_sq_le_sub (by norm_num) (le_max_left _ _)
          _ ≤ (125 / 99 : ℝ) * (16 : ℝ)⁻¹ := by
                gcongr
                simp
          _ = 125 / 1584 := by norm_num
      rw [Finset.sum_neg_distrib] at hneg_sum
      linarith
    linarith
  have htsum_ge : ∑ ℓ ∈ smallPrimesSix, Real.log (localDensity (ℓ : ℕ)) - 125 / 1584 ≤
      ∑' ℓ : Nat.Primes, Real.log (localDensity (ℓ : ℕ)) :=
    ge_of_tendsto summable_log_localDensity.hasSum (eventually_atTop.mpr ⟨∅, fun t _ ↦ hsum_tail t⟩)
  have hexp := Real.exp_le_exp.mpr htsum_ge
  rw [← aralaConstant_eq_exp_tsum_log, sub_eq_add_neg, Real.exp_add, Real.exp_sum] at hexp
  have hexp_eq : (∏ ℓ ∈ smallPrimesSix, Real.exp (Real.log (localDensity (ℓ : ℕ)))) =
      deltaFinset (smallPrimesSix.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ))) := by
    rw [deltaFinset_def, Finset.prod_image (fun a _ b _ h ↦ (Nat.Primes.coe_nat_inj a b).mp h)]
    refine Finset.prod_congr rfl fun ℓ _ ↦ Real.exp_log (localDensity_pos ℓ.2)
  have hexp_tail : 1 - (125 / 1584 : ℝ) ≤ Real.exp (-(125 / 1584 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(125 / 1584 : ℝ))]
  have hprod_nonneg : 0 ≤ deltaFinset (smallPrimesSix.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ))) := by
    rw [deltaFinset_def]
    exact Finset.prod_nonneg fun n hn ↦ by
      rw [Finset.mem_image] at hn
      obtain ⟨ℓ, _, rfl⟩ := hn
      exact (localDensity_pos ℓ.2).le
  have hlow : deltaFinset (smallPrimesSix.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ))) *
        (1 - 125 / 1584 : ℝ) ≤ aralaConstant :=
    le_trans (mul_le_mul_of_nonneg_left hexp_tail hprod_nonneg) (by rwa [hexp_eq] at hexp)
  rw [deltaFinset_smallPrimesSix] at hlow
  linarith

end EulerProduct

/-! ### 2. Entanglement Factor, Conjectural Density, and Finite-`S` Limit -/

section ConjectureTheory

private lemma odd_entanglement_term_abs_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    |(0 - (ℓ : ℝ)) / ((ℓ : ℝ) ^ 3 - (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) + 1)| ≤ 3 / 13 := by
  have hx : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hden : 0 < (ℓ : ℝ) ^ 3 - (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) + 1 := by
    have hpoly : 0 ≤ ((ℓ : ℝ) - 3) * ((ℓ : ℝ) ^ 2 + 2 * (ℓ : ℝ) + 4) + 13 := by
      have : 0 ≤ (ℓ : ℝ) - 3 := by linarith
      nlinarith
    nlinarith
  rw [zero_sub, abs_div, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < ℓ), abs_of_pos hden,
    div_le_div_iff₀ hden (by norm_num)]
  have hpoly : 0 ≤ ((ℓ : ℝ) - 3) * (3 * (ℓ : ℝ) ^ 2 + 6 * (ℓ : ℝ) - 1) := by
    have h1 : 0 ≤ (ℓ : ℝ) - 3 := by linarith
    have h2 : 0 ≤ 3 * (ℓ : ℝ) ^ 2 + 6 * (ℓ : ℝ) - 1 := by nlinarith
    nlinarith
  nlinarith

/-- Whenever `D % 4 = 0` or `2` does not divide `|D|`, `0 < entanglementFactor D`. -/
theorem entanglementFactor_pos_of_odd_primeFactors {D : ℤ}
    (hodd : D % 4 ≠ 0 → 2 ∉ D.natAbs.primeFactors) : 0 < entanglementFactor D := by
  rw [entanglementFactor_def]
  by_cases hmod : D % 4 = 0
  · simp [hmod]
  · simp only [hmod, ↓reduceIte]
    let f : ℕ → ℝ := fun ℓ ↦ (-(ℓ : ℝ)) / ((ℓ : ℝ) ^ 3 - (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) + 1)
    have h2 : 2 ∉ D.natAbs.primeFactors := hodd hmod
    have h3 : ∀ ℓ ∈ D.natAbs.primeFactors, 3 ≤ ℓ := by
      intro ℓ hℓ
      have hpr := (Nat.prime_of_mem_primeFactors hℓ).two_le
      have hne2 : ℓ ≠ 2 := fun heq ↦ h2 (heq ▸ hℓ)
      omega
    have hf_le : ∀ ℓ ∈ D.natAbs.primeFactors, |f ℓ| ≤ 3 / 13 := fun ℓ hℓ ↦ by
      simpa only [f, zero_sub] using odd_entanglement_term_abs_le (h3 ℓ hℓ)
    rcases D.natAbs.primeFactors.eq_empty_or_nonempty with hemp | ⟨ℓ₀, hℓ₀⟩
    · rw [hemp, Finset.prod_empty]
      norm_num
    · have hprod_abs : |∏ ℓ ∈ D.natAbs.primeFactors, f ℓ| ≤ 3 / 13 := by
        rw [Finset.abs_prod, ← Finset.mul_prod_erase D.natAbs.primeFactors (fun ℓ ↦ |f ℓ|) hℓ₀]
        have hrest : ∏ ℓ ∈ D.natAbs.primeFactors.erase ℓ₀, |f ℓ| ≤ 1 :=
          Finset.prod_le_one₀ (fun ℓ _ ↦ abs_nonneg _)
            (fun ℓ hℓ ↦ le_trans (hf_le ℓ (Finset.mem_of_mem_erase hℓ)) (by norm_num))
        calc |f ℓ₀| * ∏ ℓ ∈ D.natAbs.primeFactors.erase ℓ₀, |f ℓ|
            ≤ |f ℓ₀| * 1 := mul_le_mul_of_nonneg_left hrest (abs_nonneg _)
          _ = |f ℓ₀| := mul_one _
          _ ≤ 3 / 13 := hf_le ℓ₀ hℓ₀
      have hge : -(3 / 13 : ℝ) ≤ ∏ ℓ ∈ D.natAbs.primeFactors, f ℓ :=
        (abs_le.mp hprod_abs).1
      change 0 < 1 + ∏ ℓ ∈ D.natAbs.primeFactors, f ℓ
      linarith

/-- For any elliptic curve `E/ℚ`, the entanglement factor `entanglementFactor (quadDiscr E)`
is strictly positive (`main.tex:350`). -/
theorem entanglementFactor_pos (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    0 < entanglementFactor (quadDiscr E) := by
  refine entanglementFactor_pos_of_odd_primeFactors fun hmod h2 ↦ ?_
  have hmod1 : quadDiscr E % 4 = 1 := (quadDiscr_mod_four E).resolve_left hmod
  have h2Z : (2 : ℤ) ∣ quadDiscr E := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors h2)
  omega

/-- For any elliptic curve `E/ℚ`, the conjectural density `conjecturalDensity E` is strictly
positive (`main.tex:344-352, 631-640`). -/
theorem conjecturalDensity_pos (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    0 < conjecturalDensity E := by
  rw [conjecturalDensity_def]
  exact mul_pos (entanglementFactor_pos E) aralaConstant_pos

/-- Explicit two-case formula for `conjecturalDensity E` matching Conjecture 1.2 / Conjecture 5.1
(`main.tex:348-351, 631-640`). -/
theorem conjecturalDensity_eq_if (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    conjecturalDensity E =
      if quadDiscr E % 4 = 0 then aralaConstant
      else (1 + ∏ ℓ ∈ (quadDiscr E).natAbs.primeFactors,
        (-(ℓ : ℝ)) / ((ℓ : ℝ) ^ 3 - (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) + 1)) * aralaConstant := by
  rw [conjecturalDensity_def, entanglementFactor_def]
  split_ifs <;> simp

/-- Finite-`S` Euler products `δ_S` converge to `aralaConstant` as `S` expands over primes. -/
theorem tendsto_deltaFinset_aralaConstant :
    Tendsto (fun S : Finset Nat.Primes ↦ deltaFinset (S.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ))))
      atTop (𝓝 aralaConstant) := by
  have hhas : Tendsto (fun S : Finset Nat.Primes ↦ ∏ ℓ ∈ S, localDensity (ℓ : ℕ))
      atTop (𝓝 aralaConstant) := by
    rw [aralaConstant_def]
    exact multipliable_localDensity.hasProd
  refine hhas.congr fun S ↦ ?_
  rw [deltaFinset_def, Finset.prod_image (fun a _ b _ h ↦ (Nat.Primes.coe_nat_inj a b).mp h)]

/-- The unconditional finite-`S` densities from Theorem 4.4 converge to
`conjecturalDensity E` as `S : Finset Nat.Primes` grows (`main.tex:622, 635`). -/
theorem tendsto_maincount_density_conjecturalDensity (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Tendsto (fun S : Finset Nat.Primes ↦
        let S' := S.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ))
        if quadDiscr E % 4 = 0 then deltaFinset S'
        else if 2 * (quadDiscr E).natAbs ∣ ∏ ℓ ∈ S', ℓ then
          entanglementFactor (quadDiscr E) * deltaFinset S'
        else deltaFinset S')
      atTop (𝓝 (conjecturalDensity E)) := by
  rcases quadDiscr_mod_four E with h0 | h1
  · have hlim : Tendsto
        (fun S : Finset Nat.Primes ↦ deltaFinset (S.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ))))
        atTop (𝓝 (conjecturalDensity E)) := by
      have hcd : conjecturalDensity E = aralaConstant := by
        rw [conjecturalDensity_def, entanglementFactor_def]
        simp only [h0, ↓reduceIte, one_mul]
      rw [hcd]
      exact tendsto_deltaFinset_aralaConstant
    refine hlim.congr' (Eventually.of_forall fun S ↦ ?_)
    simp [h0]
  · have hne0 : quadDiscr E % 4 ≠ 0 := by omega
    have hD_sf : Squarefree (quadDiscr E).natAbs :=
      squarefree_natAbs_quadDiscr_of_mod_four_eq_one (isFundamentalDiscr_quadDiscr E) h1
    have h2_not_D : 2 ∉ (quadDiscr E).natAbs.primeFactors := fun h2m ↦ by
      have h2Z : (2 : ℤ) ∣ quadDiscr E := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors h2m)
      omega
    let T : Finset Nat.Primes :=
      insert (⟨2, Nat.prime_two⟩ : Nat.Primes)
        ((quadDiscr E).natAbs.primeFactors.attach.image
          (fun p ↦ (⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩ : Nat.Primes)))
    have hlim : Tendsto (fun S : Finset Nat.Primes ↦
        entanglementFactor (quadDiscr E) *
          deltaFinset (S.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ))))
        atTop (𝓝 (conjecturalDensity E)) := by
      rw [conjecturalDensity_def]
      exact tendsto_const_nhds.mul tendsto_deltaFinset_aralaConstant
    refine hlim.congr' ?_
    rw [Filter.EventuallyEq, eventually_atTop]
    refine ⟨T, fun S hTS ↦ ?_⟩
    dsimp only
    rw [ite_eq_right hne0]
    have h2D :
        2 * (quadDiscr E).natAbs ∣ ∏ ℓ ∈ S.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ)), ℓ := by
      have h2S : 2 ∈ S.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ)) :=
        Finset.mem_image.mpr
          ⟨(⟨2, Nat.prime_two⟩ : Nat.Primes), hTS (Finset.mem_insert_self _ _), rfl⟩
      have hDS : (quadDiscr E).natAbs.primeFactors ⊆ S.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ)) := by
        intro p hp
        refine Finset.mem_image.mpr
          ⟨(⟨p, Nat.prime_of_mem_primeFactors hp⟩ : Nat.Primes), hTS ?_, rfl⟩
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
      have hD_prod : ∏ p ∈ (quadDiscr E).natAbs.primeFactors, p = (quadDiscr E).natAbs :=
        Nat.prod_primeFactors_of_squarefree hD_sf
      have h2_dvd : 2 ∣ ∏ ℓ ∈ S.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ)), ℓ :=
        Finset.dvd_prod_of_mem id h2S
      have hD_dvd : (quadDiscr E).natAbs ∣ ∏ ℓ ∈ S.image (fun ℓ : Nat.Primes ↦ (ℓ : ℕ)), ℓ := by
        rw [← hD_prod]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hDS
      have hcop : Nat.Coprime 2 (quadDiscr E).natAbs :=
        Nat.prime_two.coprime_iff_not_dvd.mpr fun h2d ↦
          h2_not_D (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, NeZero.ne _⟩)
      exact hcop.mul_dvd_of_dvd_of_dvd h2_dvd hD_dvd
    simp only [h2D, ↓reduceIte]

/-- For a Serre curve `E/ℚ`, Conjecture 1.2 / Conjecture 5.1 (`AralaConjecture E`) holds if and
only if
`ramifiedDensityPrimeSet E` (`R_E`) has natural density `conjecturalDensity E`
(`main.tex:331-352, 631-640`). -/
theorem aralaConjecture_iff_ramifiedDensityPrimeSet (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hserre : IsSerreCurve E) :
    AralaConjecture E ↔
      NumberField.Set.HasNaturalDensity (ramifiedDensityPrimeSet E) (conjecturalDensity E) := by
  rw [aralaConjecture_def]
  exact ⟨fun h ↦ (hasNaturalDensity_ramifiedDensityPrimeSet_iff_coprimePrimeSet E hserre _).mpr
      (h hserre),
    fun h _ ↦ (hasNaturalDensity_ramifiedDensityPrimeSet_iff_coprimePrimeSet E hserre _).mp h⟩

end ConjectureTheory

/-! ### 3. Witness Curve Specializations (`27a1` and `64a1`) -/

section WitnessSpecializations

/-- For `witnessCurve27a1` (`D = -3 ≡ 1 (mod 4)`), the conjectural density is
`(10 / 13) * aralaConstant`. -/
theorem conjecturalDensity_witnessCurve27a1 :
    conjecturalDensity witnessCurve27a1 = (10 / 13) * aralaConstant := by
  rw [conjecturalDensity_def, witnessCurve27a1_quadDiscr, entanglementFactor_def]
  have hmod : (-3 : ℤ) % 4 ≠ 0 := by decide
  have hpf : ((-3 : ℤ).natAbs).primeFactors = {3} := by
    have : (-3 : ℤ).natAbs = 3 := rfl
    rw [this, Nat.Prime.primeFactors Nat.prime_three]
  simp only [hmod, ↓reduceIte, hpf, Finset.prod_singleton]
  norm_num

/-- For `witnessCurve64a1` (`D = -4 ≡ 0 (mod 4)`), the conjectural density is `aralaConstant`. -/
theorem conjecturalDensity_witnessCurve64a1 :
    conjecturalDensity witnessCurve64a1 = aralaConstant := by
  rw [conjecturalDensity_def, entanglementFactor_def, witnessCurve64a1_quadDiscr_mod_four]
  simp

/-- Explicit Conjecture 1.2 / Conjecture 5.1 evaluation for `witnessCurve27a1`. -/
theorem aralaConjecture_witnessCurve27a1_iff :
    AralaConjecture witnessCurve27a1 ↔
      (IsSerreCurve witnessCurve27a1 →
        NumberField.Set.HasNaturalDensity (coprimePrimeSet witnessCurve27a1)
          ((10 / 13) * aralaConstant)) := by
  rw [aralaConjecture_def, conjecturalDensity_witnessCurve27a1]

/-- Explicit Conjecture 1.2 / Conjecture 5.1 evaluation for `witnessCurve64a1`. -/
theorem aralaConjecture_witnessCurve64a1_iff :
    AralaConjecture witnessCurve64a1 ↔
      (IsSerreCurve witnessCurve64a1 →
        NumberField.Set.HasNaturalDensity (coprimePrimeSet witnessCurve64a1) aralaConstant) := by
  rw [aralaConjecture_def, conjecturalDensity_witnessCurve64a1]

end WitnessSpecializations

end

end

end Papers.arxiv_2111_02562

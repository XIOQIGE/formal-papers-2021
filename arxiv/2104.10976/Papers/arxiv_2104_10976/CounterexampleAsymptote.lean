module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helge Knutsen, "Daubechies' time-frequency
   localization operator on Cantor type sets II", arXiv:2104.10976v1,
   https://arxiv.org/abs/2104.10976v1, DOI: https://doi.org/10.1016/j.jfa.2022.109412. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval
public import Papers.arxiv_2104_10976.ExponentialDecay

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reverse Canonical Counterexample to Precise Asymptotics

This module formalizes Section 3.5 ("Proof of Theorem 3.3 (c): Counterexample to precise
asymptotic estimate") and the unified statement of Theorem 3.3 of Helge Knutsen, "Daubechies'
time-frequency localization operator on Cantor type sets II" (`arXiv:2104.10976`), entirely under
standard Lean axioms:

1. Shift identity expressing the reverse canonical Cantor set as a translation of the canonical
   Cantor set, the inner radius $R_{\mathrm{inner}}$, eigenvalue index exclusion
   $k \ge \lfloor \pi R_{\mathrm{inner}}^2 \rfloor$, and the universal factor-2 bound.
2. Limiting relative areas as $k \to \infty$ for $s = a k$ ($a > 1$ and $a = 1$), together with
   the lower and upper comparison inequalities against the limiting relative areas and the
   common-upper-bound example.
3. Significant and insignificant integral estimates for shifted canonical Cantor sets at large
   indices $k \ge \gamma \pi R(n)^2$.
4. Vanishing of the operator-norm ratio
   $\|P_{\mathcal{C}_n(R(n), M, \underline{\mathcal{A}})}\|_{\mathrm{op}} /
   \|P_{\mathcal{C}_n(R(n), M, \overline{\mathcal{A}})}\|_{\mathrm{op}} \to 0$
   and the unified radius-condition theorem combining parts (a), (b), and (c).
-/

open MeasureTheory Filter Topology

namespace Papers.arxiv_2104_10976

public section

/-! ### 1. Reverse Canonical Shift, Inner Radius, and Universal Eigenvalue Bound -/

/-- The discrete Cantor set for the reverse canonical alphabet is a shift of the canonical
discrete Cantor set by `(M - kA) * ∑ j < n, M^j`. -/
theorem discreteCantorSet_reverseCanonical (n : ℕ) {M kA : ℕ} (hkM : kA ≤ M) :
    discreteCantorSet n M (reverseCanonicalAlphabet M kA) =
      (discreteCantorSet n M (canonicalAlphabet kA)).image
        (fun x ↦ (M - kA) * (∑ j ∈ Finset.range n, M ^ j) + x) := by
  ext y
  rw [mem_discreteCantorSet_iff, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨∑ j : Fin n, (a j - (M - kA)) * M ^ (j : ℕ),
      mem_discreteCantorSet_iff.mpr ⟨fun j ↦ a j - (M - kA), fun j ↦ ?_, rfl⟩, ?_⟩
    · have hj := mem_reverseCanonicalAlphabet.mp (ha j)
      exact mem_canonicalAlphabet.mpr (by dsimp only; omega)
    · rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := (mem_reverseCanonicalAlphabet.mp (ha j)).1
      rw [← add_mul, Nat.add_sub_of_le hj]
  · rintro ⟨x, hx, rfl⟩
    rcases mem_discreteCantorSet_iff.mp hx with ⟨b, hb, rfl⟩
    refine ⟨fun j ↦ (M - kA) + b j, fun j ↦ ?_, ?_⟩
    · have hj := mem_canonicalAlphabet.mp (hb j)
      exact mem_reverseCanonicalAlphabet.mpr ⟨Nat.le_add_right _ _, by dsimp only; omega⟩
    · rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (add_mul (M - kA) (b j) (M ^ (j : ℕ))).symm

private lemma sum_range_pow_mul_inv_pow (n : ℕ) {M : ℕ} (hM : 0 < M) :
    ((∑ j ∈ Finset.range n, M ^ j : ℕ) : ℝ) * ((M : ℝ) ^ n)⁻¹ =
      ∑ j ∈ Finset.Icc 1 n, ((M : ℝ) ^ j)⁻¹ := by
  have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  induction n with
  | zero => simp
  | succ n ih =>
    have hMn : (M : ℝ) ^ n ≠ 0 := pow_ne_zero n hMne
    calc ((∑ j ∈ Finset.range (n + 1), M ^ j : ℕ) : ℝ) * ((M : ℝ) ^ (n + 1))⁻¹
        = ((M : ℝ) * ((∑ j ∈ Finset.range n, M ^ j : ℕ) : ℝ) + 1) *
            ((M : ℝ) ^ (n + 1))⁻¹ := by
          rw [Finset.sum_range_succ']; push_cast; rw [Finset.mul_sum]
          congr 1; simp [pow_succ']
      _ = ((∑ j ∈ Finset.range n, M ^ j : ℕ) : ℝ) * ((M : ℝ) ^ n)⁻¹ +
            ((M : ℝ) ^ (n + 1))⁻¹ := by
          rw [pow_succ]; field_simp [hMne, hMn]
      _ = ∑ j ∈ Finset.Icc 1 (n + 1), ((M : ℝ) ^ j)⁻¹ := by
          rw [ih, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]

/-- The continuous Cantor set for the reverse canonical alphabet is a translate of the canonical
continuous Cantor set by `R * (M - kA) * ∑ j ∈ [1, n], M^(-j)`. -/
theorem cantorSet_reverseCanonical (n : ℕ) (R : ℝ) {M kA : ℕ} (hM : 0 < M) (hkM : kA ≤ M) :
    cantorSet n R M (reverseCanonicalAlphabet M kA) =
      (fun x ↦ x + R * ((M - kA : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 n, ((M : ℝ) ^ j)⁻¹) ''
        cantorSet n R M (canonicalAlphabet kA) := by
  set shiftN : ℕ := (M - kA) * ∑ j ∈ Finset.range n, M ^ j
  set h : ℝ := R * ((M : ℝ) ^ n)⁻¹
  set c : ℝ := R * ((M - kA : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 n, ((M : ℝ) ^ j)⁻¹
  have hshift : (shiftN : ℝ) * h = c := by
    simp only [shiftN, h, c, Nat.cast_mul]
    rw [← sum_range_pow_mul_inv_pow n hM]
    ring
  rw [cantorSet_def, discreteCantorSet_reverseCanonical n hkM, cantorSet_def, Set.image_iUnion₂]
  ext r
  simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, hr⟩
    refine ⟨x, hx, r - c, ?_, by ring⟩
    simp only [Set.mem_Icc] at hr ⊢
    change ((shiftN + x : ℕ) : ℝ) * h ≤ r ∧ r ≤ (((shiftN + x : ℕ) : ℝ) + 1) * h at hr
    rw [Nat.cast_add, add_mul, hshift] at hr
    have hr2 : r ≤ c + ((x : ℝ) + 1) * h := by
      have : ((shiftN : ℝ) + (x : ℝ) + 1) * h = c + ((x : ℝ) + 1) * h := by
        rw [← hshift]; ring
      linarith [hr.2]
    exact ⟨by linarith [hr.1], by linarith [hr2]⟩
  · rintro ⟨x, hx, t, ht, rfl⟩
    refine ⟨shiftN + x, ⟨x, hx, rfl⟩, ?_⟩
    simp only [Set.mem_Icc] at ht ⊢
    change ((shiftN + x : ℕ) : ℝ) * h ≤ t + c ∧ t + c ≤ (((shiftN + x : ℕ) : ℝ) + 1) * h
    rw [Nat.cast_add]
    have h1 : ((shiftN : ℝ) + (x : ℝ)) * h = c + (x : ℝ) * h := by rw [add_mul, hshift]
    have h2 : ((shiftN : ℝ) + (x : ℝ) + 1) * h = c + ((x : ℝ) + 1) * h := by
      rw [← hshift]; ring
    exact ⟨by linarith [ht.1, h1], by linarith [ht.2, h2]⟩

/-- The squared inner radius `R_inner^2 = R^2 * (M - kA) * ∑ j ∈ [1, n], M^(-j)` of the reverse
canonical Cantor set. -/
noncomputable def innerRadiusSq (n : ℕ) (R : ℝ) (M kA : ℕ) : ℝ :=
  R ^ 2 * ((M - kA : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 n, ((M : ℝ) ^ j)⁻¹

theorem innerRadiusSq_def :
    innerRadiusSq = fun (n : ℕ) (R : ℝ) (M kA : ℕ) ↦
      R ^ 2 * ((M - kA : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 n, ((M : ℝ) ^ j)⁻¹ := by rfl

@[simp]
theorem innerRadiusSq_apply (n : ℕ) (R : ℝ) (M kA : ℕ) :
    innerRadiusSq n R M kA =
      R ^ 2 * ((M - kA : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 n, ((M : ℝ) ^ j)⁻¹ := by rfl

private lemma innerRadiusSq_nonneg (n : ℕ) (R : ℝ) (M kA : ℕ) :
    0 ≤ innerRadiusSq n R M kA := by
  rw [innerRadiusSq_apply]
  exact mul_nonneg (mul_nonneg (sq_nonneg R) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg M) j))

/-- The `k`-th eigenvalue for the reverse canonical alphabet equals the integral of
`gammaDensity k` over the canonical Cantor set shifted by `π * innerRadiusSq n R M kA`. -/
theorem cantorEigenvalue_reverseCanonical (n : ℕ) (R : ℝ) {M kA : ℕ} (hM : 0 < M)
    (hkM : kA ≤ M) (k : ℕ) :
    cantorEigenvalue n R M (reverseCanonicalAlphabet M kA) k =
      ∫ r in (fun x ↦ x + Real.pi * innerRadiusSq n R M kA) ''
          cantorSet n (Real.pi * R ^ 2) M (canonicalAlphabet kA),
        gammaDensity k r := by
  rw [cantorEigenvalue_eq_setIntegral, cantorSet_reverseCanonical n (Real.pi * R ^ 2) hM hkM]
  have hfn : (fun x ↦ x + Real.pi * R ^ 2 * ((M - kA : ℕ) : ℝ) *
        ∑ j ∈ Finset.Icc 1 n, ((M : ℝ) ^ j)⁻¹) =
      (fun x ↦ x + Real.pi * innerRadiusSq n R M kA) := by
    ext x; rw [innerRadiusSq_apply]; ring
  rw [hfn]

/-- For `r ≥ k + 1`, the `(k + 1)`-st Gamma density dominates the `k`-th Gamma density. -/
theorem gammaDensity_le_succ_of_le (k : ℕ) {r : ℝ} (hr : (k + 1 : ℝ) ≤ r) :
    gammaDensity k r ≤ gammaDensity (k + 1) r := by
  have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hr0 : 0 ≤ r := le_trans hk1.le hr
  have hrel : gammaDensity (k + 1) r = (r / (k + 1 : ℝ)) * gammaDensity k r := by
    simp only [gammaDensity_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ]
    field_simp [hk1.ne', (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
  rw [hrel]
  exact le_mul_of_one_le_left (gammaDensity_nonneg k hr0) ((one_le_div hk1).mpr hr)

private lemma cantorEigenvalue_reverseCanonical_le_succ (n : ℕ) (R : ℝ) {M kA : ℕ} (hM : 0 < M)
    (hkM : kA ≤ M) {k : ℕ} (hk : (k + 1 : ℝ) ≤ Real.pi * innerRadiusSq n R M kA) :
    cantorEigenvalue n R M (reverseCanonicalAlphabet M kA) k ≤
      cantorEigenvalue n R M (reverseCanonicalAlphabet M kA) (k + 1) := by
  set c : ℝ := Real.pi * innerRadiusSq n R M kA
  set S : Set ℝ := (fun x ↦ x + c) '' cantorSet n (Real.pi * R ^ 2) M (canonicalAlphabet kA)
  have hSmeas : MeasurableSet S :=
    (MeasurableEquiv.addRight c).measurableSet_image.mpr (measurableSet_cantorSet _ _ _ _)
  have hSsub : S ⊆ Set.Icc c (c + Real.pi * R ^ 2) := by
    rintro _ ⟨x, hx, rfl⟩
    have hIcc := cantorSet_subset_Icc n (by positivity) (canonicalAlphabet_subset_range hkM) hx
    exact ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩
  rw [cantorEigenvalue_reverseCanonical n R hM hkM k,
    cantorEigenvalue_reverseCanonical n R hM hkM (k + 1)]
  refine setIntegral_mono_on
    ((continuous_gammaDensity k).integrableOn_Icc.mono_set hSsub)
    ((continuous_gammaDensity (k + 1)).integrableOn_Icc.mono_set hSsub)
    hSmeas fun r hr ↦ gammaDensity_le_succ_of_le k (le_trans hk (hSsub hr).1)

/-- Eigenvalues of the reverse canonical operator increase up to `⌊π * innerRadiusSq⌋₊`. -/
theorem cantorEigenvalue_reverseCanonical_le_floor (n : ℕ) (R : ℝ) {M kA : ℕ} (hM : 0 < M)
    (hkM : kA ≤ M) {k : ℕ} (hk : k ≤ Nat.floor (Real.pi * innerRadiusSq n R M kA)) :
    cantorEigenvalue n R M (reverseCanonicalAlphabet M kA) k ≤
      cantorEigenvalue n R M (reverseCanonicalAlphabet M kA)
        (Nat.floor (Real.pi * innerRadiusSq n R M kA)) := by
  have hc_nn : 0 ≤ Real.pi * innerRadiusSq n R M kA :=
    mul_nonneg Real.pi_pos.le (innerRadiusSq_nonneg n R M kA)
  have hmono : ∀ m : ℕ, m ≤ Nat.floor (Real.pi * innerRadiusSq n R M kA) → k ≤ m →
      cantorEigenvalue n R M (reverseCanonicalAlphabet M kA) k ≤
        cantorEigenvalue n R M (reverseCanonicalAlphabet M kA) m := by
    intro m hm hkm
    induction hkm with
    | refl => exact le_rfl
    | @step j _ ih =>
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ Real.pi * innerRadiusSq n R M kA :=
        (Nat.le_floor_iff hc_nn).mp hm
      have hcast : (j + 1 : ℝ) ≤ Real.pi * innerRadiusSq n R M kA := by exact_mod_cast hj1
      exact (ih (Nat.le_of_succ_le hm)).trans
        (cantorEigenvalue_reverseCanonical_le_succ n R hM hkM hcast)
  exact hmono _ le_rfl hk

/-- Universal factor-2 upper bound on every eigenvalue of `daubechiesCantorOp n R M A` in terms
of the canonical Cantor set shifted by `k`. -/
theorem eigenvalue_universal_bound (n : ℕ) (R : ℝ) {M : ℕ} (hM : 0 < M)
    {A : Finset ℕ} (hA : A ⊆ Finset.range M) (k : ℕ) :
    cantorEigenvalue n R M A k ≤
      2 * ∫ r in (fun x ↦ x + (k : ℝ)) ''
            cantorSet n (Real.pi * R ^ 2) M (canonicalAlphabet A.card),
          gammaDensity k r := by
  rw [cantorEigenvalue_eq_setIntegral]
  set L : ℝ := Real.pi * R ^ 2
  set C : Set ℝ := cantorSet n L M A
  have hL : 0 ≤ L := by positivity
  have hCsub : C ⊆ Set.Icc 0 L := cantorSet_subset_Icc n hL hA
  have hCmeas : MeasurableSet C := measurableSet_cantorSet n L M A
  have hint : IntegrableOn (gammaDensity k) C volume :=
    (continuous_gammaDensity k).integrableOn_Icc.mono_set hCsub
  have hsplit : C = (C ∩ Set.Ico 0 (k : ℝ)) ∪ (C ∩ Set.Ici (k : ℝ)) := by
    ext r
    exact ⟨fun hr ↦ (lt_or_ge r (k : ℝ)).elim
      (fun hlt ↦ Or.inl ⟨hr, (hCsub hr).1, hlt⟩) (fun hge ↦ Or.inr ⟨hr, hge⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hsum : ∫ r in C, gammaDensity k r =
      (∫ r in C ∩ Set.Ico 0 (k : ℝ), gammaDensity k r) +
        (∫ r in C ∩ Set.Ici (k : ℝ), gammaDensity k r) := by
    conv_lhs => rw [hsplit]
    exact setIntegral_union
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2.2, Set.mem_Ici.mp h2.2])
      (hCmeas.inter measurableSet_Ici)
      (hint.mono_set Set.inter_subset_left) (hint.mono_set Set.inter_subset_left)
  have hIco : ∫ r in C ∩ Set.Ico 0 (k : ℝ), gammaDensity k r ≤
      ∫ r in C ∩ Set.Icc 0 (k : ℝ), gammaDensity k r :=
    setIntegral_mono_set (hint.mono_set Set.inter_subset_left)
      (ae_restrict_of_forall_mem (hCmeas.inter measurableSet_Icc)
        fun _ hr ↦ gammaDensity_nonneg k hr.2.1)
      (Set.inter_subset_inter_right C Set.Ico_subset_Icc_self).eventuallySubset
  have h1 := setIntegral_cantorSet_inter_Icc_le_shift n hL hM hA k
  have h2 := setIntegral_cantorSet_inter_Ici_le_shift n hL hM hA k
  linarith

/-- The operator norm of the reverse canonical localization operator is attained at an eigenvalue
index `k ≥ ⌊π * innerRadiusSq n R M kA⌋₊`. -/
theorem exists_ge_floor_innerRadius_eq_opNorm_reverseCanonical (n : ℕ) (R : ℝ) {M kA : ℕ}
    (hM : 0 < M) (hkM : kA ≤ M) :
    ∃ k : ℕ, Nat.floor (Real.pi * innerRadiusSq n R M kA) ≤ k ∧
      ‖daubechiesCantorOp n R M (reverseCanonicalAlphabet M kA)‖ =
        cantorEigenvalue n R M (reverseCanonicalAlphabet M kA) k := by
  obtain ⟨k, hk⟩ := exists_eq_opNorm_daubechiesCantorOp n R M (reverseCanonicalAlphabet M kA)
  set k₀ : ℕ := Nat.floor (Real.pi * innerRadiusSq n R M kA)
  rcases le_total k₀ k with hge | hle
  · exact ⟨k, hge, hk⟩
  · refine ⟨k₀, le_rfl, le_antisymm ?_ (cantorEigenvalue_le_opNorm n R M _ k₀)⟩
    rw [hk]
    exact cantorEigenvalue_reverseCanonical_le_floor n R hM hkM hle

/-! ### 2. Limiting Relative Areas and Comparison Caveats -/

private lemma intervalIntegral_exp_neg_mul {β : ℝ} (hβ : β ≠ 0) (a b : ℝ) :
    ∫ u in a..b, Real.exp (-β * u) = (Real.exp (-β * a) - Real.exp (-β * b)) / β := by
  have hd : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-β * x) / β) (Real.exp (-β * u)) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -β * x) (-β) u := by
      simpa using (hasDerivAt_id u).const_mul (-β)
    have h2 : HasDerivAt (fun x : ℝ ↦ -Real.exp (-β * x) / β)
        (-(Real.exp (-β * u) * (-β)) / β) u := (h1.exp.neg).div_const β
    convert h2 using 1
    field_simp [hβ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]
  ring

private lemma tendsto_integral_exp_one_plus_div_pow {a L : ℝ} (ha : 1 ≤ a) (hL : 0 ≤ L) :
    Filter.Tendsto
      (fun k : ℕ ↦ ∫ u in (0 : ℝ)..L, Real.exp (-u) * (1 + u / (a * (k : ℝ))) ^ k)
      Filter.atTop
      (𝓝 (∫ u in (0 : ℝ)..L, Real.exp (-(1 - a⁻¹) * u))) := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  simp_rw [intervalIntegral.integral_of_le hL]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro k
    have hc : Continuous (fun u : ℝ ↦ Real.exp (-u) * (1 + u / (a * (k : ℝ))) ^ k) :=
      (Real.continuous_exp.comp continuous_neg).mul
        ((continuous_const.add (continuous_id.div_const _)).pow k)
    exact hc.aestronglyMeasurable
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · intro k
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
    have hu0 : 0 ≤ u := hu.1.le
    have hbase_nn : 0 ≤ 1 + u / (a * (k : ℝ)) := by positivity
    have hprod_nn : 0 ≤ Real.exp (-u) * (1 + u / (a * (k : ℝ))) ^ k :=
      mul_nonneg (Real.exp_pos _).le (pow_nonneg hbase_nn k)
    rw [Real.norm_eq_abs, abs_of_nonneg hprod_nn]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [pow_zero, mul_one, Real.exp_le_one_iff]
      linarith
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hpow : (1 + u / (a * (k : ℝ))) ^ k ≤ Real.exp (u / a) := by
        calc (1 + u / (a * (k : ℝ))) ^ k
            ≤ (Real.exp (u / (a * (k : ℝ)))) ^ k :=
              pow_le_pow_left₀ hbase_nn (by linarith [Real.add_one_le_exp (u / (a * (k : ℝ)))]) k
          _ = Real.exp ((k : ℝ) * (u / (a * (k : ℝ)))) := (Real.exp_nat_mul _ k).symm
          _ = Real.exp (u / a) := by congr 1; field_simp [ha_pos.ne', hk_pos.ne']
      calc Real.exp (-u) * (1 + u / (a * (k : ℝ))) ^ k
          ≤ Real.exp (-u) * Real.exp (u / a) :=
            mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
        _ = Real.exp (-u + u / a) := (Real.exp_add _ _).symm
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by
            have hdiv : u / a ≤ u := div_le_self hu0 ha
            linarith)
        _ = 1 := Real.exp_zero
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u _ ↦ ?_)
    have ht : Filter.Tendsto (fun k : ℕ ↦ (1 + (u / a) / (k : ℝ)) ^ k)
        Filter.atTop (𝓝 (Real.exp (u / a))) :=
      Real.tendsto_one_add_div_pow_exp (u / a)
    have hmul := ht.const_mul (Real.exp (-u))
    have hlim : Real.exp (-u) * Real.exp (u / a) = Real.exp (-(1 - a⁻¹) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hlim] at hmul
    refine hmul.congr fun k ↦ ?_
    congr 2; rw [div_div]

private lemma relativeArea_canonical_eq_scaled_ratio {M kA : ℕ} {T a : ℝ} (ha : 0 < a)
    {k : ℕ} (hk : 0 < k) :
    relativeArea k M (canonicalAlphabet kA) (a * (k : ℝ)) T =
      (∫ u in (0 : ℝ)..((kA : ℝ) * T / (M : ℝ)),
          Real.exp (-u) * (1 + u / (a * (k : ℝ))) ^ k) /
        (∫ u in (0 : ℝ)..T, Real.exp (-u) * (1 + u / (a * (k : ℝ))) ^ k) := by
  have hak : 0 < a * (k : ℝ) := mul_pos ha (Nat.cast_pos.mpr hk)
  set c : ℝ := (a * (k : ℝ)) ^ k / (k.factorial : ℝ) * Real.exp (-(a * (k : ℝ)))
  have hc : 0 < c := by positivity
  have hshift : ∀ L : ℝ, ∫ r in (a * (k : ℝ))..(a * (k : ℝ) + L), gammaDensity k r =
      c * ∫ u in (0 : ℝ)..L, Real.exp (-u) * (1 + u / (a * (k : ℝ))) ^ k := fun L ↦ by
    rw [← intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_add_left (f := gammaDensity k) (a * (k : ℝ))
      (a := 0) (b := L)
    simp only [add_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [gammaDensity_apply, c]
    have hbase : a * (k : ℝ) + u = (a * (k : ℝ)) * (1 + u / (a * (k : ℝ))) := by
      field_simp [hak.ne']
    rw [show -(a * (k : ℝ) + u) = -(a * (k : ℝ)) + -u by ring, Real.exp_add, hbase, mul_pow]
    ring
  rw [relativeArea_canonical_eq, hshift ((kA : ℝ) * T / (M : ℝ)), hshift T,
    mul_div_mul_left _ _ hc.ne']

/-- Limiting relative area as `k → ∞` for the canonical alphabet starting at `s = a * k` with
`a > 1`. -/
theorem lemma_limit_relative_area_gt_one {M kA : ℕ} (hM : 0 < M)
    {T a : ℝ} (hT : 0 < T) (ha : 1 < a) :
    Filter.Tendsto
      (fun k : ℕ ↦ relativeArea k M (canonicalAlphabet kA) (a * (k : ℝ)) T)
      Filter.atTop
      (𝓝 ((1 - Real.exp (-((kA : ℝ) / (M : ℝ)) * T * (1 - a⁻¹))) /
        (1 - Real.exp (-T * (1 - a⁻¹))))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set t : ℝ := (kA : ℝ) * T / (M : ℝ)
  set β : ℝ := 1 - a⁻¹
  have hβ : 0 < β := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hT.le) hMpos.le
  have hnum := tendsto_integral_exp_one_plus_div_pow ha.le ht0
  have hden := tendsto_integral_exp_one_plus_div_pow ha.le hT.le
  have hnum_val : ∫ u in (0 : ℝ)..t, Real.exp (-β * u) = (1 - Real.exp (-β * t)) / β := by
    rw [intervalIntegral_exp_neg_mul hβ.ne', mul_zero, Real.exp_zero]
  have hden_val : ∫ u in (0 : ℝ)..T, Real.exp (-β * u) = (1 - Real.exp (-β * T)) / β := by
    rw [intervalIntegral_exp_neg_mul hβ.ne', mul_zero, Real.exp_zero]
  rw [hnum_val] at hnum
  rw [hden_val] at hden
  have hden_pos : 0 < (1 - Real.exp (-β * T)) / β :=
    div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))) hβ
  have hdiv := hnum.div hden hden_pos.ne'
  have hlim_eq : ((1 - Real.exp (-β * t)) / β) / ((1 - Real.exp (-β * T)) / β) =
      (1 - Real.exp (-((kA : ℝ) / (M : ℝ)) * T * (1 - a⁻¹))) /
        (1 - Real.exp (-T * (1 - a⁻¹))) := by
    rw [div_div_div_cancel_right₀ hβ.ne']
    congr 2 <;> simp only [β, t] <;> ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact (relativeArea_canonical_eq_scaled_ratio (lt_trans zero_lt_one ha) hk).symm

/-- Limiting relative area as `k → ∞` for the canonical alphabet starting at `s = k`. -/
theorem lemma_limit_relative_area_one {M kA : ℕ} (hM : 0 < M)
    {T : ℝ} (hT : 0 < T) :
    Filter.Tendsto
      (fun k : ℕ ↦ relativeArea k M (canonicalAlphabet kA) (k : ℝ) T)
      Filter.atTop
      (𝓝 ((kA : ℝ) / (M : ℝ))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set t : ℝ := (kA : ℝ) * T / (M : ℝ)
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hT.le) hMpos.le
  have hnum := tendsto_integral_exp_one_plus_div_pow (a := 1) le_rfl ht0
  have hden := tendsto_integral_exp_one_plus_div_pow (a := 1) le_rfl hT.le
  simp only [inv_one, sub_self, neg_zero, zero_mul, Real.exp_zero,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hnum hden
  have hdiv := hnum.div hden hT.ne'
  have hlim_eq : t / T = (kA : ℝ) / (M : ℝ) := by
    simp only [t]; field_simp [hT.ne', hMpos.ne']
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  change (∫ u in (0 : ℝ)..t, Real.exp (-u) * (1 + u / (1 * (k : ℝ))) ^ k) /
      (∫ u in (0 : ℝ)..T, Real.exp (-u) * (1 + u / (1 * (k : ℝ))) ^ k) =
    relativeArea k M (canonicalAlphabet kA) (k : ℝ) T
  simpa only [one_mul] using (relativeArea_canonical_eq_scaled_ratio zero_lt_one hk).symm

/-- Identification of the limiting relative area with the `k = 0` canonical relative area at
length `(1 - a⁻¹) * T`. -/
theorem remark_limit_relative_area_eq_zero (M kA : ℕ) (T a : ℝ) :
    (1 - Real.exp (-((kA : ℝ) / (M : ℝ)) * T * (1 - a⁻¹))) /
        (1 - Real.exp (-T * (1 - a⁻¹))) =
      relativeAreaCanonicalZero ((kA : ℝ) / (M : ℝ)) ((1 - a⁻¹) * T) := by
  rw [relativeAreaCanonicalZero_apply]
  congr 2 <;> ring

private lemma intervalIntegral_gammaDensity_pos_aux (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < ∫ r in a..b, gammaDensity k r :=
  intervalIntegral.integral_pos hab (continuous_gammaDensity k).continuousOn
    (fun _ hr ↦ gammaDensity_nonneg k (le_trans ha hr.1.le))
    ⟨b, ⟨hab.le, le_rfl⟩, gammaDensity_pos k (lt_of_le_of_lt ha hab)⟩

private lemma intervalIntegral_exp_neg_mul_pos (β : ℝ) {a b : ℝ} (hab : a < b) :
    0 < ∫ r in a..b, Real.exp (-β * r) :=
  intervalIntegral.integral_pos hab
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    (fun _ _ ↦ (Real.exp_pos _).le)
    ⟨b, ⟨hab.le, le_rfl⟩, Real.exp_pos _⟩

private lemma hasDerivAt_pow_mul_exp_neg (k : ℕ) (c u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ k * Real.exp (-c * x))
      (((k : ℝ) * u ^ (k - 1) - c * u ^ k) * Real.exp (-c * u)) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ k) ((k : ℝ) * u ^ (k - 1)) u := hasDerivAt_pow k u
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x)) (Real.exp (-c * u) * (-c)) u :=
    (by simpa using (hasDerivAt_id u).const_mul (-c) : HasDerivAt (fun x : ℝ ↦ -c * x) (-c) u).exp
  convert h1.mul h2 using 1
  ring

private lemma cross_mul_gammaDensity_exp_sub (k : ℕ) (s t T β : ℝ) :
    (∫ x in s..(s + t), Real.exp (-β * x)) * (∫ y in s..(s + T), gammaDensity k y) -
        (∫ x in s..(s + t), gammaDensity k x) * (∫ y in s..(s + T), Real.exp (-β * y)) =
      ∫ x in s..(s + t), ∫ y in (s + t)..(s + T),
        (Real.exp (-β * (x + y)) / (k.factorial : ℝ)) *
          (y ^ k * Real.exp (-(1 - β) * y) - x ^ k * Real.exp (-(1 - β) * x)) := by
  have hcontE : Continuous (fun x : ℝ ↦ Real.exp (-β * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hsplitF : ∫ r in s..(s + T), gammaDensity k r =
      (∫ x in s..(s + t), gammaDensity k x) + (∫ y in (s + t)..(s + T), gammaDensity k y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_gammaDensity k).intervalIntegrable _ _)
      ((continuous_gammaDensity k).intervalIntegrable _ _)).symm
  have hsplitE : ∫ r in s..(s + T), Real.exp (-β * r) =
      (∫ x in s..(s + t), Real.exp (-β * x)) + (∫ y in (s + t)..(s + T), Real.exp (-β * y)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcontE.intervalIntegrable _ _) (hcontE.intervalIntegrable _ _)).symm
  rw [hsplitF, hsplitE]
  set I₂F := ∫ y in (s + t)..(s + T), gammaDensity k y
  set I₂E := ∫ y in (s + t)..(s + T), Real.exp (-β * y)
  have hfac : ∀ x y : ℝ,
      Real.exp (-β * x) * gammaDensity k y - gammaDensity k x * Real.exp (-β * y) =
        (Real.exp (-β * (x + y)) / (k.factorial : ℝ)) *
          (y ^ k * Real.exp (-(1 - β) * y) - x ^ k * Real.exp (-(1 - β) * x)) := fun x y ↦ by
    simp only [gammaDensity_apply]
    have h1 : Real.exp (-β * (x + y)) * Real.exp (-(1 - β) * y) =
        Real.exp (-β * x) * Real.exp (-y) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-β * (x + y)) * Real.exp (-(1 - β) * x) =
        Real.exp (-x) * Real.exp (-β * y) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-β * x) * (y ^ k / (k.factorial : ℝ) * Real.exp (-y)) -
          x ^ k / (k.factorial : ℝ) * Real.exp (-x) * Real.exp (-β * y)
        = (y ^ k * (Real.exp (-β * x) * Real.exp (-y)) -
            x ^ k * (Real.exp (-x) * Real.exp (-β * y))) / (k.factorial : ℝ) := by ring
      _ = (y ^ k * (Real.exp (-β * (x + y)) * Real.exp (-(1 - β) * y)) -
            x ^ k * (Real.exp (-β * (x + y)) * Real.exp (-(1 - β) * x))) /
              (k.factorial : ℝ) := by rw [h1, h2]
      _ = (Real.exp (-β * (x + y)) / (k.factorial : ℝ)) *
            (y ^ k * Real.exp (-(1 - β) * y) - x ^ k * Real.exp (-(1 - β) * x)) := by ring
  have hinner : ∀ x : ℝ,
      ∫ y in (s + t)..(s + T),
        (Real.exp (-β * (x + y)) / (k.factorial : ℝ)) *
          (y ^ k * Real.exp (-(1 - β) * y) - x ^ k * Real.exp (-(1 - β) * x)) =
        Real.exp (-β * x) * I₂F - gammaDensity k x * I₂E := fun x ↦ by
    simp_rw [← hfac]
    rw [intervalIntegral.integral_sub
        (((continuous_gammaDensity k).const_mul _).intervalIntegrable _ _)
        ((hcontE.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub
      ((hcontE.mul_const _).intervalIntegrable _ _)
      (((continuous_gammaDensity k).mul_const _).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  ring

private lemma relativeArea_canonical_compare_exp (k : ℕ) {M kA : ℕ} (hM : 0 < M) (hkM : kA ≤ M)
    {s T β : ℝ} (hs : 0 ≤ s) (hT : 0 < T) :
    let t := (kA : ℝ) * T / (M : ℝ)
    (∀ x y : ℝ, s ≤ x → x ≤ s + t → s + t ≤ y → y ≤ s + T →
      x ^ k * Real.exp (-(1 - β) * x) ≤ y ^ k * Real.exp (-(1 - β) * y)) →
    relativeArea k M (canonicalAlphabet kA) s T ≤
      (∫ x in s..(s + t), Real.exp (-β * x)) / (∫ y in s..(s + T), Real.exp (-β * y)) := by
  intro t hmono
  have ht0 : 0 ≤ t := by positivity
  have htT : t ≤ T := (div_le_iff₀ (Nat.cast_pos.mpr hM)).mpr
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkM) hT.le).trans_eq (mul_comm _ _))
  rw [relativeArea_canonical_eq]
  change (∫ r in s..(s + t), gammaDensity k r) / (∫ r in s..(s + T), gammaDensity k r) ≤ _
  rw [div_le_div_iff₀ (intervalIntegral_gammaDensity_pos_aux k hs (by linarith))
    (intervalIntegral_exp_neg_mul_pos β (by linarith))]
  have hnn : 0 ≤ (∫ x in s..(s + t), Real.exp (-β * x)) * (∫ y in s..(s + T), gammaDensity k y) -
      (∫ x in s..(s + t), gammaDensity k x) * (∫ y in s..(s + T), Real.exp (-β * y)) := by
    rw [cross_mul_gammaDensity_exp_sub]
    refine intervalIntegral.integral_nonneg (by linarith) fun x hx ↦
      intervalIntegral.integral_nonneg (by linarith) fun y hy ↦
        mul_nonneg (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
          (sub_nonneg.mpr (hmono x y hx.1 hx.2 hy.1 hy.2))
  linarith

private lemma relativeArea_canonical_compare_exp_ge (k : ℕ) {M kA : ℕ} (hM : 0 < M) (hkM : kA ≤ M)
    {s T β : ℝ} (hs : 0 ≤ s) (hT : 0 < T) :
    let t := (kA : ℝ) * T / (M : ℝ)
    (∀ x y : ℝ, s ≤ x → x ≤ s + t → s + t ≤ y → y ≤ s + T →
      y ^ k * Real.exp (-(1 - β) * y) ≤ x ^ k * Real.exp (-(1 - β) * x)) →
    (∫ x in s..(s + t), Real.exp (-β * x)) / (∫ y in s..(s + T), Real.exp (-β * y)) ≤
      relativeArea k M (canonicalAlphabet kA) s T := by
  intro t hanti
  have ht0 : 0 ≤ t := by positivity
  have htT : t ≤ T := (div_le_iff₀ (Nat.cast_pos.mpr hM)).mpr
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkM) hT.le).trans_eq (mul_comm _ _))
  rw [relativeArea_canonical_eq]
  change _ ≤ (∫ r in s..(s + t), gammaDensity k r) / (∫ r in s..(s + T), gammaDensity k r)
  rw [div_le_div_iff₀ (intervalIntegral_exp_neg_mul_pos β (by linarith))
    (intervalIntegral_gammaDensity_pos_aux k hs (by linarith))]
  have hnn : 0 ≤ -((∫ x in s..(s + t), Real.exp (-β * x)) *
      (∫ y in s..(s + T), gammaDensity k y) -
      (∫ x in s..(s + t), gammaDensity k x) * (∫ y in s..(s + T), Real.exp (-β * y))) := by
    rw [cross_mul_gammaDensity_exp_sub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg (by linarith) fun x hx ↦ ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg (by linarith) fun y hy ↦
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
        (sub_nonpos.mpr (hanti x y hx.1 hx.2 hy.1 hy.2)))
  linarith

private lemma exp_ratio_eq_relativeAreaCanonicalZero {M kA : ℕ} {s T β : ℝ} (hβ : β ≠ 0) :
    (∫ x in s..(s + (kA : ℝ) * T / (M : ℝ)), Real.exp (-β * x)) /
        (∫ y in s..(s + T), Real.exp (-β * y)) =
      relativeAreaCanonicalZero ((kA : ℝ) / (M : ℝ)) (β * T) := by
  rw [intervalIntegral_exp_neg_mul hβ, intervalIntegral_exp_neg_mul hβ,
    div_div_div_cancel_right₀ hβ, relativeAreaCanonicalZero_apply]
  have h1 : Real.exp (-β * s) - Real.exp (-β * (s + (kA : ℝ) * T / (M : ℝ))) =
      Real.exp (-β * s) * (1 - Real.exp (-((kA : ℝ) / (M : ℝ)) * (β * T))) := by
    rw [show -β * (s + (kA : ℝ) * T / (M : ℝ)) =
        -β * s + -((kA : ℝ) / (M : ℝ)) * (β * T) by ring, Real.exp_add]; ring
  have h2 : Real.exp (-β * s) - Real.exp (-β * (s + T)) =
      Real.exp (-β * s) * (1 - Real.exp (-(β * T))) := by
    rw [show -β * (s + T) = -β * s + -(β * T) by ring, Real.exp_add]; ring
  rw [h1, h2, mul_div_mul_left _ _ (Real.exp_ne_zero _)]

private lemma antitoneOn_pow_mul_exp_neg_Ici (k : ℕ) {c : ℝ} (hc : 0 < c) :
    AntitoneOn (fun u : ℝ ↦ u ^ k * Real.exp (-c * u)) (Set.Ici ((k : ℝ) / c)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
  · exact ((continuous_pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  · exact ((differentiable_pow k).mul
      (Real.differentiable_exp.comp (differentiable_const (-c) |>.mul differentiable_id))
      ).differentiableOn
  · intro u hu
    rw [interior_Ici] at hu
    rw [(hasDerivAt_pow_mul_exp_neg k c u).deriv]
    have hu_nn : 0 ≤ u := le_trans (div_nonneg (Nat.cast_nonneg k) hc.le) hu.le
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one, zero_sub]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.exp_pos _).le
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hfac : ((m + 1 : ℕ) : ℝ) * u ^ (m + 1 - 1) - c * u ^ (m + 1) =
          u ^ m * (((m + 1 : ℕ) : ℝ) - c * u) := by
        simp only [Nat.add_sub_cancel, pow_succ]; ring
      rw [hfac]
      have hcu : ((m + 1 : ℕ) : ℝ) ≤ c * u := (div_le_iff₀' hc).mp hu.le
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hu_nn m) (by linarith)) (Real.exp_pos _).le

private lemma monotoneOn_pow_mul_exp_neg_Icc (k : ℕ) {c : ℝ} (hc : 0 < c) :
    MonotoneOn (fun u : ℝ ↦ u ^ k * Real.exp (-c * u)) (Set.Icc 0 ((k : ℝ) / c)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
  · exact ((continuous_pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  · exact ((differentiable_pow k).mul
      (Real.differentiable_exp.comp (differentiable_const (-c) |>.mul differentiable_id))
      ).differentiableOn
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_pow_mul_exp_neg k c u).deriv]
    have hu_nn : 0 ≤ u := hu.1.le
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.cast_zero, zero_div] at hu
      linarith [hu.1, hu.2]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hfac : ((m + 1 : ℕ) : ℝ) * u ^ (m + 1 - 1) - c * u ^ (m + 1) =
          u ^ m * (((m + 1 : ℕ) : ℝ) - c * u) := by
        simp only [Nat.add_sub_cancel, pow_succ]; ring
      rw [hfac]
      have hcu : c * u ≤ ((m + 1 : ℕ) : ℝ) := (le_div_iff₀' hc).mp hu.2.le
      exact mul_nonneg (mul_nonneg (pow_nonneg hu_nn m) (by linarith)) (Real.exp_pos _).le

/-- For `a > 1`, the limiting relative area at `a * k` is a lower bound for
`relativeArea k M (canonicalAlphabet kA) (a * k) T` for every `k : ℕ`. -/
theorem lemma_limit_area_caveat_A_gt_one {M kA : ℕ} (hM : 0 < M) (hkM : kA ≤ M)
    {T a : ℝ} (hT : 0 < T) (ha : 1 < a) (k : ℕ) :
    relativeAreaCanonicalZero ((kA : ℝ) / (M : ℝ)) ((1 - a⁻¹) * T) ≤
      relativeArea k M (canonicalAlphabet kA) (a * (k : ℝ)) T := by
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  set β : ℝ := 1 - a⁻¹
  have hβ : 0 < β := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have h1β : 1 - β = a⁻¹ := by simp only [β]; ring
  rw [← exp_ratio_eq_relativeAreaCanonicalZero (M := M) (kA := kA) (s := a * (k : ℝ)) hβ.ne']
  refine relativeArea_canonical_compare_exp_ge k hM hkM (by positivity) hT ?_
  intro x y hx1 hx2 hy1 hy2
  rw [h1β]
  have hdiv : (k : ℝ) / a⁻¹ = a * (k : ℝ) := by rw [div_inv_eq_mul, mul_comm]
  have hanti := antitoneOn_pow_mul_exp_neg_Ici k (inv_pos.mpr ha_pos)
  rw [hdiv] at hanti
  exact hanti (Set.mem_Ici.mpr hx1) (Set.mem_Ici.mpr (hx1.trans (hx2.trans hy1)))
    (hx2.trans hy1)

/-- For `a = 1`, the limiting ratio `kA / M` is a lower bound for
`relativeArea k M (canonicalAlphabet kA) k T` for every `k : ℕ`. -/
theorem lemma_limit_area_caveat_A_one {M kA : ℕ} (hM : 0 < M) (hkM : kA ≤ M)
    {T : ℝ} (hT : 0 < T) (k : ℕ) :
    (kA : ℝ) / (M : ℝ) ≤ relativeArea k M (canonicalAlphabet kA) (k : ℝ) T := by
  have hrat : (∫ x in (k : ℝ)..((k : ℝ) + (kA : ℝ) * T / (M : ℝ)), Real.exp (-(0 : ℝ) * x)) /
      (∫ y in (k : ℝ)..((k : ℝ) + T), Real.exp (-(0 : ℝ) * y)) = (kA : ℝ) / (M : ℝ) := by
    simp only [neg_zero, zero_mul, Real.exp_zero, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, add_sub_cancel_left]
    field_simp [hT.ne', (Nat.cast_pos.mpr hM).ne']
  rw [← hrat]
  refine relativeArea_canonical_compare_exp_ge k hM hkM (Nat.cast_nonneg k) hT ?_
  intro x y hx1 hx2 hy1 hy2
  rw [sub_zero]
  have hanti := antitoneOn_pow_mul_exp_neg_Ici k zero_lt_one
  rw [div_one] at hanti
  exact hanti (Set.mem_Ici.mpr hx1) (Set.mem_Ici.mpr (hx1.trans (hx2.trans hy1)))
    (hx2.trans hy1)

/-- Upper bound on `relativeArea k M (canonicalAlphabet kA) s T` by the limiting relative area
at `(1 + ε) * k` whenever `k ≤ s` and `s + T ≤ (1 + ε) * k`. -/
theorem lemma_limit_area_caveat_B {M kA : ℕ} (hM : 0 < M) (hkM : kA ≤ M)
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (k : ℕ) {s : ℝ}
    (hks : (k : ℝ) ≤ s) (hsT : s + T ≤ (1 + ε) * (k : ℝ)) :
    relativeArea k M (canonicalAlphabet kA) s T ≤
      relativeAreaCanonicalZero ((kA : ℝ) / (M : ℝ)) ((ε / (1 + ε)) * T) := by
  have h1ε : 0 < 1 + ε := by linarith
  set β : ℝ := ε / (1 + ε)
  have hβ : 0 < β := div_pos hε h1ε
  have h1β : 1 - β = (1 + ε)⁻¹ := by
    simp only [β]; field_simp [h1ε.ne']; ring
  rw [← exp_ratio_eq_relativeAreaCanonicalZero (M := M) (kA := kA) (s := s) hβ.ne']
  refine relativeArea_canonical_compare_exp k hM hkM (le_trans (Nat.cast_nonneg k) hks) hT ?_
  intro x y hx1 hx2 hy1 hy2
  rw [h1β]
  have hdiv : (k : ℝ) / (1 + ε)⁻¹ = (1 + ε) * (k : ℝ) := by rw [div_inv_eq_mul, mul_comm]
  have hmono := monotoneOn_pow_mul_exp_neg_Icc k (inv_pos.mpr h1ε)
  rw [hdiv] at hmono
  have hx0 : 0 ≤ x := le_trans (le_trans (Nat.cast_nonneg k) hks) hx1
  have hy0 : 0 ≤ y := le_trans hx0 (hx2.trans hy1)
  have hx_le : x ≤ (1 + ε) * (k : ℝ) := le_trans (hx2.trans (hy1.trans hy2)) hsT
  have hy_le : y ≤ (1 + ε) * (k : ℝ) := le_trans hy2 hsT
  exact hmono ⟨hx0, hx_le⟩ ⟨hy0, hy_le⟩ (hx2.trans hy1)

/-- Multiplicative-shift upper bound on `relativeArea k M (canonicalAlphabet kA) (a * k) T`
when `1 ≤ a` and `a * k + T ≤ (1 + ε) * k`. -/
theorem lemma_limit_area_caveat_B_mul {M kA : ℕ} (hM : 0 < M) (hkM : kA ≤ M)
    {T ε a : ℝ} (hT : 0 < T) (hε : 0 < ε) (ha : 1 ≤ a) (k : ℕ)
    (haT : a * (k : ℝ) + T ≤ (1 + ε) * (k : ℝ)) :
    relativeArea k M (canonicalAlphabet kA) (a * (k : ℝ)) T ≤
      relativeAreaCanonicalZero ((kA : ℝ) / (M : ℝ)) ((ε / (1 + ε)) * T) :=
  lemma_limit_area_caveat_B hM hkM hT hε k
    (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) haT

/-- Half-width specialization of the relative-area upper bound for `T ≤ ε * k / 2` and
`a ∈ [1, 1 + ε / 2]`. -/
theorem lemma_limit_area_caveat_B_half {M kA : ℕ} (hM : 0 < M) (hkM : kA ≤ M)
    {T ε a : ℝ} (hT : 0 < T) (hε : 0 < ε) (k : ℕ)
    (hTk : T ≤ ε * (k : ℝ) / 2) (ha : a ∈ Set.Icc (1 : ℝ) (1 + ε / 2)) :
    relativeArea k M (canonicalAlphabet kA) (a * (k : ℝ)) T ≤
      relativeAreaCanonicalZero ((kA : ℝ) / (M : ℝ)) ((ε / (1 + ε)) * T) :=
  lemma_limit_area_caveat_B_mul hM hkM hT hε ha.1 k
    (by nlinarith [ha.2, Nat.cast_nonneg (α := ℝ) k])

/-- Common upper bound on `relativeArea k M (canonicalAlphabet kA) (a * k) T` when `a ∈ [1, L]`
and `T ≤ L * k` with `L > 1`. -/
theorem example_common_relative_area_upper_bound {M kA : ℕ} (hM : 0 < M) (hkM : kA ≤ M)
    {L a T : ℝ} (hL : 1 < L) (ha1 : 1 ≤ a) (haL : a ≤ L) (hT : 0 < T)
    {k : ℕ} (hTk : T ≤ L * (k : ℝ)) :
    relativeArea k M (canonicalAlphabet kA) (a * (k : ℝ)) T ≤
      relativeAreaCanonicalZero ((kA : ℝ) / (M : ℝ)) ((1 - (2 * L)⁻¹) * T) := by
  have hε : 0 < 2 * L - 1 := by linarith
  have hrat : (2 * L - 1) / (1 + (2 * L - 1)) = 1 - (2 * L)⁻¹ := by
    have h2L : (2 * L : ℝ) ≠ 0 := by linarith
    field_simp [h2L]; ring
  rw [← hrat]
  exact lemma_limit_area_caveat_B_mul hM hkM hT hε ha1 k
    (by nlinarith [Nat.cast_nonneg (α := ℝ) k])

/-! ### 3. Significant and Insignificant Integral Estimates -/

private lemma discreteCantorSet_add (n₀ m M : ℕ) (A : Finset ℕ) :
    discreteCantorSet (n₀ + m) M A =
      (discreteCantorSet n₀ M A).biUnion fun x ↦
        (discreteCantorSet m M A).image fun y ↦ M ^ m * x + y := by
  induction m with
  | zero => simp [discreteCantorSet_zero]
  | succ m ih =>
    rw [← Nat.add_assoc, discreteCantorSet_succ_fine, ih, discreteCantorSet_succ_fine]
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, a, ha, rfl⟩
      refine ⟨x, hx, M * y + a, ⟨y, hy, a, ha, rfl⟩, ?_⟩
      rw [pow_succ']; ring
    · rintro ⟨x, hx, w, ⟨y, hy, a, ha, rfl⟩, rfl⟩
      refine ⟨M ^ m * x + y, ⟨x, hx, y, hy, rfl⟩, a, ha, ?_⟩
      rw [pow_succ']; ring

private lemma cantorSet_add (n₀ m : ℕ) (L : ℝ) {M : ℕ} (hM : 0 < M) (A : Finset ℕ) :
    cantorSet (n₀ + m) L M A =
      ⋃ x ∈ discreteCantorSet n₀ M A,
        (fun t ↦ t + (x : ℝ) * (L / (M : ℝ) ^ n₀)) ''
          cantorSet m (L / (M : ℝ) ^ n₀) M A := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [cantorSet_def, discreteCantorSet_add]
  ext r
  simp only [Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_image, Set.mem_image,
    cantorSet_def, exists_prop]
  have hscale : ∀ (x y : ℕ),
      ((M ^ m * x + y : ℕ) : ℝ) * (L * ((M : ℝ) ^ (n₀ + m))⁻¹) =
        (y : ℝ) * (L / (M : ℝ) ^ n₀ * ((M : ℝ) ^ m)⁻¹) + (x : ℝ) * (L / (M : ℝ) ^ n₀) := by
    intro x y
    push_cast
    rw [pow_add]
    field_simp [(pow_pos hMpos n₀).ne', (pow_pos hMpos m).ne']
    ring
  have hscale1 : ∀ (x y : ℕ),
      (((M ^ m * x + y : ℕ) : ℝ) + 1) * (L * ((M : ℝ) ^ (n₀ + m))⁻¹) =
        ((y : ℝ) + 1) * (L / (M : ℝ) ^ n₀ * ((M : ℝ) ^ m)⁻¹) + (x : ℝ) * (L / (M : ℝ) ^ n₀) := by
    intro x y
    push_cast
    rw [pow_add]
    field_simp [(pow_pos hMpos n₀).ne', (pow_pos hMpos m).ne']
    ring
  constructor
  · rintro ⟨z, ⟨x, hx, y, hy, rfl⟩, hr⟩
    refine ⟨x, hx, r - (x : ℝ) * (L / (M : ℝ) ^ n₀), ⟨y, hy, ?_⟩, by ring⟩
    simp only [Set.mem_Icc] at hr ⊢
    rw [hscale, hscale1] at hr
    constructor <;> linarith [hr.1, hr.2]
  · rintro ⟨x, hx, t, ⟨y, hy, ht⟩, rfl⟩
    refine ⟨M ^ m * x + y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
    simp only [Set.mem_Icc] at ht ⊢
    rw [hscale, hscale1]
    constructor <;> linarith [ht.1, ht.2]

private lemma zero_mem_discreteCantorSet (n M : ℕ) {kA : ℕ} (hkA : 0 < kA) :
    0 ∈ discreteCantorSet n M (canonicalAlphabet kA) :=
  mem_discreteCantorSet_iff.mpr
    ⟨fun _ ↦ 0, fun _ ↦ mem_canonicalAlphabet.mpr hkA, by simp⟩

private lemma setIntegral_image_add_right_aux (S : Set ℝ) (s : ℝ) (f : ℝ → ℝ) :
    ∫ r in (fun x ↦ x + s) '' S, f r = ∫ x in S, f (x + s) := by
  have hmp : Measure.map (MeasurableEquiv.addRight s) volume = volume :=
    (measurePreserving_add_right volume s).map_eq
  conv_lhs => rw [← hmp]
  rw [setIntegral_map_equiv (MeasurableEquiv.addRight s) f,
    show ⇑(MeasurableEquiv.addRight s) ⁻¹' ((fun x ↦ x + s) '' S) = S from
      Set.preimage_image_eq S (add_left_injective s)]
  rfl

private lemma setIntegral_shift_cantorSet_eq_sum (m : ℕ) {L : ℝ} (hL : 0 ≤ L) (M : ℕ)
    (A : Finset ℕ) (s : ℝ) (k : ℕ) :
    ∫ r in (fun x ↦ x + s) '' cantorSet m L M A, gammaDensity k r =
      ∑ x ∈ discreteCantorSet m M A,
        ∫ r in (s + (x : ℝ) * (L * ((M : ℝ) ^ m)⁻¹))..
          (s + ((x : ℝ) + 1) * (L * ((M : ℝ) ^ m)⁻¹)), gammaDensity k r := by
  rw [setIntegral_image_add_right_aux, setIntegral_cantorSet_eq_sum m hL M A (by
    rw [cantorSet_def]
    exact integrableOn_finset_iUnion.mpr fun _ _ ↦
      ((continuous_gammaDensity k).comp (continuous_id.add continuous_const)).integrableOn_Icc)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [intervalIntegral.integral_comp_add_right]; congr 1 <;> ring

private lemma setIntegral_shift_cantorSet_succ_le_caveat (m : ℕ) {T₀ ε : ℝ} (hT₀ : 0 < T₀)
    (hε : 0 < ε) {M kA : ℕ} (hM : 0 < M) (hkM : kA ≤ M) {k : ℕ} {s : ℝ}
    (hks : (k : ℝ) ≤ s) (hsT : s + T₀ ≤ (1 + ε) * (k : ℝ)) :
    ∫ r in (fun x ↦ x + s) '' cantorSet (m + 1) T₀ M (canonicalAlphabet kA), gammaDensity k r ≤
      relativeAreaCanonicalZero ((kA : ℝ) / (M : ℝ)) ((ε / (1 + ε)) * (T₀ / (M : ℝ) ^ m)) *
        ∫ r in (fun x ↦ x + s) '' cantorSet m T₀ M (canonicalAlphabet kA), gammaDensity k r := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set hm : ℝ := T₀ / (M : ℝ) ^ m
  have hhm : 0 < hm := div_pos hT₀ (pow_pos hMpos m)
  have hstep : T₀ * ((M : ℝ) ^ (m + 1))⁻¹ = hm / (M : ℝ) := by
    simp only [hm, pow_succ]; field_simp [hMpos.ne', (pow_pos hMpos m).ne']
  rw [setIntegral_shift_cantorSet_eq_sum (m + 1) hT₀.le M (canonicalAlphabet kA) s k,
    setIntegral_shift_cantorSet_eq_sum m hT₀.le M (canonicalAlphabet kA) s k, Finset.mul_sum]
  have hsum_succ :
      ∑ z ∈ discreteCantorSet (m + 1) M (canonicalAlphabet kA),
        ∫ r in (s + (z : ℝ) * (T₀ * ((M : ℝ) ^ (m + 1))⁻¹))..
          (s + ((z : ℝ) + 1) * (T₀ * ((M : ℝ) ^ (m + 1))⁻¹)), gammaDensity k r =
      ∑ x ∈ discreteCantorSet m M (canonicalAlphabet kA),
        ∑ a ∈ canonicalAlphabet kA,
          ∫ r in (s + ((M * x + a : ℕ) : ℝ) * (T₀ * ((M : ℝ) ^ (m + 1))⁻¹))..
            (s + (((M * x + a : ℕ) : ℝ) + 1) * (T₀ * ((M : ℝ) ^ (m + 1))⁻¹)),
            gammaDensity k r := by
    simpa only [indexedDiscreteCantorSet_const] using
      sum_indexedDiscreteCantorSet_succ m (M := fun _ ↦ M) (A := fun _ ↦ canonicalAlphabet kA)
        (canonicalAlphabet_subset_range hkM)
        (fun z ↦ ∫ r in (s + (z : ℝ) * (T₀ * ((M : ℝ) ^ (m + 1))⁻¹))..
          (s + ((z : ℝ) + 1) * (T₀ * ((M : ℝ) ^ (m + 1))⁻¹)), gammaDensity k r)
  rw [hsum_succ]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hxlt : x < M ^ m := lt_pow_of_mem_discreteCantorSet (canonicalAlphabet_subset_range hkM) hx
  have hx1_le : ((x : ℝ) + 1) * hm ≤ T₀ := by
    have hnat : (x : ℝ) + 1 ≤ (M : ℝ) ^ m := by exact_mod_cast Nat.succ_le_of_lt hxlt
    calc ((x : ℝ) + 1) * hm ≤ (M : ℝ) ^ m * (T₀ / (M : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_right hnat hhm.le
      _ = T₀ := mul_div_cancel₀ T₀ (pow_pos hMpos m).ne'
  set sx : ℝ := s + (x : ℝ) * hm
  have hsx_ge : (k : ℝ) ≤ sx := le_trans hks (by linarith [mul_nonneg (Nat.cast_nonneg x) hhm.le])
  have hsx_le : sx + hm ≤ (1 + ε) * (k : ℝ) := by
    have : sx + hm = s + ((x : ℝ) + 1) * hm := by simp only [sx]; ring
    linarith
  have hrel :
      ∑ a ∈ canonicalAlphabet kA,
        ∫ r in (s + ((M * x + a : ℕ) : ℝ) * (T₀ * ((M : ℝ) ^ (m + 1))⁻¹))..
          (s + (((M * x + a : ℕ) : ℝ) + 1) * (T₀ * ((M : ℝ) ^ (m + 1))⁻¹)),
          gammaDensity k r =
      relativeArea k M (canonicalAlphabet kA) sx hm *
        ∫ r in sx..(sx + hm), gammaDensity k r := by
    rw [relativeArea_apply,
      div_mul_cancel₀ _ (intervalIntegral_gammaDensity_pos_aux k
        (le_trans (Nat.cast_nonneg k) hsx_ge) (by linarith)).ne']
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hstep]
    congr 1 <;> (simp only [sx]; push_cast; field_simp [hMpos.ne']; ring)
  rw [hrel]
  have hI_eq : ∫ r in (s + (x : ℝ) * (T₀ * ((M : ℝ) ^ m)⁻¹))..
      (s + ((x : ℝ) + 1) * (T₀ * ((M : ℝ) ^ m)⁻¹)), gammaDensity k r =
      ∫ r in sx..(sx + hm), gammaDensity k r := by
    simp only [sx, hm, div_eq_mul_inv]; congr 1; ring
  rw [hI_eq]
  exact mul_le_mul_of_nonneg_right
    (lemma_limit_area_caveat_B hM hkM hhm hε k hsx_ge hsx_le)
    (intervalIntegral.integral_nonneg (by linarith) fun _ hr ↦
      gammaDensity_nonneg k (le_trans (le_trans (Nat.cast_nonneg k) hsx_ge) hr.1))

private lemma setIntegral_shift_cantorSet_le_prod_caveat (m : ℕ) {T₀ ε : ℝ} (hT₀ : 0 < T₀)
    (hε : 0 < ε) {M kA : ℕ} (hM : 0 < M) (hkM : kA ≤ M) {k : ℕ} {s : ℝ}
    (hks : (k : ℝ) ≤ s) (hsT : s + T₀ ≤ (1 + ε) * (k : ℝ)) :
    ∫ r in (fun x ↦ x + s) '' cantorSet m T₀ M (canonicalAlphabet kA), gammaDensity k r ≤
      (∫ r in Set.Icc s (s + T₀), gammaDensity k r) *
        ∏ j ∈ Finset.range m,
          relativeAreaCanonicalZero ((kA : ℝ) / (M : ℝ))
            ((ε / (1 + ε)) * (T₀ / (M : ℝ) ^ j)) := by
  induction m with
  | zero =>
    have hIcc : (fun x : ℝ ↦ x + s) '' Set.Icc 0 T₀ = Set.Icc s (s + T₀) := by
      ext r
      exact ⟨by rintro ⟨_, ⟨_, _⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
        fun ⟨_, _⟩ ↦ ⟨r - s, ⟨by linarith, by linarith⟩, by ring⟩⟩
    simp [cantorSet_zero, hIcc]
  | succ m ih =>
    have hstep := setIntegral_shift_cantorSet_succ_le_caveat m hT₀ hε hM hkM hks hsT
    have hnn : 0 ≤ relativeAreaCanonicalZero ((kA : ℝ) / (M : ℝ))
        ((ε / (1 + ε)) * (T₀ / (M : ℝ) ^ m)) :=
      relativeAreaCanonicalZero_nonneg (by positivity)
        (mul_pos (div_pos hε (by linarith)) (div_pos hT₀ (pow_pos (Nat.cast_pos.mpr hM) m)))
    refine hstep.trans ((mul_le_mul_of_nonneg_left ih hnn).trans_eq ?_)
    rw [Finset.prod_range_succ]; ring

private lemma setIntegral_finset_biUnion_le {ι : Type*} (S : Finset ι) (F : ι → Set ℝ)
    {f : ℝ → ℝ} (hmeas : ∀ i ∈ S, MeasurableSet (F i))
    (hint : ∀ i ∈ S, IntegrableOn f (F i) volume)
    (hnn : ∀ i ∈ S, ∀ x ∈ F i, 0 ≤ f x) :
    ∫ x in ⋃ i ∈ S, F i, f x ≤ ∑ i ∈ S, ∫ x in F i, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    have hUmeas : MeasurableSet (⋃ i ∈ s, F i) :=
      Finset.measurableSet_biUnion s fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)
    have hUint : IntegrableOn f (⋃ i ∈ s, F i) volume :=
      integrableOn_finset_iUnion.mpr fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
    have hfa := hint a (Finset.mem_insert_self a s)
    have hdecomp : F a ∪ (⋃ i ∈ s, F i) = (F a \ (⋃ i ∈ s, F i)) ∪ (⋃ i ∈ s, F i) :=
      (Set.sdiff_union_self).symm
    rw [hdecomp, setIntegral_union Set.disjoint_sdiff_left hUmeas
      (hfa.mono_set Set.sdiff_subset) hUint]
    have hdiff : ∫ x in F a \ (⋃ i ∈ s, F i), f x ≤ ∫ x in F a, f x :=
      setIntegral_mono_set hfa
        (ae_restrict_of_forall_mem (hmeas a (Finset.mem_insert_self a s))
          (hnn a (Finset.mem_insert_self a s)))
        Set.sdiff_subset.eventuallySubset
    have hih := ih
      (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hnn i (Finset.mem_insert_of_mem hi))
    linarith

private lemma sum_setIntegral_Icc_shift_le_one (S : Finset ℕ) {k : ℕ} {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∑ x ∈ S, ∫ r in Set.Icc ((k : ℝ) + (x : ℝ) * T₀) ((k : ℝ) + (x : ℝ) * T₀ + T₀),
        gammaDensity k r ≤ 1 := by
  have hIoc : ∀ x ∈ S,
      ∫ r in Set.Icc ((k : ℝ) + (x : ℝ) * T₀) ((k : ℝ) + (x : ℝ) * T₀ + T₀), gammaDensity k r =
      ∫ r in Set.Ioc ((k : ℝ) + (x : ℝ) * T₀) ((k : ℝ) + (x : ℝ) * T₀ + T₀), gammaDensity k r :=
    fun _ _ ↦ integral_Icc_eq_integral_Ioc
  rw [Finset.sum_congr rfl hIoc]
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ)
      (fun x ↦ Set.Ioc ((k : ℝ) + (x : ℝ) * T₀) ((k : ℝ) + (x : ℝ) * T₀ + T₀)) := by
    intro x _ y _ hxy
    refine Set.disjoint_left.mpr fun r hrx hry ↦ ?_
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have h1 : (x : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith [hrx.2, hry.1]
    · have h1 : (y : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      nlinarith [hrx.1, hry.2]
  rw [← MeasureTheory.integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ioc) hdisj
    (fun _ _ ↦ (continuous_gammaDensity k).integrableOn_Ioc)]
  refine setIntegral_gammaDensity_le_one k ?_
  rintro r hr
  simp only [Set.mem_iUnion, Set.mem_Ioc] at hr
  rcases hr with ⟨x, _, h1, _⟩
  exact Set.mem_Ici.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) x])

private lemma tendsto_pi_mul_sq {R : ℕ → ℝ} (hR : Filter.Tendsto R Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ Real.pi * (R n) ^ 2) Filter.atTop Filter.atTop := by
  have hsq : Filter.Tendsto (fun n ↦ (R n) ^ 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [Filter.tendsto_atTop.mp hR (max b 1)] with n hn
    have h1 : 1 ≤ R n := le_trans (le_max_right b 1) hn
    have hb : b ≤ R n := le_trans (le_max_left b 1) hn
    nlinarith
  exact hsq.const_mul_atTop Real.pi_pos

/-- For `R(n) → ∞` and any `γ, ε, δ > 0`, for all sufficiently large `n` and all
`k ≥ γ * π * R(n)^2`, the shifted canonical Cantor integral splits into a significant part
bounded by `2 * λ_0(√ε * R(n))` and an insignificant tail bounded by `δ * λ_0(R(n))`. -/
theorem proposition_significant_and_insignificant_integral_estimate
    {M kA : ℕ} (hM : 1 < M) (hkA : 0 < kA) (hkM : kA ≤ M)
    {R : ℕ → ℝ} (hR : Filter.Tendsto R Filter.atTop Filter.atTop)
    {γ ε δ : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ k : ℕ, γ * (Real.pi * (R n) ^ 2) ≤ (k : ℝ) →
      (∫ r in ((fun x ↦ x + (k : ℝ)) ''
            cantorSet n (Real.pi * (R n) ^ 2) M (canonicalAlphabet kA)) ∩
            Set.Icc (k : ℝ) ((1 + ε / 2) * (k : ℝ)),
          gammaDensity k r ≤
        2 * cantorEigenvalue n (Real.sqrt ε * R n) M (canonicalAlphabet kA) 0) ∧
      (∫ r in ((fun x ↦ x + (k : ℝ)) ''
            cantorSet n (Real.pi * (R n) ^ 2) M (canonicalAlphabet kA)) ∩
            Set.Ici ((1 + ε / 2) * (k : ℝ)),
          gammaDensity k r ≤
        δ * cantorEigenvalue n (R n) M (canonicalAlphabet kA) 0) := by
  have hMpos : 0 < M := lt_trans zero_lt_one hM
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMrpos : (0 : ℝ) < (M : ℝ) := lt_trans zero_lt_one hM1
  have h1ε : 0 < 1 + ε := by linarith
  -- Choose `n₀` so that `M^(-n₀) ≤ γ * ε / 2`.
  have ht_pow : Filter.Tendsto (fun n : ℕ ↦ (M : ℝ) ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hM1
  obtain ⟨n₀, hn₀⟩ := (Filter.tendsto_atTop.mp ht_pow ((γ * ε / 2)⁻¹)).exists
  have hMn₀_le : ((M : ℝ) ^ n₀)⁻¹ ≤ γ * ε / 2 :=
    (inv_le_comm₀ (show 0 < γ * ε / 2 by positivity) (pow_pos hMrpos n₀)).mp hn₀
  have hL_tend : Filter.Tendsto (fun n ↦ Real.pi * (R n) ^ 2) Filter.atTop Filter.atTop :=
    tendsto_pi_mul_sq hR
  -- Choose `n₁` for part (A): `R n > 0` and `(ε / (1 + ε)) * π R(n)^2 / M^n₀ ≥ log 2`.
  have hcoeffA : 0 < (ε / (1 + ε)) / (M : ℝ) ^ n₀ :=
    div_pos (div_pos hε h1ε) (pow_pos hMrpos n₀)
  have hA_ev : ∀ᶠ n in Filter.atTop,
      0 < R n ∧ Real.log 2 ≤ (ε / (1 + ε)) * (Real.pi * (R n) ^ 2) / (M : ℝ) ^ n₀ := by
    filter_upwards [Filter.tendsto_atTop.mp hR 1,
      Filter.tendsto_atTop.mp hL_tend (Real.log 2 / ((ε / (1 + ε)) / (M : ℝ) ^ n₀))] with n h1 h2
    refine ⟨by linarith, ?_⟩
    have hmul := (div_le_iff₀ hcoeffA).mp h2
    linarith [show Real.pi * (R n) ^ 2 * ((ε / (1 + ε)) / (M : ℝ) ^ n₀) =
        (ε / (1 + ε)) * (Real.pi * (R n) ^ 2) / (M : ℝ) ^ n₀ by ring]
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp hA_ev
  -- Choose `K` and `n₂` for part (B).
  obtain ⟨K, _, hK⟩ := lemma_insignificant_integral_Ici (half_pos hε) (half_pos hδ)
  have hB_ev : ∀ᶠ n in Filter.atTop,
      (K : ℝ) ≤ γ * (Real.pi * (R n) ^ 2) ∧ Real.log 2 ≤ Real.pi * (R n) ^ 2 := by
    filter_upwards [Filter.tendsto_atTop.mp hL_tend ((K : ℝ) / γ),
      Filter.tendsto_atTop.mp hL_tend (Real.log 2)] with n h1 h2
    exact ⟨by linarith [(div_le_iff₀ hγ).mp h1], h2⟩
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp hB_ev
  refine ⟨max (max n₀ n₁) (max n₂ 1),
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right n₂ 1) (le_max_right _ _)),
    fun n hn k hk ↦ ?_⟩
  have hn_n₀ : n₀ ≤ n := le_trans (le_max_left n₀ n₁) (le_trans (le_max_left _ _) hn)
  have hn_n₁ : n₁ ≤ n := le_trans (le_max_right n₀ n₁) (le_trans (le_max_left _ _) hn)
  have hn_n₂ : n₂ ≤ n := le_trans (le_max_left n₂ 1) (le_trans (le_max_right _ _) hn)
  set L : ℝ := Real.pi * (R n) ^ 2
  have hRn_pos : 0 < R n := (hn₁ n hn_n₁).1
  have hL_pos : 0 < L := mul_pos Real.pi_pos (sq_pos_of_pos hRn_pos)
  constructor
  · -- Part (A): significant integral estimate.
    set m : ℕ := n - n₀
    have hnm : n₀ + m = n := Nat.add_sub_of_le hn_n₀
    set T₀ : ℝ := L / (M : ℝ) ^ n₀
    have hT₀_pos : 0 < T₀ := div_pos hL_pos (pow_pos hMrpos n₀)
    have hT₀_le : T₀ ≤ (ε / 2) * (k : ℝ) := by
      calc T₀ = L * ((M : ℝ) ^ n₀)⁻¹ := div_eq_mul_inv _ _
        _ ≤ L * (γ * ε / 2) := mul_le_mul_of_nonneg_left hMn₀_le hL_pos.le
        _ = (ε / 2) * (γ * L) := by ring
        _ ≤ (ε / 2) * (k : ℝ) := mul_le_mul_of_nonneg_left hk (half_pos hε).le
    classical
    set S : Finset ℕ := (discreteCantorSet n₀ M (canonicalAlphabet kA)).filter
      (fun x : ℕ ↦ (k : ℝ) + (x : ℝ) * T₀ ≤ (1 + ε / 2) * (k : ℝ))
    let F : ℕ → Set ℝ := fun x ↦
      (fun t ↦ t + ((k : ℝ) + (x : ℝ) * T₀)) '' cantorSet m T₀ M (canonicalAlphabet kA)
    have hsub : ((fun x ↦ x + (k : ℝ)) '' cantorSet n L M (canonicalAlphabet kA)) ∩
        Set.Icc (k : ℝ) ((1 + ε / 2) * (k : ℝ)) ⊆ ⋃ x ∈ S, F x := by
      rintro r ⟨⟨u, hu, rfl⟩, _, hru⟩
      rw [← hnm, cantorSet_add n₀ m L hMpos] at hu
      simp only [Set.mem_iUnion, Set.mem_image] at hu
      rcases hu with ⟨x, hx, t, ht, rfl⟩
      have ht0 : 0 ≤ t :=
        (cantorSet_subset_Icc m hT₀_pos.le (canonicalAlphabet_subset_range hkM) ht).1
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, by linarith⟩
      exact Set.mem_biUnion hxS ⟨t, ht, by ring⟩
    have hFmeas : ∀ x ∈ S, MeasurableSet (F x) := fun x _ ↦
      (MeasurableEquiv.addRight _).measurableSet_image.mpr (measurableSet_cantorSet _ _ _ _)
    have hFsub : ∀ x ∈ S, F x ⊆ Set.Icc ((k : ℝ) + (x : ℝ) * T₀)
        ((k : ℝ) + (x : ℝ) * T₀ + T₀) := fun x _ ↦ by
      rintro _ ⟨t, ht, rfl⟩
      have hIcc := cantorSet_subset_Icc m hT₀_pos.le (canonicalAlphabet_subset_range hkM) ht
      exact ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩
    have hFint : ∀ x ∈ S, IntegrableOn (gammaDensity k) (F x) volume := fun x hx ↦
      (continuous_gammaDensity k).integrableOn_Icc.mono_set (hFsub x hx)
    have hFnn : ∀ x ∈ S, ∀ r ∈ F x, 0 ≤ gammaDensity k r := fun x hx r hr ↦
      gammaDensity_nonneg k (by
        have h1 := (hFsub x hx hr).1
        linarith [Nat.cast_nonneg (α := ℝ) k, mul_nonneg (Nat.cast_nonneg x) hT₀_pos.le])
    set P : ℝ := ∏ j ∈ Finset.range m,
      relativeAreaCanonicalZero ((kA : ℝ) / (M : ℝ)) ((ε / (1 + ε)) * (T₀ / (M : ℝ) ^ j))
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun j _ ↦
      relativeAreaCanonicalZero_nonneg (by positivity)
        (mul_pos (div_pos hε h1ε) (div_pos hT₀_pos (pow_pos hMrpos j)))
    have hstep1 : ∫ r in ((fun x ↦ x + (k : ℝ)) '' cantorSet n L M (canonicalAlphabet kA)) ∩
        Set.Icc (k : ℝ) ((1 + ε / 2) * (k : ℝ)), gammaDensity k r ≤ P := by
      calc ∫ r in ((fun x ↦ x + (k : ℝ)) '' cantorSet n L M (canonicalAlphabet kA)) ∩
              Set.Icc (k : ℝ) ((1 + ε / 2) * (k : ℝ)), gammaDensity k r
          ≤ ∫ r in ⋃ x ∈ S, F x, gammaDensity k r :=
            setIntegral_mono_set (integrableOn_finset_iUnion.mpr hFint)
              (ae_restrict_of_forall_mem (Finset.measurableSet_biUnion S hFmeas) fun r hr ↦ by
                rcases Set.mem_iUnion₂.mp hr with ⟨x, hx, hrx⟩
                exact hFnn x hx r hrx)
              hsub.eventuallySubset
        _ ≤ ∑ x ∈ S, ∫ r in F x, gammaDensity k r :=
            setIntegral_finset_biUnion_le S F hFmeas hFint hFnn
        _ ≤ ∑ x ∈ S, (∫ r in Set.Icc ((k : ℝ) + (x : ℝ) * T₀) ((k : ℝ) + (x : ℝ) * T₀ + T₀),
              gammaDensity k r) * P := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hx_le : (k : ℝ) + (x : ℝ) * T₀ ≤ (1 + ε / 2) * (k : ℝ) :=
              (Finset.mem_filter.mp hx).2
            exact setIntegral_shift_cantorSet_le_prod_caveat m hT₀_pos hε hMpos hkM
              (by linarith [mul_nonneg (Nat.cast_nonneg x) hT₀_pos.le]) (by linarith)
        _ = (∑ x ∈ S, ∫ r in Set.Icc ((k : ℝ) + (x : ℝ) * T₀) ((k : ℝ) + (x : ℝ) * T₀ + T₀),
              gammaDensity k r) * P := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * P := mul_le_mul_of_nonneg_right (sum_setIntegral_Icc_shift_le_one S hT₀_pos) hP_nn
        _ = P := one_mul P
    -- Relate `P` to `cantorEigenvalue n (√ε * R n) M (canonicalAlphabet kA) 0`.
    set L' : ℝ := (ε / (1 + ε)) * L
    have hL'_pos : 0 < L' := mul_pos (div_pos hε h1ε) hL_pos
    have hL'_div_pos : 0 < L' / (M : ℝ) ^ n₀ := div_pos hL'_pos (pow_pos hMrpos n₀)
    have hlog2 : Real.log 2 ≤ L' / (M : ℝ) ^ n₀ := (hn₁ n hn_n₁).2
    have hhalf : (1 : ℝ) ≤ 2 * (1 - Real.exp (-(L' / (M : ℝ) ^ n₀))) := by
      have hexp : Real.exp (-(L' / (M : ℝ) ^ n₀)) ≤ (2 : ℝ)⁻¹ := by
        calc Real.exp (-(L' / (M : ℝ) ^ n₀)) ≤ Real.exp (-Real.log 2) :=
              Real.exp_le_exp.mpr (neg_le_neg hlog2)
          _ = (2 : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]
      linarith
    have hprod_eq : (1 - Real.exp (-(L' / (M : ℝ) ^ n₀))) * P =
        ∫ r in cantorSet m (L' / (M : ℝ) ^ n₀) M (canonicalAlphabet kA), gammaDensity 0 r := by
      have hcard := setIntegral_cantorSet_zero_eq_prod m hL'_div_pos hMpos
        (canonicalAlphabet_subset_range hkM)
      rw [card_canonicalAlphabet] at hcard
      rw [hcard]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1; simp only [L', T₀]; ring
    have hcantor_sub : cantorSet m (L' / (M : ℝ) ^ n₀) M (canonicalAlphabet kA) ⊆
        cantorSet n L' M (canonicalAlphabet kA) := by
      rw [← hnm, cantorSet_add n₀ m L' hMpos]
      refine Set.subset_iUnion₂_of_subset 0 (zero_mem_discreteCantorSet n₀ M hkA) ?_
      simp
    have hmono1 : ∫ r in cantorSet m (L' / (M : ℝ) ^ n₀) M (canonicalAlphabet kA),
          gammaDensity 0 r ≤
        ∫ r in cantorSet n L' M (canonicalAlphabet kA), gammaDensity 0 r :=
      setIntegral_mono_set
        ((continuous_gammaDensity 0).integrableOn_Icc.mono_set
          (cantorSet_subset_Icc n hL'_pos.le (canonicalAlphabet_subset_range hkM)))
        (ae_restrict_of_forall_mem (measurableSet_cantorSet _ _ _ _) fun r hr ↦
          gammaDensity_nonneg 0
            (cantorSet_subset_Icc n hL'_pos.le (canonicalAlphabet_subset_range hkM) hr).1)
        hcantor_sub.eventuallySubset
    have hL'_le : L' ≤ ε * L := by
      have hdiv_le : ε / (1 + ε) ≤ ε := div_le_self hε.le (by linarith)
      exact mul_le_mul_of_nonneg_right hdiv_le hL_pos.le
    have hmono2 : ∫ r in cantorSet n L' M (canonicalAlphabet kA), gammaDensity 0 r ≤
        ∫ r in cantorSet n (ε * L) M (canonicalAlphabet kA), gammaDensity 0 r := by
      simpa only [card_canonicalAlphabet] using
        setIntegral_cantorSet_canonical_mono_radius n hL'_pos.le hL'_le hMpos
          (canonicalAlphabet_subset_range hkM)
    have heig_eq : ∫ r in cantorSet n (ε * L) M (canonicalAlphabet kA), gammaDensity 0 r =
        cantorEigenvalue n (Real.sqrt ε * R n) M (canonicalAlphabet kA) 0 := by
      rw [cantorEigenvalue_eq_setIntegral]
      congr 2; simp only [L, mul_pow, Real.sq_sqrt hε.le]; ring
    calc ∫ r in ((fun x ↦ x + (k : ℝ)) '' cantorSet n L M (canonicalAlphabet kA)) ∩
            Set.Icc (k : ℝ) ((1 + ε / 2) * (k : ℝ)), gammaDensity k r
        ≤ P := hstep1
      _ = 1 * P := (one_mul P).symm
      _ ≤ (2 * (1 - Real.exp (-(L' / (M : ℝ) ^ n₀)))) * P :=
          mul_le_mul_of_nonneg_right hhalf hP_nn
      _ = 2 * ((1 - Real.exp (-(L' / (M : ℝ) ^ n₀))) * P) := by ring
      _ ≤ 2 * cantorEigenvalue n (Real.sqrt ε * R n) M (canonicalAlphabet kA) 0 := by
          rw [hprod_eq, ← heig_eq]
          exact mul_le_mul_of_nonneg_left (hmono1.trans hmono2) (by norm_num)
  · -- Part (B): insignificant integral estimate.
    set c : ℝ := (1 + ε / 2) * (k : ℝ)
    have hkc : (k : ℝ) ≤ c := by simp only [c]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : ∫ r in ((fun x ↦ x + (k : ℝ)) '' cantorSet n L M (canonicalAlphabet kA)) ∩
          Set.Ici c, gammaDensity k r ≤
        ∫ r in (fun x ↦ x + c) '' cantorSet n L M (canonicalAlphabet kA), gammaDensity k r := by
      simpa only [card_canonicalAlphabet] using
        setIntegral_cantorSet_shift_inter_Ici_le_shift n hL_pos.le hMpos
          (canonicalAlphabet_subset_range hkM) hkc hkc
    have h2 : ∫ r in (fun x ↦ x + c) '' cantorSet n L M (canonicalAlphabet kA), gammaDensity k r ≤
        (∫ r in Set.Icc c (c + L), gammaDensity k r) *
          ∏ j ∈ Finset.range n,
            relativeAreaCanonicalZero ((kA : ℝ) / (M : ℝ)) (L / (M : ℝ) ^ j) := by
      simpa only [indexedCantorSet_const, card_canonicalAlphabet, Finset.prod_const,
        Finset.card_range] using
        setIntegral_indexedCantorSet_shift_le_prod n hL_pos (M := fun _ ↦ M)
          (A := fun _ ↦ canonicalAlphabet kA) (fun _ _ ↦ hMpos)
          (fun _ _ ↦ canonicalAlphabet_subset_range hkM) hkc
    have hK_le : K ≤ k := by exact_mod_cast le_trans (hn₂ n hn_n₂).1 hk
    have htail : ∫ r in Set.Icc c (c + L), gammaDensity k r ≤ δ / 2 := by
      have hsub : Set.Icc c (c + L) ⊆ Set.Ici c := fun _ hr ↦ hr.1
      have hle : ∫ r in Set.Icc c (c + L), gammaDensity k r ≤
          ∫ r in Set.Ici c, gammaDensity k r :=
        setIntegral_mono_set (integrableOn_gammaDensity_Ici k c)
          (ae_restrict_of_forall_mem measurableSet_Ici fun r hr ↦
            gammaDensity_nonneg k (le_trans (le_trans (Nat.cast_nonneg k) hkc) hr))
          hsub.eventuallySubset
      exact hle.trans (hK k hK_le).le
    have hhalf : (1 / 2 : ℝ) ≤ 1 - Real.exp (-L) := by
      have hexp : Real.exp (-L) ≤ (2 : ℝ)⁻¹ := by
        calc Real.exp (-L) ≤ Real.exp (-Real.log 2) :=
              Real.exp_le_exp.mpr (neg_le_neg (hn₂ n hn_n₂).2)
          _ = (2 : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]
      linarith
    set Q : ℝ := ∏ j ∈ Finset.range n,
      relativeAreaCanonicalZero ((kA : ℝ) / (M : ℝ)) (L / (M : ℝ) ^ j)
    have hQ_nn : 0 ≤ Q := Finset.prod_nonneg fun j _ ↦
      relativeAreaCanonicalZero_nonneg (by positivity) (div_pos hL_pos (pow_pos hMrpos j))
    have hlam0 : cantorEigenvalue n (R n) M (canonicalAlphabet kA) 0 =
        (1 - Real.exp (-L)) * Q := by
      rw [cantorEigenvalue_eq_setIntegral]
      simpa only [card_canonicalAlphabet] using
        setIntegral_cantorSet_zero_eq_prod n hL_pos hMpos (canonicalAlphabet_subset_range hkM)
    calc ∫ r in ((fun x ↦ x + (k : ℝ)) '' cantorSet n L M (canonicalAlphabet kA)) ∩
            Set.Ici c, gammaDensity k r
        ≤ (∫ r in Set.Icc c (c + L), gammaDensity k r) * Q := h1.trans h2
      _ ≤ (δ / 2) * Q := mul_le_mul_of_nonneg_right htail hQ_nn
      _ ≤ (δ * (1 - Real.exp (-L))) * Q := mul_le_mul_of_nonneg_right (by nlinarith) hQ_nn
      _ = δ * cantorEigenvalue n (R n) M (canonicalAlphabet kA) 0 := by rw [hlam0]; ring

/-! ### 4. Reverse Canonical Quotient Limit and Unified Radius-Condition Theorem -/

/-- For `0 < kA < M` and `R(n) → ∞` with `π * R(n)^2 ≤ M^n`, the ratio of the reverse canonical
operator norm to the canonical operator norm tends to `0`. -/
theorem proposition_reverse_canonical_quotient_tendsto_zero {M kA : ℕ} (hM : 1 < M)
    (hkA : 0 < kA) (hkM : kA < M) {R : ℕ → ℝ} (hR : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hRle : ∀ n, Real.pi * (R n) ^ 2 ≤ (M : ℝ) ^ n) :
    Filter.Tendsto
      (fun n ↦ ‖daubechiesCantorOp n (R n) M (reverseCanonicalAlphabet M kA)‖ *
        ‖daubechiesCantorOp n (R n) M (canonicalAlphabet kA)‖⁻¹)
      Filter.atTop (𝓝 0) := by
  have hMpos : 0 < M := lt_trans zero_lt_one hM
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMrpos : (0 : ℝ) < (M : ℝ) := lt_trans zero_lt_one hM1
  have hk_rpos : (0 : ℝ) < (kA : ℝ) := Nat.cast_pos.mpr hkA
  have hk_lt_M : (kA : ℝ) < (M : ℝ) := by exact_mod_cast hkM
  set d : ℝ := Real.log (kA : ℝ) / Real.log (M : ℝ)
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos hM1
  have hd_lt1 : d < 1 := (div_lt_one hlogM).mpr (Real.log_lt_log hk_rpos hk_lt_M)
  have h1d_pos : 0 < 1 - d := sub_pos.mpr hd_lt1
  obtain ⟨B_L, B_U, hBL_pos, hBL_le_BU, hupper, hlower⟩ :=
    theorem_radius_condition_bounds hM hkA hkM.le
  have hBU_pos : 0 < B_U := lt_of_lt_of_le hBL_pos hBL_le_BU
  have hL_tend : Filter.Tendsto (fun n ↦ Real.pi * (R n) ^ 2) Filter.atTop Filter.atTop :=
    tendsto_pi_mul_sq hR
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Choose `ε ∈ (0, 1]` and `δ > 0` so that `4 * (B_U / B_L) * ε^(1 - d) + 2 * δ < η`.
  set δ : ℝ := η / 8
  have hδ_pos : 0 < δ := by positivity
  set C : ℝ := 4 * (B_U / B_L)
  have hC_pos : 0 < C := by positivity
  set ε : ℝ := min 1 ((η / (4 * C)) ^ (1 - d)⁻¹)
  have hε_pos : 0 < ε := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_pow : C * ε ^ (1 - d) ≤ η / 4 := by
    have h1 : ε ^ (1 - d) ≤ ((η / (4 * C)) ^ (1 - d)⁻¹) ^ (1 - d) :=
      Real.rpow_le_rpow hε_pos.le (min_le_right _ _) h1d_pos.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1d_pos.ne', Real.rpow_one] at h1
    calc C * ε ^ (1 - d) ≤ C * (η / (4 * C)) := mul_le_mul_of_nonneg_left h1 hC_pos.le
      _ = η / 4 := by field_simp [hC_pos.ne']
  set γ : ℝ := (2 * (M : ℝ))⁻¹
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨N₀, _, hprop⟩ := proposition_significant_and_insignificant_integral_estimate
    hM hkA hkM.le hR hγ_pos hε_pos hδ_pos
  have hev : ∀ᶠ n in Filter.atTop,
      N₀ ≤ n ∧ 1 ≤ n ∧ max 1 (2 * (M : ℝ)) ≤ Real.pi * (R n) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop N₀, Filter.eventually_ge_atTop 1,
      Filter.tendsto_atTop.mp hL_tend (max 1 (2 * (M : ℝ)))] with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hnN₀, hn1, hLbig⟩
  set L : ℝ := Real.pi * (R n) ^ 2
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLbig
  have hL2M : 2 * (M : ℝ) ≤ L := le_trans (le_max_right _ _) hLbig
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  -- Pick `k ≥ ⌊π * innerRadiusSq⌋₊` realizing the reverse canonical operator norm.
  obtain ⟨k, hk_floor, hnorm_rev⟩ :=
    exists_ge_floor_innerRadius_eq_opNorm_reverseCanonical n (R n) hMpos hkM.le
  -- Show `γ * L ≤ k`.
  have hinner_ge : (M : ℝ)⁻¹ * L ≤ Real.pi * innerRadiusSq n (R n) M kA := by
    rw [innerRadiusSq_apply]
    have hsum_ge : (M : ℝ)⁻¹ ≤ ∑ j ∈ Finset.Icc 1 n, ((M : ℝ) ^ j)⁻¹ := by
      have hmem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩
      simpa only [pow_one] using Finset.single_le_sum (f := fun j ↦ ((M : ℝ) ^ j)⁻¹)
        (fun j _ ↦ inv_nonneg.mpr (pow_nonneg hMrpos.le j)) hmem
    have hdiff_ge : (1 : ℝ) ≤ ((M - kA : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkM
    have hmul1 : (1 : ℝ) * (M : ℝ)⁻¹ ≤
        ((M - kA : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 n, ((M : ℝ) ^ j)⁻¹ :=
      mul_le_mul hdiff_ge hsum_ge (inv_nonneg.mpr hMrpos.le) (Nat.cast_nonneg _)
    calc (M : ℝ)⁻¹ * L = L * (1 * (M : ℝ)⁻¹) := by ring
      _ ≤ L * (((M - kA : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 n, ((M : ℝ) ^ j)⁻¹) :=
          mul_le_mul_of_nonneg_left hmul1 hLpos.le
      _ = Real.pi * ((R n) ^ 2 * ((M - kA : ℕ) : ℝ) *
            ∑ j ∈ Finset.Icc 1 n, ((M : ℝ) ^ j)⁻¹) := by simp only [L]; ring
  have hγL_le_k : γ * L ≤ (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ γ * L := by
      simp only [γ]; rw [inv_mul_eq_div, one_le_div (by positivity)]; exact hL2M
    have hfl : Real.pi * innerRadiusSq n (R n) M kA - 1 <
        (Nat.floor (Real.pi * innerRadiusSq n (R n) M kA) : ℝ) := Nat.sub_one_lt_floor _
    have hk_cast : (Nat.floor (Real.pi * innerRadiusSq n (R n) M kA) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hk_floor
    have hsub : γ * L = (M : ℝ)⁻¹ * L - γ * L := by
      simp only [γ]; field_simp [hMrpos.ne']; ring
    linarith
  -- Apply the universal factor-2 bound and Proposition 3.2 (A) & (B).
  have hrev_le : ‖daubechiesCantorOp n (R n) M (reverseCanonicalAlphabet M kA)‖ ≤
      4 * cantorEigenvalue n (Real.sqrt ε * R n) M (canonicalAlphabet kA) 0 +
        2 * δ * cantorEigenvalue n (R n) M (canonicalAlphabet kA) 0 := by
    have huniv := eigenvalue_universal_bound n (R n) hMpos
      (reverseCanonicalAlphabet_subset_range M kA) k
    rw [card_reverseCanonicalAlphabet hkM.le, ← hnorm_rev] at huniv
    set S : Set ℝ := (fun x ↦ x + (k : ℝ)) '' cantorSet n L M (canonicalAlphabet kA)
    have hSmeas : MeasurableSet S :=
      (MeasurableEquiv.addRight _).measurableSet_image.mpr (measurableSet_cantorSet _ _ _ _)
    have hSsub : S ⊆ Set.Icc (k : ℝ) ((k : ℝ) + L) := by
      rintro _ ⟨x, hx, rfl⟩
      have hIcc := cantorSet_subset_Icc n hLpos.le (canonicalAlphabet_subset_range hkM.le) hx
      exact ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩
    have hSint : IntegrableOn (gammaDensity k) S volume :=
      (continuous_gammaDensity k).integrableOn_Icc.mono_set hSsub
    set c : ℝ := (1 + ε / 2) * (k : ℝ)
    have hsplit : S = (S ∩ Set.Ico (k : ℝ) c) ∪ (S ∩ Set.Ici c) := by
      ext r
      exact ⟨fun hr ↦ (lt_or_ge r c).elim
        (fun hlt ↦ Or.inl ⟨hr, (hSsub hr).1, hlt⟩) (fun hge ↦ Or.inr ⟨hr, hge⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hsum : ∫ r in S, gammaDensity k r =
        (∫ r in S ∩ Set.Ico (k : ℝ) c, gammaDensity k r) +
          (∫ r in S ∩ Set.Ici c, gammaDensity k r) := by
      conv_lhs => rw [hsplit]
      exact setIntegral_union
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2.2, Set.mem_Ici.mp h2.2])
        (hSmeas.inter measurableSet_Ici)
        (hSint.mono_set Set.inter_subset_left) (hSint.mono_set Set.inter_subset_left)
    have hIco : ∫ r in S ∩ Set.Ico (k : ℝ) c, gammaDensity k r ≤
        ∫ r in S ∩ Set.Icc (k : ℝ) c, gammaDensity k r :=
      setIntegral_mono_set (hSint.mono_set Set.inter_subset_left)
        (ae_restrict_of_forall_mem (hSmeas.inter measurableSet_Icc)
          fun _ hr ↦ gammaDensity_nonneg k (le_trans (Nat.cast_nonneg k) hr.2.1))
        (Set.inter_subset_inter_right S Set.Ico_subset_Icc_self).eventuallySubset
    have ⟨hA, hB⟩ := hprop n hnN₀ k hγL_le_k
    linarith
  -- Apply Theorem 3.3 (a) and (b) to the two canonical eigenvalues.
  have hcan_eq : ‖daubechiesCantorOp n (R n) M (canonicalAlphabet kA)‖ =
      cantorEigenvalue n (R n) M (canonicalAlphabet kA) 0 :=
    opNorm_daubechiesCantorOp_canonical n (R n) hMpos hkM.le
  have hcan_lo := hlower n hL1 (hRle n)
  have hbase_pos : 0 < ((kA : ℝ) / (M : ℝ)) ^ n * L ^ (1 - d) :=
    mul_pos (pow_pos (div_pos hk_rpos hMrpos) n) (Real.rpow_pos_of_pos hLpos _)
  have hcan_pos : 0 < ‖daubechiesCantorOp n (R n) M (canonicalAlphabet kA)‖ :=
    lt_of_lt_of_le (by positivity) hcan_lo
  have hscaled_le : Real.pi * (Real.sqrt ε * R n) ^ 2 ≤ (M : ℝ) ^ n := by
    have hsq : Real.pi * (Real.sqrt ε * R n) ^ 2 = ε * L := by
      simp only [L, mul_pow, Real.sq_sqrt hε_pos.le]; ring
    rw [hsq]
    exact (mul_le_of_le_one_left hLpos.le hε_le1).trans (hRle n)
  have hscaled_hi : cantorEigenvalue n (Real.sqrt ε * R n) M (canonicalAlphabet kA) 0 ≤
      B_U * ε ^ (1 - d) * (((kA : ℝ) / (M : ℝ)) ^ n * L ^ (1 - d)) := by
    rw [← opNorm_daubechiesCantorOp_canonical n (Real.sqrt ε * R n) hMpos hkM.le]
    have hup := hupper (canonicalAlphabet kA) (canonicalAlphabet_subset_range hkM.le)
      (card_canonicalAlphabet kA) n hscaled_le
    have hsq : Real.pi * (Real.sqrt ε * R n) ^ 2 = ε * L := by
      simp only [L, mul_pow, Real.sq_sqrt hε_pos.le]; ring
    rw [hsq, Real.mul_rpow hε_pos.le hLpos.le] at hup
    linarith [show B_U * ((kA : ℝ) / (M : ℝ)) ^ n * (ε ^ (1 - d) * L ^ (1 - d)) =
        B_U * ε ^ (1 - d) * (((kA : ℝ) / (M : ℝ)) ^ n * L ^ (1 - d)) by ring]
  have hratio_scaled :
      cantorEigenvalue n (Real.sqrt ε * R n) M (canonicalAlphabet kA) 0 *
        ‖daubechiesCantorOp n (R n) M (canonicalAlphabet kA)‖⁻¹ ≤
      (B_U / B_L) * ε ^ (1 - d) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hcan_pos]
    calc cantorEigenvalue n (Real.sqrt ε * R n) M (canonicalAlphabet kA) 0
        ≤ B_U * ε ^ (1 - d) * (((kA : ℝ) / (M : ℝ)) ^ n * L ^ (1 - d)) := hscaled_hi
      _ = (B_U / B_L) * ε ^ (1 - d) * (B_L * ((kA : ℝ) / (M : ℝ)) ^ n * L ^ (1 - d)) := by
          field_simp [hBL_pos.ne']
      _ ≤ (B_U / B_L) * ε ^ (1 - d) * ‖daubechiesCantorOp n (R n) M (canonicalAlphabet kA)‖ :=
          mul_le_mul_of_nonneg_left hcan_lo (by positivity)
  have hquot_nn : 0 ≤ ‖daubechiesCantorOp n (R n) M (reverseCanonicalAlphabet M kA)‖ *
      ‖daubechiesCantorOp n (R n) M (canonicalAlphabet kA)‖⁻¹ :=
    mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hcan_pos.le)
  have hquot_le : ‖daubechiesCantorOp n (R n) M (reverseCanonicalAlphabet M kA)‖ *
      ‖daubechiesCantorOp n (R n) M (canonicalAlphabet kA)‖⁻¹ ≤
      C * ε ^ (1 - d) + 2 * δ := by
    calc ‖daubechiesCantorOp n (R n) M (reverseCanonicalAlphabet M kA)‖ *
          ‖daubechiesCantorOp n (R n) M (canonicalAlphabet kA)‖⁻¹
        ≤ (4 * cantorEigenvalue n (Real.sqrt ε * R n) M (canonicalAlphabet kA) 0 +
            2 * δ * ‖daubechiesCantorOp n (R n) M (canonicalAlphabet kA)‖) *
          ‖daubechiesCantorOp n (R n) M (canonicalAlphabet kA)‖⁻¹ := by
          rw [hcan_eq]
          exact mul_le_mul_of_nonneg_right hrev_le
            (inv_nonneg.mpr (by rw [← hcan_eq]; exact hcan_pos.le))
      _ = 4 * (cantorEigenvalue n (Real.sqrt ε * R n) M (canonicalAlphabet kA) 0 *
            ‖daubechiesCantorOp n (R n) M (canonicalAlphabet kA)‖⁻¹) + 2 * δ := by
          rw [add_mul, mul_assoc, mul_assoc, mul_inv_cancel₀ hcan_pos.ne', mul_one]
      _ ≤ 4 * ((B_U / B_L) * ε ^ (1 - d)) + 2 * δ := by linarith
      _ = C * ε ^ (1 - d) + 2 * δ := by simp only [C]; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hquot_nn]
  linarith [hε_pow, show 2 * δ = η / 4 by simp only [δ]; ring]

/-- For any base `M > 1` and alphabet size `0 < kA < M`, there exists an alphabet
`A ⊆ Finset.range M` of cardinality `kA` whose operator norm is asymptotically negligible compared
to the canonical alphabet for every `R(n) → ∞` satisfying `π * R(n)^2 ≤ M^n`. -/
theorem theorem_radius_condition_c {M kA : ℕ} (hM : 1 < M) (hkA : 0 < kA) (hkM : kA < M) :
    ∃ A : Finset ℕ, A ⊆ Finset.range M ∧ A.card = kA ∧
      ∀ (R : ℕ → ℝ), Filter.Tendsto R Filter.atTop Filter.atTop →
        (∀ n, Real.pi * (R n) ^ 2 ≤ (M : ℝ) ^ n) →
        Filter.Tendsto
          (fun n ↦ ‖daubechiesCantorOp n (R n) M A‖ *
            ‖daubechiesCantorOp n (R n) M (canonicalAlphabet kA)‖⁻¹)
          Filter.atTop (𝓝 0) :=
  ⟨reverseCanonicalAlphabet M kA, reverseCanonicalAlphabet_subset_range M kA,
    card_reverseCanonicalAlphabet hkM.le,
    fun _ hR hRle ↦ proposition_reverse_canonical_quotient_tendsto_zero hM hkA hkM hR hRle⟩

/-- Unified radius-condition asymptotics combining the uniform upper bound, the eventually-valid
canonical lower bound, and the strict-subset non-universality counterexample under `R(n) → ∞`
with `π * R(n)^2 ≤ M^n`. -/
theorem theorem_radius_condition {M kA : ℕ} (hM : 1 < M) (hkA : 0 < kA) (hkM : kA ≤ M) :
    (∃ B_L B_U : ℝ, 0 < B_L ∧ B_L ≤ B_U ∧
      ∀ (R : ℕ → ℝ), Filter.Tendsto R Filter.atTop Filter.atTop →
        (∀ n, Real.pi * (R n) ^ 2 ≤ (M : ℝ) ^ n) →
        (∀ (A : Finset ℕ), A ⊆ Finset.range M → A.card = kA → ∀ n : ℕ,
          ‖daubechiesCantorOp n (R n) M A‖ ≤
            B_U * ((kA : ℝ) / (M : ℝ)) ^ n *
              (Real.pi * (R n) ^ 2) ^ (1 - Real.log (kA : ℝ) / Real.log (M : ℝ))) ∧
        (∀ᶠ n in Filter.atTop,
          B_L * ((kA : ℝ) / (M : ℝ)) ^ n *
            (Real.pi * (R n) ^ 2) ^ (1 - Real.log (kA : ℝ) / Real.log (M : ℝ)) ≤
            ‖daubechiesCantorOp n (R n) M (canonicalAlphabet kA)‖)) ∧
    (kA < M → ∃ A : Finset ℕ, A ⊆ Finset.range M ∧ A.card = kA ∧
      ∀ (R : ℕ → ℝ), Filter.Tendsto R Filter.atTop Filter.atTop →
        (∀ n, Real.pi * (R n) ^ 2 ≤ (M : ℝ) ^ n) →
        Filter.Tendsto
          (fun n ↦ ‖daubechiesCantorOp n (R n) M A‖ *
            ‖daubechiesCantorOp n (R n) M (canonicalAlphabet kA)‖⁻¹)
          Filter.atTop (𝓝 0)) :=
  ⟨theorem_radius_condition_ab_eventually hM hkA hkM,
    fun hlt ↦ theorem_radius_condition_c hM hkA hlt⟩

end

end Papers.arxiv_2104_10976

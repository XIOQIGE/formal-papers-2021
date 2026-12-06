module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Pethő, "Common values of a class of
   linear recurrence", arXiv:2111.11081, https://arxiv.org/abs/2111.11081. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2111_11081/README.md.
-/

public import Papers.arxiv_2111_11081.TwoSidedCubicBackward
public import Papers.arxiv_2111_11081.TwoSidedCubicDefs

import PaperLib.Algebra.LinearRecurrence.BinetOperator

/-!
# Self-Equalities in Two-Sided Third-Order Linear Recurrences (Corollary 1.5)

This module completes the formalization of Section 5 (`Proof of Corllary \ref{c:Bravo}`) of
Attila Pethő, *"Common values of a class of linear recurrences"*, `arXiv:2111.11081`, generalizing
the Tribonacci multiplicity theorem of Bravo, Gómez, Luca, Togbé, and Kafle:

1. `finite_fwdCubic_selfEqualities` (Case 1, $n, m \ge 0$ when $\alpha > 1$):
   Eventual strict monotonicity of $|f_n|$ from the dominant real root asymptotic.
2. `finite_mixedCubic_selfEqualities` (Case 3, $n \cdot m < 0$ when $\alpha > 1$):
   Direct reduction via sign-alternation to Theorem 1.3(ii) (`characteristicPolys_family_two`)
   and Corollary 1.2 (`finite_common_values_of_pethoCharacteristicPairHyp`).
3. `finite_twoSidedCubic_selfEqualities` (Corollary 1.5, ``):
   Finiteness of $\{(n, m) \in \mathbb{Z}^2 : n \neq m,\; f_n = f_m\}$ whenever
   $-27 - 18ab + a^2b^2 - 4a^3 + 4b^3 < 0$, $a + b \neq 0$, and $(f_0, f_1, f_2) \neq (0, 0, 0)$,
   using the reflection symmetry $(a, b, k) \leftrightarrow (-b, -a, -k)$ to reduce $\alpha < 1$
   to $\alpha > 1$.
4. `infinite_twoSidedCubic_selfEqualities_of_add_eq_zero`:
   Sharpness counterexample $a = b = 0, (f_0, f_1, f_2) = (1, 0, 0)$ showing why $a + b \neq 0$ is
   necessary.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Polynomial Topology

namespace Papers.arxiv_2111_11081

/-! ### 1. Forward Branch Self-Equalities (Case 1) -/

/-- **Case 1 of Section 5**: When $\alpha > 1$, the forward branch $f_n$ ($n \ge 0$) has only
finitely many self-equalities $f_n = f_m$ with $n \neq m$. -/
theorem finite_fwdCubic_selfEqualities {a b f₀ f₁ f₂ : ℤ}
    (hdisc : cubicDiscriminant a (-b) < 0) (hab : a + b ≠ 0)
    (hf_ne : f₀ ≠ 0 ∨ f₁ ≠ 0 ∨ f₂ ≠ 0)
    {α : ℝ} {γ : ℂ} (hα_gt : 1 < α) (hγ_im : γ.im ≠ 0)
    (hfac : ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)) =
      (X - C (α : ℂ)) * (X - C γ) * (X - C (starRingEnd ℂ γ))) :
    {p : ℕ × ℕ |
      p.1 ≠ p.2 ∧
        twoSidedCubicSeq a b f₀ f₁ f₂ (p.1 : ℤ) =
          twoSidedCubicSeq a b f₀ f₁ f₂ (p.2 : ℤ)}.Finite := by
  let u : ℕ → ℤ := fun n ↦ twoSidedCubicSeq a b f₀ f₁ f₂ (n : ℤ)
  have hu_sol : (LinearRecurrence.ofMonic (cubicFwdPoly a b)).IsSolution u :=
    isSolution_cubicFwdPoly_of_step (twoSidedCubicSeq_add_three a b f₀ f₁ f₂)
  have hu_ne : u ≠ 0 := by
    intro h0
    rcases hf_ne with h | h | h
    · exact h (congrFun h0 0)
    · exact h (congrFun h0 1)
    · exact h (congrFun h0 2)
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  have hα_abs_gt : 1 < |α| := by rwa [abs_of_pos hα_pos]
  have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) hfac
  have hmapF0 : (((cubicFwdPoly a b).map (algebraMap ℤ ℂ)).coeff 0) = -1 := by
    rw [cubicFwdPoly_def]
    simp
  rw [hmapF0, poly_three_roots_expand] at hc0
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hc0
  norm_num at hc0
  have hprod_rel : α * ‖γ‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    have hconj : (γ * starRingEnd ℂ γ : ℂ) = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, Complex.ofReal_one, ← hconj]
    linear_combination -hc0
  have hγ_lt1 : ‖γ‖ < 1 := by
    have : ‖γ‖ ^ 2 < 1 := by nlinarith [norm_nonneg γ]
    nlinarith [norm_nonneg γ]
  have hF_dom : ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)).IsUniqueSimpleDominantRoot (α : ℂ) := by
    rw [hfac, Polynomial.isUniqueSimpleDominantRoot_iff]
    have hne_α : (X - C (α : ℂ)) * (X - C γ) * (X - C (starRingEnd ℂ γ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)
    have hα_ne_γ : (α : ℂ) ≠ γ := fun h ↦ hγ_im (by simp [← h])
    have hα_ne_γc : (α : ℂ) ≠ starRingEnd ℂ γ := fun h ↦ hγ_im (by
      have him := congrArg Complex.im h
      simp at him
      linarith)
    refine ⟨hne_α, ?_, fun w hw hne ↦ ?_⟩
    · rw [rootMultiplicity_mul hne_α,
        rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
        rootMultiplicity_X_sub_C_self]
      simp [rootMultiplicity_X_sub_C, hα_ne_γ, hα_ne_γc]
    · rw [mem_rootSet_of_ne hne_α, Polynomial.aeval_def] at hw
      simp only [Algebra.algebraMap_self, Polynomial.eval₂_id, eval_mul, eval_sub,
        eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hw
      rcases hw with (rfl | rfl) | rfl
      · exact False.elim (hne rfl)
      · rw [Complex.norm_real, Real.norm_eq_abs]
        linarith
      · rw [Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        linarith
  have hF_irred := irreducible_cubicFwdPoly_rat hdisc hab
  have hα_rootF : ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)).IsRoot (α : ℂ) := by
    rw [IsRoot.def, hfac]
    simp
  have hα_min := isRoot_minCharPoly_of_irreducible_of_ne_zero
    (cubicFwdPoly_monic a b) hF_irred hu_ne hu_sol hα_rootF
  let A₁ : ℝ := LinearRecurrence.dominantCoeff (fun n ↦ (u n : ℚ)) α
  obtain ⟨hA₁_ne, _, δ_a, c₂, c₃, c₄, N_a, hδa_pos, hδa_lt, hc₂_pos, hc₃_pos, hc₄_pos,
    ha_bounds⟩ :=
    exists_real_dominant_binet_asymptotics (cubicFwdPoly_monic a b) hF_dom hα_abs_gt hu_sol hα_min
  have hlim_pow : Tendsto (fun d : ℕ ↦ |α| ^ d) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hα_abs_gt
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp (hlim_pow.eventually (eventually_gt_atTop (c₄ / c₃)))
  let D : ℕ := max D₀ 1
  have hlim_err : Tendsto (fun k : ℕ ↦ (2 * c₂ * |α| ^ D) * |α| ^ ((δ_a - 1) * (k : ℝ)))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (|α| ^ (δ_a - 1)) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one
        (Real.rpow_pos_of_pos (zero_lt_one.trans hα_abs_gt) _).le
        (Real.rpow_lt_one_of_one_lt_of_neg hα_abs_gt (by linarith))
    have h0' : Tendsto (fun k : ℕ ↦ (2 * c₂ * |α| ^ D) * (|α| ^ (δ_a - 1)) ^ k)
        atTop (nhds 0) := by
      simpa only [mul_zero] using h0.const_mul (2 * c₂ * |α| ^ D)
    refine h0'.congr fun k ↦ ?_
    rw [← Real.rpow_natCast (|α| ^ (δ_a - 1)) k,
      ← Real.rpow_mul (zero_lt_one.trans hα_abs_gt).le]
  have hgap_pos : 0 < |A₁| * (|α| - 1) := mul_pos (abs_pos.mpr hA₁_ne) (by linarith)
  obtain ⟨N_gap, hN_gap⟩ := eventually_atTop.mp (hlim_err.eventually (gt_mem_nhds hgap_pos))
  let N₁ : ℕ := max N_a N_gap
  let U_cap : ℝ := (Finset.range (N₁ + 1)).sup' Finset.nonempty_range_add_one
    (fun i : ℕ ↦ max 1 |(u i : ℝ)|)
  have hlim_u : Tendsto (fun k : ℕ ↦ c₃ * |α| ^ k) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop hc₃_pos (tendsto_pow_atTop_atTop_of_one_lt hα_abs_gt)
  obtain ⟨M_cap, hM_cap⟩ := eventually_atTop.mp (hlim_u.eventually (eventually_gt_atTop U_cap))
  let M₁ : ℕ := max N₁ M_cap
  refine ((Finset.range M₁ ×ˢ Finset.range M₁).finite_toSet).subset ?_
  rintro ⟨i, j⟩ ⟨hne, heq⟩
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
  have hsmall_lt : ∀ a' b' : ℕ, a' < N₁ → M₁ ≤ b' → u a' ≠ u b' := by
    intro a' b' ha' hb' h_eq
    have ha_le : |(u a' : ℝ)| ≤ U_cap :=
      (le_max_right _ _).trans
        (Finset.le_sup' (fun i : ℕ ↦ max 1 |(u i : ℝ)|) (Finset.mem_range.mpr (by omega)))
    have hb_gt : U_cap < |(u b' : ℝ)| :=
      (hM_cap b' (le_of_max_le_right hb')).trans_le
        (ha_bounds b' ((le_max_left N_a N_gap).trans (le_of_max_le_left hb'))).2.1
    have : |(u a' : ℝ)| = |(u b' : ℝ)| := by exact_mod_cast congrArg abs h_eq
    linarith
  have hlarge_ne : ∀ k d : ℕ, N₁ ≤ k → 1 ≤ d → u (k + d) ≠ u k := by
    intro k d hk hd h_eq
    have hk_a : N_a ≤ k := (le_max_left N_a N_gap).trans hk
    have hk_gap : N_gap ≤ k := (le_max_right N_a N_gap).trans hk
    by_cases hd_ge : D ≤ d
    · have hpow_gt : c₄ / c₃ < |α| ^ d := hD₀ d ((le_max_left D₀ 1).trans hd_ge)
      have hc4_lt : c₄ < c₃ * |α| ^ d := by linarith [(div_lt_iff₀ hc₃_pos).mp hpow_gt]
      have h1 : |(u k : ℝ)| ≤ c₄ * |α| ^ k := (ha_bounds k hk_a).2.2
      have h2 : c₃ * |α| ^ (k + d) ≤ |(u (k + d) : ℝ)| := (ha_bounds (k + d) (by omega)).2.1
      have hpow_eq : |α| ^ (k + d) = |α| ^ d * |α| ^ k := by rw [pow_add, mul_comm]
      have habs_eq : |(u (k + d) : ℝ)| = |(u k : ℝ)| := by exact_mod_cast congrArg abs h_eq
      have hpos_k : 0 < |α| ^ k := pow_pos (zero_lt_one.trans hα_abs_gt) k
      nlinarith
    · push Not at hd_ge
      have hd_lt_D : d < D := hd_ge
      obtain ⟨herr_k, _, _⟩ := ha_bounds k hk_a
      obtain ⟨herr_kd, _, _⟩ := ha_bounds (k + d) (by omega)
      have hdiff0 : (u (k + d) : ℝ) - (u k : ℝ) = 0 := by exact_mod_cast sub_eq_zero.mpr h_eq
      have htri : |A₁ * α ^ (k + d) - A₁ * α ^ k| ≤
          |(u (k + d) : ℝ) - A₁ * α ^ (k + d)| + |(u k : ℝ) - A₁ * α ^ k| := by
        have hid : A₁ * α ^ (k + d) - A₁ * α ^ k =
            ((u k : ℝ) - A₁ * α ^ k) - ((u (k + d) : ℝ) - A₁ * α ^ (k + d)) +
              ((u (k + d) : ℝ) - (u k : ℝ)) := by ring
        rw [hid, hdiff0, add_zero]
        exact (abs_sub _ _).trans (by rw [add_comm])
      have hmain_ge : |A₁| * (|α| - 1) * |α| ^ k ≤ |A₁ * α ^ (k + d) - A₁ * α ^ k| := by
        have hfac_id : A₁ * α ^ (k + d) - A₁ * α ^ k = A₁ * α ^ k * (α ^ d - 1) := by
          rw [pow_add]
          ring
        rw [hfac_id, abs_mul, abs_mul, abs_pow]
        have hαd_ge : |α| ≤ |α| ^ d := by
          calc |α| = |α| ^ (1 : ℕ) := (pow_one _).symm
            _ ≤ |α| ^ d := pow_le_pow_right₀ hα_abs_gt.le hd
        have hsub_ge : |α| - 1 ≤ |α ^ d - 1| := by
          calc |α| - 1 ≤ |α ^ d| - 1 := by linarith [abs_pow α d]
            _ = |α ^ d| - |(1 : ℝ)| := by norm_num
            _ ≤ |α ^ d - 1| := abs_sub_abs_le_abs_sub _ _
        have hnonneg1 : 0 ≤ |A₁| * |α| ^ k := by positivity
        calc |A₁| * (|α| - 1) * |α| ^ k = (|A₁| * |α| ^ k) * (|α| - 1) := by ring
          _ ≤ (|A₁| * |α| ^ k) * |α ^ d - 1| := mul_le_mul_of_nonneg_left hsub_ge hnonneg1
      have herr_sum_le :
          c₂ * |α| ^ (δ_a * ((k + d : ℕ) : ℝ)) + c₂ * |α| ^ (δ_a * (k : ℝ)) ≤
            ((2 * c₂ * |α| ^ D) * |α| ^ ((δ_a - 1) * (k : ℝ))) * |α| ^ k := by
        have hpos_α : 0 < |α| := zero_lt_one.trans hα_abs_gt
        have h1 : |α| ^ (δ_a * ((k + d : ℕ) : ℝ)) ≤ |α| ^ D * |α| ^ (δ_a * (k : ℝ)) := by
          rw [← Real.rpow_natCast |α| D, ← Real.rpow_add hpos_α]
          refine Real.rpow_le_rpow_of_exponent_le hα_abs_gt.le ?_
          push_cast
          nlinarith [show (d : ℝ) ≤ (D : ℝ) from Nat.cast_le.mpr hd_lt_D.le]
        have h2 : |α| ^ (δ_a * (k : ℝ)) ≤ |α| ^ D * |α| ^ (δ_a * (k : ℝ)) := by
          have : 1 ≤ |α| ^ D := one_le_pow₀ hα_abs_gt.le
          nlinarith [Real.rpow_pos_of_pos hpos_α (δ_a * (k : ℝ))]
        have h3 : |α| ^ ((δ_a - 1) * (k : ℝ)) * |α| ^ k = |α| ^ (δ_a * (k : ℝ)) := by
          rw [← Real.rpow_natCast |α| k, ← Real.rpow_add hpos_α]
          congr 1
          ring
        calc c₂ * |α| ^ (δ_a * ((k + d : ℕ) : ℝ)) + c₂ * |α| ^ (δ_a * (k : ℝ))
            ≤ c₂ * (|α| ^ D * |α| ^ (δ_a * (k : ℝ))) +
                c₂ * (|α| ^ D * |α| ^ (δ_a * (k : ℝ))) := by nlinarith
          _ = (2 * c₂ * |α| ^ D) * (|α| ^ ((δ_a - 1) * (k : ℝ)) * |α| ^ k) := by
                rw [h3]
                ring
          _ = ((2 * c₂ * |α| ^ D) * |α| ^ ((δ_a - 1) * (k : ℝ))) * |α| ^ k := by ring
      have hsmall_lt := hN_gap k hk_gap
      have hpos_k : 0 < |α| ^ k := pow_pos (zero_lt_one.trans hα_abs_gt) k
      nlinarith
  rcases lt_or_ge i M₁ with hi | hi <;> rcases lt_or_ge j M₁ with hj | hj
  · exact ⟨hi, hj⟩
  · by_cases hi_small : i < N₁
    · exact False.elim (hsmall_lt i j hi_small hj heq)
    · push Not at hi_small
      have hij : i < j := lt_of_lt_of_le hi hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      exact False.elim (hlarge_ne i (d + 1) hi_small (by omega) heq.symm)
  · by_cases hj_small : j < N₁
    · exact False.elim (hsmall_lt j i hj_small hi heq.symm)
    · push Not at hj_small
      have hji : j < i := lt_of_lt_of_le hj hi
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hji
      exact False.elim (hlarge_ne j (d + 1) hj_small (by omega) heq)
  · rcases lt_trichotomy i j with hij | rfl | hji
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      exact False.elim (hlarge_ne i (d + 1) ((le_max_left N₁ M_cap).trans hi) (by omega) heq.symm)
    · exact False.elim (hne rfl)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hji
      exact False.elim (hlarge_ne j (d + 1) ((le_max_left N₁ M_cap).trans hj) (by omega) heq)

/-! ### 2. Mixed-Sign Self-Equalities via Theorem 1.3(ii) and Corollary 1.2 (Case 3) -/

private noncomputable def cubicAltFwdPoly (a b : ℤ) : ℤ[X] :=
  X ^ 3 + C a * X ^ 2 + C b * X + 1

private lemma cubicAltFwdPoly_monic (a b : ℤ) : (cubicAltFwdPoly a b).Monic := by
  dsimp only [cubicAltFwdPoly]
  monicity!

private lemma isSolution_alt_seq {a b : ℤ} {u : ℕ → ℤ}
    (hsol : (LinearRecurrence.ofMonic (cubicFwdPoly a b)).IsSolution u) :
    (LinearRecurrence.ofMonic (cubicAltFwdPoly a (-b))).IsSolution
      (fun n : ℕ ↦ (-1 : ℤ) ^ n * u n) := by
  have hstep : ∀ n : ℕ, u (n + 3) = a * u (n + 2) + b * u (n + 1) + u n := by
    intro n
    have h0 := congrFun
      ((LinearRecurrence.isSolution_ofMonic_iff (cubicFwdPoly_monic a b)).mp hsol) n
    rw [cubicFwdPoly_def] at h0
    simp only [map_sub, map_mul, map_pow, map_one, aeval_C, aeval_X, LinearMap.sub_apply,
      mul_apply_eq_comp, one_apply_eq_self, LinearRecurrence.funLeft_succ_pow_apply,
      LinearMap.funLeft_apply, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, Pi.zero_apply] at h0
    linarith
  rw [LinearRecurrence.isSolution_ofMonic_iff (cubicAltFwdPoly_monic a (-b))]
  ext n
  dsimp only [cubicAltFwdPoly]
  simp only [map_add, map_mul, map_pow, map_one, aeval_C, aeval_X, LinearMap.add_apply,
    mul_apply_eq_comp, one_apply_eq_self, LinearRecurrence.funLeft_succ_pow_apply,
    LinearMap.funLeft_apply, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul,
    Pi.add_apply, Pi.zero_apply]
  have h := hstep n
  have hp1 : (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) := by ring
  have hp2 : (-1 : ℤ) ^ (n + 2) = (-1 : ℤ) ^ n := by ring
  have hp3 : (-1 : ℤ) ^ (n + 3) = -((-1 : ℤ) ^ n) := by ring
  rw [hp1, hp2, hp3]
  linear_combination -((-1 : ℤ) ^ n) * h

private lemma isUnit_of_comp_neg_X {p : ℚ[X]} (hu : IsUnit (p.comp (-X))) : IsUnit p := by
  have hdeg0 : (p.comp (-X)).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  have hne0 : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.zero_comp] at hu
    exact not_isUnit_zero hu
  have hp_deg : p.natDegree = 0 := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
      at hdeg0
    exact hdeg0
  rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg] at hne0 ⊢
  exact isUnit_C.mpr (Ne.isUnit (C_ne_zero.mp hne0))

private lemma irreducible_cubicAltFwdPoly_rat {a b : ℤ}
    (hdisc : cubicDiscriminant a (-b) < 0) (hab : a + b ≠ 0) :
    Irreducible ((cubicAltFwdPoly a (-b)).map (algebraMap ℤ ℚ)) := by
  let P : ℚ[X] := (cubicFwdPoly a b).map (algebraMap ℤ ℚ)
  let Q : ℚ[X] := (cubicAltFwdPoly a (-b)).map (algebraMap ℤ ℚ)
  have hP_irred : Irreducible P := irreducible_cubicFwdPoly_rat hdisc hab
  have hQ_rel : Q = -P.comp (-X) := by
    dsimp only [Q, P, cubicAltFwdPoly]
    rw [cubicFwdPoly_def]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, sub_eq_add_neg]
    ring
  have hP_rel : P = -Q.comp (-X) := by
    rw [hQ_rel, Polynomial.neg_comp, neg_neg, Polynomial.comp_assoc, Polynomial.neg_comp,
      Polynomial.X_comp, neg_neg, Polynomial.comp_X]
  change Irreducible Q
  rw [irreducible_iff]
  refine ⟨fun hu ↦ hP_irred.not_isUnit ?_, fun f g hfg ↦ ?_⟩
  · rw [hP_rel]
    obtain ⟨u, hu⟩ := hu
    have hcomp : IsUnit (Q.comp (-X)) :=
      ⟨⟨Q.comp (-X), (↑u⁻¹ : ℚ[X]).comp (-X),
        by rw [← hu, ← Polynomial.mul_comp, u.mul_inv, Polynomial.one_comp],
        by rw [← hu, ← Polynomial.mul_comp, u.inv_mul, Polynomial.one_comp]⟩, rfl⟩
    exact hcomp.neg
  · have hP_fac : P = (-f.comp (-X)) * (g.comp (-X)) := by
      rw [hP_rel, hfg, Polynomial.mul_comp]
      ring
    rcases hP_irred.isUnit_or_isUnit hP_fac with hf | hg
    · left
      exact isUnit_of_comp_neg_X (by simpa using hf.neg)
    · right
      exact isUnit_of_comp_neg_X hg

private lemma reciprocal_cubic_fac' {a b : ℤ} {r₁ r₂ r₃ : ℂ}
    (hfac : ((X ^ 3 + C a * X ^ 2 + C b * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) =
      (X - C r₁) * (X - C r₂) * (X - C r₃)) :
    ((X ^ 3 + C b * X ^ 2 + C a * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) =
      (X - C r₁⁻¹) * (X - C r₂⁻¹) * (X - C r₃⁻¹) := by
  have hmapQ : ((X ^ 3 + C a * X ^ 2 + C b * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) =
      X ^ 3 + C (a : ℂ) * X ^ 2 + C (b : ℂ) * X + C 1 := by
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  rw [hmapQ, poly_three_roots_expand] at hfac
  have hc2 := congrArg (fun P : ℂ[X] ↦ P.coeff 2) hfac
  have hc1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) hfac
  have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) hfac
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  have hprod_ne : r₁ * r₂ * r₃ ≠ 0 := by
    intro h0
    rw [h0, neg_zero] at hc0
    norm_num at hc0
  have hr₁ : r₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
  have hr₂ : r₂ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
  have hr₃ : r₃ ≠ 0 := right_ne_zero_of_mul hprod_ne
  have hmapR : ((X ^ 3 + C b * X ^ 2 + C a * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) =
      X ^ 3 + C (b : ℂ) * X ^ 2 + C (a : ℂ) * X + C 1 := by
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  rw [hmapR, poly_three_roots_expand]
  ext k
  rcases k with _ | _ | _ | _ | k
  · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
    field_simp [hr₁, hr₂, hr₃]
    linear_combination hc0
  · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
    field_simp [hr₁, hr₂, hr₃]
    linear_combination (a : ℂ) * hc0 - hc2
  · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
    field_simp [hr₁, hr₂, hr₃]
    linear_combination (b : ℂ) * hc0 - hc1
  · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num

/-- **Case 3 of Section 5**: When $\alpha > 1$, there are only finitely many pairs
$(n, m) \in \mathbb{N}^2$ with $f_n = f_{-m}$. -/
theorem finite_mixedCubic_selfEqualities {a b f₀ f₁ f₂ : ℤ}
    (hdisc : cubicDiscriminant a (-b) < 0) (hab : a + b ≠ 0)
    (hf_ne : f₀ ≠ 0 ∨ f₁ ≠ 0 ∨ f₂ ≠ 0)
    {α : ℝ} {γ : ℂ} (hα_gt : 1 < α) (hγ_im : γ.im ≠ 0)
    (hfac : ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)) =
      (X - C (α : ℂ)) * (X - C γ) * (X - C (starRingEnd ℂ γ))) :
    {p : ℕ × ℕ |
      twoSidedCubicSeq a b f₀ f₁ f₂ (p.1 : ℤ) =
        twoSidedCubicSeq a b f₀ f₁ f₂ (-(p.2 : ℤ))}.Finite := by
  let u : ℕ → ℤ := fun n ↦ twoSidedCubicSeq a b f₀ f₁ f₂ (n : ℤ)
  let g : ℕ → ℤ := fun m ↦ twoSidedCubicSeq a b f₀ f₁ f₂ (-(m : ℤ))
  let u' : ℕ → ℤ := fun n ↦ (-1 : ℤ) ^ n * u n
  let g_pos : ℕ → ℤ := fun m ↦ (-1 : ℤ) ^ m * g m
  let g_neg : ℕ → ℤ := fun m ↦ -((-1 : ℤ) ^ m * g m)
  have hu_sol : (LinearRecurrence.ofMonic (cubicFwdPoly a b)).IsSolution u :=
    isSolution_cubicFwdPoly_of_step (twoSidedCubicSeq_add_three a b f₀ f₁ f₂)
  have hg_sol : (LinearRecurrence.ofMonic (cubicFwdPoly (-b) (-a))).IsSolution g :=
    isSolution_cubicFwdPoly_of_step fun n ↦ by
      dsimp only [g]
      have h1 := twoSidedCubicSeq_neg_eq a b f₀ f₁ f₂ ((n + 3 : ℕ) : ℤ)
      have h2 := twoSidedCubicSeq_neg_eq a b f₀ f₁ f₂ ((n + 2 : ℕ) : ℤ)
      have h3 := twoSidedCubicSeq_neg_eq a b f₀ f₁ f₂ ((n + 1 : ℕ) : ℤ)
      have h4 := twoSidedCubicSeq_neg_eq a b f₀ f₁ f₂ (n : ℤ)
      rw [h1, h2, h3, h4]
      exact twoSidedCubicSeq_add_three (-b) (-a) f₀
        (twoSidedCubicSeq a b f₀ f₁ f₂ (-1)) (twoSidedCubicSeq a b f₀ f₁ f₂ (-2)) n
  have hu'_sol : (LinearRecurrence.ofMonic (cubicAltFwdPoly a (-b))).IsSolution u' :=
    isSolution_alt_seq hu_sol
  have hgpos_sol : (LinearRecurrence.ofMonic (cubicAltFwdPoly (-b) a)).IsSolution g_pos := by
    simpa [neg_neg] using isSolution_alt_seq hg_sol
  have hgneg_sol : (LinearRecurrence.ofMonic (cubicAltFwdPoly (-b) a)).IsSolution g_neg := by
    rw [LinearRecurrence.isSolution_ofMonic_iff (cubicAltFwdPoly_monic (-b) a)]
    ext n
    have h := congrFun
      ((LinearRecurrence.isSolution_ofMonic_iff (cubicAltFwdPoly_monic (-b) a)).mp hgpos_sol) n
    dsimp only [cubicAltFwdPoly] at h ⊢
    simp only [map_add, map_mul, map_pow, map_one, aeval_C, aeval_X, LinearMap.add_apply,
      mul_apply_eq_comp, one_apply_eq_self, LinearRecurrence.funLeft_succ_pow_apply,
      LinearMap.funLeft_apply, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.zero_apply] at h ⊢
    dsimp only [g_neg]
    linear_combination -h
  have hQ2_fac : ((cubicAltFwdPoly a (-b)).map (algebraMap ℤ ℂ)) =
      (X - C ((-α : ℝ) : ℂ)) * (X - C (-γ)) * (X - C (starRingEnd ℂ (-γ))) := by
    have h1 := hfac
    rw [poly_three_roots_expand] at h1
    have hmapF : ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)) =
        X ^ 3 - C (a : ℂ) * X ^ 2 - C (b : ℂ) * X - C 1 := by
      rw [cubicFwdPoly_def]
      simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
    rw [hmapF] at h1
    have hc2 := congrArg (fun P : ℂ[X] ↦ P.coeff 2) h1
    have hc1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) h1
    have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) h1
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      at hc2 hc1 hc0
    norm_num at hc2 hc1 hc0
    have hmapQ : ((cubicAltFwdPoly a (-b)).map (algebraMap ℤ ℂ)) =
        X ^ 3 + C (a : ℂ) * X ^ 2 - C (b : ℂ) * X + C 1 := by
      dsimp only [cubicAltFwdPoly]
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, sub_eq_add_neg]
    rw [hmapQ, poly_three_roots_expand]
    ext k
    rcases k with _ | _ | _ | _ | k
    · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
        map_neg]
      norm_num
      linear_combination hc0
    · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
        map_neg]
      norm_num
      linear_combination hc1
    · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
        map_neg]
      norm_num
      linear_combination -hc2
    · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
  have hQ2_house : 0 < polyHouse ((cubicAltFwdPoly a (-b)).map (algebraMap ℤ ℂ)) := by
    have hmem : ((-α : ℝ) : ℂ) ∈
        ((cubicAltFwdPoly a (-b)).map (algebraMap ℤ ℂ)).rootSet ℂ := by
      rw [mem_rootSet_of_ne ((cubicAltFwdPoly_monic a (-b)).map _).ne_zero,
        Polynomial.aeval_def]
      simp only [Algebra.algebraMap_self, Polynomial.eval₂_id, hQ2_fac,
        eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
    have hle := norm_le_polyHouse hmem
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg] at hle
    have hpos : 0 < |α| := abs_pos.mpr (by linarith)
    linarith
  have hQ2_std_fac : ((X ^ 3 + C a * X ^ 2 + C (-b) * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) =
      (X - C ((-α : ℝ) : ℂ)) * (X - C (-γ)) * (X - C (starRingEnd ℂ (-γ))) := by
    dsimp only [cubicAltFwdPoly] at hQ2_fac
    exact hQ2_fac
  have hR2_house : 0 < polyHouse ((cubicAltFwdPoly (-b) a).map (algebraMap ℤ ℂ)) := by
    have hmem : ((-γ)⁻¹) ∈
        ((cubicAltFwdPoly (-b) a).map (algebraMap ℤ ℂ)).rootSet ℂ := by
      rw [mem_rootSet_of_ne ((cubicAltFwdPoly_monic (-b) a).map _).ne_zero,
        Polynomial.aeval_def]
      simp only [Algebra.algebraMap_self, Polynomial.eval₂_id]
      have hfacR := reciprocal_cubic_fac' hQ2_std_fac
      have heqR : ((cubicAltFwdPoly (-b) a).map (algebraMap ℤ ℂ)) =
          ((X ^ 3 + C (-b) * X ^ 2 + C a * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) := by
        dsimp only [cubicAltFwdPoly]
      rw [heqR, hfacR]
      simp
    have hle := norm_le_polyHouse hmem
    rw [norm_inv, norm_neg] at hle
    have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr (fun h0 ↦ hγ_im (by simp [h0]))
    have : 0 < ‖γ‖⁻¹ := inv_pos.mpr hγ_pos
    linarith
  have hpair : PethoCharacteristicPairHyp (cubicAltFwdPoly a (-b)) (cubicAltFwdPoly (-b) a)
      (-α) ((-γ)⁻¹) := by
    have hQ2_h : polyHouse ((1 : ℤ[X]).map (algebraMap ℤ ℂ)) <
        polyHouse ((X ^ 3 + C a * X ^ 2 + C (-b) * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) := by
      simpa [polyHouse_def, rootSet_one, cubicAltFwdPoly] using hQ2_house
    have hR2_h : polyHouse ((1 : ℤ[X]).map (algebraMap ℤ ℂ)) <
        polyHouse ((X ^ 3 + C (-b) * X ^ 2 + C a * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) := by
      simpa [polyHouse_def, rootSet_one, cubicAltFwdPoly] using hR2_house
    have hraw := characteristicPolys_family_two (α := -α) (γ := -γ)
      (by rw [abs_neg, abs_of_pos (zero_lt_one.trans hα_gt)]; exact hα_gt)
      (by simpa using hγ_im)
      hQ2_std_fac one_ne_zero one_ne_zero hQ2_h hR2_h
    simpa [mul_one, cubicAltFwdPoly] using hraw
  have hu'_ne : u' ≠ 0 := by
    intro h0
    rcases hf_ne with h | h | h
    · have := congrFun h0 0; change (-1 : ℤ) ^ 0 * f₀ = 0 at this; exact h (by simpa using this)
    · have := congrFun h0 1; change (-1 : ℤ) ^ 1 * f₁ = 0 at this; exact h (by simpa using this)
    · have := congrFun h0 2; change (-1 : ℤ) ^ 2 * f₂ = 0 at this; exact h (by simpa using this)
  have hgpos_ne : g_pos ≠ 0 := by
    intro h0
    have h0' : f₀ = 0 := by have := congrFun h0 0; simpa [g_pos, g] using this
    have h1' : g 1 = 0 := by have := congrFun h0 1; simpa [g_pos] using this
    have h2' : g 2 = 0 := by have := congrFun h0 2; simpa [g_pos] using this
    rcases hf_ne with h | h | h
    · exact h h0'
    · have hstep2 := twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (-2)
      change f₁ = a * f₀ + b * g 1 + g 2 at hstep2
      rw [h0', h1', h2'] at hstep2
      ring_nf at hstep2
      exact h hstep2
    · have hstep1 := twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (-1)
      change f₂ = a * f₁ + b * f₀ + g 1 at hstep1
      have hstep2 := twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (-2)
      change f₁ = a * f₀ + b * g 1 + g 2 at hstep2
      rw [h0', h1'] at hstep1
      rw [h0', h1', h2'] at hstep2
      ring_nf at hstep1 hstep2
      rw [hstep2] at hstep1
      ring_nf at hstep1
      exact h hstep1
  have hgneg_ne : g_neg ≠ 0 := by
    intro h0
    apply hgpos_ne
    ext m
    have := congrFun h0 m
    simp only [Pi.zero_apply] at this ⊢
    dsimp only [g_neg] at this
    dsimp only [g_pos]
    linarith
  have hdisc_sym : cubicDiscriminant (-b) (-(-a)) < 0 := by
    simp only [cubicDiscriminant_def] at hdisc ⊢
    linarith
  have hQ2_irred := irreducible_cubicAltFwdPoly_rat hdisc hab
  have hR2_irred : Irreducible ((cubicAltFwdPoly (-b) a).map (algebraMap ℤ ℚ)) := by
    simpa [neg_neg] using irreducible_cubicAltFwdPoly_rat hdisc_sym (by omega)
  have hα_min : ((LinearRecurrence.minCharPoly (fun n ↦ (u' n : ℚ))).map (algebraMap ℚ ℂ)).IsRoot
      ((-α : ℝ) : ℂ) :=
    isRoot_minCharPoly_of_irreducible_of_ne_zero
      (cubicAltFwdPoly_monic a (-b)) hQ2_irred hu'_ne hu'_sol hpair.1.isRoot
  have hβ_min_pos :
      ((LinearRecurrence.minCharPoly (fun m ↦ (g_pos m : ℚ))).map (algebraMap ℚ ℂ)).IsRoot
        ((-γ)⁻¹) :=
    isRoot_minCharPoly_of_irreducible_of_ne_zero
      (cubicAltFwdPoly_monic (-b) a) hR2_irred hgpos_ne hgpos_sol hpair.2.1.isRoot
  have hβ_min_neg :
      ((LinearRecurrence.minCharPoly (fun m ↦ (g_neg m : ℚ))).map (algebraMap ℚ ℂ)).IsRoot
        ((-γ)⁻¹) :=
    isRoot_minCharPoly_of_irreducible_of_ne_zero
      (cubicAltFwdPoly_monic (-b) a) hR2_irred hgneg_ne hgneg_sol hpair.2.1.isRoot
  have hfin_pos := finite_common_values_of_pethoCharacteristicPairHyp
    (cubicAltFwdPoly_monic a (-b)) (cubicAltFwdPoly_monic (-b) a)
    hpair hu'_sol hgpos_sol hα_min hβ_min_pos
  have hfin_neg := finite_common_values_of_pethoCharacteristicPairHyp
    (cubicAltFwdPoly_monic a (-b)) (cubicAltFwdPoly_monic (-b) a)
    hpair hu'_sol hgneg_sol hα_min hβ_min_neg
  refine (hfin_pos.union hfin_neg).subset ?_
  rintro ⟨n, m⟩ heq
  change u n = g m at heq
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' m with ⟨l, rfl | rfl⟩
  · left
    change (-1 : ℤ) ^ (2 * k) * u (2 * k) = (-1 : ℤ) ^ (2 * l) * g (2 * l)
    simp [pow_mul, heq]
  · right
    change (-1 : ℤ) ^ (2 * k) * u (2 * k) = -((-1 : ℤ) ^ (2 * l + 1) * g (2 * l + 1))
    simp [pow_add, pow_mul, heq]
  · right
    change (-1 : ℤ) ^ (2 * k + 1) * u (2 * k + 1) = -((-1 : ℤ) ^ (2 * l) * g (2 * l))
    simp [pow_add, pow_mul, heq]
  · left
    change (-1 : ℤ) ^ (2 * k + 1) * u (2 * k + 1) = (-1 : ℤ) ^ (2 * l + 1) * g (2 * l + 1)
    simp [pow_add, pow_mul, heq]

/-! ### 3. Corollary 1.5 (``) and Sharpness Counterexample -/

private lemma finite_twoSidedCubic_of_one_lt_root {a b f₀ f₁ f₂ : ℤ}
    (hdisc : cubicDiscriminant a (-b) < 0) (hab : a + b ≠ 0)
    (hf_ne : f₀ ≠ 0 ∨ f₁ ≠ 0 ∨ f₂ ≠ 0)
    {α : ℝ} {γ : ℂ} (hα_gt : 1 < α) (hγ_im : γ.im ≠ 0)
    (hfac : ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)) =
      (X - C (α : ℂ)) * (X - C γ) * (X - C (starRingEnd ℂ γ))) :
    {p : ℤ × ℤ |
      p.1 ≠ p.2 ∧
        twoSidedCubicSeq a b f₀ f₁ f₂ p.1 = twoSidedCubicSeq a b f₀ f₁ f₂ p.2}.Finite := by
  have h1 := (finite_fwdCubic_selfEqualities hdisc hab hf_ne hα_gt hγ_im hfac).image
    (fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ℤ)))
  have h2 := (finite_bwdCubic_selfEqualities hdisc hab hf_ne hα_gt hγ_im hfac).image
    (fun p : ℕ × ℕ ↦ (-(p.1 : ℤ), -(p.2 : ℤ)))
  have h3 := (finite_mixedCubic_selfEqualities hdisc hab hf_ne hα_gt hγ_im hfac).image
    (fun p : ℕ × ℕ ↦ ((p.1 : ℤ), -(p.2 : ℤ)))
  have h4 := (finite_mixedCubic_selfEqualities hdisc hab hf_ne hα_gt hγ_im hfac).image
    (fun p : ℕ × ℕ ↦ (-(p.2 : ℤ), (p.1 : ℤ)))
  refine (((h1.union h2).union h3).union h4).subset ?_
  rintro ⟨x, y⟩ ⟨hne, heq⟩
  cases x with
  | ofNat n =>
    cases y with
    | ofNat m =>
      left; left; left
      exact ⟨(n, m), ⟨fun h ↦ hne (congrArg Int.ofNat h), heq⟩, rfl⟩
    | negSucc m =>
      left; right
      refine ⟨(n, m + 1), ?_, rfl⟩
      simpa [Int.negSucc_eq] using heq
  | negSucc n =>
    cases y with
    | ofNat m =>
      right
      refine ⟨(m, n + 1), ?_, rfl⟩
      simpa [Int.negSucc_eq] using heq.symm
    | negSucc m =>
      left; left; right
      refine ⟨(n + 1, m + 1), ⟨by omega, ?_⟩, rfl⟩
      simpa [Int.negSucc_eq] using heq

/-- **Corollary 1.5 (``)**:
Let $a, b \in \mathbb{Z}$ satisfy $-27 - 18ab + a^2b^2 - 4a^3 + 4b^3 < 0$
(`cubicDiscriminant a (-b) < 0`) and $a + b \neq 0$, and let
$(f_0, f_1, f_2) \in \mathbb{Z}^3 \setminus \{(0, 0, 0)\}$. Then the two-sided sequence
$(f_n)_{n \in \mathbb{Z}}$ defined by
$f_{n+3} = a f_{n+2} + b f_{n+1} + f_n$ ($n \ge 0$) and
$f_{-n} = -b f_{-n+1} - a f_{-n+2} + f_{-n+3}$ ($n \ge 1$)
has only finitely many solutions $(n, m) \in \mathbb{Z}^2$ with $n \neq m$ and $f_n = f_m$. -/
theorem finite_twoSidedCubic_selfEqualities {a b f₀ f₁ f₂ : ℤ}
    (hdisc : cubicDiscriminant a (-b) < 0)
    (hab : a + b ≠ 0)
    (hf_ne : f₀ ≠ 0 ∨ f₁ ≠ 0 ∨ f₂ ≠ 0) :
    {p : ℤ × ℤ |
      p.1 ≠ p.2 ∧
        twoSidedCubicSeq a b f₀ f₁ f₂ p.1 = twoSidedCubicSeq a b f₀ f₁ f₂ p.2}.Finite := by
  obtain ⟨α, γ, hα_pos, hα_ne1, hγ_im, hprod_rel, hfac⟩ :=
    cubicFwdPoly_splitting_of_disc_lt_zero hdisc hab
  rcases lt_or_gt_of_ne hα_ne1 with hα_lt1 | hα_gt1
  · -- When `0 < α < 1`, apply the `α⁻¹ > 1` result to `(-b, -a, f₀, f_{-1}, f_{-2})`
    have hαinv_gt1 : 1 < α⁻¹ := (one_lt_inv₀ hα_pos).mpr hα_lt1
    have hdisc_sym : cubicDiscriminant (-b) (-(-a)) < 0 := by
      simp only [cubicDiscriminant_def] at hdisc ⊢
      linarith
    have hab_sym : (-b) + (-a) ≠ 0 := by omega
    have hf_sym_ne : f₀ ≠ 0 ∨
        twoSidedCubicSeq a b f₀ f₁ f₂ (-1) ≠ 0 ∨
        twoSidedCubicSeq a b f₀ f₁ f₂ (-2) ≠ 0 := by
      by_contra h0
      push Not at h0
      obtain ⟨hf0, hm1, hm2⟩ := h0
      have hstep1 := twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (-1)
      have hstep2 := twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (-2)
      change f₂ = a * f₁ + b * f₀ + twoSidedCubicSeq a b f₀ f₁ f₂ (-1) at hstep1
      change f₁ = a * f₀ + b * twoSidedCubicSeq a b f₀ f₁ f₂ (-1) +
        twoSidedCubicSeq a b f₀ f₁ f₂ (-2) at hstep2
      rw [hm1] at hstep1
      rw [hm1, hm2] at hstep2
      rw [hf0] at hstep1 hstep2
      ring_nf at hstep1 hstep2
      rcases hf_ne with h | h | h
      · exact h hf0
      · exact h hstep2
      · rw [hstep2] at hstep1
        ring_nf at hstep1
        exact h hstep1
    obtain ⟨α', γ', hα'_pos, hα'_ne1, hγ'_im, hprod'_rel, hfac'⟩ :=
      cubicFwdPoly_splitting_of_disc_lt_zero hdisc_sym hab_sym
    -- Note `α'` must be `> 1` because the unique real root of `cubicFwdPoly (-b) (-a)` is `α⁻¹ > 1`
    have hα'_gt1 : 1 < α' := by
      -- Evaluate `cubicFwdPoly (-b) (-a)` at `(α⁻¹ : ℂ)` via Vieta / direct identity
      have hroot_alt : (X - C (α⁻¹ : ℂ)) ∣ ((cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℂ)) := by
        have hF_eval : ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)).eval (α : ℂ) = 0 := by
          rw [hfac]
          simp
        rw [dvd_iff_isRoot, IsRoot.def]
        rw [cubicFwdPoly_def] at hF_eval ⊢
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_C, Polynomial.map_one, Polynomial.map_neg, map_neg, eval_sub, eval_mul,
          eval_pow, eval_X, eval_C, eval_one, eval_neg] at hF_eval ⊢
        have hαℂ0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
        field_simp [hαℂ0]
        rw [mul_zero]
        calc (1 : ℂ) - -((α : ℂ) * (algebraMap ℤ ℂ) b) -
              -((α : ℂ) ^ 2 * (algebraMap ℤ ℂ) a) - (α : ℂ) ^ 3
            = -((α : ℂ) ^ 3 - (algebraMap ℤ ℂ) a * (α : ℂ) ^ 2 -
                (algebraMap ℤ ℂ) b * (α : ℂ) - 1) := by ring
          _ = -0 := by rw [hF_eval]
          _ = 0 := neg_zero
      rw [hfac'] at hroot_alt
      have heval0 : ((X - C (α' : ℂ)) * (X - C γ') * (X - C (starRingEnd ℂ γ'))).eval
          ((α⁻¹ : ℝ) : ℂ) = 0 := by
        obtain ⟨Q, hQ⟩ := hroot_alt
        rw [hQ, eval_mul]
        simp
      simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at heval0
      rcases heval0 with (h | h) | h
      · have hα'_eq : α⁻¹ = α' := Complex.ofReal_injective h
        rwa [← hα'_eq]
      · exfalso
        apply hγ'_im
        have him := congrArg Complex.im h
        simp at him
        exact him.symm
      · exfalso
        apply hγ'_im
        have him := congrArg Complex.im h
        simp at him
        linarith
    have hfin_sym :=
      finite_twoSidedCubic_of_one_lt_root hdisc_sym hab_sym hf_sym_ne hα'_gt1 hγ'_im hfac'
    refine (hfin_sym.image (fun p : ℤ × ℤ ↦ (-p.1, -p.2))).subset ?_
    rintro ⟨x, y⟩ ⟨hne, heq⟩
    refine ⟨(-x, -y), ⟨by omega, ?_⟩, by simp⟩
    rw [← twoSidedCubicSeq_neg_eq, ← twoSidedCubicSeq_neg_eq, neg_neg, neg_neg]
    exact heq
  · exact finite_twoSidedCubic_of_one_lt_root hdisc hab hf_ne hα_gt1 hγ_im hfac

/-- **Sharpness counterexample to Corollary 1.5 when $a + b = 0$**:
For $a = 0, b = 0$ and $(f_0, f_1, f_2) = (1, 0, 0)$, the cubic discriminant equals $-27 < 0$
and $(f_0, f_1, f_2) \neq (0, 0, 0)$, yet $f_{3k} = 1$ for every $k \in \mathbb{Z}$, so
$f_n = f_m$ has infinitely many solutions with $n \neq m$. -/
theorem infinite_twoSidedCubic_selfEqualities_of_add_eq_zero :
    cubicDiscriminant (0 : ℤ) (-0) < 0 ∧
      ((1 : ℤ) ≠ 0 ∨ (0 : ℤ) ≠ 0 ∨ (0 : ℤ) ≠ 0) ∧
      {p : ℤ × ℤ |
        p.1 ≠ p.2 ∧
          twoSidedCubicSeq 0 0 1 0 0 p.1 = twoSidedCubicSeq 0 0 1 0 0 p.2}.Infinite := by
  refine ⟨by norm_num [cubicDiscriminant_def], Or.inl one_ne_zero, ?_⟩
  have hper : ∀ k : ℤ, twoSidedCubicSeq 0 0 1 0 0 (k + 3) = twoSidedCubicSeq 0 0 1 0 0 k := by
    intro k
    have h := twoSidedCubicSeq_int_step 0 0 1 0 0 k
    linarith
  have hmul3 : ∀ m : ℕ, twoSidedCubicSeq 0 0 1 0 0 (3 * (m : ℤ)) = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hk : 3 * ((m + 1 : ℕ) : ℤ) = 3 * (m : ℤ) + 3 := by push_cast; ring
      rw [hk, hper, ih]
  refine Set.Infinite.mono ?_
    (Set.infinite_range_of_injective (f := fun m : ℕ ↦ ((3 * (m : ℤ), 3 * ((m + 1 : ℕ) : ℤ))))
      (fun m₁ m₂ h ↦ by
        have h1 : 3 * (m₁ : ℤ) = 3 * (m₂ : ℤ) := (Prod.mk.inj h).1
        omega))
  rintro _ ⟨m, rfl⟩
  refine ⟨by push_cast; omega, ?_⟩
  rw [hmul3 m, hmul3 (m + 1)]

end Papers.arxiv_2111_11081

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta Thi Hoai An, Nguyen Viet Phuong,
   "Non-Archimedean second main theorem sharing small functions", arXiv:2111.08917,
   https://arxiv.org/abs/2111.08917. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08917.Preliminaries

/-!
# Section 3 Auxiliary Determinant and Nonvanishing

This module defines the 3×3 determinant `smtDet` from equation `\eqref{1}` of
`main.tex` (Section 3, lines 165–198), establishes its
logarithmic-derivative factorization `\eqref{2}` and row-reduced form `\eqref{7}`, and proves
its nonvanishing `smtDet_ne_zero` via the paper's four-case analysis.

## Source correspondence

* `main.tex`:
  - Section 3, `\eqref{1}`, `\eqref{2}`, `\eqref{3}`, `\eqref{4}`, `\eqref{7}` (lines 165–234):
    `smtDet`, `smtMinor₁`, `smtMinor₂`, `smtMinor₃`, `smtDet_eq_factor`, `smtDet_row_reduce`,
    `smtDet_ne_zero`.
-/

public section

namespace Papers.arxiv_2111_08917

open Filter PaperLib.NonarchimedeanNevanlinna Real Set
open scoped Topology Asymptotics

section DeterminantAuxiliary

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

/-- The 3×3 determinant `H` built from the Wronskian-type columns of `f, a₄, a₅`:
`det [[f*f', f', f*(f-1)], [a₄*a₄', a₄', a₄*(a₄-1)], [a₅*a₅', a₅', a₅*(a₅-1)]]`. -/
noncomputable def smtDet (f a₄ a₅ : MeromorphicFun K) : MeromorphicFun K :=
  (f * deriv f) * (deriv a₄ * (a₅ * (a₅ - 1)) - (a₄ * (a₄ - 1)) * deriv a₅) -
    deriv f * ((a₄ * deriv a₄) * (a₅ * (a₅ - 1)) - (a₄ * (a₄ - 1)) * (a₅ * deriv a₅)) +
    (f * (f - 1)) * ((a₄ * deriv a₄) * deriv a₅ - deriv a₄ * (a₅ * deriv a₅))

/-- First 2×2 minor of the bottom two rows of `smtDet f a₄ a₅`. -/
noncomputable def smtMinor₁ (a₄ a₅ : MeromorphicFun K) : MeromorphicFun K :=
  deriv a₄ * (a₅ * (a₅ - 1)) - (a₄ * (a₄ - 1)) * deriv a₅

/-- Second 2×2 minor of the bottom two rows of `smtDet f a₄ a₅`. -/
noncomputable def smtMinor₂ (a₄ a₅ : MeromorphicFun K) : MeromorphicFun K :=
  (a₄ * deriv a₄) * (a₅ * (a₅ - 1)) - (a₄ * (a₄ - 1)) * (a₅ * deriv a₅)

/-- Third 2×2 minor of the bottom two rows of `smtDet f a₄ a₅`. -/
noncomputable def smtMinor₃ (a₄ a₅ : MeromorphicFun K) : MeromorphicFun K :=
  (a₄ * deriv a₄) * deriv a₅ - deriv a₄ * (a₅ * deriv a₅)

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] in
/-- Expansion of `smtDet` in terms of its three 2×2 minors. -/
theorem smtDet_eq_minors (f a₄ a₅ : MeromorphicFun K) :
    smtDet f a₄ a₅ =
      (f * deriv f) * smtMinor₁ a₄ a₅ - deriv f * smtMinor₂ a₄ a₅ +
        (f * (f - 1)) * smtMinor₃ a₄ a₅ := by
  unfold smtDet smtMinor₁ smtMinor₂ smtMinor₃
  rfl

/-- Smallness of the first 2×2 minor `smtMinor₁`. -/
theorem smtMinor₁_isSmallFun [CharZero K] {f a₄ a₅ : MeromorphicFun K} (hf : ¬ f.IsConst)
    (h4s : IsSmallFun f (a₄ : WithTop (MeromorphicFun K)))
    (h5s : IsSmallFun f (a₅ : WithTop (MeromorphicFun K))) :
    IsSmallFun f (smtMinor₁ a₄ a₅ : WithTop (MeromorphicFun K)) := by
  unfold smtMinor₁
  exact (h4s.deriv.mul (h5s.mul (h5s.sub (isSmallFun_one hf)))).sub
    ((h4s.mul (h4s.sub (isSmallFun_one hf))).mul h5s.deriv)

/-- Smallness of `smtMinor₂`. -/
theorem smtMinor₂_isSmallFun [CharZero K] {f a₄ a₅ : MeromorphicFun K} (hf : ¬ f.IsConst)
    (h4s : IsSmallFun f (a₄ : WithTop (MeromorphicFun K)))
    (h5s : IsSmallFun f (a₅ : WithTop (MeromorphicFun K))) :
    IsSmallFun f (smtMinor₂ a₄ a₅ : WithTop (MeromorphicFun K)) := by
  unfold smtMinor₂
  exact ((h4s.mul h4s.deriv).mul (h5s.mul (h5s.sub (isSmallFun_one hf)))).sub
    ((h4s.mul (h4s.sub (isSmallFun_one hf))).mul (h5s.mul h5s.deriv))

/-- Smallness of `smtMinor₃`. -/
theorem smtMinor₃_isSmallFun [CharZero K] {f a₄ a₅ : MeromorphicFun K}
    (h4s : IsSmallFun f (a₄ : WithTop (MeromorphicFun K)))
    (h5s : IsSmallFun f (a₅ : WithTop (MeromorphicFun K))) :
    IsSmallFun f (smtMinor₃ a₄ a₅ : WithTop (MeromorphicFun K)) := by
  unfold smtMinor₃
  exact ((h4s.mul h4s.deriv).mul h5s.deriv).sub (h4s.deriv.mul (h5s.mul h5s.deriv))

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] in
/-- Algebraic factorization of `smtDet f a₄ a₅` into logarithmic derivatives (with overall sign
`-1`, which does not affect vanishing or Gauss norms). -/
theorem smtDet_eq_factor {f a₄ a₅ : MeromorphicFun K}
    (hf0 : f ≠ 0) (hf1 : f - 1 ≠ 0)
    (h40 : a₄ ≠ 0) (h41 : a₄ - 1 ≠ 0)
    (h50 : a₅ ≠ 0) (h51 : a₅ - 1 ≠ 0) :
    smtDet f a₄ a₅ =
      -(f * (f - 1) * a₄ * (a₄ - 1) * a₅ * (a₅ - 1) *
        ((deriv a₄ / a₄ - deriv a₅ / a₅) * (deriv f / (f - 1) - deriv a₅ / (a₅ - 1)) -
          (deriv a₄ / (a₄ - 1) - deriv a₅ / (a₅ - 1)) * (deriv f / f - deriv a₅ / a₅))) := by
  unfold smtDet
  field_simp
  ring

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] in
/-- Row-reduced form of `smtDet f a₄ a₅` centered at any target `a` satisfying
`a = 0 ∨ a = 1 ∨ a = a₄ ∨ a = a₅`. -/
theorem smtDet_row_reduce (f a₄ a₅ a : MeromorphicFun K)
    (ha : a = 0 ∨ a = 1 ∨ a = a₄ ∨ a = a₅) :
    smtDet f a₄ a₅ =
      ((f - a) * (deriv f - deriv a) + deriv a * (f - a) + a * (deriv f - deriv a)) *
        smtMinor₁ a₄ a₅ -
      (deriv f - deriv a) * smtMinor₂ a₄ a₅ +
      ((f - a) ^ 2 + (2 * a - 1) * (f - a)) * smtMinor₃ a₄ a₅ := by
  have hvan : (a * deriv a) * smtMinor₁ a₄ a₅ - deriv a * smtMinor₂ a₄ a₅ +
      (a * (a - 1)) * smtMinor₃ a₄ a₅ = 0 := by
    unfold smtMinor₁ smtMinor₂ smtMinor₃
    rcases ha with rfl | rfl | rfl | rfl
    · simp
    · simp
    · ring
    · ring
  unfold smtDet smtMinor₁ smtMinor₂ smtMinor₃ at hvan ⊢
  linear_combination hvan

/-- Constant-ratio lemma in characteristic zero: if `u'/u = v'/v` for nonzero `u, v`, then
`u = c * v` for some nonzero constant `c : K`. -/
private theorem eq_const_mul_of_logDeriv_eq [CharZero K] {u v : MeromorphicFun K}
    (hu : u ≠ 0) (hv : v ≠ 0) (heq : deriv u / u = deriv v / v) :
    ∃ c : K, c ≠ 0 ∧ u = algebraMap K (MeromorphicFun K) c * v := by
  have hd : deriv (u / v) = 0 := by
    rw [deriv_div]
    have hnum : deriv u * v - u * deriv v = 0 := by
      rw [div_eq_div_iff hu hv] at heq
      linear_combination heq
    rw [hnum, zero_div]
  obtain ⟨c, hc⟩ := isConst_def.mp ((deriv_eq_zero_iff (u / v)).mp hd)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, div_eq_zero_iff] at hc
    exact hc.elim hu hv
  refine ⟨c, hc0, ?_⟩
  rw [← hc, div_mul_cancel₀ _ hv]

/-- In characteristic zero, `smtDet f a₄ a₅ ≠ 0` whenever `f` and `a₅` are nonconstant, `a₄, a₅`
are small with respect to `f`, and `a₄, a₅ ∉ {0, 1}` with `a₄ ≠ a₅`. -/
theorem smtDet_ne_zero [CharZero K] {f a₄ a₅ : MeromorphicFun K}
    (hf : ¬ f.IsConst) (h5nc : ¬ a₅.IsConst)
    (h4s : IsSmallFun f (a₄ : WithTop (MeromorphicFun K)))
    (h5s : IsSmallFun f (a₅ : WithTop (MeromorphicFun K)))
    (h40 : a₄ ≠ 0) (h41 : a₄ ≠ 1) (h50 : a₅ ≠ 0) (h51 : a₅ ≠ 1) (h45 : a₄ ≠ a₅) :
    smtDet f a₄ a₅ ≠ 0 := by
  intro hH0
  have hf0 : f ≠ 0 := fun h ↦ hf (h ▸ isConst_zero)
  have hf1 : f - 1 ≠ 0 := fun h ↦ hf (isConst_def.mpr ⟨1, by simpa using sub_eq_zero.mp h⟩)
  have h41' : a₄ - 1 ≠ 0 := sub_ne_zero.mpr h41
  have h51' : a₅ - 1 ≠ 0 := sub_ne_zero.mpr h51
  rw [smtDet_eq_factor hf0 hf1 h40 h41' h50 h51', neg_eq_zero] at hH0
  have hpref : f * (f - 1) * a₄ * (a₄ - 1) * a₅ * (a₅ - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf0 hf1) h40) h41') h50) h51'
  have hbr : (deriv a₄ / a₄ - deriv a₅ / a₅) * (deriv f / (f - 1) - deriv a₅ / (a₅ - 1)) -
      (deriv a₄ / (a₄ - 1) - deriv a₅ / (a₅ - 1)) * (deriv f / f - deriv a₅ / a₅) = 0 :=
    (mul_eq_zero.mp hH0).resolve_left hpref
  set A : MeromorphicFun K := deriv a₄ / a₄ - deriv a₅ / a₅
  set B : MeromorphicFun K := deriv a₄ / (a₄ - 1) - deriv a₅ / (a₅ - 1)
  have heq3 : A * (deriv f / (f - 1)) - B * (deriv f / f) =
      A * (deriv a₅ / (a₅ - 1)) - B * (deriv a₅ / a₅) := by
    linear_combination hbr
  by_cases hA : A = 0
  · rw [hA, zero_mul, zero_sub, zero_mul, zero_sub, neg_inj] at heq3
    have hmul : B * (deriv f / f - deriv a₅ / a₅) = 0 := by linear_combination heq3
    rcases mul_eq_zero.mp hmul with hB0 | hf5
    · have h1 : deriv a₄ / a₄ = deriv a₅ / a₅ := sub_eq_zero.mp hA
      have h2 : deriv (a₄ - 1) / (a₄ - 1) = deriv (a₅ - 1) / (a₅ - 1) := by
        simpa [deriv_sub, deriv_one] using sub_eq_zero.mp hB0
      obtain ⟨c₁, hc₁, ha4_1⟩ := eq_const_mul_of_logDeriv_eq h40 h50 h1
      obtain ⟨c₂, hc₂, ha4_2⟩ := eq_const_mul_of_logDeriv_eq h41' h51' h2
      have hc12 : c₁ ≠ c₂ := by
        rintro rfl
        have h1eq : (1 : MeromorphicFun K) = algebraMap K _ c₁ := by
          linear_combination ha4_1 - ha4_2
        have hc1_one : c₁ = 1 := by
          have : algebraMap K (MeromorphicFun K) 1 = algebraMap K (MeromorphicFun K) c₁ := by
            simpa using h1eq
          exact (algebraMap_inj.mp this).symm
        rw [hc1_one, map_one, one_mul] at ha4_1
        exact h45 ha4_1
      have hlin : algebraMap K (MeromorphicFun K) (c₁ - c₂) * a₅ =
          algebraMap K (MeromorphicFun K) (1 - c₂) := by
        rw [map_sub, map_sub, map_one]
        linear_combination ha4_2 - ha4_1
      have hsub0 : algebraMap K (MeromorphicFun K) (c₁ - c₂) ≠ 0 := by
        rw [ne_eq, ← map_zero (algebraMap K (MeromorphicFun K)), algebraMap_inj]
        exact sub_ne_zero.mpr hc12
      exact h5nc (isConst_def.mpr ⟨(1 - c₂) / (c₁ - c₂), by
        rw [map_div₀]
        exact (eq_div_iff hsub0).mpr (by rw [mul_comm]; exact hlin)⟩)
    · have h1 : deriv f / f = deriv a₅ / a₅ := sub_eq_zero.mp hf5
      obtain ⟨c, _, hfc⟩ := eq_const_mul_of_logDeriv_eq hf0 h50 h1
      have hfs : IsSmallFun f (f : WithTop (MeromorphicFun K)) := by
        have h := (isSmallFun_algebraMap hf c).mul h5s
        rwa [← hfc] at h
      exact not_isSmallFun_self hf hfs
  · by_cases hB : B = 0
    · rw [hB, zero_mul, sub_zero, zero_mul, sub_zero] at heq3
      have hmul : A * (deriv f / (f - 1) - deriv a₅ / (a₅ - 1)) = 0 := by
        linear_combination heq3
      have hf5 : deriv f / (f - 1) = deriv a₅ / (a₅ - 1) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hA)
      have h1 : deriv (f - 1) / (f - 1) = deriv (a₅ - 1) / (a₅ - 1) := by
        simpa [deriv_sub, deriv_one] using hf5
      obtain ⟨c, _, hfc⟩ := eq_const_mul_of_logDeriv_eq hf1 h51' h1
      have hfeq : f = algebraMap K (MeromorphicFun K) c * (a₅ - 1) + 1 := by
        linear_combination hfc
      have hfs : IsSmallFun f (f : WithTop (MeromorphicFun K)) := by
        have h := ((isSmallFun_algebraMap hf c).mul (h5s.sub (isSmallFun_one hf))).add
          (isSmallFun_one hf)
        rwa [← hfeq] at h
      exact not_isSmallFun_self hf hfs
    · by_cases hAB : A = B
      · rw [hAB] at heq3
        have hmul : B * ((deriv f / (f - 1) - deriv f / f) -
            (deriv a₅ / (a₅ - 1) - deriv a₅ / a₅)) = 0 := by
          linear_combination heq3
        have hld : deriv f / (f - 1) - deriv f / f =
            deriv a₅ / (a₅ - 1) - deriv a₅ / a₅ :=
          sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hB)
        have hld' : deriv ((f - 1) / f) / ((f - 1) / f) =
            deriv ((a₅ - 1) / a₅) / ((a₅ - 1) / a₅) := by
          rw [deriv_div, deriv_div, deriv_sub, deriv_sub, deriv_one, sub_zero, sub_zero]
          have hstep1 : (deriv f * f - (f - 1) * deriv f) / f ^ 2 / ((f - 1) / f) =
              deriv f / (f - 1) - deriv f / f := by
            field_simp
          have hstep2 : (deriv a₅ * a₅ - (a₅ - 1) * deriv a₅) / a₅ ^ 2 / ((a₅ - 1) / a₅) =
              deriv a₅ / (a₅ - 1) - deriv a₅ / a₅ := by
            field_simp
          rw [hstep1, hstep2, hld]
        obtain ⟨C, _, hrat⟩ := eq_const_mul_of_logDeriv_eq (div_ne_zero hf1 hf0)
          (div_ne_zero h51' h50) hld'
        have hinvf : f⁻¹ = 1 - algebraMap K (MeromorphicFun K) C * ((a₅ - 1) / a₅) := by
          have h1 : (f - 1) / f = 1 - f⁻¹ := by field_simp
          rw [h1] at hrat
          linear_combination -hrat
        have hinv_sm : IsSmallFun f ((f⁻¹ : MeromorphicFun K) : WithTop (MeromorphicFun K)) := by
          rw [hinvf]
          exact (isSmallFun_one hf).sub
            ((isSmallFun_algebraMap hf C).mul ((h5s.sub (isSmallFun_one hf)).div hf h5s))
        have hfs : IsSmallFun f (f : WithTop (MeromorphicFun K)) := by
          simpa [inv_inv] using hinv_sm.inv hf
        exact not_isSmallFun_self hf hfs
      · have hAB' : A - B ≠ 0 := sub_ne_zero.mpr hAB
        set R : MeromorphicFun K := A * (deriv a₅ / (a₅ - 1)) - B * (deriv a₅ / a₅)
        have hA_sm : IsSmallFun f (A : WithTop (MeromorphicFun K)) :=
          (h4s.deriv.div hf h4s).sub (h5s.deriv.div hf h5s)
        have hB_sm : IsSmallFun f (B : WithTop (MeromorphicFun K)) :=
          (h4s.deriv.div hf (h4s.sub (isSmallFun_one hf))).sub
            (h5s.deriv.div hf (h5s.sub (isSmallFun_one hf)))
        have hAB_sm : IsSmallFun f ((A - B : MeromorphicFun K) : WithTop (MeromorphicFun K)) :=
          hA_sm.sub hB_sm
        have hR_sm : IsSmallFun f (R : WithTop (MeromorphicFun K)) :=
          (hA_sm.mul (h5s.deriv.div hf (h5s.sub (isSmallFun_one hf)))).sub
            (hB_sm.mul (h5s.deriv.div hf h5s))
        have hpt : ∀ z : K,
            ((if poleOrder f z = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) +
            ((if poleOrder f⁻¹ z = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) +
            ((if poleOrder (f - 1)⁻¹ z = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) ≤
            (if poleOrder A z = 0 then 0 else 1 : ℕ) +
            (if poleOrder A⁻¹ z = 0 then 0 else 1 : ℕ) +
            (if poleOrder B z = 0 then 0 else 1 : ℕ) +
            (if poleOrder B⁻¹ z = 0 then 0 else 1 : ℕ) +
            (if poleOrder (A - B) z = 0 then 0 else 1 : ℕ) +
            (if poleOrder (A - B)⁻¹ z = 0 then 0 else 1 : ℕ) +
            (if poleOrder R z = 0 then 0 else 1 : ℕ) := by
          intro z
          by_cases hbad : poleOrder A z = 0 ∧ poleOrder A⁻¹ z = 0 ∧
              poleOrder B z = 0 ∧ poleOrder B⁻¹ z = 0 ∧
              poleOrder (A - B) z = 0 ∧ poleOrder (A - B)⁻¹ z = 0 ∧
              poleOrder R z = 0
          · rcases hbad with ⟨hAp, hAz, hBp, hBz, hABp, hABz, hRp⟩
            have hAdiv : divOrder A z = 0 := by
              rw [divOrder_eq_zeroOrder_sub_poleOrder, ← poleOrder_inv, hAz, hAp]; rfl
            have hBdiv : divOrder B z = 0 := by
              rw [divOrder_eq_zeroOrder_sub_poleOrder, ← poleOrder_inv, hBz, hBp]; rfl
            have hABdiv : divOrder (A - B) z = 0 := by
              rw [divOrder_eq_zeroOrder_sub_poleOrder, ← poleOrder_inv, hABz, hABp]; rfl
            have hno1 : poleOrder (f - 1)⁻¹ z = 0 := by
              by_contra h1p
              have h1pos : 0 < zeroOrder (f - 1) z := by
                rw [← poleOrder_inv]; exact Nat.pos_of_ne_zero h1p
              have hf1_div : 0 < divOrder (f - 1) z := by rw [zeroOrder_def] at h1pos; omega
              have hf_div0 : divOrder f z = 0 := by
                have hsum : f = (f - 1) + 1 := by ring
                rw [hsum, divOrder_add_eq_min hf1 one_ne_zero z (by rw [divOrder_one]; omega),
                  divOrder_one, min_eq_right hf1_div.le]
              have hterm1 : poleOrder (A * (deriv f / (f - 1))) z = 1 := by
                have hld : deriv f / (f - 1) = deriv (f - 1) / (f - 1) := by
                  rw [deriv_sub, deriv_one, sub_zero]
                have hld_p : poleOrder (deriv f / (f - 1)) z = 1 := by
                  rw [hld, poleOrder_deriv_div_self, ite_eq_right hf1_div.ne']
                have hld0 : deriv f / (f - 1) ≠ 0 := by
                  rintro h0; rw [h0, poleOrder_zero] at hld_p; omega
                have hdiv1 : divOrder (A * (deriv f / (f - 1))) z = -1 := by
                  rw [divOrder_mul hA hld0 z, hAdiv, zero_add]
                  have := zeroOrder_eq_zero_or_poleOrder_eq_zero (deriv f / (f - 1)) z
                  have hz0 : zeroOrder (deriv f / (f - 1)) z = 0 := this.resolve_right (by omega)
                  rw [divOrder_eq_zeroOrder_sub_poleOrder, hz0, hld_p]; rfl
                rw [poleOrder_def, hdiv1]; rfl
              have hterm2 : poleOrder (B * (deriv f / f)) z = 0 := by
                have hld_p : poleOrder (deriv f / f) z = 0 := by
                  rw [poleOrder_deriv_div_self, ite_eq_left hf_div0]
                exact Nat.eq_zero_of_le_zero ((poleOrder_mul_le B (deriv f / f) z).trans
                  (by rw [hBp, hld_p]))
              have hR_eq : A * (deriv f / (f - 1)) = R + B * (deriv f / f) := by
                linear_combination heq3
              have hle := poleOrder_add_le_max R (B * (deriv f / f)) z
              rw [← hR_eq, hterm1, hRp, hterm2] at hle
              omega
            have hno0 : poleOrder f⁻¹ z = 0 := by
              by_contra h0p
              have h0pos : 0 < zeroOrder f z := by
                rw [← poleOrder_inv]; exact Nat.pos_of_ne_zero h0p
              have hf_div : 0 < divOrder f z := by rw [zeroOrder_def] at h0pos; omega
              have hf1_div0 : divOrder (f - 1) z = 0 := by
                rw [divOrder_sub_eq_min hf0 one_ne_zero z (by rw [divOrder_one]; omega),
                  divOrder_one, min_eq_right hf_div.le]
              have hterm2 : poleOrder (B * (deriv f / f)) z = 1 := by
                have hld_p : poleOrder (deriv f / f) z = 1 := by
                  rw [poleOrder_deriv_div_self, ite_eq_right hf_div.ne']
                have hld0 : deriv f / f ≠ 0 := by
                  rintro h0; rw [h0, poleOrder_zero] at hld_p; omega
                have hdiv2 : divOrder (B * (deriv f / f)) z = -1 := by
                  rw [divOrder_mul hB hld0 z, hBdiv, zero_add]
                  have := zeroOrder_eq_zero_or_poleOrder_eq_zero (deriv f / f) z
                  have hz0 : zeroOrder (deriv f / f) z = 0 := this.resolve_right (by omega)
                  rw [divOrder_eq_zeroOrder_sub_poleOrder, hz0, hld_p]; rfl
                rw [poleOrder_def, hdiv2]; rfl
              have hterm1 : poleOrder (A * (deriv f / (f - 1))) z = 0 := by
                have hld : deriv f / (f - 1) = deriv (f - 1) / (f - 1) := by
                  rw [deriv_sub, deriv_one, sub_zero]
                have hld_p : poleOrder (deriv f / (f - 1)) z = 0 := by
                  rw [hld, poleOrder_deriv_div_self, ite_eq_left hf1_div0]
                exact Nat.eq_zero_of_le_zero ((poleOrder_mul_le A (deriv f / (f - 1)) z).trans
                  (by rw [hAp, hld_p]))
              have hR_eq : B * (deriv f / f) = A * (deriv f / (f - 1)) - R := by
                linear_combination -heq3
              have hle := poleOrder_sub_le_max (A * (deriv f / (f - 1))) R z
              rw [← hR_eq, hterm2, hterm1, hRp] at hle
              omega
            have hnoinf : poleOrder f z = 0 := by
              by_contra hinfp
              have hinfpos : 0 < poleOrder f z := Nat.pos_of_ne_zero hinfp
              have hf_div : divOrder f z < 0 := by rw [poleOrder_def] at hinfpos; omega
              have hdiff_id : A * (deriv f / (f - 1)) - B * (deriv f / f) =
                  (A - B) * (deriv f / f) + A * (deriv f / (f * (f - 1))) := by
                field_simp
                ring
              have hterm1 : poleOrder ((A - B) * (deriv f / f)) z = 1 := by
                have hld_p : poleOrder (deriv f / f) z = 1 := by
                  rw [poleOrder_deriv_div_self, ite_eq_right hf_div.ne]
                have hld0 : deriv f / f ≠ 0 := by
                  rintro h0; rw [h0, poleOrder_zero] at hld_p; omega
                have hdiv1 : divOrder ((A - B) * (deriv f / f)) z = -1 := by
                  rw [divOrder_mul hAB' hld0 z, hABdiv, zero_add]
                  have := zeroOrder_eq_zero_or_poleOrder_eq_zero (deriv f / f) z
                  have hz0 : zeroOrder (deriv f / f) z = 0 := this.resolve_right (by omega)
                  rw [divOrder_eq_zeroOrder_sub_poleOrder, hz0, hld_p]; rfl
                rw [poleOrder_def, hdiv1]; rfl
              have hterm2 : poleOrder (A * (deriv f / (f * (f - 1)))) z = 0 := by
                have hf1_div : divOrder (f - 1) z = divOrder f z := by
                  rw [divOrder_sub_eq_min hf0 one_ne_zero z (by rw [divOrder_one]; omega),
                    divOrder_one, min_eq_left hf_div.le]
                have hdf_div : divOrder (deriv f) z = divOrder f z - 1 :=
                  divOrder_deriv_of_ne_zero hf0 hf_div.ne
                have hdf0 : deriv f ≠ 0 := fun hd0 ↦ hf ((deriv_eq_zero_iff f).mp hd0)
                have hq_div : 0 ≤ divOrder (deriv f / (f * (f - 1))) z := by
                  rw [divOrder_div hdf0 (mul_ne_zero hf0 hf1) z, divOrder_mul hf0 hf1 z,
                    hdf_div, hf1_div]
                  omega
                have hqp : poleOrder (deriv f / (f * (f - 1))) z = 0 := by
                  rw [poleOrder_def]; omega
                exact Nat.eq_zero_of_le_zero ((poleOrder_mul_le A _ z).trans
                  (by rw [hAp, hqp]))
              have hR_eq : (A - B) * (deriv f / f) = R - A * (deriv f / (f * (f - 1))) := by
                linear_combination heq3 - hdiff_id
              have hle := poleOrder_sub_le_max R (A * (deriv f / (f * (f - 1)))) z
              rw [← hR_eq, hterm1, hRp, hterm2] at hle
              omega
            simp only [hnoinf, hno0, hno1, ↓reduceIte, Nat.cast_zero, add_zero]
            positivity
          · have hLle1 : ((if poleOrder f z = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) +
                ((if poleOrder f⁻¹ z = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) +
                ((if poleOrder (f - 1)⁻¹ z = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) ≤ 1 := by
              have hnot_inf0 : ¬ (0 < poleOrder f z ∧ 0 < poleOrder f⁻¹ z) := by
                rintro ⟨hp, hz⟩
                rw [poleOrder_inv] at hz
                rcases zeroOrder_eq_zero_or_poleOrder_eq_zero f z with h | h <;> omega
              have hnot_inf1 : ¬ (0 < poleOrder f z ∧ 0 < poleOrder (f - 1)⁻¹ z) := by
                rintro ⟨hp, h1⟩
                rw [poleOrder_inv] at h1
                have hf_neg : divOrder f z < 0 := by rw [poleOrder_def] at hp; omega
                have hf1_pos : 0 < divOrder (f - 1) z := by rw [zeroOrder_def] at h1; omega
                have heq := divOrder_sub_eq_min hf0 one_ne_zero z (by rw [divOrder_one]; omega)
                rw [divOrder_one, min_eq_left hf_neg.le] at heq
                omega
              have hnot_01 : ¬ (0 < poleOrder f⁻¹ z ∧ 0 < poleOrder (f - 1)⁻¹ z) := by
                rintro ⟨h0, h1⟩
                rw [poleOrder_inv] at h0 h1
                have hf_pos : 0 < divOrder f z := by rw [zeroOrder_def] at h0; omega
                have hf1_pos : 0 < divOrder (f - 1) z := by rw [zeroOrder_def] at h1; omega
                have heq := divOrder_sub_eq_min hf0 one_ne_zero z (by rw [divOrder_one]; omega)
                rw [divOrder_one, min_eq_right hf_pos.le] at heq
                omega
              by_cases h1 : poleOrder f z = 0 <;>
                by_cases h2 : poleOrder f⁻¹ z = 0 <;>
                by_cases h3 : poleOrder (f - 1)⁻¹ z = 0
              · simp only [h1, h2, h3, ↓reduceIte, Nat.cast_zero, add_zero]; norm_num
              · simp only [h1, h2, h3, ↓reduceIte, Nat.cast_zero, Nat.cast_one, zero_add]; norm_num
              · simp only [h1, h2, h3, ↓reduceIte, Nat.cast_zero, Nat.cast_one, zero_add, add_zero]
                norm_num
              · exact absurd ⟨Nat.pos_of_ne_zero h2, Nat.pos_of_ne_zero h3⟩ hnot_01
              · simp only [h1, h2, h3, ↓reduceIte, Nat.cast_zero, Nat.cast_one, add_zero]; norm_num
              · exact absurd ⟨Nat.pos_of_ne_zero h1, Nat.pos_of_ne_zero h3⟩ hnot_inf1
              · exact absurd ⟨Nat.pos_of_ne_zero h1, Nat.pos_of_ne_zero h2⟩ hnot_inf0
              · exact absurd ⟨Nat.pos_of_ne_zero h1, Nat.pos_of_ne_zero h2⟩ hnot_inf0
            have hRge1 : (1 : ℝ) ≤
                (if poleOrder A z = 0 then 0 else 1 : ℕ) +
                (if poleOrder A⁻¹ z = 0 then 0 else 1 : ℕ) +
                (if poleOrder B z = 0 then 0 else 1 : ℕ) +
                (if poleOrder B⁻¹ z = 0 then 0 else 1 : ℕ) +
                (if poleOrder (A - B) z = 0 then 0 else 1 : ℕ) +
                (if poleOrder (A - B)⁻¹ z = 0 then 0 else 1 : ℕ) +
                (if poleOrder R z = 0 then 0 else 1 : ℕ) := by
              have hnn : ∀ n : ℕ, (0 : ℝ) ≤ n := Nat.cast_nonneg
              by_cases h1 : poleOrder A z = 0
              · by_cases h2 : poleOrder A⁻¹ z = 0
                · by_cases h3 : poleOrder B z = 0
                  · by_cases h4 : poleOrder B⁻¹ z = 0
                    · by_cases h5 : poleOrder (A - B) z = 0
                      · by_cases h6 : poleOrder (A - B)⁻¹ z = 0
                        · have h7 : poleOrder R z ≠ 0 := fun h7 ↦
                            hbad ⟨h1, h2, h3, h4, h5, h6, h7⟩
                          simp only [h7, ↓reduceIte, Nat.cast_one]
                          linarith [hnn (if poleOrder A z = 0 then 0 else 1),
                            hnn (if poleOrder A⁻¹ z = 0 then 0 else 1),
                            hnn (if poleOrder B z = 0 then 0 else 1),
                            hnn (if poleOrder B⁻¹ z = 0 then 0 else 1),
                            hnn (if poleOrder (A - B) z = 0 then 0 else 1),
                            hnn (if poleOrder (A - B)⁻¹ z = 0 then 0 else 1)]
                        · simp only [h6, ↓reduceIte, Nat.cast_one]
                          linarith [hnn (if poleOrder A z = 0 then 0 else 1),
                            hnn (if poleOrder A⁻¹ z = 0 then 0 else 1),
                            hnn (if poleOrder B z = 0 then 0 else 1),
                            hnn (if poleOrder B⁻¹ z = 0 then 0 else 1),
                            hnn (if poleOrder (A - B) z = 0 then 0 else 1),
                            hnn (if poleOrder R z = 0 then 0 else 1)]
                      · simp only [h5, ↓reduceIte, Nat.cast_one]
                        linarith [hnn (if poleOrder A z = 0 then 0 else 1),
                          hnn (if poleOrder A⁻¹ z = 0 then 0 else 1),
                          hnn (if poleOrder B z = 0 then 0 else 1),
                          hnn (if poleOrder B⁻¹ z = 0 then 0 else 1),
                          hnn (if poleOrder (A - B)⁻¹ z = 0 then 0 else 1),
                          hnn (if poleOrder R z = 0 then 0 else 1)]
                    · simp only [h4, ↓reduceIte, Nat.cast_one]
                      linarith [hnn (if poleOrder A z = 0 then 0 else 1),
                        hnn (if poleOrder A⁻¹ z = 0 then 0 else 1),
                        hnn (if poleOrder B z = 0 then 0 else 1),
                        hnn (if poleOrder (A - B) z = 0 then 0 else 1),
                        hnn (if poleOrder (A - B)⁻¹ z = 0 then 0 else 1),
                        hnn (if poleOrder R z = 0 then 0 else 1)]
                  · simp only [h3, ↓reduceIte, Nat.cast_one]
                    linarith [hnn (if poleOrder A z = 0 then 0 else 1),
                      hnn (if poleOrder A⁻¹ z = 0 then 0 else 1),
                      hnn (if poleOrder B⁻¹ z = 0 then 0 else 1),
                      hnn (if poleOrder (A - B) z = 0 then 0 else 1),
                      hnn (if poleOrder (A - B)⁻¹ z = 0 then 0 else 1),
                      hnn (if poleOrder R z = 0 then 0 else 1)]
                · simp only [h2, ↓reduceIte, Nat.cast_one]
                  linarith [hnn (if poleOrder A z = 0 then 0 else 1),
                    hnn (if poleOrder B z = 0 then 0 else 1),
                    hnn (if poleOrder B⁻¹ z = 0 then 0 else 1),
                    hnn (if poleOrder (A - B) z = 0 then 0 else 1),
                    hnn (if poleOrder (A - B)⁻¹ z = 0 then 0 else 1),
                    hnn (if poleOrder R z = 0 then 0 else 1)]
              · simp only [h1, ↓reduceIte, Nat.cast_one]
                linarith [hnn (if poleOrder A⁻¹ z = 0 then 0 else 1),
                  hnn (if poleOrder B z = 0 then 0 else 1),
                  hnn (if poleOrder B⁻¹ z = 0 then 0 else 1),
                  hnn (if poleOrder (A - B) z = 0 then 0 else 1),
                  hnn (if poleOrder (A - B)⁻¹ z = 0 then 0 else 1),
                  hnn (if poleOrder R z = 0 then 0 else 1)]
            linarith
        let red : ℕ → ℕ := fun m ↦ if m = 0 then 0 else 1
        let lhsU : Fin 3 → MeromorphicFun K
          | 0 => f
          | 1 => f⁻¹
          | 2 => (f - 1)⁻¹
        let rhsU : Fin 7 → MeromorphicFun K
          | 0 => A
          | 1 => A⁻¹
          | 2 => B
          | 3 => B⁻¹
          | 4 => A - B
          | 5 => (A - B)⁻¹
          | 6 => R
        have hint : ∀ {r : ℝ}, 1 ≤ r →
            reducedValence f r + reducedValence f⁻¹ r + reducedValence (f - 1)⁻¹ r ≤
              ∑ j : Fin 7, reducedValence (rhsU j) r := by
          intro r hr
          have h := sum_weightedValence_le_of_pointwise
            (s := (Finset.univ : Finset (Fin 3))) (t := (Finset.univ : Finset (Fin 7)))
            (a := fun _ ↦ 1) (w := fun _ ↦ red) (u := lhsU)
            (b := fun _ ↦ 1) (v := fun _ ↦ red) (f := rhsU)
            (fun _ _ ↦ by simp [red]) (fun _ _ ↦ by simp [red])
            (fun z ↦ by
              simp only [Fin.sum_univ_three, Fin.sum_univ_seven, one_mul, red, lhsU, rhsU]
              exact hpt z) hr
          simp only [Fin.sum_univ_three, one_mul, lhsU, red, ← reducedValence_def] at h
          exact h
        have hS_rhs : IsSmallError f (fun r ↦ ∑ j : Fin 7, reducedValence (rhsU j) r) := by
          refine IsSmallError.sum Finset.univ _ fun j _ ↦ ?_
          fin_cases j
          · exact hA_sm.reducedValence
          · exact (hA_sm.inv hf).reducedValence
          · exact hB_sm.reducedValence
          · exact (hB_sm.inv hf).reducedValence
          · exact hAB_sm.reducedValence
          · exact (hAB_sm.inv hf).reducedValence
          · exact hR_sm.reducedValence
        let c3 : Fin 3 → WithTop K
          | 0 => ⊤
          | 1 => (0 : K)
          | 2 => (1 : K)
        have hc3_inj : Function.Injective c3 := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [c3] at hij ⊢
        obtain ⟨C, hSMT⟩ := second_main_theorem_withTop c3 hc3_inj hf
        have hS_tot : IsSmallError f
            (fun r ↦ (∑ j : Fin 7, reducedValence (rhsU j) r) + C) :=
          hS_rhs.add (isSmallError_const hf C)
        refine false_of_mul_characteristic_le_isSmallError hf zero_lt_one hS_tot ?_
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
        have h1 := hSMT hr
        simp only [Fin.sum_univ_three, c3, WithTop.map_top, WithTop.map_coe, map_zero, map_one,
          targetReducedValence_top, targetReducedValence_coe, sub_zero] at h1
        have h2 := hint hr
        have hlog0 : 0 ≤ Real.log r := Real.log_nonneg hr
        norm_num at h1
        linarith

end DeterminantAuxiliary

end Papers.arxiv_2111_08917

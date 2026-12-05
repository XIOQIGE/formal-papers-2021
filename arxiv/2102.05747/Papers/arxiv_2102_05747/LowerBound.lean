module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Hoeksma, Matthew Maat, "A better
   lower bound for Lower-Left Anchored Rectangle Packing", arXiv:2102.05747,
   https://arxiv.org/abs/2102.05747. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05747.Symmetry
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous-`β` Integration, Certified Arithmetic, and Theorem 3.6

This module completes the lower-bound analysis of Section 3 and Appendix A of `arXiv:2102.05747`
(`main.tex:671-704` & `878-946`):

- Single-`β` area lower bound (`tilePacking_area_ge_single_beta`, `main.tex:676-679`).
- Appendix A discrete multi-`β` Abel-summation lower bound (`tilePacking_area_ge_discrete_beta`,
  `main.tex:904-912`).
- Continuous-`β` integral lower bound **Equation (2)** (`tilePacking_area_ge_integral`,
  ``, `main.tex:687-692` & Appendix A).
- Analytic Stieltjes continued-fraction upper bound on the exponential integral
  `E₁(β₀) = ∫ β in Ioi β₀, 1 / (β * exp β)` (`expIntegral_le_stieltjes`).
- Certified rational evaluation at `(β₀, λ, α) = (8.6142, 0.44581, 0.76975)` proving
  **Theorem 3.6** (`theorem_lowerbound`, ``, `main.tex:700-703`):
  `GreedyPacking` with coordinate-sum ordering always produces an LLARP of area at least `0.10390`,
  together with the immediate `0.10390` approximation-ratio corollary (`main.tex:715-717`).

## Main definitions

- `areaBoundCoeff`: the `(λ, α)` prefactor in Equations (1) and (2).

## Main results

- `tilePacking_area_ge_single_beta`: single-`β` lower bound (`main.tex:676-679`).
- `tilePacking_area_ge_discrete_beta`: Appendix A discrete multi-`β` bound (`main.tex:904-912`).
- `tilePacking_area_ge_integral`: Equation (2) (``, `main.tex:687-692`).
- `theorem_lowerbound`: Theorem 3.6 (``, `main.tex:700-703`).
- `greedyPacking_approxRatio_ge`: approximation ratio lower bound `≥ 0.10390` (`main.tex:715-717`).
-/

namespace Papers.arxiv_2102_05747

open Filter MeasureTheory Set Topology

public section

/-- The `(λ, α)` prefactor in Equations (1) and (2) (`main.tex:667-668` & `688-689`). -/
noncomputable def areaBoundCoeff (lam α : ℝ) : ℝ :=
  ((1 + 2 * α - 2 * lam) * (2 * (1 + α) ^ 2 + lam * (2 + α)) * Real.exp (3 + 2 * α)) /
    (4 * lam * (α - lam) * (1 + α) ^ 2)

/-- `areaBoundF` factors as `areaBoundCoeff lam α * (β / Real.exp β)`. -/
theorem areaBoundF_eq_coeff_mul (β lam α : ℝ) :
    areaBoundF β lam α = areaBoundCoeff lam α * (β / Real.exp β) := by
  rw [areaBoundF_eq]; rfl

private theorem areaBoundCoeff_pos {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hlamα : lam < α) : 0 < areaBoundCoeff lam α := by
  unfold areaBoundCoeff
  have h1 : 0 < 1 + 2 * α - 2 * lam := by linarith
  have h2 : 0 < 2 * (1 + α) ^ 2 + lam * (2 + α) := by positivity
  have h3 : 0 < α - lam := by linarith
  have h4 : 0 < 1 + α := by linarith
  have h5 : 0 < Real.exp (3 + 2 * α) := Real.exp_pos _
  positivity

private theorem tileMaxRectArea_nonneg {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) :
    0 ≤ tileMaxRectArea hord k := by
  obtain ⟨r, _, hr⟩ := exists_max_tileRect hord k
  exact hr ▸ r.area_nonneg

private theorem tileMaxRectArea_pos_of_area_pos {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) (ha : 0 < tileArea order k) :
    0 < tileMaxRectArea hord k := by
  have hlt : order[k.1].1 < 1 ∧ order[k.1].2 < 1 := by
    by_contra h
    have h0 := tileArea_eq_zero_of_boundary order k h
    linarith
  rw [tileMaxRectArea_eq_staircase hord k hlt.1 hlt.2]
  set st := tileStaircase hord k hlt.1 hlt.2
  have hle := st.stepRect_le_maxRectArea ⟨0, st.hm⟩
  have hxpos : 0 < st.xs (⟨0, st.hm⟩ : Fin st.m).succ - st.x0 := by
    rw [← st.hx0]
    exact sub_pos.mpr (st.hxs (Fin.mk_lt_mk.mpr Nat.one_pos))
  have hypos : 0 < st.ys ⟨0, st.hm⟩ - st.y0 := sub_pos.mpr (st.hy0 ⟨0, st.hm⟩)
  exact lt_of_lt_of_le (mul_pos hxpos hypos) hle

/-! ### Single-`β` and Appendix A Discrete Multi-`β` Bounds -/

/-- Single-`β` area lower bound for `TilePacking` (`main.tex:676-679`):
`area(R_T) ≥ (1 - F(β, λ, α)) / β`. -/
theorem tilePacking_area_ge_single_beta {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {R_T : LLARP S} (hT : IsTilePacking S order hord R_T)
    {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hlamα : lam < α) (hβ : 3 + 2 * α ≤ β) :
    (1 - areaBoundF β lam α) / β ≤ R_T.totalArea := by
  classical
  have hβ_pos : 0 < β := by linarith
  rw [hT.totalArea_eq]
  have htile : ∀ k : Fin order.length,
      (if k ∈ betaTiles hord β then 0 else tileArea order k / β) ≤ tileMaxRectArea hord k := by
    intro k
    split_ifs with hk
    · exact tileMaxRectArea_nonneg hord k
    · have hnot : ¬IsBetaTile hord k β := fun hb ↦ hk ((mem_betaTiles_iff hord β k).mpr hb)
      rw [isBetaTile_iff] at hnot
      exact le_of_not_gt hnot
  have hsum_le : (∑ k : Fin order.length,
      if k ∈ betaTiles hord β then 0 else tileArea order k / β) ≤
      ∑ k : Fin order.length, tileMaxRectArea hord k :=
    Finset.sum_le_sum fun k _ ↦ htile k
  have hsplit : (∑ k : Fin order.length, tileArea order k / β) =
      (∑ k ∈ betaTiles hord β, tileArea order k / β) +
      (∑ k : Fin order.length, if k ∈ betaTiles hord β then 0 else tileArea order k / β) := by
    have hmem_sum : (∑ k ∈ betaTiles hord β, tileArea order k / β) =
        ∑ k : Fin order.length, if k ∈ betaTiles hord β then tileArea order k / β else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp
    rw [hmem_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  have htot : (∑ k : Fin order.length, tileArea order k / β) = 1 / β := by
    rw [← Finset.sum_div, sum_tileArea_eq_one hord.isPointOrder]
  have hbeta_sum : (∑ k ∈ betaTiles hord β, tileArea order k / β) =
      (∑ k ∈ betaTiles hord β, tileArea order k) / β := (Finset.sum_div _ _ _).symm
  have hF := betaTileArea_le_F hord hα hlam hlamα hβ
  have hdiv : (∑ k ∈ betaTiles hord β, tileArea order k) / β ≤ areaBoundF β lam α / β :=
    div_le_div_of_nonneg_right hF hβ_pos.le
  have heq : (1 - areaBoundF β lam α) / β = 1 / β - areaBoundF β lam α / β := by ring
  linarith

/-- Appendix A discrete multi-`β` lower bound (`main.tex:904-912`): for any strictly increasing
sequence `3 + 2α ≤ β_0 < β_1 < ... < β_m`,
`area(R_T) ≥ (1 - F(β_0)) / β_0 + ∑_{i=1}^m (F(β_{i-1}) - F(β_i)) / β_i`. -/
theorem tilePacking_area_ge_discrete_beta {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {R_T : LLARP S} (hT : IsTilePacking S order hord R_T)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hlamα : lam < α)
    {m : ℕ} (βs : Fin (m + 1) → ℝ) (hmono : StrictMono βs) (hβ0 : 3 + 2 * α ≤ βs 0) :
    (1 - areaBoundF (βs 0) lam α) / βs 0 +
      ∑ i : Fin m, (areaBoundF (βs i.castSucc) lam α - areaBoundF (βs i.succ) lam α) /
        βs i.succ ≤ R_T.totalArea := by
  classical
  have hβ_ge : ∀ j : Fin (m + 1), 3 + 2 * α ≤ βs j := fun j ↦
    le_trans hβ0 (hmono.monotone (Fin.zero_le j))
  have hβ_pos : ∀ j : Fin (m + 1), 0 < βs j := fun j ↦ by linarith [hβ_ge j]
  let B (j : Fin (m + 1)) : ℝ := ∑ k ∈ betaTiles hord (βs j), tileArea order k
  -- Step 1: pointwise Abel identity in `B_j` vs `F_j` (since `B_j ≤ F_j` and `1/βs` decreases).
  have habel : ∀ f : Fin (m + 1) → ℝ,
      (1 - f 0) / βs 0 + ∑ i : Fin m, (f i.castSucc - f i.succ) / βs i.succ =
        1 / βs 0 - ∑ i : Fin m, f i.castSucc * (1 / βs i.castSucc - 1 / βs i.succ) -
          f (Fin.last m) / βs (Fin.last m) := by
    intro f
    have htel : ∀ n : ℕ, ∀ (g : Fin (n + 1) → ℝ) (b : Fin (n + 1) → ℝ),
        (∀ j, b j ≠ 0) →
        -(g 0 / b 0) + ∑ i : Fin n, (g i.castSucc - g i.succ) / b i.succ =
          -(∑ i : Fin n, g i.castSucc * (1 / b i.castSucc - 1 / b i.succ)) -
            g (Fin.last n) / b (Fin.last n) := by
      intro n
      induction n with
      | zero => intro g b _; simp [Fin.last]
      | succ n ih =>
          intro g b hb
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have hsub := ih (fun j ↦ g j.castSucc) (fun j ↦ b j.castSucc) (fun j ↦ hb j.castSucc)
          have hcongr1 : (∑ i : Fin n, (g i.castSucc.castSucc - g i.castSucc.succ) /
              b i.castSucc.succ) =
              ∑ i : Fin n, (g i.castSucc.castSucc - g i.succ.castSucc) / b i.succ.castSucc :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
          have hcongr2 : (∑ i : Fin n, g i.castSucc.castSucc *
              (1 / b i.castSucc.castSucc - 1 / b i.castSucc.succ)) =
              ∑ i : Fin n, g i.castSucc.castSucc *
                (1 / b i.castSucc.castSucc - 1 / b i.succ.castSucc) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
          rw [hcongr1, hcongr2]
          have hlast_eq : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
          have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
          rw [hlast_eq]
          have h1 : b (Fin.last n).castSucc ≠ 0 := hb _
          have h2 : b (Fin.last (n + 1)) ≠ 0 := hb _
          have h3 : -(g 0 / b 0) + ∑ i : Fin n,
              (g i.castSucc.castSucc - g i.succ.castSucc) / b i.succ.castSucc =
              -(∑ i : Fin n, g i.castSucc.castSucc *
                (1 / b i.castSucc.castSucc - 1 / b i.succ.castSucc)) -
                g (Fin.last n).castSucc / b (Fin.last n).castSucc := by
            simpa [h0] using hsub
          have halg : -(g (Fin.last n).castSucc / b (Fin.last n).castSucc) +
              (g (Fin.last n).castSucc - g (Fin.last (n + 1))) / b (Fin.last (n + 1)) =
              -(g (Fin.last n).castSucc *
                (1 / b (Fin.last n).castSucc - 1 / b (Fin.last (n + 1)))) -
                g (Fin.last (n + 1)) / b (Fin.last (n + 1)) := by
            field_simp; ring
          linarith
    have h := htel m f βs (fun j ↦ (hβ_pos j).ne')
    have hsplit0 : (1 - f 0) / βs 0 = 1 / βs 0 - f 0 / βs 0 := by ring
    linarith
  have hBF : (1 - areaBoundF (βs 0) lam α) / βs 0 +
      ∑ i : Fin m, (areaBoundF (βs i.castSucc) lam α - areaBoundF (βs i.succ) lam α) / βs i.succ ≤
      (1 - B 0) / βs 0 + ∑ i : Fin m, (B i.castSucc - B i.succ) / βs i.succ := by
    rw [habel (fun j ↦ areaBoundF (βs j) lam α), habel B]
    have hle_j : ∀ j : Fin (m + 1), B j ≤ areaBoundF (βs j) lam α := fun j ↦
      betaTileArea_le_F hord hα hlam hlamα (hβ_ge j)
    have hsum_le : (∑ i : Fin m, B i.castSucc * (1 / βs i.castSucc - 1 / βs i.succ)) ≤
        ∑ i : Fin m, areaBoundF (βs i.castSucc) lam α * (1 / βs i.castSucc - 1 / βs i.succ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdiff_nn : 0 ≤ 1 / βs i.castSucc - 1 / βs i.succ := by
        have hlt : βs i.castSucc < βs i.succ := hmono Fin.castSucc_lt_succ
        have := one_div_le_one_div_of_le (hβ_pos i.castSucc) hlt.le
        linarith
      exact mul_le_mul_of_nonneg_right (hle_j i.castSucc) hdiff_nn
    have hlast_le : B (Fin.last m) / βs (Fin.last m) ≤
        areaBoundF (βs (Fin.last m)) lam α / βs (Fin.last m) :=
      div_le_div_of_nonneg_right (hle_j (Fin.last m)) (hβ_pos _).le
    linarith
  -- Step 2: per-tile telescoping bound proving `(1 - B 0)/β_0 + ∑ (B_i - B_{i+1})/β_{i+1} ≤ area`.
  have hB_le_area : (1 - B 0) / βs 0 + ∑ i : Fin m, (B i.castSucc - B i.succ) / βs i.succ ≤
      R_T.totalArea := by
    rw [hT.totalArea_eq]
    let ind (k : Fin order.length) (j : Fin (m + 1)) : ℝ :=
      if IsBetaTile hord k (βs j) then tileArea order k else 0
    have hB_eq : ∀ j : Fin (m + 1), B j = ∑ k : Fin order.length, ind k j := fun j ↦ by
      simp only [B, ind, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp [mem_betaTiles_iff]
    have hsum_swap : (1 - B 0) / βs 0 + ∑ i : Fin m, (B i.castSucc - B i.succ) / βs i.succ =
        ∑ k : Fin order.length,
          ((tileArea order k - ind k 0) / βs 0 +
            ∑ i : Fin m, (ind k i.castSucc - ind k i.succ) / βs i.succ) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_tileArea_eq_one hord.isPointOrder, hB_eq]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_div, Finset.sum_sub_distrib, hB_eq, hB_eq]
    rw [hsum_swap]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hanti : ∀ {j₁ j₂ : Fin (m + 1)}, j₁ ≤ j₂ →
        IsBetaTile hord k (βs j₂) → IsBetaTile hord k (βs j₁) := fun {j₁ j₂} hj h2 ↦ by
      rw [isBetaTile_iff] at h2 ⊢
      have hdiv : tileArea order k / βs j₂ ≤ tileArea order k / βs j₁ :=
        div_le_div_of_nonneg_left (tileArea_nonneg order k) (hβ_pos j₁) (hmono.monotone hj)
      linarith
    by_cases h0 : IsBetaTile hord k (βs 0)
    · have hind0 : tileArea order k - ind k 0 = 0 := by simp [ind, h0]
      rw [hind0, zero_div, zero_add]
      by_cases hlast : IsBetaTile hord k (βs (Fin.last m))
      · have hall : ∀ j : Fin (m + 1), ind k j = tileArea order k := fun j ↦ by
          simp [ind, hanti (Fin.le_last j) hlast]
        have hzero : (∑ i : Fin m, (ind k i.castSucc - ind k i.succ) / βs i.succ) = 0 := by
          simp [hall]
        rw [hzero]
        exact tileMaxRectArea_nonneg hord k
      · -- Let `j*` be the first index `i : Fin m` with `¬IsBetaTile k (βs i.succ)`.
        have hne :
            (Finset.univ.filter fun i : Fin m ↦ ¬IsBetaTile hord k (βs i.succ)).Nonempty := by
          by_cases hm0 : m = 0
          · subst hm0
            exact (hlast h0).elim
          · refine ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            have heq : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m :=
              Fin.ext (by change m - 1 + 1 = m; omega)
            rwa [heq]
        set i0 := (Finset.univ.filter fun i : Fin m ↦ ¬IsBetaTile hord k (βs i.succ)).min' hne
        have hi0_not : ¬IsBetaTile hord k (βs i0.succ) :=
          (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        have honly : ∀ i : Fin m,
            (ind k i.castSucc - ind k i.succ) / βs i.succ =
              if i = i0 then tileArea order k / βs i0.succ else 0 := fun i ↦ by
          rcases lt_trichotomy i i0 with hlt | rfl | hgt
          · have h1 : IsBetaTile hord k (βs i.succ) := by
              by_contra hnot
              exact not_le.mpr hlt
                (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩))
            have h2 : IsBetaTile hord k (βs i.castSucc) :=
              hanti Fin.castSucc_lt_succ.le h1
            simp [ind, h1, h2, hlt.ne]
          · have h1 : IsBetaTile hord k (βs i0.castSucc) := by
              rcases Nat.eq_zero_or_pos i0.1 with hi00 | hi0pos
              · have : i0.castSucc = 0 := Fin.ext hi00; rwa [this]
              · let iPrev : Fin m := ⟨i0.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i0.2⟩
                have hlt' : iPrev < i0 := Fin.mk_lt_mk.mpr (Nat.sub_lt hi0pos zero_lt_one)
                have hprev : IsBetaTile hord k (βs iPrev.succ) := by
                  by_contra hnot
                  exact not_le.mpr hlt'
                    (Finset.min'_le _ iPrev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩))
                have heq : iPrev.succ = i0.castSucc := Fin.ext (by
                  change i0.1 - 1 + 1 = i0.1; exact Nat.sub_add_cancel hi0pos)
                rwa [heq] at hprev
            simp [ind, h1, hi0_not]
          · have h1 : ¬IsBetaTile hord k (βs i.castSucc) := fun h ↦
              hi0_not (hanti (by change i0.1 + 1 ≤ i.1; exact hgt) h)
            have h2 : ¬IsBetaTile hord k (βs i.succ) := fun h ↦
              h1 (hanti Fin.castSucc_lt_succ.le h)
            simp [ind, h1, h2, hgt.ne']
        simp_rw [honly, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [isBetaTile_iff] at hi0_not
        exact le_of_not_gt hi0_not
    · have hall : ∀ j : Fin (m + 1), ind k j = 0 := fun j ↦ by
        have hnot : ¬IsBetaTile hord k (βs j) := fun h ↦ h0 (hanti (Fin.zero_le j) h)
        simp [ind, hnot]
      simp only [hall, sub_zero, zero_div, Finset.sum_const_zero, add_zero]
      rw [isBetaTile_iff] at h0
      exact le_of_not_gt h0
  linarith

/-! ### Continuous-`β` Integral Bound (Equation (2)) and Stieltjes Estimate -/

/-- Stieltjes rational majorant for the exponential integral `E₁(t) = ∫ x in Ioi t, 1 / (x exp x)`:
`R(t) = (t^3 + 11 t^2 + 26 t + 6) / (t^4 + 12 t^3 + 36 t^2 + 24 t)`. -/
private noncomputable def stieltjesRat (t : ℝ) : ℝ :=
  (t ^ 3 + 11 * t ^ 2 + 26 * t + 6) / (t ^ 4 + 12 * t ^ 3 + 36 * t ^ 2 + 24 * t)

private noncomputable def stieltjesAnti (t : ℝ) : ℝ :=
  -Real.exp (-t) * stieltjesRat t

private noncomputable def stieltjesDeriv (t : ℝ) : ℝ :=
  Real.exp (-t) * (1 / t + 144 / (t ^ 4 + 12 * t ^ 3 + 36 * t ^ 2 + 24 * t) ^ 2)

private theorem hasDerivAt_stieltjesAnti {t : ℝ} (ht : 0 < t) :
    HasDerivAt stieltjesAnti (stieltjesDeriv t) t := by
  have hQ_pos : 0 < t ^ 4 + 12 * t ^ 3 + 36 * t ^ 2 + 24 * t := by positivity
  have hQ_ne : t ^ 4 + 12 * t ^ 3 + 36 * t ^ 2 + 24 * t ≠ 0 := hQ_pos.ne'
  have hP : HasDerivAt (fun x : ℝ ↦ x ^ 3 + 11 * x ^ 2 + 26 * x + 6)
      (3 * t ^ 2 + 22 * t + 26) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have h2 : HasDerivAt (fun x : ℝ ↦ 11 * x ^ 2) (11 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (11 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ ↦ 26 * x) 26 t := by
      simpa using (hasDerivAt_id t).const_mul (26 : ℝ)
    convert ((h1.add h2).add h3).add (hasDerivAt_const t (6 : ℝ)) using 1; ring
  have hQ : HasDerivAt (fun x : ℝ ↦ x ^ 4 + 12 * x ^ 3 + 36 * x ^ 2 + 24 * x)
      (4 * t ^ 3 + 36 * t ^ 2 + 72 * t + 24) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * t ^ 3) t := by
      simpa using hasDerivAt_pow 4 t
    have h2 : HasDerivAt (fun x : ℝ ↦ 12 * x ^ 3) (12 * (3 * t ^ 2)) t := by
      simpa using (hasDerivAt_pow 3 t).const_mul (12 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ ↦ 36 * x ^ 2) (36 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (36 : ℝ)
    have h4 : HasDerivAt (fun x : ℝ ↦ 24 * x) 24 t := by
      simpa using (hasDerivAt_id t).const_mul (24 : ℝ)
    convert ((h1.add h2).add h3).add h4 using 1; ring
  have hR : HasDerivAt stieltjesRat
      (((3 * t ^ 2 + 22 * t + 26) * (t ^ 4 + 12 * t ^ 3 + 36 * t ^ 2 + 24 * t) -
        (t ^ 3 + 11 * t ^ 2 + 26 * t + 6) * (4 * t ^ 3 + 36 * t ^ 2 + 72 * t + 24)) /
        (t ^ 4 + 12 * t ^ 3 + 36 * t ^ 2 + 24 * t) ^ 2) t :=
    hP.div hQ hQ_ne
  have hexp : HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-t)) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    convert h1.neg using 1; ring
  have hmul : HasDerivAt stieltjesAnti
      (Real.exp (-t) * stieltjesRat t +
        (-Real.exp (-t)) *
          (((3 * t ^ 2 + 22 * t + 26) * (t ^ 4 + 12 * t ^ 3 + 36 * t ^ 2 + 24 * t) -
            (t ^ 3 + 11 * t ^ 2 + 26 * t + 6) * (4 * t ^ 3 + 36 * t ^ 2 + 72 * t + 24)) /
            (t ^ 4 + 12 * t ^ 3 + 36 * t ^ 2 + 24 * t) ^ 2)) t :=
    hexp.mul hR
  convert hmul using 1
  unfold stieltjesDeriv stieltjesRat
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp
  ring

private theorem tendsto_stieltjesAnti_atTop : Tendsto stieltjesAnti atTop (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ ↦ -Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    have hQ_pos : 0 < t ^ 4 + 12 * t ^ 3 + 36 * t ^ 2 + 24 * t := by positivity
    have hP_le_Q : t ^ 3 + 11 * t ^ 2 + 26 * t + 6 ≤
        t ^ 4 + 12 * t ^ 3 + 36 * t ^ 2 + 24 * t := by
      have ht2 : t ≤ t ^ 2 := by nlinarith
      have ht3 : t ^ 2 ≤ t ^ 3 := by nlinarith
      have ht4 : t ^ 3 ≤ t ^ 4 := by nlinarith
      nlinarith
    have hR_le : stieltjesRat t ≤ 1 := (div_le_one hQ_pos).mpr hP_le_Q
    have hexp_nn : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    unfold stieltjesAnti
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    have hR_nn : 0 ≤ stieltjesRat t := by unfold stieltjesRat; positivity
    have hexp_nn : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    unfold stieltjesAnti
    nlinarith

/-- Integrability of `1 / (β * exp β)` on `(β₀, ∞)` for any `β₀ > 0`. -/
theorem integrableOn_expIntegral {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    IntegrableOn (fun β : ℝ ↦ 1 / (β * Real.exp β)) (Ioi β₀) volume := by
  have hdom : IntegrableOn stieltjesDeriv (Ioi β₀) volume :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
      (fun t ht ↦ hasDerivAt_stieltjesAnti (lt_of_lt_of_le hβ₀ ht))
      (fun t ht ↦ by
        have ht_pos : 0 < t := lt_trans hβ₀ ht
        unfold stieltjesDeriv; positivity)
      tendsto_stieltjesAnti_atTop
  have hmeas : AEStronglyMeasurable (fun β : ℝ ↦ 1 / (β * Real.exp β))
      (volume.restrict (Ioi β₀)) := by
    have hcont : ContinuousOn (fun β : ℝ ↦ 1 / (β * Real.exp β)) (Ioi β₀) := by
      refine continuousOn_const.div (continuousOn_id.mul Real.continuous_exp.continuousOn)
        fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_trans hβ₀ ht
      exact (mul_pos ht_pos (Real.exp_pos t)).ne'
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := lt_trans hβ₀ ht
  have hnn : 0 ≤ 1 / (t * Real.exp t) := by positivity
  rw [Real.norm_of_nonneg hnn]
  have heq : 1 / (t * Real.exp t) = Real.exp (-t) * (1 / t) := by
    rw [Real.exp_neg]; field_simp
  rw [heq]
  unfold stieltjesDeriv
  have hterm : 0 ≤ Real.exp (-t) * (144 / (t ^ 4 + 12 * t ^ 3 + 36 * t ^ 2 + 24 * t) ^ 2) := by
    positivity
  linarith

/-- Analytic Stieltjes upper bound on the exponential integral:
`∫ β in Ioi β₀, 1 / (β * exp β) ≤ exp(-β₀) * P(β₀) / Q(β₀)` where
`P(t) = t^3 + 11 t^2 + 26 t + 6` and `Q(t) = t^4 + 12 t^3 + 36 t^2 + 24 t`. -/
theorem expIntegral_le_stieltjes {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∫ β in Ioi β₀, 1 / (β * Real.exp β) ≤
      Real.exp (-β₀) *
        ((β₀ ^ 3 + 11 * β₀ ^ 2 + 26 * β₀ + 6) /
          (β₀ ^ 4 + 12 * β₀ ^ 3 + 36 * β₀ ^ 2 + 24 * β₀)) := by
  have hdom : IntegrableOn stieltjesDeriv (Ioi β₀) volume :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
      (fun t ht ↦ hasDerivAt_stieltjesAnti (lt_of_lt_of_le hβ₀ ht))
      (fun t ht ↦ by
        have ht_pos : 0 < t := lt_trans hβ₀ ht
        unfold stieltjesDeriv; positivity)
      tendsto_stieltjesAnti_atTop
  have hval : ∫ t in Ioi β₀, stieltjesDeriv t = 0 - stieltjesAnti β₀ :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun t ht ↦ hasDerivAt_stieltjesAnti (lt_of_lt_of_le hβ₀ ht))
      (fun t ht ↦ by
        have ht_pos : 0 < t := lt_trans hβ₀ ht
        unfold stieltjesDeriv; positivity)
      tendsto_stieltjesAnti_atTop
  have hmono : ∫ t in Ioi β₀, 1 / (t * Real.exp t) ≤ ∫ t in Ioi β₀, stieltjesDeriv t := by
    refine MeasureTheory.setIntegral_mono_on (integrableOn_expIntegral hβ₀) hdom measurableSet_Ioi
      fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_trans hβ₀ ht
    have heq : 1 / (t * Real.exp t) = Real.exp (-t) * (1 / t) := by
      rw [Real.exp_neg]; field_simp
    rw [heq]
    unfold stieltjesDeriv
    have hterm : 0 ≤ Real.exp (-t) * (144 / (t ^ 4 + 12 * t ^ 3 + 36 * t ^ 2 + 24 * t) ^ 2) := by
      positivity
    linarith
  rw [hval] at hmono
  simpa [stieltjesAnti, stieltjesRat] using hmono

/-- **Equation (2)** (``, `main.tex:687-692` & Appendix A):
for any `0 < λ < α` and `3 + 2α ≤ β₀`,
`area(R_T) ≥ 1 / β₀ - areaBoundCoeff lam α * ∫ β in Ioi β₀, 1 / (β * exp β)`. -/
theorem tilePacking_area_ge_integral {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {R_T : LLARP S} (hT : IsTilePacking S order hord R_T)
    {α lam β₀ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hlamα : lam < α) (hβ₀ : 3 + 2 * α ≤ β₀) :
    1 / β₀ - areaBoundCoeff lam α * ∫ β in Ioi β₀, 1 / (β * Real.exp β) ≤ R_T.totalArea := by
  classical
  have hβ₀_pos : 0 < β₀ := by linarith
  let g (k : Fin order.length) (β : ℝ) : ℝ :=
    if IsBetaTile hord k β then tileArea order k / β ^ 2 else 0
  have htile : ∀ k : Fin order.length,
      IntegrableOn (g k) (Ioi β₀) volume ∧
      tileArea order k / β₀ - ∫ β in Ioi β₀, g k β ≤ tileMaxRectArea hord k := fun k ↦ by
    by_cases ha0 : tileArea order k = 0
    · have hzero : g k = fun _ ↦ 0 := by funext β; simp [g, ha0]
      rw [hzero]
      exact ⟨integrableOn_zero, by simp [ha0, tileMaxRectArea_nonneg hord k]⟩
    · have ha_pos : 0 < tileArea order k :=
        lt_of_le_of_ne (tileArea_nonneg order k) (Ne.symm ha0)
      have hr_pos : 0 < tileMaxRectArea hord k := tileMaxRectArea_pos_of_area_pos hord k ha_pos
      set γ := tileArea order k / tileMaxRectArea hord k
      have hγ_pos : 0 < γ := div_pos ha_pos hr_pos
      have hbeta_iff : ∀ β : ℝ, 0 < β → (IsBetaTile hord k β ↔ β < γ) := fun β hβ ↦ by
        rw [isBetaTile_iff, lt_div_iff₀ hβ, lt_div_iff₀ hr_pos, mul_comm]
      by_cases hγ : γ ≤ β₀
      · have hzero : EqOn (g k) (fun _ ↦ 0) (Ioi β₀) := fun β hβ ↦ by
          have hnot : ¬IsBetaTile hord k β := by
            rw [hbeta_iff β (lt_trans hβ₀_pos hβ)]
            linarith [mem_Ioi.mp hβ]
          simp [g, hnot]
        have hint : IntegrableOn (g k) (Ioi β₀) volume :=
          integrableOn_zero.congr_fun hzero.symm measurableSet_Ioi
        have hval : ∫ β in Ioi β₀, g k β = 0 := by
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]
        refine ⟨hint, ?_⟩
        rw [hval, sub_zero]
        have hdiv : tileArea order k / β₀ ≤ tileArea order k / γ :=
          div_le_div_of_nonneg_left ha_pos.le hγ_pos hγ
        have hEq : tileArea order k / γ = tileMaxRectArea hord k := by
          dsimp [γ]; field_simp
        linarith
      · push Not at hγ
        have hind_eq : EqOn (g k) ((Ioo β₀ γ).indicator (fun β ↦ tileArea order k / β ^ 2))
            (Ioi β₀) := fun β hβ ↦ by
          have hβ_pos : 0 < β := lt_trans hβ₀_pos hβ
          by_cases hlt : β < γ
          · have hmem : β ∈ Ioo β₀ γ := ⟨hβ, hlt⟩
            have hb : IsBetaTile hord k β := (hbeta_iff β hβ_pos).mpr hlt
            simp [g, hb, indicator_of_mem hmem]
          · have hnotm : β ∉ Ioo β₀ γ := fun hm ↦ hlt hm.2
            have hnotb : ¬IsBetaTile hord k β := fun hb ↦ hlt ((hbeta_iff β hβ_pos).mp hb)
            simp [g, hnotb, indicator_of_notMem hnotm]
        have hcont : ContinuousOn (fun β : ℝ ↦ tileArea order k / β ^ 2) (Icc β₀ γ) := by
          refine continuousOn_const.div (continuousOn_pow 2) fun β hβ ↦ ?_
          have : 0 < β := lt_of_lt_of_le hβ₀_pos hβ.1
          positivity
        have hint_oo : IntegrableOn (fun β : ℝ ↦ tileArea order k / β ^ 2) (Ioo β₀ γ) volume :=
          (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
        have hint_ind : IntegrableOn ((Ioo β₀ γ).indicator (fun β ↦ tileArea order k / β ^ 2))
            (Ioi β₀) volume := by
          rw [MeasureTheory.integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet]
          have hinter : Ioo β₀ γ ∩ Ioi β₀ = Ioo β₀ γ := inter_eq_left.mpr Ioo_subset_Ioi_self
          rwa [hinter]
        have hint : IntegrableOn (g k) (Ioi β₀) volume :=
          hint_ind.congr_fun hind_eq.symm measurableSet_Ioi
        have hval : ∫ β in Ioi β₀, g k β = tileArea order k / β₀ - tileMaxRectArea hord k := by
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hind_eq,
            MeasureTheory.setIntegral_indicator measurableSet_Ioo]
          have hinter : Ioi β₀ ∩ Ioo β₀ γ = Ioo β₀ γ := inter_eq_right.mpr Ioo_subset_Ioi_self
          rw [hinter, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hγ.le]
          have hderiv : ∀ β ∈ uIcc β₀ γ,
              HasDerivAt (fun x : ℝ ↦ -(tileArea order k) / x) (tileArea order k / β ^ 2) β := by
            intro β hβ
            rw [uIcc_of_le hγ.le] at hβ
            have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ.1
            have h1 := (hasDerivAt_inv hβ_pos.ne').const_mul (-(tileArea order k))
            convert h1 using 1
            · funext x; ring
            · ring
          have hint_int : IntervalIntegrable (fun β : ℝ ↦ tileArea order k / β ^ 2) volume β₀ γ :=
            hcont.intervalIntegrable_of_Icc hγ.le
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_int]
          have hEq : tileArea order k / γ = tileMaxRectArea hord k := by
            dsimp [γ]; field_simp
          rw [← hEq]
          ring
        exact ⟨hint, by linarith⟩
  have hsum_int : ∫ β in Ioi β₀, (∑ k : Fin order.length, g k β) =
      ∑ k : Fin order.length, ∫ β in Ioi β₀, g k β :=
    MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ (htile k).1
  have hsum_integrable : IntegrableOn (fun β ↦ ∑ k : Fin order.length, g k β) (Ioi β₀) volume :=
    MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ (htile k).1
  have hsum_tile : 1 / β₀ - ∫ β in Ioi β₀, (∑ k : Fin order.length, g k β) ≤ R_T.totalArea := by
    rw [hT.totalArea_eq, hsum_int]
    have h1 : (∑ k : Fin order.length, (tileArea order k / β₀ - ∫ β in Ioi β₀, g k β)) ≤
        ∑ k : Fin order.length, tileMaxRectArea hord k :=
      Finset.sum_le_sum fun k _ ↦ (htile k).2
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, sum_tileArea_eq_one hord.isPointOrder] at h1
    exact h1
  have hupper : ∫ β in Ioi β₀, (∑ k : Fin order.length, g k β) ≤
      areaBoundCoeff lam α * ∫ β in Ioi β₀, 1 / (β * Real.exp β) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on hsum_integrable
      ((integrableOn_expIntegral hβ₀_pos).const_mul _) measurableSet_Ioi fun β hβ ↦ ?_
    have hβ_gt : β₀ < β := mem_Ioi.mp hβ
    have hβ_pos : 0 < β := lt_trans hβ₀_pos hβ_gt
    have hsum_g : (∑ k : Fin order.length, g k β) =
        (∑ k ∈ betaTiles hord β, tileArea order k) / β ^ 2 := by
      simp only [g, ← Finset.sum_filter, ← Finset.sum_div]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp [mem_betaTiles_iff]
    rw [hsum_g]
    have hF := betaTileArea_le_F hord hα hlam hlamα (le_trans hβ₀ hβ_gt.le)
    rw [areaBoundF_eq_coeff_mul] at hF
    have hdiv := div_le_div_of_nonneg_right hF (sq_nonneg β)
    have hEq : areaBoundCoeff lam α * (β / Real.exp β) / β ^ 2 =
        areaBoundCoeff lam α * (1 / (β * Real.exp β)) := by
      have hβne : β ≠ 0 := hβ_pos.ne'
      have hene : Real.exp β ≠ 0 := (Real.exp_pos β).ne'
      field_simp
    linarith
  linarith

/-! ### Certified Arithmetic and Theorem 3.6 (``) -/

private theorem numeric_lower_bound :
    (1039 : ℝ) / 10000 ≤
      1 / ((86142 : ℝ) / 10000) -
        areaBoundCoeff (44581 / 100000) (76975 / 100000) *
          (Real.exp (-((86142 : ℝ) / 10000)) *
            ((((86142 : ℝ) / 10000) ^ 3 + 11 * ((86142 : ℝ) / 10000) ^ 2 +
              26 * ((86142 : ℝ) / 10000) + 6) /
              (((86142 : ℝ) / 10000) ^ 4 + 12 * ((86142 : ℝ) / 10000) ^ 3 +
                36 * ((86142 : ℝ) / 10000) ^ 2 + 24 * ((86142 : ℝ) / 10000)))) := by
  set β₀ : ℝ := (86142 : ℝ) / 10000
  set lam : ℝ := (44581 : ℝ) / 100000
  set α : ℝ := (76975 : ℝ) / 100000
  set y : ℝ := (40747 : ℝ) / 80000
  -- Step 1: lower bound `exp(y) ≥ 832093 / 500000` via 7-term Taylor partial sum.
  have hy_nn : 0 ≤ y := by dsimp [y]; norm_num
  have htaylor : (832093 : ℝ) / 500000 ≤ ∑ k ∈ Finset.range 7, y ^ k / (k.factorial : ℝ) := by
    dsimp [y]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_y : (832093 : ℝ) / 500000 ≤ Real.exp y :=
    le_trans htaylor (Real.sum_le_exp_of_nonneg hy_nn 7)
  -- Step 2: raise to the 8th power: `exp(4.0747) = exp(y)^8 ≥ (832093 / 500000)^8`.
  have hexp_delta : ((832093 : ℝ) / 500000) ^ 8 ≤ Real.exp (β₀ - (3 + 2 * α)) := by
    have h8y : (8 : ℕ) * y = β₀ - (3 + 2 * α) := by dsimp [β₀, α, y]; norm_num
    rw [← h8y, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) hexp_y 8
  -- Step 3: combine `exp(3 + 2α) * exp(-β₀) = (exp(β₀ - (3 + 2α)))⁻¹`.
  have hexp_prod : Real.exp (3 + 2 * α) * Real.exp (-β₀) ≤
      (((832093 : ℝ) / 500000) ^ 8)⁻¹ := by
    have h1 : Real.exp (3 + 2 * α) * Real.exp (-β₀) = (Real.exp (β₀ - (3 + 2 * α)))⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]
      congr 1; ring
    rw [h1]
    exact inv_anti₀ (by positivity) hexp_delta
  set C_rat : ℝ :=
    ((1 + 2 * α - 2 * lam) * (2 * (1 + α) ^ 2 + lam * (2 + α))) /
      (4 * lam * (α - lam) * (1 + α) ^ 2)
  set R_rat : ℝ :=
    (β₀ ^ 3 + 11 * β₀ ^ 2 + 26 * β₀ + 6) /
      (β₀ ^ 4 + 12 * β₀ ^ 3 + 36 * β₀ ^ 2 + 24 * β₀)
  have hprod_eq : areaBoundCoeff lam α * (Real.exp (-β₀) * R_rat) =
      (C_rat * R_rat) * (Real.exp (3 + 2 * α) * Real.exp (-β₀)) := by
    unfold areaBoundCoeff
    dsimp [C_rat]
    ring
  have hCR_nn : 0 ≤ C_rat * R_rat := by dsimp [C_rat, R_rat, β₀, lam, α]; norm_num
  have hterm_le : areaBoundCoeff lam α * (Real.exp (-β₀) * R_rat) ≤
      (C_rat * R_rat) * (((832093 : ℝ) / 500000) ^ 8)⁻¹ := by
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_left hexp_prod hCR_nn
  have hfinal : (1039 : ℝ) / 10000 ≤
      1 / β₀ - (C_rat * R_rat) * (((832093 : ℝ) / 500000) ^ 8)⁻¹ := by
    dsimp [C_rat, R_rat, β₀, lam, α]
    norm_num
  linarith

/-- **Theorem 3.6** (``, `main.tex:700-703`):
for every finite point set `S ⊂ U` containing `(0, 0)`, every descending coordinate-sum ordering
`order`, and every `GreedyPacking` LLARP `R`, the total area covered by `R` is at least
`0.10390 = 1039 / 10000`. -/
theorem theorem_lowerbound (S : PointSet) (order : List (ℝ × ℝ)) (hord : IsSumOrder S order)
    (R : LLARP S) (hG : IsGreedyPacking S order hord.isPointOrder R) :
    (1039 : ℝ) / 10000 ≤ R.totalArea := by
  obtain ⟨R_T, hT⟩ := exists_tilePacking S order hord
  have hge_T : R_T.totalArea ≤ R.totalArea := greedyPacking_totalArea_ge_tilePacking hord hG hT
  have hα : (0 : ℝ) < 76975 / 100000 := by norm_num
  have hlam : (0 : ℝ) < 44581 / 100000 := by norm_num
  have hlamα : (44581 : ℝ) / 100000 < 76975 / 100000 := by norm_num
  have hβ₀ : 3 + 2 * ((76975 : ℝ) / 100000) ≤ 86142 / 10000 := by norm_num
  have hβ₀_pos : (0 : ℝ) < 86142 / 10000 := by norm_num
  have hint := tilePacking_area_ge_integral hord hT hα hlam hlamα hβ₀
  have hst := expIntegral_le_stieltjes hβ₀_pos
  have hC_nn : 0 ≤ areaBoundCoeff (44581 / 100000) (76975 / 100000) :=
    (areaBoundCoeff_pos hα hlam hlamα).le
  have hmul := mul_le_mul_of_nonneg_left hst hC_nn
  have hnum := numeric_lower_bound
  linarith

/-- Immediate approximation-ratio corollary of Theorem 3.6 (`main.tex:715-717`):
since `optArea S ≤ 1`, the approximation ratio of `GreedyPacking` with coordinate-sum ordering is
at least `0.10390`. -/
theorem greedyPacking_approxRatio_ge (S : PointSet) (order : List (ℝ × ℝ))
    (hord : IsSumOrder S order) (R : LLARP S)
    (hG : IsGreedyPacking S order hord.isPointOrder R) :
    (1039 : ℝ) / 10000 ≤ R.totalArea / optArea S := by
  have harea := theorem_lowerbound S order hord R hG
  have hpos := optArea_pos S
  have hle1 := optArea_le_one S
  rw [le_div_iff₀ hpos]
  nlinarith

end

end Papers.arxiv_2102_05747

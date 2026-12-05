module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.EnumLowerDynamicOMv
public import Papers.arxiv_2101_01945.EnumLowerDynamicTri
public import Papers.arxiv_2101_01945.WilliamsWilliamsEq

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 6 & 7.2: Dynamic (Approximate) Enumeration Lower Bounds (Theorems 6.3 & 7.6)

Combines `omvOfDynEnum_spec`, `triangleOfDynEnum_spec`, and the Williams–Williams equivalence
`combBMM_iff_triangle` to prove:
- **Theorem 7.6 (`simpleApprLowerBounds`)**: conditional `OMv` and `ComBMM` lower bounds for
  dynamic approximate RPQ enumeration (`RPQ-ApprEnum`).
- **Theorem 6.3 (`enumOMvTriangleLowerBoundTheorem`)**: conditional `OMv` and `ComBMM` lower bounds
  for dynamic exact RPQ enumeration (`RPQ-Enum`), obtained as immediate corollaries via
  `RAMDynamicEnumerator.EnumeratesDynamic.toApprox`.
-/

namespace Papers.arxiv_2101_01945

public section

private theorem rpow_mono_of_ge_one {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

private theorem rpow_le_of_base_le {x y a : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ha : 0 ≤ a) :
    x ^ a ≤ y ^ a :=
  Real.rpow_le_rpow hx hxy ha

/-! ### 1. Theorem 7.6 — Conditional Lower Bounds for Dynamic `RPQ-ApprEnum` -/

/-- **Theorem 7.6, Point 1 (`approxOMvLowerBound`)**: Under the `OMv` hypothesis, no dynamic
approximate RPQ enumerator over unary alphabet `Fin 1` achieves arbitrary preprocessing `tP`,
update time `O(|V_D|^{1-ε} f(|q|))`, and delay `O(|V_D|^{1-ε} f(|q|))` for any `ε > 0` and
function `f : ℕ → ℝ`. -/
theorem approxOMvLowerBound (hOMv : OMvHypothesis)
    (tP : AdjGraphDB (Fin 1) → RE (Fin 1) → ℝ) (f : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ E : RAMDynamicEnumerator,
      E.EnumeratesApproxDynamic (Sym := Fin 1) ∧
      E.HasDynamicBounds (Sym := Fin 1) tP
        (fun D q ↦ (D.vList.length : ℝ) ^ (1 - ε) * f q.size)
        (fun D q ↦ (D.vList.length : ℝ) ^ (1 - ε) * f q.size) := by
  rintro ⟨E, hApprox, _, ⟨C₂, hC₂, hUbd⟩, ⟨C₃, hC₃, hDbd⟩⟩
  let δ : ℝ := min 1 ε
  have hδ_pos : 0 < δ := lt_min zero_lt_one hε
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_leε : δ ≤ ε := min_le_right _ _
  have h1d_nn : 0 ≤ 1 - δ := by linarith
  let F : ℝ := max 1 (|f qTwoA.size|)
  have hF_ge1 : 1 ≤ F := le_max_left _ _
  have hf_le : f qTwoA.size ≤ F := (le_abs_self _).trans (le_max_right _ _)
  let Umax : ℕ → ℕ := fun n ↦ Nat.ceil (C₂ * max 1 (((2 * n + 1 : ℕ) : ℝ) ^ (1 - δ) * F))
  let Dmax : ℕ → ℕ := fun n ↦ Nat.ceil (C₃ * max 1 (((2 * n + 1 : ℕ) : ℝ) ^ (1 - δ) * F))
  have hpow_mono : ∀ (m n : ℕ), m ≤ 2 * n + 1 →
      max 1 ((m : ℝ) ^ (1 - ε) * f qTwoA.size) ≤
        max 1 (((2 * n + 1 : ℕ) : ℝ) ^ (1 - δ) * F) := by
    intro m n hmn
    refine max_le (le_max_left _ _) ?_
    have h2n1_ge1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
    by_cases hm0 : m = 0
    · subst hm0
      have h0p : (0 : ℝ) ^ (1 - ε) ≤ 1 := by
        by_cases h1e : (1 - ε : ℝ) = 0
        · simp [h1e]
        · rw [Real.zero_rpow h1e]; norm_num
      have hprod : (0 : ℝ) ^ (1 - ε) * f qTwoA.size ≤ 1 * F := by
        by_cases hfn : 0 ≤ f qTwoA.size
        · exact mul_le_mul h0p hf_le hfn zero_le_one
        · have : (0 : ℝ) ^ (1 - ε) * f qTwoA.size ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg le_rfl _) (le_of_not_ge hfn)
          linarith
      have hge1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (1 - δ) :=
        Real.one_le_rpow h2n1_ge1 h1d_nn
      have hF1 : 1 * F ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (1 - δ) * F :=
        mul_le_mul_of_nonneg_right hge1 (by linarith)
      rw [Nat.cast_zero]
      exact (hprod.trans hF1).trans (le_max_right _ _)
    · have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have hm_le : (m : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast hmn
      have hp1 : (m : ℝ) ^ (1 - ε) ≤ (m : ℝ) ^ (1 - δ) :=
        rpow_mono_of_ge_one hm_ge1 (by linarith)
      have hp2 : (m : ℝ) ^ (1 - δ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (1 - δ) :=
        rpow_le_of_base_le (by linarith) hm_le h1d_nn
      have hp : (m : ℝ) ^ (1 - ε) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (1 - δ) := hp1.trans hp2
      have hprod : (m : ℝ) ^ (1 - ε) * f qTwoA.size ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (1 - δ) * F := by
        by_cases hfn : 0 ≤ f qTwoA.size
        · exact mul_le_mul hp hf_le hfn (Real.rpow_nonneg (by linarith) _)
        · have : (m : ℝ) ^ (1 - ε) * f qTwoA.size ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by linarith) _) (le_of_not_ge hfn)
          have hnn : 0 ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (1 - δ) * F :=
            mul_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
          linarith
      exact hprod.trans (le_max_right _ _)
  have hU : ∀ (n : ℕ) (ops : List DBUpdateOp) (op : DBUpdateOp),
      ValidUpdateSeq emptyAdjDB.toDynGraphDB (ops ++ [op]) →
      (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList.length ≤ 2 * n + 1 →
      let inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
      let st0 := (E.prep.exec inp0 .init).1
      (E.applyUpdateStep inp0 (E.applyUpdates inp0 ops st0).1 op).2.1 ≤ Umax n := by
    intro n ops op hval hlen
    have h1 := hUbd emptyAdjDB qTwoA ops op hval
    have h2 := hpow_mono _ n hlen
    have h3 : ((E.applyUpdateStep (encodeDBQuery (emptyAdjDB, qTwoA))
        (E.applyUpdates (encodeDBQuery (emptyAdjDB, qTwoA)) ops
          (E.prep.exec (encodeDBQuery (emptyAdjDB, qTwoA)) .init).1).1 op).2.1 : ℝ) ≤
        C₂ * max 1 (((2 * n + 1 : ℕ) : ℝ) ^ (1 - δ) * F) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hC₂.le)
    exact (Nat.cast_le (α := ℝ)).mp (h3.trans (Nat.le_ceil _))
  have hD : ∀ (n : ℕ) (ops : List DBUpdateOp),
      ValidUpdateSeq emptyAdjDB.toDynGraphDB ops →
      (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).vList.length ≤ 2 * n + 1 →
      let inp0 := encodeDBQuery (emptyAdjDB, qTwoA)
      let st0 := (E.prep.exec inp0 .init).1
      let D' := applyUpdateSeq emptyAdjDB.toDynGraphDB ops
      (E.runEnumFrom inp0 ((rpqEvalFinset D'.toGraphDB qTwoA).card + 1)
        (E.applyUpdates inp0 ops st0).1).2.1 ≤ Dmax n := by
    intro n ops hval hlen
    have h1 := hDbd emptyAdjDB qTwoA ops hval
    have h2 := hpow_mono _ n hlen
    have h3 : ((E.runEnumFrom (encodeDBQuery (emptyAdjDB, qTwoA))
        ((rpqEvalFinset (applyUpdateSeq emptyAdjDB.toDynGraphDB ops).toGraphDB qTwoA).card + 1)
        (E.applyUpdates (encodeDBQuery (emptyAdjDB, qTwoA)) ops
          (E.prep.exec (encodeDBQuery (emptyAdjDB, qTwoA)) .init).1).1).2.1 : ℝ) ≤
        C₃ * max 1 (((2 * n + 1 : ℕ) : ℝ) ^ (1 - δ) * F) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hC₃.le)
    exact (Nat.cast_le (α := ℝ)).mp (h3.trans (Nat.le_ceil _))
  have hSpec := omvOfDynEnum_spec E hApprox Umax Dmax hU hD
  let sp0 := (E.prep.exec (encodeDBQuery (emptyAdjDB, qTwoA)) .init).2.1
  let R := dynEnumSaveCount E
  let K : ℝ := 3 * (sp0 : ℝ) + 6 * 5 * (C₂ * 3 * F + 1) + 120 * 3 * (C₃ * 3 * F + 1) +
    2 * (R : ℝ) + 310
  apply hOMv δ hδ_pos
  refine ⟨omvOfDynEnum E, hSpec.1, K, by positivity, fun I ↦ ?_⟩
  have ht : ((omvOfDynEnum E).totalTime I : ℝ) ≤
      3 * (sp0 : ℝ) + 6 * ((I.n : ℝ) * (I.n : ℝ) + 3 * (I.n : ℝ) + 1) * (Umax I.n : ℝ) +
        120 * (I.n : ℝ) * ((I.n : ℝ) + 2) * (Dmax I.n : ℝ) + 2 * (I.n : ℝ) * (R : ℝ) +
        60 * (I.n : ℝ) * (I.n : ℝ) + 150 * (I.n : ℝ) + 100 := by
    exact_mod_cast hSpec.2 I
  have hU_le : (Umax I.n : ℝ) ≤ C₂ * max 1 (((2 * I.n + 1 : ℕ) : ℝ) ^ (1 - δ) * F) + 1 := by
    have hnn : 0 ≤ C₂ * max 1 (((2 * I.n + 1 : ℕ) : ℝ) ^ (1 - δ) * F) := by positivity
    exact (Nat.ceil_lt_add_one hnn).le
  have hD_le : (Dmax I.n : ℝ) ≤ C₃ * max 1 (((2 * I.n + 1 : ℕ) : ℝ) ^ (1 - δ) * F) + 1 := by
    have hnn : 0 ≤ C₃ * max 1 (((2 * I.n + 1 : ℕ) : ℝ) ^ (1 - δ) * F) := by positivity
    exact (Nat.ceil_lt_add_one hnn).le
  by_cases hn0 : I.n = 0
  · have hmax1 : (1 : ℝ) ≤ max 1 ((I.n : ℝ) ^ (3 - δ)) := le_max_left _ _
    have h2n1 : (((2 * I.n + 1 : ℕ) : ℝ) ^ (1 - δ) * F) = F := by simp [hn0]
    have hmaxF : max 1 (((2 * I.n + 1 : ℕ) : ℝ) ^ (1 - δ) * F) = F := by
      rw [h2n1]; exact max_eq_right hF_ge1
    rw [hmaxF] at hU_le hD_le
    rw [hn0] at hU_le hD_le
    rw [hn0, Nat.cast_zero] at ht
    have hK_nn : (0 : ℝ) ≤ K := by positivity
    have hK_ge : 3 * (sp0 : ℝ) + 6 * (0 * 0 + 3 * 0 + 1) * (C₂ * F + 1) +
        120 * 0 * (0 + 2) * (C₃ * F + 1) + 2 * 0 * (R : ℝ) + 60 * 0 * 0 + 150 * 0 + 100 ≤ K := by
      have hC2F : 0 ≤ C₂ * F := by positivity
      have hC3F : 0 ≤ C₃ * F := by positivity
      clear * - hC2F hC3F
      dsimp only [K]; linarith
    have hK_le : K ≤ K * max 1 ((I.n : ℝ) ^ (3 - δ)) := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hmax1 hK_nn
    clear * - ht hU_le hK_ge hK_le
    linarith
  · have hn_ge1 : (1 : ℝ) ≤ (I.n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < (I.n : ℝ) := by linarith
    have h2n1_le : ((2 * I.n + 1 : ℕ) : ℝ) ≤ 3 * (I.n : ℝ) := by push_cast; linarith
    have h3_le : (3 * (I.n : ℝ)) ^ (1 - δ) ≤ 3 * (I.n : ℝ) ^ (1 - δ) := by
      rw [Real.mul_rpow (by norm_num) hn_pos.le]
      have h3r : (3 : ℝ) ^ (1 - δ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
        rpow_mono_of_ge_one (by norm_num) (by linarith)
      rw [Real.rpow_one] at h3r
      exact mul_le_mul_of_nonneg_right h3r (Real.rpow_nonneg hn_pos.le _)
    have hp_le : ((2 * I.n + 1 : ℕ) : ℝ) ^ (1 - δ) ≤ 3 * (I.n : ℝ) ^ (1 - δ) :=
      (rpow_le_of_base_le (by positivity) h2n1_le h1d_nn).trans h3_le
    have hpow1_ge1 : (1 : ℝ) ≤ (I.n : ℝ) ^ (1 - δ) := Real.one_le_rpow hn_ge1 h1d_nn
    have hmax_le : max 1 (((2 * I.n + 1 : ℕ) : ℝ) ^ (1 - δ) * F) ≤
        3 * F * (I.n : ℝ) ^ (1 - δ) := by
      refine max_le (by nlinarith) ?_
      have := mul_le_mul_of_nonneg_right hp_le (by linarith : 0 ≤ F)
      linarith
    have hU_n : (Umax I.n : ℝ) ≤ (C₂ * 3 * F + 1) * (I.n : ℝ) ^ (1 - δ) := by nlinarith
    have hD_n : (Dmax I.n : ℝ) ≤ (C₃ * 3 * F + 1) * (I.n : ℝ) ^ (1 - δ) := by nlinarith
    have hpow3_ge1 : (1 : ℝ) ≤ (I.n : ℝ) ^ (3 - δ) := Real.one_le_rpow hn_ge1 (by linarith)
    have hmax3 : max 1 ((I.n : ℝ) ^ (3 - δ)) = (I.n : ℝ) ^ (3 - δ) := max_eq_right hpow3_ge1
    have hn2_mul : (I.n : ℝ) ^ (2 : ℕ) * (I.n : ℝ) ^ (1 - δ) = (I.n : ℝ) ^ (3 - δ) := by
      rw [show (I.n : ℝ) ^ (2 : ℕ) = (I.n : ℝ) ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
        ← Real.rpow_add hn_pos]
      congr 1; ring
    have hn2_le : (I.n : ℝ) * (I.n : ℝ) ≤ (I.n : ℝ) ^ (3 - δ) := by
      calc (I.n : ℝ) * (I.n : ℝ) = (I.n : ℝ) ^ (2 : ℕ) := by ring
        _ = (I.n : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ ≤ (I.n : ℝ) ^ (3 - δ) := rpow_mono_of_ge_one hn_ge1 (by linarith)
    have hn_le : (I.n : ℝ) ≤ (I.n : ℝ) ^ (3 - δ) := by
      calc (I.n : ℝ) = (I.n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (I.n : ℝ) ^ (3 - δ) := rpow_mono_of_ge_one hn_ge1 (by linarith)
    have hquadU : ((I.n : ℝ) * (I.n : ℝ) + 3 * (I.n : ℝ) + 1) * (Umax I.n : ℝ) ≤
        5 * (C₂ * 3 * F + 1) * (I.n : ℝ) ^ (3 - δ) := by
      have h1 : (I.n : ℝ) * (I.n : ℝ) + 3 * (I.n : ℝ) + 1 ≤ 5 * (I.n : ℝ) ^ (2 : ℕ) := by nlinarith
      have h2 := mul_le_mul h1 hU_n (Nat.cast_nonneg _) (by positivity)
      calc ((I.n : ℝ) * (I.n : ℝ) + 3 * (I.n : ℝ) + 1) * (Umax I.n : ℝ)
          ≤ 5 * (I.n : ℝ) ^ (2 : ℕ) * ((C₂ * 3 * F + 1) * (I.n : ℝ) ^ (1 - δ)) := h2
        _ = 5 * (C₂ * 3 * F + 1) * ((I.n : ℝ) ^ (2 : ℕ) * (I.n : ℝ) ^ (1 - δ)) := by ring
        _ = 5 * (C₂ * 3 * F + 1) * (I.n : ℝ) ^ (3 - δ) := by rw [hn2_mul]
    have hquadD : (I.n : ℝ) * ((I.n : ℝ) + 2) * (Dmax I.n : ℝ) ≤
        3 * (C₃ * 3 * F + 1) * (I.n : ℝ) ^ (3 - δ) := by
      have h1 : (I.n : ℝ) * ((I.n : ℝ) + 2) ≤ 3 * (I.n : ℝ) ^ (2 : ℕ) := by nlinarith
      have h2 := mul_le_mul h1 hD_n (Nat.cast_nonneg _) (by positivity)
      calc (I.n : ℝ) * ((I.n : ℝ) + 2) * (Dmax I.n : ℝ)
          ≤ 3 * (I.n : ℝ) ^ (2 : ℕ) * ((C₃ * 3 * F + 1) * (I.n : ℝ) ^ (1 - δ)) := h2
        _ = 3 * (C₃ * 3 * F + 1) * ((I.n : ℝ) ^ (2 : ℕ) * (I.n : ℝ) ^ (1 - δ)) := by ring
        _ = 3 * (C₃ * 3 * F + 1) * (I.n : ℝ) ^ (3 - δ) := by rw [hn2_mul]
    rw [hmax3]
    have hsp0_le : 3 * (sp0 : ℝ) ≤ 3 * (sp0 : ℝ) * (I.n : ℝ) ^ (3 - δ) := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hpow3_ge1 (by positivity : (0 : ℝ) ≤ 3 * sp0)
    have hR_le : 2 * (I.n : ℝ) * (R : ℝ) ≤ 2 * (R : ℝ) * (I.n : ℝ) ^ (3 - δ) := by
      have := mul_le_mul_of_nonneg_left hn_le (by positivity : (0 : ℝ) ≤ 2 * (R : ℝ))
      linarith
    clear * - ht hquadU hquadD hsp0_le hR_le hn2_le hn_le hpow3_ge1
    dsimp only [K]
    linarith

/-- **Theorem 7.6, Point 2 (`approxTriangleLowerBound`)**: Under the `ComBMM` hypothesis for a
class `𝒞 : Set WordRAM` closed under the Williams–Williams reductions (`triangleOfBMM`,
`bmmOfTriangle`) and containing `triangleOfDynEnum E` for every `E ∈ 𝒞_dyn`, no dynamic
approximate RPQ enumerator `E ∈ 𝒞_dyn` achieves `O(|V_D|^{3-ε} f(|q|))` preprocessing,
`O(|V_D|^{2-ε} f(|q|))` updates, and `O(|V_D|^{2-ε} f(|q|))` delay for any `ε > 0` and
function `f : ℕ → ℝ`. -/
theorem approxTriangleLowerBound (𝒞 : Set WordRAM) (𝒞_dyn : Set RAMDynamicEnumerator)
    (hClosedTri : ∀ M ∈ 𝒞, triangleOfBMM M ∈ 𝒞)
    (hClosedBMM : ∀ T ∈ 𝒞, bmmOfTriangle T ∈ 𝒞)
    (hEmbed : ∀ E ∈ 𝒞_dyn, triangleOfDynEnum E ∈ 𝒞)
    (hBMM : ComBMMHypothesis 𝒞)
    (f : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ E ∈ 𝒞_dyn,
      E.EnumeratesApproxDynamic (Sym := Fin 1) ∧
      E.HasDynamicBounds (Sym := Fin 1)
        (fun D q ↦ (D.numVerts : ℝ) ^ (3 - ε) * f q.size)
        (fun D q ↦ (D.vList.length : ℝ) ^ (2 - ε) * f q.size)
        (fun D q ↦ (D.vList.length : ℝ) ^ (2 - ε) * f q.size) := by
  have hTri : TriangleHypothesis 𝒞 :=
    (combBMM_iff_triangle 𝒞 hClosedTri hClosedBMM).mp hBMM
  rintro ⟨E, hE_mem, hApprox, ⟨C₁, hC₁, hPbd⟩, ⟨C₂, hC₂, hUbd⟩, ⟨C₃, hC₃, hDbd⟩⟩
  let δ : ℝ := min 1 ε
  have hδ_pos : 0 < δ := lt_min zero_lt_one hε
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_leε : δ ≤ ε := min_le_right _ _
  have h2d_nn : 0 ≤ 2 - δ := by linarith
  have h3d_nn : 0 ≤ 3 - δ := by linarith
  let F : ℝ := max 1 (|f qFiveA.size|)
  have hF_ge1 : 1 ≤ F := le_max_left _ _
  have hf_le : f qFiveA.size ≤ F := (le_abs_self _).trans (le_max_right _ _)
  let Umax : ℕ → ℕ := fun n ↦ Nat.ceil (C₂ * max 1 (((4 * n + 2 : ℕ) : ℝ) ^ (2 - δ) * F))
  let Dmax : ℕ → ℕ := fun n ↦ Nat.ceil (C₃ * max 1 (((4 * n + 2 : ℕ) : ℝ) ^ (2 - δ) * F))
  have hpow_mono : ∀ (m n : ℕ), m ≤ 4 * n + 2 →
      max 1 ((m : ℝ) ^ (2 - ε) * f qFiveA.size) ≤
        max 1 (((4 * n + 2 : ℕ) : ℝ) ^ (2 - δ) * F) := by
    intro m n hmn
    refine max_le (le_max_left _ _) ?_
    have h4n2_ge1 : (1 : ℝ) ≤ ((4 * n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * n + 2)
    by_cases hm0 : m = 0
    · subst hm0
      have h0p : (0 : ℝ) ^ (2 - ε) ≤ 1 := by
        by_cases h2e : (2 - ε : ℝ) = 0
        · simp [h2e]
        · rw [Real.zero_rpow h2e]; norm_num
      have hprod : (0 : ℝ) ^ (2 - ε) * f qFiveA.size ≤ 1 * F := by
        by_cases hfn : 0 ≤ f qFiveA.size
        · exact mul_le_mul h0p hf_le hfn zero_le_one
        · have : (0 : ℝ) ^ (2 - ε) * f qFiveA.size ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg le_rfl _) (le_of_not_ge hfn)
          linarith
      have hge1 : (1 : ℝ) ≤ ((4 * n + 2 : ℕ) : ℝ) ^ (2 - δ) :=
        Real.one_le_rpow h4n2_ge1 h2d_nn
      rw [Nat.cast_zero]
      exact (hprod.trans (mul_le_mul_of_nonneg_right hge1 (by linarith))).trans (le_max_right _ _)
    · have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have hm_le : (m : ℝ) ≤ ((4 * n + 2 : ℕ) : ℝ) := by exact_mod_cast hmn
      have hp : (m : ℝ) ^ (2 - ε) ≤ ((4 * n + 2 : ℕ) : ℝ) ^ (2 - δ) :=
        (rpow_mono_of_ge_one hm_ge1 (by linarith)).trans
          (rpow_le_of_base_le (by linarith) hm_le h2d_nn)
      have hprod : (m : ℝ) ^ (2 - ε) * f qFiveA.size ≤ ((4 * n + 2 : ℕ) : ℝ) ^ (2 - δ) * F := by
        by_cases hfn : 0 ≤ f qFiveA.size
        · exact mul_le_mul hp hf_le hfn (Real.rpow_nonneg (by linarith) _)
        · have : (m : ℝ) ^ (2 - ε) * f qFiveA.size ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by linarith) _) (le_of_not_ge hfn)
          have hnn : 0 ≤ ((4 * n + 2 : ℕ) : ℝ) ^ (2 - δ) * F :=
            mul_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
          linarith
      exact hprod.trans (le_max_right _ _)
  have hU : ∀ (G : TriangleInst) (ops : List DBUpdateOp) (op : DBUpdateOp),
      ValidUpdateSeq (triBaseDB G).toDynGraphDB (ops ++ [op]) →
      (applyUpdateSeq (triBaseDB G).toDynGraphDB ops).vList.length ≤ 4 * G.n + 2 →
      let inpDB := encodeDBQuery (triBaseDB G, qFiveA)
      let st0 := (E.prep.exec inpDB .init).1
      (E.applyUpdateStep inpDB (E.applyUpdates inpDB ops st0).1 op).2.1 ≤ Umax G.n := by
    intro G ops op hval hlen
    have h1 := hUbd (triBaseDB G) qFiveA ops op hval
    have h2 := hpow_mono _ G.n hlen
    have h3 : ((E.applyUpdateStep (encodeDBQuery (triBaseDB G, qFiveA))
        (E.applyUpdates (encodeDBQuery (triBaseDB G, qFiveA)) ops
          (E.prep.exec (encodeDBQuery (triBaseDB G, qFiveA)) .init).1).1 op).2.1 : ℝ) ≤
        C₂ * max 1 (((4 * G.n + 2 : ℕ) : ℝ) ^ (2 - δ) * F) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hC₂.le)
    exact (Nat.cast_le (α := ℝ)).mp (h3.trans (Nat.le_ceil _))
  have hD : ∀ (G : TriangleInst) (ops : List DBUpdateOp),
      ValidUpdateSeq (triBaseDB G).toDynGraphDB ops →
      (applyUpdateSeq (triBaseDB G).toDynGraphDB ops).vList.length ≤ 4 * G.n + 2 →
      let inpDB := encodeDBQuery (triBaseDB G, qFiveA)
      let st0 := (E.prep.exec inpDB .init).1
      let D' := applyUpdateSeq (triBaseDB G).toDynGraphDB ops
      (E.runEnumFrom inpDB ((rpqEvalFinset D'.toGraphDB qFiveA).card + 1)
        (E.applyUpdates inpDB ops st0).1).2.1 ≤ Dmax G.n := by
    intro G ops hval hlen
    have h1 := hDbd (triBaseDB G) qFiveA ops hval
    have h2 := hpow_mono _ G.n hlen
    have h3 : ((E.runEnumFrom (encodeDBQuery (triBaseDB G, qFiveA))
        ((rpqEvalFinset (applyUpdateSeq (triBaseDB G).toDynGraphDB ops).toGraphDB qFiveA).card + 1)
        (E.applyUpdates (encodeDBQuery (triBaseDB G, qFiveA)) ops
          (E.prep.exec (encodeDBQuery (triBaseDB G, qFiveA)) .init).1).1).2.1 : ℝ) ≤
        C₃ * max 1 (((4 * G.n + 2 : ℕ) : ℝ) ^ (2 - δ) * F) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hC₃.le)
    exact (Nat.cast_le (α := ℝ)).mp (h3.trans (Nat.le_ceil _))
  have hSpec := triangleOfDynEnum_spec E hApprox Umax Dmax hU hD
  let R := dynEnumSaveCount E
  let K : ℝ := 3 * (C₁ * 216 * F) + 12 * (C₂ * 36 * F + 1) + 360 * (C₃ * 36 * F + 1) +
    2 * (R : ℝ) + 315
  apply hTri δ hδ_pos
  refine ⟨triangleOfDynEnum E, hEmbed E hE_mem, hSpec.1, K, by positivity, fun G ↦ ?_⟩
  set sp0 := (E.prep.exec (encodeDBQuery (triBaseDB G, qFiveA)) .init).2.1
  have ht : ((triangleOfDynEnum E).time (encodeTriangle G) : ℝ) ≤
      3 * (sp0 : ℝ) + 45 * (G.n : ℝ) * (G.n : ℝ) + 40 * (G.n : ℝ) + 130 +
        (G.n : ℝ) * (12 * (Umax G.n : ℝ) + 360 * (Dmax G.n : ℝ) + 2 * (R : ℝ) + 100) := by
    exact_mod_cast hSpec.2 G
  have hP0 := hPbd (triBaseDB G) qFiveA
  have hsp0_le : (sp0 : ℝ) ≤ C₁ * max 1 (((4 * G.n + 2 : ℕ) : ℝ) ^ (3 - ε) * f qFiveA.size) := by
    have hcast : (sp0 : ℝ) ≤ ((1 + sp0 : ℕ) : ℝ) := by exact_mod_cast (by omega : sp0 ≤ 1 + sp0)
    have hnv : (triBaseDB G).numVerts = 4 * G.n + 2 := rfl
    exact hcast.trans (by simpa only [hnv] using hP0)
  have hU_le : (Umax G.n : ℝ) ≤ C₂ * max 1 (((4 * G.n + 2 : ℕ) : ℝ) ^ (2 - δ) * F) + 1 := by
    have hnn : 0 ≤ C₂ * max 1 (((4 * G.n + 2 : ℕ) : ℝ) ^ (2 - δ) * F) := by positivity
    exact (Nat.ceil_lt_add_one hnn).le
  have hD_le : (Dmax G.n : ℝ) ≤ C₃ * max 1 (((4 * G.n + 2 : ℕ) : ℝ) ^ (2 - δ) * F) + 1 := by
    have hnn : 0 ≤ C₃ * max 1 (((4 * G.n + 2 : ℕ) : ℝ) ^ (2 - δ) * F) := by positivity
    exact (Nat.ceil_lt_add_one hnn).le
  by_cases hn0 : G.n = 0
  · have hmax1 : (1 : ℝ) ≤ max 1 ((G.n : ℝ) ^ (3 - δ)) := le_max_left _ _
    have h2p : ((2 : ℕ) : ℝ) ^ (3 - ε) ≤ 216 := by
      calc ((2 : ℕ) : ℝ) ^ (3 - ε) ≤ ((2 : ℕ) : ℝ) ^ (3 : ℝ) :=
            rpow_mono_of_ge_one (by norm_num) (by linarith)
        _ = 8 := by norm_num
        _ ≤ 216 := by norm_num
    have hmaxP : max 1 (((4 * G.n + 2 : ℕ) : ℝ) ^ (3 - ε) * f qFiveA.size) ≤ 216 * F := by
      rw [hn0]; simp only [mul_zero, zero_add]
      refine max_le (by linarith) ?_
      by_cases hfn : 0 ≤ f qFiveA.size
      · exact mul_le_mul h2p hf_le hfn (by positivity)
      · have : ((2 : ℕ) : ℝ) ^ (3 - ε) * f qFiveA.size ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hfn)
        linarith
    have hsp0' : (sp0 : ℝ) ≤ C₁ * (216 * F) :=
      hsp0_le.trans (mul_le_mul_of_nonneg_left hmaxP hC₁.le)
    rw [hn0, Nat.cast_zero] at ht
    have hK_nn : (0 : ℝ) ≤ K := by positivity
    have hK_le : K ≤ K * max 1 ((G.n : ℝ) ^ (3 - δ)) := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hmax1 hK_nn
    have hC2F : 0 ≤ C₂ * F := by positivity
    have hC3F : 0 ≤ C₃ * F := by positivity
    have hRnn : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    clear * - ht hsp0' hK_le hC2F hC3F hRnn
    dsimp only [K] at hK_le ⊢
    linarith
  · have hn_ge1 : (1 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < (G.n : ℝ) := by linarith
    have h4n2_le : ((4 * G.n + 2 : ℕ) : ℝ) ≤ 6 * (G.n : ℝ) := by push_cast; linarith
    have h4n2_ge1 : (1 : ℝ) ≤ ((4 * G.n + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 4 * G.n + 2)
    have hpow2_ge1 : (1 : ℝ) ≤ (G.n : ℝ) ^ (2 - δ) := Real.one_le_rpow hn_ge1 h2d_nn
    have hpow3_ge1 : (1 : ℝ) ≤ (G.n : ℝ) ^ (3 - δ) := Real.one_le_rpow hn_ge1 h3d_nn
    have hmax3 : max 1 ((G.n : ℝ) ^ (3 - δ)) = (G.n : ℝ) ^ (3 - δ) := max_eq_right hpow3_ge1
    have hp3 : ((4 * G.n + 2 : ℕ) : ℝ) ^ (3 - ε) ≤ 216 * (G.n : ℝ) ^ (3 - δ) := by
      have h1 : ((4 * G.n + 2 : ℕ) : ℝ) ^ (3 - ε) ≤ ((4 * G.n + 2 : ℕ) : ℝ) ^ (3 - δ) :=
        rpow_mono_of_ge_one h4n2_ge1 (by linarith)
      have h2 : ((4 * G.n + 2 : ℕ) : ℝ) ^ (3 - δ) ≤ (6 * (G.n : ℝ)) ^ (3 - δ) :=
        rpow_le_of_base_le (by positivity) h4n2_le h3d_nn
      rw [Real.mul_rpow (by norm_num) hn_pos.le] at h2
      have h6 : (6 : ℝ) ^ (3 - δ) ≤ (6 : ℝ) ^ (3 : ℝ) :=
        rpow_mono_of_ge_one (by norm_num) (by linarith)
      have h6v : (6 : ℝ) ^ (3 : ℝ) = 216 := by norm_num
      rw [h6v] at h6
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hn_pos.le _)))
    have hp2 : ((4 * G.n + 2 : ℕ) : ℝ) ^ (2 - δ) ≤ 36 * (G.n : ℝ) ^ (2 - δ) := by
      have h2 : ((4 * G.n + 2 : ℕ) : ℝ) ^ (2 - δ) ≤ (6 * (G.n : ℝ)) ^ (2 - δ) :=
        rpow_le_of_base_le (by positivity) h4n2_le h2d_nn
      rw [Real.mul_rpow (by norm_num) hn_pos.le] at h2
      have h6 : (6 : ℝ) ^ (2 - δ) ≤ (6 : ℝ) ^ (2 : ℝ) :=
        rpow_mono_of_ge_one (by norm_num) (by linarith)
      have h6v : (6 : ℝ) ^ (2 : ℝ) = 36 := by norm_num
      rw [h6v] at h6
      exact h2.trans (mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hn_pos.le _))
    have hmaxP : max 1 (((4 * G.n + 2 : ℕ) : ℝ) ^ (3 - ε) * f qFiveA.size) ≤
        216 * F * (G.n : ℝ) ^ (3 - δ) := by
      refine max_le (by nlinarith) ?_
      by_cases hfn : 0 ≤ f qFiveA.size
      · calc ((4 * G.n + 2 : ℕ) : ℝ) ^ (3 - ε) * f qFiveA.size
            ≤ (216 * (G.n : ℝ) ^ (3 - δ)) * F := mul_le_mul hp3 hf_le hfn (by positivity)
          _ = 216 * F * (G.n : ℝ) ^ (3 - δ) := by ring
      · have : ((4 * G.n + 2 : ℕ) : ℝ) ^ (3 - ε) * f qFiveA.size ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by positivity) _) (le_of_not_ge hfn)
        nlinarith
    have hmaxUD : max 1 (((4 * G.n + 2 : ℕ) : ℝ) ^ (2 - δ) * F) ≤
        36 * F * (G.n : ℝ) ^ (2 - δ) := by
      refine max_le (by nlinarith) ?_
      have := mul_le_mul_of_nonneg_right hp2 (by linarith : 0 ≤ F)
      linarith
    have hsp0' : (sp0 : ℝ) ≤ C₁ * (216 * F) * (G.n : ℝ) ^ (3 - δ) := by
      have := hsp0_le.trans (mul_le_mul_of_nonneg_left hmaxP hC₁.le)
      linarith
    have hU' : (Umax G.n : ℝ) ≤ (C₂ * 36 * F + 1) * (G.n : ℝ) ^ (2 - δ) := by nlinarith
    have hD' : (Dmax G.n : ℝ) ≤ (C₃ * 36 * F + 1) * (G.n : ℝ) ^ (2 - δ) := by nlinarith
    have hn_mul : (G.n : ℝ) * (G.n : ℝ) ^ (2 - δ) = (G.n : ℝ) ^ (3 - δ) := by
      calc (G.n : ℝ) * (G.n : ℝ) ^ (2 - δ)
          = (G.n : ℝ) ^ (1 : ℝ) * (G.n : ℝ) ^ (2 - δ) := by rw [Real.rpow_one]
        _ = (G.n : ℝ) ^ (1 + (2 - δ)) := (Real.rpow_add hn_pos _ _).symm
        _ = (G.n : ℝ) ^ (3 - δ) := by congr 1; ring
    have hn2_le : (G.n : ℝ) * (G.n : ℝ) ≤ (G.n : ℝ) ^ (3 - δ) := by
      calc (G.n : ℝ) * (G.n : ℝ) = (G.n : ℝ) ^ (2 : ℕ) := by ring
        _ = (G.n : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ ≤ (G.n : ℝ) ^ (3 - δ) := rpow_mono_of_ge_one hn_ge1 (by linarith)
    have hn_le : (G.n : ℝ) ≤ (G.n : ℝ) ^ (3 - δ) := by
      calc (G.n : ℝ) = (G.n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (G.n : ℝ) ^ (3 - δ) := rpow_mono_of_ge_one hn_ge1 (by linarith)
    have hprodU : (G.n : ℝ) * (Umax G.n : ℝ) ≤ (C₂ * 36 * F + 1) * (G.n : ℝ) ^ (3 - δ) := by
      calc (G.n : ℝ) * (Umax G.n : ℝ)
          ≤ (G.n : ℝ) * ((C₂ * 36 * F + 1) * (G.n : ℝ) ^ (2 - δ)) :=
            mul_le_mul_of_nonneg_left hU' hn_pos.le
        _ = (C₂ * 36 * F + 1) * ((G.n : ℝ) * (G.n : ℝ) ^ (2 - δ)) := by ring
        _ = (C₂ * 36 * F + 1) * (G.n : ℝ) ^ (3 - δ) := by rw [hn_mul]
    have hprodD : (G.n : ℝ) * (Dmax G.n : ℝ) ≤ (C₃ * 36 * F + 1) * (G.n : ℝ) ^ (3 - δ) := by
      calc (G.n : ℝ) * (Dmax G.n : ℝ)
          ≤ (G.n : ℝ) * ((C₃ * 36 * F + 1) * (G.n : ℝ) ^ (2 - δ)) :=
            mul_le_mul_of_nonneg_left hD' hn_pos.le
        _ = (C₃ * 36 * F + 1) * ((G.n : ℝ) * (G.n : ℝ) ^ (2 - δ)) := by ring
        _ = (C₃ * 36 * F + 1) * (G.n : ℝ) ^ (3 - δ) := by rw [hn_mul]
    rw [hmax3]
    have hR_le : (G.n : ℝ) * (2 * (R : ℝ)) ≤ 2 * (R : ℝ) * (G.n : ℝ) ^ (3 - δ) := by
      have := mul_le_mul_of_nonneg_left hn_le (by positivity : (0 : ℝ) ≤ 2 * (R : ℝ))
      linarith
    clear * - ht hsp0' hprodU hprodD hR_le hn2_le hn_le hpow3_ge1
    dsimp only [K]
    linarith

/-- **Theorem 7.6 (`simpleApprLowerBounds`)**: Combined dynamic lower bounds for `RPQ-ApprEnum`:
1. Under `OMvHypothesis`, no dynamic approximate RPQ enumerator has arbitrary preprocessing,
   `O(|V_D|^{1-ε} f(|q|))` updates, and `O(|V_D|^{1-ε} f(|q|))` delay for any `ε > 0`.
2. Under `ComBMMHypothesis 𝒞` (for a reduction-closed combinatorial class `𝒞`), no dynamic
   approximate RPQ enumerator in `𝒞_dyn` has `O(|V_D|^{3-ε} f(|q|))` preprocessing,
   `O(|V_D|^{2-ε} f(|q|))` updates, and `O(|V_D|^{2-ε} f(|q|))` delay for any `ε > 0`. -/
theorem simpleApprLowerBounds (𝒞 : Set WordRAM) (𝒞_dyn : Set RAMDynamicEnumerator)
    (hClosedTri : ∀ M ∈ 𝒞, triangleOfBMM M ∈ 𝒞)
    (hClosedBMM : ∀ T ∈ 𝒞, bmmOfTriangle T ∈ 𝒞)
    (hEmbed : ∀ E ∈ 𝒞_dyn, triangleOfDynEnum E ∈ 𝒞) :
    (OMvHypothesis → ∀ (tP : AdjGraphDB (Fin 1) → RE (Fin 1) → ℝ) (f : ℕ → ℝ) (ε : ℝ),
      0 < ε → ¬ ∃ E : RAMDynamicEnumerator,
        E.EnumeratesApproxDynamic (Sym := Fin 1) ∧
        E.HasDynamicBounds (Sym := Fin 1) tP
          (fun D q ↦ (D.vList.length : ℝ) ^ (1 - ε) * f q.size)
          (fun D q ↦ (D.vList.length : ℝ) ^ (1 - ε) * f q.size)) ∧
    (ComBMMHypothesis 𝒞 → ∀ (f : ℕ → ℝ) (ε : ℝ), 0 < ε →
      ¬ ∃ E ∈ 𝒞_dyn,
        E.EnumeratesApproxDynamic (Sym := Fin 1) ∧
        E.HasDynamicBounds (Sym := Fin 1)
          (fun D q ↦ (D.numVerts : ℝ) ^ (3 - ε) * f q.size)
          (fun D q ↦ (D.vList.length : ℝ) ^ (2 - ε) * f q.size)
          (fun D q ↦ (D.vList.length : ℝ) ^ (2 - ε) * f q.size)) :=
  ⟨fun hOMv tP f ε hε ↦ approxOMvLowerBound hOMv tP f ε hε,
   fun hBMM f ε hε ↦ approxTriangleLowerBound 𝒞 𝒞_dyn hClosedTri hClosedBMM hEmbed hBMM f ε hε⟩

/-! ### 2. Theorem 6.3 — Conditional Lower Bounds for Dynamic `RPQ-Enum` -/

/-- **Theorem 6.3, Point 1 (`enumOMvLowerBound`)**: Under the `OMv` hypothesis, no dynamic exact
RPQ enumerator achieves arbitrary preprocessing, `O(|V_D|^{1-ε} f(|q|))` updates, and
`O(|V_D|^{1-ε} f(|q|))` delay for any `ε > 0`. -/
theorem enumOMvLowerBound (hOMv : OMvHypothesis)
    (tP : AdjGraphDB (Fin 1) → RE (Fin 1) → ℝ) (f : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ E : RAMDynamicEnumerator,
      E.EnumeratesDynamic (Sym := Fin 1) ∧
      E.HasDynamicBounds (Sym := Fin 1) tP
        (fun D q ↦ (D.vList.length : ℝ) ^ (1 - ε) * f q.size)
        (fun D q ↦ (D.vList.length : ℝ) ^ (1 - ε) * f q.size) := by
  rintro ⟨E, hDyn, hBds⟩
  exact approxOMvLowerBound hOMv tP f ε hε ⟨E, hDyn.toApprox, hBds⟩

/-- **Theorem 6.3, Point 2 (`enumTriangleLowerBound`)**: Under the `ComBMM` hypothesis for a
reduction-closed combinatorial class `𝒞`, no dynamic exact RPQ enumerator in `𝒞_dyn` achieves
`O(|V_D|^{3-ε} f(|q|))` preprocessing, `O(|V_D|^{2-ε} f(|q|))` updates, and
`O(|V_D|^{2-ε} f(|q|))` delay for any `ε > 0`. -/
theorem enumTriangleLowerBound (𝒞 : Set WordRAM) (𝒞_dyn : Set RAMDynamicEnumerator)
    (hClosedTri : ∀ M ∈ 𝒞, triangleOfBMM M ∈ 𝒞)
    (hClosedBMM : ∀ T ∈ 𝒞, bmmOfTriangle T ∈ 𝒞)
    (hEmbed : ∀ E ∈ 𝒞_dyn, triangleOfDynEnum E ∈ 𝒞)
    (hBMM : ComBMMHypothesis 𝒞)
    (f : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ E ∈ 𝒞_dyn,
      E.EnumeratesDynamic (Sym := Fin 1) ∧
      E.HasDynamicBounds (Sym := Fin 1)
        (fun D q ↦ (D.numVerts : ℝ) ^ (3 - ε) * f q.size)
        (fun D q ↦ (D.vList.length : ℝ) ^ (2 - ε) * f q.size)
        (fun D q ↦ (D.vList.length : ℝ) ^ (2 - ε) * f q.size) := by
  rintro ⟨E, hE_mem, hDyn, hBds⟩
  exact approxTriangleLowerBound 𝒞 𝒞_dyn hClosedTri hClosedBMM hEmbed hBMM f ε hε
    ⟨E, hE_mem, hDyn.toApprox, hBds⟩

/-- **Theorem 6.3 (`enumOMvTriangleLowerBoundTheorem`)**: Combined dynamic lower bounds for exact
`RPQ-Enum` under `OMvHypothesis` and `ComBMMHypothesis`. -/
theorem enumOMvTriangleLowerBoundTheorem (𝒞 : Set WordRAM) (𝒞_dyn : Set RAMDynamicEnumerator)
    (hClosedTri : ∀ M ∈ 𝒞, triangleOfBMM M ∈ 𝒞)
    (hClosedBMM : ∀ T ∈ 𝒞, bmmOfTriangle T ∈ 𝒞)
    (hEmbed : ∀ E ∈ 𝒞_dyn, triangleOfDynEnum E ∈ 𝒞) :
    (OMvHypothesis → ∀ (tP : AdjGraphDB (Fin 1) → RE (Fin 1) → ℝ) (f : ℕ → ℝ) (ε : ℝ),
      0 < ε → ¬ ∃ E : RAMDynamicEnumerator,
        E.EnumeratesDynamic (Sym := Fin 1) ∧
        E.HasDynamicBounds (Sym := Fin 1) tP
          (fun D q ↦ (D.vList.length : ℝ) ^ (1 - ε) * f q.size)
          (fun D q ↦ (D.vList.length : ℝ) ^ (1 - ε) * f q.size)) ∧
    (ComBMMHypothesis 𝒞 → ∀ (f : ℕ → ℝ) (ε : ℝ), 0 < ε →
      ¬ ∃ E ∈ 𝒞_dyn,
        E.EnumeratesDynamic (Sym := Fin 1) ∧
        E.HasDynamicBounds (Sym := Fin 1)
          (fun D q ↦ (D.numVerts : ℝ) ^ (3 - ε) * f q.size)
          (fun D q ↦ (D.vList.length : ℝ) ^ (2 - ε) * f q.size)
          (fun D q ↦ (D.vList.length : ℝ) ^ (2 - ε) * f q.size)) :=
  ⟨fun hOMv tP f ε hε ↦ enumOMvLowerBound hOMv tP f ε hε,
   fun hBMM f ε hε ↦ enumTriangleLowerBound 𝒞 𝒞_dyn hClosedTri hClosedBMM hEmbed hBMM f ε hε⟩

end

end Papers.arxiv_2101_01945

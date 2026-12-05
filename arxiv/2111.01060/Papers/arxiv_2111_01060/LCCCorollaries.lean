module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01060.AdversarialBounds
public import Papers.arxiv_2111_01060.Defs
public import Papers.arxiv_2111_01060.LCCLinearReduction
public import Papers.arxiv_2111_01060.MainCorollaries
public import Papers.arxiv_2111_01060.PrivateKeyBounds
public import Papers.arxiv_2111_01060.TwoQueryGeneral
public import Papers.arxiv_2111_01060.TwoQueryLinear

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2111_01060.LCCGeneralReduction

/-!
# Insdel Locally Correctable Code Lower Bounds (Corollary 5)

This module formalizes Corollary 5 (`intro.tex:182-199`) of Blocki, Cheng, Grigorescu, Li, Zheng,
and Zhu, *Exponential Lower Bounds for Locally Decodable and Correctable Codes for Insertions and
Deletions* (`arXiv:2111.01060`), under standard Lean axioms:

1. **Part 5A (`LCCLinearReduction` + `TwoQueryLinear`)**:
   2-query lower bounds for linear and affine binary insdel LCCs (`corollary5_linear_twoQuery_*`,
   `corollary5_affine_twoQuery_*`, `corollary5_privKey_*_twoQuery_*`).
2. **Part 5B (`LCCLinearReduction` + `AdversarialBounds` / `PrivateKeyBounds`)**:
   $q \ge 3$ exponential lower bounds for linear and affine binary insdel LCCs in both adversarial
   and private-key models (`corollary5_linear_adv_*`, `corollary5_affine_adv_*`,
   `corollary5_*_privKey_*`).
3. **Part 5C (`LCCGeneralReduction` + `TwoQueryGeneral`)**:
   2-query lower bounds for general injective binary insdel LCCs (`corollary5_lcc_twoQuery_*`).
4. **Part 5D (`LCCGeneralReduction` + `AdversarialBounds`)**:
   $q \ge 3$ adversarial lower bounds for general injective binary insdel LCCs
   (`corollary5_lcc_adv_*`).
5. **Part 5E (`LCCGeneralReduction` + Corollary 4)**:
   Super-constant query lower bounds for general injective binary insdel LCCs
   (`corollary5_lcc_superConstant_*`).

## Main declarations

* `Papers.arxiv_2111_01060.corollary5_linear_twoQuery_nonAdaptive`,
  `Papers.arxiv_2111_01060.corollary5_linear_twoQuery_adaptive`,
  `Papers.arxiv_2111_01060.corollary5_affine_twoQuery_nonAdaptive`,
  `Papers.arxiv_2111_01060.corollary5_affine_twoQuery_adaptive`:
  Linear and affine 2-query insdel LCC bounds.
* `Papers.arxiv_2111_01060.corollary5_linear_adv_nonAdaptive`,
  `Papers.arxiv_2111_01060.corollary5_linear_adv_adaptive`,
  `Papers.arxiv_2111_01060.corollary5_linear_privKey_nonAdaptive`,
  `Papers.arxiv_2111_01060.corollary5_linear_privKey_adaptive`:
  Linear $q \ge 3$ insdel LCC bounds.
* `Papers.arxiv_2111_01060.corollary5_lcc_twoQuery_nonAdaptive`,
  `Papers.arxiv_2111_01060.corollary5_lcc_twoQuery_adaptive`:
  General injective 2-query insdel LCC bounds.
* `Papers.arxiv_2111_01060.corollary5_lcc_adv_nonAdaptive`,
  `Papers.arxiv_2111_01060.corollary5_lcc_adv_adaptive`:
  General injective $q \ge 3$ insdel LCC bounds.
* `Papers.arxiv_2111_01060.corollary5_lcc_superConstant_item1`,
  `Papers.arxiv_2111_01060.corollary5_lcc_superConstant_item2a`,
  `Papers.arxiv_2111_01060.corollary5_lcc_superConstant_item2b`:
  General injective super-constant query insdel LCC bounds.

## Source correspondence

* Corollary 5 (`intro.tex:182-199`) ↔ `corollary5_*`.

-/

public section

namespace Papers.arxiv_2111_01060

/-! ### Private analytic helpers for Corollary 5 -/

private theorem one_half_le_log_two_mc : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  linarith

private theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
  rw [Real.log_sqrt hx.le] at h1
  linarith

private theorem nat_ceil_exp_add_one_le_log {L₀ : ℝ} (n : ℕ)
    (hn : Nat.ceil (Real.exp L₀) + 1 ≤ n) : L₀ ≤ Real.log (n : ℝ) := by
  have h1 : Real.exp L₀ < (n : ℝ) := by
    have hc : Real.exp L₀ ≤ (Nat.ceil (Real.exp L₀) : ℝ) := Nat.le_ceil _
    have hnR : (Nat.ceil (Real.exp L₀) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos L₀) h1).le

private theorem div_log_monoOn :
    MonotoneOn (fun u : ℝ ↦ u / Real.log u) (Set.Ici (Real.exp 1)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 1)) ?_ ?_ ?_
  · refine continuousOn_id.div
      (Real.continuousOn_log.mono fun u hu ↦ ((Real.exp_pos 1).trans_le hu).ne') fun u hu ↦ ?_
    have h1 : 1 ≤ Real.log u := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
    linarith
  · intro u hu
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := (Real.exp_pos 1).trans hu
    have h1 : 1 < Real.log u := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hu
    exact ((differentiableAt_id).div (Real.differentiableAt_log hu_pos.ne')
      (by linarith)).differentiableWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := (Real.exp_pos 1).trans hu
    have h1 : 1 < Real.log u := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hu
    have hd : HasDerivAt (fun x : ℝ ↦ x / Real.log x)
        ((1 * Real.log u - u * u⁻¹) / (Real.log u) ^ 2) u :=
      (hasDerivAt_id u).div (Real.hasDerivAt_log hu_pos.ne') (by linarith)
    rw [hd.deriv, mul_inv_cancel₀ hu_pos.ne', one_mul]
    exact div_nonneg (by linarith) (sq_nonneg _)

/-! ### Corollary 5 (`intro.tex:182-199`): Insdel LCC lower bounds -/

/-! #### Part 5A: Linear and affine 2-query binary insdel LCCs (`LCCLinearReduction`) -/

/-- **Corollary 5 (linear non-adaptive 2-query insdel LCC)** (`intro.tex:182-183, 196-199`):
any linear non-adaptive `(2, δ, ε)` binary insdel LCC `C` has dimension at most
`twoQueryLinearBound δ ε`. -/
theorem corollary5_linear_twoQuery_nonAdaptive {m : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m))
    (hC : IsNonAdaptiveSetInsdelLCC 2 δ ε (vecOfZMod2 '' (C : Set (Fin m → ZMod 2)))) :
    (Module.finrank (ZMod 2) C : ℝ) ≤ twoQueryLinearBound δ ε := by
  obtain ⟨C', hlin, _, _, hLDC⟩ := nonAdaptive_bool_linear_lcc_to_ldc C hC
  exact twoQueryLinear_upper_bound_of_linear hδ0 hε0 hLDC hlin

/-- **Corollary 5 (linear adaptive 2-query insdel LCC)**. -/
theorem corollary5_linear_twoQuery_adaptive {m : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m))
    (hC : IsSetInsdelLCC 2 δ ε (vecOfZMod2 '' (C : Set (Fin m → ZMod 2)))) :
    (Module.finrank (ZMod 2) C : ℝ) ≤ twoQueryLinearBound δ (ε / 2) := by
  obtain ⟨C', hlin, _, _, hLDC⟩ := bool_linear_lcc_to_ldc C hC
  exact twoQueryLinear_adaptive_upper_bound_of_linear hδ0 hε0 hLDC hlin

/-- **Corollary 5 (affine non-adaptive 2-query insdel LCC)**. -/
theorem corollary5_affine_twoQuery_nonAdaptive {m : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hAne : (A : Set (Fin m → ZMod 2)).Nonempty)
    (hA : IsNonAdaptiveSetInsdelLCC 2 δ ε (vecOfZMod2 '' (A : Set (Fin m → ZMod 2)))) :
    (Module.finrank (ZMod 2) A.direction : ℝ) ≤ twoQueryLinearBound δ ε := by
  obtain ⟨C', haff, _, _, hLDC⟩ := nonAdaptive_bool_affine_lcc_to_ldc A hAne hA
  exact twoQueryLinear_upper_bound hδ0 hε0 hLDC haff

/-- **Corollary 5 (affine adaptive 2-query insdel LCC)**. -/
theorem corollary5_affine_twoQuery_adaptive {m : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hAne : (A : Set (Fin m → ZMod 2)).Nonempty)
    (hA : IsSetInsdelLCC 2 δ ε (vecOfZMod2 '' (A : Set (Fin m → ZMod 2)))) :
    (Module.finrank (ZMod 2) A.direction : ℝ) ≤ twoQueryLinearBound δ (ε / 2) := by
  obtain ⟨C', haff, _, _, hLDC⟩ := bool_affine_lcc_to_ldc A hAne hA
  exact twoQueryLinear_adaptive_upper_bound hδ0 hε0 hLDC haff

/-- **Corollary 5 (private-key linear non-adaptive 2-query insdel LCC)** (`intro.tex:182-183`). -/
theorem corollary5_privKey_linear_twoQuery_nonAdaptive {Key : Type*} {m : ℕ}
    {δ ε μ_err : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : μ_err ≤ ε / 16)
    (keyDist : PMF Key) (C : TauCeti.LinearCode (ZMod 2) (Fin m))
    (hC : IsNonAdaptiveSetFieldPrivKeyInsdelLCC 2 δ ε μ_err keyDist
      (vecOfZMod2 '' (C : Set (Fin m → ZMod 2)))) :
    (Module.finrank (ZMod 2) C : ℝ) ≤ twoQueryLinearBound δ ε := by
  obtain ⟨S, _, ⟨C', hlin, _, _, hEnc⟩, hS⟩ :=
    nonAdaptive_privKey_bool_linear_lcc_to_ldc keyDist C hC
  exact twoQueryLinear_privKey_upper_bound_of_linear hδ0 hε0 hε1 hμ hS
    fun R ↦ (hEnc R).symm ▸ hlin

/-- **Corollary 5 (private-key linear adaptive 2-query insdel LCC)** (`intro.tex:182-183`). -/
theorem corollary5_privKey_linear_twoQuery_adaptive {Key : Type*} {m : ℕ}
    {δ ε μ_err : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : μ_err ≤ ε / 32)
    (keyDist : PMF Key) (C : TauCeti.LinearCode (ZMod 2) (Fin m))
    (hC : IsSetFieldPrivKeyInsdelLCC 2 δ ε μ_err keyDist
      (vecOfZMod2 '' (C : Set (Fin m → ZMod 2)))) :
    (Module.finrank (ZMod 2) C : ℝ) ≤ twoQueryLinearBound δ (ε / 2) := by
  obtain ⟨S, _, ⟨C', hlin, _, _, hEnc⟩, hS⟩ := privKey_bool_linear_lcc_to_ldc keyDist C hC
  exact twoQueryLinear_privKey_adaptive_upper_bound_of_linear hδ0 hε0 hε1 hμ hS
    fun R ↦ (hEnc R).symm ▸ hlin

/-- **Corollary 5 (private-key affine non-adaptive 2-query insdel LCC)** (`intro.tex:182-183`). -/
theorem corollary5_privKey_affine_twoQuery_nonAdaptive {Key : Type*} {m : ℕ}
    {δ ε μ_err : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : μ_err ≤ ε / 16)
    (keyDist : PMF Key) (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hAne : (A : Set (Fin m → ZMod 2)).Nonempty)
    (hA : IsNonAdaptiveSetFieldPrivKeyInsdelLCC 2 δ ε μ_err keyDist
      (vecOfZMod2 '' (A : Set (Fin m → ZMod 2)))) :
    (Module.finrank (ZMod 2) A.direction : ℝ) ≤ twoQueryLinearBound δ ε := by
  obtain ⟨S, _, ⟨C', haff, _, _, hEnc⟩, hS⟩ :=
    nonAdaptive_privKey_bool_affine_lcc_to_ldc keyDist A hAne hA
  exact twoQueryLinear_privKey_upper_bound hδ0 hε0 hε1 hμ hS fun R ↦ (hEnc R).symm ▸ haff

/-- **Corollary 5 (private-key affine adaptive 2-query insdel LCC)** (`intro.tex:182-183`). -/
theorem corollary5_privKey_affine_twoQuery_adaptive {Key : Type*} {m : ℕ}
    {δ ε μ_err : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : μ_err ≤ ε / 32)
    (keyDist : PMF Key) (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hAne : (A : Set (Fin m → ZMod 2)).Nonempty)
    (hA : IsSetFieldPrivKeyInsdelLCC 2 δ ε μ_err keyDist
      (vecOfZMod2 '' (A : Set (Fin m → ZMod 2)))) :
    (Module.finrank (ZMod 2) A.direction : ℝ) ≤ twoQueryLinearBound δ (ε / 2) := by
  obtain ⟨S, _, ⟨C', haff, _, _, hEnc⟩, hS⟩ := privKey_bool_affine_lcc_to_ldc keyDist A hAne hA
  exact twoQueryLinear_privKey_adaptive_upper_bound hδ0 hε0 hε1 hμ hS
    fun R ↦ (hEnc R).symm ▸ haff

/-! #### Part 5B: Linear and affine `q ≥ 3` binary insdel LCCs -/

/-- **Corollary 5 (linear non-adaptive `q ≥ 3` insdel LCC, adversarial channels)**. -/
theorem corollary5_linear_adv_nonAdaptive {m q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (C : TauCeti.LinearCode (ZMod 2) (Fin m))
    (hdim : advMinN q δ ε ≤ Module.finrank (ZMod 2) C)
    (hC : IsNonAdaptiveSetInsdelLCC q δ ε (vecOfZMod2 '' (C : Set (Fin m → ZMod 2)))) :
    Real.exp (advExpConst *
        (δ / (Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
        (ε ^ 3 * (Module.finrank (ZMod 2) C : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ) := by
  obtain ⟨_, _, _, _, hLDC⟩ := nonAdaptive_bool_linear_lcc_to_ldc C hC
  exact obliviousLB_adv_exp hq hδ0 hε0 hdim hLDC

/-- **Corollary 5 (linear adaptive `q ≥ 3` insdel LCC, adversarial channels)**. -/
theorem corollary5_linear_adv_adaptive {m q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (C : TauCeti.LinearCode (ZMod 2) (Fin m))
    (hdim : advMinN q δ (ε / (2 : ℝ) ^ (q - 1)) ≤ Module.finrank (ZMod 2) C)
    (hC : IsSetInsdelLCC q δ ε (vecOfZMod2 '' (C : Set (Fin m → ZMod 2)))) :
    Real.exp (advAdaptExpConst *
        (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
        (ε ^ 3 * (Module.finrank (ZMod 2) C : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ) := by
  obtain ⟨_, _, _, _, hLDC⟩ := bool_linear_lcc_to_ldc C hC
  exact adaptiveLB_adv_exp hq hδ0 hε0 hdim hLDC

/-- **Corollary 5 (affine non-adaptive `q ≥ 3` insdel LCC, adversarial channels)**. -/
theorem corollary5_affine_adv_nonAdaptive {m q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hAne : (A : Set (Fin m → ZMod 2)).Nonempty)
    (hdim : advMinN q δ ε ≤ Module.finrank (ZMod 2) A.direction)
    (hA : IsNonAdaptiveSetInsdelLCC q δ ε (vecOfZMod2 '' (A : Set (Fin m → ZMod 2)))) :
    Real.exp (advExpConst *
        (δ / (Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
        (ε ^ 3 * (Module.finrank (ZMod 2) A.direction : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤
      4 * (m : ℝ) := by
  obtain ⟨_, _, _, _, hLDC⟩ := nonAdaptive_bool_affine_lcc_to_ldc A hAne hA
  exact obliviousLB_adv_exp hq hδ0 hε0 hdim hLDC

/-- **Corollary 5 (affine adaptive `q ≥ 3` insdel LCC, adversarial channels)**. -/
theorem corollary5_affine_adv_adaptive {m q : ℕ} {δ ε : ℝ} (hq : 3 ≤ q) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hAne : (A : Set (Fin m → ZMod 2)).Nonempty)
    (hdim : advMinN q δ (ε / (2 : ℝ) ^ (q - 1)) ≤ Module.finrank (ZMod 2) A.direction)
    (hA : IsSetInsdelLCC q δ ε (vecOfZMod2 '' (A : Set (Fin m → ZMod 2)))) :
    Real.exp (advAdaptExpConst *
        (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
        (ε ^ 3 * (Module.finrank (ZMod 2) A.direction : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤
      4 * (m : ℝ) := by
  obtain ⟨_, _, _, _, hLDC⟩ := bool_affine_lcc_to_ldc A hAne hA
  exact adaptiveLB_adv_exp hq hδ0 hε0 hdim hLDC

/-- **Corollary 5 (private-key linear non-adaptive `q ≥ 3` insdel LCC)** (`intro.tex:182-183`). -/
theorem corollary5_linear_privKey_nonAdaptive {Key : Type*} {m q : ℕ} {δ ε μ_err : ℝ}
    (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : μ_err ≤ ε / 16)
    (keyDist : PMF Key) (C : TauCeti.LinearCode (ZMod 2) (Fin m))
    (hdim : 1 ≤ Module.finrank (ZMod 2) C)
    (hC : IsNonAdaptiveSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist
      (vecOfZMod2 '' (C : Set (Fin m → ZMod 2)))) :
    Real.exp (oblExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * (Module.finrank (ZMod 2) C : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ) := by
  obtain ⟨S, _, _, hS⟩ := nonAdaptive_privKey_bool_linear_lcc_to_ldc keyDist C hC
  exact obliviousLB_privKey_exp_lower_bound hdim hq hδ0 hε0 hε1 hμ hS

/-- **Corollary 5 (private-key linear adaptive `q ≥ 3` insdel LCC)** (`intro.tex:182-183`). -/
theorem corollary5_linear_privKey_adaptive {Key : Type*} {m q : ℕ} {δ ε μ_err : ℝ}
    (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hμ : μ_err ≤ ε / (16 * (2 : ℝ) ^ (q - 1))) (keyDist : PMF Key)
    (C : TauCeti.LinearCode (ZMod 2) (Fin m)) (hdim : 1 ≤ Module.finrank (ZMod 2) C)
    (hC : IsSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist
      (vecOfZMod2 '' (C : Set (Fin m → ZMod 2)))) :
    Real.exp (oblAdaptExpConst * (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * (Module.finrank (ZMod 2) C : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ) := by
  obtain ⟨S, _, _, hS⟩ := privKey_bool_linear_lcc_to_ldc keyDist C hC
  exact adaptiveLB_privKey_exp hdim hq hδ0 hε0 hε1 hμ hS

/-- **Corollary 5 (private-key affine non-adaptive `q ≥ 3` insdel LCC)** (`intro.tex:182-183`). -/
theorem corollary5_affine_privKey_nonAdaptive {Key : Type*} {m q : ℕ} {δ ε μ_err : ℝ}
    (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hμ : μ_err ≤ ε / 16)
    (keyDist : PMF Key) (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hAne : (A : Set (Fin m → ZMod 2)).Nonempty)
    (hdim : 1 ≤ Module.finrank (ZMod 2) A.direction)
    (hA : IsNonAdaptiveSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist
      (vecOfZMod2 '' (A : Set (Fin m → ZMod 2)))) :
    Real.exp (oblExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * (Module.finrank (ZMod 2) A.direction : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤
      4 * (m : ℝ) := by
  obtain ⟨S, _, _, hS⟩ := nonAdaptive_privKey_bool_affine_lcc_to_ldc keyDist A hAne hA
  exact obliviousLB_privKey_exp_lower_bound hdim hq hδ0 hε0 hε1 hμ hS

/-- **Corollary 5 (private-key affine adaptive `q ≥ 3` insdel LCC)** (`intro.tex:182-183`). -/
theorem corollary5_affine_privKey_adaptive {Key : Type*} {m q : ℕ} {δ ε μ_err : ℝ}
    (hq : 3 ≤ q) (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hμ : μ_err ≤ ε / (16 * (2 : ℝ) ^ (q - 1))) (keyDist : PMF Key)
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hAne : (A : Set (Fin m → ZMod 2)).Nonempty)
    (hdim : 1 ≤ Module.finrank (ZMod 2) A.direction)
    (hA : IsSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist
      (vecOfZMod2 '' (A : Set (Fin m → ZMod 2)))) :
    Real.exp (oblAdaptExpConst * (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * (Module.finrank (ZMod 2) A.direction : ℝ)) ^ ((2 * (q : ℝ) - 3)⁻¹)) ≤
      4 * (m : ℝ) := by
  obtain ⟨S, _, _, hS⟩ := privKey_bool_affine_lcc_to_ldc keyDist A hAne hA
  exact adaptiveLB_privKey_exp hdim hq hδ0 hε0 hε1 hμ hS

/-! #### Part 5C: General injective 2-query binary insdel LCCs (`LCCGeneralReduction`) -/

private theorem log_inv_delta_pos_of_lt_half {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) :
    0 < Real.log (1 / δ) :=
  Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)

/-- **Corollary 5 (general injective non-adaptive 2-query insdel LCC, injective encoding)**
(`intro.tex:196-199`). -/
theorem corollary5_lcc_twoQuery_nonAdaptive {k m : ℕ} {δ ε : ℝ} (hk : 1 ≤ k) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) {C : (Fin k → Bool) → (Fin m → Bool)} (hC_inj : Function.Injective C)
    (hC : IsNonAdaptiveInsdelLCC 2 δ ε C) :
    Real.exp ((twoQueryGeneralExpRate δ ε / 18) * ((k : ℝ) / Real.log (1 / δ))) ≤
      2 * (m : ℝ) := by
  obtain ⟨k', C', hk', hk'_ge, hC'⟩ := nonAdaptive_lcc_to_ldc_reduction hk hδ0 hε0 hC_inj hC
  have hε1 : ε ≤ 1 / 2 := hC'.isInsdelLDC.eps_le_half hk' hδ0.le
  have hrate : 0 < twoQueryGeneralExpRate δ ε := twoQueryGeneralExpRate_pos hδ0 hε0 hε1
  have hexp := twoQueryGeneral_exp_lower_bound hk' hδ0 hε0 hC'
  have hmul : (twoQueryGeneralExpRate δ ε / 18) * ((k : ℝ) / Real.log (1 / δ)) ≤
      twoQueryGeneralExpRate δ ε * (k' : ℝ) := by
    rw [show (twoQueryGeneralExpRate δ ε / 18) * ((k : ℝ) / Real.log (1 / δ)) =
        twoQueryGeneralExpRate δ ε * ((1 / 18 : ℝ) * ((k : ℝ) / Real.log (1 / δ))) by ring]
    exact mul_le_mul_of_nonneg_left hk'_ge hrate.le
  exact (Real.exp_le_exp.mpr hmul).trans hexp

/-- **Corollary 5 (general injective adaptive 2-query insdel LCC, injective encoding)**
(`intro.tex:196-199`). -/
theorem corollary5_lcc_twoQuery_adaptive {k m : ℕ} {δ ε : ℝ} (hk : 1 ≤ k) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) {C : (Fin k → Bool) → (Fin m → Bool)} (hC_inj : Function.Injective C)
    (hC : IsInsdelLCC 2 δ ε C) :
    Real.exp ((twoQueryGeneralExpRate δ (ε / 2) / 18) * ((k : ℝ) / Real.log (1 / δ))) ≤
      2 * (m : ℝ) := by
  obtain ⟨k', C', hk', hk'_ge, hC'⟩ := lcc_to_ldc_reduction hk hδ0 hε0 hC_inj hC
  have hε1 : ε ≤ 1 / 2 := hC'.eps_le_half hk' hδ0.le
  have hrate : 0 < twoQueryGeneralExpRate δ (ε / 2) :=
    twoQueryGeneralExpRate_pos hδ0 (by positivity) (by linarith)
  have hexp := twoQueryGeneral_adaptive_exp_lower_bound hk' hδ0 hε0 hC'
  have hmul : (twoQueryGeneralExpRate δ (ε / 2) / 18) * ((k : ℝ) / Real.log (1 / δ)) ≤
      twoQueryGeneralExpRate δ (ε / 2) * (k' : ℝ) := by
    rw [show (twoQueryGeneralExpRate δ (ε / 2) / 18) * ((k : ℝ) / Real.log (1 / δ)) =
        twoQueryGeneralExpRate δ (ε / 2) * ((1 / 18 : ℝ) * ((k : ℝ) / Real.log (1 / δ))) by ring]
    exact mul_le_mul_of_nonneg_left hk'_ge hrate.le
  exact (Real.exp_le_exp.mpr hmul).trans hexp

/-! #### Part 5D: General injective `q ≥ 3` binary insdel LCCs (`LCCGeneralReduction`) -/

private theorem lcc_adv_minN_le {k k' : ℕ} {δ : ℝ} {m₀ : ℕ} (hlogδ : 0 < Real.log (1 / δ))
    (hk_min : 18 * Real.log (1 / δ) * (m₀ : ℝ) ≤ (k : ℝ))
    (hk'_ge : (1 / 18 : ℝ) * ((k : ℝ) / Real.log (1 / δ)) ≤ (k' : ℝ)) :
    m₀ ≤ k' := by
  have h1 : (m₀ : ℝ) ≤ (1 / 18 : ℝ) * ((k : ℝ) / Real.log (1 / δ)) := by
    rw [show (1 / 18 : ℝ) * ((k : ℝ) / Real.log (1 / δ)) =
        (k : ℝ) / (18 * Real.log (1 / δ)) by ring, le_div_iff₀ (by positivity)]
    linarith
  exact_mod_cast h1.trans hk'_ge

private theorem lcc_adv_lift_exp {k k' m q : ℕ} {δ ε coeff : ℝ} (hq : 3 ≤ q) (hε0 : 0 < ε)
    (hlogδ : 0 < Real.log (1 / δ)) (hcoeff : 0 ≤ coeff)
    (hk'_ge : (1 / 18 : ℝ) * ((k : ℝ) / Real.log (1 / δ)) ≤ (k' : ℝ))
    (hexp : Real.exp (coeff * (ε ^ 3 * (k' : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ)) :
    Real.exp (coeff * (ε ^ 3 * ((k : ℝ) / (18 * Real.log (1 / δ)))) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤
      4 * (m : ℝ) := by
  have h2q4_pos : 0 < 2 * (q : ℝ) - 4 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hk'_ge' : (k : ℝ) / (18 * Real.log (1 / δ)) ≤ (k' : ℝ) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hk'_ge
  have hrpow : (ε ^ 3 * ((k : ℝ) / (18 * Real.log (1 / δ)))) ^ ((2 * (q : ℝ) - 4)⁻¹) ≤
      (ε ^ 3 * (k' : ℝ)) ^ ((2 * (q : ℝ) - 4)⁻¹) :=
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left hk'_ge' (by positivity)) (inv_pos.mpr h2q4_pos).le
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow hcoeff)).trans hexp

/-- **Corollary 5 (general injective non-adaptive `q ≥ 3` insdel LCC, adversarial channels)**. -/
theorem corollary5_lcc_adv_nonAdaptive {k m q : ℕ} {δ ε : ℝ} (hk : 1 ≤ k) (hq : 3 ≤ q)
    (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hk_min : 18 * Real.log (1 / δ) * (advMinN q δ ε : ℝ) ≤ (k : ℝ))
    {C : (Fin k → Bool) → (Fin m → Bool)} (hC_inj : Function.Injective C)
    (hC : IsNonAdaptiveInsdelLCC q δ ε C) :
    Real.exp (advExpConst *
        (δ / (Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
        (ε ^ 3 * ((k : ℝ) / (18 * Real.log (1 / δ)))) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ) := by
  have hδ_lt : δ < 1 / 2 := IsInsdelLCC.delta_lt_half hk hε0 hC_inj hC.isInsdelLCC
  have hlogδ : 0 < Real.log (1 / δ) := log_inv_delta_pos_of_lt_half hδ0 hδ_lt
  obtain ⟨k', C', _, hk'_ge, hC'⟩ := nonAdaptive_lcc_to_ldc_reduction hk hδ0 hε0 hC_inj hC
  have hk'_min := lcc_adv_minN_le hlogδ hk_min hk'_ge
  have hexp := obliviousLB_adv_exp hq hδ0 hε0 hk'_min hC'
  exact lcc_adv_lift_exp hq hε0 hlogδ
    (mul_nonneg advExpConst_pos.le (Real.rpow_nonneg (by positivity) _)) hk'_ge hexp

/-- **Corollary 5 (general injective non-adaptive `q = 3` insdel LCC)**. -/
theorem corollary5_lcc_adv_nonAdaptive_q3 {k m : ℕ} {δ ε : ℝ} (hk : 1 ≤ k) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (hk_min : 18 * Real.log (1 / δ) * (advMinN 3 δ ε : ℝ) ≤ (k : ℝ))
    {C : (Fin k → Bool) → (Fin m → Bool)} (hC_inj : Function.Injective C)
    (hC : IsNonAdaptiveInsdelLCC 3 δ ε C) :
    Real.exp (advExpConst * (δ / (Real.log (3 / ε)) ^ 2) ^ (3 / 2 : ℝ) *
        Real.sqrt (ε ^ 3 * ((k : ℝ) / (18 * Real.log (1 / δ))))) ≤ 4 * (m : ℝ) := by
  have h := corollary5_lcc_adv_nonAdaptive hk le_rfl hδ0 hε0 hk_min hC_inj hC
  have hsqrt : (ε ^ 3 * ((k : ℝ) / (18 * Real.log (1 / δ)))) ^ ((2 * (3 : ℝ) - 4)⁻¹) =
      Real.sqrt (ε ^ 3 * ((k : ℝ) / (18 * Real.log (1 / δ)))) := by
    rw [Real.sqrt_eq_rpow]; congr 1; norm_num
  have h32 : (3 : ℝ) / (2 * (3 : ℝ) - 4) = (3 / 2 : ℝ) := by norm_num
  simpa only [Nat.cast_ofNat, hsqrt, h32] using h

/-- **Corollary 5 (general injective non-adaptive `q ≥ 4` insdel LCC)**. -/
theorem corollary5_lcc_adv_nonAdaptive_qge4 {k m q : ℕ} {δ ε : ℝ} (hk : 1 ≤ k) (hq : 4 ≤ q)
    (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hk_min : 18 * Real.log (1 / δ) * (advMinN q δ ε : ℝ) ≤ (k : ℝ))
    {C : (Fin k → Bool) → (Fin m → Bool)} (hC_inj : Function.Injective C)
    (hC : IsNonAdaptiveInsdelLCC q δ ε C) :
    Real.exp (advExpConst * (δ / (Real.log ((q : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * ((k : ℝ) / (18 * Real.log (1 / δ)))) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ) := by
  have hδ_lt : δ < 1 / 2 := IsInsdelLCC.delta_lt_half hk hε0 hC_inj hC.isInsdelLCC
  have hlogδ : 0 < Real.log (1 / δ) := log_inv_delta_pos_of_lt_half hδ0 hδ_lt
  obtain ⟨k', C', _, hk'_ge, hC'⟩ := nonAdaptive_lcc_to_ldc_reduction hk hδ0 hε0 hC_inj hC
  have hk'_min := lcc_adv_minN_le hlogδ hk_min hk'_ge
  have hexp := obliviousLB_adv_exp_qge4 hq hδ0 hε0 hk'_min hC'
  exact lcc_adv_lift_exp (by omega : 3 ≤ q) hε0 hlogδ
    (mul_nonneg advExpConst_pos.le (by positivity)) hk'_ge hexp

/-- **Corollary 5 (general injective adaptive `q ≥ 3` insdel LCC, adversarial channels)**. -/
theorem corollary5_lcc_adv_adaptive {k m q : ℕ} {δ ε : ℝ} (hk : 1 ≤ k) (hq : 3 ≤ q)
    (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hk_min : 18 * Real.log (1 / δ) * (advMinN q δ (ε / (2 : ℝ) ^ (q - 1)) : ℝ) ≤ (k : ℝ))
    {C : (Fin k → Bool) → (Fin m → Bool)} (hC_inj : Function.Injective C)
    (hC : IsInsdelLCC q δ ε C) :
    Real.exp (advAdaptExpConst *
        (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) ^ ((q : ℝ) / (2 * (q : ℝ) - 4)) *
        (ε ^ 3 * ((k : ℝ) / (18 * Real.log (1 / δ)))) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ) := by
  have hδ_lt : δ < 1 / 2 := IsInsdelLCC.delta_lt_half hk hε0 hC_inj hC
  have hlogδ : 0 < Real.log (1 / δ) := log_inv_delta_pos_of_lt_half hδ0 hδ_lt
  obtain ⟨k', C', _, hk'_ge, hC'⟩ := lcc_to_ldc_reduction hk hδ0 hε0 hC_inj hC
  have hk'_min := lcc_adv_minN_le hlogδ hk_min hk'_ge
  have hexp := adaptiveLB_adv_exp hq hδ0 hε0 hk'_min hC'
  exact lcc_adv_lift_exp hq hε0 hlogδ
    (mul_nonneg advAdaptExpConst_pos.le (Real.rpow_nonneg (by positivity) _)) hk'_ge hexp

/-- **Corollary 5 (general injective adaptive `q = 3` insdel LCC)**. -/
theorem corollary5_lcc_adv_adaptive_q3 {k m : ℕ} {δ ε : ℝ} (hk : 1 ≤ k) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (hk_min : 18 * Real.log (1 / δ) * (advMinN 3 δ (ε / 4) : ℝ) ≤ (k : ℝ))
    {C : (Fin k → Bool) → (Fin m → Bool)} (hC_inj : Function.Injective C)
    (hC : IsInsdelLCC 3 δ ε C) :
    Real.exp (advAdaptExpConst * (δ / (3 + Real.log (3 / ε)) ^ 2) ^ (3 / 2 : ℝ) *
        Real.sqrt (ε ^ 3 * ((k : ℝ) / (18 * Real.log (1 / δ))))) ≤ 4 * (m : ℝ) := by
  have hk' : 18 * Real.log (1 / δ) * (advMinN 3 δ (ε / (2 : ℝ) ^ (3 - 1)) : ℝ) ≤ (k : ℝ) := by
    simpa only [show (3 - 1 : ℕ) = 2 by rfl, show (2 : ℝ) ^ 2 = 4 by norm_num] using hk_min
  have h := corollary5_lcc_adv_adaptive hk le_rfl hδ0 hε0 hk' hC_inj hC
  have hsqrt : (ε ^ 3 * ((k : ℝ) / (18 * Real.log (1 / δ)))) ^ ((2 * (3 : ℝ) - 4)⁻¹) =
      Real.sqrt (ε ^ 3 * ((k : ℝ) / (18 * Real.log (1 / δ)))) := by
    rw [Real.sqrt_eq_rpow]; congr 1; norm_num
  have h32 : (3 : ℝ) / (2 * (3 : ℝ) - 4) = (3 / 2 : ℝ) := by norm_num
  simpa only [Nat.cast_ofNat, hsqrt, h32] using h

/-- **Corollary 5 (general injective adaptive `q ≥ 4` insdel LCC)**. -/
theorem corollary5_lcc_adv_adaptive_qge4 {k m q : ℕ} {δ ε : ℝ} (hk : 1 ≤ k) (hq : 4 ≤ q)
    (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hk_min : 18 * Real.log (1 / δ) * (advMinN q δ (ε / (2 : ℝ) ^ (q - 1)) : ℝ) ≤ (k : ℝ))
    {C : (Fin k → Bool) → (Fin m → Bool)} (hC_inj : Function.Injective C)
    (hC : IsInsdelLCC q δ ε C) :
    Real.exp (advAdaptExpConst * (δ / ((q : ℝ) + Real.log ((q : ℝ) / ε)) ^ 2) *
        (ε ^ 3 * ((k : ℝ) / (18 * Real.log (1 / δ)))) ^ ((2 * (q : ℝ) - 4)⁻¹)) ≤ 4 * (m : ℝ) := by
  have hδ_lt : δ < 1 / 2 := IsInsdelLCC.delta_lt_half hk hε0 hC_inj hC
  have hlogδ : 0 < Real.log (1 / δ) := log_inv_delta_pos_of_lt_half hδ0 hδ_lt
  obtain ⟨k', C', _, hk'_ge, hC'⟩ := lcc_to_ldc_reduction hk hδ0 hε0 hC_inj hC
  have hk'_min := lcc_adv_minN_le hlogδ hk_min hk'_ge
  have hexp := adaptiveLB_adv_exp_qge4 hq hδ0 hε0 hk'_min hC'
  exact lcc_adv_lift_exp (by omega : 3 ≤ q) hε0 hlogδ
    (mul_nonneg advAdaptExpConst_pos.le (by positivity)) hk'_ge hexp

/-! #### Part 5E: General injective super-constant-query binary insdel LCCs -/

/-- **Corollary 5 (general injective insdel LCC, Corollary 4 Item 1, `q = O(log log k)`)**
(`intro.tex:148, 196-199`). -/
theorem corollary5_lcc_superConstant_item1 {A δ ε : ℝ} (hA : 0 < A) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {k m q : ℕ} {C : (Fin k → Bool) → (Fin m → Bool)},
      N₀ ≤ k → (q : ℝ) ≤ A * Real.log (Real.log (k : ℝ)) →
      Function.Injective C → IsInsdelLCC q δ ε C →
      Real.exp (Real.exp (Real.log (k : ℝ) / (32 * A * Real.log (Real.log (k : ℝ))))) ≤
        (m : ℝ) := by
  by_cases hδ_half : δ < 1 / 2
  · obtain ⟨N₁, hN₁⟩ :=
      corollary4_publicKey_item1 (A := (4 / 3 : ℝ) * A) (by positivity) hδ0 hε0
    have hlogδ : 0 < Real.log (1 / δ) := log_inv_delta_pos_of_lt_half hδ0 hδ_half
    let Cδ : ℝ := Real.log (18 * Real.log (1 / δ))
    let L₀ : ℝ := max (max (4 * Cδ) (4 * Real.exp 1))
      (max (4 * Real.log (max N₁ 1 : ℝ)) (Real.exp (4 * Real.log (4 / 3))))
    refine ⟨Nat.ceil (Real.exp L₀) + 1, fun {k m q C} hk hq hC_inj hC ↦ ?_⟩
    have hk1 : 1 ≤ k := le_trans (by omega : 1 ≤ Nat.ceil (Real.exp L₀) + 1) hk
    obtain ⟨k', C', hk', hk'_ge, hC'⟩ := lcc_to_ldc_reduction hk1 hδ0 hε0 hC_inj hC
    have hL_ge : L₀ ≤ Real.log (k : ℝ) := nat_ceil_exp_add_one_le_log k hk
    set L : ℝ := Real.log (k : ℝ)
    set L' : ℝ := Real.log (k' : ℝ)
    have hL_Cδ : 4 * Cδ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL_ge)
    have hL_exp1 : 4 * Real.exp 1 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL_ge)
    have hL_N1 : 4 * Real.log (max N₁ 1 : ℝ) ≤ L :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hL_ge)
    have hL_43 : Real.exp (4 * Real.log (4 / 3)) ≤ L :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hL_ge)
    have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_exp1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hL'_lb : (3 / 4 : ℝ) * L ≤ L' := by
      have hk'_ge' : (k : ℝ) / (18 * Real.log (1 / δ)) ≤ (k' : ℝ) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hk'_ge
      have hlog_ge : Real.log ((k : ℝ) / (18 * Real.log (1 / δ))) ≤ L' :=
        Real.log_le_log (by positivity) hk'_ge'
      rw [Real.log_div hk_pos.ne' (by positivity)] at hlog_ge
      change L - Cδ ≤ L' at hlog_ge
      linarith
    have hk'_N1 : N₁ ≤ k' := by
      have h1 : Real.log (max N₁ 1 : ℝ) ≤ L' := by linarith
      have hm_pos : (0 : ℝ) < (max N₁ 1 : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₁ 1)
      have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'
      have h2 : (max N₁ 1 : ℝ) ≤ (k' : ℝ) :=
        (Real.log_le_log_iff hm_pos hk'_pos).mp h1
      exact (le_max_left N₁ 1).trans (by exact_mod_cast h2)
    have hLL_43 : 4 * Real.log (4 / 3) ≤ Real.log L := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL_43
    have hL34_pos : 0 < (3 / 4 : ℝ) * L := by positivity
    have hLL'_ge : (3 / 4 : ℝ) * Real.log L ≤ Real.log L' := by
      have h1 : Real.log ((3 / 4 : ℝ) * L) ≤ Real.log L' := Real.log_le_log hL34_pos hL'_lb
      rw [Real.log_mul (by norm_num) hL_pos.ne',
        show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv] at h1
      linarith
    have hq' : (q : ℝ) ≤ ((4 / 3 : ℝ) * A) * Real.log L' := by
      calc
        (q : ℝ) ≤ A * Real.log L := hq
        _ = ((4 / 3 : ℝ) * A) * ((3 / 4 : ℝ) * Real.log L) := by ring
        _ ≤ ((4 / 3 : ℝ) * A) * Real.log L' :=
            mul_le_mul_of_nonneg_left hLL'_ge (by positivity)
    have hldc := hN₁ hk'_N1 hq' hC'
    have h34_exp : Real.exp 1 ≤ (3 / 4 : ℝ) * L := by linarith
    have hmono : ((3 / 4 : ℝ) * L) / Real.log ((3 / 4 : ℝ) * L) ≤ L' / Real.log L' :=
      div_log_monoOn h34_exp (h34_exp.trans hL'_lb) hL'_lb
    have hlog_34_pos : 0 < Real.log ((3 / 4 : ℝ) * L) := by
      have h1 : 1 ≤ Real.log ((3 / 4 : ℝ) * L) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h34_exp
      linarith
    have hlog_34_le : Real.log ((3 / 4 : ℝ) * L) ≤ Real.log L :=
      Real.log_le_log hL34_pos (by linarith)
    have hdiv_le : ((3 / 4 : ℝ) * L) / Real.log L ≤
        ((3 / 4 : ℝ) * L) / Real.log ((3 / 4 : ℝ) * L) :=
      div_le_div_of_nonneg_left hL34_pos.le hlog_34_pos hlog_34_le
    have hratio : L / (32 * A * Real.log L) ≤ L' / (16 * ((4 / 3 : ℝ) * A) * Real.log L') := by
      have hA_pos : 0 < 16 * ((4 / 3 : ℝ) * A) := by positivity
      have h1 : (((3 / 4 : ℝ) * L) / Real.log L) / (16 * ((4 / 3 : ℝ) * A)) ≤
          (L' / Real.log L') / (16 * ((4 / 3 : ℝ) * A)) :=
        div_le_div_of_nonneg_right (hdiv_le.trans hmono) hA_pos.le
      have hLL_pos : 0 < Real.log L := hlog_34_pos.trans_le hlog_34_le
      have h2 : L / (32 * A * Real.log L) ≤
          (((3 / 4 : ℝ) * L) / Real.log L) / (16 * ((4 / 3 : ℝ) * A)) := by
        rw [show (((3 / 4 : ℝ) * L) / Real.log L) / (16 * ((4 / 3 : ℝ) * A)) =
            (9 / 256 : ℝ) * (L / (A * Real.log L)) by ring,
          show L / (32 * A * Real.log L) = (8 / 256 : ℝ) * (L / (A * Real.log L)) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      exact h2.trans (h1.trans_eq (by ring))
    exact (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hratio)).trans hldc
  · refine ⟨1, fun {k m q C} hk _ hC_inj hC ↦ ?_⟩
    exact absurd (IsInsdelLCC.delta_lt_half hk hε0 hC_inj hC) hδ_half

/-- **Corollary 5 (general injective insdel LCC, Corollary 4 Item 2a,
`q ≤ log k / (2 * c * log log k)` with `c > 3`)** (`intro.tex:149-150, 196-199`). -/
theorem corollary5_lcc_superConstant_item2a {c δ ε : ℝ} (hc : 3 < c) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {k m q : ℕ} {C : (Fin k → Bool) → (Fin m → Bool)},
      N₀ ≤ k → (q : ℝ) ≤ Real.log (k : ℝ) / (2 * c * Real.log (Real.log (k : ℝ))) →
      Function.Injective C → IsInsdelLCC q δ ε C →
      Real.exp ((oblAdaptExpConst * δ * ε /
          (8 * (18 * Real.log (1 / δ)) ^ (1 / 3 : ℝ))) * (Real.log (k : ℝ)) ^ (c - 2)) ≤
        (m : ℝ) := by
  by_cases hδ_half : δ < 1 / 2
  · by_cases hε1 : ε ≤ 1 / 2
    · have hlogδ_gt : (1 / 2 : ℝ) < Real.log (1 / δ) :=
        one_half_le_log_two_mc.trans_lt
          (Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hδ0]; linarith))
      let α : ℝ := (18 * Real.log (1 / δ))⁻¹
      have hα0 : 0 < α := by dsimp only [α]; positivity
      have hα1 : α ≤ 1 := by
        dsimp only [α]
        rw [inv_le_one_iff₀]
        right
        linarith
      obtain ⟨L₀, _, hL₀⟩ := cor4_analytic_item2a_scaled hc hδ0 hε0 hε1 hα0 hα1
      let L₀' : ℝ := max L₀ (max (Real.exp 1) ((12 * c) ^ 2))
      refine ⟨Nat.ceil (Real.exp L₀') + 1, fun {k m q C} hk hq hC_inj hC ↦ ?_⟩
      have hk1 : 1 ≤ k := le_trans (by omega : 1 ≤ Nat.ceil (Real.exp L₀') + 1) hk
      obtain ⟨k', C', hk', hk'_ge, hC'⟩ := lcc_to_ldc_reduction hk1 hδ0 hε0 hC_inj hC
      have hL_ge' : L₀' ≤ Real.log (k : ℝ) := nat_ceil_exp_add_one_le_log k hk
      have hL_ge : L₀ ≤ Real.log (k : ℝ) := (le_max_left _ _).trans hL_ge'
      have hL_exp1 : Real.exp 1 ≤ Real.log (k : ℝ) :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hL_ge')
      have hL_12c : (12 * c) ^ 2 ≤ Real.log (k : ℝ) :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hL_ge')
      have hL_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hL_exp1
      have hLL_ge1 : 1 ≤ Real.log (Real.log (k : ℝ)) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL_exp1
      have h3_le : (3 : ℝ) ≤ Real.log (k : ℝ) / (2 * c * Real.log (Real.log (k : ℝ))) := by
        rw [le_div_iff₀ (by positivity)]
        have hsqrt_ge : 12 * c ≤ Real.sqrt (Real.log (k : ℝ)) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 12 * c)]
          exact Real.sqrt_le_sqrt hL_12c
        have hmul : 12 * c * Real.sqrt (Real.log (k : ℝ)) ≤
            Real.sqrt (Real.log (k : ℝ)) * Real.sqrt (Real.log (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt hL_pos.le] at hmul
        have hlog_sq := log_le_two_sqrt hL_pos
        nlinarith
      have hq'_le : ((max q 3 : ℕ) : ℝ) ≤
          Real.log (k : ℝ) / (2 * c * Real.log (Real.log (k : ℝ))) := by
        push_cast; exact max_le hq h3_le
      have hC'' : IsInsdelLDC (max q 3) δ ε C' := hC'.mono_q (le_max_left q 3)
      have hbound := adaptiveLB_obl_exp hk' (le_max_right q 3) hδ0 hε0 hC''
      have hk'_ge' : α * (k : ℝ) ≤ (k' : ℝ) := by
        simpa [α, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hk'_ge
      have h2q3_pos : 0 < 2 * ((max q 3 : ℕ) : ℝ) - 3 := by
        have : (3 : ℝ) ≤ ((max q 3 : ℕ) : ℝ) := by exact_mod_cast le_max_right q 3
        linarith
      have hstep : Real.exp (oblAdaptExpConst * (δ / (((max q 3 : ℕ) : ℝ) +
            Real.log (((max q 3 : ℕ) : ℝ) / ε)) ^ 2) *
          (ε ^ 3 * (α * (k : ℝ))) ^ ((2 * ((max q 3 : ℕ) : ℝ) - 3)⁻¹)) ≤ 4 * (m : ℝ) := by
        have hrpow := Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hk'_ge' (pow_nonneg hε0.le 3)) (inv_pos.mpr h2q3_pos).le
        have hmono : oblAdaptExpConst * (δ / (((max q 3 : ℕ) : ℝ) +
              Real.log (((max q 3 : ℕ) : ℝ) / ε)) ^ 2) *
            (ε ^ 3 * (α * (k : ℝ))) ^ ((2 * ((max q 3 : ℕ) : ℝ) - 3)⁻¹) ≤
            oblAdaptExpConst * (δ / (((max q 3 : ℕ) : ℝ) +
              Real.log (((max q 3 : ℕ) : ℝ) / ε)) ^ 2) *
            (ε ^ 3 * (k' : ℝ)) ^ ((2 * ((max q 3 : ℕ) : ℝ) - 3)⁻¹) :=
          mul_le_mul_of_nonneg_left hrpow
            (mul_nonneg oblAdaptExpConst_pos.le (div_nonneg hδ0.le (sq_nonneg _)))
        exact (Real.exp_le_exp.mpr hmono).trans hbound
      have hres := hL₀ hL_ge (le_max_right q 3) hq'_le hstep
      have hcoeff_eq : oblAdaptExpConst * δ * ε * α ^ (1 / 3 : ℝ) / 8 =
          oblAdaptExpConst * δ * ε / (8 * (18 * Real.log (1 / δ)) ^ (1 / 3 : ℝ)) := by
        dsimp only [α]
        rw [Real.inv_rpow (by positivity)]
        ring
      rwa [hcoeff_eq] at hres
    · refine ⟨1, fun {k m q C} hk _ hC_inj hC ↦ ?_⟩
      obtain ⟨k', C', hk', _, hC'⟩ := lcc_to_ldc_reduction hk hδ0 hε0 hC_inj hC
      exact absurd (hC'.eps_le_half hk' hδ0.le) hε1
  · refine ⟨1, fun {k m q C} hk _ hC_inj hC ↦ ?_⟩
    exact absurd (IsInsdelLCC.delta_lt_half hk hε0 hC_inj hC) hδ_half

/-- **Corollary 5 (general injective insdel LCC, Corollary 4 Item 2b, polynomial-length query
lower bound)** (`intro.tex:150, 196-199`). -/
theorem corollary5_lcc_superConstant_item2b {D d δ ε : ℝ} (hD : 0 < D) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {k m q : ℕ} {C : (Fin k → Bool) → (Fin m → Bool)},
      N₀ ≤ k → (m : ℝ) ≤ D * (k : ℝ) ^ d →
      Function.Injective C → IsInsdelLCC q δ ε C →
      Real.log (k : ℝ) / (16 * Real.log (Real.log (k : ℝ))) < (q : ℝ) := by
  by_cases hδ_half : δ < 1 / 2
  · obtain ⟨N₁, hN₁⟩ := corollary5_lcc_superConstant_item2a (c := 4) (by norm_num) hδ0 hε0
    have hlogδ : 0 < Real.log (1 / δ) := log_inv_delta_pos_of_lt_half hδ0 hδ_half
    let K : ℝ := oblAdaptExpConst * δ * ε / (8 * (18 * Real.log (1 / δ)) ^ (1 / 3 : ℝ))
    have hK_pos : 0 < K := by dsimp only [K]; have := oblAdaptExpConst_pos; positivity
    let L₁ : ℝ := max (Real.exp 1) (max 2 ((|Real.log D| + |d|) / K + 1))
    refine ⟨max N₁ (Nat.ceil (Real.exp L₁) + 1), fun {k m q C} hk hm hC_inj hC ↦ ?_⟩
    have hn1 : N₁ ≤ k := (le_max_left _ _).trans hk
    have hL_ge : L₁ ≤ Real.log (k : ℝ) :=
      nat_ceil_exp_add_one_le_log k ((le_max_right _ _).trans hk)
    have hL_exp1 : Real.exp 1 ≤ Real.log (k : ℝ) := (le_max_left _ _).trans hL_ge
    have hL_ge2 : max 2 ((|Real.log D| + |d|) / K + 1) ≤ Real.log (k : ℝ) :=
      (le_max_right _ _).trans hL_ge
    have hL_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hL_exp1
    have hLL_ge1 : 1 ≤ Real.log (Real.log (k : ℝ)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL_exp1
    have h8_lt : Real.log (k : ℝ) / (8 * Real.log (Real.log (k : ℝ))) < (q : ℝ) :=
      cor4_item2b_of_item2a hD hK_pos hL_ge2 hm fun hq ↦
        hN₁ hn1 (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using hq) hC_inj hC
    have h16_le : Real.log (k : ℝ) / (16 * Real.log (Real.log (k : ℝ))) ≤
        Real.log (k : ℝ) / (8 * Real.log (Real.log (k : ℝ))) :=
      div_le_div_of_nonneg_left hL_pos.le (by positivity) (by linarith)
    exact h16_le.trans_lt h8_lt
  · refine ⟨1, fun {k m q C} hk _ hC_inj hC ↦ ?_⟩
    exact absurd (IsInsdelLCC.delta_lt_half hk hε0 hC_inj hC) hδ_half

end Papers.arxiv_2111_01060

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goran Zuzic, "A Simple Boosting Framework
   for Transshipment", arXiv:2110.11723, https://arxiv.org/abs/2110.11723. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11723.SmoothMax
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative Weights via Smooth Maximum

This module formalizes Appendix A (`sec:simple-mw-analysis`) and Section 2 Theorem 2.1
(`theorem:MW-feasibility`) from Goran Zuzic, *A Simple Boosting Framework for Transshipment*
(`arXiv:2110.11723`):

* Algorithm 1 (`algo:smooth-MW-strategy`) and Theorem A.1 (`theorem:canonical-MW`) for the
  canonical optimization task `min_{x ∈ K} (‖A x‖_max + ⟨b, x⟩)`.
* A counterexample (`canonicalMW_impossible_under_vecMax_width` and
  `algorithm1_fails_under_vecMax_width`) showing that the width hypothesis in Theorem A.1 must
  bound the symmetric `ℓ_∞` norm `‖A x_t‖_∞ ≤ ρ` (as used in the paper's proof, line 572) rather
  than the one-sided maximum `‖A x_t‖_max ≤ ρ` stated on line 506.
* Algorithm 2 (`algo:MW-strategy-feasibility`) and Theorem 2.1 (`theorem:MW-feasibility`) for
  the feasibility task `‖A x‖_∞ + ⟨b, x⟩ ≤ γ`, proved by reducing to Theorem A.1 on the stacked
  matrix `[A; -A]`.

## Main definitions

* `Papers.arxiv_2110_11723.canonicalMWRounds`, `canonicalMWAccum`, `canonicalMWOutput`:
  Algorithm 1 (`algo:smooth-MW-strategy`).
* `Papers.arxiv_2110_11723.stackNeg`, `flattenProb`, `feasibilityMWQuery`,
  `feasibilityMWRounds`, `feasibilityMWRun`: Algorithm 2 (`algo:MW-strategy-feasibility`).

## Main results

* `Papers.arxiv_2110_11723.canonicalMW_sharp` and `canonicalMW_theorem`
  (Theorem A.1, `theorem:canonical-MW`, under `‖A x_t‖_∞ ≤ ρ`).
* `Papers.arxiv_2110_11723.canonicalMW_impossible_under_vecMax_width` and
  `algorithm1_fails_under_vecMax_width` (Formalization Note witness for the `‖A x‖_max` width
  condition on line 506).
* `Papers.arxiv_2110_11723.feasibilityMW_sharp` and `mw_feasibility_theorem`
  (Theorem 2.1, `theorem:MW-feasibility`, and Algorithm 2 equivalence
  `feasibilityMWQuery_apply`).
-/

public section

open Finset Matrix Real
open Cslib.GameTheory Cslib.GameTheory.PredictionMarket

namespace Papers.arxiv_2110_11723

section CanonicalMW

variable {ι ν : Type*} [Fintype ι] [Fintype ν]

/-- Number of rounds `T = max 1 ⌈4 ε⁻² ρ² ln m⌉` for Algorithm 1 (`algo:smooth-MW-strategy`),
enforcing `T ≥ 1` even in the degenerate `m = 1` case where `ln 1 = 0`. -/
noncomputable def canonicalMWRounds (m : ℕ) (ε ρ : ℝ) : ℕ :=
  max 1 ⌈4 * ε⁻¹ ^ 2 * ρ ^ 2 * Real.log m⌉₊

/-- `canonicalMWRounds` is always at least `1`. -/
theorem one_le_canonicalMWRounds (m : ℕ) (ε ρ : ℝ) :
    1 ≤ canonicalMWRounds m ε ρ :=
  le_max_left _ _

/-- `canonicalMWRounds` is at least `4 ε⁻² ρ² ln m`. -/
theorem le_canonicalMWRounds (m : ℕ) (ε ρ : ℝ) :
    4 * ε⁻¹ ^ 2 * ρ ^ 2 * Real.log m ≤ (canonicalMWRounds m ε ρ : ℝ) := by
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)

/-- Accumulated iterate `x_*` of Algorithm 1 (`algo:smooth-MW-strategy`) after `t` rounds. -/
noncomputable def canonicalMWAccum (A : Matrix ι ν ℝ) (β : ℝ)
    (oracle : ℕ → (ι → ℝ) → (ν → ℝ)) : ℕ → (ν → ℝ)
  | 0 => 0
  | t + 1 =>
    let x := canonicalMWAccum A β oracle t
    x + oracle t (smaxGrad β (A *ᵥ x))

/-- Probability query `p_t = ∇ smax_β(A x_*)` sent to the oracle in round `t` of Algorithm 1. -/
noncomputable def canonicalMWQuery (A : Matrix ι ν ℝ) (β : ℝ)
    (oracle : ℕ → (ι → ℝ) → (ν → ℝ)) (t : ℕ) : ι → ℝ :=
  smaxGrad β (A *ᵥ canonicalMWAccum A β oracle t)

/-- Oracle response `x_t` received in round `t` of Algorithm 1. -/
noncomputable def canonicalMWResponse (A : Matrix ι ν ℝ) (β : ℝ)
    (oracle : ℕ → (ι → ℝ) → (ν → ℝ)) (t : ℕ) : ν → ℝ :=
  oracle t (canonicalMWQuery A β oracle t)

/-- Linearized objective value `μ_t = ⟨p_t, A x_t⟩ + ⟨b, x_t⟩` in round `t` of Algorithm 1. -/
noncomputable def canonicalMWValue (A : Matrix ι ν ℝ) (b : ν → ℝ) (β : ℝ)
    (oracle : ℕ → (ι → ℝ) → (ν → ℝ)) (t : ℕ) : ℝ :=
  canonicalMWQuery A β oracle t ⬝ᵥ (A *ᵥ canonicalMWResponse A β oracle t) +
    b ⬝ᵥ canonicalMWResponse A β oracle t

/-- Final averaged output `(1 / T) • x_*` of Algorithm 1 (`algo:smooth-MW-strategy`). -/
noncomputable def canonicalMWOutput (A : Matrix ι ν ℝ) (β : ℝ)
    (oracle : ℕ → (ι → ℝ) → (ν → ℝ)) (T : ℕ) : ν → ℝ :=
  ((T : ℝ)⁻¹) • canonicalMWAccum A β oracle T

/-- Every query `p_t` sent by Algorithm 1 lies in the probability simplex `Δ_m`. -/
theorem canonicalMWQuery_mem_probSimplex [Nonempty ι] (A : Matrix ι ν ℝ) (β : ℝ)
    (oracle : ℕ → (ι → ℝ) → (ν → ℝ)) (t : ℕ) :
    canonicalMWQuery A β oracle t ∈ probSimplex ι :=
  smaxGrad_mem_probSimplex β _

/-- After `T` rounds, `canonicalMWAccum` equals the sum of all oracle responses. -/
theorem canonicalMWAccum_eq_sum (A : Matrix ι ν ℝ) (β : ℝ)
    (oracle : ℕ → (ι → ℝ) → (ν → ℝ)) (T : ℕ) :
    canonicalMWAccum A β oracle T = ∑ t ∈ range T, canonicalMWResponse A β oracle t := by
  induction T with
  | zero => simp [canonicalMWAccum]
  | succ t ih =>
    rw [sum_range_succ, ← ih]
    rfl

/-- If every oracle response lies in a convex set `K` and `1 ≤ T`, then the averaged output of
Algorithm 1 lies in `K`. -/
theorem canonicalMWOutput_mem_convex (A : Matrix ι ν ℝ) (β : ℝ)
    (oracle : ℕ → (ι → ℝ) → (ν → ℝ)) {T : ℕ} (hT : 1 ≤ T)
    {K : Set (ν → ℝ)} (hK : Convex ℝ K)
    (hresp : ∀ t < T, canonicalMWResponse A β oracle t ∈ K) :
    canonicalMWOutput A β oracle T ∈ K := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  rw [canonicalMWOutput, canonicalMWAccum_eq_sum, smul_sum]
  refine hK.sum_mem (fun _ _ ↦ by positivity) ?_ (fun t ht ↦ hresp t (mem_range.mp ht))
  simp [hTpos.ne']

/-- Single-step potential progress for Algorithm 1 (`main.tex:570-576`), using sharp
`(β / 2)`-smoothness of `smax_β`. -/
theorem canonicalMW_potential_step [Nonempty ι] (A : Matrix ι ν ℝ) (b : ν → ℝ)
    {β : ℝ} (hβ : 0 < β) (oracle : ℕ → (ι → ℝ) → (ν → ℝ)) (t : ℕ) :
    smax β (A *ᵥ canonicalMWAccum A β oracle (t + 1)) +
        b ⬝ᵥ canonicalMWAccum A β oracle (t + 1) ≤
      (smax β (A *ᵥ canonicalMWAccum A β oracle t) + b ⬝ᵥ canonicalMWAccum A β oracle t) +
        canonicalMWValue A b β oracle t +
        (β / 2) * ‖A *ᵥ canonicalMWResponse A β oracle t‖ ^ 2 := by
  change smax β (A *ᵥ (canonicalMWAccum A β oracle t + canonicalMWResponse A β oracle t)) +
      b ⬝ᵥ (canonicalMWAccum A β oracle t + canonicalMWResponse A β oracle t) ≤ _
  rw [Matrix.mulVec_add, dotProduct_add]
  have hs := smax_add_le_half hβ (A *ᵥ canonicalMWAccum A β oracle t)
    (A *ᵥ canonicalMWResponse A β oracle t)
  simp only [canonicalMWValue, canonicalMWQuery]
  linarith

/-- Sharp potential bound for Algorithm 1 (`algo:smooth-MW-strategy`) with `β = ε / (2 ρ²)`:
using the sharp `(β / 2)` smoothness constant yields additive error `(3 / 4) * ε` (strictly
stronger than `ε`) whenever `T ≥ 1` and `T ≥ 4 ε⁻² ρ² ln m`. -/
theorem canonicalMW_sharp [Nonempty ι] (A : Matrix ι ν ℝ) (b : ν → ℝ)
    {ε ρ β : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (oracle : ℕ → (ι → ℝ) → (ν → ℝ))
    {T : ℕ} (hT1 : 1 ≤ T) (hT : 4 * ε⁻¹ ^ 2 * ρ ^ 2 * Real.log (Fintype.card ι) ≤ T)
    {K : Set (ν → ℝ)} (hK : Convex ℝ K)
    (hresp : ∀ t < T, canonicalMWResponse A β oracle t ∈ K)
    (hwidth : ∀ t < T, ‖A *ᵥ canonicalMWResponse A β oracle t‖ ≤ ρ)
    {μmax : ℝ} (hμ : ∀ t < T, canonicalMWValue A b β oracle t ≤ μmax)
    (hβ_eq : β = ε / (2 * ρ ^ 2)) :
    canonicalMWOutput A β oracle T ∈ K ∧
      vecMax (A *ᵥ canonicalMWOutput A β oracle T) + b ⬝ᵥ canonicalMWOutput A β oracle T ≤
        μmax + (3 / 4) * ε := by
  subst hβ_eq
  have hβ : 0 < ε / (2 * ρ ^ 2) := by positivity
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  refine ⟨canonicalMWOutput_mem_convex A _ oracle hT1 hK hresp, ?_⟩
  let Φ : (ν → ℝ) → ℝ := fun x ↦ smax (ε / (2 * ρ ^ 2)) (A *ᵥ x) + b ⬝ᵥ x
  have hind : ∀ k ≤ T,
      Φ (canonicalMWAccum A (ε / (2 * ρ ^ 2)) oracle k) ≤
        Real.log (Fintype.card ι) / (ε / (2 * ρ ^ 2)) + (k : ℝ) * (μmax + ε / 4) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Φ, canonicalMWAccum, Matrix.mulVec_zero, smax_zero, dotProduct_zero, add_zero,
        Nat.cast_zero, zero_mul, le_refl]
    | succ k ih =>
      have hkT : k < T := Nat.lt_of_succ_le hk
      have hstep := canonicalMW_potential_step A b hβ oracle k
      have hw : ‖A *ᵥ canonicalMWResponse A (ε / (2 * ρ ^ 2)) oracle k‖ ^ 2 ≤ ρ ^ 2 := by
        have h1 := hwidth k hkT
        nlinarith [norm_nonneg (A *ᵥ canonicalMWResponse A (ε / (2 * ρ ^ 2)) oracle k)]
      have hquad :
          (ε / (2 * ρ ^ 2) / 2) *
              ‖A *ᵥ canonicalMWResponse A (ε / (2 * ρ ^ 2)) oracle k‖ ^ 2 ≤ ε / 4 := by
        have hcoef : 0 ≤ ε / (2 * ρ ^ 2) / 2 := by positivity
        calc
          (ε / (2 * ρ ^ 2) / 2) *
              ‖A *ᵥ canonicalMWResponse A (ε / (2 * ρ ^ 2)) oracle k‖ ^ 2
              ≤ (ε / (2 * ρ ^ 2) / 2) * ρ ^ 2 := mul_le_mul_of_nonneg_left hw hcoef
          _ = ε / 4 := by field_simp [hρ.ne']; ring
      have hμk := hμ k hkT
      have hprev := ih (Nat.le_of_succ_le hk)
      simp only [Φ] at hprev ⊢
      push_cast
      linarith
  have hfinal := hind T le_rfl
  have hinit : Real.log (Fintype.card ι) / (ε / (2 * ρ ^ 2)) ≤ (T : ℝ) * (ε / 2) := by
    have heq : Real.log (Fintype.card ι) / (ε / (2 * ρ ^ 2)) =
        (4 * ε⁻¹ ^ 2 * ρ ^ 2 * Real.log (Fintype.card ι)) * (ε / 2) := by
      field_simp [hε.ne', hρ.ne']
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hT (by positivity)
  have hΦ_le : Φ (canonicalMWAccum A (ε / (2 * ρ ^ 2)) oracle T) ≤
      (T : ℝ) * (μmax + (3 / 4) * ε) := by
    linarith
  have hlower : vecMax (A *ᵥ canonicalMWAccum A (ε / (2 * ρ ^ 2)) oracle T) +
      b ⬝ᵥ canonicalMWAccum A (ε / (2 * ρ ^ 2)) oracle T ≤
      Φ (canonicalMWAccum A (ε / (2 * ρ ^ 2)) oracle T) := by
    simp only [Φ]
    linarith [vecMax_le_smax hβ (A *ᵥ canonicalMWAccum A (ε / (2 * ρ ^ 2)) oracle T)]
  have hscaled : vecMax (A *ᵥ canonicalMWOutput A (ε / (2 * ρ ^ 2)) oracle T) +
      b ⬝ᵥ canonicalMWOutput A (ε / (2 * ρ ^ 2)) oracle T =
      (T : ℝ)⁻¹ * (vecMax (A *ᵥ canonicalMWAccum A (ε / (2 * ρ ^ 2)) oracle T) +
        b ⬝ᵥ canonicalMWAccum A (ε / (2 * ρ ^ 2)) oracle T) := by
    rw [canonicalMWOutput, Matrix.mulVec_smul, vecMax_smul_of_nonneg (inv_nonneg.mpr hTpos.le),
      dotProduct_smul, smul_eq_mul, mul_add]
  rw [hscaled]
  calc
    (T : ℝ)⁻¹ * (vecMax (A *ᵥ canonicalMWAccum A (ε / (2 * ρ ^ 2)) oracle T) +
        b ⬝ᵥ canonicalMWAccum A (ε / (2 * ρ ^ 2)) oracle T)
        ≤ (T : ℝ)⁻¹ * ((T : ℝ) * (μmax + (3 / 4) * ε)) :=
          mul_le_mul_of_nonneg_left (hlower.trans hΦ_le) (inv_nonneg.mpr hTpos.le)
    _ = μmax + (3 / 4) * ε := by field_simp [hTpos.ne']

/-- **Theorem A.1 (`theorem:canonical-MW`)**: For any canonical optimization task `(A, b, K)`,
accuracy `ε > 0`, and oracle of `ℓ_∞` width `ρ > 0` (`‖A x_t‖_∞ ≤ ρ`, matching the paper's proof on
line 572), Algorithm 1 (`algo:smooth-MW-strategy`) runs for `T = canonicalMWRounds m ε ρ` rounds
and outputs `x_* ∈ K` satisfying
`‖A x_*‖_max + ⟨b, x_*⟩ ≤ max_{t < T} μ_t + ε`. -/
theorem canonicalMW_theorem [Nonempty ι] (A : Matrix ι ν ℝ) (b : ν → ℝ)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (oracle : ℕ → (ι → ℝ) → (ν → ℝ))
    {K : Set (ν → ℝ)} (hK : Convex ℝ K)
    (hresp : ∀ t < canonicalMWRounds (Fintype.card ι) ε ρ,
      canonicalMWResponse A (ε / (2 * ρ ^ 2)) oracle t ∈ K)
    (hwidth : ∀ t < canonicalMWRounds (Fintype.card ι) ε ρ,
      ‖A *ᵥ canonicalMWResponse A (ε / (2 * ρ ^ 2)) oracle t‖ ≤ ρ) :
    canonicalMWOutput A (ε / (2 * ρ ^ 2)) oracle (canonicalMWRounds (Fintype.card ι) ε ρ) ∈ K ∧
      vecMax (A *ᵥ canonicalMWOutput A (ε / (2 * ρ ^ 2)) oracle
          (canonicalMWRounds (Fintype.card ι) ε ρ)) +
        b ⬝ᵥ canonicalMWOutput A (ε / (2 * ρ ^ 2)) oracle
          (canonicalMWRounds (Fintype.card ι) ε ρ) ≤
        (range (canonicalMWRounds (Fintype.card ι) ε ρ)).sup'
          (nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp
            (one_le_canonicalMWRounds (Fintype.card ι) ε ρ)))
          (canonicalMWValue A b (ε / (2 * ρ ^ 2)) oracle) + ε := by
  have hT1 : 1 ≤ canonicalMWRounds (Fintype.card ι) ε ρ :=
    one_le_canonicalMWRounds (Fintype.card ι) ε ρ
  have hne : (range (canonicalMWRounds (Fintype.card ι) ε ρ)).Nonempty :=
    nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hT1)
  have hsharp := canonicalMW_sharp A b hε hρ oracle hT1
    (le_canonicalMWRounds (Fintype.card ι) ε ρ) hK hresp hwidth
    (μmax := (range (canonicalMWRounds (Fintype.card ι) ε ρ)).sup' hne
      (canonicalMWValue A b (ε / (2 * ρ ^ 2)) oracle))
    (fun t ht ↦ le_sup' (canonicalMWValue A b (ε / (2 * ρ ^ 2)) oracle) (mem_range.mpr ht)) rfl
  exact ⟨hsharp.1, by linarith [hsharp.2]⟩

end CanonicalMW

section WidthCounterexample

/-! ### Formalization Note Counterexample for Line 506 (`‖A x‖_max ≤ ρ` vs. `‖A x‖_∞ ≤ ρ`)

In `main.tex:506`, the oracle width for the canonical optimization task is written as
`ρ ≥ ‖A x‖_max`, whereas the proof (`main.tex:572`) requires `ρ ≥ ‖A x‖_∞` (and `main.tex:299`
uses `‖A x‖_∞` for the feasibility task). Below we prove that under the literal one-sided
condition `‖A x_t‖_max ≤ ρ`, no `T`-round online strategy (and in particular Algorithm 1) can
guarantee `‖A x_*‖_max + ⟨b, x_*⟩ ≤ max_t μ_t + ε` for all convex sets `K`, even for `m = 2`,
`A = I₂`, `b = 0`, and any `ρ > 0`, `ε > 0`.
-/

/-- Adversarial state step maintaining a subinterval `[L, R] ⊆ [0, 1]` of width `2⁻ᵗ` and a
response `x_t` with `vecMax x_t = 0` and `p_t ⬝ᵥ x_t = -M`. -/
private noncomputable def advStep (M : ℝ) (p : Fin 2 → ℝ) (st : ℝ × ℝ) :
    (ℝ × ℝ) × (Fin 2 → ℝ) :=
  let mid := (st.1 + st.2) / 2
  if p 0 ≤ mid then
    ((mid, st.2), ![0, -M / (1 - p 0)])
  else
    ((st.1, mid), ![-M / p 0, 0])

/-- Recursive trace of an arbitrary `T`-round online MW strategy playing against the one-sided
adversary `advStep`. -/
private noncomputable def advTrace (M : ℝ)
    (strategy : (t : ℕ) → (Fin t → (Fin 2 → ℝ)) → (Fin 2 → ℝ)) :
    (t : ℕ) → (ℝ × ℝ) × (Fin t → (Fin 2 → ℝ))
  | 0 => ((0, 1), Fin.elim0)
  | t + 1 =>
    let prev := advTrace M strategy t
    let pt := strategy t prev.2
    let next := advStep M pt prev.1
    (next.1, Fin.snoc (α := fun _ ↦ Fin 2 → ℝ) prev.2 next.2)

/-- Prefix compatibility: the first `t` oracle responses in `advTrace` at step `T ≥ t` equal the
responses recorded at step `t`. -/
private theorem advTrace_prefix (M : ℝ)
    (strategy : (t : ℕ) → (Fin t → (Fin 2 → ℝ)) → (Fin 2 → ℝ))
    {t k : ℕ} (htk : t ≤ k) :
    (fun i : Fin t ↦ (advTrace M strategy k).2 ⟨i.1, Nat.lt_of_lt_of_le i.2 htk⟩) =
      (advTrace M strategy t).2 := by
  induction k with
  | zero =>
    obtain rfl : t = 0 := Nat.le_zero.mp htk
    funext i
    exact i.elim0
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le htk with rfl | hlt
    · rfl
    · have hle : t ≤ k := Nat.lt_succ_iff.mp hlt
      funext i
      have hi : i.1 < k := Nat.lt_of_lt_of_le i.2 hle
      change Fin.snoc (α := fun _ ↦ Fin 2 → ℝ) (advTrace M strategy k).2 _
          (Fin.castSucc (⟨i.1, hi⟩ : Fin k)) = _
      rw [Fin.snoc_castSucc (α := fun _ ↦ Fin 2 → ℝ)]
      exact congrFun (ih hle) i

/-- Interval invariants of `advTrace`: `0 ≤ L_t`, `R_t ≤ 1`, and `R_t - L_t = (1 / 2) ^ t`. -/
private theorem advTrace_interval (M : ℝ)
    (strategy : (t : ℕ) → (Fin t → (Fin 2 → ℝ)) → (Fin 2 → ℝ)) (t : ℕ) :
    0 ≤ (advTrace M strategy t).1.1 ∧
      (advTrace M strategy t).1.2 ≤ 1 ∧
      (advTrace M strategy t).1.2 - (advTrace M strategy t).1.1 = (1 / 2 : ℝ) ^ t := by
  induction t with
  | zero =>
    simp [advTrace]
  | succ t ih =>
    rcases ih with ⟨h0, h1, hlen⟩
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ t := by positivity
    change 0 ≤ (advStep M _ (advTrace M strategy t).1).1.1 ∧
      (advStep M _ (advTrace M strategy t).1).1.2 ≤ 1 ∧
      (advStep M _ (advTrace M strategy t).1).1.2 -
        (advStep M _ (advTrace M strategy t).1).1.1 = (1 / 2 : ℝ) ^ (t + 1)
    simp only [advStep]
    split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> try linarith
    · rw [pow_succ]; linarith
    · rw [pow_succ]; linarith

/-- Monotone nesting of the adversarial intervals in `advTrace`. -/
private theorem advTrace_nested (M : ℝ)
    (strategy : (t : ℕ) → (Fin t → (Fin 2 → ℝ)) → (Fin 2 → ℝ))
    {t k : ℕ} (htk : t ≤ k) :
    (advTrace M strategy t).1.1 ≤ (advTrace M strategy k).1.1 ∧
      (advTrace M strategy k).1.2 ≤ (advTrace M strategy t).1.2 := by
  induction k with
  | zero =>
    obtain rfl : t = 0 := Nat.le_zero.mp htk
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le htk with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    · rcases ih (Nat.lt_succ_iff.mp hlt) with ⟨hL, hR⟩
      rcases advTrace_interval M strategy k with ⟨_, _, hlen⟩
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      change _ ≤ (advStep M _ (advTrace M strategy k).1).1.1 ∧
        (advStep M _ (advTrace M strategy k).1).1.2 ≤ _
      simp only [advStep]
      split_ifs <;> constructor <;> linarith

/-- **Formalization Note Counterexample (universal impossibility under `‖A x‖_max ≤ ρ`)**:
For any `ε > 0`, `ρ > 0`, `T ≥ 1`, and ANY online strategy producing queries `p_t ∈ Δ₂` from past
responses, there exist a convex set `K ⊆ ℝ²` and responses `x : Fin T → ℝ²` in `K` with one-sided
width `‖I₂ x_t‖_max ≤ ρ` (in fact `= 0`) such that EVERY `x_* ∈ K` violates the guarantee of
Theorem A.1 (`main.tex:506-512`) by strictly more than `ε`. -/
theorem canonicalMW_impossible_under_vecMax_width {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    {T : ℕ} (hT : 1 ≤ T)
    (strategy : (t : ℕ) → (Fin t → (Fin 2 → ℝ)) → (Fin 2 → ℝ))
    (hstrat : ∀ t hist, strategy t hist ∈ probSimplex (Fin 2)) :
    ∃ (K : Set (Fin 2 → ℝ)) (x : Fin T → (Fin 2 → ℝ)),
      Convex ℝ K ∧
      (∀ t : Fin T, x t ∈ K) ∧
      (∀ t : Fin T, vecMax ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x t) ≤ ρ) ∧
      (∀ xstar ∈ K,
        (univ.sup' (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT))
          (fun t : Fin T ↦
            let hist : Fin t.1 → (Fin 2 → ℝ) := fun i ↦ x ⟨i.1, Nat.lt_trans i.2 t.2⟩
            strategy t.1 hist ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x t) +
              (0 : Fin 2 → ℝ) ⬝ᵥ x t)) + ε <
          vecMax ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ xstar) + (0 : Fin 2 → ℝ) ⬝ᵥ xstar) := by
  let M : ℝ := (2 : ℝ) ^ (T + 2) * ε
  have hMpos : 0 < M := by positivity
  let tr := advTrace M strategy T
  let qstar : ℝ := (tr.1.1 + tr.1.2) / 2
  let pstar : Fin 2 → ℝ := ![qstar, 1 - qstar]
  let K : Set (Fin 2 → ℝ) := {y | -M + 2 * ε ≤ pstar ⬝ᵥ y}
  have hstep_at : ∀ t : Fin T,
      tr.2 t = (advStep M (strategy t.1 (advTrace M strategy t.1).2)
        (advTrace M strategy t.1).1).2 := by
    intro t
    have hp := advTrace_prefix M strategy (Nat.succ_le_of_lt t.2)
    have hval := congrFun hp ⟨t.1, Nat.lt_succ_self t.1⟩
    have hfin : (⟨t.1, t.2⟩ : Fin T) = t := rfl
    change tr.2 ⟨t.1, t.2⟩ =
      Fin.snoc (α := fun _ ↦ Fin 2 → ℝ) (advTrace M strategy t.1).2
        (advStep M (strategy t.1 (advTrace M strategy t.1).2)
          (advTrace M strategy t.1).1).2 (Fin.last t.1) at hval
    rw [Fin.snoc_last] at hval
    exact hval
  refine ⟨K, tr.2, ?_, ?_, ?_, ?_⟩
  · -- `K` is a half-space, hence convex.
    intro u hu v hv a b ha hb hab
    change -M + 2 * ε ≤ pstar ⬝ᵥ (a • u + b • v)
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hu' : -M + 2 * ε ≤ pstar ⬝ᵥ u := hu
    have hv' : -M + 2 * ε ≤ pstar ⬝ᵥ v := hv
    nlinarith
  · -- Every response `x_t = tr.2 t` lies in `K`.
    intro t
    have hnest := advTrace_nested M strategy (Nat.succ_le_of_lt t.2)
    have hint_t := advTrace_interval M strategy t.1
    have hint_T := advTrace_interval M strategy T
    have hp_mem := hstrat t.1 (advTrace M strategy t.1).2
    have hp0_nonneg : 0 ≤ strategy t.1 (advTrace M strategy t.1).2 0 := hp_mem.nonneg 0
    have hp1_nonneg : 0 ≤ strategy t.1 (advTrace M strategy t.1).2 1 := hp_mem.nonneg 1
    have hp_sum : strategy t.1 (advTrace M strategy t.1).2 0 +
        strategy t.1 (advTrace M strategy t.1).2 1 = 1 := by
      simpa only [Fin.sum_univ_two] using hp_mem.sum_eq_one
    have hp0_le1 : strategy t.1 (advTrace M strategy t.1).2 0 ≤ 1 := by linarith
    have hlenT : tr.1.2 - tr.1.1 = (1 / 2 : ℝ) ^ T := hint_T.2.2
    have hlen_t : (advTrace M strategy t.1).1.2 - (advTrace M strategy t.1).1.1 =
        (1 / 2 : ℝ) ^ t.1 := hint_t.2.2
    have hpow_t_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ t.1 := by positivity
    have hgap_val : (1 / 2 : ℝ) ^ (T + 1) * M = 2 * ε := by
      simp only [M]
      rw [one_div, inv_pow, pow_succ (2 : ℝ) (T + 1)]
      field_simp
    have hnest' :
        (advStep M (strategy t.1 (advTrace M strategy t.1).2) (advTrace M strategy t.1).1).1.1 ≤
            tr.1.1 ∧
          tr.1.2 ≤
            (advStep M (strategy t.1 (advTrace M strategy t.1).2)
              (advTrace M strategy t.1).1).1.2 :=
      hnest
    change -M + 2 * ε ≤ pstar ⬝ᵥ tr.2 t
    rw [hstep_at t]
    simp only [advStep] at hnest' ⊢
    split_ifs with hle
    · -- Case `p_t 0 ≤ mid_t`: `x_t = ![0, -M / (1 - p_t 0)]` and `qstar ≥ mid_t + 2^{-(T+1)}`.
      simp only [hle, ↓reduceIte] at hnest'
      have h1sub_pos : 0 < 1 - strategy t.1 (advTrace M strategy t.1).2 0 := by
        linarith [hint_t.2.1]
      have h1sub_le1 : 1 - strategy t.1 (advTrace M strategy t.1).2 0 ≤ 1 := by linarith
      have hq_ge : strategy t.1 (advTrace M strategy t.1).2 0 + (1 / 2 : ℝ) ^ (T + 1) ≤ qstar := by
        have hmid_le : (advTrace M strategy t.1).1.1 + (advTrace M strategy t.1).1.2 ≤
            2 * tr.1.1 := by
          linarith [hnest'.1]
        have hpow_eq : (1 / 2 : ℝ) ^ (T + 1) = (1 / 2 : ℝ) ^ T / 2 := by
          rw [pow_succ]; ring
        simp only [qstar]
        linarith
      have hdot : pstar ⬝ᵥ ![0, -M / (1 - strategy t.1 (advTrace M strategy t.1).2 0)] =
          -(1 - qstar) / (1 - strategy t.1 (advTrace M strategy t.1).2 0) * M := by
        simp only [dotProduct, Fin.sum_univ_two, pstar, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hdot]
      have hratio : (1 - qstar) / (1 - strategy t.1 (advTrace M strategy t.1).2 0) ≤
          1 - (1 / 2 : ℝ) ^ (T + 1) := by
        rw [div_le_iff₀ h1sub_pos]
        have h1 : 1 - qstar ≤ (1 - strategy t.1 (advTrace M strategy t.1).2 0) -
            (1 / 2 : ℝ) ^ (T + 1) := by linarith
        nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) (T + 1)]
      have hneg_eq : -(1 - qstar) / (1 - strategy t.1 (advTrace M strategy t.1).2 0) * M =
          -((1 - qstar) / (1 - strategy t.1 (advTrace M strategy t.1).2 0)) * M := by ring
      rw [hneg_eq]
      nlinarith [hgap_val, hMpos]
    · -- Case `p_t 0 > mid_t`: `x_t = ![-M / p_t 0, 0]` and `qstar ≤ mid_t - 2^{-(T+1)}`.
      simp only [hle, ↓reduceIte] at hnest'
      push Not at hle
      have hp0_pos : 0 < strategy t.1 (advTrace M strategy t.1).2 0 := by
        linarith [hint_t.1]
      have hq_le : qstar + (1 / 2 : ℝ) ^ (T + 1) ≤ strategy t.1 (advTrace M strategy t.1).2 0 := by
        have hle_mid : 2 * tr.1.2 ≤
            (advTrace M strategy t.1).1.1 + (advTrace M strategy t.1).1.2 := by
          linarith [hnest'.2]
        have hpow_eq : (1 / 2 : ℝ) ^ (T + 1) = (1 / 2 : ℝ) ^ T / 2 := by
          rw [pow_succ]; ring
        simp only [qstar]
        linarith
      have hdot : pstar ⬝ᵥ ![-M / strategy t.1 (advTrace M strategy t.1).2 0, 0] =
          -(qstar / strategy t.1 (advTrace M strategy t.1).2 0) * M := by
        simp only [dotProduct, Fin.sum_univ_two, pstar, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hdot]
      have hratio : qstar / strategy t.1 (advTrace M strategy t.1).2 0 ≤
          1 - (1 / 2 : ℝ) ^ (T + 1) := by
        rw [div_le_iff₀ hp0_pos]
        nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) (T + 1)]
      nlinarith [hgap_val, hMpos]
  · -- Every response has `vecMax (1 *ᵥ x_t) ≤ 0 ≤ ρ`.
    intro t
    have hint_t := advTrace_interval M strategy t.1
    have hpow_t_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ t.1 := by positivity
    rw [Matrix.one_mulVec, hstep_at t, vecMax_le_iff]
    intro i
    simp only [advStep]
    split_ifs with hle
    · have h1sub_pos : 0 < 1 - strategy t.1 (advTrace M strategy t.1).2 0 := by
        linarith [hint_t.2.1, hint_t.2.2]
      fin_cases i
      · simp [hρ.le]
      · change -M / (1 - strategy t.1 (advTrace M strategy t.1).2 0) ≤ ρ
        have hneg : -M / (1 - strategy t.1 (advTrace M strategy t.1).2 0) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) h1sub_pos.le
        linarith
    · push Not at hle
      have hp0_pos : 0 < strategy t.1 (advTrace M strategy t.1).2 0 := by
        linarith [hint_t.1, hint_t.2.2]
      fin_cases i
      · change -M / strategy t.1 (advTrace M strategy t.1).2 0 ≤ ρ
        have hneg : -M / strategy t.1 (advTrace M strategy t.1).2 0 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hp0_pos.le
        linarith
      · simp [hρ.le]
  · -- Every `xstar ∈ K` satisfies `vecMax xstar ≥ -M + 2ε > -M + ε = max_t μ_t + ε`.
    intro xstar hxstar
    have hint_T := advTrace_interval M strategy T
    have hpow_T_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ T := by positivity
    have hpstar_mem : pstar ∈ probSimplex (Fin 2) := by
      refine isMixedStrategy_iff.2 ⟨?_, ?_⟩
      · intro i
        fin_cases i
        · change 0 ≤ qstar; simp only [qstar]; linarith [hint_T.1, hint_T.2.1, hint_T.2.2]
        · change 0 ≤ 1 - qstar; simp only [qstar]; linarith [hint_T.1, hint_T.2.1, hint_T.2.2]
      · simp only [Fin.sum_univ_two, pstar, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
    have hsup_le :
        univ.sup' (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT))
          (fun t : Fin T ↦
            let hist : Fin t.1 → (Fin 2 → ℝ) := fun i ↦ tr.2 ⟨i.1, Nat.lt_trans i.2 t.2⟩
            strategy t.1 hist ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ tr.2 t) +
              (0 : Fin 2 → ℝ) ⬝ᵥ tr.2 t) ≤ -M := by
      rw [sup'_le_iff]
      intro t _
      have hhist : (fun i : Fin t.1 ↦ tr.2 ⟨i.1, Nat.lt_trans i.2 t.2⟩) =
          (advTrace M strategy t.1).2 :=
        advTrace_prefix M strategy (Nat.le_of_lt t.2)
      have hp_mem := hstrat t.1 (advTrace M strategy t.1).2
      have hp_sum : strategy t.1 (advTrace M strategy t.1).2 0 +
          strategy t.1 (advTrace M strategy t.1).2 1 = 1 := by
        simpa only [Fin.sum_univ_two] using hp_mem.sum_eq_one
      have hint_t := advTrace_interval M strategy t.1
      have hpow_t_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ t.1 := by positivity
      dsimp only
      rw [hhist, Matrix.one_mulVec, zero_dotProduct, add_zero, hstep_at t]
      simp only [advStep]
      split_ifs with hle
      · have h1sub_pos : 0 < 1 - strategy t.1 (advTrace M strategy t.1).2 0 := by
          linarith [hint_t.2.1, hint_t.2.2]
        have hp1 : strategy t.1 (advTrace M strategy t.1).2 1 =
            1 - strategy t.1 (advTrace M strategy t.1).2 0 := by linarith
        simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, zero_add, hp1]
        rw [mul_div_cancel₀ _ h1sub_pos.ne']
      · push Not at hle
        have hp0_pos : 0 < strategy t.1 (advTrace M strategy t.1).2 0 := by
          linarith [hint_t.1, hint_t.2.2]
        simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, add_zero]
        rw [mul_div_cancel₀ _ hp0_pos.ne']
    have hxstar_lb : -M + 2 * ε ≤ vecMax xstar :=
      hxstar.trans (dotProduct_le_vecMax_of_mem_probSimplex hpstar_mem xstar)
    rw [Matrix.one_mulVec, zero_dotProduct, add_zero]
    linarith

/-- Direct instantiation of the line-506 counterexample for Algorithm 1 (`algo:smooth-MW-strategy`):
under the one-sided width bound `‖A x_t‖_max ≤ ρ`, Algorithm 1's output `x_*` violates the
`max_t μ_t + ε` guarantee on `m = 2`, `A = I₂`, `b = 0`. -/
theorem algorithm1_fails_under_vecMax_width {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ (K : Set (Fin 2 → ℝ)) (oracle : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      Convex ℝ K ∧
      (∀ t < canonicalMWRounds 2 ε ρ,
        canonicalMWResponse (1 : Matrix (Fin 2) (Fin 2) ℝ) (ε / (2 * ρ ^ 2)) oracle t ∈ K) ∧
      (∀ t < canonicalMWRounds 2 ε ρ, vecMax ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        canonicalMWResponse (1 : Matrix (Fin 2) (Fin 2) ℝ) (ε / (2 * ρ ^ 2)) oracle t) ≤ ρ) ∧
      (range (canonicalMWRounds 2 ε ρ)).sup' (nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp
          (one_le_canonicalMWRounds 2 ε ρ)))
          (canonicalMWValue (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (ε / (2 * ρ ^ 2)) oracle) + ε <
        vecMax ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          canonicalMWOutput (1 : Matrix (Fin 2) (Fin 2) ℝ) (ε / (2 * ρ ^ 2)) oracle
            (canonicalMWRounds 2 ε ρ)) +
          (0 : Fin 2 → ℝ) ⬝ᵥ canonicalMWOutput (1 : Matrix (Fin 2) (Fin 2) ℝ)
            (ε / (2 * ρ ^ 2)) oracle (canonicalMWRounds 2 ε ρ) := by
  let T := canonicalMWRounds 2 ε ρ
  let β := ε / (2 * ρ ^ 2)
  let strat : (t : ℕ) → (Fin t → (Fin 2 → ℝ)) → (Fin 2 → ℝ) :=
    fun _ hist ↦ smaxGrad β (∑ i, hist i)
  have hstrat : ∀ t hist, strat t hist ∈ probSimplex (Fin 2) :=
    fun _ _ ↦ smaxGrad_mem_probSimplex β _
  obtain ⟨K, x, hK, hxK, hxW, hfail⟩ :=
    canonicalMW_impossible_under_vecMax_width hε hρ (one_le_canonicalMWRounds 2 ε ρ) strat hstrat
  let oracle : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t _ ↦
    if h : t < T then x ⟨t, h⟩ else 0
  have hresp (t : ℕ) (ht : t < T) :
      canonicalMWResponse (1 : Matrix (Fin 2) (Fin 2) ℝ) β oracle t = x ⟨t, ht⟩ := by
    simp [canonicalMWResponse, oracle, ht]
  have haccum (t : ℕ) (ht : t ≤ T) :
      canonicalMWAccum (1 : Matrix (Fin 2) (Fin 2) ℝ) β oracle t =
        ∑ i : Fin t, x ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩ := by
    rw [canonicalMWAccum_eq_sum, ← Fin.sum_univ_eq_sum_range
      (fun k ↦ canonicalMWResponse (1 : Matrix (Fin 2) (Fin 2) ℝ) β oracle k) t]
    exact sum_congr rfl fun i _ ↦ hresp i.1 (Nat.lt_of_lt_of_le i.2 ht)
  have hquery (t : Fin T) :
      canonicalMWQuery (1 : Matrix (Fin 2) (Fin 2) ℝ) β oracle t.1 =
        strat t.1 (fun i : Fin t.1 ↦ x ⟨i.1, Nat.lt_trans i.2 t.2⟩) := by
    simp only [canonicalMWQuery, Matrix.one_mulVec, haccum t.1 (Nat.le_of_lt t.2), strat]
  have hout_mem : canonicalMWOutput (1 : Matrix (Fin 2) (Fin 2) ℝ) β oracle T ∈ K :=
    canonicalMWOutput_mem_convex 1 β oracle (one_le_canonicalMWRounds 2 ε ρ) hK
      (fun t ht ↦ by rw [hresp t ht]; exact hxK ⟨t, ht⟩)
  refine ⟨K, oracle, hK,
    fun t ht ↦ by rw [hresp t ht]; exact hxK ⟨t, ht⟩,
    fun t ht ↦ by rw [hresp t ht]; exact hxW ⟨t, ht⟩, ?_⟩
  have hsup_eq :
      (range T).sup' (nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp
          (one_le_canonicalMWRounds 2 ε ρ)))
          (canonicalMWValue (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 β oracle) =
        univ.sup' (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (one_le_canonicalMWRounds 2 ε ρ)))
          (fun t : Fin T ↦
            strat t.1 (fun i : Fin t.1 ↦ x ⟨i.1, Nat.lt_trans i.2 t.2⟩) ⬝ᵥ
              ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x t) + (0 : Fin 2 → ℝ) ⬝ᵥ x t) := by
    apply le_antisymm
    · rw [sup'_le_iff]
      intro t ht
      have ht' : t < T := mem_range.mp ht
      have heq : canonicalMWValue (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 β oracle t =
          strat t (fun i : Fin t ↦ x ⟨i.1, Nat.lt_trans i.2 ht'⟩) ⬝ᵥ
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x ⟨t, ht'⟩) +
            (0 : Fin 2 → ℝ) ⬝ᵥ x ⟨t, ht'⟩ := by
        simp only [canonicalMWValue, hquery ⟨t, ht'⟩, hresp t ht']
      rw [heq]
      exact le_sup' (f := fun t : Fin T ↦
        strat t.1 (fun i : Fin t.1 ↦ x ⟨i.1, Nat.lt_trans i.2 t.2⟩) ⬝ᵥ
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x t) + (0 : Fin 2 → ℝ) ⬝ᵥ x t)
        (mem_univ ⟨t, ht'⟩)
    · rw [sup'_le_iff]
      intro t _
      have heq : strat t.1 (fun i : Fin t.1 ↦ x ⟨i.1, Nat.lt_trans i.2 t.2⟩) ⬝ᵥ
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x t) + (0 : Fin 2 → ℝ) ⬝ᵥ x t =
          canonicalMWValue (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 β oracle t.1 := by
        simp only [canonicalMWValue, hquery t, hresp t.1 t.2]
      rw [heq]
      exact le_sup' (canonicalMWValue (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 β oracle)
        (mem_range.mpr t.2)
  change (range T).sup' _ (canonicalMWValue 1 0 β oracle) + ε < _
  rw [hsup_eq]
  exact hfail _ hout_mem

end WidthCounterexample

section FeasibilityMW

variable {ι ν : Type*} [Fintype ν]

/-- The stacked `2m × n` matrix `[A; -A]` used in Appendix A.3 (`main.tex:589-620`) to convert
`‖A x‖_∞` into `‖[A; -A] x‖_max`. -/
def stackNeg (A : Matrix ι ν ℝ) : Matrix (ι ⊕ ι) ν ℝ :=
  Matrix.of fun s j ↦
    match s with
    | .inl i => A i j
    | .inr i => -A i j

/-- Coordinate projection of `stackNeg A *ᵥ x` on the upper block `Sum.inl i`. -/
@[simp]
theorem stackNeg_mulVec_inl (A : Matrix ι ν ℝ) (x : ν → ℝ) (i : ι) :
    (stackNeg A *ᵥ x) (.inl i) = (A *ᵥ x) i := by
  simp [stackNeg, Matrix.mulVec, dotProduct]

/-- Coordinate projection of `stackNeg A *ᵥ x` on the lower block `Sum.inr i`. -/
@[simp]
theorem stackNeg_mulVec_inr (A : Matrix ι ν ℝ) (x : ν → ℝ) (i : ι) :
    (stackNeg A *ᵥ x) (.inr i) = -(A *ᵥ x) i := by
  simp [stackNeg, Matrix.mulVec, dotProduct]

/-- Flattening map sending `p = [p₁; p₂] ∈ Δ_{2m}` to `p₁ - p₂ ∈ ℝ^m` (`main.tex:601, 613`). -/
def flattenProb (p : ι ⊕ ι → ℝ) : ι → ℝ :=
  fun i ↦ p (.inl i) - p (.inr i)

variable [Fintype ι]

/-- Identity `‖[A; -A] x‖_max = ‖A x‖_∞` (`main.tex:589`). -/
theorem vecMax_stackNeg_mulVec [Nonempty ι] (A : Matrix ι ν ℝ) (x : ν → ℝ) :
    vecMax (stackNeg A *ᵥ x) = ‖A *ᵥ x‖ := by
  apply le_antisymm
  · rw [vecMax_le_iff]
    intro s
    cases s with
    | inl i =>
      rw [stackNeg_mulVec_inl]
      exact (le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (A *ᵥ x) i)
    | inr i =>
      rw [stackNeg_mulVec_inr]
      exact (neg_le_abs _).trans
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (A *ᵥ x) i)
  · rw [norm_le_iff_forall_abs_le]
    · intro i
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h := apply_le_vecMax (stackNeg A *ᵥ x) (.inr i)
        rw [stackNeg_mulVec_inr] at h
        linarith
      · have h := apply_le_vecMax (stackNeg A *ᵥ x) (.inl i)
        rwa [stackNeg_mulVec_inl] at h
    · obtain ⟨i⟩ := ‹Nonempty ι›
      have h1 := apply_le_vecMax (stackNeg A *ᵥ x) (.inl i)
      have h2 := apply_le_vecMax (stackNeg A *ᵥ x) (.inr i)
      rw [stackNeg_mulVec_inl] at h1
      rw [stackNeg_mulVec_inr] at h2
      linarith

/-- Width preservation: `‖[A; -A] x‖_∞ = ‖A x‖_∞` (`main.tex:618`). -/
theorem norm_stackNeg_mulVec (A : Matrix ι ν ℝ) (x : ν → ℝ) :
    ‖stackNeg A *ᵥ x‖ = ‖A *ᵥ x‖ := by
  apply le_antisymm
  · rw [norm_le_iff_forall_abs_le (norm_nonneg _)]
    intro s
    cases s with
    | inl i =>
      rw [stackNeg_mulVec_inl]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (A *ᵥ x) i
    | inr i =>
      rw [stackNeg_mulVec_inr, abs_neg]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (A *ᵥ x) i
  · rw [norm_le_iff_forall_abs_le (norm_nonneg _)]
    intro i
    simpa only [stackNeg_mulVec_inl, Real.norm_eq_abs] using
      norm_le_pi_norm (stackNeg A *ᵥ x) (.inl i)

/-- Flattening a probability distribution in `Δ_{2m}` yields a vector with `‖p₁ - p₂‖₁ ≤ 1`
(`main.tex:614`). -/
theorem l1Norm_flattenProb_le_one {p : ι ⊕ ι → ℝ} (hp : p ∈ probSimplex (ι ⊕ ι)) :
    l1Norm (flattenProb p) ≤ 1 := by
  calc
    l1Norm (flattenProb p) = ∑ i, |p (.inl i) - p (.inr i)| := l1Norm_eq _
    _ ≤ ∑ i, (p (.inl i) + p (.inr i)) := sum_le_sum fun i _ ↦ by
      have h1 := hp.nonneg (.inl i)
      have h2 := hp.nonneg (.inr i)
      rw [abs_le]
      constructor <;> linarith
    _ = ∑ s : ι ⊕ ι, p s := by rw [Fintype.sum_sum_type, sum_add_distrib]
    _ = 1 := hp.sum_eq_one

/-- Linearization identity `⟨[p₁; p₂], [A; -A] x⟩ = ⟨p₁ - p₂, A x⟩` (`main.tex:613`). -/
theorem dotProduct_stackNeg_mulVec (p : ι ⊕ ι → ℝ) (A : Matrix ι ν ℝ) (x : ν → ℝ) :
    p ⬝ᵥ (stackNeg A *ᵥ x) = flattenProb p ⬝ᵥ (A *ᵥ x) := by
  simp only [dotProduct, Fintype.sum_sum_type, stackNeg_mulVec_inl, stackNeg_mulVec_inr,
    flattenProb, mul_neg, sub_mul, sum_neg_distrib, sum_sub_distrib]
  ring

/-- Query vector `p_t` computed in Step 3(a–c) of Algorithm 2 (`algo:MW-strategy-feasibility`). -/
noncomputable def feasibilityMWQuery (A : Matrix ι ν ℝ) (β : ℝ) (x : ν → ℝ) : ι → ℝ :=
  flattenProb (smaxGrad β (stackNeg A *ᵥ x))

/-- Explicit coordinate formula for `feasibilityMWQuery`, matching Steps 3(a–c) of Algorithm 2
(`main.tex:599-601, 620`). -/
theorem feasibilityMWQuery_apply (A : Matrix ι ν ℝ) (β : ℝ) (x : ν → ℝ) (i : ι) :
    feasibilityMWQuery A β x i =
      (Real.exp (β * (A *ᵥ x) i) - Real.exp (-(β * (A *ᵥ x) i))) /
        ∑ j, (Real.exp (β * (A *ᵥ x) j) + Real.exp (-(β * (A *ᵥ x) j))) := by
  simp only [feasibilityMWQuery, flattenProb, smaxGrad_apply, stackNeg_mulVec_inl,
    stackNeg_mulVec_inr, mul_neg, Fintype.sum_sum_type, sum_add_distrib, sub_div]

/-- Every query `p_t` of Algorithm 2 satisfies `‖p_t‖₁ ≤ 1` (`main.tex:602`). -/
theorem l1Norm_feasibilityMWQuery_le_one [Nonempty ι] (A : Matrix ι ν ℝ) (β : ℝ) (x : ν → ℝ) :
    l1Norm (feasibilityMWQuery A β x) ≤ 1 :=
  l1Norm_flattenProb_le_one (smaxGrad_mem_probSimplex β _)

/-- Number of rounds `T = ⌈4 ε⁻² ρ² ln (2 m)⌉` for Theorem 2.1 (`theorem:MW-feasibility`) and
Algorithm 2 (`algo:MW-strategy-feasibility`). -/
noncomputable def feasibilityMWRounds (m : ℕ) (ε ρ : ℝ) : ℕ :=
  ⌈4 * ε⁻¹ ^ 2 * ρ ^ 2 * Real.log (2 * m)⌉₊

/-- Whenever `m ≥ 1`, `ε > 0`, and `ρ > 0`, we have `1 ≤ feasibilityMWRounds m ε ρ` (since
`2 m ≥ 2 > 1` implies `ln (2 m) > 0`). -/
theorem one_le_feasibilityMWRounds {m : ℕ} (hm : 1 ≤ m) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    1 ≤ feasibilityMWRounds m ε ρ := by
  rw [feasibilityMWRounds, Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le]
  have hlog : 0 < Real.log (2 * (m : ℝ)) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  positivity

/-- Loop of Algorithm 2 (`algo:MW-strategy-feasibility`): runs `t` rounds of the MW–Oracle game.
Returns `Sum.inl (k, p)` if the oracle fails at round `k < t` on query `p` (with `‖p‖₁ ≤ 1`), or
`Sum.inr x` for the accumulated iterate `x_*` if all `t` rounds succeed. -/
noncomputable def feasibilityMWLoop (A : Matrix ι ν ℝ) (β : ℝ)
    (oracle : ℕ → (ι → ℝ) → Option (ν → ℝ)) : ℕ → (ℕ × (ι → ℝ)) ⊕ (ν → ℝ)
  | 0 => Sum.inr 0
  | t + 1 =>
    match feasibilityMWLoop A β oracle t with
    | Sum.inl fail => Sum.inl fail
    | Sum.inr x =>
      let p := feasibilityMWQuery A β x
      match oracle t p with
      | none => Sum.inl (t, p)
      | some xt => Sum.inr (x + xt)

/-- Full execution of Algorithm 2 (`algo:MW-strategy-feasibility`) for `T` rounds: returns either
`Sum.inl (k, p)` witnessing oracle failure at round `k < T` on query `p`, or
`Sum.inr ((1/T) • x_*)`. -/
noncomputable def feasibilityMWRun (A : Matrix ι ν ℝ) (β : ℝ)
    (oracle : ℕ → (ι → ℝ) → Option (ν → ℝ)) (T : ℕ) : (ℕ × (ι → ℝ)) ⊕ (ν → ℝ) :=
  match feasibilityMWLoop A β oracle T with
  | Sum.inl fail => Sum.inl fail
  | Sum.inr x => Sum.inr (((T : ℝ)⁻¹) • x)

/-- Base equation for `feasibilityMWLoop`. -/
@[simp]
theorem feasibilityMWLoop_zero (A : Matrix ι ν ℝ) (β : ℝ)
    (oracle : ℕ → (ι → ℝ) → Option (ν → ℝ)) :
    feasibilityMWLoop A β oracle 0 = Sum.inr 0 := by
  rfl

/-- Step equation for `feasibilityMWLoop`. -/
theorem feasibilityMWLoop_succ (A : Matrix ι ν ℝ) (β : ℝ)
    (oracle : ℕ → (ι → ℝ) → Option (ν → ℝ)) (t : ℕ) :
    feasibilityMWLoop A β oracle (t + 1) =
      match feasibilityMWLoop A β oracle t with
      | Sum.inl fail => Sum.inl fail
      | Sum.inr x =>
        let p := feasibilityMWQuery A β x
        match oracle t p with
        | none => Sum.inl (t, p)
        | some xt => Sum.inr (x + xt) := by
  rfl

/-- Unfolding formula for `feasibilityMWRun` in terms of `feasibilityMWLoop`. -/
theorem feasibilityMWRun_eq (A : Matrix ι ν ℝ) (β : ℝ)
    (oracle : ℕ → (ι → ℝ) → Option (ν → ℝ)) (T : ℕ) :
    feasibilityMWRun A β oracle T =
      match feasibilityMWLoop A β oracle T with
      | Sum.inl fail => Sum.inl fail
      | Sum.inr x => Sum.inr (((T : ℝ)⁻¹) • x) := by
  rfl

/-- If `feasibilityMWLoop` reports failure `Sum.inl (k, p)` within `T` rounds, then `k < T`,
`‖p‖₁ ≤ 1`, and `oracle k p = none`. -/
private theorem feasibilityMWLoop_inl [Nonempty ι] (A : Matrix ι ν ℝ) (β : ℝ)
    (oracle : ℕ → (ι → ℝ) → Option (ν → ℝ)) (T : ℕ) {k : ℕ} {p : ι → ℝ}
    (h : feasibilityMWLoop A β oracle T = Sum.inl (k, p)) :
    k < T ∧ l1Norm p ≤ 1 ∧ oracle k p = none := by
  induction T with
  | zero => simp [feasibilityMWLoop] at h
  | succ t ih =>
    rw [feasibilityMWLoop] at h
    cases hloop : feasibilityMWLoop A β oracle t with
    | inl fail =>
      rw [hloop] at h
      simp only [Sum.inl.injEq] at h
      subst h
      obtain ⟨hk, hp, hnone⟩ := ih hloop
      exact ⟨Nat.lt_succ_of_lt hk, hp, hnone⟩
    | inr x =>
      rw [hloop] at h
      dsimp only at h
      cases hor : oracle t (feasibilityMWQuery A β x) with
      | none =>
        rw [hor] at h
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨Nat.lt_succ_self t, l1Norm_feasibilityMWQuery_le_one A β x, hor⟩
      | some xt =>
        rw [hor] at h
        cases h

/-- When `feasibilityMWLoop` succeeds through round `T` (`Sum.inr x`), it coincides with
`canonicalMWAccum` on `stackNeg A` using the totalized oracle, and every round `t < T` returned
`some`. -/
private theorem feasibilityMWLoop_inr_eq_canonical (A : Matrix ι ν ℝ) (β : ℝ)
    (oracle : ℕ → (ι → ℝ) → Option (ν → ℝ)) (T : ℕ) :
    ∀ {x : ν → ℝ}, feasibilityMWLoop A β oracle T = Sum.inr x →
      let totalOracle : ℕ → (ι ⊕ ι → ℝ) → (ν → ℝ) :=
        fun t p ↦ (oracle t (flattenProb p)).getD 0
      x = canonicalMWAccum (stackNeg A) β totalOracle T ∧
        ∀ t < T, ∃ xt,
          oracle t (flattenProb (canonicalMWQuery (stackNeg A) β totalOracle t)) = some xt ∧
            canonicalMWResponse (stackNeg A) β totalOracle t = xt := by
  induction T with
  | zero =>
    intro x hx
    simp only [feasibilityMWLoop, Sum.inr.injEq] at hx
    subst hx
    exact ⟨rfl, fun t ht ↦ (Nat.not_lt_zero t ht).elim⟩
  | succ t ih =>
    intro x hx
    rw [feasibilityMWLoop] at hx
    cases hloop : feasibilityMWLoop A β oracle t with
    | inl fail =>
      rw [hloop] at hx
      cases hx
    | inr xprev =>
      rw [hloop] at hx
      dsimp only at hx
      cases hor : oracle t (feasibilityMWQuery A β xprev) with
      | none =>
        rw [hor] at hx
        cases hx
      | some xt =>
        rw [hor] at hx
        simp only [Sum.inr.injEq] at hx
        subst hx
        obtain ⟨hprev_eq, hprev_all⟩ := ih hloop
        have hq : feasibilityMWQuery A β xprev =
            flattenProb (canonicalMWQuery (stackNeg A) β
              (fun k p ↦ (oracle k (flattenProb p)).getD 0) t) := by
          simp only [feasibilityMWQuery, canonicalMWQuery, hprev_eq]
        rw [hq] at hor
        refine ⟨?_, ?_⟩
        · change xprev + xt = canonicalMWAccum (stackNeg A) β
              (fun k p ↦ (oracle k (flattenProb p)).getD 0) t +
              (oracle t (flattenProb (smaxGrad β (stackNeg A *ᵥ
                canonicalMWAccum (stackNeg A) β
                  (fun k p ↦ (oracle k (flattenProb p)).getD 0) t)))).getD 0
          rw [hprev_eq]
          change _ = _ + (oracle t (flattenProb (canonicalMWQuery (stackNeg A) β
            (fun k p ↦ (oracle k (flattenProb p)).getD 0) t))).getD 0
          rw [hor]
          rfl
        · intro k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact hprev_all k hlt
          · refine ⟨xt, hor, ?_⟩
            simp only [canonicalMWResponse]
            rw [hor]
            rfl

/-- Sharp guarantee of Algorithm 2 (`algo:MW-strategy-feasibility`): after
`T = ⌈4 ε⁻² ρ² ln (2 m)⌉` rounds with `β = ε / (2 ρ²)`, either `feasibilityMWRun` returns
`Sum.inl (k, p)` with `k < T`, `‖p‖₁ ≤ 1`, and `oracle k p = none`, or it returns `Sum.inr x_*`
satisfying the strict-margin inequality `‖A x_*‖_∞ + ⟨b, x_*⟩ ≤ γ - ε / 4`. -/
theorem feasibilityMW_sharp [Nonempty ι] (A : Matrix ι ν ℝ) (b : ν → ℝ) (γ : ℝ)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (oracle : ℕ → (ι → ℝ) → Option (ν → ℝ))
    (hspec : ∀ t p x, l1Norm p ≤ 1 → oracle t p = some x →
      p ⬝ᵥ (A *ᵥ x) + b ⬝ᵥ x ≤ γ - ε ∧ ‖A *ᵥ x‖ ≤ ρ) :
    match feasibilityMWRun A (ε / (2 * ρ ^ 2)) oracle
        (feasibilityMWRounds (Fintype.card ι) ε ρ) with
    | Sum.inl (k, p) =>
      k < feasibilityMWRounds (Fintype.card ι) ε ρ ∧ l1Norm p ≤ 1 ∧ oracle k p = none
    | Sum.inr xstar => ‖A *ᵥ xstar‖ + b ⬝ᵥ xstar ≤ γ - ε / 4 := by
  let T := feasibilityMWRounds (Fintype.card ι) ε ρ
  let β := ε / (2 * ρ ^ 2)
  have hm : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hT1 : 1 ≤ T := one_le_feasibilityMWRounds hm hε hρ
  have hcard : (Fintype.card (ι ⊕ ι) : ℝ) = 2 * (Fintype.card ι : ℝ) := by
    rw [Fintype.card_sum]
    push_cast
    ring
  have hT_ge : 4 * ε⁻¹ ^ 2 * ρ ^ 2 * Real.log (Fintype.card (ι ⊕ ι)) ≤ T := by
    rw [hcard]
    exact Nat.le_ceil _
  change match feasibilityMWRun A β oracle T with
    | Sum.inl (k, p) => k < T ∧ l1Norm p ≤ 1 ∧ oracle k p = none
    | Sum.inr xstar => ‖A *ᵥ xstar‖ + b ⬝ᵥ xstar ≤ γ - ε / 4
  simp only [feasibilityMWRun]
  cases hloop : feasibilityMWLoop A β oracle T with
  | inl fail =>
    rcases fail with ⟨k, p⟩
    exact feasibilityMWLoop_inl A β oracle T hloop
  | inr x =>
    obtain ⟨hx_eq, hall⟩ := feasibilityMWLoop_inr_eq_canonical A β oracle T hloop
    let totalOracle : ℕ → (ι ⊕ ι → ℝ) → (ν → ℝ) :=
      fun t p ↦ (oracle t (flattenProb p)).getD 0
    have hwidth : ∀ t < T,
        ‖stackNeg A *ᵥ canonicalMWResponse (stackNeg A) β totalOracle t‖ ≤ ρ := by
      intro t ht
      obtain ⟨xt, hsome, hresp⟩ := hall t ht
      rw [hresp, norm_stackNeg_mulVec]
      have hp1 : l1Norm (flattenProb (canonicalMWQuery (stackNeg A) β totalOracle t)) ≤ 1 :=
        l1Norm_flattenProb_le_one (canonicalMWQuery_mem_probSimplex _ _ _ _)
      exact (hspec t _ xt hp1 hsome).2
    have hμ : ∀ t < T,
        canonicalMWValue (stackNeg A) b β totalOracle t ≤ γ - ε := by
      intro t ht
      obtain ⟨xt, hsome, hresp⟩ := hall t ht
      have hp1 : l1Norm (flattenProb (canonicalMWQuery (stackNeg A) β totalOracle t)) ≤ 1 :=
        l1Norm_flattenProb_le_one (canonicalMWQuery_mem_probSimplex _ _ _ _)
      have hlin := (hspec t _ xt hp1 hsome).1
      rw [canonicalMWValue, hresp, dotProduct_stackNeg_mulVec]
      exact hlin
    have hsharp := canonicalMW_sharp (stackNeg A) b hε hρ totalOracle hT1 hT_ge
      convex_univ (fun _ _ ↦ Set.mem_univ _) hwidth hμ rfl
    have hxstar : ((T : ℝ)⁻¹) • x = canonicalMWOutput (stackNeg A) β totalOracle T := by
      rw [canonicalMWOutput, hx_eq]
    dsimp only
    rw [hxstar, ← vecMax_stackNeg_mulVec]
    linarith [hsharp.2]

/-- **Theorem 2.1 (`theorem:MW-feasibility`)**: For any feasibility task `(A, b, γ)` with `m ≥ 1`,
`ε > 0`, and oracle of width `ρ > 0`, Algorithm 2 (`algo:MW-strategy-feasibility`) runs for
`T = ⌈4 ε⁻² ρ² ln (2 m)⌉` rounds and either witnesses an oracle failure at some round `k < T` on a
query `p` with `‖p‖₁ ≤ 1`, or outputs `x_* ∈ ℝ^n` satisfying `‖A x_*‖_∞ + ⟨b, x_*⟩ ≤ γ`. -/
theorem mw_feasibility_theorem [Nonempty ι] (A : Matrix ι ν ℝ) (b : ν → ℝ) (γ : ℝ)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (oracle : ℕ → (ι → ℝ) → Option (ν → ℝ))
    (hspec : ∀ t p x, l1Norm p ≤ 1 → oracle t p = some x →
      p ⬝ᵥ (A *ᵥ x) + b ⬝ᵥ x ≤ γ - ε ∧ ‖A *ᵥ x‖ ≤ ρ) :
    match feasibilityMWRun A (ε / (2 * ρ ^ 2)) oracle
        (feasibilityMWRounds (Fintype.card ι) ε ρ) with
    | Sum.inl (k, p) =>
      k < feasibilityMWRounds (Fintype.card ι) ε ρ ∧ l1Norm p ≤ 1 ∧ oracle k p = none
    | Sum.inr xstar => ‖A *ᵥ xstar‖ + b ⬝ᵥ xstar ≤ γ := by
  have h := feasibilityMW_sharp A b γ hε hρ oracle hspec
  cases hrun : feasibilityMWRun A (ε / (2 * ρ ^ 2)) oracle
      (feasibilityMWRounds (Fintype.card ι) ε ρ) with
  | inl fail =>
    rcases fail with ⟨k, p⟩
    simpa only [hrun] using h
  | inr xstar =>
    rw [hrun] at h
    linarith

end FeasibilityMW

end Papers.arxiv_2110_11723

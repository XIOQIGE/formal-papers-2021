module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Cholvi, "Detectable Quantum
   Byzantine Agreement for Any Arbitrary Number of Dishonest Parties", arXiv:2112.09437,
   https://arxiv.org/abs/2112.09437. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2112_09437.CorrelatedLists
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Distribution of $Q$-Correlated Lists

Formalizes Section 3 (`sec:distribution`, `main.tex:165-254`), Figure 1
(`fig:list_distribution`, `main.tex:202-242`), and the probabilistic formulation of Property 2
(`property2`, `main.tex:151-161`) from Vicent Cholvi, *"Detectable Quantum Byzantine Agreement for
Any Arbitrary Number of Dishonest Parties"* (`arXiv:2112.09437`).

Reuses `Cslib.Quantum.ket`, `Cslib.Quantum.measure`, `Cslib.Quantum.measureProb`
(`CslibFrontier.Foundations.Quantum.Measurement`), `Cslib.Quantum.maxEntangled`
(`CslibFrontier.Foundations.Quantum.Bell`), `Cslib.Quantum.qft`
(`CslibFrontier.Foundations.Quantum.Fourier`), and `Cslib.Probability.PMF.uniformOfFintype`
(`Cslib.Probability.PMF`).

## Main definitions

* `Papers.arxiv_2112_09437.psi0`: Type-1 uniform superposition state `|Ψ₀⟩` (`main.tex:176`).
* `Papers.arxiv_2112_09437.psi1`: Type-2 maximally entangled state `|Ψ₁⟩`, directly reusing
  `Cslib.Quantum.maxEntangled` (`main.tex:180`).
* `Papers.arxiv_2112_09437.psi3`: Type-3 `(q + 1)`-particle cyclic shift-entangled state
  `|Ψ^s_{i_1, ..., i_q}⟩_{q+1}` (`main.tex:187-194`).
* `Papers.arxiv_2112_09437.dftState`: quantum Fourier decoy state `F |j⟩` via
  `Cslib.Quantum.qft` (`main.tex:253`).
* `Papers.arxiv_2112_09437.fig1FixedQPMF` and `Papers.arxiv_2112_09437.fig1RandomPMF`: exact
  measurement outcome distributions for the Figure 1 list-distribution protocol.

## Main results

* `Papers.arxiv_2112_09437.measure_psi0`, `Papers.arxiv_2112_09437.measure_psi1_apply`,
  `Papers.arxiv_2112_09437.measure_psi3_apply`: exact Born-rule outcome distributions.
* `Papers.arxiv_2112_09437.measure_psi3_outcomes_injective_iff`: all `q + 1` single-particle
  measurement outcomes of `psi3` are pairwise distinct iff the offsets are injective and nonzero.
* `Papers.arxiv_2112_09437.psi3_zero_offset_counterexample`: counterexample to the literal
  statement of `main.tex:189,194` when `0` is chosen among the distinct offsets `i_1, ..., i_w`.
* `Papers.arxiv_2112_09437.dft_decoy_intercept_resend_error_prob`: an intercept-resend
  computational-basis eavesdropper on a Fourier decoy triggers detection with probability
  `w / (w + 1)`.
* `Papers.arxiv_2112_09437.fig1_produces_q_correlated_and_commander_detects`: Figure 1 yields a
  `$Q$-correlated` list family with exact commander correlation detection with probability `1`.
* `Papers.arxiv_2112_09437.property2_probabilistic_bound`: probabilistic Property 2 under the
  Figure 1 quantum distribution, with exponential decay in `|R|`.
-/

public section

namespace Papers.arxiv_2112_09437

open Finset Matrix Cslib.Quantum
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

/-! ### Helpers: finite independent product and Bernoulli coin `PMF`s -/

section PMFHelpers

/-- Finite independent product of probability mass functions over `ι`. -/
noncomputable def pmfPi {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (μ : ι → PMF α) : PMF (ι → α) :=
  PMF.ofFintype (fun f => ∏ t : ι, μ t (f t)) <| by
    rw [← Fintype.prod_sum (fun t a => μ t a)]
    refine Finset.prod_eq_one fun t _ => ?_
    simpa [tsum_fintype] using (μ t).tsum_coe

/-- Pointwise evaluation of `pmfPi`. -/
@[simp]
theorem pmfPi_apply {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (μ : ι → PMF α) (f : ι → α) :
    pmfPi μ f = ∏ t : ι, μ t (f t) := by
  simp [pmfPi]

/-- Support characterization of `pmfPi`. -/
theorem mem_support_pmfPi_iff {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (μ : ι → PMF α) (f : ι → α) :
    f ∈ (pmfPi μ).support ↔ ∀ t : ι, f t ∈ (μ t).support := by
  simp only [PMF.mem_support_iff, pmfPi_apply, Finset.prod_ne_zero_iff, mem_univ, forall_const]

/-- Bernoulli distribution on `Bool` returning `true` with probability `p` and `false` with
probability `1 - p`. -/
noncomputable def coinPMF (p : NNReal) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then (p : ENNReal) else ((1 - p : NNReal) : ENNReal)) <| by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one]

/-- Pointwise evaluation of `coinPMF`. -/
@[simp]
theorem coinPMF_apply (p : NNReal) (hp : p ≤ 1) (b : Bool) :
    coinPMF p hp b = if b then (p : ENNReal) else ((1 - p : NNReal) : ENNReal) := by
  simp [coinPMF]

end PMFHelpers

/-! ### Type-1 state $|\Psi_0\rangle$ (`main.tex:176`) -/

section Psi0

/-- Type-1 uniform superposition state `|Ψ₀⟩ = (w + 1)^{-1/2} ∑_{j=0}^w |j⟩` (`main.tex:176`). -/
noncomputable def psi0 (w : ℕ) : EuclideanSpace ℂ (ZMod (w + 1)) :=
  (((Real.sqrt (w + 1 : ℕ))⁻¹ : ℝ) : ℂ) • ∑ j : ZMod (w + 1), ket j

/-- Amplitude of `psi0 w` at computational basis state `j`. -/
@[simp]
theorem psi0_apply (w : ℕ) (j : ZMod (w + 1)) :
    (psi0 w).ofLp j = (((Real.sqrt (w + 1 : ℕ))⁻¹ : ℝ) : ℂ) := by
  simp [psi0, WithLp.ofLp_sum, Finset.sum_apply, ket_apply]

/-- `psi0 w` is a unit vector. -/
theorem norm_psi0 (w : ℕ) : ‖psi0 w‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hc : ‖(((Real.sqrt (w + 1 : ℕ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = ((w + 1 : ℕ) : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [psi0_apply, hc, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

/-- Measuring `psi0 w` in the computational basis gives the uniform distribution on
`ZMod (w + 1)` (`main.tex:176`). -/
theorem measure_psi0 (w : ℕ) :
    measure (psi0 w) (norm_psi0 w) = uniformOfFintype (ZMod (w + 1)) := by
  ext j
  rw [measure_apply, psi0_apply, uniformOfFintype_apply, ZMod.card]
  have hc : ‖(((Real.sqrt (w + 1 : ℕ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = ((w + 1 : ℕ) : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hc, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

end Psi0

/-! ### Type-2 state $|\Psi_1\rangle$ (`main.tex:180`) -/

section Psi1

/-- Type-2 entangled state `|Ψ₁⟩ = (w + 1)^{-1/2} ∑_{j=0}^w |j⟩ ⊗ |j⟩` (`main.tex:180`),
directly reusing `Cslib.Quantum.maxEntangled`. -/
noncomputable abbrev psi1 (w : ℕ) : EuclideanSpace ℂ (ZMod (w + 1) × ZMod (w + 1)) :=
  maxEntangled (ZMod (w + 1))

/-- `psi1 w` is a unit vector. -/
theorem norm_psi1 (w : ℕ) : ‖psi1 w‖ = 1 :=
  norm_maxEntangled

/-- Born-rule measurement distribution of `psi1 w` (`main.tex:180`): equal pairs `(a, a)` each
occur with probability `(w + 1)⁻¹`, and unequal pairs occur with probability `0`. -/
theorem measure_psi1_apply (w : ℕ) (a b : ZMod (w + 1)) :
    measure (psi1 w) (norm_psi1 w) (a, b) =
      if a = b then ((w + 1 : ℕ) : ENNReal)⁻¹ else 0 := by
  rw [measure_apply, psi1, maxEntangled_apply, ZMod.card]
  split_ifs with h
  · have hc : ‖(((Real.sqrt (w + 1 : ℕ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = ((w + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hc, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  · simp

/-- Measuring `psi1 w` always produces two identical outcomes (`main.tex:180`). -/
theorem measure_psi1_eq_of_mem_support {w : ℕ} {a b : ZMod (w + 1)}
    (h : (a, b) ∈ (measure (psi1 w) (norm_psi1 w)).support) : a = b := by
  rw [PMF.mem_support_iff, measure_psi1_apply] at h
  by_contra hne
  simp [hne] at h

end Psi1

/-! ### Type-3 state $|\Psi^s_{i_1, \dots, i_{q-1}}\rangle_q$ (`main.tex:184-199`) -/

section Psi3

/-- The `(q + 1)`-particle shift basis tuple `(j, j + i_1, ..., j + i_q)` over `ZMod d`. -/
@[expose]
def shiftTuple {d q : ℕ} (j : ZMod d) (offsets : Fin q → ZMod d) : Fin (q + 1) → ZMod d :=
  fun r => j + Fin.cons (α := fun _ => ZMod d) 0 offsets r

/-- Particle `0` of `shiftTuple j offsets` equals `j`. -/
@[simp]
theorem shiftTuple_zero {d q : ℕ} (j : ZMod d) (offsets : Fin q → ZMod d) :
    shiftTuple j offsets 0 = j := by
  simp [shiftTuple]

/-- Particle `r.succ` of `shiftTuple j offsets` equals `j + offsets r`. -/
@[simp]
theorem shiftTuple_succ {d q : ℕ} (j : ZMod d) (offsets : Fin q → ZMod d) (r : Fin q) :
    shiftTuple j offsets r.succ = j + offsets r := by
  simp [shiftTuple]

/-- For fixed `offsets`, `j ↦ shiftTuple j offsets` is injective. -/
theorem shiftTuple_injective_fst {d q : ℕ} (offsets : Fin q → ZMod d) :
    Function.Injective (fun j : ZMod d => shiftTuple j offsets) := by
  intro j₁ j₂ h
  have h0 := congrFun h 0
  simpa only [shiftTuple_zero] using h0

/-- A tuple `x` is a shift tuple iff it equals `shiftTuple (x 0) offsets`. -/
theorem exists_shiftTuple_iff {d q : ℕ} (offsets : Fin q → ZMod d) (x : Fin (q + 1) → ZMod d) :
    (∃ j : ZMod d, x = shiftTuple j offsets) ↔ x = shiftTuple (x 0) offsets := by
  constructor
  · rintro ⟨j, rfl⟩
    simp
  · intro h
    exact ⟨x 0, h⟩

/-- Type-3 `(q + 1)`-particle cyclic shift-entangled state
`|Ψ^s_{i_1, ..., i_q}⟩_{q+1} = d^{-1/2} ∑_{j=0}^{d-1} e^{2πijs/d} |j, j+i_1, ..., j+i_q⟩`
(`main.tex:187-194`). -/
noncomputable def psi3 (d : ℕ) [NeZero d] {q : ℕ} (s : ZMod d) (offsets : Fin q → ZMod d) :
    EuclideanSpace ℂ (Fin (q + 1) → ZMod d) :=
  (((Real.sqrt d)⁻¹ : ℝ) : ℂ) •
    ∑ j : ZMod d, ZMod.stdAddChar (j * s) • ket (shiftTuple j offsets)

/-- Explicit amplitude of `psi3 d s offsets` at basis configuration `x`. -/
theorem psi3_apply (d : ℕ) [NeZero d] {q : ℕ} (s : ZMod d) (offsets : Fin q → ZMod d)
    (x : Fin (q + 1) → ZMod d) :
    (psi3 d s offsets).ofLp x =
      if x = shiftTuple (x 0) offsets then
        (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (x 0 * s)
      else 0 := by
  simp only [psi3, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
    ket_apply, smul_eq_mul]
  split_ifs with hx
  · rw [Finset.sum_eq_single (x 0)]
    · rw [ite_eq_left_iff.mpr (fun h => absurd hx h), mul_one]
    · intro j _ hj
      have hne : x ≠ shiftTuple j offsets := by
        intro heq
        exact hj (by simpa only [shiftTuple_zero] using (congrFun heq 0).symm)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    · intro h
      exact absurd (mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · ring
    · intro j _
      have hne : x ≠ shiftTuple j offsets := by
        intro heq
        have hj : x 0 = j := by simpa only [shiftTuple_zero] using congrFun heq 0
        exact hx (hj ▸ heq)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]

/-- The additive character `ZMod.stdAddChar` has unit complex norm. -/
private theorem norm_stdAddChar (d : ℕ) [NeZero d] (a : ZMod d) :
    ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- `psi3 d s offsets` is a unit vector for all `d ≥ 1`, `s`, and `offsets`. -/
theorem norm_psi3 (d : ℕ) [NeZero d] {q : ℕ} (s : ZMod d) (offsets : Fin q → ZMod d) :
    ‖psi3 d s offsets‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hterm : ∀ x : Fin (q + 1) → ZMod d,
      ‖(psi3 d s offsets).ofLp x‖ ^ 2 =
        if x = shiftTuple (x 0) offsets then (d : ℝ)⁻¹ else 0 := by
    intro x
    rw [psi3_apply]
    split_ifs with hx
    · rw [norm_mul, norm_stdAddChar, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hfilt : univ.filter (fun x : Fin (q + 1) → ZMod d => x = shiftTuple (x 0) offsets) =
      univ.image (fun j : ZMod d => shiftTuple j offsets) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx
      exact ⟨x 0, hx.symm⟩
    · rintro ⟨j, rfl⟩
      simp
  rw [hfilt, Finset.sum_const, Finset.card_image_of_injective _ (shiftTuple_injective_fst offsets),
    Finset.card_univ, ZMod.card, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d))

/-- Born-rule measurement probability of `psi3 d s offsets` (`main.tex:187-194`). -/
theorem measure_psi3_apply (d : ℕ) [NeZero d] {q : ℕ} (s : ZMod d) (offsets : Fin q → ZMod d)
    (x : Fin (q + 1) → ZMod d) :
    measure (psi3 d s offsets) (norm_psi3 d s offsets) x =
      if x = shiftTuple (x 0) offsets then (d : ENNReal)⁻¹ else 0 := by
  rw [measure_apply, psi3_apply]
  split_ifs with hx
  · rw [norm_mul, norm_stdAddChar, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos d)), ENNReal.ofReal_natCast]
  · simp

/-- Support of `measure (psi3 d s offsets) _`: exactly the `d` shift tuples
`shiftTuple j offsets`. -/
theorem mem_support_measure_psi3_iff (d : ℕ) [NeZero d] {q : ℕ} (s : ZMod d)
    (offsets : Fin q → ZMod d) (x : Fin (q + 1) → ZMod d) :
    x ∈ (measure (psi3 d s offsets) (norm_psi3 d s offsets)).support ↔
      ∃ j : ZMod d, x = shiftTuple j offsets := by
  rw [PMF.mem_support_iff, measure_psi3_apply, exists_shiftTuple_iff]
  split_ifs with hx
  · exact iff_of_true (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top d)) hx
  · exact iff_of_false (not_not.mpr rfl) hx

/-- Sharp characterization of when all `q + 1` single-particle measurements of `psi3` yield
pairwise distinct values (`main.tex:194`, repaired with `∀ r, offsets r ≠ 0`):
every outcome in the support is injective iff `offsets` is injective and nowhere zero. -/
theorem measure_psi3_outcomes_injective_iff (d : ℕ) [NeZero d] {q : ℕ} (s : ZMod d)
    (offsets : Fin q → ZMod d) :
    (∀ x ∈ (measure (psi3 d s offsets) (norm_psi3 d s offsets)).support, Function.Injective x) ↔
      Function.Injective offsets ∧ ∀ r : Fin q, offsets r ≠ 0 := by
  constructor
  · intro hinj
    have h0 : Function.Injective (shiftTuple (0 : ZMod d) offsets) :=
      hinj _ ((mem_support_measure_psi3_iff d s offsets _).mpr ⟨0, rfl⟩)
    refine ⟨fun r₁ r₂ heq => ?_, fun r hr => ?_⟩
    · have hsucc : shiftTuple (0 : ZMod d) offsets r₁.succ =
          shiftTuple (0 : ZMod d) offsets r₂.succ := by
        rw [shiftTuple_succ, shiftTuple_succ, heq]
      exact Fin.succ_injective _ (h0 hsucc)
    · have hEq : shiftTuple (0 : ZMod d) offsets r.succ = shiftTuple (0 : ZMod d) offsets 0 := by
        rw [shiftTuple_succ, shiftTuple_zero, hr, add_zero]
      exact Fin.succ_ne_zero r (h0 hEq)
  · rintro ⟨hinj, hnz⟩ x hx
    rcases (mem_support_measure_psi3_iff d s offsets x).mp hx with ⟨j, rfl⟩
    intro r₁ r₂
    refine Fin.cases ?_ (fun a => ?_) r₁ <;> refine Fin.cases ?_ (fun b => ?_) r₂ <;> intro heq
    · rfl
    · simp only [shiftTuple_zero, shiftTuple_succ] at heq
      have hb : offsets b = 0 := by
        have := congrArg (fun z => z - j) heq
        simpa only [sub_self, add_sub_cancel_left] using this.symm
      exact absurd hb (hnz b)
    · simp only [shiftTuple_zero, shiftTuple_succ] at heq
      have ha : offsets a = 0 := by
        have := congrArg (fun z => z - j) heq
        simpa only [sub_self, add_sub_cancel_left] using this
      exact absurd ha (hnz a)
    · simp only [shiftTuple_succ] at heq
      exact congrArg Fin.succ (hinj (add_left_cancel heq))

/-- **Counterexample to the literal claim of `main.tex:189,194`**: for every `w ≥ 1`, there exist
pairwise distinct offsets `i_1, ..., i_w ∈ {0, ..., w}` (namely `i_r = r - 1`, so `i_1 = 0`) for
which *every* measurement outcome `x` in the support of `|Ψ^0_{i_1, ..., i_w}⟩_{w+1}` satisfies
`x 0 = x 1` (particles `0` and `1` always measure to the same value). -/
theorem psi3_zero_offset_counterexample {w : ℕ} (hw : 1 ≤ w) :
    ∃ offsets : Fin w → ZMod (w + 1),
      Function.Injective offsets ∧
      ∀ x ∈ (measure (psi3 (w + 1) 0 offsets) (norm_psi3 (w + 1) 0 offsets)).support,
        x 0 = x ⟨1, by omega⟩ ∧ ¬ Function.Injective x := by
  let offsets : Fin w → ZMod (w + 1) := fun r => (r.val : ZMod (w + 1))
  have hinj : Function.Injective offsets := by
    intro r₁ r₂ heq
    have h1 : r₁.val < w + 1 := Nat.lt_succ_of_lt r₁.isLt
    have h2 : r₂.val < w + 1 := Nat.lt_succ_of_lt r₂.isLt
    have hval : r₁.val = r₂.val := by
      have h := congrArg ZMod.val heq
      simpa only [offsets, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using h
    exact Fin.ext hval
  refine ⟨offsets, hinj, ?_⟩
  intro x hx
  rcases (mem_support_measure_psi3_iff (w + 1) 0 offsets x).mp hx with ⟨j, rfl⟩
  have h1 : (⟨1, by omega⟩ : Fin (w + 1)) = (⟨0, hw⟩ : Fin w).succ := rfl
  have heq : shiftTuple j offsets 0 = shiftTuple j offsets ⟨1, by omega⟩ := by
    rw [h1, shiftTuple_zero, shiftTuple_succ]
    simp [offsets]
  refine ⟨heq, fun h => ?_⟩
  have h01 : (0 : Fin (w + 1)) = ⟨1, by omega⟩ := h heq
  have hval : (0 : ℕ) = 1 := congrArg Fin.val h01
  exact Nat.zero_ne_one hval

end Psi3

/-! ### Quantum Fourier Decoy Basis (`main.tex:253`) -/

section DecoyBasis

/-- The Fourier decoy state `F |j⟩` (`main.tex:253`) defined via `Cslib.Quantum.qft (w + 1)`. -/
noncomputable def dftState (w : ℕ) (j : ZMod (w + 1)) : EuclideanSpace ℂ (ZMod (w + 1)) :=
  WithLp.toLp 2 ((qft (w + 1) : Matrix (ZMod (w + 1)) (ZMod (w + 1)) ℂ) *ᵥ (ket j).ofLp)

/-- Explicit computational-basis amplitude of `dftState w j`. -/
theorem dftState_apply (w : ℕ) (j k : ZMod (w + 1)) :
    (dftState w j).ofLp k =
      (((Real.sqrt (w + 1 : ℕ))⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (k * j) := by
  simp only [dftState, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_univ, ↓reduceIte, qft_apply]

/-- `dftState w j` is a unit vector. -/
theorem norm_dftState (w : ℕ) (j : ZMod (w + 1)) : ‖dftState w j‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hterm : ∀ k : ZMod (w + 1), ‖(dftState w j).ofLp k‖ ^ 2 = ((w + 1 : ℕ) : ℝ)⁻¹ := by
    intro k
    rw [dftState_apply, norm_mul, norm_stdAddChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

/-- Measuring a Fourier decoy state `F |j⟩` in the computational basis yields the uniform
distribution on `ZMod (w + 1)` (mutual unbiasedness of computational and Fourier bases,
`main.tex:253`). -/
theorem measure_dftState_computational (w : ℕ) (j : ZMod (w + 1)) :
    measure (dftState w j) (norm_dftState w j) = uniformOfFintype (ZMod (w + 1)) := by
  ext k
  rw [measure_apply, dftState_apply, uniformOfFintype_apply, ZMod.card, norm_mul,
    norm_stdAddChar, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast]

/-- Applying the inverse QFT `F*` to a computational basis state `|k⟩`. -/
noncomputable def invDftKet (w : ℕ) (k : ZMod (w + 1)) : EuclideanSpace ℂ (ZMod (w + 1)) :=
  WithLp.toLp 2 ((star (qft (w + 1) : Matrix (ZMod (w + 1)) (ZMod (w + 1)) ℂ)) *ᵥ (ket k).ofLp)

/-- Explicit amplitude of `F* |k⟩`. -/
theorem invDftKet_apply (w : ℕ) (k r : ZMod (w + 1)) :
    (invDftKet w k).ofLp r =
      (((Real.sqrt (w + 1 : ℕ))⁻¹ : ℝ) : ℂ) * star (ZMod.stdAddChar (k * r)) := by
  simp only [invDftKet, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_univ, ↓reduceIte, Matrix.star_apply, qft_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal]

/-- `invDftKet w k` is a unit vector. -/
theorem norm_invDftKet (w : ℕ) (k : ZMod (w + 1)) : ‖invDftKet w k‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hterm : ∀ r : ZMod (w + 1), ‖(invDftKet w k).ofLp r‖ ^ 2 = ((w + 1 : ℕ) : ℝ)⁻¹ := by
    intro r
    rw [invDftKet_apply, norm_mul, norm_star, norm_stdAddChar, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

/-- BB84/qudit intercept-resend detection probability (`main.tex:253`): if an eavesdropper measures
a Fourier decoy `F |j⟩` in the computational basis (obtaining `k`) and resends `|k⟩`, then the
receiver's Fourier-basis check (`F*` followed by computational measurement) detects tampering
(outcome `≠ j`) with exact probability `w / (w + 1)`. -/
theorem dft_decoy_intercept_resend_error_prob (w : ℕ) (j : ZMod (w + 1)) :
    let interceptResend : PMF (ZMod (w + 1)) :=
      (measure (dftState w j) (norm_dftState w j)).bind
        (fun k => measure (invDftKet w k) (norm_invDftKet w k))
    (interceptResend.toOuterMeasure {r | r ≠ j}) = (w : ENNReal) / (w + 1 : ℕ) := by
  intro interceptResend
  have hker : ∀ k : ZMod (w + 1),
      measure (invDftKet w k) (norm_invDftKet w k) = uniformOfFintype (ZMod (w + 1)) := by
    intro k
    ext r
    rw [measure_apply, invDftKet_apply, uniformOfFintype_apply, ZMod.card, norm_mul,
      norm_star, norm_stdAddChar, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]
  have hdist : interceptResend = uniformOfFintype (ZMod (w + 1)) := by
    change (measure (dftState w j) (norm_dftState w j)).bind _ = _
    simp_rw [hker]
    exact PMF.bind_const _ _
  rw [hdist, PMF.toOuterMeasure_apply_fintype]
  have hsum : ∑ r : ZMod (w + 1), ({r | r ≠ j} : Set (ZMod (w + 1))).indicator
      (fun a => uniformOfFintype (ZMod (w + 1)) a) r =
      ∑ _r ∈ univ.erase j, ((w + 1 : ℕ) : ENNReal)⁻¹ := by
    have hfilt : univ.filter (fun r : ZMod (w + 1) => r ≠ j) = univ.erase j := by
      ext r; simp
    rw [← hfilt]
    have h1 : ∑ r : ZMod (w + 1), ({r | r ≠ j} : Set (ZMod (w + 1))).indicator
        (fun a => uniformOfFintype (ZMod (w + 1)) a) r =
        ∑ r ∈ univ.filter (fun r : ZMod (w + 1) => r ≠ j),
          uniformOfFintype (ZMod (w + 1)) r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r ≠ j <;> simp [Set.indicator, hr]
    rw [h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [uniformOfFintype_apply, ZMod.card]
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (mem_univ j), Finset.card_univ, ZMod.card,
    Nat.add_sub_cancel, nsmul_eq_mul, div_eq_mul_inv]

end DecoyBasis

/-! ### Figure 1 List Distribution Protocol (`fig:list_distribution`, `main.tex:202-242`) -/

section Figure1

/-- Particle index assigned to party `i : Fin n` out of `w + 1` particles (assuming `n ≤ w`). -/
@[expose]
def partyParticle {n w : ℕ} (hnw : n ≤ w) (i : Fin n) : Fin (w + 1) :=
  ⟨i.val, by omega⟩

/-- Party `0` maps to particle index `0`. -/
theorem partyParticle_zero {n w : ℕ} [NeZero n] (hnw : n ≤ w) :
    partyParticle hnw (0 : Fin n) = 0 :=
  rfl

/-- Index of the commander's second (correlation-detection) particle out of `w + 1` particles
(assuming `n ≤ w`). -/
@[expose]
def cmdCheckParticle {n w : ℕ} (hnw : n ≤ w) : Fin (w + 1) :=
  ⟨n, by omega⟩

/-- Extract `(partyValues, commanderSecondParticle)` from a `(w + 1)`-particle measurement. -/
@[expose]
def extractParticles {n w : ℕ} (hnw : n ≤ w) (x : Fin (w + 1) → ZMod (w + 1)) :
    (Fin n → ZMod (w + 1)) × ZMod (w + 1) :=
  (fun i => x (partyParticle hnw i), x (cmdCheckParticle hnw))

/-- First projection of `extractParticles`: party `i` receives particle `partyParticle hnw i`. -/
theorem extractParticles_fst {n w : ℕ} (hnw : n ≤ w) (x : Fin (w + 1) → ZMod (w + 1))
    (i : Fin n) :
    (extractParticles hnw x).1 i = x (partyParticle hnw i) :=
  rfl

/-- Second projection of `extractParticles`: the commander's check particle. -/
theorem extractParticles_snd {n w : ℕ} (hnw : n ≤ w) (x : Fin (w + 1) → ZMod (w + 1)) :
    (extractParticles hnw x).2 = x (cmdCheckParticle hnw) :=
  rfl

/-- Single-position quantum measurement distribution at a correlated position
(`fig:list_distribution` Step 2(a), `main.tex:216`). -/
noncomputable def correlatedPosPMF {n w : ℕ} (hnw : n ≤ w)
    (offsets : Fin w → ZMod (w + 1)) :
    PMF ((Fin n → ZMod (w + 1)) × ZMod (w + 1)) :=
  (measure (psi3 (w + 1) 0 offsets) (norm_psi3 (w + 1) 0 offsets)).map (extractParticles hnw)

/-- At a correlated position with valid (injective, nonzero) offsets, every outcome in the support
of `correlatedPosPMF` gives pairwise distinct values to all `n` parties and gives the commander
two different particle values (`col c ≠ chk`). -/
theorem correlatedPosPMF_support {n w : ℕ} (hnw : n ≤ w) (c : Fin n)
    {offsets : Fin w → ZMod (w + 1)}
    (hoff : Function.Injective offsets ∧ ∀ r : Fin w, offsets r ≠ 0)
    {col : Fin n → ZMod (w + 1)} {chk : ZMod (w + 1)}
    (hmem : (col, chk) ∈ (correlatedPosPMF hnw offsets).support) :
    Function.Injective col ∧ col c ≠ chk := by
  rw [correlatedPosPMF, PMF.support_map] at hmem
  rcases hmem with ⟨x, hx, hEq⟩
  have hxinj : Function.Injective x :=
    (measure_psi3_outcomes_injective_iff (w + 1) 0 offsets).mpr hoff x hx
  have hcol : col = fun i => x (partyParticle hnw i) := (Prod.mk.inj hEq).1.symm
  have hchk : chk = x (cmdCheckParticle hnw) := (Prod.mk.inj hEq).2.symm
  subst hcol; subst hchk
  refine ⟨fun i j hij => ?_, fun hcc => ?_⟩
  · have hpart := hxinj hij
    exact Fin.ext (by simpa [partyParticle] using congrArg Fin.val hpart)
  · have hpart := hxinj hcc
    have hval : c.val = n := by
      simpa [partyParticle, cmdCheckParticle] using congrArg Fin.val hpart
    omega

/-- Single-position quantum measurement distribution at a non-correlated position
(`fig:list_distribution` Step 2(b), `main.tex:219`): the commander receives `psi1 w` (two identical
uniform values), and every other party independently receives `psi0 w`. -/
noncomputable def uncorrelatedPosPMF {n w : ℕ} (c : Fin n) :
    PMF ((Fin n → ZMod (w + 1)) × ZMod (w + 1)) :=
  (measure (psi1 w) (norm_psi1 w)).bind fun cmdPair =>
    (pmfPi (fun _ : {i : Fin n // i ≠ c} => measure (psi0 w) (norm_psi0 w))).map fun others =>
      (fun i => if h : i = c then cmdPair.1 else others ⟨i, h⟩, cmdPair.2)

/-- Explicit probability mass of `uncorrelatedPosPMF`: uniform over `(col, col c)` with weight
`(w + 1)^{-n}`, and `0` whenever `chk ≠ col c`. -/
theorem uncorrelatedPosPMF_apply {n w : ℕ} (c : Fin n)
    (col : Fin n → ZMod (w + 1)) (chk : ZMod (w + 1)) :
    uncorrelatedPosPMF c (col, chk) =
      if chk = col c then ((w + 1 : ENNReal) ^ n)⁻¹ else 0 := by
  unfold uncorrelatedPosPMF
  rw [PMF.bind_apply, tsum_fintype]
  have hterm : ∀ cmdPair : ZMod (w + 1) × ZMod (w + 1),
      measure (psi1 w) (norm_psi1 w) cmdPair *
        ((pmfPi (fun _ : {i : Fin n // i ≠ c} => measure (psi0 w) (norm_psi0 w))).map
          (fun others => (fun i => if h : i = c then cmdPair.1 else others ⟨i, h⟩, cmdPair.2)))
          (col, chk) =
      if cmdPair = (col c, chk) then
        (if col c = chk then ((w + 1 : ℕ) : ENNReal)⁻¹ else 0) * ((w + 1 : ENNReal) ^ (n - 1))⁻¹
      else 0 := by
    intro cmdPair
    rw [PMF.map_apply, tsum_fintype]
    by_cases hpair : cmdPair = (col c, chk)
    · subst hpair
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), measure_psi1_apply]
      congr 1
      let target : {i : Fin n // i ≠ c} → ZMod (w + 1) := fun i => col i.1
      rw [Finset.sum_eq_single target]
      · have hEq : ((fun i => if h : i = c then col c else target ⟨i, h⟩), chk) = (col, chk) := by
          ext i
          · by_cases hi : i = c <;> simp [target, hi]
          · rfl
        dsimp only
        split_ifs with hcond
        · rw [pmfPi_apply]
          simp_rw [measure_psi0, uniformOfFintype_apply, ZMod.card]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
            Fintype.card_unique, ENNReal.inv_pow]
          norm_cast
        · exact absurd hEq.symm hcond
      · intro others _ hne
        have hnot : (col, chk) ≠
            ((fun i => if h : i = c then col c else others ⟨i, h⟩), chk) := by
          intro heq
          apply hne
          ext ⟨i, hi⟩
          have := congrFun (Prod.mk.inj heq).1 i
          simpa [target, hi] using this.symm
        simp [hnot]
      · intro h
        exact absurd (mem_univ _) h
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hpair)]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun others _ => ?_)
      have hnot : (col, chk) ≠
          ((fun i => if h : i = c then cmdPair.1 else others ⟨i, h⟩), cmdPair.2) := by
        intro heq
        apply hpair
        have h1 : col c = cmdPair.1 := by
          simpa using congrFun (Prod.mk.inj heq).1 c
        have h2 : chk = cmdPair.2 := (Prod.mk.inj heq).2
        exact Prod.ext h1.symm h2.symm
      split_ifs with hcond
      · exact absurd hcond hnot
      · rfl
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' univ (col c, chk), ite_eq_left_iff.mpr (fun h => absurd (mem_univ _) h)]
  by_cases hchk : chk = col c
  · rw [ite_eq_left_iff.mpr (fun h => absurd hchk.symm h),
      ite_eq_left_iff.mpr (fun h => absurd hchk h)]
    have hn : 1 ≤ n := Fin.pos c
    rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp))]
    congr 1
    have hpow : ((w + 1 : ℕ) : ENNReal) * ((w + 1 : ENNReal) ^ (n - 1)) =
        (w + 1 : ENNReal) ^ n := by
      have : (w + 1 : ENNReal) ^ 1 * (w + 1 : ENNReal) ^ (n - 1) = (w + 1 : ENNReal) ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' hn]
      simpa using this
    exact hpow
  · rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hchk),
      ite_eq_right_iff.mpr (fun h => absurd h hchk), zero_mul]

/-- At a non-correlated position, every outcome in the support of `uncorrelatedPosPMF` has
identical commander particles (`chk = col c`). -/
theorem uncorrelatedPosPMF_support {n w : ℕ} (c : Fin n)
    {col : Fin n → ZMod (w + 1)} {chk : ZMod (w + 1)}
    (hmem : (col, chk) ∈ (uncorrelatedPosPMF c).support) :
    chk = col c := by
  rw [PMF.mem_support_iff, uncorrelatedPosPMF_apply] at hmem
  by_contra hne
  simp [hne] at hmem

/-- Full length-`len` distribution of Figure 1 (`fig:list_distribution`, `main.tex:202-242`) for a
chosen correlated set `Q : Finset (Fin len)` and per-position offsets. Output pairs
`(S, cmdCheck)` consist of the parties' lists `S : Fin n → Fin len → ZMod (w + 1)` and the
commander's second-particle list `cmdCheck : Fin len → ZMod (w + 1)`. -/
noncomputable def fig1FixedQPMF {n w len : ℕ} (hnw : n ≤ w) (c : Fin n)
    (Q : Finset (Fin len)) (offsets : Fin len → Fin w → ZMod (w + 1)) :
    PMF ((Fin n → Fin len → ZMod (w + 1)) × (Fin len → ZMod (w + 1))) :=
  (pmfPi fun t : Fin len =>
    if t ∈ Q then correlatedPosPMF hnw (offsets t) else uncorrelatedPosPMF c).map
      (fun pos => (fun i t => (pos t).1 i, fun t => (pos t).2))

/-- Support membership criterion for `fig1FixedQPMF`: `(S, cmdCheck)` lies in the support iff
at every correlated position `t ∈ Q` the pair `(fun i => S i t, cmdCheck t)` arises from
`psi3 (w + 1) 0 (offsets t)`, and at every non-correlated position `t ∉ Q` we have
`cmdCheck t = S c t`. -/
theorem mem_support_fig1FixedQPMF_iff {n w len : ℕ} (hnw : n ≤ w) (c : Fin n)
    (Q : Finset (Fin len)) (offsets : Fin len → Fin w → ZMod (w + 1))
    (S : Fin n → Fin len → ZMod (w + 1)) (cmdCheck : Fin len → ZMod (w + 1)) :
    (S, cmdCheck) ∈ (fig1FixedQPMF hnw c Q offsets).support ↔
      ∀ t : Fin len,
        if t ∈ Q then
          ∃ j : ZMod (w + 1),
            (fun i => S i t) = (fun i => shiftTuple j (offsets t) (partyParticle hnw i)) ∧
            cmdCheck t = shiftTuple j (offsets t) (cmdCheckParticle hnw)
        else cmdCheck t = S c t := by
  rw [fig1FixedQPMF, PMF.support_map]
  constructor
  · rintro ⟨pos, hpos, hEq⟩ t
    rw [mem_support_pmfPi_iff] at hpos
    have hS : S = fun i t => (pos t).1 i := (Prod.mk.inj hEq).1.symm
    have hchk : cmdCheck = fun t => (pos t).2 := (Prod.mk.inj hEq).2.symm
    subst hS; subst hchk
    have hpt := hpos t
    by_cases ht : t ∈ Q
    · rw [ite_eq_left_iff.mpr (fun h => absurd ht h)] at hpt ⊢
      rw [correlatedPosPMF, PMF.support_map] at hpt
      rcases hpt with ⟨x, hx, hxEq⟩
      rcases (mem_support_measure_psi3_iff (w + 1) 0 (offsets t) x).mp hx with ⟨j, rfl⟩
      exact ⟨j, (Prod.mk.inj hxEq).1.symm, (Prod.mk.inj hxEq).2.symm⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h ht)] at hpt ⊢
      exact uncorrelatedPosPMF_support c hpt
  · intro h
    refine ⟨fun t => (fun i => S i t, cmdCheck t), ?_, rfl⟩
    rw [mem_support_pmfPi_iff]
    intro t
    have ht := h t
    by_cases hmem : t ∈ Q
    · rw [ite_eq_left_iff.mpr (fun h' => absurd hmem h')] at ht ⊢
      rcases ht with ⟨j, h1, h2⟩
      rw [correlatedPosPMF, PMF.support_map]
      refine ⟨shiftTuple j (offsets t),
        (mem_support_measure_psi3_iff (w + 1) 0 (offsets t) _).mpr ⟨j, rfl⟩,
        Prod.ext h1.symm h2.symm⟩
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hmem)] at ht ⊢
      rw [PMF.mem_support_iff, uncorrelatedPosPMF_apply,
        ite_eq_left_iff.mpr (fun h' => absurd ht h')]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by simp))

/-- **Soundness of Figure 1 (`fig:list_distribution`, `main.tex:202-246`)**: whenever all correlated
positions use injective nonzero offsets, every execution in the support of `fig1FixedQPMF` yields:
1. a `$Q$-correlated` family of lists `S`, and
2. exact commander detection of `Q` via `{t | S c t ≠ cmdCheck t} = Q`. -/
theorem fig1_produces_q_correlated_and_commander_detects {n w len : ℕ} (hnw : n ≤ w) (c : Fin n)
    (Q : Finset (Fin len)) (offsets : Fin len → Fin w → ZMod (w + 1))
    (hoff : ∀ t ∈ Q, Function.Injective (offsets t) ∧ ∀ r : Fin w, offsets t r ≠ 0)
    {S : Fin n → Fin len → ZMod (w + 1)} {cmdCheck : Fin len → ZMod (w + 1)}
    (hmem : (S, cmdCheck) ∈ (fig1FixedQPMF hnw c Q offsets).support) :
    IsQCorrelated S Q ∧ univ.filter (fun t : Fin len => S c t ≠ cmdCheck t) = Q := by
  rw [fig1FixedQPMF, PMF.support_map] at hmem
  rcases hmem with ⟨pos, hpos, hEq⟩
  rw [mem_support_pmfPi_iff] at hpos
  have hS : S = fun i t => (pos t).1 i := (Prod.mk.inj hEq).1.symm
  have hchk : cmdCheck = fun t => (pos t).2 := (Prod.mk.inj hEq).2.symm
  subst hS; subst hchk
  constructor
  · intro i j hij t ht
    have hpt := hpos t
    rw [ite_eq_left_iff.mpr (fun h => absurd ht h)] at hpt
    have ⟨hinj, _⟩ := correlatedPosPMF_support hnw c (hoff t ht) hpt
    exact fun h => hij (hinj h)
  · ext t
    simp only [mem_filter, mem_univ, true_and]
    have hpt := hpos t
    by_cases ht : t ∈ Q
    · rw [ite_eq_left_iff.mpr (fun h => absurd ht h)] at hpt
      have ⟨_, hne⟩ := correlatedPosPMF_support hnw c (hoff t ht) hpt
      exact ⟨fun _ => ht, fun _ => hne⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h ht)] at hpt
      have heq := uncorrelatedPosPMF_support c hpt
      exact ⟨fun hne => absurd heq.symm hne, fun h => absurd h ht⟩

end Figure1

/-! ### Uniform Random Valid Offsets and Probabilistic Property 2 (`main.tex:151-161`) -/

section ProbabilisticModel

/-- Type of valid nonzero injective offset tuples `Fin w → ZMod (w + 1)`, represented as
bijections `Fin w ≃ {x : ZMod (w + 1) // x ≠ 0}`. -/
public abbrev ValidOffsets (w : ℕ) := Fin w ≃ {x : ZMod (w + 1) // x ≠ 0}

/-- Underlying offset function `Fin w → ZMod (w + 1)` of a `ValidOffsets w`. -/
@[expose]
def ValidOffsets.toFunZMod {w : ℕ} (e : ValidOffsets w) : Fin w → ZMod (w + 1) :=
  fun r => (e r).1

/-- Pointwise evaluation of `ValidOffsets.toFunZMod`. -/
theorem ValidOffsets.toFunZMod_eval {w : ℕ} (e : ValidOffsets w) (r : Fin w) :
    e.toFunZMod r = (e r).1 :=
  rfl

/-- Every `ValidOffsets w` is injective and nowhere zero. -/
theorem ValidOffsets.injective_and_ne_zero {w : ℕ} (e : ValidOffsets w) :
    Function.Injective e.toFunZMod ∧ ∀ r : Fin w, e.toFunZMod r ≠ 0 :=
  ⟨fun _ _ h => e.injective (Subtype.ext h), fun r => (e r).2⟩

/-- `ValidOffsets w` is nonempty. -/
instance instNonemptyValidOffsets (w : ℕ) : Nonempty (ValidOffsets w) := by
  classical
  have hcard : Fintype.card (Fin w) = Fintype.card {x : ZMod (w + 1) // x ≠ 0} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
    omega
  exact ⟨Fintype.equivOfCardEq hcard⟩

/-- Cardinality of `ValidOffsets w` equals `w!`. -/
theorem card_validOffsets (w : ℕ) : Fintype.card (ValidOffsets w) = w.factorial := by
  classical
  have hcard : Fintype.card (Fin w) = Fintype.card {x : ZMod (w + 1) // x ≠ 0} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
    omega
  have heq : Fintype.card (ValidOffsets w) = Fintype.card (Equiv.Perm (Fin w)) :=
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin w)) (Fintype.equivOfCardEq hcard).symm)
  rw [heq, Fintype.card_perm, Fintype.card_fin]

/-- Correlated `(w + 1)`-particle distribution obtained by drawing `e : ValidOffsets w` uniformly
at random and measuring `psi3 (w + 1) 0 e.toFunZMod`. -/
noncomputable def randomPsi3PMF (w : ℕ) : PMF (Fin (w + 1) → ZMod (w + 1)) :=
  (uniformOfFintype (ValidOffsets w)).bind fun e =>
    measure (psi3 (w + 1) 0 e.toFunZMod) (norm_psi3 (w + 1) 0 e.toFunZMod)

/-- Mixing `measure (psi3 (w + 1) 0 e.toFunZMod)` uniformly over `ValidOffsets w` produces the
exact uniform distribution over all injective `(w + 1)`-tuples `Fin (w + 1) → ZMod (w + 1)`
(weight `((w + 1)!)⁻¹` on bijections, `0` otherwise). -/
theorem randomPsi3PMF_apply (w : ℕ) (x : Fin (w + 1) → ZMod (w + 1)) :
    randomPsi3PMF w x =
      if Function.Injective x then (((w + 1).factorial : ℕ) : ENNReal)⁻¹ else 0 := by
  classical
  unfold randomPsi3PMF
  rw [PMF.bind_apply, tsum_fintype]
  split_ifs with hx
  · let f : Fin w → {y : ZMod (w + 1) // y ≠ 0} := fun r =>
      ⟨x r.succ - x 0, sub_ne_zero.mpr (fun h => Fin.succ_ne_zero r (hx h))⟩
    have hfinj : Function.Injective f := by
      intro r₁ r₂ h
      have hval : x r₁.succ - x 0 = x r₂.succ - x 0 := congrArg Subtype.val h
      exact Fin.succ_injective _ (hx (sub_left_inj.mp hval))
    have hcard : Fintype.card (Fin w) = Fintype.card {y : ZMod (w + 1) // y ≠ 0} := by
      rw [Fintype.card_fin, Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
      omega
    let e₀ : ValidOffsets w := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, hcard⟩)
    rw [Finset.sum_eq_single e₀]
    · have hxshift : x = shiftTuple (x 0) e₀.toFunZMod := by
        ext r
        refine Fin.cases ?_ (fun a => ?_) r
        · simp
        · simp [shiftTuple_succ, ValidOffsets.toFunZMod, e₀, f]
      rw [uniformOfFintype_apply, card_validOffsets, measure_psi3_apply,
        ite_eq_left_iff.mpr (fun h => absurd hxshift h),
        ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp))]
      congr 1
      norm_cast
      rw [mul_comm, Nat.factorial_succ]
    · intro e _ hne
      have hnot : x ≠ shiftTuple (x 0) e.toFunZMod := by
        intro hEq
        apply hne
        ext r
        have hr := congrFun hEq r.succ
        simp only [shiftTuple_succ, ValidOffsets.toFunZMod] at hr
        have hsub : (e r).1 = x r.succ - x 0 := by
          have := congrArg (fun z => z - x 0) hr
          simpa only [add_sub_cancel_left] using this.symm
        simpa [e₀, f] using hsub
      rw [measure_psi3_apply, ite_eq_right_iff.mpr (fun h => absurd h hnot), mul_zero]
    · intro h
      exact absurd (mem_univ _) h
  · refine Finset.sum_eq_zero fun e _ => ?_
    have hnot : x ≠ shiftTuple (x 0) e.toFunZMod := by
      intro hEq
      have hmem : x ∈ (measure (psi3 (w + 1) 0 e.toFunZMod)
          (norm_psi3 (w + 1) 0 e.toFunZMod)).support :=
        (mem_support_measure_psi3_iff (w + 1) 0 e.toFunZMod x).mpr ⟨x 0, hEq⟩
      exact hx ((measure_psi3_outcomes_injective_iff (w + 1) 0 e.toFunZMod).mpr
        e.injective_and_ne_zero x hmem)
    rw [measure_psi3_apply, ite_eq_right_iff.mpr (fun h => absurd h hnot), mul_zero]

/-- Single-position randomized correlated distribution extracted for `n` parties and the
commander's check particle. -/
noncomputable def randomCorrelatedPosPMF {n w : ℕ} (hnw : n ≤ w) :
    PMF ((Fin n → ZMod (w + 1)) × ZMod (w + 1)) :=
  (randomPsi3PMF w).map (extractParticles hnw)

/-- Exact two-party marginal probability under `randomPsi3PMF w`: for any two distinct particle
indices `a ≠ b` and distinct values `v₀ ≠ v₁ : ZMod (w + 1)`, the probability that `x a = v₀` and
`x b = v₁` equals `((w + 1) * w)⁻¹`. -/
theorem randomPsi3PMF_two_particle_prob {w : ℕ} {a b : Fin (w + 1)} (hab : a ≠ b)
    {v₀ v₁ : ZMod (w + 1)} (hv : v₀ ≠ v₁) :
    ∑ x : Fin (w + 1) → ZMod (w + 1),
      (if x a = v₀ ∧ x b = v₁ then randomPsi3PMF w x else 0) =
      (((w + 1) * w : ℕ) : ENNReal)⁻¹ := by
  classical
  have hw : 1 ≤ w := by
    by_contra h
    push Not at h
    have hw0 : w = 0 := by omega
    subst hw0
    exact hab (Fin.ext (by omega))
  simp_rw [randomPsi3PMF_apply]
  let S : Finset (Fin (w + 1) → ZMod (w + 1)) :=
    univ.filter (fun x => x a = v₀ ∧ x b = v₁ ∧ Function.Injective x)
  have hsum : ∑ x : Fin (w + 1) → ZMod (w + 1),
      (if x a = v₀ ∧ x b = v₁ then
        if Function.Injective x then (((w + 1).factorial : ℕ) : ENNReal)⁻¹ else 0
      else 0) =
      ∑ _x ∈ S, (((w + 1).factorial : ℕ) : ENNReal)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : x a = v₀ ∧ x b = v₁ <;> by_cases h2 : Function.Injective x <;> simp [h1, h2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  let DomRest := {r : Fin (w + 1) // r ≠ a ∧ r ≠ b}
  let CodRest := {z : ZMod (w + 1) // z ≠ v₀ ∧ z ≠ v₁}
  have hcardDom : Fintype.card DomRest = w - 1 := by
    have h1 : Fintype.card DomRest = (univ.filter (fun r : Fin (w + 1) => r ≠ a ∧ r ≠ b)).card :=
      Fintype.card_subtype _
    have h2 : univ.filter (fun r : Fin (w + 1) => r ≠ a ∧ r ≠ b) = (univ.erase a).erase b := by
      ext r; simp [and_comm]
    rw [h1, h2, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ b⟩),
      card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    omega
  have hcardCod : Fintype.card CodRest = w - 1 := by
    have h1 : Fintype.card CodRest =
        (univ.filter (fun z : ZMod (w + 1) => z ≠ v₀ ∧ z ≠ v₁)).card :=
      Fintype.card_subtype _
    have h2 : univ.filter (fun z : ZMod (w + 1) => z ≠ v₀ ∧ z ≠ v₁) =
        (univ.erase v₀).erase v₁ := by
      ext z; simp [and_comm]
    rw [h1, h2, card_erase_of_mem (mem_erase.mpr ⟨hv.symm, mem_univ v₁⟩),
      card_erase_of_mem (mem_univ v₀), card_univ, ZMod.card]
    omega
  let toFunS : (DomRest ≃ CodRest) → (Fin (w + 1) → ZMod (w + 1)) := fun e r =>
    if h1 : r = a then v₀
    else if h2 : r = b then v₁
    else (e ⟨r, h1, h2⟩).1
  have htoFunS_a : ∀ e, toFunS e a = v₀ := fun e => by simp [toFunS]
  have htoFunS_b : ∀ e, toFunS e b = v₁ := fun e => by simp [toFunS, hab.symm]
  have htoFunS_mem : ∀ e, toFunS e ∈ S := by
    intro e
    simp only [S, mem_filter, mem_univ, true_and]
    refine ⟨htoFunS_a e, htoFunS_b e, ?_⟩
    intro r₁ r₂ hEq
    by_cases ha1 : r₁ = a
    · by_cases ha2 : r₂ = a
      · exact ha1.trans ha2.symm
      · by_cases hb2 : r₂ = b
        · rw [ha1, hb2, htoFunS_a, htoFunS_b] at hEq
          exact absurd hEq hv
        · rw [ha1, htoFunS_a] at hEq
          simp only [toFunS, ha2, hb2, ↓reduceDIte] at hEq
          exact absurd hEq.symm (e ⟨r₂, ha2, hb2⟩).2.1
    · by_cases hb1 : r₁ = b
      · by_cases ha2 : r₂ = a
        · rw [hb1, ha2, htoFunS_b, htoFunS_a] at hEq
          exact absurd hEq.symm hv
        · by_cases hb2 : r₂ = b
          · exact hb1.trans hb2.symm
          · rw [hb1, htoFunS_b] at hEq
            simp only [toFunS, ha2, hb2, ↓reduceDIte] at hEq
            exact absurd hEq.symm (e ⟨r₂, ha2, hb2⟩).2.2
      · by_cases ha2 : r₂ = a
        · rw [ha2, htoFunS_a] at hEq
          simp only [toFunS, ha1, hb1, ↓reduceDIte] at hEq
          exact absurd hEq (e ⟨r₁, ha1, hb1⟩).2.1
        · by_cases hb2 : r₂ = b
          · rw [hb2, htoFunS_b] at hEq
            simp only [toFunS, ha1, hb1, ↓reduceDIte] at hEq
            exact absurd hEq (e ⟨r₁, ha1, hb1⟩).2.2
          · simp only [toFunS, ha1, hb1, ha2, hb2, ↓reduceDIte] at hEq
            exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
  have htoFunS_inj : Function.Injective toFunS := by
    intro e₁ e₂ hEq
    ext ⟨r, ha, hb⟩
    have hr := congrFun hEq r
    simpa [toFunS, ha, hb] using hr
  have hS_eq : S = univ.image toFunS := by
    ext x
    constructor
    · intro hx
      simp only [S, mem_filter, mem_univ, true_and] at hx
      rcases hx with ⟨hxa, hxb, hxinj⟩
      let g : DomRest → CodRest := fun r =>
        ⟨x r.1,
         fun h => r.2.1 (hxinj (h.trans hxa.symm)),
         fun h => r.2.2 (hxinj (h.trans hxb.symm))⟩
      have hginj : Function.Injective g := fun r₁ r₂ h =>
        Subtype.ext (hxinj (congrArg Subtype.val h))
      let e : DomRest ≃ CodRest := Equiv.ofBijective g
        ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcardDom.trans hcardCod.symm⟩)
      refine mem_image.mpr ⟨e, mem_univ e, ?_⟩
      ext r
      by_cases ha : r = a
      · subst ha; simp [toFunS, hxa]
      · by_cases hb : r = b
        · subst hb; simp [toFunS, ha, hxb]
        · simp [toFunS, ha, hb, e, g]
    · intro hx
      rcases mem_image.mp hx with ⟨e, _, rfl⟩
      exact htoFunS_mem e
  have hcardS : S.card = (w - 1).factorial := by
    rw [hS_eq, Finset.card_image_of_injective _ htoFunS_inj, Finset.card_univ]
    have heq : Fintype.card (DomRest ≃ CodRest) = Fintype.card (Equiv.Perm (Fin (w - 1))) :=
      Fintype.card_congr (Equiv.equivCongr
        (Fintype.equivFinOfCardEq hcardDom) (Fintype.equivFinOfCardEq hcardCod))
    rw [heq, Fintype.card_perm, Fintype.card_fin]
  rw [hcardS]
  have hfac : (w + 1).factorial = ((w + 1) * w) * (w - 1).factorial := by
    have hw1 : w = (w - 1) + 1 := (Nat.sub_add_cancel hw).symm
    calc
      (w + 1).factorial = (w + 1) * w.factorial := Nat.factorial_succ w
      _ = (w + 1) * (w * (w - 1).factorial) := by
        conv_lhs => rw [hw1]
        rw [Nat.factorial_succ]
        rw [← hw1]
      _ = ((w + 1) * w) * (w - 1).factorial := by ring
  rw [hfac, Nat.cast_mul]
  have hneTop : (((w + 1) * w : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hneZero : (((w + 1) * w : ℕ) : ENNReal) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero w) (by omega))
  rw [ENNReal.mul_inv (Or.inl hneZero) (Or.inl hneTop), mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (ENNReal.natCast_ne_top _), mul_one]

/-- Single-position outcome of the randomized Figure 1 protocol: a Boolean indicating whether the
position was chosen correlated (`true` with probability `p`, `false` with probability `1 - p`),
paired with the parties' measurements and the commander's check particle. -/
noncomputable def fig1RandomPosPMF {n w : ℕ} (hnw : n ≤ w) (c : Fin n)
    (p : NNReal) (hp : p ≤ 1) :
    PMF (Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1))) :=
  (coinPMF p hp).bind fun b =>
    (if b then randomCorrelatedPosPMF hnw else uncorrelatedPosPMF c).map fun res => (b, res)

/-- Full length-`len` i.i.d. distribution of Figure 1 with correlation probability `p` per
position (`fig:list_distribution`, `main.tex:202-242`). Each sample records `(Q, S, cmdCheck)`. -/
noncomputable def fig1RandomPMF {n w len : ℕ} (hnw : n ≤ w) (c : Fin n)
    (p : NNReal) (hp : p ≤ 1) :
    PMF (Fin len → Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1))) :=
  pmfPi fun _ : Fin len => fig1RandomPosPMF hnw c p hp

/-- Pointwise evaluation of `fig1RandomPMF` as an i.i.d. product over coordinates. -/
theorem fig1RandomPMF_apply {n w len : ℕ} (hnw : n ≤ w) (c : Fin n)
    (p : NNReal) (hp : p ≤ 1)
    (ω : Fin len → Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1))) :
    fig1RandomPMF hnw c p hp ω = ∏ t : Fin len, fig1RandomPosPMF hnw c p hp (ω t) := by
  simp [fig1RandomPMF]

/-- Extract the correlated set `Q` from a sample of `fig1RandomPMF`. -/
@[expose]
def sampleQ {n w len : ℕ}
    (ω : Fin len → Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1))) : Finset (Fin len) :=
  univ.filter (fun t => (ω t).1 = true)

/-- Membership characterization for `sampleQ`. -/
theorem mem_sampleQ_iff {n w len : ℕ}
    (ω : Fin len → Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1))) (t : Fin len) :
    t ∈ sampleQ ω ↔ (ω t).1 = true := by
  simp [sampleQ]

/-- Extract the parties' lists `S` from a sample of `fig1RandomPMF`. -/
@[expose]
def sampleLists {n w len : ℕ}
    (ω : Fin len → Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1))) :
    Fin n → Fin len → ZMod (w + 1) :=
  fun i t => (ω t).2.1 i

/-- Entry evaluation of `sampleLists`. -/
theorem sampleLists_eval {n w len : ℕ}
    (ω : Fin len → Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1))) (i : Fin n) (t : Fin len) :
    sampleLists ω i t = (ω t).2.1 i :=
  rfl

/-- Extract the commander's check list from a sample of `fig1RandomPMF`. -/
@[expose]
def sampleCmdCheck {n w len : ℕ}
    (ω : Fin len → Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1))) :
    Fin len → ZMod (w + 1) :=
  fun t => (ω t).2.2

/-- Every outcome in the support of `fig1RandomPMF` is `$Q$-correlated` and lets the commander
recover `Q` exactly (`fig:list_distribution`). -/
theorem fig1RandomPMF_support_sound {n w len : ℕ} (hnw : n ≤ w) (c : Fin n)
    (p : NNReal) (hp : p ≤ 1)
    {ω : Fin len → Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1))}
    (hω : ω ∈ (fig1RandomPMF hnw c p hp).support) :
    IsQCorrelated (sampleLists ω) (sampleQ ω) ∧
    univ.filter (fun t : Fin len => sampleLists ω c t ≠ sampleCmdCheck ω t) = sampleQ ω := by
  rw [fig1RandomPMF, mem_support_pmfPi_iff] at hω
  have hpos : ∀ t : Fin len,
      ((ω t).1 = true → Function.Injective (ω t).2.1 ∧ (ω t).2.1 c ≠ (ω t).2.2) ∧
      ((ω t).1 = false → (ω t).2.2 = (ω t).2.1 c) := by
    intro t
    have ht := hω t
    rw [fig1RandomPosPMF, PMF.mem_support_bind_iff] at ht
    rcases ht with ⟨b, _, hmap⟩
    rw [PMF.support_map] at hmap
    rcases hmap with ⟨res, hres, hEq⟩
    have hb : (ω t).1 = b := (Prod.mk.inj hEq).1.symm
    have hr : (ω t).2 = res := (Prod.mk.inj hEq).2.symm
    rw [hb, hr]
    cases b
    · refine ⟨fun h => by simp at h, fun _ => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      exact uncorrelatedPosPMF_support c hres
    · refine ⟨fun _ => ?_, fun h => by simp at h⟩
      simp only [↓reduceIte] at hres
      rw [randomCorrelatedPosPMF, PMF.support_map] at hres
      rcases hres with ⟨x, hx, hxEq⟩
      rw [PMF.mem_support_iff, randomPsi3PMF_apply] at hx
      have hxinj : Function.Injective x := by
        by_contra hni
        simp [hni] at hx
      have h1 : res.1 = fun i => x (partyParticle hnw i) := (Prod.mk.inj hxEq).1.symm
      have h2 : res.2 = x (cmdCheckParticle hnw) := (Prod.mk.inj hxEq).2.symm
      rw [h1, h2]
      refine ⟨fun i j hij => ?_, fun hcc => ?_⟩
      · exact Fin.ext (by simpa [partyParticle] using congrArg Fin.val (hxinj hij))
      · have hval : c.val = n := by
          simpa [partyParticle, cmdCheckParticle] using congrArg Fin.val (hxinj hcc)
        omega
  constructor
  · intro i j hij t ht
    have htrue : (ω t).1 = true := (mem_filter.mp ht).2
    exact fun heq => hij ((hpos t).1 htrue |>.1 heq)
  · ext t
    unfold sampleQ
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, sampleLists, sampleCmdCheck]
    cases hb : (ω t).1
    · have heq := (hpos t).2 hb
      exact iff_of_false (not_not.mpr heq.symm) Bool.false_ne_true
    · have hne := ((hpos t).1 hb).2
      exact iff_of_true hne rfl

/-- Exact single-position probability that a position is correlated and two distinct parties
`a ≠ b` receive distinct values `v₀ ≠ v₁`. -/
theorem fig1RandomPosPMF_corr_pair_prob {n w : ℕ} (hnw : n ≤ w) (c : Fin n)
    (p : NNReal) (hp : p ≤ 1) {a b : Fin n} (hab : a ≠ b)
    {v₀ v₁ : ZMod (w + 1)} (hv : v₀ ≠ v₁) :
    ∑ res : Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)),
      (if res.1 = true ∧ res.2.1 a = v₀ ∧ res.2.1 b = v₁
        then fig1RandomPosPMF hnw c p hp res else 0) =
      (p : ENNReal) * (((w + 1) * w : ℕ) : ENNReal)⁻¹ := by
  classical
  have hpart_ne : partyParticle hnw a ≠ partyParticle hnw b := fun h =>
    hab (Fin.ext (by simpa [partyParticle] using congrArg Fin.val h))
  have hstep : ∀ res : Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)),
      (if res.1 = true ∧ res.2.1 a = v₀ ∧ res.2.1 b = v₁
        then fig1RandomPosPMF hnw c p hp res else 0) =
      if res.1 = true ∧ res.2.1 a = v₀ ∧ res.2.1 b = v₁ then
        (p : ENNReal) * randomCorrelatedPosPMF hnw res.2
      else 0 := by
    intro ⟨b₀, col, chk⟩
    split_ifs with h
    · rcases h with ⟨rfl, _, _⟩
      simp [fig1RandomPosPMF, PMF.bind_apply, PMF.map_apply, coinPMF_apply]
    · rfl
  simp_rw [hstep]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero, true_and]
  rw [show (∑ x : (Fin n → ZMod (w + 1)) × ZMod (w + 1),
      if x.1 a = v₀ ∧ x.1 b = v₁ then (p : ENNReal) * randomCorrelatedPosPMF hnw x else 0) =
      (p : ENNReal) * ∑ x : (Fin n → ZMod (w + 1)) × ZMod (w + 1),
        if x.1 a = v₀ ∧ x.1 b = v₁ then randomCorrelatedPosPMF hnw x else 0 by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp]
  congr 1
  unfold randomCorrelatedPosPMF
  simp_rw [PMF.map_apply, tsum_fintype]
  have hswap : ∑ y : (Fin n → ZMod (w + 1)) × ZMod (w + 1),
      (if y.1 a = v₀ ∧ y.1 b = v₁ then
        ∑ x : Fin (w + 1) → ZMod (w + 1),
          if y = extractParticles hnw x then randomPsi3PMF w x else 0
      else 0) =
      ∑ x : Fin (w + 1) → ZMod (w + 1),
        if x (partyParticle hnw a) = v₀ ∧ x (partyParticle hnw b) = v₁ then
          randomPsi3PMF w x
        else 0 := by
    calc
      ∑ y : (Fin n → ZMod (w + 1)) × ZMod (w + 1),
          (if y.1 a = v₀ ∧ y.1 b = v₁ then
            ∑ x : Fin (w + 1) → ZMod (w + 1),
              if y = extractParticles hnw x then randomPsi3PMF w x else 0
          else 0)
        = ∑ y : (Fin n → ZMod (w + 1)) × ZMod (w + 1),
            ∑ x : Fin (w + 1) → ZMod (w + 1),
              if y = extractParticles hnw x ∧ y.1 a = v₀ ∧ y.1 b = v₁ then
                randomPsi3PMF w x
              else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : y.1 a = v₀ ∧ y.1 b = v₁
          · simp [hy]
          · simp [hy]
      _ = ∑ x : Fin (w + 1) → ZMod (w + 1),
            ∑ y : (Fin n → ZMod (w + 1)) × ZMod (w + 1),
              if y = extractParticles hnw x ∧ y.1 a = v₀ ∧ y.1 b = v₁ then
                randomPsi3PMF w x
              else 0 := Finset.sum_comm
      _ = ∑ x : Fin (w + 1) → ZMod (w + 1),
            if x (partyParticle hnw a) = v₀ ∧ x (partyParticle hnw b) = v₁ then
              randomPsi3PMF w x
            else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (extractParticles hnw x)]
          · simp [extractParticles]
          · intro y _ hne
            simp [hne]
          · intro h
            exact absurd (mem_univ _) h
  have hcongr : (∑ x : (Fin n → ZMod (w + 1)) × ZMod (w + 1),
      if x.1 a = v₀ ∧ x.1 b = v₁ then
        ∑ a_1 : Fin (w + 1) → ZMod (w + 1),
          @ite ENNReal (x = extractParticles hnw a_1) (Classical.propDecidable _)
            (randomPsi3PMF w a_1) 0
      else 0) =
      ∑ y : (Fin n → ZMod (w + 1)) × ZMod (w + 1),
        if y.1 a = v₀ ∧ y.1 b = v₁ then
          ∑ x : Fin (w + 1) → ZMod (w + 1),
            if y = extractParticles hnw x then randomPsi3PMF w x else 0
        else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> rfl
    · rfl
  exact hcongr.trans (hswap.trans (randomPsi3PMF_two_particle_prob hpart_ne hv))

/-- Single-position probability of observing `obs_k` on parties `j ≠ i` while party `i` takes
value `v` (via the non-correlated branch). -/
private theorem singlePos_uncorr_lower {n w : ℕ} (hnw : n ≤ w) (c : Fin n)
    (p : NNReal) (hp : p ≤ 1) (i : Fin n)
    (obs : {j : Fin n // j ≠ i} → ZMod (w + 1)) (v : ZMod (w + 1)) :
    ((1 - p : NNReal) : ENNReal) * ((w + 1 : ENNReal) ^ n)⁻¹ ≤
      ∑ res : Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)),
        if (∀ j : {j : Fin n // j ≠ i}, res.2.1 j.1 = obs j) ∧ res.2.1 i = v
          then fig1RandomPosPMF hnw c p hp res else 0 := by
  classical
  let fullCol : Fin n → ZMod (w + 1) := fun j => if h : j = i then v else obs ⟨j, h⟩
  let witness : Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)) :=
    (false, (fullCol, fullCol c))
  calc
    ((1 - p : NNReal) : ENNReal) * ((w + 1 : ENNReal) ^ n)⁻¹
      = fig1RandomPosPMF hnw c p hp witness := by
        simp [witness, fig1RandomPosPMF, PMF.bind_apply, PMF.map_apply, coinPMF_apply,
          uncorrelatedPosPMF_apply]
    _ = (if (∀ j : {j : Fin n // j ≠ i}, witness.2.1 j.1 = obs j) ∧ witness.2.1 i = v
          then fig1RandomPosPMF hnw c p hp witness else 0) := by
        have hcond : (∀ j : {j : Fin n // j ≠ i}, witness.2.1 j.1 = obs j) ∧ witness.2.1 i = v :=
          ⟨fun j => by simp [witness, fullCol, j.2], by simp [witness, fullCol]⟩
        simp [hcond]
    _ ≤ ∑ res : Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)),
          if (∀ j : {j : Fin n // j ≠ i}, res.2.1 j.1 = obs j) ∧ res.2.1 i = v
            then fig1RandomPosPMF hnw c p hp res else 0 :=
        Finset.single_le_sum
          (f := fun res : Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)) =>
            if (∀ j : {j : Fin n // j ≠ i}, res.2.1 j.1 = obs j) ∧ res.2.1 i = v
              then fig1RandomPosPMF hnw c p hp res else 0)
          (fun _ _ => zero_le) (mem_univ witness)

/-- Single-position probability of observing `obs_k` on all `j ≠ i` is strictly positive whenever
`p < 1`. -/
private theorem singlePos_obs_pos {n w : ℕ} (hnw : n ≤ w) (c : Fin n)
    (p : NNReal) (hp : p < 1) (i : Fin n)
    (obs : {j : Fin n // j ≠ i} → ZMod (w + 1)) :
    0 < ∑ res : Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)),
      if ∀ j : {j : Fin n // j ≠ i}, res.2.1 j.1 = obs j
        then fig1RandomPosPMF hnw c p hp.le res else 0 := by
  have h1 := singlePos_uncorr_lower hnw c p hp.le i obs 0
  have hpos : (0 : ENNReal) < ((1 - p : NNReal) : ENNReal) * ((w + 1 : ENNReal) ^ n)⁻¹ := by
    have hsub : (0 : NNReal) < 1 - p := tsub_pos_of_lt hp
    have hpow : ((w + 1 : ENNReal) ^ n) ≠ ⊤ :=
      ENNReal.pow_ne_top (by simp)
    exact ENNReal.mul_pos (ENNReal.coe_pos.mpr hsub).ne' (ENNReal.inv_ne_zero.mpr hpow)
  refine lt_of_lt_of_le hpos (h1.trans ?_)
  refine Finset.sum_le_sum fun res _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.1 h2
  · exact zero_le
  · exact le_rfl

/-- **Probabilistic Property 2 (`property2`, `main.tex:151-161`)**:
under the Figure 1 quantum distribution (`fig1RandomPMF`) with `0 < p < 1` and `n ≤ w`, for any
hidden party `i`, any observed lists `obs` of all other parties `j ≠ i`, any value `v`, any
candidate list collection `ℒ`, and any nonempty position set `R`:
1. the observation `obs` occurs with strictly positive probability `P(obs) > 0`;
2. the joint probability `P(obs ∧ IsConsistent v (insert (S_i)^R ℒ))` satisfies the exponential
   conditional upper bound
   `P(obs ∧ consistent) ≤ (1 - (1 - p) / (w + 1)^n)^|R| · P(obs) < P(obs)`.
In particular, the conditional consistency probability is strictly less than `1` and decays
exponentially to `0` as `|R|` grows. -/
theorem property2_probabilistic_bound {n w len : ℕ} (hnw : n ≤ w) (c : Fin n)
    (p : NNReal) (hp : p < 1) (i : Fin n)
    (obs : {j : Fin n // j ≠ i} → Fin len → ZMod (w + 1))
    (v : ZMod (w + 1)) (ℒ : Finset (List (ZMod (w + 1))))
    {R : Finset (Fin len)} (hR : R.Nonempty) :
    let μ := fig1RandomPMF (len := len) hnw c p hp.le
    let obsProb : ENNReal :=
      ∑ ω, if (∀ j : {j : Fin n // j ≠ i}, sampleLists ω j.1 = obs j) then μ ω else 0
    let jointConsistentProb : ENNReal :=
      ∑ ω, if (∀ j : {j : Fin n // j ≠ i}, sampleLists ω j.1 = obs j) ∧
          IsConsistent v (insert (restrictList (sampleLists ω i) R) ℒ)
        then μ ω else 0
    let δ : ℝ := ((1 - p : NNReal) : ℝ) / ((w + 1 : ℝ) ^ n)
    0 < obsProb ∧
    0 < δ ∧ δ ≤ 1 ∧
    jointConsistentProb ≤ ENNReal.ofReal ((1 - δ) ^ R.card) * obsProb ∧
    jointConsistentProb < obsProb := by
  classical
  intro μ obsProb jointConsistentProb δ
  let posObsProb (t : Fin len) : ENNReal :=
    ∑ res : Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)),
      if ∀ j : {j : Fin n // j ≠ i}, res.2.1 j.1 = obs j t
        then fig1RandomPosPMF hnw c p hp.le res else 0
  let posAvoidProb (t : Fin len) : ENNReal :=
    ∑ res : Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)),
      if (∀ j : {j : Fin n // j ≠ i}, res.2.1 j.1 = obs j t) ∧
          (t ∈ R → res.2.1 i ≠ v)
        then fig1RandomPosPMF hnw c p hp.le res else 0
  have hobs_prod : obsProb = ∏ t : Fin len, posObsProb t := by
    change ∑ ω, (if (∀ j : {j : Fin n // j ≠ i}, sampleLists ω j.1 = obs j) then
      ∏ t : Fin len, fig1RandomPosPMF hnw c p hp.le (ω t) else 0) = _
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hiff : (∀ j : {j : Fin n // j ≠ i}, sampleLists ω j.1 = obs j) ↔
        ∀ t : Fin len, ∀ j : {j : Fin n // j ≠ i}, (ω t).2.1 j.1 = obs j t := by
      constructor
      · intro h t j; exact congrFun (h j) t
      · intro h j; ext t; exact h t j
    by_cases h : ∀ t : Fin len, ∀ j : {j : Fin n // j ≠ i}, (ω t).2.1 j.1 = obs j t
    · rw [ite_eq_left_iff.mpr (fun h' => absurd (hiff.mpr h) h')]
      refine Finset.prod_congr rfl fun t _ =>
        (ite_eq_left_iff.mpr (fun h' => absurd (h t) h')).symm
    · rw [ite_eq_right_iff.mpr (fun h' => absurd (hiff.mp h') h)]
      push Not at h
      rcases h with ⟨t₀, ht₀⟩
      symm
      refine Finset.prod_eq_zero (mem_univ t₀) ?_
      exact ite_eq_right_iff.mpr fun h' => by
        rcases ht₀ with ⟨j, hj⟩
        exact absurd (h' j) hj
  have havoid_prod :
      (∑ ω, if (∀ j : {j : Fin n // j ≠ i}, sampleLists ω j.1 = obs j) ∧
          (∀ t ∈ R, sampleLists ω i t ≠ v)
        then μ ω else 0) = ∏ t : Fin len, posAvoidProb t := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hiff : ((∀ j : {j : Fin n // j ≠ i}, sampleLists ω j.1 = obs j) ∧
          (∀ t ∈ R, sampleLists ω i t ≠ v)) ↔
        ∀ t : Fin len, (∀ j : {j : Fin n // j ≠ i}, (ω t).2.1 j.1 = obs j t) ∧
          (t ∈ R → (ω t).2.1 i ≠ v) := by
      constructor
      · rintro ⟨h1, h2⟩ t
        exact ⟨fun j => congrFun (h1 j) t, fun ht => h2 t ht⟩
      · intro h
        exact ⟨fun j => funext fun t => (h t).1 j, fun t ht => (h t).2 ht⟩
    by_cases h : ∀ t : Fin len,
        (∀ j : {j : Fin n // j ≠ i}, (ω t).2.1 j.1 = obs j t) ∧ (t ∈ R → (ω t).2.1 i ≠ v)
    · rw [ite_eq_left_iff.mpr (fun h' => absurd (hiff.mpr h) h')]
      change ∏ t : Fin len, fig1RandomPosPMF hnw c p hp.le (ω t) = _
      refine Finset.prod_congr rfl fun t _ =>
        (ite_eq_left_iff.mpr (fun h' => absurd (h t) h')).symm
    · rw [ite_eq_right_iff.mpr (fun h' => absurd (hiff.mp h') h)]
      push Not at h
      rcases h with ⟨t₀, ht₀⟩
      symm
      refine Finset.prod_eq_zero (mem_univ t₀) ?_
      exact ite_eq_right_iff.mpr fun h' => by
        rcases ht₀ h'.1 with ⟨htR, heqv⟩
        exact absurd heqv (h'.2 htR)
  have hjoint_le_avoid : jointConsistentProb ≤ ∏ t : Fin len, posAvoidProb t := by
    rw [← havoid_prod]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      refine ⟨h1.1, fun t ht hv => ?_⟩
      exact not_isConsistent_of_mem (mem_insert_self _ _)
        (mem_restrictList_iff.mpr ⟨t, ht, hv⟩) h1.2
    · exact zero_le
    · exact le_rfl
  have hposObs_pos : ∀ t : Fin len, 0 < posObsProb t := fun t =>
    singlePos_obs_pos hnw c p hp i (fun j => obs j t)
  have hposObs_le_one : ∀ t : Fin len, posObsProb t ≤ 1 := fun t => by
    calc
      posObsProb t ≤ ∑ res, fig1RandomPosPMF hnw c p hp.le res :=
        Finset.sum_le_sum fun res _ => by split_ifs <;> simp
      _ = 1 := by simpa [tsum_fintype] using (fig1RandomPosPMF hnw c p hp.le).tsum_coe
  have hobs_pos : 0 < obsProb := by
    rw [hobs_prod]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun t _ => (hposObs_pos t).ne')
  have hobs_le_one : obsProb ≤ 1 := by
    rw [hobs_prod]
    exact Finset.prod_le_one fun t _ => hposObs_le_one t
  have hobs_ne_top : obsProb ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hobs_le_one
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have h1p : (0 : ℝ) < ((1 - p : NNReal) : ℝ) := NNReal.coe_pos.mpr (tsub_pos_of_lt hp)
    positivity
  have hδ_le_one : δ ≤ 1 := by
    dsimp [δ]
    have h1p : ((1 - p : NNReal) : ℝ) ≤ 1 := by
      have : (1 - p : NNReal) ≤ 1 := tsub_le_self
      exact_mod_cast this
    have hpow : (1 : ℝ) ≤ (w + 1 : ℝ) ^ n := one_le_pow₀ (by linarith : (1 : ℝ) ≤ (w + 1 : ℝ))
    exact (div_le_one (by positivity)).mpr (h1p.trans hpow)
  have hcoord : ∀ t : Fin len,
      posAvoidProb t ≤ (if t ∈ R then ENNReal.ofReal (1 - δ) else 1) * posObsProb t := by
    intro t
    by_cases ht : t ∈ R
    · rw [ite_eq_left_iff.mpr (fun h => absurd ht h)]
      let posHitProb : ENNReal :=
        ∑ res : Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)),
          if (∀ j : {j : Fin n // j ≠ i}, res.2.1 j.1 = obs j t) ∧ res.2.1 i = v
            then fig1RandomPosPMF hnw c p hp.le res else 0
      have hsplit : posAvoidProb t + posHitProb = posObsProb t := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun res _ => ?_
        by_cases h1 : ∀ j : {j : Fin n // j ≠ i}, res.2.1 j.1 = obs j t
        · by_cases h2 : res.2.1 i = v
          · rw [ite_eq_right_iff.mpr (fun h => absurd h2 (h.2 ht)),
              ite_eq_left_iff.mpr (fun h => absurd ⟨h1, h2⟩ h),
              ite_eq_left_iff.mpr (fun h => absurd h1 h), zero_add]
          · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨h1, fun _ => h2⟩ h),
              ite_eq_right_iff.mpr (fun h => absurd h.2 h2),
              ite_eq_left_iff.mpr (fun h => absurd h1 h), add_zero]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 h1),
            ite_eq_right_iff.mpr (fun h => absurd h.1 h1),
            ite_eq_right_iff.mpr (fun h => absurd h h1), add_zero]
      have hhit_ge : ENNReal.ofReal δ ≤ posHitProb := by
        have hlow := singlePos_uncorr_lower hnw c p hp.le i (fun j => obs j t) v
        have hδeq : ENNReal.ofReal δ =
            ((1 - p : NNReal) : ENNReal) * ((w + 1 : ENNReal) ^ n)⁻¹ := by
          dsimp [δ]
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_inv_of_pos (by positivity)]
          congr 2
          rw [ENNReal.ofReal_pow (by positivity), ← Nat.cast_add_one, ENNReal.ofReal_natCast,
            Nat.cast_add_one]
        rw [hδeq]
        exact hlow
      have hhit_ge_mul : ENNReal.ofReal δ * posObsProb t ≤ posHitProb := by
        calc
          ENNReal.ofReal δ * posObsProb t ≤ ENNReal.ofReal δ * 1 :=
            mul_le_mul_right (hposObs_le_one t) _
          _ = ENNReal.ofReal δ := mul_one _
          _ ≤ posHitProb := hhit_ge
      have hadd_le : posAvoidProb t + ENNReal.ofReal δ * posObsProb t ≤
          ENNReal.ofReal (1 - δ) * posObsProb t + ENNReal.ofReal δ * posObsProb t := by
        calc
          posAvoidProb t + ENNReal.ofReal δ * posObsProb t
            ≤ posAvoidProb t + posHitProb := add_le_add_right hhit_ge_mul _
          _ = posObsProb t := hsplit
          _ = 1 * posObsProb t := (one_mul _).symm
          _ = ENNReal.ofReal ((1 - δ) + δ) * posObsProb t := by
            rw [sub_add_cancel, ENNReal.ofReal_one]
          _ = (ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ) * posObsProb t := by
            rw [ENNReal.ofReal_add (sub_nonneg.mpr hδ_le_one) hδ_pos.le]
          _ = ENNReal.ofReal (1 - δ) * posObsProb t + ENNReal.ofReal δ * posObsProb t :=
            add_mul _ _ _
      have hfin : ENNReal.ofReal δ * posObsProb t ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ne_top_of_le_ne_top ENNReal.one_ne_top (hposObs_le_one t))
      exact (ENNReal.add_le_add_iff_right hfin).mp hadd_le
    · rw [ite_eq_right_iff.mpr (fun h => absurd h ht), one_mul]
      refine Finset.sum_le_sum fun res _ => by simp [ht]
  have hprod_bound : ∏ t : Fin len, posAvoidProb t ≤
      ENNReal.ofReal ((1 - δ) ^ R.card) * obsProb := by
    calc
      ∏ t : Fin len, posAvoidProb t
        ≤ ∏ t : Fin len, (if t ∈ R then ENNReal.ofReal (1 - δ) else 1) * posObsProb t :=
          Finset.prod_le_prod fun t _ => hcoord t
      _ = (∏ t : Fin len, if t ∈ R then ENNReal.ofReal (1 - δ) else 1) *
            ∏ t : Fin len, posObsProb t := Finset.prod_mul_distrib
      _ = ENNReal.ofReal ((1 - δ) ^ R.card) * obsProb := by
          rw [← hobs_prod, ← Finset.prod_filter, Finset.filter_mem_eq_inter, univ_inter,
            Finset.prod_const, ← ENNReal.ofReal_pow (sub_nonneg.mpr hδ_le_one)]
  have hbound : jointConsistentProb ≤ ENNReal.ofReal ((1 - δ) ^ R.card) * obsProb :=
    hjoint_le_avoid.trans hprod_bound
  have hstrict : jointConsistentProb < obsProb := by
    have hpow_lt : (1 - δ) ^ R.card < 1 :=
      pow_lt_one₀ (sub_nonneg.mpr hδ_le_one) (by linarith) (Finset.card_pos.mpr hR).ne'
    have hlt_one : ENNReal.ofReal ((1 - δ) ^ R.card) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hpow_lt
    calc
      jointConsistentProb ≤ ENNReal.ofReal ((1 - δ) ^ R.card) * obsProb := hbound
      _ = obsProb * ENNReal.ofReal ((1 - δ) ^ R.card) := mul_comm _ _
      _ < obsProb * 1 := ENNReal.mul_lt_mul_right hobs_pos.ne' hobs_ne_top hlt_one
      _ = obsProb := mul_one _
  exact ⟨hobs_pos, hδ_pos, hδ_le_one, hbound, hstrict⟩

end ProbabilisticModel

end Papers.arxiv_2112_09437

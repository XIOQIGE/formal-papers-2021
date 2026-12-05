module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park, "An
   algebraic approach for the weak coupling of multiple Lohe tensor models", arXiv:2112.14272
   (v1), https://arxiv.org/abs/2112.14272. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14272.CharacteristicSymbol
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# General Lohe Tensor Model: Well-Posedness, Norm Conservation, and Real Invariance

This module formalizes the general rank-`m` Lohe tensor (LT) Cauchy problem `\eqref{LT}` /
`\eqref{C-1}` from Seung-Yeal Ha, Dohyun Kim, and Hansol Park, *An algebraic approach for the
weak coupling of multiple Lohe tensor models* (`arXiv:2112.14272v1`), proving Frobenius-norm
conservation, global existence and uniqueness on `ℝ`, and invariance of real tensors for real
characteristic symbols.

## Main declarations

- `Papers.arxiv_2112_14272.TensorIdx.mix`: coordinatewise Boolean selector `α_{*i_*}` combining
  two multi-indices `α₀, α₁ : TensorIdx d`.
- `Papers.arxiv_2112_14272.loheTensorCouplingTerm`,
  `Papers.arxiv_2112_14272.loheTensorRHS`: gain-minus-loss cubic interaction term and full
  vector field of the general Lohe tensor ODE `\eqref{LT}`.
- `Papers.arxiv_2112_14272.IsLoheTensorODE`,
  `Papers.arxiv_2112_14272.IsLoheTensorSol`: global Cauchy-problem solution predicates (general
  initial norms for `\eqref{C-8}`/`\eqref{B-3-1}` and unit-norm characteristic symbols).
- `Papers.arxiv_2112_14272.IsLoheTensorODE.norm_eq`,
  `Papers.arxiv_2112_14272.IsLoheTensorSol.norm_eq_one`: conservation of Frobenius norms along
  all trajectories for all `t : ℝ`.
- `Papers.arxiv_2112_14272.existsUnique_loheTensorODE`,
  `Papers.arxiv_2112_14272.existsUnique_loheTensorSol`: global existence and uniqueness on `ℝ`.
- `Papers.arxiv_2112_14272.IsLoheTensorODE.isRealTensor`,
  `Papers.arxiv_2112_14272.IsLoheTensorSol.isRealTensor`: real-subspace invariance for real
  frequency tensors and real initial configurations.

## Source correspondence

- `main.tex`:
  - Section 1, Eq. `\eqref{LT}` (lines 131–146) and Section 3.1, Eq. `\eqref{C-1}` (lines
    378–389): `loheTensorRHS`, `IsLoheTensorODE`, `IsLoheTensorSol`,
    `IsLoheTensorODE.norm_eq`, `IsLoheTensorSol.norm_eq_one`, `existsUnique_loheTensorSol`.
  - Section 6.0, Remark 3.1 (`\label{R3.1}`, lines 1976–1978):
    `IsLoheTensorODE.isRealTensor`, `IsLoheTensorSol.isRealTensor`.

## Source discrepancy notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix NNReal

noncomputable section

namespace Papers.arxiv_2112_14272

/-! ### 1. Boolean Multi-Index Selector (`TensorIdx.mix`) -/

namespace TensorIdx

/-- Coordinatewise Boolean selection `α_{*i_*}` between two multi-indices `α₀, α₁ : TensorIdx d`:
at position `r`, selects entry `r` of `α₀` when `i r = false` (`0`) and entry `r` of `α₁` when
`i r = true` (`1`). -/
def mix : {d : List ℕ} → (Fin d.length → Bool) → TensorIdx d → TensorIdx d → TensorIdx d
  | [], _, _, _ => default
  | _ :: _, i, α₀, α₁ =>
    let p₀ := consEquiv _ _ α₀
    let p₁ := consEquiv _ _ α₁
    (consEquiv _ _).symm
      (if i 0 then p₁.1 else p₀.1, mix (fun r ↦ i r.succ) p₀.2 p₁.2)

theorem mix_nil (i : Fin ([] : List ℕ).length → Bool) (α₀ α₁ : TensorIdx []) :
    mix i α₀ α₁ = default := rfl

@[simp]
theorem mix_cons_fst {n : ℕ} {d : List ℕ} (i : Fin (n :: d).length → Bool)
    (α₀ α₁ : TensorIdx (n :: d)) :
    (consEquiv n d (mix i α₀ α₁)).1 =
      if i 0 then (consEquiv n d α₁).1 else (consEquiv n d α₀).1 := by
  simp [mix]

@[simp]
theorem mix_cons_snd {n : ℕ} {d : List ℕ} (i : Fin (n :: d).length → Bool)
    (α₀ α₁ : TensorIdx (n :: d)) :
    (consEquiv n d (mix i α₀ α₁)).2 =
      mix (fun r ↦ i r.succ) (consEquiv n d α₀).2 (consEquiv n d α₁).2 := by
  simp [mix]

private lemma getElem_cons_pos {n : ℕ} {d : List ℕ} (α : TensorIdx (n :: d))
    (k : ℕ) (hk : k + 1 < (n :: d).length) :
    α.1[k + 1]'(by simpa [α.length_val] using hk) =
      (consEquiv n d α).2.1[k]'(by
        have h' : k < d.length := by simpa using hk
        simpa [(consEquiv n d α).2.length_val] using h') := by
  rcases α with ⟨_ | ⟨a, l⟩, h⟩
  · exact absurd h (by simp)
  · rfl

private lemma getElem_cons_zero {n : ℕ} {d : List ℕ} (α : TensorIdx (n :: d)) :
    α.1[0]'(by simp [α.length_val]) = ((consEquiv n d α).1 : ℕ) := by
  rcases α with ⟨_ | ⟨a, l⟩, h⟩
  · exact absurd h (by simp)
  · rfl

/-- Entrywise characterization of `TensorIdx.mix` at coordinate `r : Fin d.length`. -/
theorem getElem_mix {d : List ℕ} (i : Fin d.length → Bool) (α₀ α₁ : TensorIdx d)
    (r : Fin d.length) :
    (mix i α₀ α₁).1[r.1]'(by simp [length_val]) =
      if i r then α₁.1[r.1]'(by simp [length_val])
      else α₀.1[r.1]'(by simp [length_val]) := by
  induction d with
  | nil => exact Fin.elim0 r
  | cons n d ih =>
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · simp only [Fin.val_zero, getElem_cons_zero, mix_cons_fst]
      cases hi : i 0 <;> simp
    · simp only [Fin.val_succ]
      have hL := getElem_cons_pos (mix i α₀ α₁) r'.1 (by simp)
      have h1 := getElem_cons_pos α₁ r'.1 (by simp)
      have h0 := getElem_cons_pos α₀ r'.1 (by simp)
      simp only [hL, h1, h0, mix_cons_snd]
      exact ih (fun s ↦ i s.succ) (consEquiv n d α₀).2 (consEquiv n d α₁).2 r'

/-- Extensionality for `TensorIdx d` via pointwise list entries. -/
theorem ext_getElem {d : List ℕ} {α β : TensorIdx d}
    (h : ∀ r : Fin d.length,
      α.1[r.1]'(by simp [length_val]) = β.1[r.1]'(by simp [length_val])) :
    α = β := by
  ext1
  refine List.ext_getElem (by simp [length_val]) fun k hk₁ _ ↦ ?_
  have hk : k < d.length := by simpa [length_val] using hk₁
  exact h ⟨k, hk⟩

/-- Left-projection law for `mix` under the all-`false` selector `0_*`. -/
@[simp]
theorem mix_false {d : List ℕ} (α₀ α₁ : TensorIdx d) :
    mix (fun _ ↦ false) α₀ α₁ = α₀ := by
  refine ext_getElem fun r ↦ ?_
  simp [getElem_mix]

/-- Right-projection law for `mix` under the all-`true` selector `1_*`. -/
@[simp]
theorem mix_true {d : List ℕ} (α₀ α₁ : TensorIdx d) :
    mix (fun _ ↦ true) α₀ α₁ = α₁ := by
  refine ext_getElem fun r ↦ ?_
  simp [getElem_mix]

/-- First involution identity for swapping `α₀, α₁` through `(mix i, mix (!i))`. -/
@[simp]
theorem mix_mix_left {d : List ℕ} (i : Fin d.length → Bool) (α₀ α₁ : TensorIdx d) :
    mix i (mix i α₀ α₁) (mix (fun r ↦ !(i r)) α₀ α₁) = α₀ := by
  refine ext_getElem fun r ↦ ?_
  rw [getElem_mix]
  cases h : i r <;> simp [getElem_mix, h]

/-- Second involution identity for swapping `α₀, α₁` through `(mix i, mix (!i))`. -/
@[simp]
theorem mix_mix_right {d : List ℕ} (i : Fin d.length → Bool) (α₀ α₁ : TensorIdx d) :
    mix (fun r ↦ !(i r)) (mix i α₀ α₁) (mix (fun r ↦ !(i r)) α₀ α₁) = α₁ := by
  refine ext_getElem fun r ↦ ?_
  rw [getElem_mix]
  cases h : i r <;> simp [getElem_mix, h]

/-- Reversed-argument involution recovery of `α₁`. -/
@[simp]
theorem mix_swap_left {d : List ℕ} (i : Fin d.length → Bool) (α₀ α₁ : TensorIdx d) :
    mix i (mix (fun r ↦ !(i r)) α₀ α₁) (mix i α₀ α₁) = α₁ := by
  refine ext_getElem fun r ↦ ?_
  rw [getElem_mix]
  cases h : i r <;> simp [getElem_mix, h]

/-- Reversed-argument involution recovery of `α₀`. -/
@[simp]
theorem mix_swap_right {d : List ℕ} (i : Fin d.length → Bool) (α₀ α₁ : TensorIdx d) :
    mix (fun r ↦ !(i r)) (mix (fun r ↦ !(i r)) α₀ α₁) (mix i α₀ α₁) = α₀ := by
  refine ext_getElem fun r ↦ ?_
  rw [getElem_mix]
  cases h : i r <;> simp [getElem_mix, h]

/-- The cross-pairing map `(α₀, α₁) ↦ (mix (!i) α₀ α₁, mix i α₀ α₁)` is an involution. -/
def mixSwapEquiv {d : List ℕ} (i : Fin d.length → Bool) :
    TensorIdx d × TensorIdx d ≃ TensorIdx d × TensorIdx d where
  toFun p := (mix (fun r ↦ !(i r)) p.1 p.2, mix i p.1 p.2)
  invFun p := (mix (fun r ↦ !(i r)) p.1 p.2, mix i p.1 p.2)
  left_inv p := Prod.ext (mix_swap_right i p.1 p.2) (mix_swap_left i p.1 p.2)
  right_inv p := Prod.ext (mix_swap_right i p.1 p.2) (mix_swap_left i p.1 p.2)

/-- Shape-cast compatibility for `TensorIdx.mix`. -/
theorem mix_cast {d₁ d₂ : List ℕ} (h : d₁ = d₂) (i : Fin d₁.length → Bool)
    (α₀ α₁ : TensorIdx d₁) :
    cast h (mix i α₀ α₁) =
      mix (fun r ↦ i (Fin.cast (congrArg List.length h).symm r)) (cast h α₀) (cast h α₁) := by
  subst h; rfl

/-- Concatenation compatibility of `mix` along `appendEquiv d₁ d₂`. -/
theorem mix_appendEquiv {d₁ d₂ : List ℕ} (i : Fin (d₁ ++ d₂).length → Bool)
    (α₀ α₁ : TensorIdx d₁) (β₀ β₁ : TensorIdx d₂) :
    mix i (appendEquiv d₁ d₂ (α₀, β₀)) (appendEquiv d₁ d₂ (α₁, β₁)) =
      appendEquiv d₁ d₂
        (mix (fun a ↦ i (Fin.cast List.length_append.symm (Fin.castAdd d₂.length a))) α₀ α₁,
         mix (fun b ↦ i (Fin.cast List.length_append.symm (Fin.natAdd d₁.length b))) β₀ β₁) := by
  refine ext_getElem fun r ↦ ?_
  rw [getElem_mix]
  simp only [appendEquiv_apply_val]
  by_cases hr : r.1 < d₁.length
  · have hr' : r.1 < α₀.1.length := by simpa [length_val] using hr
    have hr'' : r.1 < α₁.1.length := by simpa [length_val] using hr
    have hr_mix : r.1 < (mix (fun a ↦
        i (Fin.cast List.length_append.symm (Fin.castAdd d₂.length a))) α₀ α₁).1.length := by
      simpa [length_val] using hr
    rw [List.getElem_append_left hr', List.getElem_append_left hr'',
      List.getElem_append_left hr_mix,
      getElem_mix (α₀ := α₀) (α₁ := α₁) _ ⟨r.1, hr⟩]
    have hidx : Fin.cast List.length_append.symm (Fin.castAdd d₂.length ⟨r.1, hr⟩) = r := by
      ext; rfl
    rw [hidx]
  · have hr_ge : α₀.1.length ≤ r.1 := by simpa [length_val] using Nat.le_of_not_lt hr
    have hr_ge₁ : α₁.1.length ≤ r.1 := by simpa [length_val] using Nat.le_of_not_lt hr
    have hr_ge_mix :
        (mix (fun a ↦
          i (Fin.cast List.length_append.symm (Fin.castAdd d₂.length a))) α₀ α₁).1.length ≤
          r.1 := by
      simpa [length_val] using Nat.le_of_not_lt hr
    have hb : r.1 - d₁.length < d₂.length := by
      have hr2 : r.1 < d₁.length + d₂.length := (List.length_append (as := d₁) (bs := d₂)) ▸ r.2
      omega
    rw [List.getElem_append_right hr_ge, List.getElem_append_right hr_ge₁,
      List.getElem_append_right hr_ge_mix]
    simp only [length_val]
    rw [getElem_mix (α₀ := β₀) (α₁ := β₁) _ ⟨r.1 - d₁.length, hb⟩]
    have hidx : Fin.cast List.length_append.symm
        (Fin.natAdd d₁.length ⟨r.1 - d₁.length, hb⟩) = r := by
      ext; simp [Nat.add_sub_of_le (Nat.le_of_not_lt hr)]
    rw [hidx]

end TensorIdx

/-! ### 2. Lohe Tensor Vector Field (`loheTensorRHS`) and Cauchy Problem -/

section LoheTensorODE

/-- Cubic gain-minus-loss interaction term between tensors `T` and `S` at multi-index polarity
`i : Fin d.length → Bool`:
`[(T, S)]_{α₀} = ∑_{α₁} ([S]_{α_{*i}} [T̄]_{α₁} [T]_{α_{*(1-i)}} - [T]_{α_{*i}} [S̄]_{α₁}
[T]_{α_{*(1-i)}})`. -/
def loheTensorCouplingTerm {d : List ℕ} (i : Fin d.length → Bool)
    (T S : TensorSpace d) : TensorSpace d :=
  WithLp.toLp 2 fun α₀ ↦
    ∑ α₁ : TensorIdx d,
      (S (TensorIdx.mix i α₀ α₁) * star (T α₁) * T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) -
       T (TensorIdx.mix i α₀ α₁) * star (S α₁) * T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁))

/-- Explicit entry formula for `loheTensorCouplingTerm`. -/
theorem loheTensorCouplingTerm_def {d : List ℕ} (i : Fin d.length → Bool)
    (T S : TensorSpace d) :
    loheTensorCouplingTerm i T S = WithLp.toLp 2 fun α₀ ↦
      ∑ α₁ : TensorIdx d,
        (S (TensorIdx.mix i α₀ α₁) * star (T α₁) * T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) -
         T (TensorIdx.mix i α₀ α₁) * star (S α₁) *
           T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)) := rfl

@[simp]
theorem loheTensorCouplingTerm_apply {d : List ℕ} (i : Fin d.length → Bool)
    (T S : TensorSpace d) (α₀ : TensorIdx d) :
    loheTensorCouplingTerm i T S α₀ =
      ∑ α₁ : TensorIdx d,
        (S (TensorIdx.mix i α₀ α₁) * star (T α₁) * T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) -
         T (TensorIdx.mix i α₀ α₁) * star (S α₁) *
           T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)) := rfl

@[simp]
theorem loheTensorCouplingTerm_self {d : List ℕ} (i : Fin d.length → Bool)
    (T : TensorSpace d) :
    loheTensorCouplingTerm i T T = 0 := by
  ext α₀; simp

@[simp]
theorem loheTensorCouplingTerm_zero_left {d : List ℕ} (i : Fin d.length → Bool)
    (S : TensorSpace d) :
    loheTensorCouplingTerm i 0 S = 0 := by
  ext α₀; simp

@[simp]
theorem loheTensorCouplingTerm_zero_right {d : List ℕ} (i : Fin d.length → Bool)
    (T : TensorSpace d) :
    loheTensorCouplingTerm i T 0 = 0 := by
  ext α₀; simp

@[simp]
theorem conj_loheTensorCouplingTerm {d : List ℕ} (i : Fin d.length → Bool)
    (T S : TensorSpace d) :
    (loheTensorCouplingTerm i T S).conj = loheTensorCouplingTerm i T.conj S.conj := by
  ext α₀; simp

/-- Skew-Hermitian pairing identity `Re ⟪T, loheTensorCouplingTerm i T S⟫_ℂ = 0`. -/
theorem re_inner_loheTensorCouplingTerm_self_eq_zero {d : List ℕ} (i : Fin d.length → Bool)
    (T S : TensorSpace d) :
    (⟪T, loheTensorCouplingTerm i T S⟫_ℂ).re = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', loheTensorCouplingTerm_apply]
  let fGain : TensorIdx d × TensorIdx d → ℂ := fun p ↦
    star (T p.1) * (S (TensorIdx.mix i p.1 p.2) * star (T p.2) *
      T (TensorIdx.mix (fun r ↦ !(i r)) p.1 p.2))
  let fLoss : TensorIdx d × TensorIdx d → ℂ := fun p ↦
    star (T p.1) * (T (TensorIdx.mix i p.1 p.2) * star (S p.2) *
      T (TensorIdx.mix (fun r ↦ !(i r)) p.1 p.2))
  have hgain_sum :
      (∑ α₀ : TensorIdx d, ∑ α₁ : TensorIdx d,
        star (T α₀) * (S (TensorIdx.mix i α₀ α₁) * star (T α₁) *
          T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁))) =
        ∑ p : TensorIdx d × TensorIdx d, fGain p :=
    (Fintype.sum_prod_type fGain).symm
  have hloss_sum :
      (∑ α₀ : TensorIdx d, ∑ α₁ : TensorIdx d,
        star (T α₀) * (T (TensorIdx.mix i α₀ α₁) * star (S α₁) *
          T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁))) =
        ∑ p : TensorIdx d × TensorIdx d, fLoss p :=
    (Fintype.sum_prod_type fLoss).symm
  have hconj : (∑ p : TensorIdx d × TensorIdx d, fGain p) =
      star (∑ p : TensorIdx d × TensorIdx d, fLoss p) := by
    rw [← Fintype.sum_equiv (TensorIdx.mixSwapEquiv i) _ fGain fun _ ↦ rfl]
    simp only [Complex.star_def, map_sum, fGain, fLoss, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, TensorIdx.mixSwapEquiv, Equiv.coe_fn_mk,
      TensorIdx.mix_swap_left, TensorIdx.mix_swap_right]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hsum_eq :
      (∑ x : TensorIdx d,
        (starRingEnd ℂ) (T x) *
          ∑ x₁ : TensorIdx d,
            (S (TensorIdx.mix i x x₁) * star (T x₁) * T (TensorIdx.mix (fun r ↦ !(i r)) x x₁) -
             T (TensorIdx.mix i x x₁) * star (S x₁) *
               T (TensorIdx.mix (fun r ↦ !(i r)) x x₁))) =
        (∑ p : TensorIdx d × TensorIdx d, fGain p) -
          ∑ p : TensorIdx d × TensorIdx d, fLoss p := by
    rw [← hgain_sum, ← hloss_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α₀ _ ↦ ?_
    rw [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Finset.mul_sum]; rfl
  rw [hsum_eq, hconj, Complex.sub_re, Complex.star_def, Complex.conj_re, sub_self]

/-- Right-hand side vector field of the `N`-particle Lohe tensor model `\eqref{LT}` with coupling
tensor `K` and natural frequency tensors `A`. -/
def loheTensorRHS {N : ℕ} {d : List ℕ} (K : CouplingTensor d.length)
    (A : Fin N → NatFreqTensor d) (T : Fin N → TensorSpace d) (j : Fin N) :
    TensorSpace d :=
  (A j).apply (T j) +
    ∑ i : Fin d.length → Bool,
      ((K i / (N : ℝ) : ℝ)) • ∑ k : Fin N, loheTensorCouplingTerm i (T j) (T k)

/-- Explicit formula defining `loheTensorRHS`. -/
theorem loheTensorRHS_def {N : ℕ} {d : List ℕ} (K : CouplingTensor d.length)
    (A : Fin N → NatFreqTensor d) (T : Fin N → TensorSpace d) (j : Fin N) :
    loheTensorRHS K A T j = (A j).apply (T j) +
      ∑ i : Fin d.length → Bool,
        ((K i / (N : ℝ) : ℝ)) • ∑ k : Fin N, loheTensorCouplingTerm i (T j) (T k) := rfl

@[simp]
theorem loheTensorRHS_zero {N : ℕ} {d : List ℕ} (K : CouplingTensor d.length)
    (A : Fin N → NatFreqTensor d) :
    loheTensorRHS K A 0 = 0 := by
  ext j α
  simp only [loheTensorRHS_def, Pi.zero_apply, PiLp.zero_apply,
    NatFreqTensor.apply_zero, loheTensorCouplingTerm_self, Finset.sum_const_zero, smul_zero,
    add_zero]

@[simp]
theorem neg_loheTensorRHS {N : ℕ} {d : List ℕ} (K : CouplingTensor d.length)
    (A : Fin N → NatFreqTensor d) (T : Fin N → TensorSpace d) :
    -loheTensorRHS K A T = loheTensorRHS (-K) (-A) T := by
  ext j α
  simp only [Pi.neg_apply, loheTensorRHS_def, PiLp.neg_apply, PiLp.add_apply, neg_add,
    NatFreqTensor.apply_apply, NatFreqTensor.toMatrix_neg, Matrix.neg_apply, neg_mul,
    WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_neg_distrib,
    PiLp.smul_apply, Complex.real_smul, neg_div, Complex.ofReal_neg]

/-- The real part of `⟪T j, loheTensorRHS K A T j⟫_ℂ` vanishes identically. -/
theorem re_inner_loheTensorRHS_self_eq_zero {N : ℕ} {d : List ℕ} (K : CouplingTensor d.length)
    (A : Fin N → NatFreqTensor d) (T : Fin N → TensorSpace d) (j : Fin N) :
    (⟪T j, loheTensorRHS K A T j⟫_ℂ).re = 0 := by
  rw [loheTensorRHS_def, inner_add_right, Complex.add_re,
    (A j).re_inner_apply_self_eq_zero (T j), zero_add, inner_sum, Complex.re_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_smul_right_eq_smul, Complex.real_smul, Complex.re_ofReal_mul, inner_sum,
    Complex.re_sum]
  have hsum : ∑ k : Fin N, (⟪T j, loheTensorCouplingTerm i (T j) (T k)⟫_ℂ).re = 0 :=
    Finset.sum_eq_zero fun k _ ↦ re_inner_loheTensorCouplingTerm_self_eq_zero i (T j) (T k)
  rw [hsum, mul_zero]

/-- Global Cauchy-problem solution predicate on `ℝ` for the general (possibly unnormalized) Lohe
tensor ODE `\eqref{LT}` / `\eqref{C-1}`. -/
def IsLoheTensorODE {N : ℕ} {d : List ℕ} (K : CouplingTensor d.length)
    (A : Fin N → NatFreqTensor d) (T₀ : Fin N → TensorSpace d)
    (T : ℝ → Fin N → TensorSpace d) : Prop :=
  (∀ j, T 0 j = T₀ j) ∧ ∀ t j, HasDerivAt (fun s ↦ T s j) (loheTensorRHS K A (T t) j) t

/-- Definitional characterization of `IsLoheTensorODE`. -/
@[simp, grind =]
theorem isLoheTensorODE_iff {N : ℕ} {d : List ℕ} (K : CouplingTensor d.length)
    (A : Fin N → NatFreqTensor d) (T₀ : Fin N → TensorSpace d)
    (T : ℝ → Fin N → TensorSpace d) :
    IsLoheTensorODE K A T₀ T ↔
      (∀ j, T 0 j = T₀ j) ∧ ∀ t j, HasDerivAt (fun s ↦ T s j) (loheTensorRHS K A (T t) j) t :=
  Iff.rfl

/-- Global Cauchy-problem solution predicate on `ℝ` for the Lohe tensor model `\eqref{LT}`
associated with a normalized characteristic symbol `C : CharSymbol N`. -/
def IsLoheTensorSol {N : ℕ} (C : CharSymbol N) (T : ℝ → Fin N → TensorSpace C.size) : Prop :=
  IsLoheTensorODE C.coupling C.freq C.init T

/-- Definitional characterization of `IsLoheTensorSol`. -/
@[simp, grind =]
theorem isLoheTensorSol_iff {N : ℕ} (C : CharSymbol N) (T : ℝ → Fin N → TensorSpace C.size) :
    IsLoheTensorSol C T ↔
      (∀ j, T 0 j = C.init j) ∧
      ∀ t j, HasDerivAt (fun s ↦ T s j) (loheTensorRHS C.coupling C.freq (T t) j) t :=
  Iff.rfl

section Accessors

variable {N : ℕ} {d : List ℕ} {K : CouplingTensor d.length} {A : Fin N → NatFreqTensor d}
  {T₀ : Fin N → TensorSpace d} {T : ℝ → Fin N → TensorSpace d}

/-- Initial condition of a global LT ODE solution. -/
lemma IsLoheTensorODE.init (h : IsLoheTensorODE K A T₀ T) (j : Fin N) : T 0 j = T₀ j :=
  h.1 j

/-- Differential equation satisfied by a global LT ODE solution. -/
lemma IsLoheTensorODE.hasDerivAt (h : IsLoheTensorODE K A T₀ T) (t : ℝ) (j : Fin N) :
    HasDerivAt (fun s ↦ T s j) (loheTensorRHS K A (T t) j) t :=
  h.2 t j

/-- Initial condition of a characteristic-symbol LT solution. -/
lemma IsLoheTensorSol.init {C : CharSymbol N} {T : ℝ → Fin N → TensorSpace C.size}
    (h : IsLoheTensorSol C T) (j : Fin N) : T 0 j = C.init j :=
  h.1 j

/-- Differential equation satisfied by a characteristic-symbol LT solution. -/
lemma IsLoheTensorSol.hasDerivAt {C : CharSymbol N} {T : ℝ → Fin N → TensorSpace C.size}
    (h : IsLoheTensorSol C T) (t : ℝ) (j : Fin N) :
    HasDerivAt (fun s ↦ T s j) (loheTensorRHS C.coupling C.freq (T t) j) t :=
  h.2 t j

end Accessors

end LoheTensorODE

/-! ### 3. Frobenius-Norm Conservation -/

section NormConservation

private lemma hasDerivAt_norm_sq_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (⟪f t, f'⟫_ℂ).re) t := by
  have hinner : HasDerivAt (fun s ↦ ⟪f s, f s⟫_ℂ) (⟪f t, f'⟫_ℂ + ⟪f', f t⟫_ℂ) t :=
    (hf.inner ℂ hf)
  have hre : HasDerivAt (fun s ↦ (⟪f s, f s⟫_ℂ).re) ((⟪f t, f'⟫_ℂ + ⟪f', f t⟫_ℂ).re) t := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner
  refine (hre.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  · rw [Complex.add_re, ← inner_conj_symm (f t) f', Complex.conj_re]; ring

/-- Conservation of the Frobenius norm `‖T t j‖ = ‖T₀ j‖` along any solution of `\eqref{LT}`. -/
theorem IsLoheTensorODE.norm_eq {N : ℕ} {d : List ℕ} {K : CouplingTensor d.length}
    {A : Fin N → NatFreqTensor d} {T₀ : Fin N → TensorSpace d} {T : ℝ → Fin N → TensorSpace d}
    (hsol : IsLoheTensorODE K A T₀ T) (t : ℝ) (j : Fin N) :
    ‖T t j‖ = ‖T₀ j‖ := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ ‖T r j‖ ^ 2) 0 s := fun s ↦ by
    have hd := hasDerivAt_norm_sq_complex (hsol.hasDerivAt s j)
    rwa [re_inner_loheTensorRHS_self_eq_zero, mul_zero] at hd
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  rw [hsol.init j] at hconst
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hconst

/-- Unit Frobenius-norm invariance `‖T t j‖ = 1` for every characteristic-symbol LT solution. -/
theorem IsLoheTensorSol.norm_eq_one {N : ℕ} {C : CharSymbol N}
    {T : ℝ → Fin N → TensorSpace C.size} (hsol : IsLoheTensorSol C T) (t : ℝ) (j : Fin N) :
    ‖T t j‖ = 1 := by
  rw [IsLoheTensorODE.norm_eq hsol t j, C.init_norm j]

end NormConservation

/-! ### 4. Global Existence, Uniqueness, and Real Invariance -/

section WellPosedness

private lemma norm_couplingTerm_sub_le {d : List ℕ} {R : ℝ} {T T' S S' : TensorSpace d}
    (hT : ‖T‖ ≤ R) (hT' : ‖T'‖ ≤ R) (hS : ‖S‖ ≤ R) (hS' : ‖S'‖ ≤ R)
    {δ : ℝ} (hdT : ‖T - T'‖ ≤ δ) (hdS : ‖S - S'‖ ≤ δ) :
    ∀ i : Fin d.length → Bool,
      ‖loheTensorCouplingTerm i T S - loheTensorCouplingTerm i T' S'‖ ≤
        6 * (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 2 * δ := by
  intro i
  have hR0 : 0 ≤ R := (norm_nonneg T).trans hT
  have hδ0 : 0 ≤ δ := (norm_nonneg (T - T')).trans hdT
  have hcoord : ∀ (X : TensorSpace d) (α : TensorIdx d), ‖X α‖ ≤ ‖X‖ :=
    fun X α ↦ PiLp.norm_apply_le X α
  have hterm_le : ∀ α₀ α₁ : TensorIdx d,
      ‖S (TensorIdx.mix i α₀ α₁) * star (T α₁) * T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) -
        S' (TensorIdx.mix i α₀ α₁) * star (T' α₁) *
          T' (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)‖ ≤ 3 * R ^ 2 * δ := by
    intro α₀ α₁
    set a := TensorIdx.mix i α₀ α₁
    set b := TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁
    have hsplit :
        S a * star (T α₁) * T b - S' a * star (T' α₁) * T' b =
          (S a - S' a) * star (T α₁) * T b +
            S' a * (star (T α₁) - star (T' α₁)) * T b +
            S' a * star (T' α₁) * (T b - T' b) := by ring
    rw [hsplit]
    have hs1 : ‖S a - S' a‖ ≤ δ := (hcoord (S - S') a).trans hdS
    have ht1 : ‖star (T α₁) - star (T' α₁)‖ ≤ δ := by
      rw [← star_sub, norm_star]; exact (hcoord (T - T') α₁).trans hdT
    have ht2 : ‖T b - T' b‖ ≤ δ := (hcoord (T - T') b).trans hdT
    have hSa : ‖S' a‖ ≤ R := (hcoord S' a).trans hS'
    have hTa : ‖star (T α₁)‖ ≤ R := by rw [norm_star]; exact (hcoord T α₁).trans hT
    have hTa' : ‖star (T' α₁)‖ ≤ R := by rw [norm_star]; exact (hcoord T' α₁).trans hT'
    have hTb : ‖T b‖ ≤ R := (hcoord T b).trans hT
    calc ‖(S a - S' a) * star (T α₁) * T b +
            S' a * (star (T α₁) - star (T' α₁)) * T b +
            S' a * star (T' α₁) * (T b - T' b)‖
        ≤ ‖(S a - S' a) * star (T α₁) * T b +
            S' a * (star (T α₁) - star (T' α₁)) * T b‖ +
          ‖S' a * star (T' α₁) * (T b - T' b)‖ := norm_add_le _ _
      _ ≤ ‖(S a - S' a) * star (T α₁) * T b‖ +
            ‖S' a * (star (T α₁) - star (T' α₁)) * T b‖ +
            ‖S' a * star (T' α₁) * (T b - T' b)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖S a - S' a‖ * ‖star (T α₁)‖ * ‖T b‖ +
            ‖S' a‖ * ‖star (T α₁) - star (T' α₁)‖ * ‖T b‖ +
            ‖S' a‖ * ‖star (T' α₁)‖ * ‖T b - T' b‖ := by simp only [norm_mul]
      _ ≤ δ * R * R + R * δ * R + R * R * δ := by gcongr
      _ = 3 * R ^ 2 * δ := by ring
  have hterm_loss : ∀ α₀ α₁ : TensorIdx d,
      ‖T (TensorIdx.mix i α₀ α₁) * star (S α₁) * T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) -
        T' (TensorIdx.mix i α₀ α₁) * star (S' α₁) *
          T' (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)‖ ≤ 3 * R ^ 2 * δ := by
    intro α₀ α₁
    set a := TensorIdx.mix i α₀ α₁
    set b := TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁
    have hsplit :
        T a * star (S α₁) * T b - T' a * star (S' α₁) * T' b =
          (T a - T' a) * star (S α₁) * T b +
            T' a * (star (S α₁) - star (S' α₁)) * T b +
            T' a * star (S' α₁) * (T b - T' b) := by ring
    rw [hsplit]
    have ht1 : ‖T a - T' a‖ ≤ δ := (hcoord (T - T') a).trans hdT
    have hs1 : ‖star (S α₁) - star (S' α₁)‖ ≤ δ := by
      rw [← star_sub, norm_star]; exact (hcoord (S - S') α₁).trans hdS
    have ht2 : ‖T b - T' b‖ ≤ δ := (hcoord (T - T') b).trans hdT
    have hTa' : ‖T' a‖ ≤ R := (hcoord T' a).trans hT'
    have hSa : ‖star (S α₁)‖ ≤ R := by rw [norm_star]; exact (hcoord S α₁).trans hS
    have hSa' : ‖star (S' α₁)‖ ≤ R := by rw [norm_star]; exact (hcoord S' α₁).trans hS'
    have hTb : ‖T b‖ ≤ R := (hcoord T b).trans hT
    calc ‖(T a - T' a) * star (S α₁) * T b +
            T' a * (star (S α₁) - star (S' α₁)) * T b +
            T' a * star (S' α₁) * (T b - T' b)‖
        ≤ ‖(T a - T' a) * star (S α₁) * T b +
            T' a * (star (S α₁) - star (S' α₁)) * T b‖ +
          ‖T' a * star (S' α₁) * (T b - T' b)‖ := norm_add_le _ _
      _ ≤ ‖(T a - T' a) * star (S α₁) * T b‖ +
            ‖T' a * (star (S α₁) - star (S' α₁)) * T b‖ +
            ‖T' a * star (S' α₁) * (T b - T' b)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖T a - T' a‖ * ‖star (S α₁)‖ * ‖T b‖ +
            ‖T' a‖ * ‖star (S α₁) - star (S' α₁)‖ * ‖T b‖ +
            ‖T' a‖ * ‖star (S' α₁)‖ * ‖T b - T' b‖ := by simp only [norm_mul]
      _ ≤ δ * R * R + R * δ * R + R * R * δ := by gcongr
      _ = 3 * R ^ 2 * δ := by ring
  have hpt : ∀ α₀ : TensorIdx d,
      ‖(loheTensorCouplingTerm i T S - loheTensorCouplingTerm i T' S') α₀‖ ≤
        6 * (Fintype.card (TensorIdx d) : ℝ) * R ^ 2 * δ := by
    intro α₀
    simp only [PiLp.sub_apply, loheTensorCouplingTerm_apply, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ α₁ : TensorIdx d,
          ‖(S (TensorIdx.mix i α₀ α₁) * star (T α₁) * T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) -
            T (TensorIdx.mix i α₀ α₁) * star (S α₁) * T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)) -
           (S' (TensorIdx.mix i α₀ α₁) * star (T' α₁) *
              T' (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) -
            T' (TensorIdx.mix i α₀ α₁) * star (S' α₁) *
              T' (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁))‖
        ≤ ∑ _α₁ : TensorIdx d, (3 * R ^ 2 * δ + 3 * R ^ 2 * δ) := by
          gcongr with α₁ _
          have heq :
              (S (TensorIdx.mix i α₀ α₁) * star (T α₁) *
                  T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) -
                T (TensorIdx.mix i α₀ α₁) * star (S α₁) *
                  T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)) -
              (S' (TensorIdx.mix i α₀ α₁) * star (T' α₁) *
                  T' (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) -
                T' (TensorIdx.mix i α₀ α₁) * star (S' α₁) *
                  T' (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)) =
              (S (TensorIdx.mix i α₀ α₁) * star (T α₁) *
                  T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) -
                S' (TensorIdx.mix i α₀ α₁) * star (T' α₁) *
                  T' (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)) -
              (T (TensorIdx.mix i α₀ α₁) * star (S α₁) *
                  T (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁) -
                T' (TensorIdx.mix i α₀ α₁) * star (S' α₁) *
                  T' (TensorIdx.mix (fun r ↦ !(i r)) α₀ α₁)) := by ring
          rw [heq]
          exact (norm_sub_le _ _).trans (add_le_add (hterm_le α₀ α₁) (hterm_loss α₀ α₁))
      _ = 6 * (Fintype.card (TensorIdx d) : ℝ) * R ^ 2 * δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ α₀ : TensorIdx d,
      ‖(loheTensorCouplingTerm i T S - loheTensorCouplingTerm i T' S') α₀‖ ^ 2 ≤
        ((Fintype.card (TensorIdx d) : ℝ) *
          (6 * (Fintype.card (TensorIdx d) : ℝ) * R ^ 2 * δ) ^ 2) := by
    calc ∑ α₀ : TensorIdx d,
          ‖(loheTensorCouplingTerm i T S - loheTensorCouplingTerm i T' S') α₀‖ ^ 2
        ≤ ∑ _α₀ : TensorIdx d, (6 * (Fintype.card (TensorIdx d) : ℝ) * R ^ 2 * δ) ^ 2 := by
          gcongr with α₀ _; exact hpt α₀
      _ = (Fintype.card (TensorIdx d) : ℝ) *
            (6 * (Fintype.card (TensorIdx d) : ℝ) * R ^ 2 * δ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsqrt_le :
      Real.sqrt (Fintype.card (TensorIdx d) : ℝ) ≤ (Fintype.card (TensorIdx d) : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
    have hn :
        Fintype.card (TensorIdx d) ≤ Fintype.card (TensorIdx d) * Fintype.card (TensorIdx d) :=
      Nat.le_mul_self _
    exact_mod_cast (by simpa only [sq] using hn)
  calc Real.sqrt (∑ α₀ : TensorIdx d,
        ‖(loheTensorCouplingTerm i T S - loheTensorCouplingTerm i T' S') α₀‖ ^ 2)
      ≤ Real.sqrt ((Fintype.card (TensorIdx d) : ℝ) *
          (6 * (Fintype.card (TensorIdx d) : ℝ) * R ^ 2 * δ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (Fintype.card (TensorIdx d) : ℝ) *
          (6 * (Fintype.card (TensorIdx d) : ℝ) * R ^ 2 * δ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ (Fintype.card (TensorIdx d) : ℝ) *
          (6 * (Fintype.card (TensorIdx d) : ℝ) * R ^ 2 * δ) := by gcongr
    _ = 6 * (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 2 * δ := by ring

private lemma lipschitzOnWith_loheTensorRHS_closedBall {N : ℕ} {d : List ℕ}
    (K : CouplingTensor d.length) (A : Fin N → NatFreqTensor d) (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (loheTensorRHS K A)
      (Metric.closedBall (0 : Fin N → TensorSpace d) R) := by
  let cA : ℝ≥0 := Finset.univ.sup fun j ↦
    ‖((A j).toContinuousLinearMap.restrictScalars ℝ : TensorSpace d →L[ℝ] TensorSpace d)‖₊
  let cK : ℝ := ∑ i : Fin d.length → Bool,
    |K i / (N : ℝ)| * ((N : ℝ) * (6 * (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 2))
  have hcK0 : 0 ≤ cK := Finset.sum_nonneg fun _ _ ↦ by positivity
  let L : ℝ≥0 := cA + ⟨cK, hcK0⟩
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun T hT T' hT' ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hT hT'
  have hTj : ∀ j, ‖T j‖ ≤ R := fun j ↦ (norm_le_pi_norm T j).trans hT
  have hTj' : ∀ j, ‖T' j‖ ≤ R := fun j ↦ (norm_le_pi_norm T' j).trans hT'
  have hd : ∀ j, ‖T j - T' j‖ ≤ dist T T' := fun j ↦
    dist_eq_norm T T' ▸ norm_le_pi_norm (T - T') j
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg L.coe_nonneg dist_nonneg)).2 fun j ↦ ?_
  have hlin : ‖(A j).apply (T j) - (A j).apply (T' j)‖ ≤ (cA : ℝ) * dist T T' := by
    let Op : TensorSpace d →L[ℝ] TensorSpace d :=
      (A j).toContinuousLinearMap.restrictScalars ℝ
    have heq : (A j).apply (T j) - (A j).apply (T' j) = Op (T j - T' j) := by
      simp [Op, map_sub]
    rw [heq]
    calc ‖Op (T j - T' j)‖ ≤ ‖Op‖ * ‖T j - T' j‖ := Op.le_opNorm _
      _ ≤ (cA : ℝ) * dist T T' := by
          gcongr
          · exact_mod_cast (Finset.le_sup (f := fun k ↦
              ‖((A k).toContinuousLinearMap.restrictScalars ℝ :
                TensorSpace d →L[ℝ] TensorSpace d)‖₊) (Finset.mem_univ j))
          · exact hd j
  have hcoup :
      ‖(∑ i : Fin d.length → Bool,
          ((K i / (N : ℝ) : ℝ)) • ∑ k : Fin N, loheTensorCouplingTerm i (T j) (T k)) -
        (∑ i : Fin d.length → Bool,
          ((K i / (N : ℝ) : ℝ)) • ∑ k : Fin N, loheTensorCouplingTerm i (T' j) (T' k))‖ ≤
        (cK : ℝ) * dist T T' := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i : Fin d.length → Bool,
        ‖((K i / (N : ℝ) : ℝ)) • ∑ k : Fin N, loheTensorCouplingTerm i (T j) (T k) -
          ((K i / (N : ℝ) : ℝ)) • ∑ k : Fin N, loheTensorCouplingTerm i (T' j) (T' k)‖ ≤
          (|K i / (N : ℝ)| *
            ((N : ℝ) * (6 * (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 2))) * dist T T' := by
      intro i
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
      calc |K i / (N : ℝ)| *
            ‖∑ k : Fin N,
              (loheTensorCouplingTerm i (T j) (T k) -
                loheTensorCouplingTerm i (T' j) (T' k))‖
          ≤ |K i / (N : ℝ)| * ∑ k : Fin N,
              ‖loheTensorCouplingTerm i (T j) (T k) -
                loheTensorCouplingTerm i (T' j) (T' k)‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ |K i / (N : ℝ)| * ∑ _k : Fin N,
              (6 * (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 2 * dist T T') := by
            gcongr with k _
            exact norm_couplingTerm_sub_le (hTj j) (hTj' j) (hTj k) (hTj' k) (hd j) (hd k) i
        _ = (|K i / (N : ℝ)| *
              ((N : ℝ) * (6 * (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 2))) * dist T T' := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    calc ∑ i : Fin d.length → Bool,
          ‖((K i / (N : ℝ) : ℝ)) • ∑ k : Fin N, loheTensorCouplingTerm i (T j) (T k) -
            ((K i / (N : ℝ) : ℝ)) • ∑ k : Fin N, loheTensorCouplingTerm i (T' j) (T' k)‖
        ≤ ∑ i : Fin d.length → Bool,
            (|K i / (N : ℝ)| *
              ((N : ℝ) * (6 * (Fintype.card (TensorIdx d) : ℝ) ^ 2 * R ^ 2))) * dist T T' :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (cK : ℝ) * dist T T' := by
          rw [← Finset.sum_mul]
  have hsplit : loheTensorRHS K A T j - loheTensorRHS K A T' j =
      ((A j).apply (T j) - (A j).apply (T' j)) +
        ((∑ i : Fin d.length → Bool,
            ((K i / (N : ℝ) : ℝ)) • ∑ k : Fin N, loheTensorCouplingTerm i (T j) (T k)) -
          (∑ i : Fin d.length → Bool,
            ((K i / (N : ℝ) : ℝ)) • ∑ k : Fin N, loheTensorCouplingTerm i (T' j) (T' k))) := by
    simp only [loheTensorRHS_def]; abel
  calc ‖loheTensorRHS K A T j - loheTensorRHS K A T' j‖
      ≤ ‖(A j).apply (T j) - (A j).apply (T' j)‖ +
          ‖(∑ i : Fin d.length → Bool,
              ((K i / (N : ℝ) : ℝ)) • ∑ k : Fin N, loheTensorCouplingTerm i (T j) (T k)) -
            (∑ i : Fin d.length → Bool,
              ((K i / (N : ℝ) : ℝ)) • ∑ k : Fin N, loheTensorCouplingTerm i (T' j) (T' k))‖ :=
          hsplit ▸ norm_add_le _ _
    _ ≤ (cA : ℝ) * dist T T' + (cK : ℝ) * dist T T' := add_le_add hlin hcoup
    _ = (L : ℝ) * dist T T' := by rw [← add_mul]; rfl

private lemma norm_le_half_on_Ici {N : ℕ} {d : List ℕ} (K : CouplingTensor d.length)
    (A : Fin N → NatFreqTensor d) (T₀ : Fin N → TensorSpace d)
    {η : ℝ → Fin N → TensorSpace d} (hη_cont : Continuous η)
    (hη0 : η 0 = T₀)
    (hη_deriv : ∀ t ≥ 0, ‖η t‖ ≤ ‖T₀‖ + 1 → HasDerivAt η (loheTensorRHS K A (η t)) t) :
    ∀ t ≥ 0, ‖η t‖ ≤ ‖T₀‖ + 1 / 2 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨tbad, htbad0, htbad⟩ := hnot
  let B : Set ℝ := {t : ℝ | 0 ≤ t ∧ ‖T₀‖ + 1 / 2 ≤ ‖η t‖}
  have hB_closed : IsClosed B := isClosed_Ici.inter (isClosed_le continuous_const hη_cont.norm)
  have hB_bdd : BddBelow B := ⟨0, fun _ ht ↦ ht.1⟩
  let t₁ : ℝ := sInf B
  have ht₁_mem : t₁ ∈ B := hB_closed.csInf_mem ⟨tbad, htbad0, htbad.le⟩ hB_bdd
  have ht₁_pos : 0 < t₁ := by
    refine lt_of_le_of_ne ht₁_mem.1 (Ne.symm fun h0 ↦ ?_)
    have hge := ht₁_mem.2; rw [h0, hη0] at hge; linarith
  have hbelow : ∀ s ∈ Ico 0 t₁, ‖η s‖ < ‖T₀‖ + 1 / 2 := fun s hs ↦ by
    by_contra hge
    exact hs.2.not_ge (csInf_le hB_bdd ⟨hs.1, not_lt.1 hge⟩)
  have hIcc_le : ∀ s ∈ Icc 0 t₁, ‖η s‖ ≤ ‖T₀‖ + 1 := fun s hs ↦ by
    have hle : ‖η s‖ ≤ ‖T₀‖ + 1 / 2 := by
      have hev : ∀ᶠ r in 𝓝[<] t₁, ‖η r‖ ≤ ‖T₀‖ + 1 / 2 :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT ht₁_pos) fun r hr ↦ (hbelow r ⟨hr.1.le, hr.2⟩).le
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact le_of_tendsto (hη_cont.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
      · exact (hbelow s ⟨hs.1, hlt⟩).le
    linarith
  have hnorm_j : ∀ j, ‖η t₁ j‖ = ‖T₀ j‖ := fun j ↦ by
    let g : ℝ → ℝ := fun s ↦ (‖η s j‖ ^ 2 - ‖T₀ j‖ ^ 2) ^ 2
    have hcont : ContinuousOn g (Icc 0 t₁) :=
      (((((continuous_apply j).comp hη_cont).norm.pow 2).sub continuous_const).pow 2).continuousOn
    have hderiv : ∀ s ∈ Ioo 0 t₁, HasDerivAt g 0 s := fun s hs ↦ by
      have hd := (hasDerivAt_pi.1 (hη_deriv s hs.1.le (hIcc_le s (Ioo_subset_Icc_self hs)))) j
      have hsq := hasDerivAt_norm_sq_complex hd
      rw [re_inner_loheTensorRHS_self_eq_zero, mul_zero] at hsq
      have hsub := hsq.sub_const (‖T₀ j‖ ^ 2)
      exact (hsub.fun_pow 2).congr_deriv (by ring)
    have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hcont
      (fun s hs ↦ (hderiv s hs).differentiableAt)
      (by simp [g, hη0]) (fun _ _ ↦ sq_nonneg _)
      (fun s hs ↦ by rw [(hderiv s hs).deriv, zero_mul])
      ⟨ht₁_mem.1, le_rfl⟩
    have hsq_eq : ‖η t₁ j‖ ^ 2 = ‖T₀ j‖ ^ 2 := sub_eq_zero.1 (sq_eq_zero_iff.1 hzero)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq_eq
  have hle0 : ‖η t₁‖ ≤ ‖T₀‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg T₀)).2 fun j ↦ by
      rw [hnorm_j j]; exact norm_le_pi_norm T₀ j
  linarith [ht₁_mem.2]

/-- Global existence and uniqueness on `ℝ` for the general Lohe tensor ODE `\eqref{LT}`. -/
theorem existsUnique_loheTensorODE {N : ℕ} {d : List ℕ} (K : CouplingTensor d.length)
    (A : Fin N → NatFreqTensor d) (T₀ : Fin N → TensorSpace d) :
    ∃! T : ℝ → Fin N → TensorSpace d, IsLoheTensorODE K A T₀ T := by
  let R : ℝ := ‖T₀‖ + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨L, hL⟩ := lipschitzOnWith_loheTensorRHS_closedBall K A R
  let vCut : (Fin N → TensorSpace d) → (Fin N → TensorSpace d) :=
    loheTensorRHS K A ∘ TauCeti.centeredRadialRetraction 0 R
  have hvCut_eq : ∀ T : Fin N → TensorSpace d, ‖T‖ ≤ R → vCut T = loheTensorRHS K A T :=
    fun T hT ↦ by
      dsimp [vCut]
      rw [TauCeti.centeredRadialRetraction_of_mem_closedBall (mem_closedBall_zero_iff.2 hT)]
  have hvCut_glip : LipschitzWith (L * 2) vCut :=
    hL.comp_centeredRadialRetraction hR_pos.le
  have hvCut_lip : ∀ T, ∃ r > 0, ∃ L' : ℝ≥0, LipschitzOnWith L' vCut (Metric.ball T r) :=
    fun T ↦ ⟨1, zero_lt_one, L * 2, hvCut_glip.lipschitzOnWith⟩
  have hvCut_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ T, ‖vCut T‖ ≤ M := by
    refine ⟨(L : ℝ) * R, by positivity, fun T ↦ ?_⟩
    have hmem := TauCeti.centeredRadialRetraction_mem_closedBall
      (x₀ := (0 : Fin N → TensorSpace d)) hR_pos.le T
    have hdist := hL.dist_le_mul _ hmem _ (mem_closedBall_self hR_pos.le)
    rw [dist_eq_norm, loheTensorRHS_zero, sub_zero, dist_zero_right] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hmem) L.coe_nonneg)
  let γ : ℝ → Fin N → TensorSpace d := ODE.boundedLipschitzFlow vCut hvCut_lip hvCut_bdd T₀
  have hγ0 : γ 0 = T₀ := ODE.boundedLipschitzFlow_zero vCut hvCut_lip hvCut_bdd T₀
  have hγ_deriv : ∀ t, HasDerivAt γ (vCut (γ t)) t :=
    ODE.hasDerivAt_boundedLipschitzFlow vCut hvCut_lip hvCut_bdd T₀
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.2 fun t ↦ (hγ_deriv t).continuousAt
  have hγ_fwd : ∀ t ≥ 0, ‖γ t‖ ≤ ‖T₀‖ + 1 / 2 :=
    norm_le_half_on_Ici K A T₀ hγ_cont hγ0 (fun t _ hle ↦ hvCut_eq (γ t) hle ▸ hγ_deriv t)
  have hγ_bwd : ∀ t ≥ 0, ‖γ (-t)‖ ≤ ‖T₀‖ + 1 / 2 :=
    norm_le_half_on_Ici (-K) (-A) T₀ (hγ_cont.comp continuous_neg)
      (by simp only [neg_zero, hγ0])
      (fun t _ hle ↦ by
        have hcomp : HasDerivAt (fun s ↦ γ (-s)) (-vCut (γ (-t))) t := by
          simpa only [Function.comp_def, neg_one_smul] using
            (hγ_deriv (-t)).scomp t (hasDerivAt_neg t)
        rwa [hvCut_eq (γ (-t)) hle, neg_loheTensorRHS] at hcomp)
  have hγ_le : ∀ t : ℝ, ‖γ t‖ ≤ R := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact (hγ_fwd t ht).trans (by dsimp [R]; linarith)
    · have h := hγ_bwd (-t) (neg_nonneg.2 ht); rw [neg_neg] at h
      exact h.trans (by dsimp [R]; linarith)
  have hγ_sol : IsLoheTensorODE K A T₀ γ := by
    refine ⟨fun j ↦ by simp [hγ0], fun t j ↦ ?_⟩
    have hd := hγ_deriv t
    rw [hvCut_eq (γ t) (hγ_le t)] at hd
    exact (hasDerivAt_pi.1 hd) j
  refine ⟨γ, hγ_sol, fun T' hT' ↦ ?_⟩
  have hT'_deriv : ∀ t, HasDerivAt T' (vCut (T' t)) t := by
    intro t
    have hle : ‖T' t‖ ≤ R := (pi_norm_le_iff_of_nonneg hR_pos.le).2 fun j ↦ by
      rw [hT'.norm_eq t j]
      exact (norm_le_pi_norm T₀ j).trans (by dsimp [R]; linarith)
    rw [hvCut_eq (T' t) hle]
    exact hasDerivAt_pi.2 (hT'.hasDerivAt t)
  have heq := ODE.eq_boundedLipschitzFlow vCut hvCut_lip hvCut_bdd hT'_deriv
  have h0 : T' 0 = T₀ := funext hT'.init
  rwa [h0] at heq

/-- Global existence and uniqueness on `ℝ` for the characteristic-symbol Lohe tensor Cauchy
problem `\eqref{LT}`. -/
theorem existsUnique_loheTensorSol {N : ℕ} (C : CharSymbol N) :
    ∃! T : ℝ → Fin N → TensorSpace C.size, IsLoheTensorSol C T :=
  existsUnique_loheTensorODE C.coupling C.freq C.init

/-- Canonical unique global solution to the characteristic-symbol Lohe tensor Cauchy problem. -/
noncomputable def loheTensorFlow {N : ℕ} (C : CharSymbol N) :
    ℝ → Fin N → TensorSpace C.size :=
  (existsUnique_loheTensorSol C).choose

/-- Characterization of `loheTensorFlow` as a global LT solution. -/
theorem loheTensorFlow_isSol {N : ℕ} (C : CharSymbol N) :
    IsLoheTensorSol C (loheTensorFlow C) :=
  (existsUnique_loheTensorSol C).choose_spec.1

/-- Uniqueness equality with `loheTensorFlow`. -/
theorem eq_loheTensorFlow {N : ℕ} {C : CharSymbol N} {T : ℝ → Fin N → TensorSpace C.size}
    (hsol : IsLoheTensorSol C T) : T = loheTensorFlow C :=
  (existsUnique_loheTensorSol C).choose_spec.2 T hsol

private def conjCLM (d : List ℕ) : TensorSpace d →L[ℝ] TensorSpace d :=
  LinearIsometry.toContinuousLinearMap
    { toFun := TensorSpace.conj
      map_add' := TensorSpace.conj_add
      map_smul' := fun r T ↦ by ext α; simp [Complex.real_smul]
      norm_map' := TensorSpace.norm_conj }

private lemma conj_loheTensorRHS_of_isRealFreq {N : ℕ} {d : List ℕ} (K : CouplingTensor d.length)
    {A : Fin N → NatFreqTensor d} (hA : ∀ j, (A j).IsRealFreq)
    (T : Fin N → TensorSpace d) (j : Fin N) :
    (loheTensorRHS K A T j).conj = loheTensorRHS K A (fun k ↦ (T k).conj) j := by
  ext α
  simp only [TensorSpace.conj_apply, loheTensorRHS_def, PiLp.add_apply,
    NatFreqTensor.apply_apply, Complex.star_def, map_add, map_sum, map_mul]
  congr 1
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hreal : (starRingEnd ℂ) ((A j).toMatrix α β) = (A j).toMatrix α β :=
      Complex.ext (by simp) (by simp [(hA j).im_eq_zero α β])
    rw [hreal]
  · simp only [WithLp.ofLp_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
      WithLp.ofLp_sum, Finset.sum_apply, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [TensorSpace.conj_apply]

/-- Real-tensor invariance along `\eqref{LT}`: if every natural frequency tensor and initial state
is real, then the unique solution stays real for all `t : ℝ` (Remark 3.1). -/
theorem IsLoheTensorODE.isRealTensor {N : ℕ} {d : List ℕ} {K : CouplingTensor d.length}
    {A : Fin N → NatFreqTensor d} {T₀ : Fin N → TensorSpace d} {T : ℝ → Fin N → TensorSpace d}
    (hA : ∀ j, (A j).IsRealFreq) (hT₀ : ∀ j, TensorSpace.IsRealTensor (T₀ j))
    (hsol : IsLoheTensorODE K A T₀ T) :
    ∀ t j, TensorSpace.IsRealTensor (T t j) := by
  let Tconj : ℝ → Fin N → TensorSpace d := fun s j ↦ (T s j).conj
  have hconj_sol : IsLoheTensorODE K A T₀ Tconj := by
    refine ⟨fun j ↦ ?_, fun t j ↦ ?_⟩
    · simp only [Tconj, hsol.init j]
      exact (TensorSpace.isRealTensor_iff_conj_eq _).1 (hT₀ j)
    · have hc := (conjCLM d).hasFDerivAt.comp_hasDerivAt t (hsol.hasDerivAt t j)
      simpa only [Function.comp_def, ContinuousLinearMap.fderiv, conjCLM,
        ContinuousLinearMap.coe_mk', LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        conj_loheTensorRHS_of_isRealFreq K hA] using hc
  have heq : Tconj = T := (existsUnique_loheTensorODE K A T₀).unique hconj_sol hsol
  intro t j
  rw [TensorSpace.isRealTensor_iff_conj_eq]
  exact congrFun (congrFun heq t) j

/-- Real-tensor invariance for characteristic-symbol LT solutions (Remark 3.1). -/
theorem IsLoheTensorSol.isRealTensor {N : ℕ} {C : CharSymbol N}
    {T : ℝ → Fin N → TensorSpace C.size} (hC : C.IsReal) (hsol : IsLoheTensorSol C T) :
    ∀ t j, TensorSpace.IsRealTensor (T t j) :=
  IsLoheTensorODE.isRealTensor hC.1 hC.2 hsol

end WellPosedness

end Papers.arxiv_2112_14272

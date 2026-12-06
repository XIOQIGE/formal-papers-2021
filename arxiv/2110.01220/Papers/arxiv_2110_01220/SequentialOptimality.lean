module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liping Pang, Menglong Xue, Na Xu, "A New
   Sequential Optimality Condition of Cardinality-Constrained Optimization Problems and
   Application", arXiv:2110.01220, https://arxiv.org/abs/2110.01220. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01220.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Sequential Optimality Conditions for Cardinality-Constrained Optimization

Sequential optimality theory for cardinality-constrained optimization problems (CCOP) on
`EuclideanSpace ℝ (Fin n)` from Section 3 of `arXiv:2110.01220v1`:

1. **CC-AM-stationarity and CC-PAM-stationarity**: approximate Mordukhovich sequences
   (`CardinalityProgram.IsCCAMSequence`) and stationarity
   (`CardinalityProgram.IsCCAMStationary`), positive approximate Mordukhovich
   sequences (`CardinalityProgram.IsCCPAMSequence`) and stationarity
   (`CardinalityProgram.IsCCPAMStationary`), tail-shift invariance criteria
   (`isCCAMStationary_of_eventually`, `isCCPAMStationary_of_eventually`), subsequence stability
   (`IsCCPAMSequence.subseq`), subsequence limit characterization
   (`isCCPAMSequence_iff_forall_subseq`), normalized-limit sequence equivalence
   (`isCCPAMStationary_iff_exists_convergent_normed`), and the implication from CC-PAM-stationarity
   to CC-AM-stationarity (`IsCCPAMStationary.isCCAMStationary`).
2. **Strict separation of CC-PAM from CC-AM**: a smooth three-variable CCOP
   (`exam1Program`) with unique global minimizer `exam1OptPoint =
   (1, 1, 0)` whose feasible line `exam1TestPoint a = (a, 1, 0)` is CC-AM-stationary
   for all `a : ℝ` (`exam1Program_isCCAMStationary`) yet fails CC-PAM-stationarity for
   `a ∈ (0, 1)` (`not_exam1Program_isCCPAMStationary`).
3. **Unconditional sequential necessity**: every local minimizer of a $C^1$ CCOP is
   CC-PAM-stationary without constraint qualifications
   (`CardinalityProgram.IsLocalMin.isCCPAMStationary`), proved via quadratic
   penalization (`CardinalityProgram.tnlpPenalty`) of $TNLP(x^*)$ on a compact ball.
4. **Non-sufficiency for local optimality**: a smooth two-variable CCOP
   (`exam2Program`) with global minimizers `e_0` and `e_1` at which `0` is
   CC-PAM-stationary (`exam2Program_isCCPAMStationary_zero`) but not a local minimizer
   (`not_exam2Program_isLocalMin_zero`).

## Main declarations

- Sequential stationarity: `CardinalityProgram.IsCCAMSequence`,
  `CardinalityProgram.IsCCAMStationary`,
  `CardinalityProgram.isCCAMStationary_of_eventually`,
  `CardinalityProgram.IsCCPAMSequence`,
  `CardinalityProgram.IsCCPAMSequence.isCCAMSequence`,
  `CardinalityProgram.IsCCPAMSequence.subseq`,
  `CardinalityProgram.isCCPAMSequence_iff_forall_subseq`,
  `CardinalityProgram.IsCCPAMStationary`,
  `CardinalityProgram.isCCPAMStationary_of_eventually`,
  `CardinalityProgram.isCCPAMStationary_iff_exists_convergent_normed`,
  `CardinalityProgram.IsCCPAMStationary.isCCAMStationary`.
- Separation & non-sufficiency examples and necessity theorem: `exam1Program`,
  `exam1Program_isSmooth`, `exam1OptPoint`,
  `exam1Program_isGlobalMin_iff`, `exam1TestPoint`,
  `exam1Program_isCCAMStationary`, `not_exam1Program_isCCPAMStationary`,
  `exists_isCCAMStationary_not_isCCPAMStationary`,
  `CardinalityProgram.tnlpPenalty`,
  `CardinalityProgram.IsLocalMin.isCCPAMStationary`, `exam2Program`,
  `exam2Program_isSmooth`, `exam2Program_isGlobalMin_iff`,
  `exam2Program_isCCPAMStationary_zero`,
  `not_exam2Program_isLocalMin_zero`,
  `exists_isCCPAMStationary_not_isLocalMin`.

## Source correspondence

Anchored to `arXiv:2110.01220v1`, Section 3 (lines 208–313):

- Lines 210–221 (Definition 3.1 ``): `CardinalityProgram.IsCCAMSequence`,
  `CardinalityProgram.IsCCAMStationary`, `CardinalityProgram.IsCCPAMSequence`,
  `CardinalityProgram.IsCCPAMSequence.isCCAMSequence`, `CardinalityProgram.IsCCPAMSequence.subseq`,
  `CardinalityProgram.isCCPAMSequence_iff_forall_subseq`, `CardinalityProgram.IsCCPAMStationary`,
  `CardinalityProgram.isCCPAMStationary_iff_exists_convergent_normed`.
- Line 223 (tail-shift remark $k \mapsto N + k$):
  `CardinalityProgram.isCCAMStationary_of_eventually`,
  `CardinalityProgram.isCCPAMStationary_of_eventually`.
- Lines 224–226 (Proposition 3.1): `CardinalityProgram.IsCCPAMStationary.isCCAMStationary`.
- Lines 229–239 (Example 3.1 ``, `\eqref{exam1_pro}`): `exam1Program`,
  `exam1Program_isSmooth`, `exam1OptPoint`, `exam1Program_isGlobalMin_iff`, `exam1TestPoint`,
  `exam1Program_isCCAMStationary`, `not_exam1Program_isCCPAMStationary`,
  `exists_isCCAMStationary_not_isCCPAMStationary`.
- Lines 243–295 (Theorem 3.1 ``, `\eqref{local_TNLP}`, `\eqref{local_penality_TNLP}`,
  `\eqref{penality_1}`): `CardinalityProgram.tnlpPenalty`,
  `CardinalityProgram.IsLocalMin.isCCPAMStationary`.
- Lines 301–310 (Example 3.2 `\eqref{exam2_pro}`): `exam2Program`, `exam2Program_isSmooth`,
  `exam2Program_isGlobalMin_iff`, `exam2Program_isCCPAMStationary_zero`,
  `not_exam2Program_isLocalMin_zero`, `exists_isCCPAMStationary_not_isLocalMin`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2110_01220

open Optimization

section PrivateCalculusHelpers

private lemma tendsto_euclideanSpace_of_coord {d : ℕ} {α : Type*} {l : Filter α}
    {f : α → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (h : ∀ i : Fin d, Tendsto (fun a ↦ f a i) l (𝓝 (x i))) : Tendsto f l (𝓝 x) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).tendsto (fun i ↦ x i)).comp (tendsto_pi_nhds.2 h)

private lemma hasGradientAt_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f g : H → ℝ} {f' g' x : H}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢; rw [map_add]; exact hf.add hg

private lemma hasGradientAt_const_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {f' x : H} (c : ℝ) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢; rw [map_smul]; exact hf.const_mul c

private lemma hasGradientAt_finsetSum {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (s : Finset ι) {f : ι → H → ℝ} {f' : ι → H} {x : H}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  have heq : (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := funext fun y ↦ (Finset.sum_apply y s f).symm
  rw [hasGradientAt_iff_hasFDerivAt, map_sum, heq]
  exact HasFDerivAt.sum fun i hi ↦ hasGradientAt_iff_hasFDerivAt.1 (hf i hi)

private lemma hasGradientAt_half_coord_sub_sq {d : ℕ} (i : Fin d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * (y i - c) ^ 2)
      ((x i - c) • basisVec i) x := by
  refine hasGradientAt_half_sq (hasGradientAt_iff_hasFDerivAt.2 ?_)
  refine ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const c).congr_fderiv ?_
  ext v; simp

end PrivateCalculusHelpers

/-! ### 1. CC-AM-Stationarity and CC-PAM-Stationarity -/

namespace CardinalityProgram

section SequentialDefinitions
variable {n m p : ℕ}

/-- CC-approximate Mordukhovich (CC-AM) multiplier sequence `(xSeq, lamSeq, muSeq, gamSeq)` at
`xStar`: `lamSeq k ≥ 0`, `xSeq → xStar`, the Lagrangian gradient residual converges to `0`,
`lamSeq k` vanishes outside `P.activeIneq xStar`, and `gamSeq k` vanishes on
`nonzeroSupport xStar`. -/
def IsCCAMSequence (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (lamSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (muSeq : ℕ → EuclideanSpace ℝ (Fin p)) (gamSeq : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ k i, 0 ≤ lamSeq k i) ∧ Tendsto xSeq atTop (𝓝 xStar) ∧
    Tendsto (fun k ↦ ∇ P.obj (xSeq k) + P.gradCombo (xSeq k) (lamSeq k) (muSeq k) + gamSeq k)
      atTop (𝓝 0) ∧
    (∀ k, ∀ i, i ∉ P.activeIneq xStar → lamSeq k i = 0) ∧
    (∀ k, ∀ l ∈ nonzeroSupport xStar, gamSeq k l = 0)
theorem isCCAMSequence_def (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (lamSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (muSeq : ℕ → EuclideanSpace ℝ (Fin p)) (gamSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    P.IsCCAMSequence xStar xSeq lamSeq muSeq gamSeq = ((∀ k i, 0 ≤ lamSeq k i) ∧
      Tendsto xSeq atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ ∇ P.obj (xSeq k) + P.gradCombo (xSeq k) (lamSeq k) (muSeq k) + gamSeq k)
        atTop (𝓝 0) ∧ (∀ k, ∀ i, i ∉ P.activeIneq xStar → lamSeq k i = 0) ∧
      (∀ k, ∀ l ∈ nonzeroSupport xStar, gamSeq k l = 0)) := rfl
@[simp, grind =] theorem isCCAMSequence_iff (P : CardinalityProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {lamSeq : ℕ → EuclideanSpace ℝ (Fin m)} {muSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {gamSeq : ℕ → EuclideanSpace ℝ (Fin n)} :
    P.IsCCAMSequence xStar xSeq lamSeq muSeq gamSeq ↔ (∀ k i, 0 ≤ lamSeq k i) ∧
      Tendsto xSeq atTop (𝓝 xStar) ∧
      Tendsto (fun k ↦ ∇ P.obj (xSeq k) + P.gradCombo (xSeq k) (lamSeq k) (muSeq k) + gamSeq k)
        atTop (𝓝 0) ∧ (∀ k, ∀ i, i ∉ P.activeIneq xStar → lamSeq k i = 0) ∧
      (∀ k, ∀ l ∈ nonzeroSupport xStar, gamSeq k l = 0) := Iff.rfl

/-- Passing to a strictly monotone subsequence preserves `IsCCAMSequence`. -/
theorem IsCCAMSequence.subseq {P : CardinalityProgram n m p} {xStar : EuclideanSpace ℝ (Fin n)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    {muSeq : ℕ → EuclideanSpace ℝ (Fin p)} {gamSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (h : P.IsCCAMSequence xStar xSeq lamSeq muSeq gamSeq) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    P.IsCCAMSequence xStar (xSeq ∘ φ) (lamSeq ∘ φ) (muSeq ∘ φ) (gamSeq ∘ φ) :=
  ⟨fun k i ↦ h.1 (φ k) i, h.2.1.comp hφ.tendsto_atTop, h.2.2.1.comp hφ.tendsto_atTop,
    fun k i hi ↦ h.2.2.2.1 (φ k) i hi, fun k l hl ↦ h.2.2.2.2 (φ k) l hl⟩

/-- CC-approximate Mordukhovich stationarity (CC-AM-stationarity) of `xStar`: `xStar` is feasible
for `P` and admits a CC-AM sequence. -/
def IsCCAMStationary (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible xStar ∧ ∃ xSeq lamSeq muSeq gamSeq, P.IsCCAMSequence xStar xSeq lamSeq muSeq gamSeq
theorem isCCAMStationary_def (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsCCAMStationary xStar = (P.IsFeasible xStar ∧
      ∃ xSeq lamSeq muSeq gamSeq, P.IsCCAMSequence xStar xSeq lamSeq muSeq gamSeq) := rfl
@[simp, grind =] theorem isCCAMStationary_iff (P : CardinalityProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} : P.IsCCAMStationary xStar ↔ P.IsFeasible xStar ∧
      ∃ xSeq lamSeq muSeq gamSeq, P.IsCCAMSequence xStar xSeq lamSeq muSeq gamSeq := Iff.rfl

private lemma tendsto_shift_nat (N : ℕ) : Tendsto (fun k : ℕ ↦ N + k) atTop atTop := by
  simpa [add_comm] using tendsto_add_atTop_nat N

/-- Tail-shift criterion for `IsCCAMStationary`: if `xStar` is feasible, `xSeq → xStar`, the
stationarity residual converges to `0`, and multiplier nonnegativity and support conditions hold
eventually, shifting by `k ↦ N + k` yields a genuine CC-AM sequence. -/
theorem isCCAMStationary_of_eventually {P : CardinalityProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} (hfeas : P.IsFeasible xStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    {muSeq : ℕ → EuclideanSpace ℝ (Fin p)} {gamSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto xSeq atTop (𝓝 xStar))
    (hgrad : Tendsto
      (fun k ↦ ∇ P.obj (xSeq k) + P.gradCombo (xSeq k) (lamSeq k) (muSeq k) + gamSeq k)
      atTop (𝓝 0))
    (hlam : ∀ᶠ k in atTop, ∀ i, 0 ≤ lamSeq k i)
    (hinact : ∀ᶠ k in atTop, ∀ i, i ∉ P.activeIneq xStar → lamSeq k i = 0)
    (hgam : ∀ᶠ k in atTop, ∀ l ∈ nonzeroSupport xStar, gamSeq k l = 0) :
    P.IsCCAMStationary xStar := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlam.and (hinact.and hgam))
  have hshift := tendsto_shift_nat N
  refine ⟨hfeas, fun k ↦ xSeq (N + k), fun k ↦ lamSeq (N + k), fun k ↦ muSeq (N + k),
    fun k ↦ gamSeq (N + k), fun k i ↦ (hN (N + k) (Nat.le_add_right N k)).1 i,
    hx.comp hshift, hgrad.comp hshift,
    fun k i hi ↦ (hN (N + k) (Nat.le_add_right N k)).2.1 i hi,
    fun k l hl ↦ (hN (N + k) (Nat.le_add_right N k)).2.2 l hl⟩

/-- CC-positive approximate Mordukhovich (CC-PAM) multiplier sequence `(xSeq, lamSeq, muSeq,
gamSeq)` at `xStar`: a CC-AM sequence such that for every threshold `ε > 0`, eventually any
multiplier component whose `multiplierSupNorm`-normalized magnitude exceeds `ε` has strictly
positive product with the corresponding constraint or coordinate value. -/
def IsCCPAMSequence (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (lamSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (muSeq : ℕ → EuclideanSpace ℝ (Fin p)) (gamSeq : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsCCAMSequence xStar xSeq lamSeq muSeq gamSeq ∧ ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
    (∀ i, ε < lamSeq k i / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) →
      0 < lamSeq k i * P.ineqCon i (xSeq k)) ∧
    (∀ j, ε < |muSeq k j| / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) →
      0 < muSeq k j * P.eqCon j (xSeq k)) ∧
    (∀ l, ε < |gamSeq k l| / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) →
      0 < gamSeq k l * xSeq k l)
theorem isCCPAMSequence_def (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (lamSeq : ℕ → EuclideanSpace ℝ (Fin m))
    (muSeq : ℕ → EuclideanSpace ℝ (Fin p)) (gamSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    P.IsCCPAMSequence xStar xSeq lamSeq muSeq gamSeq =
      (P.IsCCAMSequence xStar xSeq lamSeq muSeq gamSeq ∧ ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
        (∀ i, ε < lamSeq k i / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) →
          0 < lamSeq k i * P.ineqCon i (xSeq k)) ∧
        (∀ j, ε < |muSeq k j| / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) →
          0 < muSeq k j * P.eqCon j (xSeq k)) ∧
        (∀ l, ε < |gamSeq k l| / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) →
          0 < gamSeq k l * xSeq k l)) := rfl
@[simp, grind =] theorem isCCPAMSequence_iff (P : CardinalityProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {lamSeq : ℕ → EuclideanSpace ℝ (Fin m)} {muSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {gamSeq : ℕ → EuclideanSpace ℝ (Fin n)} :
    P.IsCCPAMSequence xStar xSeq lamSeq muSeq gamSeq ↔
      P.IsCCAMSequence xStar xSeq lamSeq muSeq gamSeq ∧ ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
        (∀ i, ε < lamSeq k i / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) →
          0 < lamSeq k i * P.ineqCon i (xSeq k)) ∧
        (∀ j, ε < |muSeq k j| / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) →
          0 < muSeq k j * P.eqCon j (xSeq k)) ∧
        (∀ l, ε < |gamSeq k l| / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) →
          0 < gamSeq k l * xSeq k l) := Iff.rfl

/-- Every CC-PAM sequence is a CC-AM sequence. -/
theorem IsCCPAMSequence.isCCAMSequence {P : CardinalityProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {lamSeq : ℕ → EuclideanSpace ℝ (Fin m)} {muSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {gamSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (h : P.IsCCPAMSequence xStar xSeq lamSeq muSeq gamSeq) :
    P.IsCCAMSequence xStar xSeq lamSeq muSeq gamSeq := h.1

/-- Passing to a strictly monotone subsequence preserves `IsCCPAMSequence`. -/
theorem IsCCPAMSequence.subseq {P : CardinalityProgram n m p} {xStar : EuclideanSpace ℝ (Fin n)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    {muSeq : ℕ → EuclideanSpace ℝ (Fin p)} {gamSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (h : P.IsCCPAMSequence xStar xSeq lamSeq muSeq gamSeq) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    P.IsCCPAMSequence xStar (xSeq ∘ φ) (lamSeq ∘ φ) (muSeq ∘ φ) (gamSeq ∘ φ) :=
  ⟨h.1.subseq hφ, fun ε hε ↦ hφ.tendsto_atTop.eventually (h.2 ε hε)⟩

private lemma eventually_imp_of_subseq_tendsto_pos {r : ℕ → ℝ} {Q : ℕ → Prop}
    (hr : ∀ k, r k ∈ Icc (0 : ℝ) 1)
    (hsub : ∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ → ∀ L > (0 : ℝ),
      Tendsto (r ∘ φ) atTop (𝓝 L) → ∀ᶠ k in atTop, Q (φ k))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ε < r k → Q k := by
  classical
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, ε < r k ∧ ¬ Q k :=
    (Filter.not_eventually.1 hnot).mono fun _ hk ↦ not_imp.1 hk
  obtain ⟨φ, hφ, hφ_spec⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨L, _, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq (fun k ↦ hr (φ k))
  have hL_pos : 0 < L := hε.trans_le
    (ge_of_tendsto hlim (Eventually.of_forall fun k ↦ (hφ_spec (ψ k)).1.le))
  obtain ⟨k, hk⟩ := (hsub (hφ.comp hψ) L hL_pos hlim).exists
  exact (hφ_spec (ψ k)).2 hk

private lemma tendsto_abs_div_pos {a b : ℕ → ℝ} {L : ℝ} (hb : ∀ k, 0 < b k)
    (ht : Tendsto (fun k ↦ a k / b k) atTop (𝓝 L)) :
    Tendsto (fun k ↦ |a k| / b k) atTop (𝓝 |L|) :=
  ((continuous_abs.tendsto L).comp ht).congr fun k ↦ by
    rw [Function.comp_apply, abs_div, abs_of_pos (hb k)]

/-- Subsequence characterization of `IsCCPAMSequence`: a CC-AM sequence is a CC-PAM sequence if and
only if along every strictly monotone subsequence `φ`, whenever a normalized multiplier magnitude
converges to a positive limit `L > 0`, the corresponding multiplier-constraint product is
eventually strictly positive along `φ`. -/
theorem isCCPAMSequence_iff_forall_subseq (P : CardinalityProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (lamSeq : ℕ → EuclideanSpace ℝ (Fin m)) (muSeq : ℕ → EuclideanSpace ℝ (Fin p))
    (gamSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    P.IsCCPAMSequence xStar xSeq lamSeq muSeq gamSeq ↔
      P.IsCCAMSequence xStar xSeq lamSeq muSeq gamSeq ∧ ∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
        (∀ i (L : ℝ), 0 < L → Tendsto (fun k ↦ lamSeq (φ k) i /
            multiplierSupNorm (lamSeq (φ k)) (muSeq (φ k)) (gamSeq (φ k))) atTop (𝓝 L) →
          ∀ᶠ k in atTop, 0 < lamSeq (φ k) i * P.ineqCon i (xSeq (φ k))) ∧
        (∀ j (L : ℝ), 0 < L → Tendsto (fun k ↦ |muSeq (φ k) j| /
            multiplierSupNorm (lamSeq (φ k)) (muSeq (φ k)) (gamSeq (φ k))) atTop (𝓝 L) →
          ∀ᶠ k in atTop, 0 < muSeq (φ k) j * P.eqCon j (xSeq (φ k))) ∧
        (∀ l (L : ℝ), 0 < L → Tendsto (fun k ↦ |gamSeq (φ k) l| /
            multiplierSupNorm (lamSeq (φ k)) (muSeq (φ k)) (gamSeq (φ k))) atTop (𝓝 L) →
          ∀ᶠ k in atTop, 0 < gamSeq (φ k) l * xSeq (φ k) l) := by
  constructor
  · rintro hpam
    refine ⟨hpam.1, fun φ hφ ↦ ?_⟩
    have hsub := hpam.subseq hφ
    refine ⟨fun i L hL ht ↦ ?_, fun j L hL ht ↦ ?_, fun l L hL ht ↦ ?_⟩
    · exact ((hsub.2 (L / 2) (half_pos hL)).and
        ((tendsto_order.1 ht).1 (L / 2) (half_lt_self hL))).mono fun _ ⟨hk, hlt⟩ ↦ hk.1 i hlt
    · exact ((hsub.2 (L / 2) (half_pos hL)).and
        ((tendsto_order.1 ht).1 (L / 2) (half_lt_self hL))).mono fun _ ⟨hk, hlt⟩ ↦ hk.2.1 j hlt
    · exact ((hsub.2 (L / 2) (half_pos hL)).and
        ((tendsto_order.1 ht).1 (L / 2) (half_lt_self hL))).mono fun _ ⟨hk, hlt⟩ ↦ hk.2.2 l hlt
  · rintro ⟨ham, hsub⟩
    refine ⟨ham, fun ε hε ↦ ?_⟩
    have hI : ∀ᶠ k in atTop, ∀ i,
        ε < lamSeq k i / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) →
          0 < lamSeq k i * P.ineqCon i (xSeq k) :=
      eventually_all.2 fun i ↦ eventually_imp_of_subseq_tendsto_pos
        (fun k ↦ ⟨div_nonneg (ham.1 k i)
            (multiplierSupNorm_pos (lamSeq k) (muSeq k) (gamSeq k)).le,
          (abs_le.1 (abs_lam_div_multiplierSupNorm_le_one (lamSeq k) (muSeq k) (gamSeq k) i)).2⟩)
        (fun φ hφ L hL ht ↦ (hsub hφ).1 i L hL ht) hε
    have hJ : ∀ᶠ k in atTop, ∀ j,
        ε < |muSeq k j| / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) →
          0 < muSeq k j * P.eqCon j (xSeq k) :=
      eventually_all.2 fun j ↦ eventually_imp_of_subseq_tendsto_pos
        (r := fun k ↦ |muSeq k j| / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k))
        (fun k ↦ ⟨div_nonneg (abs_nonneg _)
            (multiplierSupNorm_pos (lamSeq k) (muSeq k) (gamSeq k)).le,
          (div_le_one (multiplierSupNorm_pos (lamSeq k) (muSeq k) (gamSeq k))).2
            (abs_mu_le_multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) j)⟩)
        (fun φ hφ L hL ht ↦ (hsub hφ).2.1 j L hL ht) hε
    have hK : ∀ᶠ k in atTop, ∀ l,
        ε < |gamSeq k l| / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) →
          0 < gamSeq k l * xSeq k l :=
      eventually_all.2 fun l ↦ eventually_imp_of_subseq_tendsto_pos
        (r := fun k ↦ |gamSeq k l| / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k))
        (fun k ↦ ⟨div_nonneg (abs_nonneg _)
            (multiplierSupNorm_pos (lamSeq k) (muSeq k) (gamSeq k)).le,
          (div_le_one (multiplierSupNorm_pos (lamSeq k) (muSeq k) (gamSeq k))).2
            (abs_gam_le_multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) l)⟩)
        (fun φ hφ L hL ht ↦ (hsub hφ).2.2 l L hL ht) hε
    exact hI.and (hJ.and hK)

/-- CC-positive approximate Mordukhovich stationarity (CC-PAM-stationarity) of `xStar`: `xStar` is
feasible for `P` and admits a CC-PAM sequence. -/
def IsCCPAMStationary (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible xStar ∧ ∃ xSeq lamSeq muSeq gamSeq, P.IsCCPAMSequence xStar xSeq lamSeq muSeq gamSeq
theorem isCCPAMStationary_def (P : CardinalityProgram n m p) (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsCCPAMStationary xStar = (P.IsFeasible xStar ∧
      ∃ xSeq lamSeq muSeq gamSeq, P.IsCCPAMSequence xStar xSeq lamSeq muSeq gamSeq) := rfl
@[simp, grind =] theorem isCCPAMStationary_iff (P : CardinalityProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} : P.IsCCPAMStationary xStar ↔ P.IsFeasible xStar ∧
      ∃ xSeq lamSeq muSeq gamSeq, P.IsCCPAMSequence xStar xSeq lamSeq muSeq gamSeq := Iff.rfl

/-- Every CC-PAM-stationary point of `P` is a CC-AM-stationary point of `P`. -/
theorem IsCCPAMStationary.isCCAMStationary {P : CardinalityProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} (h : P.IsCCPAMStationary xStar) :
    P.IsCCAMStationary xStar :=
  let ⟨hfeas, xSeq, lamSeq, muSeq, gamSeq, hpam⟩ := h
  ⟨hfeas, xSeq, lamSeq, muSeq, gamSeq, hpam.isCCAMSequence⟩

/-- Tail-shift criterion for `IsCCPAMStationary`: if `xStar` is feasible, `xSeq → xStar`, the
stationarity residual converges to `0`, multiplier nonnegativity and support conditions hold
eventually, and the positive-product conditions hold eventually for every `ε > 0`, shifting by
`k ↦ N + k` yields a genuine CC-PAM sequence. -/
theorem isCCPAMStationary_of_eventually {P : CardinalityProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} (hfeas : P.IsFeasible xStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    {muSeq : ℕ → EuclideanSpace ℝ (Fin p)} {gamSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto xSeq atTop (𝓝 xStar))
    (hgrad : Tendsto
      (fun k ↦ ∇ P.obj (xSeq k) + P.gradCombo (xSeq k) (lamSeq k) (muSeq k) + gamSeq k)
      atTop (𝓝 0))
    (hlam : ∀ᶠ k in atTop, ∀ i, 0 ≤ lamSeq k i)
    (hinact : ∀ᶠ k in atTop, ∀ i, i ∉ P.activeIneq xStar → lamSeq k i = 0)
    (hgam : ∀ᶠ k in atTop, ∀ l ∈ nonzeroSupport xStar, gamSeq k l = 0)
    (hpam : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
      (∀ i, ε < lamSeq k i / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) →
        0 < lamSeq k i * P.ineqCon i (xSeq k)) ∧
      (∀ j, ε < |muSeq k j| / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) →
        0 < muSeq k j * P.eqCon j (xSeq k)) ∧
      (∀ l, ε < |gamSeq k l| / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) →
        0 < gamSeq k l * xSeq k l)) :
    P.IsCCPAMStationary xStar := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlam.and (hinact.and hgam))
  have hshift := tendsto_shift_nat N
  refine ⟨hfeas, fun k ↦ xSeq (N + k), fun k ↦ lamSeq (N + k), fun k ↦ muSeq (N + k),
    fun k ↦ gamSeq (N + k),
    ⟨fun k i ↦ (hN (N + k) (Nat.le_add_right N k)).1 i, hx.comp hshift, hgrad.comp hshift,
      fun k i hi ↦ (hN (N + k) (Nat.le_add_right N k)).2.1 i hi,
      fun k l hl ↦ (hN (N + k) (Nat.le_add_right N k)).2.2 l hl⟩,
    fun ε hε ↦ hshift.eventually (hpam ε hε)⟩

/-- Equivalence between `IsCCPAMStationary` and the existence of a CC-AM sequence whose normalized
multiplier components `lamSeq k i / π_k`, `muSeq k j / π_k`, and `gamSeq k l / π_k` all converge
and satisfy the strict positive-product implications for every index `k : ℕ`. -/
theorem isCCPAMStationary_iff_exists_convergent_normed (P : CardinalityProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsCCPAMStationary xStar ↔ P.IsFeasible xStar ∧
      ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (lamSeq : ℕ → EuclideanSpace ℝ (Fin m))
        (muSeq : ℕ → EuclideanSpace ℝ (Fin p)) (gamSeq : ℕ → EuclideanSpace ℝ (Fin n))
        (lamLim : Fin m → ℝ) (muLim : Fin p → ℝ) (gamLim : Fin n → ℝ),
        P.IsCCAMSequence xStar xSeq lamSeq muSeq gamSeq ∧
        (∀ i, Tendsto (fun k ↦ lamSeq k i / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k))
          atTop (𝓝 (lamLim i))) ∧
        (∀ j, Tendsto (fun k ↦ muSeq k j / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k))
          atTop (𝓝 (muLim j))) ∧
        (∀ l, Tendsto (fun k ↦ gamSeq k l / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k))
          atTop (𝓝 (gamLim l))) ∧
        (∀ i, 0 < lamLim i → ∀ k, 0 < lamSeq k i * P.ineqCon i (xSeq k)) ∧
        (∀ j, 0 < |muLim j| → ∀ k, 0 < muSeq k j * P.eqCon j (xSeq k)) ∧
        (∀ l, 0 < |gamLim l| → ∀ k, 0 < gamSeq k l * xSeq k l) := by
  constructor
  · rintro ⟨hfeas, xSeq, lamSeq, muSeq, gamSeq, hpam⟩
    let Kset : Set ((Fin m → ℝ) × (Fin p → ℝ) × (Fin n → ℝ)) :=
      (Set.pi univ fun _ ↦ Icc (-1 : ℝ) 1) ×ˢ
        ((Set.pi univ fun _ ↦ Icc (-1 : ℝ) 1) ×ˢ (Set.pi univ fun _ ↦ Icc (-1 : ℝ) 1))
    have hK_compact : IsCompact Kset :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
    let u : ℕ → (Fin m → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) := fun k ↦
      (fun i ↦ lamSeq k i / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k),
       fun j ↦ muSeq k j / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k),
       fun l ↦ gamSeq k l / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k))
    have hu_mem : ∀ k, u k ∈ Kset := fun k ↦
      ⟨fun i _ ↦ abs_le.1 (abs_lam_div_multiplierSupNorm_le_one (lamSeq k) (muSeq k) (gamSeq k) i),
       fun j _ ↦ abs_le.1 (abs_mu_div_multiplierSupNorm_le_one (lamSeq k) (muSeq k) (gamSeq k) j),
       fun l _ ↦ abs_le.1 (abs_gam_div_multiplierSupNorm_le_one (lamSeq k) (muSeq k) (gamSeq k) l)⟩
    obtain ⟨⟨lamLim, muLim, gamLim⟩, _, φ, hφ, hu_tend⟩ := hK_compact.tendsto_subseq hu_mem
    have hu1 := (Prod.tendsto_iff _ _).1 hu_tend
    have hu2 := (Prod.tendsto_iff _ _).1 hu1.2
    have hlam_tend := tendsto_pi_nhds.1 hu1.1
    have hmu_tend := tendsto_pi_nhds.1 hu2.1
    have hgam_tend := tendsto_pi_nhds.1 hu2.2
    have hpi_φ : ∀ k, 0 < multiplierSupNorm (lamSeq (φ k)) (muSeq (φ k)) (gamSeq (φ k)) :=
      fun k ↦ multiplierSupNorm_pos (lamSeq (φ k)) (muSeq (φ k)) (gamSeq (φ k))
    have hpam_φ := ((P.isCCPAMSequence_iff_forall_subseq xStar (xSeq ∘ φ) (lamSeq ∘ φ)
      (muSeq ∘ φ) (gamSeq ∘ φ)).1 (hpam.subseq hφ)).2 strictMono_id
    have hevI : ∀ᶠ k in atTop, ∀ i, 0 < lamLim i →
        0 < lamSeq (φ k) i * P.ineqCon i (xSeq (φ k)) :=
      eventually_all.2 fun i ↦ if hi : 0 < lamLim i then
        (hpam_φ.1 i (lamLim i) hi (hlam_tend i)).mono fun _ hk _ ↦ hk
      else Eventually.of_forall fun _ hpos ↦ absurd hpos hi
    have hevJ : ∀ᶠ k in atTop, ∀ j, 0 < |muLim j| →
        0 < muSeq (φ k) j * P.eqCon j (xSeq (φ k)) :=
      eventually_all.2 fun j ↦ if hj : 0 < |muLim j| then
        (hpam_φ.2.1 j |muLim j| hj (tendsto_abs_div_pos hpi_φ (hmu_tend j))).mono fun _ hk _ ↦ hk
      else Eventually.of_forall fun _ hpos ↦ absurd hpos hj
    have hevK : ∀ᶠ k in atTop, ∀ l, 0 < |gamLim l| →
        0 < gamSeq (φ k) l * xSeq (φ k) l :=
      eventually_all.2 fun l ↦ if hl : 0 < |gamLim l| then
        (hpam_φ.2.2 l |gamLim l| hl (tendsto_abs_div_pos hpi_φ (hgam_tend l))).mono fun _ hk _ ↦ hk
      else Eventually.of_forall fun _ hpos ↦ absurd hpos hl
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hevI.and (hevJ.and hevK))
    have hshift : StrictMono (fun k : ℕ ↦ N + k) := fun _ _ hab ↦ Nat.add_lt_add_left hab N
    refine ⟨hfeas, fun k ↦ xSeq (φ (N + k)), fun k ↦ lamSeq (φ (N + k)),
      fun k ↦ muSeq (φ (N + k)), fun k ↦ gamSeq (φ (N + k)), lamLim, muLim, gamLim,
      (hpam.1.subseq hφ).subseq hshift, fun i ↦ (hlam_tend i).comp hshift.tendsto_atTop,
      fun j ↦ (hmu_tend j).comp hshift.tendsto_atTop,
      fun l ↦ (hgam_tend l).comp hshift.tendsto_atTop,
      fun i hi k ↦ (hN (N + k) (Nat.le_add_right N k)).1 i hi,
      fun j hj k ↦ (hN (N + k) (Nat.le_add_right N k)).2.1 j hj,
      fun l hl k ↦ (hN (N + k) (Nat.le_add_right N k)).2.2 l hl⟩
  · rintro ⟨hfeas, xSeq, lamSeq, muSeq, gamSeq, lamLim, muLim, gamLim, ham,
      hlam_tend, hmu_tend, hgam_tend, hposI, hposJ, hposK⟩
    have hpi : ∀ k, 0 < multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) :=
      fun k ↦ multiplierSupNorm_pos (lamSeq k) (muSeq k) (gamSeq k)
    refine ⟨hfeas, xSeq, lamSeq, muSeq, gamSeq, ham, fun ε hε ↦ ?_⟩
    have hI := eventually_all.2 fun i ↦ if hi : 0 < lamLim i then
      Eventually.of_forall fun k (_ : ε < lamSeq k i /
          multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k)) ↦ hposI i hi k
    else ((tendsto_order.1 (hlam_tend i)).2 ε ((le_of_not_gt hi).trans_lt hε)).mono
      fun _ hk hgt ↦ absurd (hk.trans hgt) (lt_irrefl _)
    have hJ := eventually_all.2 fun j ↦ if hj : 0 < |muLim j| then
      Eventually.of_forall fun k (_ : ε < |muSeq k j| /
          multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k)) ↦ hposJ j hj k
    else ((tendsto_order.1 (tendsto_abs_div_pos hpi (hmu_tend j))).2 ε
      ((le_of_not_gt hj).trans_lt hε)).mono fun _ hk hgt ↦ absurd (hk.trans hgt) (lt_irrefl _)
    have hK := eventually_all.2 fun l ↦ if hl : 0 < |gamLim l| then
      Eventually.of_forall fun k (_ : ε < |gamSeq k l| /
          multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k)) ↦ hposK l hl k
    else ((tendsto_order.1 (tendsto_abs_div_pos hpi (hgam_tend l))).2 ε
      ((le_of_not_gt hl).trans_lt hε)).mono fun _ hk hgt ↦ absurd (hk.trans hgt) (lt_irrefl _)
    exact hI.and (hJ.and hK)

end SequentialDefinitions

end CardinalityProgram

/-! ### 2. Strict Separation Between CC-AM-Stationarity and CC-PAM-Stationarity -/

section SeparationExample

/-- Three-variable smooth CCOP `min (1/2) * ((x_0 - 1)^2 + (x_1 - 1)^2)` subject to `x_0 * x_2 ≤ 0`
and `‖x‖_0 ≤ 2`, separating `IsCCPAMStationary` from `IsCCAMStationary`. -/
noncomputable def exam1Program : CardinalityProgram 3 1 0 where
  obj := fun x ↦ (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2)
  ineqCon := fun _ x ↦ x 0 * x 2
  eqCon := Fin.elim0
  sparsityBound := 2
theorem exam1Program_def : exam1Program =
    { obj := fun x ↦ (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2)
      ineqCon := fun _ x ↦ x 0 * x 2, eqCon := Fin.elim0, sparsityBound := 2 } := rfl
@[simp, grind =] theorem exam1Program_obj (x : EuclideanSpace ℝ (Fin 3)) :
    exam1Program.obj x = (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2) := rfl
@[simp, grind =] theorem exam1Program_ineqCon (i : Fin 1) (x : EuclideanSpace ℝ (Fin 3)) :
    exam1Program.ineqCon i x = x 0 * x 2 := rfl
@[simp, grind =] theorem exam1Program_sparsityBound : exam1Program.sparsityBound = 2 := rfl

/-- `exam1Program` has $C^1$ objective and constraints. -/
theorem exam1Program_isSmooth : exam1Program.IsSmooth :=
  (CardinalityProgram.isSmooth_iff _).2
    ⟨contDiff_const.mul ((((contDiff_coord 0).sub contDiff_const).pow 2).add
      (((contDiff_coord 1).sub contDiff_const).pow 2)),
     fun _ ↦ (contDiff_coord 0).mul (contDiff_coord 2), fun j ↦ Fin.elim0 j⟩

/-- Unique global minimizer `(1, 1, 0)` of `exam1Program`. -/
noncomputable def exam1OptPoint : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
theorem exam1OptPoint_def : exam1OptPoint = WithLp.toLp 2 ![1, 1, 0] := rfl
@[simp, grind =] theorem exam1OptPoint_zero : exam1OptPoint 0 = 1 := rfl
@[simp, grind =] theorem exam1OptPoint_one : exam1OptPoint 1 = 1 := rfl
@[simp, grind =] theorem exam1OptPoint_two : exam1OptPoint 2 = 0 := rfl

/-- Family of feasible test points `(a, 1, 0)` for `exam1Program`. -/
noncomputable def exam1TestPoint (a : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, 1, 0]
theorem exam1TestPoint_def (a : ℝ) : exam1TestPoint a = WithLp.toLp 2 ![a, 1, 0] := rfl
@[simp, grind =] theorem exam1TestPoint_zero (a : ℝ) : exam1TestPoint a 0 = a := rfl
@[simp, grind =] theorem exam1TestPoint_one (a : ℝ) : exam1TestPoint a 1 = 1 := rfl
@[simp, grind =] theorem exam1TestPoint_two (a : ℝ) : exam1TestPoint a 2 = 0 := rfl

private lemma exam1Program_isFeasible_testPoint (a : ℝ) :
    exam1Program.IsFeasible (exam1TestPoint a) := by
  rw [CardinalityProgram.isFeasible_iff]
  refine ⟨fun _ ↦ by simp, fun j ↦ Fin.elim0 j, ?_⟩
  have hcard : 1 ≤ (zeroSupport (exam1TestPoint a)).card := Finset.card_pos.2 ⟨2, by simp⟩
  have hpart := card_zeroSupport_add_l0Card (exam1TestPoint a)
  simp only [exam1Program_sparsityBound]; omega

private lemma exam1Program_isFeasible_optPoint : exam1Program.IsFeasible exam1OptPoint :=
  exam1Program_isFeasible_testPoint 1

/-- A vector `x` is a global minimizer of `exam1Program` if and only if `x = exam1OptPoint`. -/
theorem exam1Program_isGlobalMin_iff {x : EuclideanSpace ℝ (Fin 3)} :
    exam1Program.IsGlobalMin x ↔ x = exam1OptPoint := by
  rw [CardinalityProgram.isGlobalMin_iff]
  constructor
  · rintro ⟨hx_feas, hmin⟩
    have hle : exam1Program.obj x ≤ exam1Program.obj exam1OptPoint :=
      hmin (exam1Program.mem_feasibleSet_iff.2 exam1Program_isFeasible_optPoint)
    simp only [exam1Program_obj, exam1OptPoint_zero, exam1OptPoint_one, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero] at hle
    have hx0 : x 0 = 1 := by nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 1)]
    have hx1 : x 1 = 1 := by nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 1)]
    have hx2 : x 2 = 0 := by
      by_contra hx2_ne
      have hsub : Finset.univ ⊆ nonzeroSupport x := fun i _ ↦ by
        rw [mem_nonzeroSupport_iff]; fin_cases i <;> [simp [hx0]; simp [hx1]; exact hx2_ne]
      have hcard : 3 ≤ l0Card x := by rw [l0Card_def]; simpa using Finset.card_le_card hsub
      have hsp := hx_feas.2.2; simp only [exam1Program_sparsityBound] at hsp; omega
    ext i; fin_cases i <;> simp [hx0, hx1, hx2]
  · rintro rfl
    refine ⟨exam1Program_isFeasible_optPoint, fun y _ ↦ ?_⟩
    change exam1Program.obj exam1OptPoint ≤ exam1Program.obj y
    simp only [exam1Program_obj, exam1OptPoint_zero, exam1OptPoint_one]
    nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1 - 1)]

private lemma gradient_exam1_obj (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ exam1Program.obj x = (x 0 - 1) • basisVec 0 + (x 1 - 1) • basisVec 1 := by
  have hsum : exam1Program.obj = fun y ↦
      (1 / 2 : ℝ) * (y 0 - 1) ^ 2 + (1 / 2 : ℝ) * (y 1 - 1) ^ 2 := by
    ext y; simp only [exam1Program_obj]; ring
  rw [hsum]
  exact (hasGradientAt_add (hasGradientAt_half_coord_sub_sq 0 1 x)
    (hasGradientAt_half_coord_sub_sq 1 1 x)).gradient

private lemma gradient_exam1_ineq (i : Fin 1) (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ (exam1Program.ineqCon i) x = x 2 • basisVec 0 + x 0 • basisVec 2 := by
  refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  refine (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x))).congr_fderiv ?_
  ext v; change x 0 * v 2 + x 2 * v 0 = ⟪x 2 • basisVec 0 + x 0 • basisVec 2, v⟫_ℝ
  simp only [inner_add_left, inner_smul_left, inner_basisVec_left, RCLike.conj_to_real]; ring

private lemma exam1_residual_apply (x : EuclideanSpace ℝ (Fin 3))
    (lam : EuclideanSpace ℝ (Fin 1)) (mu : EuclideanSpace ℝ (Fin 0))
    (gam : EuclideanSpace ℝ (Fin 3)) :
    ∇ exam1Program.obj x + exam1Program.gradCombo x lam mu + gam =
      WithLp.toLp 2 ![x 0 - 1 + lam 0 * x 2 + gam 0, x 1 - 1 + gam 1, lam 0 * x 0 + gam 2] := by
  rw [CardinalityProgram.gradCombo_def, gradient_exam1_obj, Fintype.sum_unique, Fintype.sum_empty,
    add_zero, gradient_exam1_ineq]
  ext l; fin_cases l <;> simp

/-- For every `a : ℝ`, `exam1TestPoint a = (a, 1, 0)` is CC-AM-stationary for `exam1Program`,
witnessed by `x^k = (a, 1, (1 - a) / (k + 1))`, `lam^k = k + 1`, and
`gam^k = (0, 0, -(k + 1) * a)`. -/
theorem exam1Program_isCCAMStationary (a : ℝ) :
    exam1Program.IsCCAMStationary (exam1TestPoint a) := by
  rw [CardinalityProgram.isCCAMStationary_iff]
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ WithLp.toLp 2 ![a, 1, (1 - a) / ((k : ℝ) + 1)]
  let lamSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 fun _ ↦ (k : ℝ) + 1
  let muSeq : ℕ → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
  let gamSeq : ℕ → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ WithLp.toLp 2 ![0, 0, -(((k : ℝ) + 1) * a)]
  refine ⟨exam1Program_isFeasible_testPoint a, xSeq, lamSeq, muSeq, gamSeq, ?_⟩
  rw [CardinalityProgram.isCCAMSequence_iff]
  refine ⟨fun k _ ↦ by positivity, tendsto_euclideanSpace_of_coord fun l ↦ ?_, ?_,
    fun _ i hi ↦ ?_, fun _ l hl ↦ ?_⟩
  · fin_cases l
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · change Tendsto (fun k : ℕ ↦ (1 - a) / ((k : ℝ) + 1)) atTop (𝓝 0)
      exact (tendsto_const_nhds (x := 1 - a)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  · have hzero : ∀ k, ∇ exam1Program.obj (xSeq k) +
        exam1Program.gradCombo (xSeq k) (lamSeq k) (muSeq k) + gamSeq k = 0 := fun k ↦ by
      rw [exam1_residual_apply]
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hx0 : xSeq k 0 = a := rfl
      have hx1 : xSeq k 1 = 1 := rfl
      have hx2 : xSeq k 2 = (1 - a) / ((k : ℝ) + 1) := rfl
      have hl0 : lamSeq k 0 = (k : ℝ) + 1 := rfl
      have hg0 : gamSeq k 0 = 0 := rfl
      have hg1 : gamSeq k 1 = 0 := rfl
      have hg2 : gamSeq k 2 = -(((k : ℝ) + 1) * a) := rfl
      ext l; fin_cases l
      · change xSeq k 0 - 1 + lamSeq k 0 * xSeq k 2 + gamSeq k 0 = 0
        rw [hx0, hx2, hl0, hg0]; field_simp [hk_ne]; ring
      · change xSeq k 1 - 1 + gamSeq k 1 = 0; rw [hx1, hg1]; ring
      · change lamSeq k 0 * xSeq k 0 + gamSeq k 2 = 0; rw [hl0, hx0, hg2]; ring
    simp [hzero]
  · fin_cases i
    exact absurd (by simp : (0 : Fin 1) ∈ exam1Program.activeIneq (exam1TestPoint a)) hi
  · rw [mem_nonzeroSupport_iff] at hl
    fin_cases l <;> [rfl; rfl; exact absurd (by simp : exam1TestPoint a 2 = 0) hl]

/-- For every `a ∈ (0, 1)`, `exam1TestPoint a = (a, 1, 0)` is NOT CC-PAM-stationary for
`exam1Program`: along any candidate sequence satisfying the CC-AM conditions, `gamSeq k 2` and
`xSeq k 2` eventually have opposite signs while `|gamSeq k 2| / π_k → a > 0`. -/
theorem not_exam1Program_isCCPAMStationary {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ¬ exam1Program.IsCCPAMStationary (exam1TestPoint a) := by
  rcases ha with ⟨ha0, ha1⟩
  rw [CardinalityProgram.isCCPAMStationary_iff]
  rintro ⟨-, xSeq, lamSeq, muSeq, gamSeq, hpam⟩
  rcases CardinalityProgram.isCCPAMSequence_iff _ |>.1 hpam with ⟨ham, hev_pam⟩
  rcases CardinalityProgram.isCCAMSequence_iff _ |>.1 ham with
    ⟨hlam_nn, hx_tend, hres_tend, -, hgam_supp⟩
  have hgam0 : ∀ k, gamSeq k 0 = 0 := fun k ↦
    hgam_supp k 0 (mem_nonzeroSupport_iff.2 (by simp [ha0.ne']))
  have hgam1 : ∀ k, gamSeq k 1 = 0 := fun k ↦
    hgam_supp k 1 (mem_nonzeroSupport_iff.2 (by simp))
  have hx0_tend : Tendsto (fun k ↦ xSeq k 0) atTop (𝓝 a) :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.tendsto (exam1TestPoint a)).comp hx_tend
  have hx2_tend : Tendsto (fun k ↦ xSeq k 2) atTop (𝓝 0) :=
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.tendsto (exam1TestPoint a)).comp hx_tend
  let rSeq : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦
    ∇ exam1Program.obj (xSeq k) + exam1Program.gradCombo (xSeq k) (lamSeq k) (muSeq k) + gamSeq k
  have hr0_tend : Tendsto (fun k ↦ rSeq k 0) atTop (𝓝 0) :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.tendsto 0).comp hres_tend
  have hr2_tend : Tendsto (fun k ↦ rSeq k 2) atTop (𝓝 0) :=
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.tendsto 0).comp hres_tend
  have hr0_eq : ∀ k, rSeq k 0 = xSeq k 0 - 1 + lamSeq k 0 * xSeq k 2 := fun k ↦ by
    simpa [rSeq, hgam0 k] using congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0)
      (exam1_residual_apply (xSeq k) (lamSeq k) (muSeq k) (gamSeq k))
  have hr2_eq : ∀ k, rSeq k 2 = lamSeq k 0 * xSeq k 0 + gamSeq k 2 := fun k ↦ by
    simpa [rSeq] using congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2)
      (exam1_residual_apply (xSeq k) (lamSeq k) (muSeq k) (gamSeq k))
  have hprod_tend : Tendsto (fun k ↦ lamSeq k 0 * xSeq k 2) atTop (𝓝 (1 - a)) := by
    have hsub : Tendsto (fun k ↦ rSeq k 0 - (xSeq k 0 - 1)) atTop (𝓝 (0 - (a - 1))) :=
      hr0_tend.sub (hx0_tend.sub tendsto_const_nhds)
    exact (hsub.congr fun k ↦ by linarith [hr0_eq k]).trans
      (by rw [show (0 : ℝ) - (a - 1) = 1 - a by ring])
  have h1ma_pos : 0 < 1 - a := sub_pos.2 ha1
  have hlam_atTop : Tendsto (fun k ↦ lamSeq k 0) atTop atTop := by
    rw [tendsto_atTop]; intro B
    let M : ℝ := max B 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    filter_upwards [(tendsto_order.1 hprod_tend).1 ((1 - a) / 2) (half_lt_self h1ma_pos),
      (tendsto_order.1 hx2_tend).2 ((1 - a) / (2 * M)) (div_pos h1ma_pos (by positivity))]
      with k hprod hx2_lt
    have hx2_pos : 0 < xSeq k 2 := by
      by_contra hx2_np
      linarith [mul_nonpos_of_nonneg_of_nonpos (hlam_nn k 0) (le_of_not_gt hx2_np)]
    have hmul : M * xSeq k 2 < (1 - a) / 2 := by
      simpa [show M * ((1 - a) / (2 * M)) = (1 - a) / 2 by field_simp [hM_pos.ne']] using
        mul_lt_mul_of_pos_left hx2_lt hM_pos
    exact (le_max_left B 1).trans (lt_of_mul_lt_mul_right (hmul.trans hprod) hx2_pos.le).le
  have hratio_gam : Tendsto (fun k ↦ gamSeq k 2 / lamSeq k 0) atTop (𝓝 (-a)) := by
    have hlim : Tendsto (fun k ↦ rSeq k 2 * (lamSeq k 0)⁻¹ - xSeq k 0) atTop (𝓝 (0 * 0 - a)) :=
      (hr2_tend.mul (tendsto_inv_atTop_zero.comp hlam_atTop)).sub hx0_tend
    rw [mul_zero, zero_sub] at hlim
    refine hlim.congr' (((tendsto_atTop.1 hlam_atTop) 1).mono fun k hk1 ↦ ?_)
    have hg : gamSeq k 2 = rSeq k 2 - lamSeq k 0 * xSeq k 0 := by linarith [hr2_eq k]
    dsimp only; rw [hg, sub_div, mul_div_cancel_left₀ _ (by linarith), div_eq_mul_inv]
  have habs_ratio : Tendsto (fun k ↦ |gamSeq k 2| / lamSeq k 0) atTop (𝓝 a) := by
    have hlim := (continuous_abs.tendsto (-a)).comp hratio_gam
    rw [abs_neg, abs_of_pos ha0] at hlim
    refine hlim.congr' (((tendsto_atTop.1 hlam_atTop) 1).mono fun k hk1 ↦ ?_)
    change |gamSeq k 2 / lamSeq k 0| = |gamSeq k 2| / lamSeq k 0
    rw [abs_div, abs_of_pos (by linarith : 0 < lamSeq k 0)]
  have hpi_eq : ∀ᶠ k in atTop,
      multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) = lamSeq k 0 := by
    filter_upwards [(tendsto_atTop.1 hlam_atTop) 1,
      (tendsto_order.1 habs_ratio).2 1 ha1] with k hk1 hlt1
    have hpos : 0 < lamSeq k 0 := by linarith
    have habs_lt : |gamSeq k 2| < lamSeq k 0 := (div_lt_one hpos).1 hlt1
    refine le_antisymm (multiplierSupNorm_le_iff.2 ⟨hk1, fun i ↦ ?_, fun j ↦ Fin.elim0 j,
      fun l ↦ ?_⟩) ((le_abs_self (lamSeq k 0)).trans
        (abs_lam_le_multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k) 0))
    · fin_cases i; exact (abs_of_pos hpos).le
    · fin_cases l <;> [simp [hgam0 k, hpos.le]; simp [hgam1 k, hpos.le]; exact habs_lt.le]
  have hnorm_gam : Tendsto
      (fun k ↦ |gamSeq k 2| / multiplierSupNorm (lamSeq k) (muSeq k) (gamSeq k)) atTop (𝓝 a) :=
    habs_ratio.congr' (hpi_eq.mono fun _ hpi ↦ by dsimp only; rw [hpi])
  have hev_all : ∀ᶠ (_ : ℕ) in atTop, False := by
    filter_upwards [hev_pam (a / 2) (half_pos ha0),
      (tendsto_order.1 hnorm_gam).1 (a / 2) (half_lt_self ha0),
      (tendsto_order.1 hprod_tend).1 ((1 - a) / 2) (half_lt_self h1ma_pos),
      (tendsto_order.1 hratio_gam).2 0 (neg_lt_zero.2 ha0),
      (tendsto_atTop.1 hlam_atTop) 1] with k hpam_k hgt_a hprod_pos hgam_neg hk1
    have hpos_prod : 0 < gamSeq k 2 * xSeq k 2 := hpam_k.2.2 2 hgt_a
    have hlam_pos : 0 < lamSeq k 0 := by linarith
    have hx2_pos : 0 < xSeq k 2 := by
      by_contra hx2_np; linarith [mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (le_of_not_gt hx2_np)]
    have hgam2_neg : gamSeq k 2 < 0 := by
      by_contra hgam2_nn; linarith [div_nonneg (le_of_not_gt hgam2_nn) hlam_pos.le]
    linarith [mul_neg_of_neg_of_pos hgam2_neg hx2_pos]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev_all; exact hN N le_rfl

/-- Existence of a $C^1$ cardinality-constrained optimization problem and a CC-AM-stationary point
that is NOT CC-PAM-stationary. -/
theorem exists_isCCAMStationary_not_isCCPAMStationary :
    ∃ (P : CardinalityProgram 3 1 0) (xStar : EuclideanSpace ℝ (Fin 3)),
      P.IsSmooth ∧ P.IsCCAMStationary xStar ∧ ¬ P.IsCCPAMStationary xStar :=
  ⟨exam1Program, exam1TestPoint (1 / 2), exam1Program_isSmooth,
    exam1Program_isCCAMStationary (1 / 2), not_exam1Program_isCCPAMStationary (by norm_num)⟩

end SeparationExample

/-! ### 3. Unconditional Sequential Necessity of CC-PAM-Stationarity -/

namespace CardinalityProgram

section LocalMinNecessity
variable {n m p : ℕ}

/-- Quadratic exterior penalty function
$p(x) = \|h(x)\|^2 + \|g(x)_+\|^2 + \sum_{\imath \in I_0(x^*)} x_\imath^2$ for the tightened
nonlinear program $TNLP(x^*)$. -/
noncomputable def tnlpPenalty (P : CardinalityProgram n m p)
    (xStar x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ j, (P.eqCon j x) ^ 2) + (∑ i, max (P.ineqCon i x) 0 ^ 2) + ∑ l ∈ zeroSupport xStar, (x l) ^ 2
theorem tnlpPenalty_def (P : CardinalityProgram n m p) (xStar x : EuclideanSpace ℝ (Fin n)) :
    P.tnlpPenalty xStar x = (∑ j, (P.eqCon j x) ^ 2) + (∑ i, max (P.ineqCon i x) 0 ^ 2) +
      ∑ l ∈ zeroSupport xStar, (x l) ^ 2 := rfl

private lemma tnlpPenalty_nonneg (P : CardinalityProgram n m p)
    (xStar x : EuclideanSpace ℝ (Fin n)) : 0 ≤ P.tnlpPenalty xStar x :=
  add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma tnlpPenalty_eq_zero_iff (P : CardinalityProgram n m p)
    {xStar x : EuclideanSpace ℝ (Fin n)} :
    P.tnlpPenalty xStar x = 0 ↔ P.IsTNLPFeasible xStar x := by
  rw [tnlpPenalty_def, isTNLPFeasible_iff]
  have h1_nn : 0 ≤ ∑ j, (P.eqCon j x) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2_nn : 0 ≤ ∑ i, max (P.ineqCon i x) 0 ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3_nn : 0 ≤ ∑ l ∈ zeroSupport xStar, (x l) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · intro h0
    have h1 : ∑ j, (P.eqCon j x) ^ 2 = 0 := by linarith
    have h2 : ∑ i, max (P.ineqCon i x) 0 ^ 2 = 0 := by linarith
    have h3 : ∑ l ∈ zeroSupport xStar, (x l) ^ 2 = 0 := by linarith
    exact ⟨fun i ↦ max_eq_right_iff.1 (sq_eq_zero_iff.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h2 i (Finset.mem_univ i))),
      fun j ↦ sq_eq_zero_iff.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h1 j (Finset.mem_univ j)),
      fun l hl ↦ sq_eq_zero_iff.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h3 l hl)⟩
  · rintro ⟨hineq, heq, hsupp⟩
    have h1 : ∑ j, (P.eqCon j x) ^ 2 = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [heq j]
    have h2 : ∑ i, max (P.ineqCon i x) 0 ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [max_eq_right (hineq i)]; simp
    have h3 : ∑ l ∈ zeroSupport xStar, (x l) ^ 2 = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by simp [hsupp l hl]
    linarith

private lemma continuous_tnlpPenalty {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    (xStar : EuclideanSpace ℝ (Fin n)) : Continuous (P.tnlpPenalty xStar) :=
  ((continuous_finsetSum Finset.univ fun j _ ↦ (hP.continuous_eqCon j).pow 2).add
    (continuous_finsetSum Finset.univ fun i _ ↦
      ((hP.continuous_ineqCon i).max continuous_const).pow 2)).add
    (continuous_finsetSum (zeroSupport xStar) fun l _ ↦ ((EuclideanSpace.proj l).continuous).pow 2)

private lemma hasGradientAt_half_norm_sub_sq (xStar x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y - xStar‖ ^ 2)
      (x - xStar) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y - xStar‖ ^ 2) =
      fun y ↦ ∑ l : Fin n, (1 / 2 : ℝ) * (y l - xStar l) ^ 2 := by
    ext y; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [heq, ← sum_smul_basisVec (x - xStar)]
  exact hasGradientAt_finsetSum Finset.univ fun l _ ↦
    hasGradientAt_half_coord_sub_sq l (xStar l) x

private lemma hasGradientAt_scaled_tnlpPenalty {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    (xStar x : EuclideanSpace ℝ (Fin n)) (M : ℝ) :
    HasGradientAt (fun y ↦ (M / 2) * P.tnlpPenalty xStar y)
      (P.gradCombo x (WithLp.toLp 2 fun i ↦ M * max (P.ineqCon i x) 0)
          (WithLp.toLp 2 fun j ↦ M * P.eqCon j x) +
        WithLp.toLp 2 (fun l ↦ if l ∈ zeroSupport xStar then M * x l else 0)) x := by
  have hrew : (fun y ↦ (M / 2) * P.tnlpPenalty xStar y) = fun y ↦
      M * ((∑ i, (1 / 2 : ℝ) * max (P.ineqCon i y) 0 ^ 2) +
        (∑ j, (1 / 2 : ℝ) * (P.eqCon j y) ^ 2) +
        ∑ l ∈ zeroSupport xStar, (1 / 2 : ℝ) * (y l) ^ 2) := by
    ext y; rw [tnlpPenalty_def, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hI := hasGradientAt_finsetSum Finset.univ fun i _ ↦
    hasGradientAt_half_sq_posPart (hP.differentiable_ineqCon i x).hasGradientAt
  have hJ := hasGradientAt_finsetSum Finset.univ fun j _ ↦
    hasGradientAt_half_sq (hP.differentiable_eqCon j x).hasGradientAt
  have hK := hasGradientAt_finsetSum (zeroSupport xStar) fun l _ ↦
    hasGradientAt_half_sq (hasGradientAt_coord l x)
  have hcomb := hasGradientAt_const_mul M (hasGradientAt_add (hasGradientAt_add hI hJ) hK)
  have hgrad_eq : M • ((∑ i, max (P.ineqCon i x) 0 • ∇ (P.ineqCon i) x +
        ∑ j, P.eqCon j x • ∇ (P.eqCon j) x) + ∑ l ∈ zeroSupport xStar, x l • basisVec l) =
      P.gradCombo x (WithLp.toLp 2 fun i ↦ M * max (P.ineqCon i x) 0)
        (WithLp.toLp 2 fun j ↦ M * P.eqCon j x) +
      WithLp.toLp 2 (fun l ↦ if l ∈ zeroSupport xStar then M * x l else 0) := by
    rw [CardinalityProgram.gradCombo_def]; simp only [smul_add, Finset.smul_sum, smul_smul]; congr 1
    rw [← sum_smul_basisVec
      (WithLp.toLp 2 (fun l ↦ if l ∈ zeroSupport xStar then M * x l else 0)),
      ← Finset.sum_subset (Finset.subset_univ (zeroSupport xStar))]
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      change (M * x l) • basisVec l = (if l ∈ zeroSupport xStar then M * x l else 0) • basisVec l
      simp [hl]
    · intro l _ hl
      change (if l ∈ zeroSupport xStar then M * x l else 0) • basisVec l = 0; simp [hl]
  rw [hrew, ← hgrad_eq]; exact hcomb

private lemma eq_zero_of_isLocalMin_of_hasGradientAt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g x : EuclideanSpace ℝ (Fin n)} (hmin : _root_.IsLocalMin f x) (hg : HasGradientAt f g x) :
    g = 0 :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    (by rw [map_zero]; exact hmin.hasFDerivAt_eq_zero (hasGradientAt_iff_hasFDerivAt.1 hg))

private lemma tendsto_tnlpPenalized_seq {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    {xStar : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (huniq : ∀ x ∈ Metric.closedBall xStar ε, P.IsTNLPFeasible xStar x →
      P.obj x + (1 / 2 : ℝ) * ‖x - xStar‖ ^ 2 ≤ P.obj xStar → x = xStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hxSeq_mem : ∀ k, xSeq k ∈ Metric.closedBall xStar ε)
    (hpen_le : ∀ k, P.obj (xSeq k) + (1 / 2 : ℝ) * ‖xSeq k - xStar‖ ^ 2 +
      (((k : ℝ) + 1) / 2) * P.tnlpPenalty xStar (xSeq k) ≤ P.obj xStar) :
    Tendsto xSeq atTop (𝓝 xStar) := by
  classical
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨δ', hδ'_pos, hfreq_N⟩ := hnot
  obtain ⟨φ, hφ, hφ_dist⟩ := extraction_of_frequently_atTop (frequently_atTop.2 hfreq_N)
  obtain ⟨xBar, hxBar_mem, ψ, hψ, hxBar_tend⟩ :=
    (isCompact_closedBall xStar ε).tendsto_subseq (fun k ↦ hxSeq_mem (φ k))
  let χ : ℕ → ℕ := φ ∘ ψ
  have hχ : StrictMono χ := hφ.comp hψ
  have hM_pos : ∀ k, (0 : ℝ) < (χ k : ℝ) + 1 := fun _ ↦ by positivity
  have hM_χ : Tendsto (fun k ↦ ((χ k : ℝ) + 1) / 2) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hχ.tendsto_atTop).atTop_add
      tendsto_const_nhds).atTop_div_const (by norm_num)
  have hpen_tend := ((continuous_tnlpPenalty hP xStar).tendsto xBar).comp hxBar_tend
  have hrhs_tend : Tendsto (fun k ↦ (P.obj xStar - P.obj (xSeq (χ k))) / (((χ k : ℝ) + 1) / 2))
      atTop (𝓝 0) :=
    (tendsto_const_nhds.sub ((hP.continuous_obj.tendsto xBar).comp hxBar_tend)).div_atTop hM_χ
  have hpen_bound : ∀ k, P.tnlpPenalty xStar (xSeq (χ k)) ≤
      (P.obj xStar - P.obj (xSeq (χ k))) / (((χ k : ℝ) + 1) / 2) := fun k ↦ by
    rw [le_div_iff₀ (half_pos (hM_pos k)), mul_comm]
    linarith [hpen_le (χ k), show (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖xSeq (χ k) - xStar‖ ^ 2 by positivity]
  have hxBar_tnlp : P.IsTNLPFeasible xStar xBar := P.tnlpPenalty_eq_zero_iff.1 (le_antisymm
    (le_of_tendsto_of_tendsto hpen_tend hrhs_tend (Eventually.of_forall hpen_bound))
    (P.tnlpPenalty_nonneg xStar xBar))
  have hobj_seq_le : ∀ k, P.obj (xSeq (χ k)) + (1 / 2 : ℝ) * ‖xSeq (χ k) - xStar‖ ^ 2 ≤
      P.obj xStar := fun k ↦ by
    linarith [hpen_le (χ k),
      mul_nonneg (half_pos (hM_pos k)).le (P.tnlpPenalty_nonneg xStar (xSeq (χ k)))]
  have hobj_bar_tend : Tendsto
      (fun k ↦ P.obj (xSeq (χ k)) + (1 / 2 : ℝ) * ‖xSeq (χ k) - xStar‖ ^ 2)
      atTop (𝓝 (P.obj xBar + (1 / 2 : ℝ) * ‖xBar - xStar‖ ^ 2)) :=
    ((hP.continuous_obj.tendsto xBar).comp hxBar_tend).add
      (tendsto_const_nhds.mul (((hxBar_tend.sub tendsto_const_nhds).norm).pow 2))
  have hxBar_eq : xBar = xStar := huniq xBar hxBar_mem hxBar_tnlp
    (le_of_tendsto hobj_bar_tend (Eventually.of_forall hobj_seq_le))
  rw [hxBar_eq] at hxBar_tend
  have hdist_tend : Tendsto (fun k ↦ dist (xSeq (χ k)) xStar) atTop (𝓝 0) := by
    rw [← dist_self xStar]; exact hxBar_tend.dist (tendsto_const_nhds (x := xStar))
  linarith [ge_of_tendsto hdist_tend (Eventually.of_forall fun k ↦ hφ_dist (ψ k))]

/-- Every local minimizer `xStar` of a $C^1$ cardinality-constrained optimization problem `P` is a
CC-PAM-stationary point of `P` without any constraint qualification. -/
theorem IsLocalMin.isCCPAMStationary {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    {xStar : EuclideanSpace ℝ (Fin n)} (hmin : P.IsLocalMin xStar) :
    P.IsCCPAMStationary xStar := by
  have hfeas : P.IsFeasible xStar := hmin.1
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hmin.isLocalMinOn_tnlpFeasibleSet
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have huniq : ∀ x ∈ Metric.closedBall xStar ε, P.IsTNLPFeasible xStar x →
      P.obj x + (1 / 2 : ℝ) * ‖x - xStar‖ ^ 2 ≤ P.obj xStar → x = xStar := by
    intro x hx_ball hx_tnlp hle
    have hx_lt_δ : dist x xStar < δ :=
      (Metric.mem_closedBall.1 hx_ball).trans_lt (half_lt_self hδ_pos)
    have hobj_ge : P.obj xStar ≤ P.obj x :=
      hδ_sub ⟨Metric.mem_ball.2 hx_lt_δ, P.mem_tnlpFeasibleSet_iff.2 hx_tnlp⟩
    exact sub_eq_zero.1 (norm_eq_zero.1
      (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _))))
  let M : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hM_pos : ∀ k, 0 < M k := fun _ ↦ by dsimp only [M]; positivity
  let Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦
    P.obj x + (1 / 2 : ℝ) * ‖x - xStar‖ ^ 2 + (M k / 2) * P.tnlpPenalty xStar x
  have hΦ_cont : ∀ k, Continuous (Φ k) := fun _ ↦
    (hP.continuous_obj.add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))).add
      (continuous_const.mul (continuous_tnlpPenalty hP xStar))
  have hxStar_mem : xStar ∈ Metric.closedBall xStar ε := Metric.mem_closedBall_self hε_pos.le
  choose xSeq hxSeq_mem hxSeq_min using fun k ↦
    (isCompact_closedBall xStar ε).exists_isMinOn ⟨xStar, hxStar_mem⟩ (hΦ_cont k).continuousOn
  have hpen_le : ∀ k, Φ k (xSeq k) ≤ P.obj xStar := fun k ↦
    (hxSeq_min k hxStar_mem).trans_eq
      (by simp [Φ, P.tnlpPenalty_eq_zero_iff.2 hfeas.isTNLPFeasible_self])
  have hxSeq_tend : Tendsto xSeq atTop (𝓝 xStar) :=
    tendsto_tnlpPenalized_seq hP huniq hxSeq_mem hpen_le
  let lamSeq : ℕ → EuclideanSpace ℝ (Fin m) :=
    fun k ↦ WithLp.toLp 2 fun i ↦ M k * max (P.ineqCon i (xSeq k)) 0
  let muSeq : ℕ → EuclideanSpace ℝ (Fin p) :=
    fun k ↦ WithLp.toLp 2 fun j ↦ M k * P.eqCon j (xSeq k)
  let gamSeq : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ WithLp.toLp 2 fun l ↦ if l ∈ zeroSupport xStar then M k * xSeq k l else 0
  have hev_grad : ∀ᶠ k in atTop,
      ∇ P.obj (xSeq k) + P.gradCombo (xSeq k) (lamSeq k) (muSeq k) + gamSeq k =
        xStar - xSeq k := by
    filter_upwards [hxSeq_tend.eventually (Metric.ball_mem_nhds xStar hε_pos)] with k hk_ball
    have hloc_k : _root_.IsLocalMin (Φ k) (xSeq k) := (hxSeq_min k).isLocalMin
      (mem_nhds_iff.2 ⟨Metric.ball xStar ε, Metric.ball_subset_closedBall,
        Metric.isOpen_ball, hk_ball⟩)
    have hgrad_Φ := hasGradientAt_add
      (hasGradientAt_add (hP.differentiable_obj (xSeq k)).hasGradientAt
        (hasGradientAt_half_norm_sub_sq xStar (xSeq k)))
      (hasGradientAt_scaled_tnlpPenalty hP xStar (xSeq k) (M k))
    have hzero := eq_zero_of_isLocalMin_of_hasGradientAt hloc_k hgrad_Φ
    ext l; have hl := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z l) hzero
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at hl ⊢; linarith
  have hgrad_tend : Tendsto
      (fun k ↦ ∇ P.obj (xSeq k) + P.gradCombo (xSeq k) (lamSeq k) (muSeq k) + gamSeq k)
      atTop (𝓝 0) :=
    (show Tendsto (fun k ↦ xStar - xSeq k) atTop (𝓝 0) by
      simpa using (tendsto_const_nhds (x := xStar)).sub hxSeq_tend).congr'
      (hev_grad.mono fun _ hk ↦ hk.symm)
  have hev_inact : ∀ᶠ k in atTop, ∀ i, i ∉ P.activeIneq xStar → lamSeq k i = 0 :=
    eventually_all.2 fun i ↦ by
      by_cases hi : i ∈ P.activeIneq xStar
      · exact Eventually.of_forall fun _ hnot ↦ absurd hi hnot
      · have hlt : P.ineqCon i xStar < 0 := hfeas.ineqCon_lt_zero_of_notMem_activeIneq hi
        have htend : Tendsto (fun k ↦ P.ineqCon i (xSeq k)) atTop (𝓝 (P.ineqCon i xStar)) :=
          ((hP.continuous_ineqCon i).tendsto xStar).comp hxSeq_tend
        filter_upwards [(tendsto_order.1 htend).2 0 hlt] with k hk_neg _
        change M k * max (P.ineqCon i (xSeq k)) 0 = 0; rw [max_eq_right hk_neg.le, mul_zero]
  refine isCCPAMStationary_of_eventually hfeas hxSeq_tend hgrad_tend
    (Eventually.of_forall fun k i ↦ mul_nonneg (hM_pos k).le (le_max_right _ _)) hev_inact
    (Eventually.of_forall fun k l hl ↦ by
      change (if l ∈ zeroSupport xStar then M k * xSeq k l else 0) = 0
      simp [notMem_zeroSupport_iff.2 hl])
    (fun ε hε ↦ Eventually.of_forall fun k ↦ ⟨fun i hgt ↦ ?_, fun j hgt ↦ ?_, fun l hgt ↦ ?_⟩)
  · have hpi := multiplierSupNorm_pos (lamSeq k) (muSeq k) (gamSeq k)
    have hlam_pos : 0 < lamSeq k i := (div_pos_iff_of_pos_right hpi).1 (hε.trans hgt)
    have hg_pos : 0 < P.ineqCon i (xSeq k) := by
      by_contra hg_np
      have hzero : lamSeq k i = 0 := by
        change M k * max (P.ineqCon i (xSeq k)) 0 = 0
        rw [max_eq_right (le_of_not_gt hg_np), mul_zero]
      linarith
    exact mul_pos hlam_pos hg_pos
  · have hpi := multiplierSupNorm_pos (lamSeq k) (muSeq k) (gamSeq k)
    have hmu_ne : muSeq k j ≠ 0 := abs_pos.1 ((div_pos_iff_of_pos_right hpi).1 (hε.trans hgt))
    have hh_ne : P.eqCon j (xSeq k) ≠ 0 := fun hh0 ↦ hmu_ne (by simp [muSeq, hh0])
    change 0 < (M k * P.eqCon j (xSeq k)) * P.eqCon j (xSeq k)
    nlinarith [hM_pos k, mul_self_pos.2 hh_ne]
  · have hpi := multiplierSupNorm_pos (lamSeq k) (muSeq k) (gamSeq k)
    have hgam_ne : gamSeq k l ≠ 0 := abs_pos.1 ((div_pos_iff_of_pos_right hpi).1 (hε.trans hgt))
    have hl_supp : l ∈ zeroSupport xStar := by
      by_contra hnot; exact hgam_ne (by simp [gamSeq, hnot])
    have hxl_ne : xSeq k l ≠ 0 := fun hx0 ↦ hgam_ne (by simp [gamSeq, hl_supp, hx0])
    have hg_eq : gamSeq k l = M k * xSeq k l := by simp [gamSeq, hl_supp]
    rw [hg_eq]; nlinarith [hM_pos k, mul_self_pos.2 hxl_ne]

end LocalMinNecessity

end CardinalityProgram

/-! ### 4. Non-Sufficiency of CC-PAM-Stationarity for Local Optimality -/

section NonSufficiencyExample

/-- Two-variable smooth CCOP `min (1/2) * ((x_0 - 1)^2 + (x_1 - 1)^2)` subject to `‖x‖_0 ≤ 1`,
showing that `IsCCPAMStationary` is not sufficient for `IsLocalMin`. -/
noncomputable def exam2Program : CardinalityProgram 2 0 0 where
  obj := fun x ↦ (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2)
  ineqCon := Fin.elim0
  eqCon := Fin.elim0
  sparsityBound := 1
theorem exam2Program_def : exam2Program =
    { obj := fun x ↦ (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2)
      ineqCon := Fin.elim0, eqCon := Fin.elim0, sparsityBound := 1 } := rfl
@[simp, grind =] theorem exam2Program_obj (x : EuclideanSpace ℝ (Fin 2)) :
    exam2Program.obj x = (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (x 1 - 1) ^ 2) := rfl
@[simp, grind =] theorem exam2Program_sparsityBound : exam2Program.sparsityBound = 1 := rfl

/-- `exam2Program` has $C^1$ objective and constraints. -/
theorem exam2Program_isSmooth : exam2Program.IsSmooth :=
  (CardinalityProgram.isSmooth_iff _).2
    ⟨contDiff_const.mul ((((contDiff_coord 0).sub contDiff_const).pow 2).add
      (((contDiff_coord 1).sub contDiff_const).pow 2)),
     fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩

private lemma exam2Program_isFeasible_of_coord_zero {x : EuclideanSpace ℝ (Fin 2)}
    {i : Fin 2} (hi : x i = 0) : exam2Program.IsFeasible x := by
  rw [CardinalityProgram.isFeasible_iff]
  refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, ?_⟩
  have hcard : 1 ≤ (zeroSupport x).card := Finset.card_pos.2 ⟨i, mem_zeroSupport_iff.2 hi⟩
  have hpart := card_zeroSupport_add_l0Card x
  simp only [exam2Program_sparsityBound]; omega

private lemma exam2Program_coord_zero_of_isFeasible {x : EuclideanSpace ℝ (Fin 2)}
    (hx : exam2Program.IsFeasible x) : x 0 = 0 ∨ x 1 = 0 := by
  by_contra hnot; push Not at hnot
  have hsub : Finset.univ ⊆ nonzeroSupport x := fun i _ ↦ by
    rw [mem_nonzeroSupport_iff]; fin_cases i <;> [exact hnot.1; exact hnot.2]
  have hcard : 2 ≤ l0Card x := by rw [l0Card_def]; simpa using Finset.card_le_card hsub
  have hsp := hx.2.2; simp only [exam2Program_sparsityBound] at hsp; omega

/-- A vector `x` is a global minimizer of `exam2Program` if and only if `x = basisVec 0` or
`x = basisVec 1`. -/
theorem exam2Program_isGlobalMin_iff {x : EuclideanSpace ℝ (Fin 2)} :
    exam2Program.IsGlobalMin x ↔ x = basisVec 0 ∨ x = basisVec 1 := by
  rw [CardinalityProgram.isGlobalMin_iff]
  have hb0 : exam2Program.IsFeasible (basisVec 0) :=
    exam2Program_isFeasible_of_coord_zero (i := 1) (by simp)
  have hb1 : exam2Program.IsFeasible (basisVec 1) :=
    exam2Program_isFeasible_of_coord_zero (i := 0) (by simp)
  constructor
  · rintro ⟨hx_feas, hmin⟩
    have hle : exam2Program.obj x ≤ exam2Program.obj (basisVec 0) :=
      hmin (exam2Program.mem_feasibleSet_iff.2 hb0)
    have hobj_b0 : exam2Program.obj (basisVec 0) = 1 / 2 := by norm_num [exam2Program_obj]
    rw [hobj_b0, exam2Program_obj] at hle
    rcases exam2Program_coord_zero_of_isFeasible hx_feas with hx0 | hx1
    · right; have hx1 : x 1 = 1 := by nlinarith [sq_nonneg (x 1 - 1)]
      ext i; fin_cases i <;> simp [hx0, hx1]
    · left; have hx0 : x 0 = 1 := by nlinarith [sq_nonneg (x 0 - 1)]
      ext i; fin_cases i <;> simp [hx0, hx1]
  · rintro (rfl | rfl)
    · refine ⟨hb0, fun y hy ↦ ?_⟩
      change exam2Program.obj (basisVec 0) ≤ exam2Program.obj y
      have hobj_b0 : exam2Program.obj (basisVec 0) = 1 / 2 := by norm_num [exam2Program_obj]
      rw [hobj_b0, exam2Program_obj]
      rcases exam2Program_coord_zero_of_isFeasible (exam2Program.mem_feasibleSet_iff.1 hy) with
        hy0 | hy1
      · rw [hy0]; nlinarith [sq_nonneg (y 1 - 1)]
      · rw [hy1]; nlinarith [sq_nonneg (y 0 - 1)]
    · refine ⟨hb1, fun y hy ↦ ?_⟩
      change exam2Program.obj (basisVec 1) ≤ exam2Program.obj y
      have hobj_b1 : exam2Program.obj (basisVec 1) = 1 / 2 := by norm_num [exam2Program_obj]
      rw [hobj_b1, exam2Program_obj]
      rcases exam2Program_coord_zero_of_isFeasible (exam2Program.mem_feasibleSet_iff.1 hy) with
        hy0 | hy1
      · rw [hy0]; nlinarith [sq_nonneg (y 1 - 1)]
      · rw [hy1]; nlinarith [sq_nonneg (y 0 - 1)]

private lemma gradient_exam2_obj (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ exam2Program.obj x = (x 0 - 1) • basisVec 0 + (x 1 - 1) • basisVec 1 := by
  have hsum : exam2Program.obj = fun y ↦
      (1 / 2 : ℝ) * (y 0 - 1) ^ 2 + (1 / 2 : ℝ) * (y 1 - 1) ^ 2 := by
    ext y; simp only [exam2Program_obj]; ring
  rw [hsum]
  exact (hasGradientAt_add (hasGradientAt_half_coord_sub_sq 0 1 x)
    (hasGradientAt_half_coord_sub_sq 1 1 x)).gradient

/-- The origin `0` is a CC-PAM-stationary point of `exam2Program`, witnessed by
`x^k = (1 / (k + 1), 1 / (k + 1))` and `gam^k = (1 - 1 / (k + 1), 1 - 1 / (k + 1))`. -/
theorem exam2Program_isCCPAMStationary_zero : exam2Program.IsCCPAMStationary 0 := by
  rw [CardinalityProgram.isCCPAMStationary_iff]
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 fun _ ↦ 1 / ((k : ℝ) + 1)
  let lamSeq : ℕ → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
  let muSeq : ℕ → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
  let gamSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 fun _ ↦ 1 - 1 / ((k : ℝ) + 1)
  refine ⟨exam2Program_isFeasible_of_coord_zero (i := 0) (by simp),
    xSeq, lamSeq, muSeq, gamSeq, ?_⟩
  rw [CardinalityProgram.isCCPAMSequence_iff, CardinalityProgram.isCCAMSequence_iff]
  refine ⟨⟨fun _ i ↦ Fin.elim0 i, tendsto_euclideanSpace_of_coord fun _ ↦ ?_, ?_,
    fun _ i ↦ Fin.elim0 i, fun _ _ hl ↦ by simp at hl⟩, fun _ _ ↦ ?_⟩
  · change Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0)
    exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  · have hzero : ∀ k, ∇ exam2Program.obj (xSeq k) +
        exam2Program.gradCombo (xSeq k) (lamSeq k) (muSeq k) + gamSeq k = 0 := fun k ↦ by
      rw [gradient_exam2_obj, CardinalityProgram.gradCombo_def]; ext l; fin_cases l <;>
        simp [xSeq, gamSeq]
    simp [hzero]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk1
    refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun _ _ ↦ ?_⟩
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.one_le_cast (α := ℝ).2 hk1]
    exact mul_pos (sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))) (by positivity)

/-- The origin `0` is NOT a local minimizer of `exam2Program`: moving slightly along the first
coordinate axis strictly decreases the objective while preserving `‖x‖_0 ≤ 1`. -/
theorem not_exam2Program_isLocalMin_zero : ¬ exam2Program.IsLocalMin 0 := by
  rw [CardinalityProgram.isLocalMin_iff]
  rintro ⟨-, hloc⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hloc
  let t : ℝ := min (δ / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) zero_lt_one
  have ht_le_one : t ≤ 1 := min_le_right _ _
  let y : EuclideanSpace ℝ (Fin 2) := t • basisVec 0
  have hy_feas : y ∈ exam2Program.feasibleSet :=
    exam2Program.mem_feasibleSet_iff.2
      (exam2Program_isFeasible_of_coord_zero (i := 1) (by simp [y]))
  have hy_sq : ‖y‖ ^ 2 = t ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [y]
  have ht_lt : t < δ := (min_le_left (δ / 2) 1).trans_lt (half_lt_self hδ_pos)
  have hy_dist : dist y 0 < δ := by rw [dist_zero_right]; nlinarith [norm_nonneg y]
  have hge : exam2Program.obj 0 ≤ exam2Program.obj y := hδ_sub ⟨Metric.mem_ball.2 hy_dist, hy_feas⟩
  have hobj0 : exam2Program.obj 0 = 1 := by norm_num [exam2Program_obj]
  have hobj_y : exam2Program.obj y = (1 / 2 : ℝ) * ((t - 1) ^ 2 + 1) := by
    simp [exam2Program_obj, y]
  rw [hobj0, hobj_y] at hge; nlinarith

/-- Existence of a $C^1$ cardinality-constrained optimization problem and a CC-PAM-stationary point
that is NOT a local minimizer. -/
theorem exists_isCCPAMStationary_not_isLocalMin :
    ∃ (P : CardinalityProgram 2 0 0) (xStar : EuclideanSpace ℝ (Fin 2)),
      P.IsSmooth ∧ P.IsCCPAMStationary xStar ∧ ¬ P.IsLocalMin xStar :=
  ⟨exam2Program, 0, exam2Program_isSmooth, exam2Program_isCCPAMStationary_zero,
    not_exam2Program_isLocalMin_zero⟩

end NonSufficiencyExample

end Papers.arxiv_2110_01220

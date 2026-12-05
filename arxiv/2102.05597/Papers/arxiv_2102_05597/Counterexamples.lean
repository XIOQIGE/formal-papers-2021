module

/- Source paper attribution (adapted work):
   Adapted from Justin Salez (https://arxiv.org/abs/2102.05597); copyright (c) 2021 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2102_05597.Curvature
public import Papers.arxiv_2102_05597.EntropicCutoff

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Counterexample to the Unguarded Entropic Cutoff-Time Characterization

Constructs a sequence of reversible, transitive, irreducible, non-negatively curved finite-state
Markov chains on $(\mathbb{Z}/2\mathbb{Z})^{d_n} \times (\mathbb{Z}/M_n\mathbb{Z})$ with
$d_n = (n + 2)^2$ and $M_n = 2^{(n + 2)^3}$ demonstrating that the unguarded concluding clause
("Moreover, $\mathrm{t}_{\mathrm{mix}}(\varepsilon) \sim t$ where $t$ solves
$\mathrm{d}_{\mathrm{KL}}^\star(t) \asymp 1 + \sqrt{\mathscr{V}_{\mathrm{KL}}^\star(t)}$") of
`\label{th:cutoff}` in Justin Salez, *Cutoff for non-negatively curved Markov chains*
(`arXiv:2102.05597v2`) requires varentropy concentration at the candidate time $t$ itself (as
formalized in `tendsto_div_ctmcMixingTime_one_of_maxRelEntropy_asymp`).

At $t_n = 2\log 2$, the chain satisfies entropic concentration and cutoff at scale
$\mathrm{t}_{\mathrm{mix}}^{(n)}(\varepsilon) \sim d_n \log d_n$, yet
$\mathrm{d}_{\mathrm{KL}}^\star(t_n) / (1 + \sqrt{\mathscr{V}_{\mathrm{KL}}^\star(t_n)}) \to 1$
while $t_n / \mathrm{t}_{\mathrm{mix}}^{(n)}(\varepsilon) \to 0$ for every $\varepsilon \in (0, 1)$.

## Main declarations

* Definitions: `counterexampleDim`, `counterexampleMod`, `CounterexampleState`,
  `hypercubeResampleMatrix`, `productResampleMatrix`, `cutoffTimeCounterexampleMatrix`,
  `cutoffTimeCounterexampleStationary`, `cutoffTimeCounterexampleTime`.
* Theorems: `three_le_card_counterexampleState`,
  `isStochasticMatrix_cutoffTimeCounterexampleMatrix`,
  `hasSymmSupport_cutoffTimeCounterexampleMatrix`, `isIrreducible_cutoffTimeCounterexampleMatrix`,
  `isProbDist_cutoffTimeCounterexampleStationary`,
  `isStationaryMeasure_cutoffTimeCounterexampleMatrix`,
  `isReversibleMeasure_cutoffTimeCounterexampleMatrix`,
  `hasOllivierRicciLowerBound_zero_cutoffTimeCounterexampleMatrix`,
  `hasNonnegCurvature_cutoffTimeCounterexampleMatrix`,
  `relaxTime_cutoffTimeCounterexampleMatrix_le`, `cutoffTimeCounterexampleTime_pos`,
  `entropic_concentration_cutoffTimeCounterexampleMatrix`,
  `hasRatioCutoff_cutoffTimeCounterexampleMatrix`, `hasContCutoff_cutoffTimeCounterexampleMatrix`,
  `tendsto_maxRelEntropy_div_one_add_sqrt_cutoffTimeCounterexample`,
  `tendsto_cutoffTimeCounterexampleTime_div_ctmcMixingTime_zero`,
  `not_tendsto_cutoffTimeCounterexampleTime_div_ctmcMixingTime_one`.

## Source correspondence

Compiled source: `draft.tex` (`arXiv:2102.05597v2`), Section 2.1,
Theorem `\label{th:cutoff}` (concluding "Moreover" clause).
-/

@[expose] public section

namespace Papers.arxiv_2102_05597

open Matrix
open scoped BigOperators Matrix Topology ProbabilityTheory
open Filter Finset ProbabilityTheory

/-! ### 1. Product resampling Markov chain and basic structural properties -/

section ProductResampleChain

/-- Hypercube dimension $d_n = (n + 2)^2$ in the cutoff-time counterexample family. -/
def counterexampleDim (n : ℕ) : ℕ := (n + 2) ^ 2

/-- Complete-graph factor size $M_n = 2^{(n + 2)^3}$ in the cutoff-time counterexample family. -/
def counterexampleMod (n : ℕ) : ℕ := 2 ^ ((n + 2) ^ 3)

/-- Positivity of `counterexampleMod n`. -/
instance instNeZeroCounterexampleMod (n : ℕ) : NeZero (counterexampleMod n) :=
  ⟨pow_ne_zero _ two_ne_zero⟩

/-- Product abelian group state space
$(\mathbb{Z}/2\mathbb{Z})^{d_n} \times (\mathbb{Z}/M_n\mathbb{Z})$. -/
abbrev CounterexampleState (n : ℕ) : Type :=
  (Fin (counterexampleDim n) → ZMod 2) × ZMod (counterexampleMod n)

/-- Lazy coordinate-resampling transition matrix on $(\mathbb{Z}/2\mathbb{Z})^d$. -/
noncomputable def hypercubeResampleMatrix (d : ℕ) : Matrix (Fin d → ZMod 2) (Fin d → ZMod 2) ℝ :=
  fun u v ↦ (2 * (d : ℝ))⁻¹ * ∑ i : Fin d, if ∀ j : Fin d, j ≠ i → u j = v j then (1 : ℝ) else 0

/-- Product resampling transition matrix on
$(\mathbb{Z}/2\mathbb{Z})^d \times (\mathbb{Z}/M\mathbb{Z})$. -/
noncomputable def productResampleMatrix (d M : ℕ) :
    Matrix ((Fin d → ZMod 2) × ZMod M) ((Fin d → ZMod 2) × ZMod M) ℝ := fun x y ↦
    (1 / 2 : ℝ) * (if x.2 = y.2 then hypercubeResampleMatrix d x.1 y.1 else 0) +
      (1 / 2 : ℝ) * (if x.1 = y.1 then (M : ℝ)⁻¹ else 0)

/-- Sequence of transition matrices for the cutoff-time counterexample. -/
noncomputable def cutoffTimeCounterexampleMatrix (n : ℕ) :
    Matrix (CounterexampleState n) (CounterexampleState n) ℝ :=
  productResampleMatrix (counterexampleDim n) (counterexampleMod n)

/-- Uniform stationary distribution on `CounterexampleState n`. -/
noncomputable def cutoffTimeCounterexampleStationary (n : ℕ) : CounterexampleState n → ℝ :=
  fun _ ↦ (Fintype.card (CounterexampleState n) : ℝ)⁻¹

/-- Candidate time sequence $t_n = 2 \log 2$ solving
$\mathrm{d}_{\mathrm{KL}}^\star(t_n) \sim 1 + \sqrt{\mathscr{V}_{\mathrm{KL}}^\star(t_n)}$
while $t_n \ll \mathrm{t}_{\mathrm{mix}}^{(n)}(\varepsilon)$. -/
noncomputable def cutoffTimeCounterexampleTime (_n : ℕ) : ℝ := 2 * Real.log 2
private lemma hypercubeResampleMatrix_nonneg (d : ℕ) (u v : Fin d → ZMod 2) :
    0 ≤ hypercubeResampleMatrix d u v := mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
private lemma hypercubeResampleMatrix_symm (d : ℕ) (u v : Fin d → ZMod 2) :
    hypercubeResampleMatrix d u v = hypercubeResampleMatrix d v u := by
  simp only [hypercubeResampleMatrix]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by simp only [eq_comm (a := u _)])
private lemma hypercubeResampleMatrix_translate (d : ℕ) (u v w : Fin d → ZMod 2) :
    hypercubeResampleMatrix d (u + w) (v + w) = hypercubeResampleMatrix d u v := by
  simp only [hypercubeResampleMatrix, Pi.add_apply, add_left_inj]
private lemma sum_ite_eq_except (d : ℕ) (u : Fin d → ZMod 2) (i : Fin d)
    (g : (Fin d → ZMod 2) → ℝ) :
    (∑ v : Fin d → ZMod 2, if ∀ j : Fin d, j ≠ i → u j = v j then g v else 0) =
      ∑ c : ZMod 2, g (Function.update u i c) := by
  classical rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun v _ ↦ v i) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro v₁ hv₁ v₂ hv₂ heq; ext j; by_cases hji : j = i
    · subst hji; exact heq
    · rw [← (Finset.mem_filter.mp hv₁).2 j hji, ← (Finset.mem_filter.mp hv₂).2 j hji]
  · intro c _; exact ⟨Function.update u i c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun j hj ↦ by simp [Function.update_of_ne hj]⟩, by simp⟩
  · intro v hv; congr 1; ext j; by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, (Finset.mem_filter.mp hv).2 j hji]
private lemma isStochasticMatrix_hypercubeResampleMatrix {d : ℕ} (hd : 0 < d) :
    IsStochasticMatrix (hypercubeResampleMatrix d) := by
  refine ⟨hypercubeResampleMatrix_nonneg d, fun u ↦ ?_⟩
  simp only [hypercubeResampleMatrix, ← Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [fun i : Fin d ↦ show
    (∑ v : Fin d → ZMod 2, if ∀ j : Fin d, j ≠ i → u j = v j then (1 : ℝ) else 0) = 2 by
    rw [sum_ite_eq_except]; simp [ZMod.card], Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hd.ne']
private lemma productResampleMatrix_symm (d M : ℕ) (x y : (Fin d → ZMod 2) × ZMod M) :
    productResampleMatrix d M x y = productResampleMatrix d M y x := by
  simp only [productResampleMatrix, eq_comm (a := x.2), eq_comm (a := x.1),
    hypercubeResampleMatrix_symm]
private lemma productResampleMatrix_translate (d M : ℕ) (x y z : (Fin d → ZMod 2) × ZMod M) :
    productResampleMatrix d M (x + z) (y + z) = productResampleMatrix d M x y := by
  simp only [productResampleMatrix, Prod.fst_add, Prod.snd_add, add_left_inj,
    hypercubeResampleMatrix_translate]
private lemma isStochasticMatrix_productResampleMatrix {d M : ℕ} [NeZero M] (hd : 0 < d) :
    IsStochasticMatrix (productResampleMatrix d M) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  refine ⟨fun x y ↦ add_nonneg (mul_nonneg (by norm_num) ?_)
    (mul_nonneg (by norm_num) ?_), fun x ↦ ?_⟩
  · split_ifs; exacts [hypercubeResampleMatrix_nonneg d x.1 y.1, le_rfl]
  · split_ifs; exacts [inv_nonneg.mpr hM_pos.le, le_rfl]
  · simp only [productResampleMatrix, Finset.sum_add_distrib, Fintype.sum_prod_type]
    have h1 : (∑ u : Fin d → ZMod 2, ∑ b : ZMod M,
        (1 / 2 : ℝ) * if x.2 = b then hypercubeResampleMatrix d x.1 u else 0) = 1 / 2 := by
      simp_rw [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [(isStochasticMatrix_hypercubeResampleMatrix hd).row_sum x.1, mul_one]
    have h2 : (∑ u : Fin d → ZMod 2, ∑ b : ZMod M,
        (1 / 2 : ℝ) * if x.1 = u then (M : ℝ)⁻¹ else 0) = 1 / 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      field_simp [hM_pos.ne']
    rw [h1, h2]; norm_num
private lemma productResampleMatrix_update_pos {d M : ℕ} (hd : 0 < d)
    (u : Fin d → ZMod 2) (i : Fin d) (c : ZMod 2) (a : ZMod M) :
    0 < productResampleMatrix d M (u, a) (Function.update u i c, a) := by
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hsum_ge : (1 : ℝ) ≤ ∑ k : Fin d,
      if ∀ j : Fin d, j ≠ k → u j = Function.update u i c j then (1 : ℝ) else 0 := by
    have h1 : (1 : ℝ) = if ∀ j : Fin d, j ≠ i → u j = Function.update u i c j then (1 : ℝ) else 0 :=
      (ite_eq_left_iff.mpr fun h ↦ absurd (fun j hj ↦ by rw [Function.update_of_ne hj]) h).symm
    exact h1.trans_le (Finset.single_le_sum
      (f := fun k : Fin d ↦
        if ∀ j : Fin d, j ≠ k → u j = Function.update u i c j then (1 : ℝ) else 0)
      (fun k _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i))
  have hhyp : 0 < hypercubeResampleMatrix d u (Function.update u i c) :=
    mul_pos (inv_pos.mpr hd_pos) (lt_of_lt_of_le zero_lt_one hsum_ge)
  have h2_nn : 0 ≤ if u = Function.update u i c then (M : ℝ)⁻¹ else 0 := by split_ifs <;> positivity
  simp only [productResampleMatrix, ite_true]; linarith
private lemma productResampleMatrix_second_pos {d M : ℕ} [NeZero M]
    (u : Fin d → ZMod 2) (a b : ZMod M) : 0 < productResampleMatrix d M (u, a) (u, b) := by
  have hM : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M))
  have h1_nn : 0 ≤ if a = b then hypercubeResampleMatrix d u u else 0 := by
    split_ifs; exacts [hypercubeResampleMatrix_nonneg d u u, le_rfl]
  simp only [productResampleMatrix, ite_true]; linarith
private lemma isIrreducible_productResampleMatrix {d M : ℕ} [NeZero M] (hd : 0 < d) :
    (productResampleMatrix d M).IsIrreducible := by
  refine ⟨(isStochasticMatrix_productResampleMatrix hd).nonneg, ?_⟩
  let _ : Quiver ((Fin d → ZMod 2) × ZMod M) := (productResampleMatrix d M).toQuiver
  intro x y
  have hbit : ∀ (k : ℕ) (hk : k ≤ d) (u v : Fin d → ZMod 2) (b : ZMod M),
      (∀ i : Fin d, k ≤ i.1 → u i = v i) → Nonempty (Quiver.Path (u, b) (v, b)) := by
    intro k; induction k with
    | zero => intro _ u v b huv; have heq : u = v := funext fun i ↦ huv i (Nat.zero_le _)
              subst heq; exact ⟨Quiver.Path.nil⟩
    | succ k ih =>
      intro hk u v b huv
      let i₀ : Fin d := ⟨k, hk⟩; let u' : Fin d → ZMod 2 := Function.update u i₀ (v i₀)
      obtain ⟨p⟩ := ih (Nat.le_of_succ_le hk) u' v b fun j hj ↦ by
        by_cases hjk : j.1 = k
        · subst hjk; simp [u', i₀]
        · dsimp only [u']; rw [Function.update_of_ne (fun h ↦ hjk (congrArg Fin.val h))]
          exact huv j (by omega)
      exact ⟨(Quiver.Hom.toPath (PLift.up (productResampleMatrix_update_pos hd u i₀ (v i₀) b) :
        (u, b) ⟶ (u', b))).comp p⟩
  obtain ⟨p⟩ := hbit d le_rfl x.1 y.1 y.2 fun i hi ↦ absurd hi (not_le.mpr i.2)
  exact ⟨(Quiver.Hom.toPath (PLift.up (productResampleMatrix_second_pos x.1 x.2 y.2) :
    x ⟶ (x.1, y.2))).comp p, by rw [Quiver.Path.length_comp, Quiver.Path.length_toPath]; omega⟩
private lemma counterexampleDim_pos (n : ℕ) : 0 < counterexampleDim n := by
  rw [counterexampleDim]; positivity
private lemma card_counterexampleState (n : ℕ) :
    Fintype.card (CounterexampleState n) = 2 ^ counterexampleDim n * counterexampleMod n := by
  change Fintype.card ((Fin (counterexampleDim n) → ZMod 2) × ZMod (counterexampleMod n)) = _
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin]

/-- Each state space `CounterexampleState n` has at least $3$ states. -/
theorem three_le_card_counterexampleState (n : ℕ) : 3 ≤ Fintype.card (CounterexampleState n) := by
  rw [card_counterexampleState, counterexampleDim, counterexampleMod]
  have h1 : 1 ≤ 2 ^ (n + 2) ^ 2 := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 8 ≤ (n + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 3)
  have h3 : 256 ≤ 2 ^ (n + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h2)
  nlinarith

/-- Each transition matrix `cutoffTimeCounterexampleMatrix n` is row-stochastic. -/
theorem isStochasticMatrix_cutoffTimeCounterexampleMatrix (n : ℕ) :
    IsStochasticMatrix (cutoffTimeCounterexampleMatrix n) :=
  isStochasticMatrix_productResampleMatrix (counterexampleDim_pos n)

/-- Each transition matrix `cutoffTimeCounterexampleMatrix n` has symmetric positive support. -/
theorem hasSymmSupport_cutoffTimeCounterexampleMatrix (n : ℕ) :
    (HasSymmSupport (cutoffTimeCounterexampleMatrix n)) := fun x y ↦ by
  rw [cutoffTimeCounterexampleMatrix, productResampleMatrix_symm]

/-- Each transition matrix `cutoffTimeCounterexampleMatrix n` is irreducible. -/
theorem isIrreducible_cutoffTimeCounterexampleMatrix (n : ℕ) :
    (cutoffTimeCounterexampleMatrix n).IsIrreducible :=
  isIrreducible_productResampleMatrix (counterexampleDim_pos n)

/-- The uniform distribution `cutoffTimeCounterexampleStationary n` is a probability law. -/
theorem isProbDist_cutoffTimeCounterexampleStationary (n : ℕ) :
    IsProbDist (cutoffTimeCounterexampleStationary n) := by
  have hpos : (0 : ℝ) < (Fintype.card (CounterexampleState n) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (three_le_card_counterexampleState n))
  refine ⟨fun _ ↦ inv_nonneg.mpr hpos.le, ?_⟩
  change ∑ _ : CounterexampleState n, (Fintype.card (CounterexampleState n) : ℝ)⁻¹ = 1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']

/-- Each `cutoffTimeCounterexampleMatrix n` is reversible with respect to the uniform law. -/
theorem isReversibleMeasure_cutoffTimeCounterexampleMatrix (n : ℕ) :
    IsReversibleMeasure (cutoffTimeCounterexampleMatrix n)
      (cutoffTimeCounterexampleStationary n) := fun x y ↦ by
  simp only [cutoffTimeCounterexampleStationary, cutoffTimeCounterexampleMatrix,
    productResampleMatrix_symm]

/-- The uniform law is stationary for `cutoffTimeCounterexampleMatrix n`. -/
theorem isStationaryMeasure_cutoffTimeCounterexampleMatrix (n : ℕ) :
    IsStationaryMeasure (cutoffTimeCounterexampleMatrix n)
      (cutoffTimeCounterexampleStationary n) :=
  (isReversibleMeasure_cutoffTimeCounterexampleMatrix n).isStationaryMeasure
    (isStochasticMatrix_cutoffTimeCounterexampleMatrix n)

/-- Each candidate time `cutoffTimeCounterexampleTime n = 2 log 2` is strictly positive. -/
theorem cutoffTimeCounterexampleTime_pos (n : ℕ) : 0 < cutoffTimeCounterexampleTime n :=
  mul_pos (by norm_num) (Real.log_pos one_lt_two)

end ProductResampleChain

/-! ### 2. Exact product heat kernel and non-negative curvature -/

section HeatKernelAndCurvature
private noncomputable def bitKernel (s : ℝ) (a b : ZMod 2) : ℝ :=
  if a = b then (1 + Real.exp (-s)) / 2 else (1 - Real.exp (-s)) / 2
private noncomputable def unifKernel (M : ℕ) (s : ℝ) (a b : ZMod M) : ℝ :=
  if a = b then Real.exp (-s) + (1 - Real.exp (-s)) / (M : ℝ) else (1 - Real.exp (-s)) / (M : ℝ)
private noncomputable def productHeatKernel (d M : ℕ) (t : ℝ) :
    Matrix ((Fin d → ZMod 2) × ZMod M) ((Fin d → ZMod 2) × ZMod M) ℝ := fun x y ↦
    (∏ i : Fin d, bitKernel (t / (2 * (d : ℝ))) (x.1 i) (y.1 i)) * unifKernel M (t / 2) x.2 y.2
private lemma sum_bitKernel (s : ℝ) (b : ZMod 2) : ∑ a : ZMod 2, bitKernel s a b = 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases (by fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl] : b = 0 ∨ b = 1) with rfl | rfl
  · simp [bitKernel, h01.symm]; ring
  · simp [bitKernel, h01]; ring
private lemma sum_unifKernel (M : ℕ) [NeZero M] (s : ℝ) (b : ZMod M) :
    ∑ a : ZMod M, unifKernel M s a b = 1 := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hpt (a : ZMod M) : unifKernel M s a b =
      (if a = b then Real.exp (-s) else 0) + (1 - Real.exp (-s)) / (M : ℝ) := by
    unfold unifKernel; split_ifs <;> ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; field_simp [hM]; ring
private lemma hasDerivAt_bitKernel (s : ℝ) (a b : ZMod 2) :
    HasDerivAt (fun r : ℝ ↦ bitKernel r a b) (1 / 2 - bitKernel s a b) s := by
  unfold bitKernel
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_neg s).exp
  split_ifs
  · exact ((hexp.const_add 1).div_const 2).congr_deriv (by ring)
  · exact ((hexp.const_sub 1).div_const 2).congr_deriv (by ring)
private lemma hasDerivAt_unifKernel (M : ℕ) (s : ℝ) (a b : ZMod M) :
    HasDerivAt (fun r : ℝ ↦ unifKernel M r a b) ((M : ℝ)⁻¹ - unifKernel M s a b) s := by
  unfold unifKernel
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_neg s).exp
  split_ifs
  · exact (hexp.add ((hexp.const_sub 1).div_const (M : ℝ))).congr_deriv (by ring)
  · exact ((hexp.const_sub 1).div_const (M : ℝ)).congr_deriv (by ring)
private lemma hasDerivAt_productHeatKernel {d M : ℕ} [NeZero M] (hd : 0 < d) (t : ℝ)
    (x y : (Fin d → ZMod 2) × ZMod M) :
    HasDerivAt (fun r : ℝ ↦ productHeatKernel d M r x y)
      (((productResampleMatrix d M - 1) * productHeatKernel d M t) x y) t := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; let α : ℝ := (2 * (d : ℝ))⁻¹
  let β : ℝ → Fin d → ℝ := fun r i ↦ bitKernel (r / (2 * (d : ℝ))) (x.1 i) (y.1 i)
  let B : ℝ → (Fin d → ZMod 2) → ℝ :=
    fun r v ↦ ∏ i : Fin d, bitKernel (r / (2 * (d : ℝ))) (v i) (y.1 i)
  have hbit (i : Fin d) : HasDerivAt (fun r : ℝ ↦ β r i) ((1 / 2 - β t i) * α) t := by
    simpa only [Function.comp_def, one_div, β, α] using
      (hasDerivAt_bitKernel (t / (2 * (d : ℝ))) (x.1 i) (y.1 i)).comp t
        ((hasDerivAt_id' t).div_const (2 * (d : ℝ)))
  have hunif : HasDerivAt (fun r : ℝ ↦ unifKernel M (r / 2) x.2 y.2)
      (((M : ℝ)⁻¹ - unifKernel M (t / 2) x.2 y.2) * (1 / 2 : ℝ)) t := by
    simpa only [Function.comp_def, one_div] using
      (hasDerivAt_unifKernel M (t / 2) x.2 y.2).comp t ((hasDerivAt_id' t).div_const (2 : ℝ))
  refine ((HasDerivAt.fun_finsetProd fun i _ ↦ hbit i).mul hunif).congr_deriv ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.sub_apply, Matrix.one_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Fintype.sum_prod_type, productResampleMatrix, add_mul, Finset.sum_add_distrib, smul_eq_mul]
  have hv1 (v : Fin d → ZMod 2) : (∑ b : ZMod M, (1 / 2 : ℝ) *
      (if x.2 = b then hypercubeResampleMatrix d x.1 v else 0) *
        productHeatKernel d M t (v, b) y) =
      ((1 / 2 : ℝ) * hypercubeResampleMatrix d x.1 v * B t v) * unifKernel M (t / 2) x.2 y.2 := by
    rw [Finset.sum_congr rfl fun b _ ↦ show (1 / 2 : ℝ) *
      (if x.2 = b then hypercubeResampleMatrix d x.1 v else 0) * productHeatKernel d M t (v, b) y =
      if x.2 = b then (1 / 2 : ℝ) * hypercubeResampleMatrix d x.1 v *
        productHeatKernel d M t (v, b) y else 0 by split_ifs <;> ring, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true, productHeatKernel, B]; ring
  have hP1 : (∑ v : Fin d → ZMod 2, ∑ b : ZMod M, (1 / 2 : ℝ) *
        (if x.2 = b then hypercubeResampleMatrix d x.1 v else 0) *
          productHeatKernel d M t (v, b) y) =
      (∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, β t j) * ((1 / 2 : ℝ) * α)) *
        unifKernel M (t / 2) x.2 y.2 := by
    rw [Finset.sum_congr rfl fun v _ ↦ hv1 v, ← Finset.sum_mul]; congr 1
    simp_rw [fun v : Fin d → ZMod 2 ↦ show (1 / 2 : ℝ) * hypercubeResampleMatrix d x.1 v * B t v =
      ∑ i : Fin d, if ∀ j : Fin d, j ≠ i → x.1 j = v j then (1 / 2 : ℝ) * α * B t v else 0 by
      dsimp only [hypercubeResampleMatrix, α]
      rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_ite_eq_except d x.1 i (fun v ↦ (1 / 2 : ℝ) * α * B t v)]
    simp_rw [fun c : ZMod 2 ↦ show (1 / 2 : ℝ) * α * B t (Function.update x.1 i c) =
      (∏ j ∈ Finset.univ.erase i, β t j) * ((1 / 2 : ℝ) * α) *
        bitKernel (t / (2 * (d : ℝ))) c (y.1 i) by
      dsimp only [B, β]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        Function.update_self, Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]]; ring,
      ← Finset.mul_sum, sum_bitKernel, mul_one]
  have hP2 : (∑ v : Fin d → ZMod 2, ∑ b : ZMod M, (1 / 2 : ℝ) *
        (if x.1 = v then (M : ℝ)⁻¹ else 0) * productHeatKernel d M t (v, b) y) =
      B t x.1 * ((M : ℝ)⁻¹ * (1 / 2 : ℝ)) := by
    rw [Finset.sum_congr rfl fun v _ ↦ show (∑ b : ZMod M, (1 / 2 : ℝ) *
      (if x.1 = v then (M : ℝ)⁻¹ else 0) * productHeatKernel d M t (v, b) y) =
      if x.1 = v then (1 / 2 : ℝ) * (M : ℝ)⁻¹ * B t v *
        ∑ b : ZMod M, unifKernel M (t / 2) b y.2 else 0 by
      split_ifs with hxv
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by
          simp only [productHeatKernel, B]; ring
      · simp]
    simp [sum_unifKernel]; ring
  have hprod_sum :
      (∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, β t j) * ((1 / 2 : ℝ) * α - β t i * α)) =
      (∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, β t j) * ((1 / 2 : ℝ) * α)) -
        (1 / 2 : ℝ) * B t x.1 := by
    simp_rw [fun i : Fin d ↦ show
      (∏ j ∈ Finset.univ.erase i, β t j) * ((1 / 2 : ℝ) * α - β t i * α) =
        (∏ j ∈ Finset.univ.erase i, β t j) * ((1 / 2 : ℝ) * α) - α * B t x.1 by
      have hmul := Finset.mul_prod_erase Finset.univ (fun j : Fin d ↦ β t j) (Finset.mem_univ i)
      dsimp only [B, β] at hmul ⊢; linear_combination -α * hmul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1; dsimp only [α]; field_simp [hd_ne]
  rw [hP1, hP2, hprod_sum]; dsimp only [productHeatKernel, B, β]; ring
private lemma productHeatKernel_zero (d M : ℕ) :
    productHeatKernel d M 0 = (1 : Matrix ((Fin d → ZMod 2) × ZMod M) _ ℝ) := by
  ext x y; simp only [productHeatKernel, zero_div, bitKernel, unifKernel, neg_zero, Real.exp_zero,
    Matrix.one_apply]
  have h1 : (∏ i : Fin d, if x.1 i = y.1 i then (1 + 1) / (2 : ℝ) else (1 - 1) / 2) =
      if x.1 = y.1 then 1 else 0 := by
    by_cases hxy : x.1 = y.1
    · rw [ite_eq_left hxy]; exact Finset.prod_eq_one fun i _ ↦ by
        rw [ite_eq_left (congrFun hxy i)]; norm_num
    · rw [ite_eq_right hxy]
      obtain ⟨i, hi⟩ : ∃ i : Fin d, x.1 i ≠ y.1 i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi]; norm_num)
  rw [h1]
  by_cases h1eq : x.1 = y.1 <;> by_cases h2eq : x.2 = y.2 <;> simp [h1eq, h2eq, Prod.ext_iff]
private lemma heatKernel_productResampleMatrix {d M : ℕ} [NeZero M] (hd : 0 < d) (t : ℝ) :
    (heatKernel (productResampleMatrix d M)) t = productHeatKernel d M t := by
  set P := productResampleMatrix d M; set Q := P - 1; ext x y
  let Φ : ℝ → ℝ := fun s ↦ (NormedSpace.exp ((t - s) • Q) * productHeatKernel d M s) x y
  have hderiv : ∀ s : ℝ, HasDerivAt Φ 0 s := fun s ↦ by
    have hexp_entry (z : (Fin d → ZMod 2) × ZMod M) :
        HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((t - r) • Q) x z)
          (-(NormedSpace.exp ((t - s) • Q) * Q) x z) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) x z)
          ((NormedSpace.exp ((t - s) • Q) * Q) x z) (t - s) := by
        open scoped Matrix.Norms.Operator in
        let evalCLM : Matrix ((Fin d → ZMod 2) × ZMod M) _ ℝ →L[ℝ] ℝ :=
          { toFun := fun A ↦ A x z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
            cont := continuous_apply_apply x z }
        exact evalCLM.hasFDerivAt.comp_hasDerivAt (t - s) (hasDerivAt_exp_smul Q (t - s))
      simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using
        h1.comp s ((hasDerivAt_id' s).const_sub t)
    refine (HasDerivAt.fun_sum fun z _ ↦
      (hexp_entry z).mul (hasDerivAt_productHeatKernel hd s z y)).congr_deriv ?_
    simp only [neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    change -(NormedSpace.exp ((t - s) • Q) * Q * productHeatKernel d M s) x y +
        (NormedSpace.exp ((t - s) • Q) * (Q * productHeatKernel d M s)) x y = 0
    rw [Matrix.mul_assoc, neg_add_cancel]
  have hconst : Φ t = Φ 0 := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  simp only [Φ, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, sub_zero,
    productHeatKernel_zero, Matrix.mul_one] at hconst; exact hconst.symm
private lemma heatKernel_productResampleMatrix_translate {d M : ℕ} [NeZero M] (hd : 0 < d)
    (t : ℝ) (x y z : (Fin d → ZMod 2) × ZMod M) :
    (heatKernel (productResampleMatrix d M)) t (x + z) (y + z) =
      (heatKernel (productResampleMatrix d M)) t x y := by
  rw [heatKernel_productResampleMatrix hd]
  simp only [productHeatKernel, bitKernel, unifKernel, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    add_left_inj]

/-- Each `cutoffTimeCounterexampleMatrix n` has non-negative Ollivier–Ricci curvature
(`HasOllivierRicciLowerBound ... 0`). -/
theorem hasOllivierRicciLowerBound_zero_cutoffTimeCounterexampleMatrix (n : ℕ) :
    (HasOllivierRicciLowerBound (cutoffTimeCounterexampleMatrix n))
      (hasSymmSupport_cutoffTimeCounterexampleMatrix n) 0 := by
  set P := cutoffTimeCounterexampleMatrix n
  have hSymm := hasSymmSupport_cutoffTimeCounterexampleMatrix n
  have hP := isStochasticMatrix_cutoffTimeCounterexampleMatrix n
  have hIrr := isIrreducible_cutoffTimeCounterexampleMatrix n
  rw [hasOllivierRicciLowerBound_iff_lipNorm_contraction hSymm hP hIrr 0]; intro t ht f
  rw [neg_zero, zero_mul, Real.exp_zero, one_mul,
    lipNorm_le_iff P hSymm _ (lipNorm_nonneg P hSymm f)]; intro x y hadj
  have hshift_adj (z : CounterexampleState n) : ((supportGraph P) hSymm).Adj (x + z) (y + z) :=
    ⟨fun h ↦ hadj.1 (add_right_cancel h), by
      simpa only [P, cutoffTimeCounterexampleMatrix, productResampleMatrix_translate] using hadj.2⟩
  have hdiff : ((heatKernel P) t *ᵥ f) x - ((heatKernel P) t *ᵥ f) y =
      ∑ z : CounterexampleState n, (heatKernel P) t 0 z * (f (x + z) - f (y + z)) := by
    simp only [mulVec, dotProduct]; have hre (u : CounterexampleState n) :
        ∑ w : CounterexampleState n, (heatKernel P) t u w * f w =
          ∑ z : CounterexampleState n, (heatKernel P) t 0 z * f (u + z) := by
      rw [← Equiv.sum_comp (Equiv.addLeft u)]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      have htr := heatKernel_productResampleMatrix_translate (counterexampleDim_pos n) t 0 z u
      simp only [Equiv.coe_addLeft, zero_add] at htr ⊢
      dsimp only [P, cutoffTimeCounterexampleMatrix]; rw [add_comm u z, htr]
    rw [hre x, hre y, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hdiff]
  calc |∑ z : CounterexampleState n, (heatKernel P) t 0 z * (f (x + z) - f (y + z))|
      ≤ ∑ z : CounterexampleState n, |(heatKernel P) t 0 z * (f (x + z) - f (y + z))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z : CounterexampleState n, (heatKernel P) t 0 z * |f (x + z) - f (y + z)| :=
        Finset.sum_congr rfl fun z _ ↦ by
          rw [abs_mul, abs_of_nonneg ((isStochasticMatrix_heatKernel hP ht).nonneg 0 z)]
    _ ≤ ∑ z : CounterexampleState n, (heatKernel P) t 0 z * (lipNorm P) hSymm f :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
          (abs_sub_le_lipNorm_of_adj f (hshift_adj z))
          ((isStochasticMatrix_heatKernel hP ht).nonneg 0 z)
    _ = (lipNorm P) hSymm f := by
        rw [← Finset.sum_mul, (isStochasticMatrix_heatKernel hP ht).row_sum 0, one_mul]

/-- Each `cutoffTimeCounterexampleMatrix n` has non-negative curvature. -/
theorem hasNonnegCurvature_cutoffTimeCounterexampleMatrix (n : ℕ) :
    (HasNonnegCurvature (cutoffTimeCounterexampleMatrix n))
      (hasSymmSupport_cutoffTimeCounterexampleMatrix n) :=
  Or.inl (hasOllivierRicciLowerBound_zero_cutoffTimeCounterexampleMatrix n)

end HeatKernelAndCurvature

/-! ### 3. Relaxation-time upper bound via Efron–Stein and product variance decomposition -/

section RelaxationTimeBound
private lemma isProbDist_unif_hypercube (d : ℕ) :
    IsProbDist (fun _ : Fin d → ZMod 2 ↦ ((2 : ℝ) ^ d)⁻¹) := ⟨fun _ ↦ by positivity, by
    simp [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀]⟩
private lemma isProbDist_unif_zmod (M : ℕ) [NeZero M] :
    IsProbDist (fun _ : ZMod M ↦ (M : ℝ)⁻¹) := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  refine ⟨fun _ ↦ inv_nonneg.mpr hM.le, ?_⟩
  simp [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ hM.ne']
private lemma sum_zmod_two_eq (g : ZMod 2 → ℝ) : ∑ b : ZMod 2, g b = g 0 + g 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
private lemma sq_sum_mul_le_sum_mul_sq {ι : Type*} (w f : ι → ℝ) [Fintype ι]
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1) :
    (∑ i : ι, w i * f i) ^ 2 ≤ ∑ i : ι, w i * f i ^ 2 := by
  have h1 (i : ι) : Real.sqrt (w i) * (Real.sqrt (w i) * f i) = w i * f i := by
    rw [← mul_assoc, Real.mul_self_sqrt (hw_nn i)]
  simpa only [h1, mul_pow, Real.sq_sqrt (hw_nn _), hw_sum, one_mul] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * f i)
private lemma expectedVar_hypercube_le : ∀ (d : ℕ) (g : (Fin d → ZMod 2) → ℝ),
      expectedVar (fun _ : Fin d → ZMod 2 ↦ ((2 : ℝ) ^ d)⁻¹) g ≤
        (1 / 4 : ℝ) * ∑ i : Fin d, ((2 : ℝ) ^ d)⁻¹ *
          ∑ u : Fin d → ZMod 2, (g (Function.update u i 0) - g (Function.update u i 1)) ^ 2
  | 0, g => by simp [expectedVar_def]
  | d + 1, g => by
    let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ ZMod 2)
    let μd : (Fin d → ZMod 2) → ℝ := fun _ ↦ ((2 : ℝ) ^ d)⁻¹
    let μd1 : (Fin (d + 1) → ZMod 2) → ℝ := fun _ ↦ ((2 : ℝ) ^ (d + 1))⁻¹
    have hμd := isProbDist_unif_hypercube d; have hμd1 := isProbDist_unif_hypercube (d + 1)
    let g0 : (Fin d → ZMod 2) → ℝ := fun w ↦ g (Fin.cons 0 w)
    let g1 : (Fin d → ZMod 2) → ℝ := fun w ↦ g (Fin.cons 1 w)
    have hpow : ((2 : ℝ) ^ (d + 1))⁻¹ = (1 / 2 : ℝ) * ((2 : ℝ) ^ d)⁻¹ := by
      rw [pow_succ', mul_inv]; norm_num
    have hsplit (h : (Fin (d + 1) → ZMod 2) → ℝ) : ∑ u, μd1 u * h u =
        (1 / 2 : ℝ) * (∑ w, μd w * h (Fin.cons 0 w) + ∑ w, μd w * h (Fin.cons 1 w)) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [sum_zmod_two_eq]
      dsimp only [μd1, μd, e, Fin.consEquiv_apply]
      simp_rw [hpow, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hvar_decomp : expectedVar μd1 g = (1 / 2 : ℝ) * (expectedVar μd g0 + expectedVar μd g1) +
        (1 / 4 : ℝ) * (∑ w : Fin d → ZMod 2, μd w * (g0 w - g1 w)) ^ 2 := by
      rw [expectedVar_eq_sub_sq hμd1 g, expectedVar_eq_sub_sq hμd g0,
        expectedVar_eq_sub_sq hμd g1, hsplit (fun u ↦ g u ^ 2), hsplit g]
      simp_rw [mul_sub, Finset.sum_sub_distrib]; dsimp only [g0, g1]; ring
    have hcs := sq_sum_mul_le_sum_mul_sq μd (fun w ↦ g0 w - g1 w) hμd.nonneg hμd.sum_eq_one
    have hterm0 : ((2 : ℝ) ^ (d + 1))⁻¹ * ∑ u : Fin (d + 1) → ZMod 2,
        (g (Function.update u 0 0) - g (Function.update u 0 1)) ^ 2 =
          ∑ w : Fin d → ZMod 2, μd w * (g0 w - g1 w) ^ 2 := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp_rw [show ∀ (b : ZMod 2) (w : Fin d → ZMod 2),
        (g (Function.update (e (b, w)) 0 0) - g (Function.update (e (b, w)) 0 1)) ^ 2 =
          (g0 w - g1 w) ^ 2 by intro b w; simp [e, g0, g1], sum_zmod_two_eq]
      rw [← two_mul, ← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by dsimp only [μd]; rw [hpow]; ring
    have hupd_succ (b : ZMod 2) (w : Fin d → ZMod 2) (j : Fin d) (c : ZMod 2) :
        (Function.update (Fin.cons b w) j.succ c : Fin (d + 1) → ZMod 2) =
          Fin.cons b (Function.update w j c) := by
      ext k; refine Fin.cases ?_ ?_ k <;> simp [Function.update_apply, (Fin.succ_ne_zero j).symm]
    have htermsucc : ∑ j : Fin d, ((2 : ℝ) ^ (d + 1))⁻¹ * ∑ u : Fin (d + 1) → ZMod 2,
        (g (Function.update u j.succ 0) - g (Function.update u j.succ 1)) ^ 2 =
          (1 / 2 : ℝ) * (∑ j : Fin d, μd 0 * ∑ w : Fin d → ZMod 2,
              (g0 (Function.update w j 0) - g0 (Function.update w j 1)) ^ 2 +
            ∑ j : Fin d, μd 0 * ∑ w : Fin d → ZMod 2,
              (g1 (Function.update w j 0) - g1 (Function.update w j 1)) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, sum_zmod_two_eq]
      dsimp only [e, Fin.consEquiv_apply, g0, g1, μd]; simp_rw [hupd_succ, hpow]; ring
    rw [Fin.sum_univ_succ, mul_add, hterm0, htermsucc]
    have ih0 := expectedVar_hypercube_le d g0; have ih1 := expectedVar_hypercube_le d g1
    dsimp only [μd] at ih0 ih1 hvar_decomp hcs ⊢; linarith
private lemma expectedVar_zmod_eq (M : ℕ) [NeZero M] (h : ZMod M → ℝ) :
    expectedVar (fun _ : ZMod M ↦ (M : ℝ)⁻¹) h =
      (1 / 2 : ℝ) * (M : ℝ)⁻¹ * (M : ℝ)⁻¹ * ∑ a : ZMod M, ∑ b : ZMod M, (h b - h a) ^ 2 := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [expectedVar_eq_sub_sq (isProbDist_unif_zmod M) h]
  have h1 : (∑ a : ZMod M, ∑ b : ZMod M, h b ^ 2) = (M : ℝ) * ∑ b : ZMod M, h b ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have h2 : (∑ a : ZMod M, ∑ b : ZMod M, 2 * h b * h a) = 2 * (∑ a : ZMod M, h a) ^ 2 := by
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2,
    Finset.sum_comm.trans h1, ← Finset.mul_sum]
  field_simp [hM]; ring
private lemma expectedVar_prod_le {A B : Type*} [Fintype A] [Fintype B]
    (hA : 0 < Fintype.card A) (hB : 0 < Fintype.card B) (f : A × B → ℝ) :
    expectedVar (fun _ : A × B ↦ (Fintype.card (A × B) : ℝ)⁻¹) f ≤
      (∑ a : A, (Fintype.card A : ℝ)⁻¹ *
        expectedVar (fun _ : B ↦ (Fintype.card B : ℝ)⁻¹) (fun b ↦ f (a, b))) +
      (∑ b : B, (Fintype.card B : ℝ)⁻¹ *
        expectedVar (fun _ : A ↦ (Fintype.card A : ℝ)⁻¹) (fun a ↦ f (a, b))) := by
  have hA_ne : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hB_ne : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  let πA : A → ℝ := fun _ ↦ (Fintype.card A : ℝ)⁻¹; let πB : B → ℝ := fun _ ↦ (Fintype.card B : ℝ)⁻¹
  let πAB : A × B → ℝ := fun _ ↦ (Fintype.card (A × B) : ℝ)⁻¹
  have hπA : IsProbDist πA := ⟨fun _ ↦ by positivity, by
    simp [πA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hA_ne]⟩
  have hπB : IsProbDist πB := ⟨fun _ ↦ by positivity, by
    simp [πB, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hB_ne]⟩
  have hπAB : IsProbDist πAB := ⟨fun _ ↦ by positivity, by
    dsimp only [πAB]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
      mul_inv, nsmul_eq_mul]; push_cast; field_simp [hA_ne, hB_ne]⟩
  have hprod_sum (g : A × B → ℝ) : ∑ x, πAB x * g x = ∑ a, πA a * ∑ b, πB b * g (a, b) := by
    rw [Fintype.sum_prod_type]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [πAB, πA, πB]; rw [Fintype.card_prod, Nat.cast_mul, mul_inv]; ring
  let fbar : A → ℝ := fun a ↦ ∑ b : B, πB b * f (a, b); have hdecomp : expectedVar πAB f =
      (∑ a : A, πA a * expectedVar πB (fun b ↦ f (a, b))) + expectedVar πA fbar := by
    rw [expectedVar_eq_sub_sq hπAB f, expectedVar_eq_sub_sq hπA fbar, hprod_sum (fun x ↦ f x ^ 2),
      hprod_sum f]
    simp_rw [expectedVar_eq_sub_sq hπB (fun b ↦ f (_, b)), mul_sub, Finset.sum_sub_distrib]
    dsimp only [fbar]; ring
  let mbar : ℝ := ∑ a : A, πA a * fbar a
  have hcs_var : expectedVar πA fbar ≤ ∑ b : B, πB b * expectedVar πA (fun a ↦ f (a, b)) := by
    dsimp only [fbar]; rw [expectedVar_def]
    calc ∑ a : A, πA a * ((∑ b : B, πB b * f (a, b)) - mbar) ^ 2
        ≤ ∑ a : A, πA a * ∑ b : B, πB b * (f (a, b) - ∑ a' : A, πA a' * f (a', b)) ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (by
            rw [show (∑ b : B, πB b * f (a, b)) - mbar =
              ∑ b : B, πB b * (f (a, b) - ∑ a' : A, πA a' * f (a', b)) by
              dsimp only [mbar, fbar]; simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a' _ ↦ by ring]
            exact sq_sum_mul_le_sum_mul_sq πB _ hπB.nonneg hπB.sum_eq_one) (hπA.nonneg a)
      _ = ∑ b : B, πB b * expectedVar πA (fun a ↦ f (a, b)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [expectedVar_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  linarith
private lemma dirichletForm_productResampleMatrix_eq {d M : ℕ} [NeZero M] (hd : 0 < d)
    (f : ((Fin d → ZMod 2) × ZMod M) → ℝ) : (dirichletForm (productResampleMatrix d M))
      (fun _ : (Fin d → ZMod 2) × ZMod M ↦ (Fintype.card ((Fin d → ZMod 2) × ZMod M) : ℝ)⁻¹) f =
      (1 / 2 : ℝ) * ((1 / (4 * (d : ℝ))) * ∑ b : ZMod M, (M : ℝ)⁻¹ * ∑ i : Fin d, ((2 : ℝ) ^ d)⁻¹ *
        ∑ u : Fin d → ZMod 2, (f (Function.update u i 0, b) - f (Function.update u i 1, b)) ^ 2 +
      ∑ u : Fin d → ZMod 2, ((2 : ℝ) ^ d)⁻¹ *
        expectedVar (fun _ : ZMod M ↦ (M : ℝ)⁻¹) (fun b ↦ f (u, b))) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  let p2 : ℝ := ((2 : ℝ) ^ d)⁻¹; let pM : ℝ := (M : ℝ)⁻¹
  let Δ (u : Fin d → ZMod 2) (b : ZMod M) (i : Fin d) : ℝ :=
    (f (Function.update u i 0, b) - f (Function.update u i 1, b)) ^ 2
  have hcard_inv : (Fintype.card ((Fin d → ZMod 2) × ZMod M) : ℝ)⁻¹ = p2 * pM := by
    simp [p2, pM, ZMod.card, mul_comm]
  rw [dirichletForm_def]; simp_rw [carreDuChamp_apply, hcard_inv, Fintype.sum_prod_type]
  have hsplit (u : Fin d → ZMod 2) (a : ZMod M) :
      p2 * pM * ((1 / 2 : ℝ) * ∑ v : Fin d → ZMod 2, ∑ b : ZMod M,
        productResampleMatrix d M (u, a) (v, b) * (f (v, b) - f (u, a)) * (f (v, b) - f (u, a))) =
      (1 / 4 : ℝ) * p2 * pM *
        (∑ v : Fin d → ZMod 2, hypercubeResampleMatrix d u v * (f (v, a) - f (u, a)) ^ 2) +
      (1 / 4 : ℝ) * p2 * pM * pM * ∑ b : ZMod M, (f (u, b) - f (u, a)) ^ 2 := by
    simp_rw [fun (v : Fin d → ZMod 2) (b : ZMod M) ↦ show
      productResampleMatrix d M (u, a) (v, b) * (f (v, b) - f (u, a)) * (f (v, b) - f (u, a)) =
      (if a = b then (1 / 2 : ℝ) * hypercubeResampleMatrix d u v * (f (v, a) - f (u, a)) ^ 2
        else 0) + (if u = v then (1 / 2 : ℝ) * pM * (f (u, b) - f (u, a)) ^ 2 else 0) by
      dsimp only [productResampleMatrix, pM]
      by_cases hab : a = b <;> by_cases huv : u = v <;> simp [hab, huv] <;> ring,
      Finset.sum_add_distrib]; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun v b ↦ if u = v then (1 / 2 : ℝ) * pM * (f (u, b) - f (u, a)) ^ 2 else 0)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]; ring
  rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun a _ ↦ hsplit u a]
  simp_rw [Finset.sum_add_distrib]; have hinner (u : Fin d → ZMod 2) (b : ZMod M) :
      ∑ v : Fin d → ZMod 2, hypercubeResampleMatrix d u v * (f (v, b) - f (u, b)) ^ 2 =
        (2 * (d : ℝ))⁻¹ * ∑ i : Fin d, Δ u b i := by
    rw [Finset.mul_sum]; simp_rw [hypercubeResampleMatrix, mul_assoc, Finset.sum_mul,
      Finset.mul_sum, ← Finset.mul_sum, fun (v : Fin d → ZMod 2) (i : Fin d) ↦ show
        (if ∀ j : Fin d, j ≠ i → u j = v j then (1 : ℝ) else 0) * (f (v, b) - f (u, b)) ^ 2 =
        if ∀ j : Fin d, j ≠ i → u j = v j then (f (v, b) - f (u, b)) ^ 2 else 0 by
        split_ifs <;> ring]
    rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_ite_eq_except d u i (fun v ↦ (f (v, b) - f (u, b)) ^ 2), sum_zmod_two_eq]
    dsimp only [Δ]
    rcases (by generalize u i = c; fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl] :
      u i = 0 ∨ u i = 1) with h0 | h1
    · rw [show Function.update u i 0 = u by ext j; by_cases hj : j = i <;> simp [hj, h0]]; ring
    · rw [show Function.update u i 1 = u by ext j; by_cases hj : j = i <;> simp [hj, h1]]; ring
  have h1 : (∑ u : Fin d → ZMod 2, ∑ a : ZMod M, (1 / 4 : ℝ) * p2 * pM *
        ∑ v : Fin d → ZMod 2, hypercubeResampleMatrix d u v * (f (v, a) - f (u, a)) ^ 2) =
      (1 / 2 : ℝ) * ((1 / (4 * (d : ℝ))) * ∑ b : ZMod M, pM * ∑ i : Fin d, p2 *
        ∑ u : Fin d → ZMod 2, Δ u b i) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [hinner _ b, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    field_simp [hd_ne, hM_ne]
  have h2 : (∑ u : Fin d → ZMod 2, ∑ a : ZMod M, (1 / 4 : ℝ) * p2 * pM * pM *
        ∑ b : ZMod M, (f (u, b) - f (u, a)) ^ 2) = (1 / 2 : ℝ) * ∑ u : Fin d → ZMod 2, p2 *
        expectedVar (fun _ : ZMod M ↦ pM) (fun b ↦ f (u, b)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [pM]; rw [expectedVar_zmod_eq M]; simp_rw [← Finset.mul_sum]; ring
  rw [h1, h2]; dsimp only [p2, pM, Δ]; ring
private lemma relaxTime_le_of_forall_expectedVar_le {X : Type*} [Fintype X]
    {P : Matrix X X ℝ} {π : X → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (hvar : ∀ f : X → ℝ, expectedVar π f ≤ C * (dirichletForm P) π f) : (relaxTime P) π ≤ C := by
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  rw [relaxTime_def]; refine inv_le_of_inv_le₀ hC_pos ?_
  classical rw [spectralGap_def]; split_ifs with hex
  · obtain ⟨f₀, hf₀⟩ := hex; refine le_csInf ⟨_, f₀, hf₀, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩; dsimp only
    rw [inv_le_iff_one_le_mul₀ hC_pos, div_mul_eq_mul_div, one_le_div (Set.mem_ofPred.mp hf)]
    linarith [hvar f]
  · exact inv_le_one_of_one_le₀ hC

/-- Relaxation-time upper bound $t_{\mathrm{rel}}^{(n)} \le 4 d_n$ via conditional variance
decomposition and Efron–Stein on $(\mathbb{Z}/2\mathbb{Z})^{d_n} \times (\mathbb{Z}/M_n\mathbb{Z})$.
-/
theorem relaxTime_cutoffTimeCounterexampleMatrix_le (n : ℕ) :
    (relaxTime (cutoffTimeCounterexampleMatrix n)) (cutoffTimeCounterexampleStationary n) ≤
      4 * (counterexampleDim n : ℝ) := by
  set d := counterexampleDim n; set M := counterexampleMod n
  have hd : 0 < d := counterexampleDim_pos n
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  refine relaxTime_le_of_forall_expectedVar_le (by linarith) fun f ↦ ?_
  have hprod := expectedVar_prod_le
    (A := Fin d → ZMod 2) (B := ZMod M) Fintype.card_pos Fintype.card_pos f
  have hcardA : (Fintype.card (Fin d → ZMod 2) : ℝ)⁻¹ = ((2 : ℝ) ^ d)⁻¹ := by simp [ZMod.card]
  have hcardB : (Fintype.card (ZMod M) : ℝ)⁻¹ = (M : ℝ)⁻¹ := by simp [ZMod.card]
  have hcardAB : (Fintype.card ((Fin d → ZMod 2) × ZMod M) : ℝ)⁻¹ =
      (M : ℝ)⁻¹ * ((2 : ℝ) ^ d)⁻¹ := by simp [ZMod.card]
  change expectedVar (fun _ ↦ (Fintype.card ((Fin d → ZMod 2) × ZMod M) : ℝ)⁻¹) f ≤
    4 * (d : ℝ) * (dirichletForm (productResampleMatrix d M))
      (fun _ ↦ (Fintype.card ((Fin d → ZMod 2) × ZMod M) : ℝ)⁻¹) f
  rw [dirichletForm_productResampleMatrix_eq hd f]; simp only [hcardA, hcardB, hcardAB] at hprod
  set E1 : ℝ := (1 / 4 : ℝ) * ∑ b : ZMod M, (M : ℝ)⁻¹ * ∑ i : Fin d, ((2 : ℝ) ^ d)⁻¹ *
    ∑ u : Fin d → ZMod 2, (f (Function.update u i 0, b) - f (Function.update u i 1, b)) ^ 2
  set E2 : ℝ := ∑ u : Fin d → ZMod 2, ((2 : ℝ) ^ d)⁻¹ *
    expectedVar (fun _ : ZMod M ↦ (M : ℝ)⁻¹) (fun b ↦ f (u, b))
  have hhyp : (∑ b : ZMod M, (M : ℝ)⁻¹ *
      expectedVar (fun _ : Fin d → ZMod 2 ↦ ((2 : ℝ) ^ d)⁻¹) (fun u ↦ f (u, b))) ≤ E1 := by
    dsimp only [E1]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [← mul_assoc, mul_comm (1 / 4 : ℝ) ((M : ℝ)⁻¹), mul_assoc]
    exact mul_le_mul_of_nonneg_left (expectedVar_hypercube_le d (fun u ↦ f (u, b))) (by positivity)
  have hE1_nn : 0 ≤ E1 := by dsimp [E1]; positivity
  have hE2_nn : 0 ≤ E2 := Finset.sum_nonneg fun u _ ↦
    mul_nonneg (by positivity) (expectedVar_nonneg (fun _ ↦ by positivity) _)
  have hdir_id : 4 * (d : ℝ) * ((1 / 2 : ℝ) * ((1 / (4 * (d : ℝ))) * ∑ b : ZMod M, (M : ℝ)⁻¹ *
      ∑ i : Fin d, ((2 : ℝ) ^ d)⁻¹ * ∑ u : Fin d → ZMod 2,
        (f (Function.update u i 0, b) - f (Function.update u i 1, b)) ^ 2 + E2)) =
      2 * E1 + 2 * (d : ℝ) * E2 := by dsimp only [E1]; field_simp [hd_ne]; ring
  rw [hdir_id, hcardAB]; have hdE2 := le_mul_of_one_le_left hE2_nn hd_ge1; linarith

end RelaxationTimeBound

/-! ### 4. Exact product entropy and varentropy formulas -/

section ProductEntropyAndVarentropy
private lemma two_point_var {p q A B : ℝ} (hpq : p + q = 1) :
    p * (A - (p * A + q * B)) ^ 2 + q * (B - (p * A + q * B)) ^ 2 = p * q * (A - B) ^ 2 := by
  rw [show q = 1 - p by linarith]; ring
private lemma relEntropy_and_varentropy_prod {A B : Type*} [Fintype A] [Fintype B]
    {μA πA : A → ℝ} {μB πB : B → ℝ} (hμA : ∑ a, μA a = 1) (hμB : ∑ b, μB b = 1)
    (hμA_pos : ∀ a, 0 < μA a) (hμB_pos : ∀ b, 0 < μB b)
    (hπA_pos : ∀ a, 0 < πA a) (hπB_pos : ∀ b, 0 < πB b) :
    relEntropyVec (fun p : A × B ↦ μA p.1 * μB p.2) (fun p : A × B ↦ πA p.1 * πB p.2) =
      relEntropyVec μA πA + relEntropyVec μB πB ∧
    relVarentropyVec (fun p : A × B ↦ μA p.1 * μB p.2) (fun p : A × B ↦ πA p.1 * πB p.2) =
      relVarentropyVec μA πA + relVarentropyVec μB πB := by
  let lA (a : A) := Real.log (μA a / πA a); let lB (b : B) := Real.log (μB b / πB b)
  have hlog (a : A) (b : B) : Real.log ((μA a * μB b) / (πA a * πB b)) = lA a + lB b := by
    rw [mul_div_mul_comm, Real.log_mul (div_pos (hμA_pos a) (hπA_pos a)).ne'
      (div_pos (hμB_pos b) (hπB_pos b)).ne']
  have hEnt : relEntropyVec (fun p : A × B ↦ μA p.1 * μB p.2) (fun p : A × B ↦ πA p.1 * πB p.2) =
      relEntropyVec μA πA + relEntropyVec μB πB := by
    simp only [relEntropyVec_def, Fintype.sum_prod_type]
    simp_rw [fun a b ↦ show μA a * μB b * Real.log ((μA a * μB b) / (πA a * πB b)) =
      (μA a * lA a) * μB b + μA a * (μB b * lB b) by rw [hlog]; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hμA, hμB, one_mul, mul_one]
    dsimp only [lA, lB]
  refine ⟨hEnt, ?_⟩; rw [relVarentropyVec_def, hEnt, Fintype.sum_prod_type]
  set HA := relEntropyVec μA πA; set HB := relEntropyVec μB πB
  have hzeroB : ∑ b : B, μB b * (lB b - HB) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμB, one_mul]
    dsimp only [HB, lB]; rw [relEntropyVec_def]; ring
  dsimp only [HA, HB, lA, lB] at hzeroB ⊢; simp only [fun a b ↦ show
    μA a * μB b * (Real.log ((μA a * μB b) / (πA a * πB b)) -
      (relEntropyVec μA πA + relEntropyVec μB πB)) ^ 2 =
    (μA a * (Real.log (μA a / πA a) - relEntropyVec μA πA) ^ 2) * μB b +
      (2 * (μA a * (Real.log (μA a / πA a) - relEntropyVec μA πA))) *
        (μB b * (Real.log (μB b / πB b) - relEntropyVec μB πB)) +
      μA a * (μB b * (Real.log (μB b / πB b) - relEntropyVec μB πB) ^ 2) by
      rw [hlog]; dsimp only [lA, lB]; ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, hzeroB, mul_zero, add_zero, hμB, mul_one,
    ← Finset.sum_mul, hμA, one_mul]
  rw [relVarentropyVec_def, relVarentropyVec_def]
private noncomputable def bitEntropy (s : ℝ) : ℝ :=
  ((1 + Real.exp (-s)) / 2) * Real.log (1 + Real.exp (-s)) +
    ((1 - Real.exp (-s)) / 2) * Real.log (1 - Real.exp (-s))
private noncomputable def bitVarentropy (s : ℝ) : ℝ :=
  ((1 - (Real.exp (-s)) ^ 2) / 4) * (Real.log ((1 + Real.exp (-s)) / (1 - Real.exp (-s)))) ^ 2
private noncomputable def unifEntropy (M : ℕ) (s : ℝ) : ℝ := let r := Real.exp (-s)
  (r + (1 - r) / (M : ℝ)) * Real.log ((M : ℝ) * r + (1 - r)) +
    ((M : ℝ) - 1) * ((1 - r) / (M : ℝ)) * Real.log (1 - r)
private noncomputable def unifVarentropy (M : ℕ) (s : ℝ) : ℝ := let r := Real.exp (-s)
  (r + (1 - r) / (M : ℝ)) * (((M : ℝ) - 1) * ((1 - r) / (M : ℝ))) *
    (Real.log (((M : ℝ) * r + (1 - r)) / (1 - r))) ^ 2
private lemma bitKernel_pos {s : ℝ} (hs : 0 < s) (x y : ZMod 2) : 0 < bitKernel s x y := by
  have hr1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  dsimp only [bitKernel]; split_ifs <;> linarith [Real.exp_pos (-s)]
private lemma relEntropy_and_varentropy_bitKernel {s : ℝ} (hs : 0 < s) (x : ZMod 2) :
    relEntropyVec (bitKernel s x) (fun _ : ZMod 2 ↦ (1 / 2 : ℝ)) = bitEntropy s ∧
    relVarentropyVec (bitKernel s x) (fun _ : ZMod 2 ↦ (1 / 2 : ℝ)) = bitVarentropy s := by
  have hr_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have hr1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hdiv0 : ((1 + Real.exp (-s)) / 2) / (1 / 2 : ℝ) = 1 + Real.exp (-s) := by ring
  have hdiv1 : ((1 - Real.exp (-s)) / 2) / (1 / 2 : ℝ) = 1 - Real.exp (-s) := by ring
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hx : x = 0 ∨ x = 1 := by fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hEnt : relEntropyVec (bitKernel s x) (fun _ : ZMod 2 ↦ (1 / 2 : ℝ)) = bitEntropy s := by
    rw [relEntropyVec_def, sum_zmod_two_eq]; dsimp only [bitKernel, bitEntropy]
    rcases hx with rfl | rfl
    · simp only [ite_true, h01, ite_false, hdiv0, hdiv1]
    · simp only [ite_true, h01.symm, ite_false, hdiv0, hdiv1]; ring
  refine ⟨hEnt, ?_⟩; rw [relVarentropyVec_def, hEnt, sum_zmod_two_eq]
  have hlog : Real.log ((1 + Real.exp (-s)) / (1 - Real.exp (-s))) =
      Real.log (1 + Real.exp (-s)) - Real.log (1 - Real.exp (-s)) :=
    Real.log_div (by linarith) (by linarith)
  have hid := two_point_var (p := (1 + Real.exp (-s)) / 2) (q := (1 - Real.exp (-s)) / 2)
    (A := Real.log (1 + Real.exp (-s))) (B := Real.log (1 - Real.exp (-s))) (by ring)
  dsimp only [bitKernel, bitEntropy, bitVarentropy]; rcases hx with rfl | rfl <;>
    simp only [ite_true, h01, h01.symm, ite_false, hdiv0, hdiv1, hlog] <;> linarith [hid]
private lemma relEntropy_and_varentropy_prodBitKernel (d : ℕ) {s : ℝ} (hs : 0 < s)
    (u : Fin d → ZMod 2) :
    (∑ v : Fin d → ZMod 2, ∏ i : Fin d, bitKernel s (u i) (v i)) = 1 ∧
    relEntropyVec (fun v : Fin d → ZMod 2 ↦ ∏ i : Fin d, bitKernel s (u i) (v i))
      (fun _ : Fin d → ZMod 2 ↦ ((2 : ℝ) ^ d)⁻¹) = (d : ℝ) * bitEntropy s ∧
    relVarentropyVec (fun v : Fin d → ZMod 2 ↦ ∏ i : Fin d, bitKernel s (u i) (v i))
      (fun _ : Fin d → ZMod 2 ↦ ((2 : ℝ) ^ d)⁻¹) = (d : ℝ) * bitVarentropy s := by
  induction d with
  | zero => simp [relEntropyVec_def, relVarentropyVec_def]
  | succ d ih =>
    obtain ⟨hsum_d, hEnt_d, hVar_d⟩ := ih (fun i ↦ u i.succ)
    obtain ⟨hEnt_0, hVar_0⟩ := relEntropy_and_varentropy_bitKernel hs (u 0)
    have hsum_0 : ∑ y : ZMod 2, bitKernel s (u 0) y = 1 := by
      simpa only [bitKernel, eq_comm] using sum_bitKernel s (u 0)
    let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ ZMod 2)
    let μd (v : Fin d → ZMod 2) := ∏ i : Fin d, bitKernel s (u i.succ) (v i)
    have he_prod (p : ZMod 2 × (Fin d → ZMod 2)) :
        (∏ i : Fin (d + 1), bitKernel s (u i) (e p i)) = bitKernel s (u 0) p.1 * μd p.2 := by
      dsimp only [e, μd]; rw [Fin.prod_univ_succ]; simp
    have hpow_inv : ((2 : ℝ) ^ (d + 1))⁻¹ = (1 / 2 : ℝ) * ((2 : ℝ) ^ d)⁻¹ := by
      rw [pow_succ', mul_inv]; norm_num
    have hsum : (∑ v : Fin (d + 1) → ZMod 2, ∏ i, bitKernel s (u i) (v i)) = 1 := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have h1 : ∀ y : ZMod 2, (∑ w : Fin d → ZMod 2, bitKernel s (u 0) y * μd w) =
          bitKernel s (u 0) y := fun y ↦ by rw [← Finset.mul_sum, hsum_d, mul_one]
      rw [Finset.sum_congr rfl fun y _ ↦
        (Finset.sum_congr rfl fun w _ ↦ he_prod (y, w)).trans (h1 y)]
      exact hsum_0
    have hprod := relEntropy_and_varentropy_prod
      (μA := bitKernel s (u 0)) (πA := fun _ : ZMod 2 ↦ (1 / 2 : ℝ))
      (μB := μd) (πB := fun _ : Fin d → ZMod 2 ↦ ((2 : ℝ) ^ d)⁻¹) hsum_0 hsum_d
      (fun y ↦ bitKernel_pos hs (u 0) y)
      (fun v ↦ Finset.prod_pos fun i _ ↦ bitKernel_pos hs (u i.succ) (v i))
      (fun _ ↦ by norm_num) (fun _ ↦ by positivity)
    have hcompE : relEntropyVec (fun v : Fin (d + 1) → ZMod 2 ↦ ∏ i, bitKernel s (u i) (v i))
        (fun _ ↦ ((2 : ℝ) ^ (d + 1))⁻¹) =
        relEntropyVec (fun p : ZMod 2 × (Fin d → ZMod 2) ↦ bitKernel s (u 0) p.1 * μd p.2)
          (fun _ ↦ (1 / 2 : ℝ) * ((2 : ℝ) ^ d)⁻¹) := by
      simp only [relEntropyVec_def]; rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [he_prod, hpow_inv]
    have hcompV : relVarentropyVec (fun v : Fin (d + 1) → ZMod 2 ↦ ∏ i, bitKernel s (u i) (v i))
        (fun _ ↦ ((2 : ℝ) ^ (d + 1))⁻¹) =
        relVarentropyVec (fun p : ZMod 2 × (Fin d → ZMod 2) ↦ bitKernel s (u 0) p.1 * μd p.2)
          (fun _ ↦ (1 / 2 : ℝ) * ((2 : ℝ) ^ d)⁻¹) := by
      simp only [relVarentropyVec_def, hcompE]; rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [he_prod, hpow_inv]
    exact ⟨hsum, by rw [hcompE, hprod.1, hEnt_0, hEnt_d]; push_cast; ring,
      by rw [hcompV, hprod.2, hVar_0, hVar_d]; push_cast; ring⟩
private lemma sum_zmod_ite_eq {M : ℕ} [NeZero M] (a : ZMod M) (c₀ c₁ : ℝ) :
    (∑ b : ZMod M, if a = b then c₀ else c₁) = c₀ + ((M : ℝ) - 1) * c₁ := by
  simp_rw [fun b : ZMod M ↦ show (if a = b then c₀ else c₁) =
    (if a = b then c₀ - c₁ else 0) + c₁ by split_ifs <;> ring, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]; ring
private lemma unifKernel_pos {M : ℕ} (hM : 2 ≤ M) {s : ℝ} (hs : 0 < s) (a b : ZMod M) :
    0 < unifKernel M s a b := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hr1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hq1 : 0 < (1 - Real.exp (-s)) / (M : ℝ) := div_pos (by linarith) hM_pos
  dsimp only [unifKernel]; split_ifs <;> linarith [Real.exp_pos (-s)]
private lemma relEntropy_and_varentropy_unifKernel {M : ℕ} [NeZero M] (hM : 2 ≤ M) {s : ℝ}
    (hs : 0 < s) (a : ZMod M) :
    relEntropyVec (unifKernel M s a) (fun _ : ZMod M ↦ (M : ℝ)⁻¹) = unifEntropy M s ∧
    relVarentropyVec (unifKernel M s a) (fun _ : ZMod M ↦ (M : ℝ)⁻¹) = unifVarentropy M s := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  set r := Real.exp (-s); set q₀ := r + (1 - r) / (M : ℝ); set q₁ := (1 - r) / (M : ℝ)
  set A := Real.log ((M : ℝ) * r + (1 - r)); set B := Real.log (1 - r)
  have hr_pos : 0 < r := Real.exp_pos (-s)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hdiv0 : q₀ / (M : ℝ)⁻¹ = (M : ℝ) * r + (1 - r) := by dsimp [q₀]; field_simp [hM_ne]
  have hdiv1 : q₁ / (M : ℝ)⁻¹ = 1 - r := by dsimp [q₁]; field_simp [hM_ne]
  have hEnt : relEntropyVec (unifKernel M s a) (fun _ : ZMod M ↦ (M : ℝ)⁻¹) = unifEntropy M s := by
    rw [relEntropyVec_def]
    simp_rw [fun b : ZMod M ↦ show unifKernel M s a b * Real.log (unifKernel M s a b / (M : ℝ)⁻¹) =
      if a = b then q₀ * A else q₁ * B by
      change (if a = b then q₀ else q₁) * Real.log ((if a = b then q₀ else q₁) / (M : ℝ)⁻¹) = _
      split_ifs <;> simp only [hdiv0, hdiv1, A, B]]
    simp only [sum_zmod_ite_eq, unifEntropy, r, q₀, q₁, A, B]; ring
  refine ⟨hEnt, ?_⟩; rw [relVarentropyVec_def, hEnt]
  simp_rw [fun b : ZMod M ↦ show
    unifKernel M s a b * (Real.log (unifKernel M s a b / (M : ℝ)⁻¹) - unifEntropy M s) ^ 2 =
      if a = b then q₀ * (A - (q₀ * A + ((M : ℝ) - 1) * q₁ * B)) ^ 2
      else q₁ * (B - (q₀ * A + ((M : ℝ) - 1) * q₁ * B)) ^ 2 by
    change (if a = b then q₀ else q₁) *
      (Real.log ((if a = b then q₀ else q₁) / (M : ℝ)⁻¹) - unifEntropy M s) ^ 2 = _
    split_ifs <;> simp only [hdiv0, hdiv1, unifEntropy, r, q₀, q₁, A, B]]
  simp only [sum_zmod_ite_eq]
  have hsum_prob : q₀ + ((M : ℝ) - 1) * q₁ = 1 := by dsimp only [q₀, q₁]; field_simp [hM_ne]; ring
  have hlogAB : Real.log (((M : ℝ) * r + (1 - r)) / (1 - r)) = A - B :=
    Real.log_div (by positivity) (by linarith)
  dsimp only [unifVarentropy]
  change q₀ * (A - (q₀ * A + ((M : ℝ) - 1) * q₁ * B)) ^ 2 +
      ((M : ℝ) - 1) * (q₁ * (B - (q₀ * A + ((M : ℝ) - 1) * q₁ * B)) ^ 2) =
    q₀ * (((M : ℝ) - 1) * q₁) * (Real.log (((M : ℝ) * r + (1 - r)) / (1 - r))) ^ 2
  rw [hlogAB]; linarith [two_point_var (A := A) (B := B) hsum_prob]
private lemma maxRelEntropy_and_varentropy_productResampleMatrix {d M : ℕ} [NeZero M]
    (hd : 0 < d) (hM : 2 ≤ M) {t : ℝ} (ht : 0 < t) : (maxRelEntropy (productResampleMatrix d M))
      (fun _ : (Fin d → ZMod 2) × ZMod M ↦ (Fintype.card ((Fin d → ZMod 2) × ZMod M) : ℝ)⁻¹) t =
      (d : ℝ) * bitEntropy (t / (2 * (d : ℝ))) + unifEntropy M (t / 2) ∧
    (maxRelVarentropy (productResampleMatrix d M))
      (fun _ : (Fin d → ZMod 2) × ZMod M ↦ (Fintype.card ((Fin d → ZMod 2) × ZMod M) : ℝ)⁻¹) t =
      (d : ℝ) * bitVarentropy (t / (2 * (d : ℝ))) + unifVarentropy M (t / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs1 : 0 < t / (2 * (d : ℝ)) := by positivity
  have hs2 : 0 < t / 2 := by positivity
  have hcard : (fun _ : (Fin d → ZMod 2) × ZMod M ↦
      (Fintype.card ((Fin d → ZMod 2) × ZMod M) : ℝ)⁻¹) =
      fun _ ↦ ((2 : ℝ) ^ d)⁻¹ * (M : ℝ)⁻¹ := by ext _; simp [ZMod.card, mul_comm]
  have hpt (x : (Fin d → ZMod 2) × ZMod M) :
      relEntropyVec ((heatKernel (productResampleMatrix d M)) t x)
        (fun _ ↦ (Fintype.card ((Fin d → ZMod 2) × ZMod M) : ℝ)⁻¹) =
        (d : ℝ) * bitEntropy (t / (2 * (d : ℝ))) + unifEntropy M (t / 2) ∧
      relVarentropyVec ((heatKernel (productResampleMatrix d M)) t x)
        (fun _ ↦ (Fintype.card ((Fin d → ZMod 2) × ZMod M) : ℝ)⁻¹) =
        (d : ℝ) * bitVarentropy (t / (2 * (d : ℝ))) + unifVarentropy M (t / 2) := by
    obtain ⟨hsum1, hE1, hV1⟩ := relEntropy_and_varentropy_prodBitKernel d hs1 x.1
    obtain ⟨hE2, hV2⟩ := relEntropy_and_varentropy_unifKernel hM hs2 x.2
    have hsum2 : ∑ b : ZMod M, unifKernel M (t / 2) x.2 b = 1 := by
      simpa only [unifKernel, eq_comm] using sum_unifKernel M (t / 2) x.2
    rw [heatKernel_productResampleMatrix hd, hcard]; have hprod := relEntropy_and_varentropy_prod
      (μA := fun v : Fin d → ZMod 2 ↦ ∏ i : Fin d, bitKernel (t / (2 * (d : ℝ))) (x.1 i) (v i))
      (πA := fun _ ↦ ((2 : ℝ) ^ d)⁻¹) (μB := unifKernel M (t / 2) x.2) (πB := fun _ ↦ (M : ℝ)⁻¹)
      hsum1 hsum2 (fun v ↦ Finset.prod_pos fun i _ ↦ bitKernel_pos hs1 (x.1 i) (v i))
      (fun b ↦ unifKernel_pos hM hs2 x.2 b) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    exact ⟨hprod.1.trans (by rw [hE1, hE2]), hprod.2.trans (by rw [hV1, hV2])⟩
  rw [maxRelEntropy_eq_sup', maxRelVarentropy_eq_sup']
  simp_rw [fun x ↦ (hpt x).1, fun x ↦ (hpt x).2, Finset.sup'_const, and_self]
private lemma bitEntropy_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ bitEntropy s := by
  rw [← (relEntropy_and_varentropy_bitKernel hs 0).1]; have h01 : (0 : ZMod 2) ≠ 1 := by decide
  refine relEntropyVec_nonneg ⟨fun y ↦ (bitKernel_pos hs 0 y).le, ?_⟩
    ⟨fun _ ↦ by norm_num, by rw [sum_zmod_two_eq]; norm_num⟩ (fun _ ↦ by norm_num)
  rw [sum_zmod_two_eq]; simp [bitKernel, h01]; ring
private lemma bitEntropy_le_exp {s : ℝ} (hs : 0 < s) : bitEntropy s ≤ Real.exp (-2 * s) := by
  set r := Real.exp (-s); have hr_pos := Real.exp_pos (-s)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hexp2 : r * r = Real.exp (-2 * s) := by dsimp [r]; rw [← Real.exp_add]; ring_nf
  dsimp only [bitEntropy]; change ((1 + r) / 2) * Real.log (1 + r) + ((1 - r) / 2) * _ ≤ _
  nlinarith [hexp2, Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + r),
    Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - r)]
private lemma bitVarentropy_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ bitVarentropy s := by
  rw [← (relEntropy_and_varentropy_bitKernel hs 0).2]
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (bitKernel_pos hs 0 y).le (sq_nonneg _)
private lemma bitVarentropy_le_four {s : ℝ} (hs : 0 < s) : bitVarentropy s ≤ 4 := by
  set r := Real.exp (-s); have hr_pos := Real.exp_pos (-s)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  set u := (1 + r) / (1 - r); have hu : 1 ≤ u := (one_le_div (by linarith)).mpr (by linarith)
  have hsqrt_pos := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hu)
  have hlog_le : Real.log u ≤ 2 * Real.sqrt u := by
    rw [show Real.log u = 2 * Real.log (Real.sqrt u) by
      rw [← Real.log_rpow hsqrt_pos (2 : ℝ), Real.rpow_two, Real.sq_sqrt (by linarith)]]
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  have hsq : (Real.log u) ^ 2 ≤ 4 * u := (pow_le_pow_left₀ (Real.log_nonneg hu) hlog_le 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num)
  have hfac : ((1 - r ^ 2) / 4) * (4 * u) = (1 + r) ^ 2 := by
    dsimp only [u]; field_simp [(by linarith : 1 - r ≠ 0)]; ring
  dsimp only [bitVarentropy]; change ((1 - r ^ 2) / 4) * (Real.log u) ^ 2 ≤ 4
  nlinarith [hfac, show 0 ≤ (1 - r ^ 2) / 4 by nlinarith]
private lemma exp_neg_le_half {s : ℝ} (hs : Real.log 2 ≤ s) : Real.exp (-s) ≤ 1 / 2 := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by simpa [Real.exp_log] using Real.exp_le_exp.mpr hs)
private lemma bitVarentropy_le_four_mul_exp {s : ℝ} (hs : Real.log 2 ≤ s) :
    bitVarentropy s ≤ 4 * Real.exp (-2 * s) := by
  set r := Real.exp (-s); have hr_pos := Real.exp_pos (-s); have hr_half := exp_neg_le_half hs
  have hu : 1 ≤ (1 + r) / (1 - r) := (one_le_div (by linarith)).mpr (by linarith)
  have hu_le : (1 + r) / (1 - r) ≤ 1 + 4 * r := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have hlog_le : Real.log ((1 + r) / (1 - r)) ≤ 4 * r := by
    linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one hu) hu_le,
      Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 4 * r)]
  have hexp2 : r * r = Real.exp (-2 * s) := by dsimp [r]; rw [← Real.exp_add]; ring_nf
  have hsq : (Real.log ((1 + r) / (1 - r))) ^ 2 ≤ 16 * Real.exp (-2 * s) :=
    (pow_le_pow_left₀ (Real.log_nonneg hu) hlog_le 2).trans_eq (by linear_combination 16 * hexp2)
  dsimp only [bitVarentropy]; change ((1 - r ^ 2) / 4) * (Real.log ((1 + r) / (1 - r))) ^ 2 ≤ _
  nlinarith [sq_nonneg (Real.log ((1 + r) / (1 - r)))]
private lemma unifVarentropy_le {M : ℕ} (hM : 2 ≤ M) {s : ℝ} (hs : Real.log 2 ≤ s) :
    unifVarentropy M s ≤ (Real.exp (-s) + (M : ℝ)⁻¹) * (Real.log (2 * (M : ℝ))) ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  set r := Real.exp (-s); have hr_pos := Real.exp_pos (-s); have hr_half := exp_neg_le_half hs
  have hu_ge1 : 1 ≤ ((M : ℝ) * r + (1 - r)) / (1 - r) :=
    (one_le_div (by linarith)).mpr (by nlinarith)
  have hu_le : ((M : ℝ) * r + (1 - r)) / (1 - r) ≤ 2 * (M : ℝ) :=
    (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have hlog_le := pow_le_pow_left₀ (Real.log_nonneg hu_ge1)
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one hu_ge1) hu_le) 2
  have hq0_le : r + (1 - r) / (M : ℝ) ≤ r + (M : ℝ)⁻¹ := by
    rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hM_pos]
  have hq1_le : ((M : ℝ) - 1) * ((1 - r) / (M : ℝ)) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hM_pos]; nlinarith
  have hmul1 : (r + (1 - r) / (M : ℝ)) * (((M : ℝ) - 1) * ((1 - r) / (M : ℝ))) ≤ r + (M : ℝ)⁻¹ := by
    simpa only [mul_one] using mul_le_mul hq0_le hq1_le
      (mul_nonneg (by linarith) (div_nonneg (by linarith) hM_pos.le)) (by positivity)
  dsimp only [unifVarentropy]; exact mul_le_mul hmul1 hlog_le (sq_nonneg _) (by positivity)
private lemma unifEntropy_log_two {M : ℕ} (hM : 2 ≤ M) : unifEntropy M (Real.log 2) =
      (((M : ℝ) + 1) / (2 * (M : ℝ))) * Real.log ((M : ℝ) + 1) - Real.log 2 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [unifEntropy]; rw [show Real.exp (-Real.log 2) = 1 / 2 by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div],
    show (M : ℝ) * (1 / 2 : ℝ) + (1 - 1 / 2) = ((M : ℝ) + 1) / 2 by ring,
    show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num,
    Real.log_div (by positivity) (by norm_num), Real.log_inv]; field_simp [hM_ne]; ring
private lemma unifVarentropy_log_two {M : ℕ} (hM : 2 ≤ M) : unifVarentropy M (Real.log 2) =
      (((M : ℝ) ^ 2 - 1) / (4 * (M : ℝ) ^ 2)) * (Real.log ((M : ℝ) + 1)) ^ 2 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [unifVarentropy]; rw [show Real.exp (-Real.log 2) = 1 / 2 by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div],
    show ((M : ℝ) * (1 / 2 : ℝ) + (1 - 1 / 2)) / (1 - 1 / 2) = (M : ℝ) + 1 by ring]
  congr 1; field_simp [hM_ne]; ring

end ProductEntropyAndVarentropy

/-! ### 5. Mixing-time lower bound via Chebyshev on hypercube magnetization -/

section MixingTimeLowerBound
private noncomputable def bitMagnetization (d : ℕ) (u : Fin d → ZMod 2) : ℝ :=
  ∑ i : Fin d, if u i = 0 then (1 : ℝ) else (-1 : ℝ)
private lemma prodBit_moments (p : ZMod 2 → ℝ) (hp : p 0 + p 1 = 1) :
    ∀ d : ℕ, (∑ u : Fin d → ZMod 2, ∏ i : Fin d, p (u i)) = 1 ∧
      (∑ u : Fin d → ZMod 2, (∏ i : Fin d, p (u i)) * bitMagnetization d u) =
        (d : ℝ) * (p 0 - p 1) ∧
      (∑ u : Fin d → ZMod 2, (∏ i : Fin d, p (u i)) * (bitMagnetization d u) ^ 2) =
        (d : ℝ) + (d : ℝ) * ((d : ℝ) - 1) * (p 0 - p 1) ^ 2
  | 0 => by simp [bitMagnetization]
  | d + 1 => by
    obtain ⟨h0, h1, h2⟩ := prodBit_moments p hp d
    let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ ZMod 2)
    have hprod (b : ZMod 2) (w : Fin d → ZMod 2) :
        (∏ i : Fin (d + 1), p (e (b, w) i)) = p b * ∏ i : Fin d, p (w i) := by
      dsimp only [e]; rw [Fin.prod_univ_succ]; simp
    have hmag (b : ZMod 2) (w : Fin d → ZMod 2) : bitMagnetization (d + 1) (e (b, w)) =
        (if b = 0 then (1 : ℝ) else (-1 : ℝ)) + bitMagnetization d w := by
      dsimp only [e, bitMagnetization]; rw [Fin.sum_univ_succ]; simp
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have hsqb (b : ZMod 2) : (if b = 0 then (1 : ℝ) else (-1 : ℝ)) ^ 2 = 1 := by
      split_ifs <;> norm_num
    refine ⟨?_, ?_, ?_⟩
    · rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp_rw [hprod, ← Finset.mul_sum, h0, mul_one, sum_zmod_two_eq]; exact hp
    · rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp_rw [fun (b : ZMod 2) (w : Fin d → ZMod 2) ↦ show
        (∏ i : Fin (d + 1), p (e (b, w) i)) * bitMagnetization (d + 1) (e (b, w)) =
          (p b * (if b = 0 then (1 : ℝ) else (-1 : ℝ))) * (∏ i, p (w i)) +
            p b * ((∏ i, p (w i)) * bitMagnetization d w) by rw [hprod, hmag]; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1, mul_one, sum_zmod_two_eq]
      simp only [ite_true, h01.symm, ite_false]; push_cast
      linear_combination ((d : ℝ) * (p 0 - p 1)) * hp
    · rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp_rw [fun (b : ZMod 2) (w : Fin d → ZMod 2) ↦ show
        (∏ i : Fin (d + 1), p (e (b, w) i)) * (bitMagnetization (d + 1) (e (b, w))) ^ 2 =
          p b * (∏ i, p (w i)) + (2 * p b * (if b = 0 then (1 : ℝ) else (-1 : ℝ))) *
            ((∏ i, p (w i)) * bitMagnetization d w) +
            p b * ((∏ i, p (w i)) * (bitMagnetization d w) ^ 2) by
        rw [hprod, hmag]; linear_combination (p b * ∏ i, p (w i)) * hsqb b,
        Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1, h2, mul_one, sum_zmod_two_eq]
      simp only [ite_true, h01.symm, ite_false]; push_cast
      linear_combination (1 + (d : ℝ) + (d : ℝ) * ((d : ℝ) - 1) * (p 0 - p 1) ^ 2) * hp
private lemma sum_subset_le_div_sq {ι : Type*} [Fintype ι] (S : Finset ι) (w f : ι → ℝ)
    (hw : ∀ x, 0 ≤ w x) {c : ℝ} (hc : 0 < c) (hf : ∀ x ∈ S, c ^ 2 ≤ f x ^ 2) :
    ∑ x ∈ S, w x ≤ (∑ x : ι, w x * f x ^ 2) / c ^ 2 := by
  refine (le_div_iff₀' (sq_pos_of_pos hc)).mpr ?_; rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦
      mul_nonneg (hw x) (sq_nonneg _))
  rw [mul_comm (c ^ 2) (w x)]; exact mul_le_mul_of_nonneg_left (hf x hx) (hw x)
private lemma mixingTime_lower_bound (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (counterexampleDim n : ℝ) * Real.log (counterexampleDim n) -
      (counterexampleDim n : ℝ) * Real.log (8 / δ) ≤
      (cutoffTimeCounterexampleMatrix n - 1).ctmcMixingTime
        (cutoffTimeCounterexampleStationary n) (1 - δ) := by
  by_contra hlt; push Not at hlt; let d := counterexampleDim n; let M := counterexampleMod n
  let P := cutoffTimeCounterexampleMatrix n; let π := cutoffTimeCounterexampleStationary n
  let t := (P - 1).ctmcMixingTime π (1 - δ)
  have hd : 0 < d := counterexampleDim_pos n; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have ht_nn : 0 ≤ t := ctmcMixingTime_nonneg _ _ _
  let s := t / (2 * (d : ℝ)); let r := Real.exp (-s); have hr_pos : 0 < r := Real.exp_pos (-s)
  let W := bitMagnetization d; let μ0 := bitKernel s 0; have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hbit_sum : μ0 0 + μ0 1 = 1 := by simp [μ0, bitKernel, h01]; ring
  have hbit_diff : μ0 0 - μ0 1 = r := by simp [μ0, bitKernel, h01, r]; ring
  obtain ⟨_, _, hπ_W2⟩ := prodBit_moments (fun _ : ZMod 2 ↦ (1 / 2 : ℝ)) (by norm_num) d
  simp only [sub_self, sq, mul_zero, add_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, one_div, inv_pow] at hπ_W2; simp_rw [← sq] at hπ_W2
  obtain ⟨hμ_sum, hμ_W1, hμ_W2⟩ := prodBit_moments μ0 hbit_sum d; rw [hbit_diff] at hμ_W1 hμ_W2
  have hμ_var : ∑ u, (∏ i, μ0 (u i)) * (W u - (d : ℝ) * r) ^ 2 ≤ (d : ℝ) := by
    dsimp only [W]; simp_rw [fun u : Fin d → ZMod 2 ↦ show
      (∏ i, μ0 (u i)) * (bitMagnetization d u - (d : ℝ) * r) ^ 2 =
        (∏ i, μ0 (u i)) * (bitMagnetization d u) ^ 2 -
          2 * ((d : ℝ) * r) * ((∏ i, μ0 (u i)) * bitMagnetization d u) +
          ((d : ℝ) * r) ^ 2 * (∏ i, μ0 (u i)) by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hμ_W2, hμ_W1, hμ_sum]
    nlinarith [sq_nonneg r]
  let μ : CounterexampleState n → ℝ := (heatKernel P) t (0, 0)
  let c : ℝ := (1 / 2 : ℝ) * (d : ℝ) * r
  let A : Finset (CounterexampleState n) := Finset.univ.filter fun x ↦ c ≤ W x.1
  have hc_pos : 0 < c := by positivity
  have hμ_prob := isProbDist_heatKernel_row
    (isStochasticMatrix_cutoffTimeCounterexampleMatrix n) ht_nn (0, 0)
  have hπ_prob := isProbDist_cutoffTimeCounterexampleStationary n
  have hd_div_c2 : (d : ℝ) / c ^ 2 = 4 / ((d : ℝ) * r ^ 2) := by
    dsimp only [c]; field_simp [hd_pos.ne', hr_pos.ne']; ring
  have hπ_A : ∑ x ∈ A, π x ≤ 4 / ((d : ℝ) * r ^ 2) := by
    have hsum : ∑ x : CounterexampleState n, π x * (W x.1) ^ 2 = (d : ℝ) := by
      change ∑ x : (Fin d → ZMod 2) × ZMod M,
        (Fintype.card ((Fin d → ZMod 2) × ZMod M) : ℝ)⁻¹ * (W x.1) ^ 2 = _
      rw [Fintype.sum_prod_type]; simp_rw [show (Fintype.card ((Fin d → ZMod 2) × ZMod M) : ℝ)⁻¹ =
        ((2 : ℝ) ^ d)⁻¹ * (M : ℝ)⁻¹ by simp [ZMod.card, mul_comm],
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
      dsimp only [W]; exact (Finset.sum_congr rfl fun u _ ↦ by field_simp [hM_ne]).trans hπ_W2
    rw [← hd_div_c2, ← hsum]; exact sum_subset_le_div_sq A π (fun x ↦ W x.1) hπ_prob.nonneg hc_pos
      fun x hx ↦ pow_le_pow_left₀ hc_pos.le (Finset.mem_filter.mp hx).2 2
  have hμ_Ac : ∑ x ∈ Aᶜ, μ x ≤ 4 / ((d : ℝ) * r ^ 2) := by
    have hsum : ∑ x : CounterexampleState n, μ x * (W x.1 - (d : ℝ) * r) ^ 2 ≤ (d : ℝ) := by
      rw [Fintype.sum_prod_type]; have hu : ∑ a : ZMod M, unifKernel M (t / 2) 0 a = 1 := by
        simpa only [unifKernel, eq_comm] using sum_unifKernel M (t / 2) 0
      have hμ_prod (u : Fin d → ZMod 2) : (∑ a : ZMod M, μ (u, a) * (W u - (d : ℝ) * r) ^ 2) =
            (∏ i : Fin d, μ0 (u i)) * (W u - (d : ℝ) * r) ^ 2 := by
        have hterm (a : ZMod M) : μ (u, a) * (W u - (d : ℝ) * r) ^ 2 =
            ((∏ i : Fin d, μ0 (u i)) * (W u - (d : ℝ) * r) ^ 2) * unifKernel M (t / 2) 0 a := by
          dsimp only [μ, P, μ0, s, M, cutoffTimeCounterexampleMatrix]
          rw [heatKernel_productResampleMatrix hd]
          change ((∏ i : Fin d, bitKernel (t / (2 * (d : ℝ))) 0 (u i)) *
            unifKernel M (t / 2) 0 a) * (W u - (d : ℝ) * r) ^ 2 = _; ring
        rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.mul_sum, hu, mul_one]
      rw [Finset.sum_congr rfl fun u _ ↦ hμ_prod u]; exact hμ_var
    rw [← hd_div_c2]
    refine (sum_subset_le_div_sq Aᶜ μ (fun x ↦ W x.1 - (d : ℝ) * r) hμ_prob.nonneg hc_pos
      fun x hx ↦ ?_).trans (div_le_div_of_nonneg_right hsum (sq_nonneg c))
    have hlt' : W x.1 < c := not_le.mp fun hle ↦
      (Finset.mem_compl.mp hx) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    rw [show (W x.1 - (d : ℝ) * r) ^ 2 = ((d : ℝ) * r - W x.1) ^ 2 by ring]
    exact pow_le_pow_left₀ hc_pos.le (by dsimp only [c] at hlt' ⊢; linarith) 2
  have htv_ge : 1 - 8 / ((d : ℝ) * r ^ 2) ≤ tvDistVec μ π := by
    have htot := (Finset.sum_add_sum_compl A μ).trans hμ_prob.sum_eq_one
    have habs := abs_sum_sub_le_tvDistVec (hμ_prob.sum_eq_one.trans hπ_prob.sum_eq_one.symm) A
    rw [Finset.sum_sub_distrib] at habs
    change |∑ x ∈ A, μ x - ∑ x ∈ A, π x| ≤ tvDistVec μ π at habs
    linarith [le_abs_self (∑ x ∈ A, μ x - ∑ x ∈ A, π x),
      show 8 / ((d : ℝ) * r ^ 2) = 4 / ((d : ℝ) * r ^ 2) + 4 / ((d : ℝ) * r ^ 2) by ring]
  have htv_le : tvDistVec μ π ≤ 1 - δ := by
    rw [show μ = Pi.single (0, 0) (1 : ℝ) ᵥ* NormedSpace.exp (t • (P - 1)) by
      ext y; simp [μ, heatKernel_def, vecMul, dotProduct, Pi.single_apply]]
    exact (tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist (P - 1) π t (isProbDist_pi_single _)).trans
      (ctmcMaxTvDist_ctmcMixingTime_le_of_isIrreducible
        (isStochasticMatrix_cutoffTimeCounterexampleMatrix n)
        (isIrreducible_cutoffTimeCounterexampleMatrix n) hπ_prob
        (isStationaryMeasure_cutoffTimeCounterexampleMatrix n) (sub_pos.mpr hδ1))
  have hr2 : r ^ 2 = Real.exp (-t / (d : ℝ)) := by
    dsimp only [r, s]; rw [← Real.exp_nat_mul]; congr 1; field_simp [hd_pos.ne']; ring
  have hlog_lt : Real.log ((8 / δ) / (d : ℝ)) < -t / (d : ℝ) := by
    rw [Real.log_div (by positivity) hd_pos.ne', neg_div]
    have hdiv := (div_lt_div_iff_of_pos_right hd_pos).mpr hlt
    rw [sub_div, mul_div_cancel_left₀ _ hd_pos.ne', mul_div_cancel_left₀ _ hd_pos.ne'] at hdiv
    change t / (d : ℝ) < Real.log (d : ℝ) - Real.log (8 / δ) at hdiv; linarith
  have hexp_lt : 8 / δ < (d : ℝ) * r ^ 2 := by
    rw [hr2]; have h1 := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (by positivity)] at h1; exact (div_lt_iff₀' hd_pos).mp h1
  have h8_lt : 8 / ((d : ℝ) * r ^ 2) < δ := by
    rw [div_lt_iff₀ (by positivity)] at hexp_lt ⊢; linarith
  linarith

end MixingTimeLowerBound

/-! ### 6. Main counterexample theorems (`th:cutoff` concluding clause) -/

section CounterexampleTheorems
private lemma two_le_counterexampleMod (n : ℕ) : 2 ≤ counterexampleMod n :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow 3 (n + 2) (by omega)))
private lemma tendsto_counterexampleDim_atTop :
    Tendsto (fun n : ℕ ↦ (counterexampleDim n : ℝ)) atTop atTop := tendsto_atTop_mono (fun n ↦ by
    exact_mod_cast (show n ≤ counterexampleDim n by dsimp [counterexampleDim]; nlinarith))
    tendsto_natCast_atTop_atTop
private lemma tendsto_log_counterexampleDim_sub_atTop (C : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.log (counterexampleDim n) - C) atTop atTop :=
  tendsto_atTop_add_const_right atTop (-C)
    (Real.tendsto_log_atTop.comp tendsto_counterexampleDim_atTop)
private lemma tendsto_mixingTime_atTop {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ (cutoffTimeCounterexampleMatrix n - 1).ctmcMixingTime
      (cutoffTimeCounterexampleStationary n) ε) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_counterexampleDim_atTop.atTop_mul_atTop₀
    (tendsto_log_counterexampleDim_sub_atTop (Real.log (8 / (1 - ε)))))
  have hlb := mixingTime_lower_bound n (sub_pos.mpr hε1) (by linarith)
  rwa [sub_sub_cancel, ← mul_sub] at hlb
private lemma log_two_mul_pow_sq_le_exp {k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (hs : (k : ℝ) ^ 2 * Real.log 2 ≤ s) :
    (Real.log (2 * ((2 : ℝ) ^ (k ^ 3)))) ^ 2 ≤ 256 / (Real.log 2) ^ 2 * Real.exp s := by
  have hlog2_pos := Real.log_pos one_lt_two
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk3_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
  have hpoly : Real.log (2 * ((2 : ℝ) ^ (k ^ 3))) ≤ 2 * ((k : ℝ) ^ 3) * Real.log 2 := by
    rw [← pow_succ', Real.log_pow]; push_cast; nlinarith
  have h2M_ge1 : (1 : ℝ) ≤ 2 * ((2 : ℝ) ^ (k ^ 3)) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (k ^ 3) := one_le_pow₀ (by norm_num); linarith
  have hsq1 : (Real.log (2 * ((2 : ℝ) ^ (k ^ 3)))) ^ 2 ≤ 4 * ((k : ℝ) ^ 6) * (Real.log 2) ^ 2 :=
    (pow_le_pow_left₀ (Real.log_nonneg h2M_ge1) hpoly 2).trans_eq (by ring)
  have hs_nn : 0 ≤ s := le_trans (by positivity) hs
  have hexp4 : (s / 4) ^ 4 ≤ Real.exp s := by
    have h1 := pow_le_pow_left₀ (show (0 : ℝ) ≤ s / 4 by linarith)
      (show s / 4 ≤ Real.exp (s / 4) by linarith [Real.add_one_le_exp (s / 4)]) 4
    rwa [← Real.exp_nat_mul, show (4 : ℕ) * (s / 4) = s by push_cast; ring] at h1
  have hlow4 : (k : ℝ) ^ 8 * (Real.log 2) ^ 4 ≤ 256 * Real.exp s := by
    have h2 := pow_le_pow_left₀ (by positivity) hs 4
    linarith [show ((k : ℝ) ^ 2 * Real.log 2) ^ 4 = (k : ℝ) ^ 8 * (Real.log 2) ^ 4 by ring,
      show (s / 4) ^ 4 = s ^ 4 / 256 by ring]
  have h4k6 : 4 * (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := (mul_le_mul_of_nonneg_right
    (show (4 : ℝ) ≤ (k : ℝ) ^ 2 by nlinarith) (by positivity)).trans_eq (by ring)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hlog2_pos)]
  exact (mul_le_mul_of_nonneg_right hsq1 (by positivity)).trans
    ((show 4 * ((k : ℝ) ^ 6) * (Real.log 2) ^ 2 * (Real.log 2) ^ 2 =
      (4 * (k : ℝ) ^ 6) * (Real.log 2) ^ 4 by ring).trans_le
      ((mul_le_mul_of_nonneg_right h4k6 (by positivity)).trans hlow4))
private lemma maxRelVarentropy_mixingTime_le {ε : ℝ} (hεhalf : 1 / 2 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (maxRelVarentropy (cutoffTimeCounterexampleMatrix n)) (cutoffTimeCounterexampleStationary n)
        ((cutoffTimeCounterexampleMatrix n - 1).ctmcMixingTime
          (cutoffTimeCounterexampleStationary n) ε) ≤ C := by
  let C : ℝ := 32 / (1 - ε) + 512 / (Real.log 2) ^ 2; refine ⟨C, by positivity, ?_⟩
  filter_upwards [(tendsto_log_counterexampleDim_sub_atTop (Real.log (8 / (1 - ε)))).eventually
    (eventually_ge_atTop (2 * Real.log 2))] with n hn
  let d := counterexampleDim n; let M := counterexampleMod n
  have hlb := mixingTime_lower_bound n (sub_pos.mpr hε1) (by linarith)
  rw [sub_sub_cancel, ← mul_sub] at hlb
  generalize ht_eq : (cutoffTimeCounterexampleMatrix n - 1).ctmcMixingTime
    (cutoffTimeCounterexampleStationary n) ε = t at hlb ⊢
  have hd := counterexampleDim_pos n; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hM_ge2 := two_le_counterexampleMod n
  have ht_ge : (d : ℝ) * (2 * Real.log 2) ≤ t := (mul_le_mul_of_nonneg_left hn hd_pos.le).trans hlb
  have ht_pos : 0 < t :=
    lt_of_lt_of_le (mul_pos hd_pos (mul_pos zero_lt_two (Real.log_pos one_lt_two))) ht_ge
  have hs1 : Real.log 2 ≤ t / (2 * (d : ℝ)) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hs2_ge : Real.log 2 ≤ t / 2 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [Real.log_pos one_lt_two]
  change (maxRelVarentropy (productResampleMatrix d M))
    (fun _ ↦ (Fintype.card ((Fin d → ZMod 2) × ZMod M) : ℝ)⁻¹) t ≤ C
  rw [(maxRelEntropy_and_varentropy_productResampleMatrix hd hM_ge2 ht_pos).2]
  have hbit := mul_le_mul_of_nonneg_left (bitVarentropy_le_four_mul_exp hs1) hd_pos.le
  have hunif := unifVarentropy_le hM_ge2 hs2_ge
  have hbit_bound : (d : ℝ) * (4 * Real.exp (-2 * (t / (2 * (d : ℝ))))) ≤ 32 / (1 - ε) := by
    have hexp := Real.exp_le_exp.mpr (show -2 * (t / (2 * (d : ℝ))) ≤
      Real.log ((8 / (1 - ε)) / (d : ℝ)) by
      rw [Real.log_div (by positivity) hd_pos.ne']
      have hdiv := (div_le_div_iff_of_pos_right hd_pos).mpr hlb
      rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd.ne')] at hdiv
      have hsimp : -2 * (t / (2 * (d : ℝ))) = -(t / (d : ℝ)) := by field_simp [hd_pos.ne']
      rw [hsimp]; change -(t / (counterexampleDim n : ℝ)) ≤ _; linarith)
    rw [Real.exp_log (by positivity)] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ))
    have hid : 4 * (d : ℝ) * ((8 / (1 - ε)) / (d : ℝ)) = 32 / (1 - ε) := by
      field_simp [hd_pos.ne']; ring
    linarith
  have hd_cast : (d : ℝ) = ((n + 2 : ℕ) : ℝ) ^ 2 := by dsimp [d, counterexampleDim]; push_cast; ring
  have hM_cast : (M : ℝ) = (2 : ℝ) ^ ((n + 2) ^ 3) := by
    dsimp [M, counterexampleMod]; rw [Nat.cast_pow, Nat.cast_ofNat]
  let s₀ : ℝ := ((n + 2 : ℕ) : ℝ) ^ 2 * Real.log 2
  have hexp_le : Real.exp (-(t / 2)) ≤ Real.exp (-s₀) :=
    Real.exp_le_exp.mpr (by dsimp [s₀]; rw [← hd_cast]; linarith)
  have hM_inv_le : (M : ℝ)⁻¹ ≤ Real.exp (-s₀) := by
    rw [show (M : ℝ) = Real.exp (((n + 2) ^ 3 : ℕ) * Real.log 2) by
      rw [hM_cast, ← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm], ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (by omega : 2 ≤ 3))
      (Real.log_pos one_lt_two).le))
  have hunif_bound : (Real.exp (-(t / 2)) + (M : ℝ)⁻¹) * (Real.log (2 * (M : ℝ))) ^ 2 ≤
      512 / (Real.log 2) ^ 2 := (mul_le_mul (add_le_add hexp_le hM_inv_le)
    (hM_cast ▸ log_two_mul_pow_sq_le_exp (by omega : 2 ≤ n + 2) le_rfl)
    (sq_nonneg _) (by positivity)).trans_eq (by
    rw [← two_mul, show (2 * Real.exp (-s₀)) * (256 / (Real.log 2) ^ 2 * Real.exp s₀) =
      (512 / (Real.log 2) ^ 2) * (Real.exp (-s₀) * Real.exp s₀) by ring,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
  dsimp only [C]; linarith

/-- Entropic concentration at $t_{\mathrm{mix}}^{(n)}(\varepsilon)$ for $\varepsilon \in (1/2, 1)$.
-/
theorem entropic_concentration_cutoffTimeCounterexampleMatrix {ε : ℝ}
    (hεhalf : 1 / 2 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ (1 + Real.sqrt ((maxRelVarentropy (cutoffTimeCounterexampleMatrix n))
        (cutoffTimeCounterexampleStationary n)
        ((cutoffTimeCounterexampleMatrix n - 1).ctmcMixingTime
          (cutoffTimeCounterexampleStationary n) ε))) /
      ((cutoffTimeCounterexampleMatrix n - 1).ctmcMixingTime
        (cutoffTimeCounterexampleStationary n) ε /
        (relaxTime (cutoffTimeCounterexampleMatrix n)) (cutoffTimeCounterexampleStationary n)))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC_ev⟩ := maxRelVarentropy_mixingTime_le hεhalf hε1
  have htrel_pos (n : ℕ) := relaxTime_pos_of_isIrreducible
    (isStochasticMatrix_cutoffTimeCounterexampleMatrix n)
    (isIrreducible_cutoffTimeCounterexampleMatrix n)
    (isProbDist_cutoffTimeCounterexampleStationary n)
    (isStationaryMeasure_cutoffTimeCounterexampleMatrix n)
  have hdenom_top := (tendsto_log_counterexampleDim_sub_atTop
    (Real.log (8 / (1 - ε)))).atTop_div_const (by norm_num : (0 : ℝ) < 4)
  have hupper : Tendsto (fun n : ℕ ↦
      (1 + Real.sqrt C) / ((Real.log (counterexampleDim n) - Real.log (8 / (1 - ε))) / 4))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := 1 + Real.sqrt C)).mul (tendsto_inv_atTop_zero.comp hdenom_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun n ↦
      div_nonneg (by positivity) (div_nonneg (ctmcMixingTime_nonneg _ _ _) (htrel_pos n).le)) ?_
  filter_upwards [hC_ev, hdenom_top.eventually (eventually_gt_atTop 0)] with n hnC hden
  let d := counterexampleDim n
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (counterexampleDim_pos n)
  have hlb := mixingTime_lower_bound n (sub_pos.mpr hε1) (by linarith)
  rw [sub_sub_cancel, ← mul_sub] at hlb
  refine div_le_div₀ (by positivity) (add_le_add_right (Real.sqrt_le_sqrt hnC) 1) hden ?_
  rw [show (Real.log (d : ℝ) - Real.log (8 / (1 - ε))) / 4 =
    ((d : ℝ) * (Real.log (d : ℝ) - Real.log (8 / (1 - ε)))) / (4 * (d : ℝ)) by
    field_simp [hd_pos.ne'], div_le_div_iff₀ (by positivity) (htrel_pos n)]
  exact mul_le_mul hlb (relaxTime_cutoffTimeCounterexampleMatrix_le n)
    (htrel_pos n).le (ctmcMixingTime_nonneg _ _ _)

/-- The counterexample sequence exhibits ratio cutoff (`HasRatioCutoff`). -/
theorem hasRatioCutoff_cutoffTimeCounterexampleMatrix :
    HasRatioCutoff cutoffTimeCounterexampleMatrix cutoffTimeCounterexampleStationary :=
  hasRatioCutoff_of_entropic_concentration isStochasticMatrix_cutoffTimeCounterexampleMatrix
    isIrreducible_cutoffTimeCounterexampleMatrix isProbDist_cutoffTimeCounterexampleStationary
    isStationaryMeasure_cutoffTimeCounterexampleMatrix fun ε hεhalf hε1 ↦
      (tendsto_ctmcMixingTime_div_relaxTime_mul_one_add_sqrt_atTop_iff
        isStochasticMatrix_cutoffTimeCounterexampleMatrix
        isIrreducible_cutoffTimeCounterexampleMatrix
        isProbDist_cutoffTimeCounterexampleStationary
        isStationaryMeasure_cutoffTimeCounterexampleMatrix ε).mpr
        ⟨(tendsto_mixingTime_atTop (by linarith) hε1).eventually (eventually_gt_atTop 0),
          entropic_concentration_cutoffTimeCounterexampleMatrix hεhalf hε1⟩

/-- The counterexample sequence exhibits continuous-time TV cutoff at
$t_{\mathrm{mix}}^{(n)}(1/4)$. -/
theorem hasContCutoff_cutoffTimeCounterexampleMatrix : HasContCutoff
      (fun n t ↦ (cutoffTimeCounterexampleMatrix n - 1).ctmcMaxTvDist
        (cutoffTimeCounterexampleStationary n) t)
      (fun n ↦ (cutoffTimeCounterexampleMatrix n - 1).ctmcMixingTime
        (cutoffTimeCounterexampleStationary n) (1 / 4)) :=
  hasContCutoff_of_hasRatioCutoff isStochasticMatrix_cutoffTimeCounterexampleMatrix
    isIrreducible_cutoffTimeCounterexampleMatrix isProbDist_cutoffTimeCounterexampleStationary
    isStationaryMeasure_cutoffTimeCounterexampleMatrix hasRatioCutoff_cutoffTimeCounterexampleMatrix

private lemma maxRelEntropy_and_varentropy_counterexampleTime (n : ℕ) :
    (maxRelEntropy (cutoffTimeCounterexampleMatrix n))
      (cutoffTimeCounterexampleStationary n) (cutoffTimeCounterexampleTime n) =
      (counterexampleDim n : ℝ) * bitEntropy (Real.log 2 / (counterexampleDim n : ℝ)) +
        unifEntropy (counterexampleMod n) (Real.log 2) ∧
    (maxRelVarentropy (cutoffTimeCounterexampleMatrix n))
      (cutoffTimeCounterexampleStationary n) (cutoffTimeCounterexampleTime n) =
      (counterexampleDim n : ℝ) * bitVarentropy (Real.log 2 / (counterexampleDim n : ℝ)) +
        unifVarentropy (counterexampleMod n) (Real.log 2) := by
  have hd_ne : (counterexampleDim n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (counterexampleDim_pos n).ne'
  have hs1 : cutoffTimeCounterexampleTime n / (2 * (counterexampleDim n : ℝ)) =
      Real.log 2 / (counterexampleDim n : ℝ) := by
    dsimp [cutoffTimeCounterexampleTime]; field_simp [hd_ne]
  have hs2 : cutoffTimeCounterexampleTime n / 2 = Real.log 2 := by
    dsimp [cutoffTimeCounterexampleTime]; ring
  have h := maxRelEntropy_and_varentropy_productResampleMatrix
    (counterexampleDim_pos n) (two_le_counterexampleMod n) (cutoffTimeCounterexampleTime_pos n)
  rwa [hs1, hs2] at h

/-- At $t_n = 2 \log 2$,
$\mathrm{d}_{\mathrm{KL}}^\star(t_n) / (1 + \sqrt{\mathscr{V}_{\mathrm{KL}}^\star(t_n)}) \to 1$. -/
theorem tendsto_maxRelEntropy_div_one_add_sqrt_cutoffTimeCounterexample :
    Tendsto (fun n ↦ (maxRelEntropy (cutoffTimeCounterexampleMatrix n))
        (cutoffTimeCounterexampleStationary n) (cutoffTimeCounterexampleTime n) /
      (1 + Real.sqrt ((maxRelVarentropy (cutoffTimeCounterexampleMatrix n))
        (cutoffTimeCounterexampleStationary n) (cutoffTimeCounterexampleTime n))))
      atTop (𝓝 1) := by
  let d : ℕ → ℝ := fun n ↦ (counterexampleDim n : ℝ)
  let M : ℕ → ℝ := fun n ↦ (counterexampleMod n : ℝ)
  let L : ℕ → ℝ := fun n ↦ (((n + 2) ^ 3 : ℕ) : ℝ) * Real.log 2
  let E : ℕ → ℝ := fun n ↦ (maxRelEntropy (cutoffTimeCounterexampleMatrix n))
    (cutoffTimeCounterexampleStationary n) (cutoffTimeCounterexampleTime n)
  let V : ℕ → ℝ := fun n ↦ (maxRelVarentropy (cutoffTimeCounterexampleMatrix n))
    (cutoffTimeCounterexampleStationary n) (cutoffTimeCounterexampleTime n)
  change Tendsto (fun n ↦ E n / (1 + Real.sqrt (V n))) atTop (𝓝 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL_pos : ∀ n, 0 < L n := fun n ↦ by dsimp [L]; positivity
  have hd_pos : ∀ n, 0 < d n := fun n ↦ Nat.cast_pos.mpr (counterexampleDim_pos n)
  have hM_ne : ∀ n, M n ≠ 0 := fun n ↦ Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hM_eq : ∀ n, Real.log (M n) = L n := fun n ↦ by
    dsimp [M, L, counterexampleMod]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hn_le_cube (n : ℕ) : n ≤ (n + 2) ^ 3 :=
    (by omega : n ≤ n + 2).trans (le_self_pow₀ (by omega) (by omega))
  have hLinv_zero : Tendsto (fun n ↦ (L n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    ((tendsto_atTop_mono (fun n ↦ by exact_mod_cast hn_le_cube n)
      tendsto_natCast_atTop_atTop).atTop_mul_const hlog2_pos)
  have hd_div_L : Tendsto (fun n ↦ d n / L n) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp ((tendsto_atTop_mono (fun n : ℕ ↦
      (by exact_mod_cast (show n ≤ n + 2 by omega) : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ)))
      tendsto_natCast_atTop_atTop).atTop_mul_const hlog2_pos)).congr fun n ↦ ?_
    dsimp [Function.comp_def, L, d, counterexampleDim]; push_cast
    field_simp [(by linarith [Nat.cast_nonneg (α := ℝ) n] : ((n : ℝ) + 2) ≠ 0), hlog2_pos.ne']
  have hMinv_zero : Tendsto (fun n ↦ (M n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun n ↦ by
      dsimp [M, counterexampleMod]; exact_mod_cast (hn_le_cube n).trans Nat.lt_two_pow_self.le)
      tendsto_natCast_atTop_atTop)
  have hlogM1_div_L : Tendsto (fun n ↦ Real.log (M n + 1) / L n) atTop (𝓝 1) := by
    have hupper1 : Tendsto (fun n ↦ 1 + Real.log 2 * (L n)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hLinv_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper1
      (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [← hM_eq n]; exact (one_le_div ((hM_eq n).symm ▸ hL_pos n)).mpr
        (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (by linarith))
    · have hM_ge2 : (2 : ℝ) ≤ M n := by
        dsimp [M, counterexampleMod]; exact_mod_cast two_le_counterexampleMod n
      have hlog_le : Real.log (M n + 1) ≤ L n + Real.log 2 := by
        rw [← hM_eq n, ← Real.log_mul (hM_ne n) two_ne_zero]
        exact Real.log_le_log (by linarith) (by linarith)
      exact (div_le_div_of_nonneg_right hlog_le (hL_pos n).le).trans_eq
        (by field_simp [(hL_pos n).ne'])
  have hnum_lim : Tendsto (fun n ↦ E n / L n) atTop (𝓝 (1 / 2)) := by
    have hunif_lim : Tendsto (fun n ↦ unifEntropy (counterexampleMod n) (Real.log 2) / L n)
        atTop (𝓝 (1 / 2)) := by
      simp_rw [fun n ↦ show unifEntropy (counterexampleMod n) (Real.log 2) / L n =
        (1 / 2 + (1 / 2) * (M n)⁻¹) * (Real.log (M n + 1) / L n) - Real.log 2 * (L n)⁻¹ by
        rw [unifEntropy_log_two (two_le_counterexampleMod n)]; dsimp only [M]
        have hMn : (counterexampleMod n : ℝ) ≠ 0 := hM_ne n; field_simp [hMn, (hL_pos n).ne']]
      simpa using (((tendsto_const_nhds (x := (1 / 2 : ℝ))).add
        ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hMinv_zero)).mul hlogM1_div_L).sub
        ((tendsto_const_nhds (x := Real.log 2)).mul hLinv_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      hunif_lim (by simpa using hunif_lim.add hd_div_L) (fun n ↦ ?_) (fun n ↦ ?_)
    · dsimp only [E]; rw [(maxRelEntropy_and_varentropy_counterexampleTime n).1]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_of_le
        (mul_nonneg (hd_pos n).le (bitEntropy_nonneg (div_pos hlog2_pos (hd_pos n)))) le_rfl)
        (hL_pos n).le
    · dsimp only [E]; rw [(maxRelEntropy_and_varentropy_counterexampleTime n).1, add_div,
        add_comm _ (unifEntropy _ _ / L n)]
      refine add_le_add_right (div_le_div_of_nonneg_right ?_ (hL_pos n).le) _
      have hs1 := div_pos hlog2_pos (hd_pos n)
      have hexp1 : Real.exp (-2 * (Real.log 2 / d n)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [bitEntropy_le_exp hs1, hd_pos n]
  have hvar_sq_lim : Tendsto (fun n ↦ V n / (L n) ^ 2) atTop (𝓝 (1 / 4)) := by
    have hunif_lim : Tendsto (fun n ↦ unifVarentropy (counterexampleMod n) (Real.log 2) / (L n) ^ 2)
        atTop (𝓝 (1 / 4)) := by
      simp_rw [fun n ↦ show unifVarentropy (counterexampleMod n) (Real.log 2) / (L n) ^ 2 =
        (1 / 4 - (1 / 4) * ((M n)⁻¹) ^ 2) * (Real.log (M n + 1) / L n) ^ 2 by
        rw [unifVarentropy_log_two (two_le_counterexampleMod n)]; dsimp only [M]
        have hMn : (counterexampleMod n : ℝ) ≠ 0 := hM_ne n; field_simp [hMn, (hL_pos n).ne']]
      simpa using ((tendsto_const_nhds (x := (1 / 4 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul (hMinv_zero.pow 2))).mul (hlogM1_div_L.pow 2)
    have h4d_lim : Tendsto (fun n ↦ (4 * d n) / (L n) ^ 2) atTop (𝓝 0) := by
      rw [show (fun n ↦ (4 * d n) / (L n) ^ 2) = fun n ↦ 4 * (d n / L n) * (L n)⁻¹ by ext n; ring]
      simpa using ((tendsto_const_nhds (x := (4 : ℝ))).mul hd_div_L).mul hLinv_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      hunif_lim (by simpa using hunif_lim.add h4d_lim) (fun n ↦ ?_) (fun n ↦ ?_)
    · dsimp only [V]; rw [(maxRelEntropy_and_varentropy_counterexampleTime n).2]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_of_le
        (mul_nonneg (hd_pos n).le (bitVarentropy_nonneg (div_pos hlog2_pos (hd_pos n)))) le_rfl)
        (sq_nonneg (L n))
    · dsimp only [V]; rw [(maxRelEntropy_and_varentropy_counterexampleTime n).2, add_div,
        add_comm _ (unifVarentropy _ _ / (L n) ^ 2)]
      refine add_le_add_right (div_le_div_of_nonneg_right ?_ (sq_nonneg (L n))) _
      nlinarith [bitVarentropy_le_four (div_pos hlog2_pos (hd_pos n)), hd_pos n]
  have hden_lim : Tendsto (fun n ↦ (1 + Real.sqrt (V n)) / L n) atTop (𝓝 (1 / 2)) := by
    have hsqrt_lim : Tendsto (fun n ↦ Real.sqrt (V n) / L n) atTop (𝓝 (1 / 2)) := by
      simp_rw [fun n ↦ show Real.sqrt (V n) / L n = Real.sqrt (V n / (L n) ^ 2) by
        rw [Real.sqrt_div (maxRelVarentropy_nonneg
          (isStochasticMatrix_cutoffTimeCounterexampleMatrix n)
          (cutoffTimeCounterexampleStationary n)
          (cutoffTimeCounterexampleTime_pos n).le), Real.sqrt_sq (hL_pos n).le]]
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact (Real.continuous_sqrt.tendsto (1 / 4)).comp hvar_sq_lim
    simp_rw [fun n ↦ show (1 + Real.sqrt (V n)) / L n = (L n)⁻¹ + Real.sqrt (V n) / L n by ring]
    simpa using hLinv_zero.add hsqrt_lim
  have hdiv := hnum_lim.div hden_lim (by norm_num : (1 / 2 : ℝ) ≠ 0)
  rw [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hdiv
  exact hdiv.congr fun n ↦ div_div_div_cancel_right₀ (hL_pos n).ne' _ _

/-- For every $\varepsilon \in (0, 1)$, $t_n / t_{\mathrm{mix}}^{(n)}(\varepsilon) \to 0$. -/
theorem tendsto_cutoffTimeCounterexampleTime_div_ctmcMixingTime_zero {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ cutoffTimeCounterexampleTime n /
      (cutoffTimeCounterexampleMatrix n - 1).ctmcMixingTime
        (cutoffTimeCounterexampleStationary n) ε) atTop (𝓝 0) := by
  have hmul := (tendsto_const_nhds (x := 2 * Real.log 2)).mul
    (tendsto_inv_atTop_zero.comp (tendsto_mixingTime_atTop hε0 hε1))
  rw [mul_zero] at hmul; exact hmul.congr fun n ↦ (div_eq_mul_inv _ _).symm

/-- Consequently, $t_n / t_{\mathrm{mix}}^{(n)}(\varepsilon)$ does not converge to $1$,
refuting the unguarded concluding clause of `\label{th:cutoff}`. -/
theorem not_tendsto_cutoffTimeCounterexampleTime_div_ctmcMixingTime_one {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ¬ Tendsto (fun n ↦ cutoffTimeCounterexampleTime n /
      (cutoffTimeCounterexampleMatrix n - 1).ctmcMixingTime
        (cutoffTimeCounterexampleStationary n) ε) atTop (𝓝 1) := fun h1 ↦
  zero_ne_one (tendsto_nhds_unique
    (tendsto_cutoffTimeCounterexampleTime_div_ctmcMixingTime_zero hε0 hε1) h1)

end CounterexampleTheorems

end Papers.arxiv_2102_05597

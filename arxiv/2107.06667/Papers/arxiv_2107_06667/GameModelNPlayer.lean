module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dai Pra Paolo, Sartori Elena, Tolotti
   Marco, "Polarization and coherence in mean field games driven by private and social utility",
   arXiv:2107.06667 (v1), https://arxiv.org/abs/2107.06667. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_06667.Defs
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Section 2.1: $N$-Player Binary Strategic Game, Kolmogorov Forward Law, and HJB System

This module formalizes all analytical results of Section 2 of `arXiv:2107.06667v1` under standard
Lean axioms:
- the quadratic jump-rate minimization identity and uniqueness of $a_*(p) = p^-$, together with a
  counterexample confirming the sign of the quadratic running cost in line 222;
- generator-drift duality, initial product-law marginals, and Carathéodory existence, uniqueness,
  nonnegativity, and probability conservation for the $N$-player forward Kolmogorov equation;
- a priori bounds, global existence, uniqueness, and dynamic-programming Nash equilibrium
  verification for the $N$-player Hamilton-Jacobi-Bellman (HJB) ODE system (``,
  ``);
- optimal feedback verification and existence for the $N$-player Nash equilibrium
  (``, ``; see `GameModelNPlayerUniqueness` for a.e. uniqueness).

## Main declarations

- `Papers.arxiv_2107_06667.quadJumpCost_sub_opt`,
  `Papers.arxiv_2107_06667.negPart_min_eq_iff`: exact quadratic regret identity and unique
  optimality of $a_*(p) = p^-$.
- `Papers.arxiv_2107_06667.existsUnique_isNPlayerStateLaw`,
  `Papers.arxiv_2107_06667.sum_nPlayerStateLaw`,
  `Papers.arxiv_2107_06667.nPlayerStateLaw_nonneg`: forward Kolmogorov well-posedness and
  stochasticity for the $N$-player Markov chain.
- `Papers.arxiv_2107_06667.existsUnique_isNPlayerHJBSolution`,
  `Papers.arxiv_2107_06667.isNPlayerNash_nPlayerFeedbackOfValue`: global existence, uniqueness,
  and Nash equilibrium verification for the $N$-player HJB system.
## Source correspondence

- `Polarization_coherence_arxive.tex` (`arXiv:2107.06667v1`), Section 2.1 (``,
  lines 174–228: ``, ``, ``).

## Formalization Notes

- In line 222, the minimization problem is printed as $\arg\min_{a \ge 0} [ap - \frac{1}{2}a^2]$,
  which is unbounded below (`unboundedBelow_quadJumpCost_printed`); the intended running-cost
  Hamiltonian is $ap + \frac{1}{2}a^2$ as in `` and ``.
-/

public section

namespace Papers.arxiv_2107_06667

open MeasureTheory ProbabilityTheory GameTheory Set

/-! ### Private Finset, calculus, and interval-trapping helpers -/

private lemma finset_sum_integrableOn {α : Type*} {s : Finset α} {f : α → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ a ∈ s, IntegrableOn (f a) S volume) :
    IntegrableOn (fun t ↦ ∑ a ∈ s, f a t) S volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun t ↦ ∑ b ∈ insert a s, f b t) = f a + fun t ↦ ∑ b ∈ s, f b t from
      funext fun t ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma finset_sum_continuousOn {α : Type*} {s : Finset α} {f : α → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ a ∈ s, ContinuousOn (f a) S) : ContinuousOn (fun t ↦ ∑ a ∈ s, f a t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const (c := (0 : ℝ)) (s := S))
  | @insert a s ha ih =>
    rw [show (fun t ↦ ∑ b ∈ insert a s, f b t) = f a + fun t ↦ ∑ b ∈ s, f b t from
      funext fun t ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma finset_sum_intervalIntegral {α : Type*} {s : Finset α} {f : α → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∑ i ∈ s, ∫ t in a..b, f i t = ∫ t in a..b, ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h2 : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
      simpa [Finset.sum_fn] using IntervalIntegrable.sum s h2
    simp only [Finset.sum_insert hi]
    rw [ih h2, ← intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum]

private lemma intervalIntegrable_Icc {f : ℝ → ℝ} {a b u v : ℝ}
    (hf : IntegrableOn f (Icc a b) volume) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    IntervalIntegrable f volume u v :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr (hf.mono_set (Icc_subset_Icc hu.1 hv.2))

private lemma integral_eq_sub_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf' : ContinuousOn f' (Icc a b)) : ∫ t in a..b, f' t = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
    (fun t ht ↦ (hderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (uIcc_of_le hab ▸ hf').intervalIntegrable

private lemma nonpos_of_sub_nonpos_on_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (ha : f a ≤ 0)
    (hstep : ∀ r₀ r, a ≤ r₀ → r₀ ≤ r → r ≤ b → (∀ s ∈ Icc r₀ r, 0 ≤ f s) → f r - f r₀ ≤ 0) :
    ∀ r ∈ Icc a b, f r ≤ 0 := by
  intro r hr; by_contra hgt; push Not at hgt
  let S : Set ℝ := { s ∈ Icc a r | f s ≤ 0 }
  have haS : a ∈ S := ⟨⟨le_rfl, hr.1⟩, ha⟩
  have hS_bdd : BddAbove S := ⟨r, fun _ hs ↦ hs.1.2⟩
  set r₀ := sSup S
  have hr₀_ge : a ≤ r₀ := le_csSup hS_bdd haS
  have hr₀_le : r₀ ≤ r := csSup_le ⟨a, haS⟩ fun _ hs ↦ hs.1.2
  have hf_sub : ContinuousOn f (Icc a r) := hcont.mono (Icc_subset_Icc_right hr.2)
  have hr₀_mem : r₀ ∈ S :=
    (hf_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem ⟨a, haS⟩ hS_bdd
  have hf_nn : ∀ s ∈ Icc r₀ r, 0 ≤ f s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hts
    · rcases eq_or_lt_of_le hr₀_le with htr | hlt
      · rw [htr]; exact hgt.le
      have hlim := (hf_sub r₀ ⟨hr₀_ge, hr₀_le⟩).mono_left
        (nhdsWithin_mono _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hr₀_ge)))
      have : (nhdsWithin r₀ (Ioc r₀ r)).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; exact nhdsGT_neBot r₀
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      by_contra hlt'; push Not at hlt'
      exact not_le_of_gt hw.1 (le_csSup hS_bdd ⟨⟨hr₀_ge.trans hw.1.le, hw.2⟩, hlt'.le⟩)
    · by_contra hlt; push Not at hlt
      exact not_le_of_gt hts (le_csSup hS_bdd ⟨⟨hr₀_ge.trans hs.1, hs.2⟩, hlt.le⟩)
  linarith [hr₀_mem.2, hstep r₀ r hr₀_ge hr₀_le hr.2 hf_nn]

private def clampReal (M r : ℝ) : ℝ := max (-M) (min M r)

private lemma abs_clampReal_le {M : ℝ} (hM : 0 ≤ M) (r : ℝ) : |clampReal M r| ≤ M := by
  dsimp [clampReal]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampReal_eq_self {M r : ℝ} (hr : |r| ≤ M) : clampReal M r = r := by
  dsimp [clampReal]; rw [abs_le] at hr; rw [min_eq_right hr.2, max_eq_right hr.1]

private lemma abs_clampReal_sub_le (M r₁ r₂ : ℝ) :
    |clampReal M r₁ - clampReal M r₂| ≤ |r₁ - r₂| :=
  le_trans
    (by simpa [clampReal, max_comm] using abs_max_sub_max_le_abs (min M r₁) (min M r₂) (-M))
    (by simpa using abs_min_sub_min_le_max M r₁ M r₂)

private lemma abs_negPart_sub_le (r₁ r₂ : ℝ) : |negPart r₁ - negPart r₂| ≤ |r₁ - r₂| := by
  simp only [negPart_apply]
  exact (abs_max_sub_max_le_abs (-r₁) (-r₂) 0).trans_eq
    (by rw [show -r₁ - -r₂ = -(r₁ - r₂) by ring, abs_neg])

private lemma glue_continuousOn_Icc {E : Type*} [TopologicalSpace E] {f g : ℝ → E}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b c)) (heq : f b = g b) :
    ContinuousOn (fun t ↦ if t ≤ b then f t else g t) (Icc a c) := by
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  refine ContinuousOn.if ?_ (hf.mono fun t ht ↦ ?_) (hg.mono fun t ht ↦ ?_)
  · intro t ht
    have htb : t ≤ b := isClosed_Iic.closure_subset_iff.mpr Subset.rfl ht.2.1
    have hbt : b ≤ t := by
      by_contra hlt; push Not at hlt
      exact ht.2.2 (interior_maximal Iio_subset_Iic_self isOpen_Iio hlt)
    rw [le_antisymm htb hbt]; exact heq
  · have htb : t ≤ b := isClosed_Iic.closure_subset_iff.mpr Subset.rfl ht.2
    rcases ht.1 with h1 | h2; · exact h1
    · exact ⟨hab.trans h2.1, htb⟩
  · have hbt : b ≤ t := isClosed_Ici.closure_subset_iff.mpr (fun _ hx ↦ le_of_not_ge hx) ht.2
    rcases ht.1 with h1 | h2; · exact ⟨hbt, h1.2.trans hbc⟩
    · exact h2

private lemma sign_mul_self_eq_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

/-! ### Part A: Optimal jump rate and quadratic regret identity -/

/-- Exact quadratic regret identity for the jump-rate minimization problem
$a \mapsto a p + \frac{1}{2} a^2$ on $[0, \infty)$: the excess over $-\frac{1}{2}(p^-)^2$ splits
into the quadratic gap $\frac{1}{2}(a - p^-)^2$ and the complementary slackness $a \max(p, 0)$. -/
theorem quadJumpCost_sub_opt (p a : ℝ) :
    (1 / 2 : ℝ) * a ^ 2 + a * p - (-(1 / 2 : ℝ) * (negPart p) ^ 2) =
      (1 / 2 : ℝ) * (a - negPart p) ^ 2 + a * max p 0 := by
  simp only [negPart_apply]; rcases le_total p 0 with hp | hp
  · rw [max_eq_left (neg_nonneg.mpr hp), max_eq_right hp]; ring
  · rw [max_eq_right (neg_nonpos.mpr hp), max_eq_left hp]; ring

/-- Nonnegativity of the negative part $p^- = \max(-p, 0)$. -/
theorem negPart_nonneg (p : ℝ) : 0 ≤ negPart p := by
  simp only [negPart_apply, le_max_iff, le_refl, or_true]

/-- Lower bound $-\frac{1}{2}(p^-)^2 \le a p + \frac{1}{2} a^2$ for every $a \ge 0$. -/
theorem negPart_min_le {p a : ℝ} (ha : 0 ≤ a) :
    -(1 / 2 : ℝ) * (negPart p) ^ 2 ≤ a * p + (1 / 2 : ℝ) * a ^ 2 := by
  have := quadJumpCost_sub_opt p a
  have h1 : 0 ≤ (1 / 2 : ℝ) * (a - negPart p) ^ 2 := by positivity
  have h2 : 0 ≤ a * max p 0 := mul_nonneg ha (le_max_right p 0)
  linarith

/-- Attainment of the minimum value $-\frac{1}{2}(p^-)^2$ at $a = p^-$. -/
theorem negPart_min_eq (p : ℝ) :
    negPart p * p + (1 / 2 : ℝ) * (negPart p) ^ 2 = -(1 / 2 : ℝ) * (negPart p) ^ 2 := by
  have := quadJumpCost_sub_opt p (negPart p)
  have hslack : negPart p * max p 0 = 0 := by
    simp only [negPart_apply]; rcases le_total p 0 with hp | hp
    · rw [max_eq_right hp, mul_zero]
    · rw [max_eq_right (neg_nonpos.mpr hp), zero_mul]
  linarith

/-- Unique characterization of the minimizer $a = p^-$ on $[0, \infty)$. -/
theorem negPart_min_eq_iff {p a : ℝ} (ha : 0 ≤ a) :
    a * p + (1 / 2 : ℝ) * a ^ 2 = -(1 / 2 : ℝ) * (negPart p) ^ 2 ↔ a = negPart p := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ negPart_min_eq p⟩
  have := quadJumpCost_sub_opt p a
  have h1 : 0 ≤ (1 / 2 : ℝ) * (a - negPart p) ^ 2 := by positivity
  have h2 : 0 ≤ a * max p 0 := mul_nonneg ha (le_max_right p 0)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (a - negPart p) ^ 2 = 0))

/-- Source discrepancies verification for line 222: with a minus sign in front of
$\frac{1}{2}a^2$, the
function $a \mapsto a p - \frac{1}{2} a^2$ is unbounded below on $[0, \infty)$ for every $p$. -/
theorem unboundedBelow_quadJumpCost_printed (p B : ℝ) :
    ∃ a ≥ (0 : ℝ), a * p - (1 / 2 : ℝ) * a ^ 2 < B := by
  refine ⟨max 0 (2 * |p| + 2 * |B| + 2), le_max_left _ _, ?_⟩
  set a := max 0 (2 * |p| + 2 * |B| + 2)
  have h1 : a * p ≤ a * |p| := mul_le_mul_of_nonneg_left (le_abs_self p) (le_max_left _ _)
  nlinarith [le_max_left 0 (2 * |p| + 2 * |B| + 2), le_max_right 0 (2 * |p| + 2 * |B| + 2),
    neg_le_abs B, abs_nonneg p, abs_nonneg B]

/-! ### Part B: $N$-player forward Kolmogorov well-posedness and generator duality -/

/-- Spin-flipping coordinate $i$ twice recovers the original configuration. -/
theorem flipState_involutive {N : ℕ} (x : Fin N → Bool) (i : Fin N) :
    flipState (flipState x i) i = x := by
  ext j; simp only [flipState_apply]; split_ifs with h <;> simp [h]

/-- Discrete flip difference is antisymmetric under flipping coordinate $i$. -/
theorem flipDiff_flipState {N : ℕ} (f : (Fin N → Bool) → ℝ) (i : Fin N) (x : Fin N → Bool) :
    flipDiff f i (flipState x i) = -flipDiff f i x := by
  simp only [flipDiff_apply, flipState_involutive]; ring

private def flipEquiv {N : ℕ} (i : Fin N) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun x := flipState x i
  invFun x := flipState x i
  left_inv x := flipState_involutive x i
  right_inv x := flipState_involutive x i

/-- Generator-drift duality on $\{-1, 1\}^N$: `nPlayerForwardDrift` is the formal adjoint of
`nPlayerGenerator` with respect to counting measure. -/
theorem sum_nPlayerForwardDrift_mul {N : ℕ} (u : Fin N → NPlayerControl N) (t : ℝ)
    (y : Fin N → Bool) (p f : (Fin N → Bool) → ℝ) :
    ∑ x : Fin N → Bool, nPlayerForwardDrift u t y p x * f x =
      ∑ x : Fin N → Bool, p x * nPlayerGenerator u t y f x := by
  simp only [nPlayerForwardDrift_apply, nPlayerGenerator_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : ∑ x, (u i t (flipState x i) y * p (flipState x i) - u i t x y * p x) * f x =
      (∑ x, u i t (flipState x i) y * p (flipState x i) * f x) - ∑ x, u i t x y * p x * f x := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hreindex : ∑ x, u i t (flipState x i) y * p (flipState x i) * f x =
      ∑ x, u i t x y * p x * f (flipState x i) :=
    (Finset.sum_congr rfl fun x _ ↦ by simp [flipEquiv, flipState_involutive]).trans
      (Equiv.sum_comp (flipEquiv i) fun z ↦ u i t z y * p z * f (flipState z i))
  rw [hsub, hreindex, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [flipDiff_apply]; ring

/-- Total mass of the initial product distribution `initProductLaw m₀` equals $1$. -/
theorem sum_initProductLaw (N : ℕ) (m₀ : ℝ) : ∑ x : Fin N → Bool, initProductLaw m₀ x = 1 := by
  simp only [initProductLaw_apply]
  rw [(Fintype.prod_sum fun (_ : Fin N) (b : Bool) ↦
    if b = true then (1 + m₀) / 2 else (1 - m₀) / 2).symm]
  exact Finset.prod_eq_one fun _ _ ↦ by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring

/-- Nonnegativity of `initProductLaw m₀` whenever $m_0 \in [-1, 1]$. -/
theorem initProductLaw_nonneg {N : ℕ} {m₀ : ℝ} (hm₀ : m₀ ∈ Icc (-1 : ℝ) 1) (x : Fin N → Bool) :
    0 ≤ initProductLaw m₀ x := by
  simp only [initProductLaw_apply]
  exact Finset.prod_nonneg fun i _ ↦ by cases x i <;> simp <;> linarith [hm₀.1, hm₀.2]

/-- Each coordinate $x_i(0)$ has mean $m_0$ under `initProductLaw m₀`. -/
theorem sum_initProductLaw_mul_boolSpin {N : ℕ} (m₀ : ℝ) (i : Fin N) :
    ∑ x : Fin N → Bool, initProductLaw m₀ x * boolSpin (x i) = m₀ := by
  let g : Fin N → Bool → ℝ := fun j b ↦
    (if b then (1 + m₀) / 2 else (1 - m₀) / 2) * (if j = i then boolSpin b else 1)
  have hprod : ∀ x : Fin N → Bool, initProductLaw m₀ x * boolSpin (x i) = ∏ j, g j (x j) := by
    intro x; simp only [initProductLaw_apply, g]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_right_comm]
    congr 1; · simp
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  simp_rw [hprod]
  rw [(Fintype.prod_sum g).symm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : ∑ b : Bool, g i b = m₀ := by
    simp only [g, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true, boolSpin_true, boolSpin_false]
    ring
  have hrest : ∏ j ∈ Finset.univ.erase i, ∑ b : Bool, g j b = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      simp only [g, Finset.ne_of_mem_erase hj, ↓reduceIte, mul_one, Fintype.sum_bool,
        Bool.false_eq_true]; ring
  rw [hi, hrest, mul_one]

/-- Every admissible $N$-player control is integrable on $[0, T]$. -/
theorem integrableOn_of_isAdmissibleNControl {N : ℕ} {T : ℝ} {β : NPlayerControl N}
    (hβ : IsAdmissibleNControl T β) (x y : Fin N → Bool) :
    IntegrableOn (fun t ↦ β t x y) (Icc 0 T) volume := by
  have hβ' := isAdmissibleNControl_iff.mp hβ
  have h1 : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) + (β t x y) ^ 2) (Icc 0 T) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add (hβ'.2.2 x y)
  refine h1.mono' (hβ'.2.1 x y) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (β t x y), sq_abs (β t x y)]

private noncomputable def elemForwardOp {N : ℕ} (i : Fin N) (z : Fin N → Bool) :
    ((Fin N → Bool) → ℝ) →L[ℝ] ((Fin N → Bool) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p x ↦
        p z * ((if flipState x i = z then (1 : ℝ) else 0) - if x = z then 1 else 0)
      map_add' := fun _ _ ↦ by ext x; simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private noncomputable def nPlayerForwardOp {N : ℕ} (u : Fin N → NPlayerControl N) (t : ℝ)
    (y : Fin N → Bool) : ((Fin N → Bool) → ℝ) →L[ℝ] ((Fin N → Bool) → ℝ) :=
  ∑ i : Fin N, ∑ z : Fin N → Bool, (u i t z y) • elemForwardOp i z

private lemma nPlayerForwardOp_apply {N : ℕ} (u : Fin N → NPlayerControl N) (t : ℝ)
    (y : Fin N → Bool) (p : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    nPlayerForwardOp u t y p x = nPlayerForwardDrift u t y p x := by
  simp only [nPlayerForwardOp, nPlayerForwardDrift_apply, sum_apply, smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [elemForwardOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∑ z, u i t z y *
      (p z * ((if flipState x i = z then (1 : ℝ) else 0) - if x = z then 1 else 0)) =
      (∑ z, if flipState x i = z then u i t z y * p z else 0) -
        ∑ z, if x = z then u i t z y * p z else 0 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [h1]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma isCaratheodoryLipschitzOn_nPlayerForward {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {u : Fin N → NPlayerControl N} (hu : ∀ i, IsAdmissibleNControl T (u i)) (y : Fin N → Bool) :
    ODE.IsCaratheodoryLipschitzOn (fun t p ↦ nPlayerForwardDrift u t y p) 0 T
      (fun t ↦ ‖nPlayerForwardOp u t y‖) := by
  rw [show (fun t p ↦ nPlayerForwardDrift u t y p) =
      fun t p ↦ nPlayerForwardOp u t y p + (0 : (Fin N → Bool) → ℝ) by
    ext t p x; rw [Pi.add_apply, Pi.zero_apply, add_zero, nPlayerForwardOp_apply]]
  have hA_meas :
      AEStronglyMeasurable (fun t ↦ nPlayerForwardOp u t y) (volume.restrict (Icc 0 T)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun z _ ↦
        ((isAdmissibleNControl_iff.mp (hu i)).2.1 z y).smul_const (elemForwardOp i z)
  have hbound : IntegrableOn
      (fun t ↦ ∑ i : Fin N, ∑ z : Fin N → Bool, ‖u i t z y‖ * ‖elemForwardOp i z‖)
      (Icc 0 T) volume :=
    finset_sum_integrableOn fun i _ ↦ finset_sum_integrableOn fun z _ ↦
      (integrableOn_of_isAdmissibleNControl (hu i) z y).norm.mul_const _
  refine ODE.isCaratheodoryLipschitzOn_linear hT hA_meas ?_ integrableOn_zero
  refine hbound.mono' hA_meas.norm (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_norm]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ (norm_smul _ _).le))

private noncomputable def evalState {N : ℕ} (x : Fin N → Bool) :
    ((Fin N → Bool) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ p x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Existence and uniqueness on $[0, T]$ of the $N$-player forward Kolmogorov state law for any
admissible control profile `u`. -/
theorem existsUnique_isNPlayerStateLaw {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (m₀ : ℝ)
    {u : Fin N → NPlayerControl N} (hu : ∀ i, IsAdmissibleNControl T (u i))
    (y : Fin N → Bool) :
    (∃ p, IsNPlayerStateLaw T m₀ u y p) ∧
      ∀ p₁ p₂, IsNPlayerStateLaw T m₀ u y p₁ → IsNPlayerStateLaw T m₀ u y p₂ →
        ∀ t ∈ Icc 0 T, p₁ t = p₂ t := by
  have hf := isCaratheodoryLipschitzOn_nPlayerForward hT hu y
  have hproj : ∀ {p : ℝ → (Fin N → Bool) → ℝ}, ContinuousOn p (Icc 0 T) →
      ∀ s ∈ Icc 0 T, ∀ x, (∫ r in (0 : ℝ)..s, nPlayerForwardDrift u r y (p r)) x =
        ∫ r in (0 : ℝ)..s, nPlayerForwardDrift u r y (p r) x := fun hp s hs x ↦
    ((evalState x).intervalIntegral_comp_comm ((intervalIntegrable_iff_integrableOn_Icc_of_le
      hs.1).mpr ((hf.integrableOn_comp hp).mono_set (Icc_subset_Icc_right hs.2)))).symm
  refine ⟨⟨hf.forwardSol (initProductLaw m₀), isNPlayerStateLaw_iff.mpr
    ⟨hf.continuousOn_forwardSol (initProductLaw m₀), fun t ht x ↦ ?_⟩⟩, ?_⟩
  · have h0 := congrFun (hf.forwardSol_eq_add_intervalIntegral (initProductLaw m₀) t ht) x
    simp only [Pi.add_apply] at h0
    rwa [hproj (hf.continuousOn_forwardSol (initProductLaw m₀)) t ht x] at h0
  · intro p₁ p₂ hp₁ hp₂ t ht
    have h₁ := isNPlayerStateLaw_iff.mp hp₁; have h₂ := isNPlayerStateLaw_iff.mp hp₂
    exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral h₁.1
        (fun s hs ↦ funext fun x ↦ by
          simp only [Pi.add_apply, hproj h₁.1 s hs x]; exact h₁.2 s hs x) ht).trans
      (hf.eqOn_forwardSol_of_eq_add_intervalIntegral h₂.1
        (fun s hs ↦ funext fun x ↦ by
          simp only [Pi.add_apply, hproj h₂.1 s hs x]; exact h₂.2 s hs x) ht).symm

/-- Probability conservation: `nPlayerStateLaw T m₀ u y t` sums to $1$ for all $t \in [0, T]$. -/
theorem sum_nPlayerStateLaw {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (m₀ : ℝ)
    {u : Fin N → NPlayerControl N} (hu : ∀ i, IsAdmissibleNControl T (u i))
    (y : Fin N → Bool) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ x : Fin N → Bool, nPlayerStateLaw T m₀ u y t x = 1 := by
  have hp := isNPlayerStateLaw_iff.mp
    (isNPlayerStateLaw_nPlayerStateLaw (existsUnique_isNPlayerStateLaw hT m₀ hu y).1)
  have hf := isCaratheodoryLipschitzOn_nPlayerForward hT hu y
  have hint : ∀ x, IntervalIntegrable
      (fun s ↦ nPlayerForwardDrift u s y (nPlayerStateLaw T m₀ u y s) x) volume 0 t := fun x ↦
    intervalIntegrable_Icc ((evalState x).integrable_comp (hf.integrableOn_comp hp.1))
      (left_mem_Icc.mpr hT) ht ht.1
  have hsum0 : ∀ s, ∑ x, nPlayerForwardDrift u s y (nPlayerStateLaw T m₀ u y s) x = 0 := fun s ↦ by
    simpa [nPlayerGenerator_apply, flipDiff_apply] using
      sum_nPlayerForwardDrift_mul u s y (nPlayerStateLaw T m₀ u y s) (fun _ ↦ 1)
  rw [Finset.sum_congr rfl fun x _ ↦ hp.2 t ht x, Finset.sum_add_distrib,
    finset_sum_intervalIntegral fun x _ ↦ hint x]
  simp only [hsum0, intervalIntegral.integral_zero, add_zero, sum_initProductLaw]

private def posForwardDrift {N : ℕ} (u : Fin N → NPlayerControl N) (t : ℝ)
    (y : Fin N → Bool) (p : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ i : Fin N, (u i t (flipState x i) y * max (p (flipState x i)) 0 - u i t x y * p x)

private lemma isCaratheodoryLipschitzOn_posForward {N : ℕ} {T t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    {u : Fin N → NPlayerControl N} (hu : ∀ i, IsAdmissibleNControl T (u i)) (y : Fin N → Bool) :
    ODE.IsCaratheodoryLipschitzOn (fun t p ↦ posForwardDrift u t y p) t₀ T
      (fun t ↦ ∑ i : Fin N, ∑ z : Fin N → Bool, 2 * ‖u i t z y‖) := by
  have hsub : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc_left ht₀
  refine ⟨ht₀T, (finset_sum_integrableOn fun i _ ↦ finset_sum_integrableOn fun z _ ↦
      (integrableOn_of_isAdmissibleNControl (hu i) z y).norm.const_mul 2).mono_set hsub,
    Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      positivity, fun p ↦ ?_, ?_, Filter.Eventually.of_forall fun t p q ↦ ?_⟩
  · rw [show (fun t ↦ posForwardDrift u t y p) =
      fun t ↦ ∑ x, (posForwardDrift u t y p x) • (Pi.single x (1 : ℝ)) by
      ext t x; simp [posForwardDrift, Finset.sum_apply, Pi.single_apply]]
    refine Finset.aestronglyMeasurable_fun_sum _ fun x _ ↦
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_).smul_const _
    have hui := isAdmissibleNControl_iff.mp (hu i)
    exact ((hui.2.1 (flipState x i) y).mono_set hsub |>.mul_const _).sub
      ((hui.2.1 x y).mono_set hsub |>.mul_const _)
  · rw [show (fun t ↦ posForwardDrift u t y 0) = 0 by ext t x; simp [posForwardDrift]]
    exact integrableOn_zero
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro x; rw [Real.norm_eq_abs, Pi.sub_apply]
    have hdiff : posForwardDrift u t y p x - posForwardDrift u t y q x =
        ∑ i, (u i t (flipState x i) y * (max (p (flipState x i)) 0 - max (q (flipState x i)) 0) -
          u i t x y * (p x - q x)) := by
      simp only [posForwardDrift, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiff, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hu1 : ‖u i t (flipState x i) y‖ ≤ ∑ z, ‖u i t z y‖ :=
      Finset.single_le_sum (f := fun z ↦ ‖u i t z y‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)
    have hu2 : ‖u i t x y‖ ≤ ∑ z, ‖u i t z y‖ :=
      Finset.single_le_sum (f := fun z ↦ ‖u i t z y‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)
    have h1 : |max (p (flipState x i)) 0 - max (q (flipState x i)) 0| ≤ ‖p - q‖ :=
      (abs_max_sub_max_le_abs _ _ 0).trans (norm_le_pi_norm (p - q) (flipState x i))
    have h2 : |p x - q x| ≤ ‖p - q‖ := norm_le_pi_norm (p - q) x
    have habs : |u i t (flipState x i) y *
          (max (p (flipState x i)) 0 - max (q (flipState x i)) 0) - u i t x y * (p x - q x)| ≤
        ‖u i t (flipState x i) y‖ * ‖p - q‖ + ‖u i t x y‖ * ‖p - q‖ :=
      (abs_sub _ _).trans (by
        rw [abs_mul, abs_mul, ← Real.norm_eq_abs (u i t (flipState x i) y),
          ← Real.norm_eq_abs (u i t x y)]; gcongr)
    rw [← Finset.mul_sum]; nlinarith [norm_nonneg (p - q)]

private lemma exists_forwardLaw_from_init {N : ℕ} {T t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    {u : Fin N → NPlayerControl N} (hu : ∀ i, IsAdmissibleNControl T (u i))
    (y : Fin N → Bool) (p₀ : (Fin N → Bool) → ℝ) (hp₀ : ∀ x, 0 ≤ p₀ x) :
    ∃ p : ℝ → (Fin N → Bool) → ℝ, ContinuousOn p (Icc t₀ T) ∧
      (∀ t ∈ Icc t₀ T, ∀ x, p t x = p₀ x + ∫ s in t₀..t, nPlayerForwardDrift u s y (p s) x) ∧
      (∀ t ∈ Icc t₀ T, ∀ x, 0 ≤ p t x) ∧
      (∀ t ∈ Icc t₀ T, ∑ x : Fin N → Bool, p t x = ∑ x : Fin N → Bool, p₀ x) := by
  have hf := isCaratheodoryLipschitzOn_posForward ht₀ ht₀T hu y
  let q := hf.forwardSol p₀
  have hq_cont : ContinuousOn q (Icc t₀ T) := hf.continuousOn_forwardSol p₀
  have hq_eq : ∀ r ∈ Icc t₀ T, ∀ z, q r z = p₀ z + ∫ s in t₀..r, posForwardDrift u s y (q s) z := by
    intro r hr z
    have h0 := congrFun (hf.forwardSol_eq_add_intervalIntegral p₀ r hr) z
    simp only [Pi.add_apply] at h0
    have hint_r := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      ((hf.integrableOn_comp hq_cont).mono_set (Icc_subset_Icc_right hr.2))
    change q r z = p₀ z + evalState z (∫ s in t₀..r, posForwardDrift u s y (q s)) at h0
    rw [h0, ← (evalState z).intervalIntegral_comp_comm hint_r]; rfl
  have hq_nn : ∀ r ∈ Icc t₀ T, ∀ z, 0 ≤ q r z := fun r hr z ↦ by
    have h0 : -q t₀ z ≤ 0 := by
      have h0' := congrFun (hf.forwardSol_initial p₀) z
      change q t₀ z = p₀ z at h0'; linarith [hp₀ z]
    have hint_z : IntegrableOn (fun s ↦ posForwardDrift u s y (q s) z) (Icc t₀ T) volume :=
      (evalState z).integrable_comp (hf.integrableOn_comp hq_cont)
    have hnp := nonpos_of_sub_nonpos_on_nonneg (f := fun s ↦ -q s z)
      (((continuous_apply z).comp_continuousOn hq_cont).neg) h0
      (fun r₀ r₁ ht₀r₀ hr₀r₁ hr₁T hneg ↦ by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_Icc hint_z (left_mem_Icc.mpr ht₀T) ⟨ht₀r₀, hr₀r₁.trans hr₁T⟩ ht₀r₀)
          (intervalIntegrable_Icc hint_z ⟨ht₀r₀, hr₀r₁.trans hr₁T⟩
            ⟨ht₀r₀.trans hr₀r₁, hr₁T⟩ hr₀r₁)
        rw [show -q r₁ z - -q r₀ z = -∫ s in r₀..r₁, posForwardDrift u s y (q s) z by
          rw [hq_eq r₁ ⟨ht₀r₀.trans hr₀r₁, hr₁T⟩ z, hq_eq r₀ ⟨ht₀r₀, hr₀r₁.trans hr₁T⟩ z, ← hadj]
          ring, neg_nonpos]
        refine intervalIntegral.integral_nonneg hr₀r₁ fun s hs ↦ Finset.sum_nonneg fun i _ ↦ ?_
        have hsT : s ∈ Icc 0 T := ⟨ht₀.trans (ht₀r₀.trans hs.1), hs.2.trans hr₁T⟩
        have hui := isAdmissibleNControl_iff.mp (hu i)
        have h1 : 0 ≤ u i s (flipState z i) y * max (q s (flipState z i)) 0 :=
          mul_nonneg (hui.1 s hsT (flipState z i) y) (le_max_right (q s (flipState z i)) 0)
        have h2 : u i s z y * q s z ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hui.1 s hsT z y) (by linarith [hneg s hs])
        linarith) r hr
    linarith
  have hq_sol : ∀ t ∈ Icc t₀ T, ∀ x,
      q t x = p₀ x + ∫ s in t₀..t, nPlayerForwardDrift u s y (q s) x := fun r hr z ↦ by
    rw [hq_eq r hr z]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    simp only [posForwardDrift, nPlayerForwardDrift_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [max_eq_left (hq_nn s (uIcc_subset_Icc (left_mem_Icc.mpr ht₀T) hr hs) (flipState z i))]
  refine ⟨q, hq_cont, hq_sol, hq_nn, fun t ht ↦ ?_⟩
  have hint_all : IntegrableOn (fun s ↦ nPlayerForwardDrift u s y (q s)) (Icc t₀ T) volume :=
    (hf.integrableOn_comp hq_cont).congr_fun (fun s hs ↦ funext fun x ↦ by
      simp only [posForwardDrift, nPlayerForwardDrift_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [max_eq_left (hq_nn s hs (flipState x i))])
      measurableSet_Icc
  have hint : ∀ x, IntervalIntegrable (fun s ↦ nPlayerForwardDrift u s y (q s) x) volume t₀ t :=
    fun x ↦ intervalIntegrable_Icc ((evalState x).integrable_comp hint_all)
      (left_mem_Icc.mpr ht₀T) ht ht.1
  have hsum0 : ∀ s, ∑ x, nPlayerForwardDrift u s y (q s) x = 0 := fun s ↦ by
    simpa [nPlayerGenerator_apply, flipDiff_apply] using
      sum_nPlayerForwardDrift_mul u s y (q s) (fun _ ↦ 1)
  rw [Finset.sum_congr rfl fun x _ ↦ hq_sol t ht x, Finset.sum_add_distrib,
    finset_sum_intervalIntegral fun x _ ↦ hint x]
  simp only [hsum0, intervalIntegral.integral_zero, add_zero]

/-- Nonnegativity of `nPlayerStateLaw T m₀ u y t x` for all $m_0 \in [-1, 1]$ and $t \in [0, T]$. -/
theorem nPlayerStateLaw_nonneg {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {m₀ : ℝ} (hm₀ : m₀ ∈ Icc (-1 : ℝ) 1)
    {u : Fin N → NPlayerControl N} (hu : ∀ i, IsAdmissibleNControl T (u i))
    (y : Fin N → Bool) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Fin N → Bool) :
    0 ≤ nPlayerStateLaw T m₀ u y t x := by
  obtain ⟨q, hq_cont, hq_sol, hq_nonneg, _⟩ :=
    exists_forwardLaw_from_init (le_refl 0) hT hu y (initProductLaw m₀) (initProductLaw_nonneg hm₀)
  have hp := isNPlayerStateLaw_nPlayerStateLaw (existsUnique_isNPlayerStateLaw hT m₀ hu y).1
  rw [(existsUnique_isNPlayerStateLaw hT m₀ hu y).2 _ _ hp
    (isNPlayerStateLaw_iff.mpr ⟨hq_cont, hq_sol⟩) t ht]
  exact hq_nonneg t ht x

/-! ### Part C: $N$-player HJB system existence, uniqueness, and Nash verification -/

private lemma continuousOn_nPlayerHJBDrift {N : ℕ} {a b : ℝ} {v : Fin N → NPlayerControl N}
    {y : Fin N → Bool} (hv_cont : ∀ j x, ContinuousOn (fun t ↦ v j t x y) (Icc a b))
    (i : Fin N) (x : Fin N → Bool) :
    ContinuousOn (fun t ↦ nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y) (Icc a b) := by
  simp only [nPlayerHJBDrift_apply, flipDiff_apply, negPart_apply]
  refine (finset_sum_continuousOn fun j _ ↦ ?_).neg.sub ?_
  · exact (continuous_max.comp_continuousOn
      (((hv_cont j (flipState x j)).sub (hv_cont j x)).neg.prodMk continuousOn_const)).mul
      ((hv_cont i (flipState x j)).sub (hv_cont i x))
  · exact continuousOn_const.mul ((continuous_max.comp_continuousOn
      (((hv_cont i (flipState x i)).sub (hv_cont i x)).neg.prodMk continuousOn_const)).pow 2)

private lemma hjb_kolmogorov_subinterval {N : ℕ} {T a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {u : Fin N → NPlayerControl N} (hu : ∀ i, IsAdmissibleNControl T (u i))
    {y : Fin N → Bool} {p : ℝ → (Fin N → Bool) → ℝ}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ t ∈ Icc a b, ∀ x, p t x = p a x + ∫ s in a..t, nPlayerForwardDrift u s y (p s) x)
    {v : Fin N → NPlayerControl N} (hv_cont : ∀ i x, ContinuousOn (fun t ↦ v i t x y) (Icc a b))
    (hv_deriv : ∀ t ∈ Icc a b, ∀ i x, HasDerivWithinAt (fun s ↦ v i s x y)
      (nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y) (Icc a b) t) (i : Fin N) :
    (∑ x : Fin N → Bool, p b x * v i b x y) - (∑ x : Fin N → Bool, p a x * v i a x y) =
      ∫ t in a..b, ∑ x : Fin N → Bool, p t x *
        (nPlayerGenerator u t y (fun x' ↦ v i t x' y) x +
          nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y) := by
  have hf := isCaratheodoryLipschitzOn_nPlayerForward (ha.trans (hab.trans hb)) hu y
  let pExt : ℝ → (Fin N → Bool) → ℝ := fun t ↦ if t ≤ a then p a else if t ≤ b then p t else p b
  have hp_ext : ContinuousOn pExt (Icc 0 T) :=
    glue_continuousOn_Icc ha (hab.trans hb) continuousOn_const
      (glue_continuousOn_Icc hab hb hp_cont continuousOn_const rfl) (by simp [hab])
  have hp_int : ∀ x, IntegrableOn (fun s ↦ nPlayerForwardDrift u s y (p s) x) (Icc a b) volume := by
    intro x
    have hx_all : IntegrableOn (fun s ↦ nPlayerForwardDrift u s y (pExt s) x) (Icc 0 T) volume :=
      (evalState x).integrable_comp (hf.integrableOn_comp hp_ext)
    refine (hx_all.mono_set (Icc_subset_Icc ha hb)).congr_fun (fun s hs ↦ ?_) measurableSet_Icc
    dsimp [pExt]; by_cases hsa : s ≤ a
    · rw [le_antisymm hsa hs.1]; simp
    · simp [hsa, hs.2]
  have hv_rhs_cont := continuousOn_nPlayerHJBDrift hv_cont i
  have hterm : ∀ x, p b x * v i b x y - p a x * v i a x y =
      ∫ t in a..b, (nPlayerForwardDrift u t y (p t) x * v i t x y +
        p t x * nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y) := fun x ↦ by
    have hpac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab (hp_int x)).mpr fun t ht ↦ hp_sol t ht x
    have hv_eq : ∀ t ∈ Icc a b, v i t x y =
        v i a x y + ∫ s in a..t, nPlayerHJBDrift (fun j x' y' ↦ v j s x' y') i x y := fun t ht ↦ by
      have := integral_eq_sub_Icc ht.1 ((hv_cont i x).mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ (hv_deriv s (Icc_subset_Icc_right ht.2 hs) i x).mono
          (Icc_subset_Icc_right ht.2))
        ((hv_rhs_cont x).mono (Icc_subset_Icc_right ht.2))
      linarith
    have hvac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab (hv_rhs_cont x).integrableOn_Icc).mpr hv_eq
    have hprod_ac : AbsolutelyContinuousOnInterval (fun t ↦ p t x * v i t x y) a b :=
      hpac.1.mul hvac.1
    rw [← hprod_ac.integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hpac.2,
      (ae_restrict_iff' measurableSet_Icc).mp hvac.2] with t hpt hvt ht
    have htI : t ∈ Icc a b := Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht)
    exact ((hpt htI).mul (hvt htI)).deriv
  rw [← Finset.sum_sub_distrib]; simp_rw [hterm]
  have hint_prod : ∀ x, IntervalIntegrable
      (fun t ↦ nPlayerForwardDrift u t y (p t) x * v i t x y +
        p t x * nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y) volume a b := fun x ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (((hp_int x).mul_continuousOn (hv_cont i x) isCompact_Icc).add
        ((((hv_rhs_cont x).integrableOn_Icc).mul_continuousOn
          ((continuous_apply x).comp_continuousOn hp_cont) isCompact_Icc).congr_fun
          (fun _ _ ↦ mul_comm _ _) measurableSet_Icc))
  rw [finset_sum_intervalIntegral fun x _ ↦ hint_prod x]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Finset.sum_add_distrib, sum_nPlayerForwardDrift_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hjb_kolmogorov_from_law {N : ℕ} {T ε m₀ : ℝ} (hT : 0 ≤ T)
    {v : Fin N → NPlayerControl N} (hv : IsNPlayerHJBSolution T ε v)
    {u : Fin N → NPlayerControl N} (hu : ∀ j, IsAdmissibleNControl T (u j))
    (i : Fin N) (y : Fin N → Bool) :
    -∑ x : Fin N → Bool,
        nPlayerStateLaw T m₀ u y T x * (boolSpin (x i) * (empMean x + localField ε (y i))) -
      ∑ x : Fin N → Bool, initProductLaw m₀ x * v i 0 x y =
      ∫ t in (0 : ℝ)..T, ∑ x : Fin N → Bool,
        nPlayerStateLaw T m₀ u y t x * (nPlayerGenerator u t y (fun x' ↦ v i t x' y) x +
          nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y) := by
  have hv' := isNPlayerHJBSolution_iff.mp hv
  have hp := isNPlayerStateLaw_iff.mp
    (isNPlayerStateLaw_nPlayerStateLaw (existsUnique_isNPlayerStateLaw hT m₀ hu y).1)
  have h0x : ∀ x, nPlayerStateLaw T m₀ u y 0 x = initProductLaw m₀ x := fun x ↦ by
    simpa using hp.2 0 (left_mem_Icc.mpr hT) x
  have hsub := hjb_kolmogorov_subinterval (le_refl 0) hT (le_refl T) hu hp.1
    (fun t ht x ↦ by rw [hp.2 t ht x, h0x x]) (fun j x ↦ hv'.1 j x y)
    (fun t ht j x ↦ hv'.2.1 t ht j x y) i
  have hp0 : ∑ x, nPlayerStateLaw T m₀ u y 0 x * v i 0 x y =
      ∑ x, initProductLaw m₀ x * v i 0 x y := Finset.sum_congr rfl fun x _ ↦ by rw [h0x x]
  have hpT : ∑ x, nPlayerStateLaw T m₀ u y T x * v i T x y =
      -∑ x, nPlayerStateLaw T m₀ u y T x * (boolSpin (x i) * (empMean x + localField ε (y i))) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by rw [hv'.2.2 i x y]; ring
  linarith

private lemma abs_terminal_payoff_le {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε)
    (i : Fin N) (x y : Fin N → Bool) :
    |-boolSpin (x i) * (empMean x + localField ε (y i))| ≤ 1 + ε := by
  have hemp : |empMean x| ≤ 1 := by
    simp only [empMean_apply]; rw [abs_div, Nat.abs_cast]
    exact (div_le_one (Nat.cast_pos.mpr hN)).mpr
      ((Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_boolSpin]))
  have hloc : |localField ε (y i)| ≤ ε := by
    simp only [localField_apply, abs_mul, abs_boolSpin, mul_one, abs_of_nonneg hε]; exact le_refl ε
  rw [abs_mul, abs_neg, abs_boolSpin, one_mul]; exact (abs_add_le _ _).trans (add_le_add hemp hloc)

private lemma isAdmissibleNControl_nPlayerFeedbackOfValue {N : ℕ} {T : ℝ}
    {v : Fin N → NPlayerControl N}
    (hv_cont : ∀ i x y, ContinuousOn (fun t ↦ v i t x y) (Icc 0 T)) (i : Fin N) :
    IsAdmissibleNControl T (nPlayerFeedbackOfValue v i) := by
  rw [isAdmissibleNControl_iff]
  have hc : ∀ x y, ContinuousOn (fun t ↦ nPlayerFeedbackOfValue v i t x y) (Icc 0 T) := by
    intro x y; simp only [nPlayerFeedbackOfValue_apply, flipDiff_apply, negPart_apply]
    exact continuous_max.comp_continuousOn
      (((hv_cont i (flipState x i) y).sub (hv_cont i x y)).neg.prodMk continuousOn_const)
  exact ⟨fun _ _ _ _ ↦ by rw [nPlayerFeedbackOfValue_apply]; exact negPart_nonneg _,
    fun x y ↦ (hc x y).aestronglyMeasurable measurableSet_Icc,
    fun x y ↦ ((hc x y).pow 2).integrableOn_Icc⟩

private lemma hjb_bound_on_suffix {N : ℕ} (hN : 0 < N) {T ε τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    (hε : 0 ≤ ε) {v : Fin N → NPlayerControl N}
    (hv_cont : ∀ i x y, ContinuousOn (fun t ↦ v i t x y) (Icc τ T))
    (hv_deriv : ∀ t ∈ Icc τ T, ∀ i x y, HasDerivWithinAt (fun s ↦ v i s x y)
      (nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y) (Icc τ T) t)
    (hv_term : ∀ i x y, v i T x y = -boolSpin (x i) * (empMean x + localField ε (y i)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc τ T) (i : Fin N) (x₀ y : Fin N → Bool) : |v i t₀ x₀ y| ≤ 1 + ε := by
  let vExt : Fin N → NPlayerControl N :=
    fun j t x' y' ↦ if t ≤ τ then v j τ x' y' else v j t x' y'
  have hvExt_cont : ∀ j x' y', ContinuousOn (fun t ↦ vExt j t x' y') (Icc 0 T) :=
    fun j x' y' ↦ glue_continuousOn_Icc hτ0 hτT continuousOn_const (hv_cont j x' y') rfl
  let uStar := nPlayerFeedbackOfValue vExt
  have huStar := isAdmissibleNControl_nPlayerFeedbackOfValue hvExt_cont
  have hvExt_eq : ∀ s ∈ Icc t₀ T, ∀ j x' y', vExt j s x' y' = v j s x' y' := fun s hs j x' y' ↦ by
    dsimp [vExt]; rcases eq_or_lt_of_le (ht₀.1.trans hs.1) with hEq | hLt
    · rw [← hEq]; simp
    · simp [not_le.mpr hLt]
  let dirac : (Fin N → Bool) → ℝ := fun x ↦ if x = x₀ then 1 else 0
  have hdirac_nn : ∀ x, 0 ≤ dirac x := fun x ↦ by dsimp [dirac]; split_ifs <;> norm_num
  have hterm_bdd : ∀ x, -(1 + ε) ≤ v i T x y ∧ v i T x y ≤ 1 + ε := fun x ↦ by
    rw [hv_term i x y]; exact abs_le.mp (abs_terminal_payoff_le hN hε i x y)
  have hkol : ∀ (u : Fin N → NPlayerControl N), (∀ j, IsAdmissibleNControl T (u j)) →
      ∃ q : ℝ → (Fin N → Bool) → ℝ, (∀ s ∈ Icc t₀ T, ∀ x, 0 ≤ q s x) ∧
        (∑ x, q T x * v i T x y) - v i t₀ x₀ y =
          ∫ t in t₀..T, ∑ x, q t x * (nPlayerGenerator u t y (fun x' ↦ v i t x' y) x +
            nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y) ∧
        -(1 + ε) ≤ ∑ x, q T x * v i T x y ∧ ∑ x, q T x * v i T x y ≤ 1 + ε := by
    intro u hu
    obtain ⟨q, hq_cont, hq_sol, hq_nn, hq_sum⟩ :=
      exists_forwardLaw_from_init (hτ0.trans ht₀.1) ht₀.2 hu y dirac hdirac_nn
    have hsub := hjb_kolmogorov_subinterval (hτ0.trans ht₀.1) ht₀.2 (le_refl T) hu hq_cont
      (fun t ht x ↦ by
        have h0 := hq_sol t₀ (left_mem_Icc.mpr ht₀.2) x
        simp only [intervalIntegral.integral_same, add_zero] at h0; rw [hq_sol t ht x, h0])
      (fun j x' ↦ (hv_cont j x' y).mono (Icc_subset_Icc_left ht₀.1))
      (fun t ht j x' ↦ (hv_deriv t (Icc_subset_Icc_left ht₀.1 ht) j x' y).mono
        (Icc_subset_Icc_left ht₀.1)) i
    have hq0 : ∑ x, q t₀ x * v i t₀ x y = v i t₀ x₀ y := by
      have h0 : ∀ x, q t₀ x = dirac x := fun x ↦ by simpa using hq_sol t₀ (left_mem_Icc.mpr ht₀.2) x
      simp [h0, dirac]
    have hs1 : ∑ x, q T x = 1 := by rw [hq_sum T (right_mem_Icc.mpr ht₀.2)]; simp [dirac]
    refine ⟨q, hq_nn, by rwa [← hq0], ?_, ?_⟩
    · calc -(1 + ε) = ∑ x, q T x * (-(1 + ε)) := by rw [← Finset.sum_mul, hs1, one_mul]
        _ ≤ ∑ x, q T x * v i T x y := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hterm_bdd x).1 (hq_nn T (right_mem_Icc.mpr ht₀.2) x)
    · calc ∑ x, q T x * v i T x y ≤ ∑ x, q T x * (1 + ε) := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hterm_bdd x).2 (hq_nn T (right_mem_Icc.mpr ht₀.2) x)
        _ = 1 + ε := by rw [← Finset.sum_mul, hs1, one_mul]
  obtain ⟨p, hp_nn, hsub1, hpT_low, _⟩ := hkol uStar huStar
  have hint1 : ∫ t in t₀..T, ∑ x, p t x * (nPlayerGenerator uStar t y (fun x' ↦ v i t x' y) x +
      nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg ht₀.2 fun t ht ↦ neg_nonneg.mpr <|
      Finset.sum_nonpos fun x _ ↦ ?_
    have hd : nPlayerGenerator uStar t y (fun x' ↦ v i t x' y) x +
        nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y = -(1 / 2 : ℝ) * (uStar i t x y) ^ 2 := by
      simp only [nPlayerGenerator_apply, nPlayerHJBDrift_apply, uStar, nPlayerFeedbackOfValue_apply,
        flipDiff_apply]
      rw [Finset.sum_congr rfl fun j _ ↦ by
        rw [hvExt_eq t ht j (flipState x j) y, hvExt_eq t ht j x y],
        hvExt_eq t ht i (flipState x i) y, hvExt_eq t ht i x y]; ring
    rw [hd]; exact mul_nonpos_of_nonneg_of_nonpos (hp_nn t ht x)
      (by nlinarith [sq_nonneg (uStar i t x y)])
  let uZero := Function.update uStar i 0
  have huZero : ∀ j, IsAdmissibleNControl T (uZero j) := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [uZero, Function.update_self, isAdmissibleNControl_iff]
      exact ⟨fun _ _ _ _ ↦ le_refl 0, fun _ _ ↦ aestronglyMeasurable_const, fun _ _ ↦ by simp⟩
    · simp only [uZero, Function.update_of_ne hji]; exact huStar j
  obtain ⟨q, hq_nn, hsub2, _, hqT_high⟩ := hkol uZero huZero
  have hint2 : 0 ≤ ∫ t in t₀..T, ∑ x, q t x * (nPlayerGenerator uZero t y (fun x' ↦ v i t x' y) x +
      nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y) := by
    refine intervalIntegral.integral_nonneg ht₀.2 fun t ht ↦ Finset.sum_nonneg fun x _ ↦ ?_
    have hd : nPlayerGenerator uZero t y (fun x' ↦ v i t x' y) x +
        nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y = (1 / 2 : ℝ) * (uStar i t x y) ^ 2 := by
      simp only [nPlayerGenerator_apply, nPlayerHJBDrift_apply, uZero]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i,
            Function.update uStar i 0 j t x y * flipDiff (fun x' ↦ v i t x' y) j x =
          ∑ j ∈ Finset.univ.erase i,
            negPart (flipDiff (fun x' ↦ v j t x' y) j x) * flipDiff (fun x' ↦ v i t x' y) j x :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj), uStar,
            nPlayerFeedbackOfValue_apply, flipDiff_apply]
          rw [hvExt_eq t ht j (flipState x j) y, hvExt_eq t ht j x y]
      have hu_eq : uStar i t x y = negPart (flipDiff (fun x' ↦ v i t x' y) i x) := by
        simp only [uStar, nPlayerFeedbackOfValue_apply, flipDiff_apply]
        rw [hvExt_eq t ht i (flipState x i) y, hvExt_eq t ht i x y]
      have hmin := negPart_min_eq (flipDiff (fun x' ↦ v i t x' y) i x)
      rw [hrest, Function.update_self, hu_eq]; simp only [Pi.zero_apply, zero_mul]; linarith
    rw [hd]; exact mul_nonneg (hq_nn t ht x) (by positivity)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A priori uniform bound $|v_i(t, {\bf x}, {\bf y})| \le 1 + \epsilon$ on $[0, T]$ for every
classical solution of the $N$-player HJB ODE system (``). -/
theorem abs_le_of_isNPlayerHJBSolution {N : ℕ} (hN : 0 < N) {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε)
    {v : Fin N → NPlayerControl N} (hv : IsNPlayerHJBSolution T ε v)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin N) (x y : Fin N → Bool) : |v i t x y| ≤ 1 + ε :=
  have hv' := isNPlayerHJBSolution_iff.mp hv
  hjb_bound_on_suffix hN (le_refl 0) hT hε hv'.1 hv'.2.1 hv'.2.2 ht i x y

private noncomputable def evalHJB {N : ℕ} (i : Fin N) (x y : Fin N → Bool) :
    (Fin N → (Fin N → Bool) → (Fin N → Bool) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ w i x y, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def clampedHJBDrift {N : ℕ} (M : ℝ)
    (w : Fin N → (Fin N → Bool) → (Fin N → Bool) → ℝ) (i : Fin N) (x y : Fin N → Bool) : ℝ :=
  -(∑ j : Fin N,
      negPart (clampReal M (flipDiff (fun x' ↦ w j x' y) j x)) *
      clampReal M (flipDiff (fun x' ↦ w i x' y) j x)) -
    (1 / 2 : ℝ) * (negPart (clampReal M (flipDiff (fun x' ↦ w i x' y) i x))) ^ 2

private lemma hjb_entry_le_norm {N : ℕ} (w : Fin N → (Fin N → Bool) → (Fin N → Bool) → ℝ)
    (i : Fin N) (x y : Fin N → Bool) : |w i x y| ≤ ‖w‖ :=
  ((norm_le_pi_norm w i).trans' (norm_le_pi_norm (w i) x)).trans' (norm_le_pi_norm (w i x) y)

private lemma hjb_pi_norm_le {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (w : Fin N → (Fin N → Bool) → (Fin N → Bool) → ℝ) (h : ∀ i x y, |w i x y| ≤ C) : ‖w‖ ≤ C := by
  rw [pi_norm_le_iff_of_nonneg hC]; intro i; rw [pi_norm_le_iff_of_nonneg hC]; intro x
  rw [pi_norm_le_iff_of_nonneg hC]; intro y; exact Real.norm_eq_abs _ ▸ h i x y

private lemma clampedHJBDrift_eq_nPlayerHJBDrift {N : ℕ} {M : ℝ}
    {w : Fin N → (Fin N → Bool) → (Fin N → Bool) → ℝ} (hw : ‖w‖ ≤ M / 2) :
    clampedHJBDrift M w = nPlayerHJBDrift w := by
  ext i x y
  have hle : ∀ j k : Fin N, |flipDiff (fun x' ↦ w j x' y) k x| ≤ M := fun j k ↦ by
    simp only [flipDiff_apply]
    exact (abs_sub _ _).trans (by
      linarith [hjb_entry_le_norm w j (flipState x k) y, hjb_entry_le_norm w j x y])
  simp only [clampedHJBDrift, nPlayerHJBDrift_apply]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [clampReal_eq_self (hle j j), clampReal_eq_self (hle i j)]
  · rw [clampReal_eq_self (hle i i)]

private lemma clampedHJBDrift_lip {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (w₁ w₂ : Fin N → (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    ‖clampedHJBDrift M w₁ - clampedHJBDrift M w₂‖ ≤ ((N : ℝ) * (4 * M) + 2 * M) * ‖w₁ - w₂‖ := by
  refine hjb_pi_norm_le (by positivity) _ fun i x y ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
  have hfd : ∀ j k : Fin N,
      |flipDiff (fun x' ↦ w₁ j x' y) k x - flipDiff (fun x' ↦ w₂ j x' y) k x| ≤ 2 * ‖w₁ - w₂‖ := by
    intro j k; simp only [flipDiff_apply]
    have h1 := hjb_entry_le_norm (w₁ - w₂) j (flipState x k) y
    have h2 := hjb_entry_le_norm (w₁ - w₂) j x y
    simp only [Pi.sub_apply] at h1 h2
    rw [show (w₁ j (flipState x k) y - w₁ j x y) - (w₂ j (flipState x k) y - w₂ j x y) =
      (w₁ j (flipState x k) y - w₂ j (flipState x k) y) - (w₁ j x y - w₂ j x y) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hnp : ∀ j k : Fin N,
      |negPart (clampReal M (flipDiff (fun x' ↦ w₁ j x' y) k x)) -
        negPart (clampReal M (flipDiff (fun x' ↦ w₂ j x' y) k x))| ≤ 2 * ‖w₁ - w₂‖ :=
    fun j k ↦ (abs_negPart_sub_le _ _).trans ((abs_clampReal_sub_le M _ _).trans (hfd j k))
  have hnp_bdd : ∀ (w : Fin N → (Fin N → Bool) → (Fin N → Bool) → ℝ) (j k : Fin N),
      |negPart (clampReal M (flipDiff (fun x' ↦ w j x' y) k x))| ≤ M := fun w j k ↦ by
    rw [abs_of_nonneg (negPart_nonneg _)]; simp only [negPart_apply]
    exact max_le ((neg_le_abs _).trans (abs_clampReal_le hM _)) hM
  have hsum_diff :
      |(∑ j, negPart (clampReal M (flipDiff (fun x' ↦ w₁ j x' y) j x)) *
          clampReal M (flipDiff (fun x' ↦ w₁ i x' y) j x)) -
        (∑ j, negPart (clampReal M (flipDiff (fun x' ↦ w₂ j x' y) j x)) *
          clampReal M (flipDiff (fun x' ↦ w₂ i x' y) j x))| ≤ (N : ℝ) * (4 * M) * ‖w₁ - w₂‖ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin N,
          |negPart (clampReal M (flipDiff (fun x' ↦ w₁ j x' y) j x)) *
              clampReal M (flipDiff (fun x' ↦ w₁ i x' y) j x) -
            negPart (clampReal M (flipDiff (fun x' ↦ w₂ j x' y) j x)) *
              clampReal M (flipDiff (fun x' ↦ w₂ i x' y) j x)|
        ≤ ∑ _j : Fin N, 4 * M * ‖w₁ - w₂‖ := Finset.sum_le_sum fun j _ ↦ by
          set a₁ := negPart (clampReal M (flipDiff (fun x' ↦ w₁ j x' y) j x))
          set a₂ := negPart (clampReal M (flipDiff (fun x' ↦ w₂ j x' y) j x))
          set b₁ := clampReal M (flipDiff (fun x' ↦ w₁ i x' y) j x)
          set b₂ := clampReal M (flipDiff (fun x' ↦ w₂ i x' y) j x)
          have ha := hnp j j; have hb := (abs_clampReal_sub_le M _ _).trans (hfd i j)
          have hb1 := abs_clampReal_le hM (flipDiff (fun x' ↦ w₁ i x' y) j x)
          have ha2 := hnp_bdd w₂ j j
          calc |a₁ * b₁ - a₂ * b₂| = |(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)| := by ring_nf
            _ ≤ |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| :=
                (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            _ ≤ (2 * ‖w₁ - w₂‖) * M + M * (2 * ‖w₁ - w₂‖) := by gcongr
            _ = 4 * M * ‖w₁ - w₂‖ := by ring
      _ = (N : ℝ) * (4 * M) * ‖w₁ - w₂‖ := by simp [mul_assoc]
  have hsq_diff :
      |(1 / 2 : ℝ) * (negPart (clampReal M (flipDiff (fun x' ↦ w₁ i x' y) i x))) ^ 2 -
        (1 / 2 : ℝ) * (negPart (clampReal M (flipDiff (fun x' ↦ w₂ i x' y) i x))) ^ 2| ≤
      2 * M * ‖w₁ - w₂‖ := by
    set c₁ := negPart (clampReal M (flipDiff (fun x' ↦ w₁ i x' y) i x))
    set c₂ := negPart (clampReal M (flipDiff (fun x' ↦ w₂ i x' y) i x))
    have hc := hnp i i; have hc1 := hnp_bdd w₁ i i; have hc2 := hnp_bdd w₂ i i
    calc |(1 / 2 : ℝ) * c₁ ^ 2 - (1 / 2 : ℝ) * c₂ ^ 2|
        = (1 / 2 : ℝ) * (|c₁ + c₂| * |c₁ - c₂|) := by
          rw [show (1 / 2 : ℝ) * c₁ ^ 2 - (1 / 2 : ℝ) * c₂ ^ 2 = (1 / 2 : ℝ) * ((c₁ + c₂) *
            (c₁ - c₂)) by ring, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (1 / 2 : ℝ) * ((|c₁| + |c₂|) * (2 * ‖w₁ - w₂‖)) := by gcongr; exact abs_add_le c₁ c₂
      _ ≤ (1 / 2 : ℝ) * ((M + M) * (2 * ‖w₁ - w₂‖)) := by gcongr
      _ = 2 * M * ‖w₁ - w₂‖ := by ring
  simp only [clampedHJBDrift]
  rw [show ∀ s₁ s₂ q₁ q₂ : ℝ, (-s₁ - q₁) - (-s₂ - q₂) = -(s₁ - s₂) - (q₁ - q₂) from
    fun _ _ _ _ ↦ by ring]
  exact ((abs_sub _ _).trans (by rw [abs_neg])).trans (by linarith)

/-- Global existence and uniqueness on $[0, T]$ of the classical solution to the $N$-player HJB
ODE system (``). -/
theorem existsUnique_isNPlayerHJBSolution {N : ℕ} (hN : 0 < N) {T ε : ℝ} (hT : 0 ≤ T)
    (hε : 0 ≤ ε) :
    (∃ v, IsNPlayerHJBSolution (N := N) T ε v) ∧
      ∀ v₁ v₂, IsNPlayerHJBSolution (N := N) T ε v₁ → IsNPlayerHJBSolution (N := N) T ε v₂ →
        ∀ t ∈ Icc 0 T, ∀ i x y, v₁ i t x y = v₂ i t x y := by
  let M : ℝ := 4 * (1 + ε) + 2
  have hM : 0 ≤ M := by positivity
  have hMhalf : M / 2 = 2 * (1 + ε) + 1 := by dsimp [M]; ring
  have hf : ODE.IsCaratheodoryLipschitzOn
      (fun (_ : ℝ) (w : Fin N → (Fin N → Bool) → (Fin N → Bool) → ℝ) ↦ clampedHJBDrift M w)
      0 T (fun _ ↦ (N : ℝ) * (4 * M) + 2 * M) :=
    ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Filter.Eventually.of_forall fun _ ↦ by positivity, fun _ ↦ aestronglyMeasurable_const,
      integrableOn_const (hs := measure_Icc_lt_top.ne),
      Filter.Eventually.of_forall fun _ w₁ w₂ ↦ clampedHJBDrift_lip hM w₁ w₂⟩
  let vT : Fin N → (Fin N → Bool) → (Fin N → Bool) → ℝ :=
    fun i x y ↦ -boolSpin (x i) * (empMean x + localField ε (y i))
  have hvT_norm : ‖vT‖ ≤ 1 + ε :=
    hjb_pi_norm_le (by positivity) vT fun i x y ↦ abs_terminal_payoff_le hN hε i x y
  let w := hf.backwardSol vT
  have hw_cont := hf.continuousOn_backwardSol vT
  have hw_term : w T = vT := hf.backwardSol_terminal vT
  have hlip_cont : Continuous (clampedHJBDrift (N := N) M) :=
    continuous_iff_continuousAt.mpr fun w₀ ↦ Metric.continuousAt_iff.mpr fun δ hδ ↦ by
      let K : ℝ := (N : ℝ) * (4 * M) + 2 * M + 1
      have hK : 0 < K := by positivity
      refine ⟨δ / K, div_pos hδ hK, fun {w₁} hw₁ ↦ ?_⟩
      rw [dist_eq_norm] at hw₁ ⊢
      nlinarith [clampedHJBDrift_lip hM w₁ w₀, norm_nonneg (w₁ - w₀), mul_div_cancel₀ δ hK.ne']
  have hw_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (clampedHJBDrift M (w t)) (Icc 0 T) t := by
    intro t ht
    let G := fun s ↦ clampedHJBDrift M (w (max 0 (min T s)))
    have hG_cont : Continuous G :=
      hlip_cont.comp (hw_cont.comp_continuous
        (continuous_const.max (continuous_const.min continuous_id))
        fun s ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩)
    have hG_eq : ∀ s ∈ Icc 0 T, G s = clampedHJBDrift M (w s) := fun s hs ↦ by
      dsimp [G]; rw [min_eq_right hs.2, max_eq_right hs.1]
    have hsub : HasDerivWithinAt (fun u ↦ vT - ∫ s in u..T, G s) (G t) (Icc 0 T) t := by
      have h1 := intervalIntegral.integral_hasDerivAt_left (hG_cont.intervalIntegrable t T)
        (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt
      simpa using (h1.const_sub vT).hasDerivWithinAt (s := Icc 0 T)
    rw [hG_eq t ht] at hsub
    have hEqOn : ∀ u ∈ Icc 0 T, w u = vT - ∫ s in u..T, G s := fun u hu ↦ by
      dsimp only [w]; rw [hf.backwardSol_eq_sub_intervalIntegral vT u hu]; congr 1
      exact intervalIntegral.integral_congr fun s hs ↦
        (hG_eq s (uIcc_subset_Icc hu (right_mem_Icc.mpr hT) hs)).symm
    exact hsub.congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin hEqOn) (hEqOn t ht)
  have hw_norm_le : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ 1 + ε := by
    let S : Set ℝ := { t ∈ Icc 0 T | ∀ s ∈ Icc t T, ‖w s‖ ≤ 2 * (1 + ε) + 1 }
    have hTS : T ∈ S := ⟨right_mem_Icc.mpr hT, fun s hs ↦ by
      rw [le_antisymm hs.2 hs.1, hw_term]; exact hvT_norm.trans (by linarith)⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    set τ := sInf S
    have hτ0 : 0 ≤ τ := le_csInf ⟨T, hTS⟩ fun _ hs ↦ hs.1.1
    have hτT : τ ≤ T := csInf_le hS_bdd hTS
    have hw_half : ∀ s ∈ Icc τ T, ‖w s‖ ≤ M / 2 := by
      rw [hMhalf]
      have hIoc : ∀ s ∈ Ioc τ T, ‖w s‖ ≤ 2 * (1 + ε) + 1 := fun s hs ↦ by
        obtain ⟨r, hrS, hrs⟩ := exists_lt_of_csInf_lt ⟨T, hTS⟩ hs.1
        exact hrS.2 s ⟨hrs.le, hs.2⟩
      intro s hs; rcases eq_or_lt_of_le hs.1 with rfl | hts
      · rcases eq_or_lt_of_le hτT with hτeqT | hlt'
        · rw [hτeqT, hw_term]; exact hvT_norm.trans (by linarith)
        · have hlim : Filter.Tendsto (fun r ↦ ‖w r‖) (nhdsWithin τ (Ioc τ T)) (nhds ‖w τ‖) :=
            (hw_cont.norm τ ⟨hτ0, hτT⟩).mono_left
              (nhdsWithin_mono _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hτ0)))
          have : (nhdsWithin τ (Ioc τ T)).NeBot := by
            rw [nhdsWithin_Ioc_eq_nhdsGT hlt']; exact nhdsGT_neBot τ
          exact le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin hIoc)
      · exact hIoc s ⟨hts, hs.2⟩
    have hw_suffix : ∀ s ∈ Icc τ T, ‖w s‖ ≤ 1 + ε := fun s hs ↦
      hjb_pi_norm_le (by positivity) (w s) fun i x y ↦
        hjb_bound_on_suffix hN hτ0 hτT hε
          (fun j x' y' ↦ ((evalHJB j x' y').continuous.comp_continuousOn hw_cont).mono
            (Icc_subset_Icc_left hτ0))
          (fun r hr j x' y' ↦ by
            have hd := (evalHJB j x' y').hasFDerivAt.comp_hasDerivWithinAt r
              ((hw_deriv r (Icc_subset_Icc_left hτ0 hr)).mono (Icc_subset_Icc_left hτ0))
            rwa [clampedHJBDrift_eq_nPlayerHJBDrift (hw_half r hr)] at hd)
          (fun j x' y' ↦ congrFun (congrFun (congrFun hw_term j) x') y') hs i x y
    have hτ_eq_zero : τ = 0 := by
      by_contra hτ_ne
      have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ_ne)
      have hnhds := (hw_cont.norm τ ⟨hτ0, hτT⟩)
        (Iio_mem_nhds (by linarith [hw_suffix τ (left_mem_Icc.mpr hτT)] : ‖w τ‖ < 2 * (1 + ε) + 1))
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
      let δ' := min (τ / 2) (δ / 2)
      have hδ'_pos : 0 < δ' := lt_min (half_pos hτ_pos) (half_pos hδ_pos)
      have hmem_S : τ - δ' ∈ S := by
        refine ⟨⟨by linarith [min_le_left (τ / 2) (δ / 2)], by linarith⟩, fun s hs ↦ ?_⟩
        by_cases hsτ : s ≤ τ
        · exact (hδ_ball ⟨by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
            linarith [hs.1, min_le_right (τ / 2) (δ / 2)],
            ⟨by linarith [hs.1, min_le_left (τ / 2) (δ / 2)], hs.2⟩⟩).le
        · exact (hw_suffix s ⟨le_of_not_ge hsτ, hs.2⟩).trans (by linarith)
      linarith [csInf_le hS_bdd hmem_S]
    exact fun t ht ↦ hw_suffix t (by rwa [hτ_eq_zero])
  constructor
  · refine ⟨fun i t x y ↦ w t i x y, isNPlayerHJBSolution_iff.mpr
      ⟨fun i x y ↦ (evalHJB i x y).continuous.comp_continuousOn hw_cont, fun t ht i x y ↦ ?_,
        fun i x y ↦ congrFun (congrFun (congrFun hw_term i) x) y⟩⟩
    have hd := (evalHJB i x y).hasFDerivAt.comp_hasDerivWithinAt t (hw_deriv t ht)
    rwa [clampedHJBDrift_eq_nPlayerHJBDrift (by linarith [hw_norm_le t ht] : ‖w t‖ ≤ M / 2)] at hd
  · intro v₁ v₂ hv₁ hv₂ t ht i x y
    have hv_cont_pi : ∀ {v : Fin N → NPlayerControl N}, IsNPlayerHJBSolution T ε v →
        ContinuousOn (fun r j x' y' ↦ v j r x' y') (Icc 0 T) := fun hv ↦ by
      have hv' := isNPlayerHJBSolution_iff.mp hv
      rw [continuousOn_pi]; intro j; rw [continuousOn_pi]; intro x'
      rw [continuousOn_pi]; intro y'; exact hv'.1 j x' y'
    have hsol_clamp : ∀ (v : Fin N → NPlayerControl N), IsNPlayerHJBSolution T ε v →
        ∀ s ∈ Icc 0 T, (fun j x' y' ↦ v j s x' y') =
          vT - ∫ r in s..T, clampedHJBDrift M (fun j x' y' ↦ v j r x' y') := by
      intro v hv s hs
      have hv' := isNPlayerHJBSolution_iff.mp hv
      have hv_half : ∀ r ∈ Icc 0 T, ‖fun j x' y' ↦ v j r x' y'‖ ≤ M / 2 := fun r hr ↦
        hjb_pi_norm_le (by positivity) _ fun j x' y' ↦ by
          linarith [abs_le_of_isNPlayerHJBSolution hN hT hε hv hr j x' y']
      have hint_r : IntervalIntegrable
          (fun r ↦ clampedHJBDrift M (fun j x' y' ↦ v j r x' y')) volume s T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
          ((hlip_cont.comp_continuousOn (hv_cont_pi hv)).mono
            (Icc_subset_Icc_left hs.1)).integrableOn_Icc
      ext j x' y'
      have hproj : (∫ r in s..T, clampedHJBDrift M (fun k z₁ z₂ ↦ v k r z₁ z₂)) j x' y' =
          ∫ r in s..T, clampedHJBDrift M (fun k z₁ z₂ ↦ v k r z₁ z₂) j x' y' :=
        ((evalHJB j x' y').intervalIntegral_comp_comm hint_r).symm
      simp only [Pi.sub_apply]; rw [hproj]
      have hsub := integral_eq_sub_Icc hs.2 ((hv'.1 j x' y').mono (Icc_subset_Icc_left hs.1))
        (fun r hr ↦ by
          have hd := (hv'.2.1 r (Icc_subset_Icc_left hs.1 hr) j x' y').mono
            (Icc_subset_Icc_left hs.1)
          rwa [← clampedHJBDrift_eq_nPlayerHJBDrift
            (hv_half r (Icc_subset_Icc_left hs.1 hr))] at hd)
        (((evalHJB j x' y').continuous.comp_continuousOn
          (hlip_cont.comp_continuousOn (hv_cont_pi hv))).mono (Icc_subset_Icc_left hs.1))
      dsimp only [Function.comp_def, evalHJB, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk] at hsub
      have hvT_eq : v j T x' y' = vT j x' y' := hv'.2.2 j x' y'
      linarith
    exact congrFun (congrFun (congrFun
      ((hf.eqOn_backwardSol_of_eq_sub_intervalIntegral (hv_cont_pi hv₁)
          (hsol_clamp v₁ hv₁) ht).trans
        (hf.eqOn_backwardSol_of_eq_sub_intervalIntegral (hv_cont_pi hv₂)
          (hsol_clamp v₂ hv₂) ht).symm) i) x) y

/-- Closed-form terminal value identity for the $N$-player HJB feedback control
$u^*_i(t, {\bf x}, {\bf y}) = (\nabla^i v_i)^-$:
$J_i({\bf u}^*) = \frac{1}{2^N}\sum_{\bf y}\sum_{\bf x} p(0,{\bf x}) v_i(0,{\bf x},{\bf y})$. -/
theorem nPlayerCost_nPlayerFeedbackOfValue {N : ℕ} {T ε m₀ : ℝ} (hT : 0 ≤ T)
    {v : Fin N → NPlayerControl N} (hv : IsNPlayerHJBSolution T ε v) (i : Fin N) :
    nPlayerCost T ε m₀ i (nPlayerFeedbackOfValue v) =
      ((1 / 2 : ℝ) ^ N) *
        ∑ y : Fin N → Bool, ∑ x : Fin N → Bool, initProductLaw m₀ x * v i 0 x y := by
  have hv' := isNPlayerHJBSolution_iff.mp hv
  let uStar := nPlayerFeedbackOfValue v
  have huStar := isAdmissibleNControl_nPlayerFeedbackOfValue hv'.1
  rw [nPlayerCost_def]; congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hkol := hjb_kolmogorov_from_law (m₀ := m₀) hT hv huStar i y
  have hint_eq : ∫ t in (0 : ℝ)..T, ∑ x, nPlayerStateLaw T m₀ uStar y t x *
        (nPlayerGenerator uStar t y (fun x' ↦ v i t x' y) x +
          nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y) =
      -∫ t in (0 : ℝ)..T, ∑ x,
        nPlayerStateLaw T m₀ uStar y t x * ((1 / 2 : ℝ) * (uStar i t x y) ^ 2) := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by
      simp only [nPlayerGenerator_apply, nPlayerHJBDrift_apply, uStar,
        nPlayerFeedbackOfValue_apply, flipDiff_apply]; ring
  linarith

/-- Exact unilateral deviation regret identity for player $i$ under the $N$-player HJB feedback
profile ${\bf u}^* = \mathrm{nPlayerFeedbackOfValue}(v)$: for any admissible deviation $\beta$,
the cost excess $J_i([{\bf u}^{*,i}, \beta]) - J_i({\bf u}^*)$ equals the nonnegative integrated
quadratic-plus-complementarity regret. -/
theorem nPlayerCost_sub_opt {N : ℕ} {T ε m₀ : ℝ} (hT : 0 ≤ T)
    {v : Fin N → NPlayerControl N} (hv : IsNPlayerHJBSolution T ε v)
    (i : Fin N) {β : NPlayerControl N} (hβ : IsAdmissibleNControl T β) :
    nPlayerCost T ε m₀ i (Function.update (nPlayerFeedbackOfValue v) i β) -
      nPlayerCost T ε m₀ i (nPlayerFeedbackOfValue v) =
      ((1 / 2 : ℝ) ^ N) * ∑ y : Fin N → Bool,
        ∫ t in (0 : ℝ)..T, ∑ x : Fin N → Bool,
          nPlayerStateLaw T m₀ (Function.update (nPlayerFeedbackOfValue v) i β) y t x *
            ((1 / 2 : ℝ) * (β t x y - nPlayerFeedbackOfValue v i t x y) ^ 2 +
              β t x y * max (flipDiff (fun x' ↦ v i t x' y) i x) 0) := by
  have hv' := isNPlayerHJBSolution_iff.mp hv
  let uStar := nPlayerFeedbackOfValue v
  have huStar := isAdmissibleNControl_nPlayerFeedbackOfValue hv'.1
  let uDev := Function.update uStar i β
  have huDev : ∀ j, IsAdmissibleNControl T (uDev j) := fun j ↦ by
    dsimp [uDev]; by_cases hji : j = i
    · subst hji; simpa using hβ
    · rw [Function.update_of_ne hji]; exact huStar j
  rw [nPlayerCost_nPlayerFeedbackOfValue hT hv i, nPlayerCost_def, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hp := isNPlayerStateLaw_iff.mp
    (isNPlayerStateLaw_nPlayerStateLaw (existsUnique_isNPlayerStateLaw hT m₀ huDev y).1)
  have hkol := hjb_kolmogorov_from_law (m₀ := m₀) hT hv huDev i y
  have hint_run : IntervalIntegrable
      (fun t ↦ ∑ x, nPlayerStateLaw T m₀ uDev y t x * ((1 / 2 : ℝ) * (uDev i t x y) ^ 2))
      volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (finset_sum_integrableOn fun x _ ↦ ?_)
    have hβ2 : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * (β t x y) ^ 2) (Icc 0 T) volume :=
      ((isAdmissibleNControl_iff.mp hβ).2.2 x y).const_mul (1 / 2 : ℝ)
    simpa [uDev] using
      (hβ2.mul_continuousOn ((continuous_apply x).comp_continuousOn hp.1) isCompact_Icc).congr_fun
        (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
  have hint_dyn : IntervalIntegrable (fun t ↦ ∑ x, nPlayerStateLaw T m₀ uDev y t x *
      (nPlayerGenerator uDev t y (fun x' ↦ v i t x' y) x +
        nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y)) volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (finset_sum_integrableOn fun x _ ↦ ?_)
    have hgen_int : IntegrableOn
        (fun t ↦ nPlayerGenerator uDev t y (fun x' ↦ v i t x' y) x) (Icc 0 T) volume := by
      simp only [nPlayerGenerator_apply]
      exact finset_sum_integrableOn fun j _ ↦
        (integrableOn_of_isAdmissibleNControl (huDev j) x y).mul_continuousOn
          (by simp only [flipDiff_apply]; exact (hv'.1 i (flipState x j) y).sub (hv'.1 i x y))
          isCompact_Icc
    exact ((hgen_int.add (continuousOn_nPlayerHJBDrift
        (fun j z ↦ hv'.1 j z y) i x).integrableOn_Icc).mul_continuousOn
      ((continuous_apply x).comp_continuousOn hp.1) isCompact_Icc).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
  have hcombine :
      ((∫ t in (0 : ℝ)..T, ∑ x,
          nPlayerStateLaw T m₀ uDev y t x * ((1 / 2 : ℝ) * (uDev i t x y) ^ 2)) -
        ∑ x, nPlayerStateLaw T m₀ uDev y T x *
          (boolSpin (x i) * (empMean x + localField ε (y i)))) -
      ∑ x, initProductLaw m₀ x * v i 0 x y =
      ∫ t in (0 : ℝ)..T,
        ((∑ x, nPlayerStateLaw T m₀ uDev y t x * ((1 / 2 : ℝ) * (uDev i t x y) ^ 2)) +
          ∑ x, nPlayerStateLaw T m₀ uDev y t x *
            (nPlayerGenerator uDev t y (fun x' ↦ v i t x' y) x +
              nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y)) := by
    rw [intervalIntegral.integral_add hint_run hint_dyn]; linarith
  rw [hcombine]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_add]; congr 1
  simp only [nPlayerGenerator_apply, nPlayerHJBDrift_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, uDev j t x y * flipDiff (fun x' ↦ v i t x' y) j x =
      ∑ j ∈ Finset.univ.erase i,
        negPart (flipDiff (fun x' ↦ v j t x' y) j x) * flipDiff (fun x' ↦ v i t x' y) j x :=
    Finset.sum_congr rfl fun j hj ↦ by
      dsimp only [uDev, uStar]
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), nPlayerFeedbackOfValue_apply]
  have hself : uDev i t x y = β t x y :=
    congrFun (congrFun (congrFun (Function.update_self i β uStar) t) x) y
  have hq := quadJumpCost_sub_opt (flipDiff (fun x' ↦ v i t x' y) i x) (β t x y)
  have hmin := negPart_min_eq (flipDiff (fun x' ↦ v i t x' y) i x)
  rw [hrest, hself]; simp only [nPlayerFeedbackOfValue_apply] at hq ⊢; rw [neg_add]; linarith

/-- Nash equilibrium verification (``, ``): if `v` solves the
$N$-player HJB ODE system on $[0, T]$, then `nPlayerFeedbackOfValue v` is a pure Markov feedback
Nash equilibrium for every initial mean $m_0 \in [-1, 1]$. -/
theorem isNPlayerNash_nPlayerFeedbackOfValue {N : ℕ} {T ε m₀ : ℝ} (hT : 0 ≤ T)
    (hm₀ : m₀ ∈ Icc (-1 : ℝ) 1) {v : Fin N → NPlayerControl N}
    (hv : IsNPlayerHJBSolution T ε v) :
    IsNPlayerNash T ε m₀ (nPlayerFeedbackOfValue v) := by
  have hv' := isNPlayerHJBSolution_iff.mp hv
  rw [isNPlayerNash_iff]
  refine ⟨isAdmissibleNControl_nPlayerFeedbackOfValue hv'.1, fun i β hβ ↦ ?_⟩
  rw [← sub_nonneg, nPlayerCost_sub_opt hT hv i hβ]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ ↦
    intervalIntegral.integral_nonneg hT fun t ht ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg ?_ ?_)
  · exact nPlayerStateLaw_nonneg hT hm₀ (fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hβ
      · simpa [hji] using isAdmissibleNControl_nPlayerFeedbackOfValue hv'.1 j) y ht x
  · have h1 : 0 ≤ (1 / 2 : ℝ) * (β t x y - nPlayerFeedbackOfValue v i t x y) ^ 2 := by positivity
    have h2 := mul_nonneg ((isAdmissibleNControl_iff.mp hβ).1 t ht x y)
      (le_max_right (flipDiff (fun x' ↦ v i t x' y) i x) 0)
    linarith

/-- Existence of a pure Markov feedback Nash equilibrium for the $N$-player binary strategic
game whenever $N > 0$, $T \ge 0$, $\epsilon \ge 0$, and $m_0 \in [-1, 1]$. -/
theorem exists_isNPlayerNash {N : ℕ} (hN : 0 < N) {T ε m₀ : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hm₀ : m₀ ∈ Icc (-1 : ℝ) 1) : ∃ u, IsNPlayerNash (N := N) T ε m₀ u := by
  obtain ⟨v, hv⟩ := (existsUnique_isNPlayerHJBSolution hN hT hε).1
  exact ⟨nPlayerFeedbackOfValue v, isNPlayerNash_nPlayerFeedbackOfValue hT hm₀ hv⟩


end Papers.arxiv_2107_06667

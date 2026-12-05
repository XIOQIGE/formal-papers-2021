module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Takeuchi, Yasuhiro Takahashi, Tomoyuki
   Morimae, Seiichiro Tani, "Divide-and-conquer verification method for noisy intermediate-scale
   quantum computation", arXiv:2109.14928, https://arxiv.org/abs/2109.14928, DOI:
   https://doi.org/10.22331/q-2022-07-07-758. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14928.DiamondNorm
public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Expect
public import Mathlib.Basic.Finite.Prod

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Algorithm 1, Concentration Bounds, and Theorem 1 (Sample Complexity)

This module formalizes Algorithm 1 (`main.tex:288-314`) and the complete proof of Theorem 1
(`main.tex:324-482`) of Takeuchi–Takahashi–Morimae–Tani (`arXiv:2109.14928`):

* Three-level finite probability distribution (`algorithm1PMF`) and fidelity estimator
  (`algorithm1Estimate`) for Algorithm 1, consuming `8 T_1 T_2 T_3` (`= 8 T^3` for
  `T_1 = T_2 = T_3 = T`) independent copies of the noisy state `ρ_out` via `(m+1)`- and
  `(r+1)`-qubit noisy CPTP subcircuits.
* Finite-PMF Hoeffding concentration bounds matching every step of Section III.D:
  - Eq. `(\ref{bound1})`: per-`l` noisy circuit average within `ε_h + 2 ε_⋄` with probability
    `≥ 1 - 2 exp(-T ε_h² / 2)` (`stepAlpha_single_l_prob_ge`);
  - Eq. `(\ref{bound2})`: weighted sum `β̃` within `4 ε_h + 8 ε_⋄` of `q(i, j, i', j', k)` with
    probability `≥ (1 - 2 exp(-T ε_h² / 2))^8` (`stepAlpha_prob_ge`);
  - Eq. `(\ref{bound3})` and steps `(a)–(c)`: stabilizer estimator `f` within
    `4^D (5 ε_h + 8 ε_⋄)` of `Re[Tr(ρ_out s_k)]` with probability
    `≥ (1 - 2 exp(-T ε_h² / 2))^{8 T + 1}` (`stepAC_prob_ge`);
  - Steps `1–4`: fidelity estimator `F_est` within `4^D (5 ε_h + 8 ε_⋄) + ε_h` of
    `⟨ψ_t|ρ_out|ψ_t⟩` with probability `≥ (1 - 2 exp(-T ε_h² / 2))^{8 T² + T + 1}`
    (`algorithm1_prob_ge`).
* Parameter choice `ε_h = ε / (2 (5 · 4^D + 1))` and
  `T = ⌈(16 (5 · 4^D + 1)² / ε²) log(10240 (5 · 4^D + 1)⁴ / (δ ε⁴))⌉`, verifying
  Eqs. `(\ref{condition1})` and `(\ref{condition2})`.
* **Theorem 1** (`theorem_divide_and_conquer_verification_decomp` and circuit-level
  `theorem_divide_and_conquer_verification`), together with explicit non-asymptotic,
  big-`O`-matching (`1 ≤ D + log(1/(δ ε⁴))`), and polynomial-for-`D = O(log n)` sample
  complexity bounds.
-/

namespace Papers.arxiv_2109_14928

open scoped Matrix Kronecker BigOperators ComplexOrder
open Cslib.Quantum Finset

public section

/-! ### Finite PMF probability composition helpers -/

/-- Monotonicity of `(p.toOuterMeasure ·).toReal`. -/
private theorem pmf_prob_mono {α : Type*} (p : PMF α) {s t : Set α} (hst : s ⊆ t) :
    (p.toOuterMeasure s).toReal ≤ (p.toOuterMeasure t).toReal :=
  ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top p t) (p.toOuterMeasure.mono hst)

/-- Complement Hoeffding bound for an empirical average of `m` i.i.d. draws from `p`. -/
theorem pi_abs_sum_div_sub_sum_mul_le_ge {m : ℕ} {α : Type*} [Fintype α] (p : PMF α)
    (s : α → ℝ) (hs : ∀ a, |s a| ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    1 - 2 * Real.exp (-(m * γ ^ 2) / 2) ≤
      ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ p).toOuterMeasure
        {ω | |(∑ j, s (ω j)) / m - ∑ a, (p a).toReal * s a| ≤ γ}).toReal := by
  have hbad := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := m) p s hs hγ
  have hbad_real :
      ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ p).toOuterMeasure
        {ω | γ ≤ |(∑ j, s (ω j)) / m - ∑ a, (p a).toReal * s a|}).toReal ≤
      2 * Real.exp (-(m * γ ^ 2) / 2) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hbad
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.pi fun _ : Fin m ↦ p)
    {ω | γ ≤ |(∑ j, s (ω j)) / m - ∑ a, (p a).toReal * s a|}
  have hsub :
      {ω : Fin m → α | γ ≤ |(∑ j, s (ω j)) / m - ∑ a, (p a).toReal * s a|}ᶜ ⊆
      {ω : Fin m → α | |(∑ j, s (ω j)) / m - ∑ a, (p a).toReal * s a| ≤ γ} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω ⊢
    exact le_of_lt (lt_of_not_ge hω)
  have hmono := pmf_prob_mono (Cslib.Probability.PMF.pi fun _ : Fin m ↦ p) hsub
  linarith

/-- Complement Hoeffding bound for an empirical average of `m` i.i.d. uniform samples. -/
theorem uniform_abs_sum_div_sub_expect_le_ge {m : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (s : α → ℝ) (hs : ∀ a, |s a| ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    1 - 2 * Real.exp (-(m * γ ^ 2) / 2) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → α)).toOuterMeasure
        {ω | |(∑ j, s (ω j)) / m - (Fintype.card α : ℝ)⁻¹ * ∑ a : α, s a| ≤ γ}).toReal := by
  have hbad := Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le (m := m) s hs hγ
  have hbad_real :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → α)).toOuterMeasure
        {ω | γ ≤ |(∑ j, s (ω j)) / m - 𝔼 a, s a|}).toReal ≤
      2 * Real.exp (-(m * γ ^ 2) / 2) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hbad
  have hexp : (𝔼 a : α, s a) = (Fintype.card α : ℝ)⁻¹ * ∑ a : α, s a := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul]
  rw [hexp] at hbad_real
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.uniformOfFintype (Fin m → α))
    {ω | γ ≤ |(∑ j, s (ω j)) / m - (Fintype.card α : ℝ)⁻¹ * ∑ a : α, s a|}
  have hsub :
      {ω : Fin m → α | γ ≤ |(∑ j, s (ω j)) / m - (Fintype.card α : ℝ)⁻¹ * ∑ a : α, s a|}ᶜ ⊆
      {ω : Fin m → α | |(∑ j, s (ω j)) / m - (Fintype.card α : ℝ)⁻¹ * ∑ a : α, s a| ≤ γ} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω ⊢
    exact le_of_lt (lt_of_not_ge hω)
  have hmono := pmf_prob_mono (Cslib.Probability.PMF.uniformOfFintype (Fin m → α)) hsub
  linarith

/-- Product-event probability under an independent product `PMF`:
`Pr[∀ i, x i ∈ E i] = ∏ i, Pr[x i ∈ E i]`. -/
theorem toOuterMeasure_toReal_pi_eq_prod {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (E : ∀ i, Set (α i)) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure {x | ∀ i, x i ∈ E i}).toReal =
      ∏ i : ι, ((p i).toOuterMeasure (E i)).toReal := by
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  simp_rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpi : ((Cslib.Probability.PMF.pi p) x).toReal = ∏ i : ι, (p i (x i)).toReal := by
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  rw [hpi, Finset.prod_mul_distrib]
  by_cases hx : ∀ i, x i ∈ E i
  · simp [hx]
  · have hex : ∃ i, x i ∉ E i := by
      by_contra h
      push Not at h
      exact hx h
    obtain ⟨i₀, hi₀⟩ := hex
    have hprod0 : (∏ i : ι, if x i ∈ E i then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (mem_univ i₀) (by simp [hi₀])
    simp [hx, hprod0]

/-- Independent product lower bound: if each coordinate succeeds with probability `≥ r ≥ 0`,
all `card ι` independent coordinates succeed simultaneously with probability `≥ r ^ card ι`. -/
theorem toOuterMeasure_toReal_pi_ge {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (E : ∀ i, Set (α i))
    {r : ℝ} (hr : 0 ≤ r) (hE : ∀ i, r ≤ ((p i).toOuterMeasure (E i)).toReal) :
    r ^ Fintype.card ι ≤
      ((Cslib.Probability.PMF.pi p).toOuterMeasure {x | ∀ i, x i ∈ E i}).toReal := by
  rw [toOuterMeasure_toReal_pi_eq_prod]
  classical
  have hgen : ∀ s : Finset ι, r ^ s.card ≤ ∏ i ∈ s, ((p i).toOuterMeasure (E i)).toReal := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
      exact mul_le_mul (hE a) ih (pow_nonneg hr s.card) (hr.trans (hE a))
  simpa [Finset.card_univ] using hgen Finset.univ

/-- Chain-rule probability lower bound for a two-stage paired distribution
`p.bind (fun a ↦ (q a).map (a, ·))`. -/
theorem toOuterMeasure_toReal_bind_pair_ge {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (q : α → PMF β)
    (A : Set α) (B : α → Set β) (S : Set (α × β))
    (hsub : ∀ a b, a ∈ A → b ∈ B a → (a, b) ∈ S)
    {r₁ r₂ : ℝ} (hr₂ : 0 ≤ r₂)
    (hA : r₁ ≤ (p.toOuterMeasure A).toReal)
    (hB : ∀ a ∈ A, r₂ ≤ ((q a).toOuterMeasure (B a)).toReal) :
    r₁ * r₂ ≤ ((p.bind fun a ↦ (q a).map (a, ·)).toOuterMeasure S).toReal := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Cslib.Probability.PMF.sum_bind_mul]
  have hinner : ∀ a : α,
      ∑ x : α × β, (((q a).map (a, ·)) x).toReal * (if x ∈ S then (1 : ℝ) else 0) =
        ∑ b : β, ((q a) b).toReal * (if (a, b) ∈ S then (1 : ℝ) else 0) := fun a ↦
    Cslib.Probability.PMF.sum_map_mul (q a) (a, ·) (fun x ↦ if x ∈ S then (1 : ℝ) else 0)
  simp_rw [hinner]
  have hterm : ∀ a : α,
      (if a ∈ A then (p a).toReal * r₂ else 0) ≤
        (p a).toReal * ∑ b : β, ((q a) b).toReal * (if (a, b) ∈ S then (1 : ℝ) else 0) := by
    intro a
    by_cases ha : a ∈ A
    · simp only [ha, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hmono : ((q a).toOuterMeasure (B a)).toReal ≤
          ∑ b : β, ((q a) b).toReal * (if (a, b) ∈ S then (1 : ℝ) else 0) := by
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
        refine Finset.sum_le_sum fun b _ ↦ ?_
        by_cases hb : b ∈ B a
        · simp [hb, hsub a b ha hb]
        · simp only [hb, ↓reduceIte, mul_zero]
          split_ifs <;> positivity
      exact (hB a ha).trans hmono
    · simp only [ha, ↓reduceIte]
      refine mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun b _ ↦ ?_)
      split_ifs <;> positivity
  calc r₁ * r₂ ≤ (p.toOuterMeasure A).toReal * r₂ := mul_le_mul_of_nonneg_right hA hr₂
    _ = ∑ a : α, if a ∈ A then (p a).toReal * r₂ else 0 := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a ∈ A <;> simp [ha]
    _ ≤ ∑ a : α, (p a).toReal *
          ∑ b : β, ((q a) b).toReal * (if (a, b) ∈ S then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun a _ ↦ hterm a

/-! ### Algorithm 1: Noisy divided circuits, nested `PMF`, and fidelity estimator -/

/-- A pair of bit strings `(k₁, k₂) ∈ {0,1}^m × {0,1}^r`. -/
abbrev BitPair (m r : ℕ) := (Fin m → Bool) × (Fin r → Bool)

/-- Single-shot computational-basis measurement distribution of the noisy divided circuit
`(ℰ^{(1)}_{i, i', l} ⊗ ℰ^{(2)}_{j, j', l})(|0⟩⟨0| ⊗ ρ ⊗ |0⟩⟨0|)` (`main.tex:387-389`). -/
noncomputable def noisyShotPMF {m r D : ℕ}
    (E₁ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (LeftReg m) (LeftReg m))
    (E₂ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (RightReg r) (RightReg r))
    (hE₁ : ∀ i i' l, IsCPTP (E₁ i i' l))
    (hE₂ : ∀ j j' l, IsCPTP (E₂ j j' l))
    (ρ : Matrix (BitPair m r) (BitPair m r) ℂ) (hρ : IsDensityMatrix ρ)
    (q : BipartiteCZDecomp.Quadruple D) (l : Fin 3 → Bool) : PMF (DividedReg m r) :=
  POVM.basis.measureDensity
    (tensorSuperop (E₁ q.1 q.2.2.1 l) (E₂ q.2.1 q.2.2.2 l) (augmentedInput ρ))
    (((hE₁ q.1 q.2.2.1 l).tensor (hE₂ q.2.1 q.2.2.2 l)).isDensityMatrix
      (isDensityMatrix_augmentedInput hρ))

/-- Step `(α)` joint outcome distribution: for a fixed quadruple `q = (i, j, i', j')`,
run the noisy divided circuit `T₃` independent times for each of the `8` Clifford indices
`l ∈ {0,1}^3` (`main.tex:306-307`). -/
noncomputable def stepAlphaPMF {m r D : ℕ} (T₃ : ℕ)
    (E₁ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (LeftReg m) (LeftReg m))
    (E₂ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (RightReg r) (RightReg r))
    (hE₁ : ∀ i i' l, IsCPTP (E₁ i i' l))
    (hE₂ : ∀ j j' l, IsCPTP (E₂ j j' l))
    (ρ : Matrix (BitPair m r) (BitPair m r) ℂ) (hρ : IsDensityMatrix ρ)
    (q : BipartiteCZDecomp.Quadruple D) : PMF ((Fin 3 → Bool) → Fin T₃ → DividedReg m r) :=
  Cslib.Probability.PMF.pi fun l ↦
    Cslib.Probability.PMF.pi fun _ : Fin T₃ ↦ noisyShotPMF E₁ E₂ hE₁ hE₂ ρ hρ q l

/-- Step `(α)` estimator `β̃(i, i', j, j') = ∑_l (∑_{t=1}^{T₃} β'_t(i, j, i', j', l)) / (2 T₃)`
(`main.tex:434`). -/
noncomputable def betaTilde {m r D T₃ : ℕ} (k : BitPair m r) (q : BipartiteCZDecomp.Quadruple D)
    (xs : (Fin 3 → Bool) → Fin T₃ → DividedReg m r) : ℝ :=
  ∑ l : Fin 3 → Bool,
    (∑ t : Fin T₃, betaSign q.1 q.2.1 q.2.2.1 q.2.2.2 k.1 k.2 l (xs l t)) / (2 * (T₃ : ℝ))

/-- Steps `(a)–(c)` joint distribution: sample `T₂` quadruples uniformly at random and execute
step `(α)` independently on each quadruple (`main.tex:303-309`). -/
noncomputable def stepACPMF {m r D : ℕ} (T₂ T₃ : ℕ)
    (E₁ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (LeftReg m) (LeftReg m))
    (E₂ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (RightReg r) (RightReg r))
    (hE₁ : ∀ i i' l, IsCPTP (E₁ i i' l))
    (hE₂ : ∀ j j' l, IsCPTP (E₂ j j' l))
    (ρ : Matrix (BitPair m r) (BitPair m r) ℂ) (hρ : IsDensityMatrix ρ) :
    PMF ((Fin T₂ → BipartiteCZDecomp.Quadruple D) ×
      (Fin T₂ → (Fin 3 → Bool) → Fin T₃ → DividedReg m r)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin T₂ → BipartiteCZDecomp.Quadruple D)).bind fun qs ↦
    (Cslib.Probability.PMF.pi fun s : Fin T₂ ↦
      stepAlphaPMF T₃ E₁ E₂ hE₁ hE₂ ρ hρ (qs s)).map (qs, ·)

/-- Steps `(a)–(c)` stabilizer estimator `f = 4^D (∑_{s=1}^{T₂} β̃_s) / T₂` (`main.tex:450`). -/
noncomputable def stabEstimate {m r D T₂ T₃ : ℕ} (k : BitPair m r)
    (w : (Fin T₂ → BipartiteCZDecomp.Quadruple D) ×
      (Fin T₂ → (Fin 3 → Bool) → Fin T₃ → DividedReg m r)) : ℝ :=
  (4 : ℝ) ^ D * ((∑ s : Fin T₂, betaTilde k (w.1 s) (w.2 s)) / (T₂ : ℝ))

/-- Full outcome space of Algorithm 1 with parameters `(T₁, T₂, T₃)`. -/
abbrev Algorithm1Outcome (m r D T₁ T₂ T₃ : ℕ) :=
  (Fin T₁ → BitPair m r) ×
    (Fin T₁ →
      (Fin T₂ → BipartiteCZDecomp.Quadruple D) ×
        (Fin T₂ → (Fin 3 → Bool) → Fin T₃ → DividedReg m r))

/-- Explicit `Finite` witness for step-`(α)` outcome tables, avoiding deep nested typeclass
backtracking between `Fintype` and `Finite`. -/
private theorem finite_stepAlphaTable (m r T₃ : ℕ) :
    Finite ((Fin 3 → Bool) → Fin T₃ → DividedReg m r) :=
  @Pi.finite (Fin 3 → Bool) (fun _ ↦ Fin T₃ → DividedReg m r) Pi.finite (fun _ ↦ Pi.finite)

/-- Explicit `Finite` witness for steps `(a)–(c)` outcome tables. -/
private theorem finite_stepACTable (m r T₂ T₃ : ℕ) :
    Finite (Fin T₂ → (Fin 3 → Bool) → Fin T₃ → DividedReg m r) :=
  @Pi.finite (Fin T₂) _ _ (fun _ ↦ finite_stepAlphaTable m r T₃)

/-- Explicit `Finite` witness for steps `(a)–(c)` joint outcomes. -/
private theorem finite_stepACOutcome (m r D T₂ T₃ : ℕ) :
    Finite ((Fin T₂ → BipartiteCZDecomp.Quadruple D) ×
      (Fin T₂ → (Fin 3 → Bool) → Fin T₃ → DividedReg m r)) := by
  have : Finite (Fin T₂ → (Fin 3 → Bool) → Fin T₃ → DividedReg m r) :=
    finite_stepACTable m r T₂ T₃
  infer_instance

/-- Full finite `PMF` of Algorithm 1 (`main.tex:296-312`): sample `T₁` bit strings `k` uniformly
at random and independently execute steps `(a)–(c)` for each. -/
noncomputable def algorithm1PMF {m r D : ℕ} (T₁ T₂ T₃ : ℕ)
    (E₁ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (LeftReg m) (LeftReg m))
    (E₂ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (RightReg r) (RightReg r))
    (hE₁ : ∀ i i' l, IsCPTP (E₁ i i' l))
    (hE₂ : ∀ j j' l, IsCPTP (E₂ j j' l))
    (ρ : Matrix (BitPair m r) (BitPair m r) ℂ) (hρ : IsDensityMatrix ρ) :
    PMF (Algorithm1Outcome m r D T₁ T₂ T₃) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin T₁ → BitPair m r)).bind fun ks ↦
    (@Cslib.Probability.PMF.pi (Fin T₁) _ _ (fun _ ↦ finite_stepACOutcome m r D T₂ T₃)
      fun _ : Fin T₁ ↦ stepACPMF T₂ T₃ E₁ E₂ hE₁ hE₂ ρ hρ).map (ks, ·)

/-- Final fidelity estimator `F_est = (∑_{u=1}^{T₁} f^{(u)}) / T₁` output by Algorithm 1
(`main.tex:456`). -/
noncomputable def algorithm1Estimate {m r D T₁ T₂ T₃ : ℕ}
    (ω : Algorithm1Outcome m r D T₁ T₂ T₃) : ℝ :=
  (∑ u : Fin T₁, stabEstimate (ω.1 u) (ω.2 u)) / (T₁ : ℝ)

/-- Total number of copies of `ρ_out` consumed by Algorithm 1:
`card (Fin T₁ × Fin T₂ × (Fin 3 → Bool) × Fin T₃) = 8 T₁ T₂ T₃`
(`= 8 T³` when `T₁ = T₂ = T₃ = T`). -/
theorem algorithm1_copy_count (T₁ T₂ T₃ : ℕ) :
    Fintype.card (Fin T₁ × Fin T₂ × (Fin 3 → Bool) × Fin T₃) = 8 * (T₁ * T₂ * T₃) := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ]
  ring

theorem algorithm1_copy_count_diag (T : ℕ) :
    Fintype.card (Fin T × Fin T × (Fin 3 → Bool) × Fin T) = 8 * T ^ 3 := by
  rw [algorithm1_copy_count]
  ring

/-! ### Three-level Hoeffding concentration bounds (Eqs. `(\ref{bound1})`–`(\ref{bound3})`) -/

/-- Eq. `(\ref{bound1})` (`main.tex:396-402`): for fixed `k`, `q`, `l`, the empirical average of
`T₃` noisy circuit runs lies within `ε_h + 2 ε_d` of the ideal expectation with probability at
least `1 - 2 exp(-T₃ ε_h² / 2)`. -/
theorem stepAlpha_single_l_prob_ge {m r D T₃ : ℕ} (d : BipartiteCZDecomp m r D)
    (E₁ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (LeftReg m) (LeftReg m))
    (E₂ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (RightReg r) (RightReg r))
    (hE₁ : ∀ i i' l, IsCPTP (E₁ i i' l))
    (hE₂ : ∀ j j' l, IsCPTP (E₂ j j' l))
    {ε_d ε_h : ℝ} (hε_h : 0 ≤ ε_h)
    (hε₁ : ∀ i i' l,
      diamondNorm (unitaryChannel (dividedGate1 (d.decompV i) (d.decompV i') l) - E₁ i i' l) ≤ ε_d)
    (hε₂ : ∀ j j' l,
      diamondNorm (unitaryChannel (dividedGate2 (d.decompW j) (d.decompW j') l) - E₂ j j' l) ≤ ε_d)
    {ρ : Matrix (BitPair m r) (BitPair m r) ℂ} (hρ : IsDensityMatrix ρ)
    (k : BitPair m r) (q : BipartiteCZDecomp.Quadruple D) (l : Fin 3 → Bool) :
    1 - 2 * Real.exp (-(T₃ * ε_h ^ 2) / 2) ≤
      ((Cslib.Probability.PMF.pi fun _ : Fin T₃ ↦
          noisyShotPMF E₁ E₂ hE₁ hE₂ ρ hρ q l).toOuterMeasure
        {ys | |(∑ t : Fin T₃, betaSign q.1 q.2.1 q.2.2.1 q.2.2.2 k.1 k.2 l (ys t)) / (T₃ : ℝ) -
          let D₁ := dividedGate1 (d.decompV q.1) (d.decompV q.2.2.1) l
          let D₂ := dividedGate2 (d.decompW q.2.1) (d.decompW q.2.2.2) l
          (((kronUnitary D₁ D₂).val * augmentedInput ρ * (kronUnitary D₁ D₂).valᴴ) *
            betaObservable q.1 q.2.1 q.2.2.1 q.2.2.2 k.1 k.2 l).trace.re| ≤
          ε_h + 2 * ε_d}).toReal := by
  let p := noisyShotPMF E₁ E₂ hE₁ hE₂ ρ hρ q l
  let s : DividedReg m r → ℝ := betaSign q.1 q.2.1 q.2.2.1 q.2.2.2 k.1 k.2 l
  let σ_noisy := tensorSuperop (E₁ q.1 q.2.2.1 l) (E₂ q.2.1 q.2.2.2 l) (augmentedInput ρ)
  have hσ_noisy : IsDensityMatrix σ_noisy :=
    ((hE₁ q.1 q.2.2.1 l).tensor (hE₂ q.2.1 q.2.2.2 l)).isDensityMatrix
      (isDensityMatrix_augmentedInput hρ)
  have hmean : ∑ x : DividedReg m r, (p x).toReal * s x =
      (σ_noisy * betaObservable q.1 q.2.1 q.2.2.1 q.2.2.2 k.1 k.2 l).trace.re :=
    expect_betaSign_basis_measureDensity q.1 q.2.1 q.2.2.1 q.2.2.2 k.1 k.2 l hσ_noisy
  have hhoeff := pi_abs_sum_div_sub_sum_mul_le_ge (m := T₃) p s
    (fun x ↦ (abs_betaSign q.1 q.2.1 q.2.2.1 q.2.2.2 k.1 k.2 l x).le) hε_h
  rw [hmean] at hhoeff
  have hdiam := abs_expect_beta_sub_le_two_mul_diamond
    (dividedGate1 (d.decompV q.1) (d.decompV q.2.2.1) l)
    (dividedGate2 (d.decompW q.2.1) (d.decompW q.2.2.2) l)
    (E₁ q.1 q.2.2.1 l) (E₂ q.2.1 q.2.2.2 l) (hE₂ q.2.1 q.2.2.2 l)
    (hε₁ q.1 q.2.2.1 l) (hε₂ q.2.1 q.2.2.2 l) hρ q.1 q.2.1 q.2.2.1 q.2.2.2 k.1 k.2 l
  refine hhoeff.trans (pmf_prob_mono _ ?_)
  intro ys hys
  simp only [Set.mem_ofPred_eq] at hys ⊢
  let D₁ := dividedGate1 (d.decompV q.1) (d.decompV q.2.2.1) l
  let D₂ := dividedGate2 (d.decompW q.2.1) (d.decompW q.2.2.2) l
  let μ_ideal := (((kronUnitary D₁ D₂).val * augmentedInput ρ * (kronUnitary D₁ D₂).valᴴ) *
    betaObservable q.1 q.2.1 q.2.2.1 q.2.2.2 k.1 k.2 l).trace.re
  let μ_noisy := (σ_noisy * betaObservable q.1 q.2.1 q.2.2.1 q.2.2.2 k.1 k.2 l).trace.re
  have htri : |(∑ t : Fin T₃, s (ys t)) / (T₃ : ℝ) - μ_ideal| ≤
      |(∑ t : Fin T₃, s (ys t)) / (T₃ : ℝ) - μ_noisy| + |μ_noisy - μ_ideal| :=
    abs_sub_le _ _ _
  rw [abs_sub_comm μ_noisy μ_ideal] at htri
  linarith

/-- Eq. `(\ref{bound2})` (`main.tex:405-416`): averaging across all `8` Clifford indices `l`,
`betaTilde` estimates `crossTerm` within `4 ε_h + 8 ε_d` with probability at least
`(1 - 2 exp(-T₃ ε_h² / 2))^8`. -/
theorem stepAlpha_prob_ge {m r D T₃ : ℕ} (d : BipartiteCZDecomp m r D)
    (E₁ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (LeftReg m) (LeftReg m))
    (E₂ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (RightReg r) (RightReg r))
    (hE₁ : ∀ i i' l, IsCPTP (E₁ i i' l))
    (hE₂ : ∀ j j' l, IsCPTP (E₂ j j' l))
    {ε_d ε_h : ℝ} (hε_h : 0 ≤ ε_h)
    (hp_nonneg : 0 ≤ 1 - 2 * Real.exp (-(T₃ * ε_h ^ 2) / 2))
    (hε₁ : ∀ i i' l,
      diamondNorm (unitaryChannel (dividedGate1 (d.decompV i) (d.decompV i') l) - E₁ i i' l) ≤ ε_d)
    (hε₂ : ∀ j j' l,
      diamondNorm (unitaryChannel (dividedGate2 (d.decompW j) (d.decompW j') l) - E₂ j j' l) ≤ ε_d)
    {ρ : Matrix (BitPair m r) (BitPair m r) ℂ} (hρ : IsDensityMatrix ρ)
    (k : BitPair m r) (q : BipartiteCZDecomp.Quadruple D) :
    (1 - 2 * Real.exp (-(T₃ * ε_h ^ 2) / 2)) ^ 8 ≤
      ((stepAlphaPMF T₃ E₁ E₂ hE₁ hE₂ ρ hρ q).toOuterMeasure
        {xs | |betaTilde k q xs - d.crossTerm ρ k.1 k.2 q.1 q.2.1 q.2.2.1 q.2.2.2| ≤
          4 * ε_h + 8 * ε_d}).toReal := by
  have hcard8 : Fintype.card (Fin 3 → Bool) = 8 := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hprod := toOuterMeasure_toReal_pi_ge
    (fun l : Fin 3 → Bool ↦
      Cslib.Probability.PMF.pi fun _ : Fin T₃ ↦ noisyShotPMF E₁ E₂ hE₁ hE₂ ρ hρ q l)
    (fun l ↦ {ys | |(∑ t : Fin T₃, betaSign q.1 q.2.1 q.2.2.1 q.2.2.2 k.1 k.2 l (ys t)) / (T₃ : ℝ) -
      let D₁ := dividedGate1 (d.decompV q.1) (d.decompV q.2.2.1) l
      let D₂ := dividedGate2 (d.decompW q.2.1) (d.decompW q.2.2.2) l
      (((kronUnitary D₁ D₂).val * augmentedInput ρ * (kronUnitary D₁ D₂).valᴴ) *
        betaObservable q.1 q.2.1 q.2.2.1 q.2.2.2 k.1 k.2 l).trace.re| ≤
      ε_h + 2 * ε_d})
    hp_nonneg
    (fun l ↦ stepAlpha_single_l_prob_ge d E₁ E₂ hE₁ hE₂ hε_h hε₁ hε₂ hρ k q l)
  rw [hcard8] at hprod
  refine hprod.trans (pmf_prob_mono _ ?_)
  intro xs hxs
  simp only [Set.mem_ofPred_eq] at hxs ⊢
  rw [← time_division_expectation_eq_crossTerm d hρ.posSemidef.isHermitian
    k.1 k.2 q.1 q.2.1 q.2.2.1 q.2.2.2]
  have hrew : betaTilde k q xs =
      (2 : ℝ)⁻¹ * ∑ l : Fin 3 → Bool,
        (∑ t : Fin T₃, betaSign q.1 q.2.1 q.2.2.1 q.2.2.2 k.1 k.2 l (xs l t)) / (T₃ : ℝ) := by
    rw [betaTilde, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hrew, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    ← Finset.sum_sub_distrib]
  let f : (Fin 3 → Bool) → ℝ := fun l ↦
    (∑ t : Fin T₃, betaSign q.1 q.2.1 q.2.2.1 q.2.2.2 k.1 k.2 l (xs l t)) / (T₃ : ℝ) -
      let D₁ := dividedGate1 (d.decompV q.1) (d.decompV q.2.2.1) l
      let D₂ := dividedGate2 (d.decompW q.2.1) (d.decompW q.2.2.2) l
      (((kronUnitary D₁ D₂).val * augmentedInput ρ * (kronUnitary D₁ D₂).valᴴ) *
        betaObservable q.1 q.2.1 q.2.2.1 q.2.2.2 k.1 k.2 l).trace.re
  have hsum_le : |∑ l : Fin 3 → Bool, f l| ≤ 8 * (ε_h + 2 * ε_d) := by
    calc |∑ l : Fin 3 → Bool, f l|
        ≤ ∑ l : Fin 3 → Bool, |f l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin 3 → Bool, (ε_h + 2 * ε_d) := Finset.sum_le_sum fun l _ ↦ hxs l
      _ = 8 * (ε_h + 2 * ε_d) := by simp [hcard8]; ring
  linarith

/-- Steps `(a)–(c)` bound (`main.tex:426-440`): for fixed `k = (k₁, k₂)` and `T₂ ≥ 1`,
`stabEstimate` approximates `Re[Tr(ρ s_k)]` within `4^D (5 ε_h + 8 ε_d)` with probability at
least `(1 - 2 exp(-T₂ ε_h² / 2)) * (1 - 2 exp(-T₃ ε_h² / 2))^(8 T₂)`. -/
theorem stepAC_prob_ge {m r D T₂ T₃ : ℕ} (d : BipartiteCZDecomp m r D) (hT₂ : 1 ≤ T₂)
    (E₁ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (LeftReg m) (LeftReg m))
    (E₂ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (RightReg r) (RightReg r))
    (hE₁ : ∀ i i' l, IsCPTP (E₁ i i' l))
    (hE₂ : ∀ j j' l, IsCPTP (E₂ j j' l))
    {ε_d ε_h : ℝ} (hε_h : 0 ≤ ε_h)
    (hp₃_nonneg : 0 ≤ 1 - 2 * Real.exp (-(T₃ * ε_h ^ 2) / 2))
    (hε₁ : ∀ i i' l,
      diamondNorm (unitaryChannel (dividedGate1 (d.decompV i) (d.decompV i') l) - E₁ i i' l) ≤ ε_d)
    (hε₂ : ∀ j j' l,
      diamondNorm (unitaryChannel (dividedGate2 (d.decompW j) (d.decompW j') l) - E₂ j j' l) ≤ ε_d)
    {ρ : Matrix (BitPair m r) (BitPair m r) ℂ} (hρ : IsDensityMatrix ρ)
    (k : BitPair m r) :
    (1 - 2 * Real.exp (-(T₂ * ε_h ^ 2) / 2)) *
        (1 - 2 * Real.exp (-(T₃ * ε_h ^ 2) / 2)) ^ (8 * T₂) ≤
      ((stepACPMF T₂ T₃ E₁ E₂ hE₁ hE₂ ρ hρ).toOuterMeasure
        {w | |stabEstimate k w -
          (ρ * (d.unitary.val * ((pauliZProd k.1).val ⊗ₖ (pauliZProd k.2).val) *
            d.unitary.valᴴ)).trace.re| ≤
          (4 : ℝ) ^ D * (5 * ε_h + 8 * ε_d)}).toReal := by
  let qfun : BipartiteCZDecomp.Quadruple D → ℝ :=
    fun q ↦ d.crossTerm ρ k.1 k.2 q.1 q.2.1 q.2.2.1 q.2.2.2
  let tr_sk := (ρ * (d.unitary.val * ((pauliZProd k.1).val ⊗ₖ (pauliZProd k.2).val) *
    d.unitary.valᴴ)).trace.re
  have hA : 1 - 2 * Real.exp (-(T₂ * ε_h ^ 2) / 2) ≤
      ((Cslib.Probability.PMF.uniformOfFintype
          (Fin T₂ → BipartiteCZDecomp.Quadruple D)).toOuterMeasure
        {qs | |(∑ s : Fin T₂, qfun (qs s)) / (T₂ : ℝ) - tr_sk / (4 : ℝ) ^ D| ≤ ε_h}).toReal := by
    have h := uniform_abs_sum_div_sub_expect_le_ge (m := T₂) qfun
      (fun q ↦ d.abs_crossTerm_le_one hρ k.1 k.2 q.1 q.2.1 q.2.2.1 q.2.2.2) hε_h
    rwa [d.avg_crossTerm_eq ρ k.1 k.2] at h
  have hB : ∀ qs : Fin T₂ → BipartiteCZDecomp.Quadruple D,
      (1 - 2 * Real.exp (-(T₃ * ε_h ^ 2) / 2)) ^ (8 * T₂) ≤
        ((Cslib.Probability.PMF.pi fun s : Fin T₂ ↦
            stepAlphaPMF T₃ E₁ E₂ hE₁ hE₂ ρ hρ (qs s)).toOuterMeasure
          {xs | ∀ s : Fin T₂, |betaTilde k (qs s) (xs s) - qfun (qs s)| ≤
            4 * ε_h + 8 * ε_d}).toReal := by
    intro qs
    have hp := toOuterMeasure_toReal_pi_ge
      (fun s : Fin T₂ ↦ stepAlphaPMF T₃ E₁ E₂ hE₁ hE₂ ρ hρ (qs s))
      (fun s ↦ {x | |betaTilde k (qs s) x - qfun (qs s)| ≤ 4 * ε_h + 8 * ε_d})
      (pow_nonneg hp₃_nonneg 8)
      (fun s ↦ stepAlpha_prob_ge d E₁ E₂ hE₁ hE₂ hε_h hp₃_nonneg hε₁ hε₂ hρ k (qs s))
    simpa [Fintype.card_fin, ← pow_mul] using hp
  have : Finite (Fin T₂ → (Fin 3 → Bool) → Fin T₃ → DividedReg m r) :=
    finite_stepACTable m r T₂ T₃
  refine toOuterMeasure_toReal_bind_pair_ge
    (Cslib.Probability.PMF.uniformOfFintype (Fin T₂ → BipartiteCZDecomp.Quadruple D))
    (fun qs ↦ Cslib.Probability.PMF.pi fun s : Fin T₂ ↦ stepAlphaPMF T₃ E₁ E₂ hE₁ hE₂ ρ hρ (qs s))
    {qs | |(∑ s : Fin T₂, qfun (qs s)) / (T₂ : ℝ) - tr_sk / (4 : ℝ) ^ D| ≤ ε_h}
    (fun qs ↦ {xs | ∀ s : Fin T₂, |betaTilde k (qs s) (xs s) - qfun (qs s)| ≤ 4 * ε_h + 8 * ε_d})
    _ ?_ (pow_nonneg hp₃_nonneg (8 * T₂)) hA (fun qs _ ↦ hB qs)
  intro qs xs hqs hxs
  simp only [Set.mem_ofPred_eq] at hqs hxs ⊢
  have hT₂_pos : (0 : ℝ) < (T₂ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT₂)
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ D := by positivity
  have hrew : stabEstimate k (qs, xs) - tr_sk =
      (4 : ℝ) ^ D * (((∑ s : Fin T₂, betaTilde k (qs s) (xs s)) / (T₂ : ℝ) -
        (∑ s : Fin T₂, qfun (qs s)) / (T₂ : ℝ)) +
        ((∑ s : Fin T₂, qfun (qs s)) / (T₂ : ℝ) - tr_sk / (4 : ℝ) ^ D)) := by
    rw [stabEstimate]
    field_simp [ne_of_gt h4pos]
    ring
  rw [hrew, abs_mul, abs_of_pos h4pos]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt h4pos)
  have hdiff_avg :
      |(∑ s : Fin T₂, betaTilde k (qs s) (xs s)) / (T₂ : ℝ) -
        (∑ s : Fin T₂, qfun (qs s)) / (T₂ : ℝ)| ≤ 4 * ε_h + 8 * ε_d := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hT₂_pos, div_le_iff₀ hT₂_pos]
    calc |∑ s : Fin T₂, (betaTilde k (qs s) (xs s) - qfun (qs s))|
        ≤ ∑ s : Fin T₂, |betaTilde k (qs s) (xs s) - qfun (qs s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Fin T₂, (4 * ε_h + 8 * ε_d) := Finset.sum_le_sum fun s _ ↦ hxs s
      _ = (4 * ε_h + 8 * ε_d) * (T₂ : ℝ) := by simp [mul_comm]; ring
  calc |((∑ s : Fin T₂, betaTilde k (qs s) (xs s)) / (T₂ : ℝ) -
          (∑ s : Fin T₂, qfun (qs s)) / (T₂ : ℝ)) +
        ((∑ s : Fin T₂, qfun (qs s)) / (T₂ : ℝ) - tr_sk / (4 : ℝ) ^ D)|
      ≤ |(∑ s : Fin T₂, betaTilde k (qs s) (xs s)) / (T₂ : ℝ) -
          (∑ s : Fin T₂, qfun (qs s)) / (T₂ : ℝ)| +
        |(∑ s : Fin T₂, qfun (qs s)) / (T₂ : ℝ) - tr_sk / (4 : ℝ) ^ D| :=
        abs_add_le _ _
    _ ≤ (4 * ε_h + 8 * ε_d) + ε_h := add_le_add hdiff_avg hqs
    _ = 5 * ε_h + 8 * ε_d := by ring

/-- Target fidelity expressed directly in terms of a bipartite decomposition `d` and partitioned
density matrix `ρ`. -/
noncomputable def decompFidelity {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    (ρ : Matrix (BitPair m r) (BitPair m r) ℂ) : ℝ :=
  (Fintype.card (BitPair m r) : ℝ)⁻¹ *
    ∑ k : BitPair m r,
      (ρ * (d.unitary.val * ((pauliZProd k.1).val ⊗ₖ (pauliZProd k.2).val) *
        d.unitary.valᴴ)).trace.re

theorem decompFidelity_eq_avg {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    (ρ : Matrix (BitPair m r) (BitPair m r) ℂ) :
    decompFidelity d ρ =
      (Fintype.card (BitPair m r) : ℝ)⁻¹ *
        ∑ k : BitPair m r,
          (ρ * (d.unitary.val * ((pauliZProd k.1).val ⊗ₖ (pauliZProd k.2).val) *
            d.unitary.valᴴ)).trace.re := by
  unfold decompFidelity
  rfl

/-- `decompFidelity` agrees with `pureStateFidelity (targetState U) ρ` when `d.unitary` is the
reindexed unitary of `U` along partition `A` (`main.tex:192-196`). -/
theorem decompFidelity_eq_pureStateFidelity {n D : ℕ} (A : Finset (Fin n))
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (d : BipartiteCZDecomp A.card Aᶜ.card D)
    (hU : reindexedUnitary (partitionBasisEquiv A) U = d.unitary)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    decompFidelity d (reindexedMatrix (partitionBasisEquiv A) ρ) =
      pureStateFidelity (targetState U) ρ := by
  rw [fidelity_eq_avg_re_trace_genStabilizerProd U ρ, decompFidelity]
  have hcard : (Fintype.card (BitPair A.card Aᶜ.card) : ℝ) = (2 ^ n : ℝ) := by
    have h1 : Fintype.card (BitPair A.card Aᶜ.card) = Fintype.card (Fin n → Bool) :=
      Fintype.card_congr (partitionBasisEquiv A).symm
    rw [h1, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_bool,
      Fintype.card_fin]
    norm_cast
  rw [hcard]
  congr 1
  rw [← (partitionBasisEquiv A).sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have htr := trace_mul_genStabilizerProd_eq_reindexed A U ρ k
  rw [hU] at htr
  exact (congrArg Complex.re htr).symm

/-- Steps `1–4` combined concentration bound (`main.tex:442-456`): with `T₁ = T₂ = T₃ = T ≥ 1`,
Algorithm 1 outputs `F_est` within `4^D (5 ε_h + 8 ε_d) + ε_h` of `decompFidelity d ρ` with
probability at least `(1 - 2 exp(-T ε_h² / 2))^(8 T² + T + 1)`. -/
theorem algorithm1_prob_ge {m r D T : ℕ} (d : BipartiteCZDecomp m r D) (hT : 1 ≤ T)
    (E₁ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (LeftReg m) (LeftReg m))
    (E₂ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (RightReg r) (RightReg r))
    (hE₁ : ∀ i i' l, IsCPTP (E₁ i i' l))
    (hE₂ : ∀ j j' l, IsCPTP (E₂ j j' l))
    {ε_d ε_h : ℝ} (hε_h : 0 ≤ ε_h)
    (hp_nonneg : 0 ≤ 1 - 2 * Real.exp (-(T * ε_h ^ 2) / 2))
    (hε₁ : ∀ i i' l,
      diamondNorm (unitaryChannel (dividedGate1 (d.decompV i) (d.decompV i') l) - E₁ i i' l) ≤ ε_d)
    (hε₂ : ∀ j j' l,
      diamondNorm (unitaryChannel (dividedGate2 (d.decompW j) (d.decompW j') l) - E₂ j j' l) ≤ ε_d)
    {ρ : Matrix (BitPair m r) (BitPair m r) ℂ} (hρ : IsDensityMatrix ρ) :
    (1 - 2 * Real.exp (-(T * ε_h ^ 2) / 2)) ^ (8 * T ^ 2 + T + 1) ≤
      ((algorithm1PMF T T T E₁ E₂ hE₁ hE₂ ρ hρ).toOuterMeasure
        {ω | |algorithm1Estimate ω - decompFidelity d ρ| ≤
          (4 : ℝ) ^ D * (5 * ε_h + 8 * ε_d) + ε_h}).toReal := by
  let p_val : ℝ := 1 - 2 * Real.exp (-(T * ε_h ^ 2) / 2)
  let sfun : BitPair m r → ℝ := fun k ↦
    (ρ * (d.unitary.val * ((pauliZProd k.1).val ⊗ₖ (pauliZProd k.2).val) *
      d.unitary.valᴴ)).trace.re
  have hs_le : ∀ k : BitPair m r, |sfun k| ≤ 1 := by
    intro k
    let W : Matrix.unitaryGroup (BitPair m r) ℂ :=
      d.unitary * kronUnitary (pauliZProd k.1) (pauliZProd k.2) * star d.unitary
    have hW : W.val = d.unitary.val * ((pauliZProd k.1).val ⊗ₖ (pauliZProd k.2).val) *
        d.unitary.valᴴ := by
      simp [W, Matrix.star_eq_conjTranspose]
    change |(ρ * _).trace.re| ≤ 1
    rw [← hW]
    exact abs_re_trace_mul_unitary_le_one hρ W.2
  have hA : p_val ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin T → BitPair m r)).toOuterMeasure
        {ks | |(∑ u : Fin T, sfun (ks u)) / (T : ℝ) - decompFidelity d ρ| ≤ ε_h}).toReal :=
    uniform_abs_sum_div_sub_expect_le_ge (m := T) sfun hs_le hε_h
  have : Finite ((Fin T → BipartiteCZDecomp.Quadruple D) ×
      (Fin T → (Fin 3 → Bool) → Fin T → DividedReg m r)) :=
    finite_stepACOutcome m r D T T
  have : Finite (Fin T → (Fin T → BipartiteCZDecomp.Quadruple D) ×
      (Fin T → (Fin 3 → Bool) → Fin T → DividedReg m r)) :=
    Pi.finite
  have hB : ∀ ks : Fin T → BitPair m r,
      p_val ^ (8 * T ^ 2 + T) ≤
        ((Cslib.Probability.PMF.pi fun _ : Fin T ↦
            stepACPMF T T E₁ E₂ hE₁ hE₂ ρ hρ).toOuterMeasure
          {ws | ∀ u : Fin T, |stabEstimate (ks u) (ws u) - sfun (ks u)| ≤
            (4 : ℝ) ^ D * (5 * ε_h + 8 * ε_d)}).toReal := by
    intro ks
    have hstep : ∀ u : Fin T,
        p_val ^ (8 * T + 1) ≤
          ((stepACPMF T T E₁ E₂ hE₁ hE₂ ρ hρ).toOuterMeasure
            {w | |stabEstimate (ks u) w - sfun (ks u)| ≤
              (4 : ℝ) ^ D * (5 * ε_h + 8 * ε_d)}).toReal := by
      intro u
      have h := stepAC_prob_ge d hT E₁ E₂ hE₁ hE₂ hε_h hp_nonneg hε₁ hε₂ hρ (ks u)
      have hexp : p_val * p_val ^ (8 * T) = p_val ^ (8 * T + 1) := by ring
      simpa [p_val, hexp] using h
    have hp := toOuterMeasure_toReal_pi_ge
      (fun _ : Fin T ↦ stepACPMF T T E₁ E₂ hE₁ hE₂ ρ hρ)
      (fun u ↦ {w | |stabEstimate (ks u) w - sfun (ks u)| ≤ (4 : ℝ) ^ D * (5 * ε_h + 8 * ε_d)})
      (pow_nonneg hp_nonneg (8 * T + 1)) hstep
    have hexp : (8 * T + 1) * T = 8 * T ^ 2 + T := by ring
    simpa [Fintype.card_fin, ← pow_mul, hexp] using hp
  have hexp_tot : p_val ^ (8 * T ^ 2 + T + 1) = p_val * p_val ^ (8 * T ^ 2 + T) := by ring
  rw [show (1 - 2 * Real.exp (-(T * ε_h ^ 2) / 2)) ^ (8 * T ^ 2 + T + 1) =
    p_val * p_val ^ (8 * T ^ 2 + T) from hexp_tot]
  refine toOuterMeasure_toReal_bind_pair_ge
    (Cslib.Probability.PMF.uniformOfFintype (Fin T → BitPair m r))
    (fun _ ↦ Cslib.Probability.PMF.pi fun _ : Fin T ↦ stepACPMF T T E₁ E₂ hE₁ hE₂ ρ hρ)
    {ks | |(∑ u : Fin T, sfun (ks u)) / (T : ℝ) - decompFidelity d ρ| ≤ ε_h}
    (fun ks ↦ {ws | ∀ u : Fin T, |stabEstimate (ks u) (ws u) - sfun (ks u)| ≤
      (4 : ℝ) ^ D * (5 * ε_h + 8 * ε_d)})
    _ ?_ (pow_nonneg hp_nonneg (8 * T ^ 2 + T)) hA (fun ks _ ↦ hB ks)
  intro ks ws hks hws
  simp only [Set.mem_ofPred_eq] at hks hws ⊢
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hdiff :
      |algorithm1Estimate (ks, ws) - (∑ u : Fin T, sfun (ks u)) / (T : ℝ)| ≤
        (4 : ℝ) ^ D * (5 * ε_h + 8 * ε_d) := by
    rw [algorithm1Estimate, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hT_pos,
      div_le_iff₀ hT_pos]
    calc |∑ u : Fin T, (stabEstimate (ks u) (ws u) - sfun (ks u))|
        ≤ ∑ u : Fin T, |stabEstimate (ks u) (ws u) - sfun (ks u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : Fin T, ((4 : ℝ) ^ D * (5 * ε_h + 8 * ε_d)) :=
          Finset.sum_le_sum fun u _ ↦ hws u
      _ = (4 : ℝ) ^ D * (5 * ε_h + 8 * ε_d) * (T : ℝ) := by simp [mul_comm]
  calc |algorithm1Estimate (ks, ws) - decompFidelity d ρ|
      ≤ |algorithm1Estimate (ks, ws) - (∑ u : Fin T, sfun (ks u)) / (T : ℝ)| +
        |(∑ u : Fin T, sfun (ks u)) / (T : ℝ) - decompFidelity d ρ| := abs_sub_le _ _ _
    _ ≤ (4 : ℝ) ^ D * (5 * ε_h + 8 * ε_d) + ε_h := add_le_add hdiff hks

/-! ### Parameter choice `ε_h`, `T`, and Eqs. `(\ref{condition1})`–`(\ref{condition2})` -/

/-- The Hoeffding precision parameter `ε_h = ε / (2 (5 · 4^D + 1))` (`main.tex:465`). -/
noncomputable def hoeffdingParam (D : ℕ) (ε : ℝ) : ℝ :=
  ε / (2 * (5 * (4 : ℝ) ^ D + 1))

theorem hoeffdingParam_pos (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < hoeffdingParam D ε := by
  unfold hoeffdingParam
  positivity

theorem hoeffdingParam_le (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    hoeffdingParam D ε ≤ ε / 12 := by
  unfold hoeffdingParam
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ D := one_le_pow₀ (by norm_num)
  have hden : (12 : ℝ) ≤ 2 * (5 * (4 : ℝ) ^ D + 1) := by linarith
  exact div_le_div_of_nonneg_left (le_of_lt hε) (by norm_num) hden

/-- Real-valued sample parameter `T_real` of `main.tex:477-478`:
`T_real = (16 (5 · 4^D + 1)² / ε²) log(10240 (5 · 4^D + 1)⁴ / (δ ε⁴))`. -/
noncomputable def sampleCountReal (D : ℕ) (ε δ : ℝ) : ℝ :=
  (4 / (hoeffdingParam D ε) ^ 2) * Real.log (640 / (δ * (hoeffdingParam D ε) ^ 4))

/-- Explicit algebraic form matching `main.tex:478`. -/
theorem sampleCountReal_eq_explicit (D : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    sampleCountReal D ε δ =
      (16 * (5 * (4 : ℝ) ^ D + 1) ^ 2 / ε ^ 2) *
        Real.log (10240 * (5 * (4 : ℝ) ^ D + 1) ^ 4 / (δ * ε ^ 4)) := by
  unfold sampleCountReal hoeffdingParam
  have hA : (5 * (4 : ℝ) ^ D + 1) ≠ 0 := by positivity
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  congr 1
  · field_simp [hA, hε0]
    ring
  · congr 1
    field_simp [hA, hε0, hδ0]
    ring

/-- Integer sample parameter `T = ⌈T_real⌉` used in Algorithm 1. -/
noncomputable def sampleCount (D : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil (sampleCountReal D ε δ)

/-- Eq. `(\ref{condition1})` (`main.tex:461`): for `ε_d ≤ ε / 4^(D+2)` and
`ε_h = hoeffdingParam D ε`, `4^D (5 ε_h + 8 ε_d) + ε_h ≤ ε`. -/
theorem condition1_holds (D : ℕ) {ε ε_d : ℝ} (hε_d : ε_d ≤ ε / (4 : ℝ) ^ (D + 2)) :
    (4 : ℝ) ^ D * (5 * hoeffdingParam D ε + 8 * ε_d) + hoeffdingParam D ε ≤ ε := by
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ D := by positivity
  have hApos : (0 : ℝ) < 5 * (4 : ℝ) ^ D + 1 := by positivity
  have h1 : (4 : ℝ) ^ D * (5 * hoeffdingParam D ε) + hoeffdingParam D ε = ε / 2 := by
    unfold hoeffdingParam
    field_simp [ne_of_gt hApos]
  have h2 : (4 : ℝ) ^ D * (8 * ε_d) ≤ ε / 2 := by
    have hpow : (4 : ℝ) ^ (D + 2) = 16 * (4 : ℝ) ^ D := by
      rw [pow_add]
      ring
    calc (4 : ℝ) ^ D * (8 * ε_d)
        ≤ (4 : ℝ) ^ D * (8 * (ε / (4 : ℝ) ^ (D + 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε_d (by norm_num)) (le_of_lt h4pos)
      _ = ε / 2 := by
          rw [hpow]
          field_simp [ne_of_gt h4pos]
          ring
  linarith

/-- Bernoulli's inequality: for `p ≤ 1` and `N : ℕ`, `1 - N * p ≤ (1 - p) ^ N`. -/
private theorem one_sub_mul_le_pow_of_le_one {p : ℝ} (hp1 : p ≤ 1) (N : ℕ) :
    1 - (N : ℝ) * p ≤ (1 - p) ^ N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have h1 : (1 - (k : ℝ) * p) * (1 - p) ≤ (1 - p) ^ k * (1 - p) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp1)
    have h2 : 1 - ((k : ℝ) + 1) * p ≤ (1 - (k : ℝ) * p) * (1 - p) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg p]
    exact h2.trans h1

/-- Quadratic lower bound on the exponential: for `x ≥ 0`, `x² / 2 ≤ exp x` (`main.tex:473`). -/
private theorem sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    pow_zero, pow_one, div_one, zero_add] at h
  linarith

/-- Lower bound `1 ≤ sampleCountReal D ε δ` for all `D : ℕ` and `0 < ε, δ < 1`. -/
theorem one_le_sampleCountReal (D : ℕ) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ sampleCountReal D ε δ := by
  let ε_h := hoeffdingParam D ε
  have hεh_pos : 0 < ε_h := hoeffdingParam_pos D hε0
  have hεh_le : ε_h ≤ 1 / 12 := (hoeffdingParam_le D hε0).trans (by linarith)
  have hεh2 : ε_h ^ 2 ≤ 1 / 144 := by nlinarith
  have hεh4 : ε_h ^ 4 ≤ 1 / 20736 := by nlinarith [sq_nonneg ε_h]
  have harg : Real.exp 1 ≤ 640 / (δ * ε_h ^ 4) := by
    have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hden_pos : 0 < δ * ε_h ^ 4 := by positivity
    have hden_le : δ * ε_h ^ 4 ≤ 1 / 20736 := by
      calc δ * ε_h ^ 4 ≤ 1 * (1 / 20736) :=
            mul_le_mul (le_of_lt hδ1) hεh4 (by positivity) zero_le_one
        _ = 1 / 20736 := one_mul _
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hlog : 1 ≤ Real.log (640 / (δ * ε_h ^ 4)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) harg
  have hfac : (1 : ℝ) ≤ 4 / ε_h ^ 2 := by
    rw [one_le_div (by positivity)]
    linarith
  change 1 ≤ (4 / ε_h ^ 2) * Real.log (640 / (δ * ε_h ^ 4))
  nlinarith

/-- Consequently `1 ≤ sampleCount D ε δ`. -/
theorem one_le_sampleCount (D : ℕ) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ sampleCount D ε δ := by
  have h1 := one_le_sampleCountReal D hε0 hε1 hδ0 hδ1
  exact Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : sampleCountReal D ε δ ≤ 0 := by
      have := Nat.le_ceil (sampleCountReal D ε δ)
      rw [show Nat.ceil (sampleCountReal D ε δ) = 0 from h0] at this
      simpa using this
    linarith)

/-- The Hoeffding failure bound `2 exp(-T ε_h² / 2)` is at most `1` for `T = sampleCount D ε δ`. -/
theorem two_mul_exp_le_one_of_sampleCount (D : ℕ) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    2 * Real.exp (-((sampleCount D ε δ : ℝ) * (hoeffdingParam D ε) ^ 2) / 2) ≤ 1 := by
  let ε_h := hoeffdingParam D ε
  let T := sampleCount D ε δ
  have hεh_pos : 0 < ε_h := hoeffdingParam_pos D hε0
  have hεh_le : ε_h ≤ 1 / 12 := (hoeffdingParam_le D hε0).trans (by linarith)
  have hεh2 : ε_h ^ 2 ≤ 1 / 144 := by nlinarith
  have hεh4 : ε_h ^ 4 ≤ 1 / 20736 := by nlinarith [sq_nonneg ε_h]
  have hT_ge : sampleCountReal D ε δ ≤ (T : ℝ) := Nat.le_ceil _
  have harg_ge : 2 ≤ 640 / (δ * ε_h ^ 4) := by
    rw [le_div_iff₀ (by positivity)]
    have hden_le : δ * ε_h ^ 4 ≤ 1 / 20736 := by nlinarith [sq_nonneg ε_h]
    nlinarith
  have hquarter : Real.log (640 / (δ * ε_h ^ 4)) ≤ (T : ℝ) * ε_h ^ 2 / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hT_ge (by positivity : 0 ≤ ε_h ^ 2 / 4)
    have hsimp : sampleCountReal D ε δ * (ε_h ^ 2 / 4) = Real.log (640 / (δ * ε_h ^ 4)) := by
      unfold sampleCountReal
      dsimp only [ε_h]
      have hne : hoeffdingParam D ε ≠ 0 := ne_of_gt hεh_pos
      field_simp [hne]
    linarith
  have hexp_q : 2 ≤ Real.exp ((T : ℝ) * ε_h ^ 2 / 4) := by
    calc (2 : ℝ) ≤ 640 / (δ * ε_h ^ 4) := harg_ge
      _ = Real.exp (Real.log (640 / (δ * ε_h ^ 4))) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((T : ℝ) * ε_h ^ 2 / 4) := Real.exp_le_exp.mpr hquarter
  have hexp_h : 4 ≤ Real.exp ((T : ℝ) * ε_h ^ 2 / 2) := by
    have hadd : (T : ℝ) * ε_h ^ 2 / 2 = (T : ℝ) * ε_h ^ 2 / 4 + (T : ℝ) * ε_h ^ 2 / 4 := by ring
    rw [hadd, Real.exp_add]
    nlinarith
  rw [show -((T : ℝ) * ε_h ^ 2) / 2 = -((T : ℝ) * ε_h ^ 2 / 2) by ring, Real.exp_neg]
  have hinv : (Real.exp ((T : ℝ) * ε_h ^ 2 / 2))⁻¹ ≤ (4 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hexp_h
  linarith

/-- Eq. `(\ref{condition2})` (`main.tex:463, 468-478`): for `T = sampleCount D ε δ` and
`ε_h = hoeffdingParam D ε`, `(1 - 2 exp(-T ε_h² / 2))^(8 T² + T + 1) ≥ 1 - δ`. -/
theorem condition2_holds (D : ℕ) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (1 - 2 * Real.exp (-((sampleCount D ε δ : ℝ) * (hoeffdingParam D ε) ^ 2) / 2)) ^
        (8 * (sampleCount D ε δ) ^ 2 + sampleCount D ε δ + 1) := by
  let ε_h := hoeffdingParam D ε
  let T := sampleCount D ε δ
  have hεh_pos : 0 < ε_h := hoeffdingParam_pos D hε0
  have hT1 : 1 ≤ T := one_le_sampleCount D hε0 hε1 hδ0 hδ1
  have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  let p := 2 * Real.exp (-((T : ℝ) * ε_h ^ 2) / 2)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := two_mul_exp_le_one_of_sampleCount D hε0 hε1 hδ0 hδ1
  have hbern := one_sub_mul_le_pow_of_le_one hp1 (8 * T ^ 2 + T + 1)
  have hquad_T : ((8 * T ^ 2 + T + 1 : ℕ) : ℝ) ≤ 10 * (T : ℝ) ^ 2 := by
    push_cast
    nlinarith
  have hTsq_le : (T : ℝ) ^ 2 ≤ 32 * Real.exp ((T : ℝ) * ε_h ^ 2 / 4) / ε_h ^ 4 := by
    have hsq := sq_div_two_le_exp (by positivity : (0 : ℝ) ≤ (T : ℝ) * ε_h ^ 2 / 4)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ε_h ^ 4)]
    have halg : ((T : ℝ) * ε_h ^ 2 / 4) ^ 2 / 2 = (T : ℝ) ^ 2 * ε_h ^ 4 / 32 := by ring
    linarith
  have hT_ge : sampleCountReal D ε δ ≤ (T : ℝ) := Nat.le_ceil _
  have hquarter : Real.log (640 / (δ * ε_h ^ 4)) ≤ (T : ℝ) * ε_h ^ 2 / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hT_ge (by positivity : 0 ≤ ε_h ^ 2 / 4)
    have hsimp : sampleCountReal D ε δ * (ε_h ^ 2 / 4) = Real.log (640 / (δ * ε_h ^ 4)) := by
      unfold sampleCountReal
      dsimp only [ε_h]
      have hne : hoeffdingParam D ε ≠ 0 := ne_of_gt hεh_pos
      field_simp [hne]
    linarith
  have hexp_neg_q : Real.exp (-((T : ℝ) * ε_h ^ 2 / 4)) ≤ δ * ε_h ^ 4 / 640 := by
    have h1 : 640 / (δ * ε_h ^ 4) ≤ Real.exp ((T : ℝ) * ε_h ^ 2 / 4) := by
      calc 640 / (δ * ε_h ^ 4) = Real.exp (Real.log (640 / (δ * ε_h ^ 4))) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((T : ℝ) * ε_h ^ 2 / 4) := Real.exp_le_exp.mpr hquarter
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 640 / (δ * ε_h ^ 4)) h1
    rwa [inv_div] at hinv
  have hexp_split :
      Real.exp ((T : ℝ) * ε_h ^ 2 / 4) * Real.exp (-((T : ℝ) * ε_h ^ 2) / 2) =
        Real.exp (-((T : ℝ) * ε_h ^ 2 / 4)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h20 : 20 * (T : ℝ) ^ 2 * Real.exp (-((T : ℝ) * ε_h ^ 2) / 2) ≤ δ := by
    calc 20 * (T : ℝ) ^ 2 * Real.exp (-((T : ℝ) * ε_h ^ 2) / 2)
        ≤ 20 * (32 * Real.exp ((T : ℝ) * ε_h ^ 2 / 4) / ε_h ^ 4) *
            Real.exp (-((T : ℝ) * ε_h ^ 2) / 2) := by
          gcongr
      _ = (640 / ε_h ^ 4) *
            (Real.exp ((T : ℝ) * ε_h ^ 2 / 4) * Real.exp (-((T : ℝ) * ε_h ^ 2) / 2)) := by ring
      _ = (640 / ε_h ^ 4) * Real.exp (-((T : ℝ) * ε_h ^ 2 / 4)) := by rw [hexp_split]
      _ ≤ (640 / ε_h ^ 4) * (δ * ε_h ^ 4 / 640) :=
          mul_le_mul_of_nonneg_left hexp_neg_q (by positivity)
      _ = δ := by field_simp [ne_of_gt hεh_pos]
  have hprod_le : ((8 * T ^ 2 + T + 1 : ℕ) : ℝ) * p ≤ δ := by
    calc ((8 * T ^ 2 + T + 1 : ℕ) : ℝ) * p
        ≤ (10 * (T : ℝ) ^ 2) * p := mul_le_mul_of_nonneg_right hquad_T hp0
      _ = 20 * (T : ℝ) ^ 2 * Real.exp (-((T : ℝ) * ε_h ^ 2) / 2) := by ring
      _ ≤ δ := h20
  linarith

/-! ### Theorem 1 (Decomposition form and Circuit form) and Sample Complexity Bounds -/

/-- **Theorem 1 (Bipartite decomposition form)** (`main.tex:329-339`):
given any bipartite `CZ` decomposition `d` with `D` cross-`CZ` gates, any accuracy `0 < ε < 1`,
any failure probability `0 < δ < 1`, any density matrix `ρ_out`, and any noisy CPTP
implementations `E₁`, `E₂` within diamond distance `ε / 4^(D+2)` of the ideal divided subcircuits,
Algorithm 1 with `T = sampleCount D ε δ` uses `8 T³` copies of `ρ_out` and outputs `F_est`
satisfying `|F_est - decompFidelity d ρ_out| ≤ ε` with probability at least `1 - δ`. -/
theorem theorem_divide_and_conquer_verification_decomp {m r D : ℕ}
    (d : BipartiteCZDecomp m r D)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (E₁ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (LeftReg m) (LeftReg m))
    (E₂ : (Fin D → Bool) → (Fin D → Bool) → (Fin 3 → Bool) →
      Superoperator (RightReg r) (RightReg r))
    (hE₁ : ∀ i i' l, IsCPTP (E₁ i i' l))
    (hE₂ : ∀ j j' l, IsCPTP (E₂ j j' l))
    (hε₁ : ∀ i i' l,
      diamondNorm (unitaryChannel (dividedGate1 (d.decompV i) (d.decompV i') l) - E₁ i i' l) ≤
        ε / (4 : ℝ) ^ (D + 2))
    (hε₂ : ∀ j j' l,
      diamondNorm (unitaryChannel (dividedGate2 (d.decompW j) (d.decompW j') l) - E₂ j j' l) ≤
        ε / (4 : ℝ) ^ (D + 2))
    {ρ : Matrix (BitPair m r) (BitPair m r) ℂ} (hρ : IsDensityMatrix ρ) :
    let T := sampleCount D ε δ
    1 - δ ≤
      ((algorithm1PMF T T T E₁ E₂ hE₁ hE₂ ρ hρ).toOuterMeasure
        {ω | |algorithm1Estimate ω - decompFidelity d ρ| ≤ ε}).toReal := by
  intro T
  have hT1 : 1 ≤ T := one_le_sampleCount D hε0 hε1 hδ0 hδ1
  have hεh_pos : 0 < hoeffdingParam D ε := hoeffdingParam_pos D hε0
  have hp_nonneg : 0 ≤ 1 - 2 * Real.exp (-((T : ℝ) * (hoeffdingParam D ε) ^ 2) / 2) :=
    sub_nonneg.mpr (two_mul_exp_le_one_of_sampleCount D hε0 hε1 hδ0 hδ1)
  have hcond1 : (4 : ℝ) ^ D * (5 * hoeffdingParam D ε + 8 * (ε / (4 : ℝ) ^ (D + 2))) +
      hoeffdingParam D ε ≤ ε := condition1_holds D le_rfl
  have hcond2 : 1 - δ ≤
      (1 - 2 * Real.exp (-((T : ℝ) * (hoeffdingParam D ε) ^ 2) / 2)) ^ (8 * T ^ 2 + T + 1) :=
    condition2_holds D hε0 hε1 hδ0 hδ1
  have halg := algorithm1_prob_ge d hT1 E₁ E₂ hE₁ hE₂ (le_of_lt hεh_pos) hp_nonneg hε₁ hε₂ hρ
  exact hcond2.trans (halg.trans (pmf_prob_mono _ fun ω hω ↦ le_trans hω hcond1))

/-- **Theorem 1 (Circuit-level main theorem)** (`main.tex:329-339`):
for any `n`-qubit circuit `C` over `{single-qubit, CZ}` gates preparing `|ψ_t⟩ = U|0^n⟩` and any
partition `A ⊆ Fin n` with `n / 2 ≤ |A|` (in exact integer form `n ≤ 2 * |A|`) and
`D = czCutCount C A` cross-`CZ` gates: there exists a bipartite decomposition `d` of `U` along
`(A, Aᶜ)` such that the two divided subcircuits act on `m + 1` and `n - m + 1 ≤ m + 1` qubits,
and for any `0 < ε, δ < 1`, any `n`-qubit density matrix `ρ_out`, and any noisy CPTP
implementations of the divided subcircuits within diamond distance `ε / 4^(D+2)`, Algorithm 1
with `T = sampleCount D ε δ` uses `8 T³` copies of `ρ_out` and outputs `F_est` satisfying
`|F_est - ⟨ψ_t|ρ_out|ψ_t⟩| ≤ ε` with probability at least `1 - δ`. -/
theorem theorem_divide_and_conquer_verification {n : ℕ} (C : Circuit n)
    (hC : C.IsOver singleQubitAndCZGateSet) (A : Finset (Fin n)) (hA : n ≤ 2 * A.card) :
    ∃ d : BipartiteCZDecomp A.card Aᶜ.card (czCutCount C A),
      reindexedUnitary (partitionBasisEquiv A) (Circuit.matrix C) = d.unitary ∧
      Aᶜ.card + 1 ≤ A.card + 1 ∧
      ∀ {ε δ : ℝ}, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      ∀ (E₁ : (Fin (czCutCount C A) → Bool) → (Fin (czCutCount C A) → Bool) → (Fin 3 → Bool) →
          Superoperator (LeftReg A.card) (LeftReg A.card))
        (E₂ : (Fin (czCutCount C A) → Bool) → (Fin (czCutCount C A) → Bool) → (Fin 3 → Bool) →
          Superoperator (RightReg Aᶜ.card) (RightReg Aᶜ.card))
        (hE₁ : ∀ i i' l, IsCPTP (E₁ i i' l))
        (hE₂ : ∀ j j' l, IsCPTP (E₂ j j' l)),
        (∀ i i' l,
          diamondNorm (unitaryChannel (dividedGate1 (d.decompV i) (d.decompV i') l) - E₁ i i' l) ≤
            ε / (4 : ℝ) ^ (czCutCount C A + 2)) →
        (∀ j j' l,
          diamondNorm (unitaryChannel (dividedGate2 (d.decompW j) (d.decompW j') l) - E₂ j j' l) ≤
            ε / (4 : ℝ) ^ (czCutCount C A + 2)) →
        ∀ {ρ_out : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ_out),
          let T := sampleCount (czCutCount C A) ε δ
          let ρ_part := reindexedMatrix (partitionBasisEquiv A) ρ_out
          let hρ_part := isDensityMatrix_reindexedMatrix (partitionBasisEquiv A) hρ
          Fintype.card (Fin T × Fin T × (Fin 3 → Bool) × Fin T) = 8 * T ^ 3 ∧
          1 - δ ≤
            ((algorithm1PMF T T T E₁ E₂ hE₁ hE₂ ρ_part hρ_part).toOuterMeasure
              {ω | |algorithm1Estimate ω -
                pureStateFidelity (targetState (Circuit.matrix C)) ρ_out| ≤ ε}).toReal := by
  obtain ⟨d, hd⟩ := exists_bipartiteCZDecomp_of_isOver C hC A
  have hcomp_card : Aᶜ.card + 1 ≤ A.card + 1 := by
    have hsum : A.card + Aᶜ.card = n := by simp
    omega
  refine ⟨d, hd.symm, hcomp_card, ?_⟩
  intro ε δ hε0 hε1 hδ0 hδ1 E₁ E₂ hE₁ hE₂ hε₁ hε₂ ρ_out hρ
  refine ⟨algorithm1_copy_count_diag _, ?_⟩
  have hfid := decompFidelity_eq_pureStateFidelity A (Circuit.matrix C) d hd.symm ρ_out
  have hmain := theorem_divide_and_conquer_verification_decomp d hε0 hε1 hδ0 hδ1
    E₁ E₂ hE₁ hE₂ hε₁ hε₂ (isDensityMatrix_reindexedMatrix (partitionBasisEquiv A) hρ)
  simpa only [hfid] using hmain

/-! ### Explicit non-asymptotic and asymptotic sample-complexity upper bounds (`main.tex:336`) -/

/-- Non-asymptotic upper bound on `sampleCount D ε δ` valid for ALL `D : ℕ` and `0 < ε, δ < 1`. -/
theorem sampleCount_le_nonasymptotic (D : ℕ) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (sampleCount D ε δ : ℝ) ≤
      27648 * ((2 : ℝ) ^ (4 * D) / ε ^ 2) * (1 + (D : ℝ) + Real.log (1 / (δ * ε ^ 4))) := by
  have h1 : 1 ≤ sampleCountReal D ε δ := one_le_sampleCountReal D hε0 hε1 hδ0 hδ1
  have hceil : (sampleCount D ε δ : ℝ) ≤ 2 * sampleCountReal D ε δ := by
    unfold sampleCount
    have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ sampleCountReal D ε δ)
    linarith
  have h54 : 5 * (4 : ℝ) ^ D + 1 ≤ 6 * (2 : ℝ) ^ (2 * D) := by
    have h42 : (4 : ℝ) ^ D = (2 : ℝ) ^ (2 * D) := by
      rw [pow_mul]
      norm_num
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * D) := one_le_pow₀ (by norm_num)
    linarith
  have h54_sq : (5 * (4 : ℝ) ^ D + 1) ^ 2 ≤ 36 * (2 : ℝ) ^ (4 * D) := by
    have hsq : (6 * (2 : ℝ) ^ (2 * D)) ^ 2 = 36 * (2 : ℝ) ^ (4 * D) := by
      rw [mul_pow, ← pow_mul]
      have : 2 * D * 2 = 4 * D := by ring
      rw [this]
      norm_num
    nlinarith [show (0 : ℝ) ≤ 5 * (4 : ℝ) ^ D + 1 by positivity]
  have h54_fourth : (5 * (4 : ℝ) ^ D + 1) ^ 4 ≤ 1296 * (2 : ℝ) ^ (8 * D) := by
    have h4 : (36 * (2 : ℝ) ^ (4 * D)) ^ 2 = 1296 * (2 : ℝ) ^ (8 * D) := by
      rw [mul_pow, ← pow_mul]
      have : 4 * D * 2 = 8 * D := by ring
      rw [this]
      norm_num
    have hsq2 : ((5 * (4 : ℝ) ^ D + 1) ^ 2) ^ 2 ≤ (36 * (2 : ℝ) ^ (4 * D)) ^ 2 := by
      nlinarith [sq_nonneg (5 * (4 : ℝ) ^ D + 1)]
    have hp4 : ((5 * (4 : ℝ) ^ D + 1) ^ 2) ^ 2 = (5 * (4 : ℝ) ^ D + 1) ^ 4 := by ring
    linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hlog_const : Real.log (10240 * 1296 : ℝ) ≤ 24 := by
    rw [← Real.log_exp 24]
    refine Real.log_le_log (by norm_num) ?_
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ 24 ≤ (Real.exp 1) ^ 24 := pow_le_pow_left₀ (by norm_num) h2e 24
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hlog_le :
      Real.log (10240 * (5 * (4 : ℝ) ^ D + 1) ^ 4 / (δ * ε ^ 4)) ≤
        24 * (1 + (D : ℝ) + Real.log (1 / (δ * ε ^ 4))) := by
    have harg_le :
        10240 * (5 * (4 : ℝ) ^ D + 1) ^ 4 / (δ * ε ^ 4) ≤
          (10240 * 1296 : ℝ) * (2 : ℝ) ^ (8 * D) * (1 / (δ * ε ^ 4)) := by
      have hmul : 10240 * (5 * (4 : ℝ) ^ D + 1) ^ 4 ≤
          (10240 * 1296 : ℝ) * (2 : ℝ) ^ (8 * D) := by linarith
      calc 10240 * (5 * (4 : ℝ) ^ D + 1) ^ 4 / (δ * ε ^ 4)
          ≤ ((10240 * 1296 : ℝ) * (2 : ℝ) ^ (8 * D)) / (δ * ε ^ 4) :=
            div_le_div_of_nonneg_right hmul (by positivity)
        _ = (10240 * 1296 : ℝ) * (2 : ℝ) ^ (8 * D) * (1 / (δ * ε ^ 4)) := by ring
    have hlog_pos : 0 ≤ Real.log (1 / (δ * ε ^ 4)) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (by positivity)]
      have hε4 : ε ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hε0) (le_of_lt hε1)
      nlinarith
    have h8D : 8 * (D : ℝ) * Real.log 2 ≤ 8 * (D : ℝ) := by
      have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      nlinarith
    calc Real.log (10240 * (5 * (4 : ℝ) ^ D + 1) ^ 4 / (δ * ε ^ 4))
        ≤ Real.log ((10240 * 1296 : ℝ) * (2 : ℝ) ^ (8 * D) * (1 / (δ * ε ^ 4))) :=
          Real.log_le_log (by positivity) harg_le
      _ = Real.log (10240 * 1296 : ℝ) + Real.log ((2 : ℝ) ^ (8 * D)) +
            Real.log (1 / (δ * ε ^ 4)) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity)]
      _ = Real.log (10240 * 1296 : ℝ) + ((8 * D : ℕ) : ℝ) * Real.log 2 +
            Real.log (1 / (δ * ε ^ 4)) := by rw [Real.log_pow]
      _ ≤ 24 + 8 * (D : ℝ) + Real.log (1 / (δ * ε ^ 4)) := by
          have hcast : ((8 * D : ℕ) : ℝ) * Real.log 2 = 8 * (D : ℝ) * Real.log 2 := by
            push_cast; rfl
          rw [hcast]
          exact add_le_add (add_le_add hlog_const h8D) le_rfl
      _ ≤ 24 * (1 + (D : ℝ) + Real.log (1 / (δ * ε ^ 4))) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) D]
  have hlog_lhs_nn : 0 ≤ Real.log (10240 * (5 * (4 : ℝ) ^ D + 1) ^ 4 / (δ * ε ^ 4)) := by
    refine Real.log_nonneg ?_
    rw [one_le_div (by positivity)]
    have h1 : (1 : ℝ) ≤ (5 * (4 : ℝ) ^ D + 1) ^ 4 := by
      have : (1 : ℝ) ≤ 5 * (4 : ℝ) ^ D + 1 := by
        have : (0 : ℝ) ≤ (4 : ℝ) ^ D := by positivity
        linarith
      exact one_le_pow₀ this
    have h2 : δ * ε ^ 4 ≤ 1 := by
      have hε4 : ε ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hε0) (le_of_lt hε1)
      nlinarith
    linarith
  have hpref : 16 * (5 * (4 : ℝ) ^ D + 1) ^ 2 / ε ^ 2 ≤ 576 * ((2 : ℝ) ^ (4 * D) / ε ^ 2) := by
    calc 16 * (5 * (4 : ℝ) ^ D + 1) ^ 2 / ε ^ 2
        ≤ 16 * (36 * (2 : ℝ) ^ (4 * D)) / ε ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 576 * ((2 : ℝ) ^ (4 * D) / ε ^ 2) := by ring
  rw [sampleCountReal_eq_explicit D hε0 hδ0] at hceil
  have hmul_le :
      (16 * (5 * (4 : ℝ) ^ D + 1) ^ 2 / ε ^ 2) *
          Real.log (10240 * (5 * (4 : ℝ) ^ D + 1) ^ 4 / (δ * ε ^ 4)) ≤
        (576 * ((2 : ℝ) ^ (4 * D) / ε ^ 2)) *
          (24 * (1 + (D : ℝ) + Real.log (1 / (δ * ε ^ 4)))) :=
    mul_le_mul hpref hlog_le hlog_lhs_nn (by positivity)
  linarith

/-- Non-asymptotic upper bound on total copies `8 T³` valid for ALL `D : ℕ`, `0 < ε, δ < 1`. -/
theorem totalCopies_le_nonasymptotic (D : ℕ) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (8 * (sampleCount D ε δ) ^ 3 : ℝ) ≤
      (8 * 27648 ^ 3 : ℝ) * ((2 : ℝ) ^ (12 * D) / ε ^ 6) *
        (1 + (D : ℝ) + Real.log (1 / (δ * ε ^ 4))) ^ 3 := by
  have hT := sampleCount_le_nonasymptotic D hε0 hε1 hδ0 hδ1
  have hT3 : ((sampleCount D ε δ : ℝ)) ^ 3 ≤
      (27648 * ((2 : ℝ) ^ (4 * D) / ε ^ 2) * (1 + (D : ℝ) + Real.log (1 / (δ * ε ^ 4)))) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hT 3
  have halg :
      8 * (27648 * ((2 : ℝ) ^ (4 * D) / ε ^ 2) *
          (1 + (D : ℝ) + Real.log (1 / (δ * ε ^ 4)))) ^ 3 =
        (8 * 27648 ^ 3 : ℝ) * ((2 : ℝ) ^ (12 * D) / ε ^ 6) *
          (1 + (D : ℝ) + Real.log (1 / (δ * ε ^ 4))) ^ 3 := by
    rw [mul_pow, mul_pow, div_pow, ← pow_mul, ← pow_mul]
    have h12 : 4 * D * 3 = 12 * D := by ring
    rw [h12]
    ring
  linarith

/-- Exact paper asymptotic form (`main.tex:336, 479`): whenever `1 ≤ D + log(1 / (δ ε⁴))`
(in particular whenever `1 ≤ D`, or `ε ≤ 1/2`, or `δ ≤ 1/2`), the total sample count `8 T³`
satisfies `8 T³ ≤ C * (2^(12 D) / ε⁶) * (D + log(1 / (δ ε⁴)))³` with an absolute constant `C`. -/
theorem totalCopies_le_of_one_le (D : ℕ) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hge : 1 ≤ (D : ℝ) + Real.log (1 / (δ * ε ^ 4))) :
    (8 * (sampleCount D ε δ) ^ 3 : ℝ) ≤
      (8 * 55296 ^ 3 : ℝ) * ((2 : ℝ) ^ (12 * D) / ε ^ 6) *
        ((D : ℝ) + Real.log (1 / (δ * ε ^ 4))) ^ 3 := by
  have h1 := totalCopies_le_nonasymptotic D hε0 hε1 hδ0 hδ1
  have hsum : 1 + (D : ℝ) + Real.log (1 / (δ * ε ^ 4)) ≤
      2 * ((D : ℝ) + Real.log (1 / (δ * ε ^ 4))) := by linarith
  have hcub : (1 + (D : ℝ) + Real.log (1 / (δ * ε ^ 4))) ^ 3 ≤
      8 * ((D : ℝ) + Real.log (1 / (δ * ε ^ 4))) ^ 3 := by
    have h := pow_le_pow_left₀ (by linarith) hsum 3
    rw [mul_pow] at h
    have h23 : (2 : ℝ) ^ 3 = 8 := by norm_num
    rwa [h23] at h
  have hmul := mul_le_mul_of_nonneg_left hcub
    (by positivity : (0 : ℝ) ≤ (8 * 27648 ^ 3 : ℝ) * ((2 : ℝ) ^ (12 * D) / ε ^ 6))
  have hconst :
      (8 * 27648 ^ 3 : ℝ) * ((2 : ℝ) ^ (12 * D) / ε ^ 6) *
          (8 * ((D : ℝ) + Real.log (1 / (δ * ε ^ 4))) ^ 3) =
        (8 * 55296 ^ 3 : ℝ) * ((2 : ℝ) ^ (12 * D) / ε ^ 6) *
          ((D : ℝ) + Real.log (1 / (δ * ε ^ 4))) ^ 3 := by ring
  linarith

/-- Polynomial sample complexity for sparse states (`main.tex:332-338`): if the cross-`CZ` count
grows logarithmically (`D n ≤ c * log n + c₀` for `n ≥ 1`), then for any fixed `0 < ε, δ < 1`,
the total copy count `8 T³` of Algorithm 1 is polynomially bounded in `n`. -/
theorem totalCopies_poly_of_log_denseness (D : ℕ → ℕ) {c c₀ ε δ : ℝ}
    (hc : 0 ≤ c) (hc₀ : 0 ≤ c₀)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hD : ∀ n ≥ 1, (D n : ℝ) ≤ c * Real.log (n : ℝ) + c₀) :
    ∃ (C : ℝ) (deg : ℕ), 0 < C ∧ ∀ n ≥ 1,
      (8 * (sampleCount (D n) ε δ) ^ 3 : ℝ) ≤ C * (n : ℝ) ^ deg := by
  let L := Real.log (1 / (δ * ε ^ 4))
  have hL_nn : 0 ≤ L := by
    refine Real.log_nonneg ?_
    rw [one_le_div (by positivity)]
    have hε4 : ε ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hε0) (le_of_lt hε1)
    nlinarith
  let K : ℕ := Nat.ceil (12 * c)
  let C : ℝ := (8 * 27648 ^ 3 : ℝ) * (Real.exp (12 * c₀) / ε ^ 6) * (1 + c + c₀ + L) ^ 3
  refine ⟨C, K + 3, by positivity, ?_⟩
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hDn := hD n hn
  have h2pow : (2 : ℝ) ^ (12 * D n) ≤ Real.exp (12 * c₀) * (n : ℝ) ^ K := by
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hK : 12 * c ≤ (K : ℝ) := Nat.le_ceil _
    have hexp_arg : ((12 * D n : ℕ) : ℝ) * Real.log 2 ≤
        12 * c₀ + (K : ℝ) * Real.log (n : ℝ) := by
      push_cast
      have h1 : 12 * (D n : ℝ) * Real.log 2 ≤ 12 * (D n : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (D n)]
      have h2 : 12 * (D n : ℝ) ≤ 12 * c * Real.log (n : ℝ) + 12 * c₀ := by linarith
      nlinarith
    have h2eq : (2 : ℝ) ^ (12 * D n) = Real.exp (((12 * D n : ℕ) : ℝ) * Real.log 2) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    have hrhs : Real.exp (12 * c₀ + (K : ℝ) * Real.log (n : ℝ)) =
        Real.exp (12 * c₀) * (n : ℝ) ^ K := by
      rw [Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hn_pos K)]
    rw [h2eq, ← hrhs]
    exact Real.exp_le_exp.mpr hexp_arg
  have hlin : 1 + (D n : ℝ) + L ≤ (1 + c + c₀ + L) * (n : ℝ) := by
    have h1 : 1 + (D n : ℝ) + L ≤ (1 + c₀ + L) + c * Real.log (n : ℝ) := by linarith
    have h2 : (1 + c₀ + L) ≤ (1 + c₀ + L) * (n : ℝ) := by nlinarith
    have h3 : c * Real.log (n : ℝ) ≤ c * (n : ℝ) := mul_le_mul_of_nonneg_left hlogn_le hc
    linarith
  have hcub : (1 + (D n : ℝ) + L) ^ 3 ≤ (1 + c + c₀ + L) ^ 3 * (n : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (by positivity) hlin 3
    rwa [mul_pow] at h
  have hmain := totalCopies_le_nonasymptotic (D n) hε0 hε1 hδ0 hδ1
  calc (8 * (sampleCount (D n) ε δ) ^ 3 : ℝ)
      ≤ (8 * 27648 ^ 3 : ℝ) * ((2 : ℝ) ^ (12 * D n) / ε ^ 6) * (1 + (D n : ℝ) + L) ^ 3 := hmain
    _ ≤ (8 * 27648 ^ 3 : ℝ) * ((Real.exp (12 * c₀) * (n : ℝ) ^ K) / ε ^ 6) *
          ((1 + c + c₀ + L) ^ 3 * (n : ℝ) ^ 3) := by
        gcongr
    _ = C * (n : ℝ) ^ (K + 3) := by
        rw [pow_add]
        simp only [C]
        ring

end

end Papers.arxiv_2109_14928

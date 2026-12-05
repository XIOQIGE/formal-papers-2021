module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Johannes Muhle-Karbe,
   Florian Stebegg, "Liquidity Provision with Adverse Selection and Inventory Costs",
   arXiv:2107.12094 (v1), https://arxiv.org/abs/2107.12094. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.DispersiveConv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Model Definitions (`arXiv:2107.12094`)

Defines the market primitives, admissibility and compatibility predicates, extended real dealer
objectives, Nash equilibrium predicate, equilibrium ODE expressions, and standing model
assumptions for Herdegen, Muhle-Karbe, and Stebegg, *Liquidity Provision with Adverse Selection
and Inventory Costs* (`arXiv:2107.12094v1`).

## Main declarations

- `IsPriceSchedule`, `clientPayoffRaw`, `clientPayoff`, `clientPayoffSym`, `clientScalarPayoff`,
  `IsAdmissible`, `optTradeSym`, `AreCompatible`, `optTradeHet`, `leftSlopeLim`, `rightSlopeLim`:
  Section 2 (`\label{s:client}`) client problem primitives, Definition `\label{def:adm}`, and
  heterogeneous schedule limits (`\label{eq:lr}`, `\label{eq:ol:lr}`).
- `AssType`, `effDensity`, `effCDF`, `effSurvival`, `condMean`, `dealerPayoffMon`,
  `dealerPayoffOli`, `IsSymmetricNashEquilibrium`: effective type density, conditional mean
  `\label{eq:condexp}`, and dealer payoffs (`\label{eq:mon}`, Section `\label{ss:oli}`).
- `odeNumA`, `odeDenMinus`, `odeDenPlus`, `IsOligopolyODESol`, `AssGOli`, `AssFOli`,
  `AssFOliLiteral`, `AssG`, `AssMon`, `AssMonLiteral`, `AssODEEx`, `AssODEUni`: equilibrium ODE
  system `\label{eq:lem:dealer:oli:unique:ODE}` and structural assumptions.

## Source correspondence

`July26.tex` (`arXiv:2107.12094v1`):
- Section `\label{s:client}`: `AssType` (`\label{ass:type}`), `clientPayoffRaw`
  (`\label{eq:client0}`), `clientPayoff` (`\label{eq:client}`), `IsAdmissible` (`\label{def:adm}`),
  `leftSlopeLim`, `rightSlopeLim` (`\label{eq:lr}`), `AreCompatible`.
- Section `\label{s:nash}`: `condMean` (`\label{eq:condexp}`), `dealerPayoffMon` (`\label{eq:mon}`),
  `odeNumA`, `odeDenMinus`, `odeDenPlus`, `IsOligopolyODESol`
  (`\label{eq:lem:dealer:oli:unique:ODE}`), `AssGOli` (`\label{ass:g:oli}`),
  `AssFOli` (`\label{ass:f:oli}`).
- Appendix `\label{s:nash}` proofs: `AssG` (`\label{ass:g}`), `AssMon` (`\label{ass:mon}`),
  `AssODEEx` (`\label{ass:ODE:ex}`), `AssODEUni` (`\label{ass:ODE:uni}`).

## Formalization notes

See `Papers/arxiv-2107.12094/README.md` (`## Formalization Notes`): `AssMon` and `AssFOli` include
the repaired tail and sign conditions, while `AssMonLiteral` and `AssFOliLiteral` retain the
literal source formulations for counterexample verification. `AssODEUni` uses the reciprocal tail
exponent `(K + \gamma_d / \gamma_c) / ((K - 1) \delta_\pm^2)` required by the Appendix B uniqueness
proof (`July26.tex:1091, 1104`) rather than the inverted ratio printed at `July26.tex:941`
(retained in `AssODEUniLiteral`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2107_12094

section ClientPrimitives

/-- A price schedule `P : ℝ → ℝ` is continuous with `P 0 = 0` and twice continuously
differentiable on `{0}ᶜ` (`July26.tex:169`). -/
def IsPriceSchedule (P : ℝ → ℝ) : Prop :=
  Continuous P ∧ P 0 = 0 ∧ ContDiffOn ℝ 2 P ({0}ᶜ)

theorem isPriceSchedule_def (P : ℝ → ℝ) :
    IsPriceSchedule P = (Continuous P ∧ P 0 = 0 ∧ ContDiffOn ℝ 2 P ({0}ᶜ)) := by
  rfl

@[grind =]
theorem isPriceSchedule_iff {P : ℝ → ℝ} :
    IsPriceSchedule P ↔ Continuous P ∧ P 0 = 0 ∧ ContDiffOn ℝ 2 P ({0}ᶜ) := by
  rw [isPriceSchedule_def]

/-- Every price schedule is continuous on `ℝ`. -/
theorem IsPriceSchedule.continuous {P : ℝ → ℝ} (hP : IsPriceSchedule P) : Continuous P :=
  (isPriceSchedule_iff.mp hP).1

/-- Every price schedule vanishes at zero. -/
theorem IsPriceSchedule.map_zero {P : ℝ → ℝ} (hP : IsPriceSchedule P) : P 0 = 0 :=
  (isPriceSchedule_iff.mp hP).2.1

/-- Every price schedule is `C²` on `ℝ \ {0}`. -/
theorem IsPriceSchedule.contDiffOn {P : ℝ → ℝ} (hP : IsPriceSchedule P) :
    ContDiffOn ℝ 2 P ({0}ᶜ) :=
  (isPriceSchedule_iff.mp hP).2.2

/-- Every price schedule is differentiable at nonzero trade sizes. -/
theorem IsPriceSchedule.differentiableAt {P : ℝ → ℝ} (hP : IsPriceSchedule P) {n : ℝ}
    (hn : n ≠ 0) : DifferentiableAt ℝ P n :=
  (hP.contDiffOn.differentiableOn (by decide)).differentiableAt
    (isOpen_compl_singleton.mem_nhds hn)

/-- The marginal price `deriv P` is continuous on `ℝ \ {0}`. -/
theorem IsPriceSchedule.continuousOn_deriv {P : ℝ → ℝ} (hP : IsPriceSchedule P) :
    ContinuousOn (deriv P) ({0}ᶜ) :=
  (hP.contDiffOn.deriv_of_isOpen isOpen_compl_singleton (m := 1) (by decide)).continuousOn

/-- The marginal price `deriv P` is `C¹` on `ℝ \ {0}`. -/
theorem IsPriceSchedule.contDiffOn_deriv {P : ℝ → ℝ} (hP : IsPriceSchedule P) :
    ContDiffOn ℝ 1 (deriv P) ({0}ᶜ) :=
  hP.contDiffOn.deriv_of_isOpen isOpen_compl_singleton (m := 1) (by decide)

/-- The unnormalized client payoff `\bar J_c^{\bf P}(s, m; {\bf n})` from `eq:client0`. -/
noncomputable def clientPayoffRaw (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (s m : ℝ)
    (n : Fin K → ℝ) : ℝ :=
  s * (m + ∑ k, n k) - ∑ k, P k (n k) - (γc / 2) * (m + ∑ k, n k) ^ 2

theorem clientPayoffRaw_def (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (s m : ℝ) (n : Fin K → ℝ) :
    clientPayoffRaw K γc P s m n =
      s * (m + ∑ k, n k) - ∑ k, P k (n k) - (γc / 2) * (m + ∑ k, n k) ^ 2 := by
  rfl

@[simp, grind =]
theorem clientPayoffRaw_apply (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (s m : ℝ) (n : Fin K → ℝ) :
    clientPayoffRaw K γc P s m n =
      s * (m + ∑ k, n k) - ∑ k, P k (n k) - (γc / 2) * (m + ∑ k, n k) ^ 2 := by
  rw [clientPayoffRaw_def]

/-- The normalized client payoff `J_c^{\bf P}(y; {\bf n})` from `eq:client`. -/
noncomputable def clientPayoff (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (y : ℝ)
    (n : Fin K → ℝ) : ℝ :=
  y * ∑ k, n k - ∑ k, P k (n k) - (γc / 2) * (∑ k, n k) ^ 2

theorem clientPayoff_def (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (y : ℝ) (n : Fin K → ℝ) :
    clientPayoff K γc P y n = y * ∑ k, n k - ∑ k, P k (n k) - (γc / 2) * (∑ k, n k) ^ 2 := by
  rfl

@[simp, grind =]
theorem clientPayoff_apply (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (y : ℝ) (n : Fin K → ℝ) :
    clientPayoff K γc P y n = y * ∑ k, n k - ∑ k, P k (n k) - (γc / 2) * (∑ k, n k) ^ 2 := by
  rw [clientPayoff_def]

/-- Exact algebraic reduction `\bar J_c^{\bf P}(s, m; {\bf n}) = J_c^{\bf P}(s - γ_c m; {\bf n})
+ s m - (γ_c / 2) m^2` via effective type `y = s - γ_c m`. -/
theorem clientPayoffRaw_eq_clientPayoff_add (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (s m : ℝ)
    (n : Fin K → ℝ) :
    clientPayoffRaw K γc P s m n =
      clientPayoff K γc P (s - γc * m) n + s * m - (γc / 2) * m ^ 2 := by
  simp only [clientPayoffRaw_apply, clientPayoff_apply]
  ring

/-- The symmetric client payoff `J_c^P(y; {\bf n})` when all `K` dealers quote `P`. -/
noncomputable def clientPayoffSym (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y : ℝ) (n : Fin K → ℝ) : ℝ :=
  clientPayoff K γc (fun _ ↦ P) y n

theorem clientPayoffSym_def (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y : ℝ) (n : Fin K → ℝ) :
    clientPayoffSym K γc P y n =
      y * ∑ k, n k - ∑ k, P (n k) - (γc / 2) * (∑ k, n k) ^ 2 := by
  rfl

@[simp, grind =]
theorem clientPayoffSym_apply (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y : ℝ) (n : Fin K → ℝ) :
    clientPayoffSym K γc P y n = y * ∑ k, n k - ∑ k, P (n k) - (γc / 2) * (∑ k, n k) ^ 2 := by
  rw [clientPayoffSym_def]

/-- Reduced scalar objective `H^P(y; n) = K⁻¹ J_c^P(y; n, ..., n)` from `eq:HP`. -/
noncomputable def clientScalarPayoff (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y n : ℝ) : ℝ :=
  y * n - P n - ((K : ℝ) * γc / 2) * n ^ 2

theorem clientScalarPayoff_def (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y n : ℝ) :
    clientScalarPayoff K γc P y n = y * n - P n - ((K : ℝ) * γc / 2) * n ^ 2 := by
  rfl

@[simp, grind =]
theorem clientScalarPayoff_apply (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y n : ℝ) :
    clientScalarPayoff K γc P y n = y * n - P n - ((K : ℝ) * γc / 2) * n ^ 2 := by
  rw [clientScalarPayoff_def]

theorem clientPayoffSym_const (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y n : ℝ) :
    clientPayoffSym K γc P y (fun _ ↦ n) = (K : ℝ) * clientScalarPayoff K γc P y n := by
  simp only [clientPayoffSym_apply, clientScalarPayoff_apply, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  ring

/-- A price schedule `P` is admissible for `K` dealers (`def:adm`) if it is a price schedule and
for every `y ∈ ℝ`, `clientPayoffSym K γc P y` has a unique maximizer on `ℝ^K`. -/
def IsAdmissible (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) : Prop :=
  IsPriceSchedule P ∧ ∀ y : ℝ, ∃! n : Fin K → ℝ, IsMaxOn (clientPayoffSym K γc P y) univ n

theorem isAdmissible_def (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) :
    IsAdmissible K γc P =
      (IsPriceSchedule P ∧ ∀ y : ℝ, ∃! n : Fin K → ℝ, IsMaxOn (clientPayoffSym K γc P y) univ n) :=
  by rfl

@[grind =]
theorem isAdmissible_iff {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} :
    IsAdmissible K γc P ↔
      IsPriceSchedule P ∧ ∀ y : ℝ, ∃! n : Fin K → ℝ, IsMaxOn (clientPayoffSym K γc P y) univ n := by
  rw [isAdmissible_def]

theorem IsAdmissible.isPriceSchedule {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hP : IsAdmissible K γc P) :
    IsPriceSchedule P :=
  (isAdmissible_iff.mp hP).1

/-- The common optimal trade size `n^P(y)` per dealer for an admissible symmetric schedule `P`
(`def:adm`), returning `0` when the hypothesis fails. -/
noncomputable def optTradeSym (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y : ℝ) : ℝ := by
  classical
  exact if h : ∃ n : ℝ, IsMaxOn (clientPayoffSym K γc P y) univ (fun _ ↦ n)
    then Classical.choose h else 0

theorem optTradeSym_def (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y : ℝ) :
    optTradeSym K γc P y = by
      classical
      exact if h : ∃ n : ℝ, IsMaxOn (clientPayoffSym K γc P y) univ (fun _ ↦ n)
        then Classical.choose h else 0 := by
  rfl

theorem optTradeSym_of_not_exists {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} {y : ℝ}
    (h : ¬ ∃ n : ℝ, IsMaxOn (clientPayoffSym K γc P y) univ (fun _ ↦ n)) :
    optTradeSym K γc P y = 0 := by
  classical
  rw [optTradeSym_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Footnote 2 (`def:adm`): if `1 ≤ K` and `IsAdmissible K γc P`, the unique maximizer of
`clientPayoffSym K γc P y` is symmetric `(fun _ ↦ optTradeSym K γc P y)`. -/
theorem IsAdmissible.isMaxOn_optTradeSym {K : ℕ} (hK : 1 ≤ K) {γc : ℝ} {P : ℝ → ℝ}
    (hP : IsAdmissible K γc P) (y : ℝ) :
    IsMaxOn (clientPayoffSym K γc P y) univ (fun _ ↦ optTradeSym K γc P y) := by
  classical
  obtain ⟨v, hv_max, hv_uniq⟩ := (isAdmissible_iff.mp hP).2 y
  have hsym : ∀ i j : Fin K, v i = v j := fun i j ↦ by
    let σ := Equiv.swap i j
    have hvσ : IsMaxOn (clientPayoffSym K γc P y) univ (v ∘ σ) := by
      intro u hu
      have heq : clientPayoffSym K γc P y (v ∘ σ) = clientPayoffSym K γc P y v := by
        simp only [clientPayoffSym_apply, Function.comp_apply]
        have hs1 : ∑ k : Fin K, v (σ k) = ∑ k : Fin K, v k :=
          Equiv.sum_comp σ (fun k ↦ v k)
        have hs2 : ∑ k : Fin K, P (v (σ k)) = ∑ k : Fin K, P (v k) :=
          Equiv.sum_comp σ (fun k ↦ P (v k))
        rw [hs1, hs2]
      rw [heq]
      exact hv_max hu
    have hveq : v ∘ σ = v := hv_uniq (v ∘ σ) hvσ
    simpa [σ] using congrFun hveq j
  let k₀ : Fin K := ⟨0, hK⟩
  have hex : ∃ n : ℝ, IsMaxOn (clientPayoffSym K γc P y) univ (fun _ ↦ n) := by
    refine ⟨v k₀, ?_⟩
    have hconst : (fun _ : Fin K ↦ v k₀) = v := funext fun j ↦ hsym k₀ j
    simpa only [hconst] using hv_max
  rw [optTradeSym_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

theorem IsAdmissible.optTradeSym_eq_of_isMaxOn {K : ℕ} (hK : 1 ≤ K) {γc : ℝ} {P : ℝ → ℝ}
    (hP : IsAdmissible K γc P) {y : ℝ} {v : Fin K → ℝ}
    (hv : IsMaxOn (clientPayoffSym K γc P y) univ v) (k : Fin K) :
    v k = optTradeSym K γc P y := by
  obtain ⟨_, _, huniq⟩ := (isAdmissible_iff.mp hP).2 y
  have hmax := hP.isMaxOn_optTradeSym hK y
  have heq : v = fun _ ↦ optTradeSym K γc P y := (huniq v hv).trans (huniq _ hmax).symm
  exact congrFun heq k

theorem IsAdmissible.optTradeSym_isMaxOn_scalar {K : ℕ} (hK : 1 ≤ K) {γc : ℝ} {P : ℝ → ℝ}
    (hP : IsAdmissible K γc P) (y : ℝ) :
    IsMaxOn (clientScalarPayoff K γc P y) univ (optTradeSym K γc P y) := by
  intro n _
  have hmax := hP.isMaxOn_optTradeSym hK y (mem_univ (fun _ ↦ n))
  have hmax' : clientPayoffSym K γc P y (fun _ ↦ n) ≤
      clientPayoffSym K γc P y (fun _ ↦ optTradeSym K γc P y) := hmax
  rw [clientPayoffSym_const, clientPayoffSym_const] at hmax'
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  exact (mul_le_mul_iff_right₀ hKpos).mp hmax'

theorem IsAdmissible.optTradeSym_unique_scalar {K : ℕ} (hK : 1 ≤ K) {γc : ℝ} {P : ℝ → ℝ}
    (hP : IsAdmissible K γc P) {y n : ℝ}
    (hn : IsMaxOn (clientScalarPayoff K γc P y) univ n) :
    n = optTradeSym K γc P y := by
  by_contra hne
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hn_sym : IsMaxOn (clientPayoffSym K γc P y) univ (fun _ ↦ n) := by
    intro v _
    refine (hP.isMaxOn_optTradeSym hK y (mem_univ v)).trans ?_
    change clientPayoffSym K γc P y (fun _ ↦ optTradeSym K γc P y) ≤
      clientPayoffSym K γc P y (fun _ ↦ n)
    rw [clientPayoffSym_const, clientPayoffSym_const]
    exact mul_le_mul_of_nonneg_left (hn (mem_univ (optTradeSym K γc P y))) hKpos.le
  exact hne (hP.optTradeSym_eq_of_isMaxOn hK hn_sym ⟨0, hK⟩)

/-- Admissible schedules `P_1, ..., P_K` for `K ≥ 2` dealers are compatible (`Def 2.7`) if each
`P_k` is admissible and `clientPayoff K γc P y` admits a maximizer for some `y ∈ ℝ`. -/
def AreCompatible (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) : Prop :=
  (∀ k : Fin K, IsAdmissible K γc (P k)) ∧
    ∃ y : ℝ, ∃ n : Fin K → ℝ, IsMaxOn (clientPayoff K γc P y) univ n

theorem areCompatible_def (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) :
    AreCompatible K γc P = ((∀ k : Fin K, IsAdmissible K γc (P k)) ∧
      ∃ y : ℝ, ∃ n : Fin K → ℝ, IsMaxOn (clientPayoff K γc P y) univ n) := by
  rfl

@[grind =]
theorem areCompatible_iff {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ} :
    AreCompatible K γc P ↔ (∀ k : Fin K, IsAdmissible K γc (P k)) ∧
      ∃ y : ℝ, ∃ n : Fin K → ℝ, IsMaxOn (clientPayoff K γc P y) univ n := by
  rw [areCompatible_def]

/-- Heterogeneous client optimal response `n_k^{\bf P}(y)` from Theorem `\label{thm:schedules het}`,
returning `0` if no maximizer exists at `y`. -/
noncomputable def optTradeHet (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (y : ℝ) (k : Fin K) : ℝ := by
  classical
  exact if h : ∃ n : Fin K → ℝ, IsMaxOn (clientPayoff K γc P y) univ n
    then Classical.choose h k else 0

theorem optTradeHet_def (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (y : ℝ) (k : Fin K) :
    optTradeHet K γc P y k = by
      classical
      exact if h : ∃ n : Fin K → ℝ, IsMaxOn (clientPayoff K γc P y) univ n
        then Classical.choose h k else 0 := by
  rfl

theorem optTradeHet_isMaxOn {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ} {y : ℝ}
    (h : ∃ n : Fin K → ℝ, IsMaxOn (clientPayoff K γc P y) univ n) :
    IsMaxOn (clientPayoff K γc P y) univ (optTradeHet K γc P y) := by
  classical
  have hfun : optTradeHet K γc P y = Classical.choose h := funext fun k ↦ by
    rw [optTradeHet_def, dite_eq_left_of_eq_true (eq_true h)]
  rw [hfun]
  exact Classical.choose_spec h

/-- Limiting left marginal price `\ell_k = \lim_{n → -∞} P'_k(n)` in `EReal` (`eq:lr`).
Defined via `sInf` on `((fun n ↦ (deriv P n : EReal)) '' Iio 0)` so it avoids `limUnder` junk
when `deriv P` is monotone. -/
noncomputable def leftSlopeLim (P : ℝ → ℝ) : EReal :=
  sInf ((fun n : ℝ ↦ ((deriv P n : ℝ) : EReal)) '' Set.Iio 0)

theorem leftSlopeLim_def (P : ℝ → ℝ) :
    leftSlopeLim P = sInf ((fun n : ℝ ↦ ((deriv P n : ℝ) : EReal)) '' Set.Iio 0) := by
  rfl

/-- Limiting right marginal price `r_k = \lim_{n → ∞} P'_k(n)` in `EReal` (`eq:lr`). -/
noncomputable def rightSlopeLim (P : ℝ → ℝ) : EReal :=
  sSup ((fun n : ℝ ↦ ((deriv P n : ℝ) : EReal)) '' Set.Ioi 0)

theorem rightSlopeLim_def (P : ℝ → ℝ) :
    rightSlopeLim P = sSup ((fun n : ℝ ↦ ((deriv P n : ℝ) : EReal)) '' Set.Ioi 0) := by
  rfl

end ClientPrimitives

section ProbabilityAndDealers

/-- Standing Assumption `\label{ass:type}`: `M` and `S` have positive log-concave densities `fM`
and `fS` on `ℝ`, `ε` has mean zero, and `ε, S, M` are mutually independent. -/
def AssType {Ω : Type*} [MeasurableSpace Ω] (fM fS : ℝ → ℝ) (ε S M : Ω → ℝ)
    (μ : Measure Ω) : Prop :=
  IsProbabilityMeasure μ ∧
    IsLogConcavePDF fM ∧ (∀ m : ℝ, 0 < fM m) ∧
    IsLogConcavePDF fS ∧ (∀ s : ℝ, 0 < fS s) ∧
    Measure.map M μ = volume.withDensity (fun m ↦ ENNReal.ofReal (fM m)) ∧
    Measure.map S μ = volume.withDensity (fun s ↦ ENNReal.ofReal (fS s)) ∧
    Integrable ε μ ∧ (∫ x, ε x ∂μ = 0) ∧
    iIndepFun ![ε, S, M] μ

theorem assType_def {Ω : Type*} [MeasurableSpace Ω] (fM fS : ℝ → ℝ) (ε S M : Ω → ℝ)
    (μ : Measure Ω) :
    AssType fM fS ε S M μ =
      (IsProbabilityMeasure μ ∧
        IsLogConcavePDF fM ∧ (∀ m : ℝ, 0 < fM m) ∧
        IsLogConcavePDF fS ∧ (∀ s : ℝ, 0 < fS s) ∧
        Measure.map M μ = volume.withDensity (fun m ↦ ENNReal.ofReal (fM m)) ∧
        Measure.map S μ = volume.withDensity (fun s ↦ ENNReal.ofReal (fS s)) ∧
        Integrable ε μ ∧ (∫ x, ε x ∂μ = 0) ∧
        iIndepFun ![ε, S, M] μ) := by
  rfl

@[grind =]
theorem assType_iff {Ω : Type*} [MeasurableSpace Ω] {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ}
    {μ : Measure Ω} :
    AssType fM fS ε S M μ ↔
      IsProbabilityMeasure μ ∧
        IsLogConcavePDF fM ∧ (∀ m : ℝ, 0 < fM m) ∧
        IsLogConcavePDF fS ∧ (∀ s : ℝ, 0 < fS s) ∧
        Measure.map M μ = volume.withDensity (fun m ↦ ENNReal.ofReal (fM m)) ∧
        Measure.map S μ = volume.withDensity (fun s ↦ ENNReal.ofReal (fS s)) ∧
        Integrable ε μ ∧ (∫ x, ε x ∂μ = 0) ∧
        iIndepFun ![ε, S, M] μ := by
  rw [assType_def]

/-- Effective type probability density `f(y) = ∫ m, f_S(y + γ_c m) f_M(m) dm` of `Y = S - γ_c M`
(`July26.tex:195`). -/
noncomputable def effDensity (fM fS : ℝ → ℝ) (γc y : ℝ) : ℝ :=
  ∫ m : ℝ, fS (y + γc * m) * fM m

theorem effDensity_def (fM fS : ℝ → ℝ) (γc y : ℝ) :
    effDensity fM fS γc y = ∫ m : ℝ, fS (y + γc * m) * fM m := by
  rfl

/-- Cumulative distribution function `F(x) = ∫_{-∞}^x f(y) dy` (`July26.tex:197`). -/
noncomputable def effCDF (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Iic x, f y

theorem effCDF_def (f : ℝ → ℝ) (x : ℝ) : effCDF f x = ∫ y in Set.Iic x, f y := by
  rfl

/-- Survival function `\ol F(x) = ∫_x^∞ f(y) dy` (`July26.tex:197`). -/
noncomputable def effSurvival (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Ioi x, f y

theorem effSurvival_def (f : ℝ → ℝ) (x : ℝ) : effSurvival f x = ∫ y in Set.Ioi x, f y := by
  rfl

/-- Conditional mean asset payoff `g(y) = E[S | S - γ_c M = y]` (`eq:condexp`). -/
noncomputable def condMean (fM fS : ℝ → ℝ) (γc y : ℝ) : ℝ :=
  (∫ m : ℝ, (y + γc * m) * fS (y + γc * m) * fM m) / (∫ m : ℝ, fS (y + γc * m) * fM m)

theorem condMean_def (fM fS : ℝ → ℝ) (γc y : ℝ) :
    condMean fM fS γc y =
      (∫ m : ℝ, (y + γc * m) * fS (y + γc * m) * fM m) /
        (∫ m : ℝ, fS (y + γc * m) * fM m) := by
  rfl

/-- Extended-real Lebesgue integral obeying the convention of Footnote 5 (`July26.tex:281`): equals
`∫ φ` when `Integrable φ`, `⊥` (`-∞`) when `φ⁺` is integrable and `φ⁻` is not, and `⊤` when
`φ⁺` fails to be integrable. -/
noncomputable def payoffEReal (φ : ℝ → ℝ) : EReal := by
  classical
  exact if Integrable φ volume then (∫ y, φ y : ℝ)
    else if Integrable (fun y ↦ max (φ y) 0) volume then ⊥ else ⊤

theorem payoffEReal_def (φ : ℝ → ℝ) :
    payoffEReal φ = by
      classical
      exact if Integrable φ volume then (∫ y, φ y : ℝ)
        else if Integrable (fun y ↦ max (φ y) 0) volume then ⊥ else ⊤ := by
  rfl

theorem payoffEReal_of_integrable {φ : ℝ → ℝ} (hφ : Integrable φ volume) :
    payoffEReal φ = (∫ y, φ y : ℝ) := by
  classical
  rw [payoffEReal_def]
  split_ifs
  rfl

theorem payoffEReal_of_not_integrable_of_posPart {φ : ℝ → ℝ} (hφ : ¬ Integrable φ volume)
    (hpos : Integrable (fun y ↦ max (φ y) 0) volume) :
    payoffEReal φ = ⊥ := by
  classical
  rw [payoffEReal_def]
  split_ifs
  rfl

/-- Monopolistic dealer's objective `J_d(P)` (`eq:mon`, `July26.tex:281-286`). -/
noncomputable def dealerPayoffMon (γc γd : ℝ) (f g P : ℝ → ℝ) : EReal :=
  payoffEReal (fun y ↦
    let n := optTradeSym 1 γc P y
    (P n - g y * n - (γd / 2) * n ^ 2) * f y)

theorem dealerPayoffMon_def (γc γd : ℝ) (f g P : ℝ → ℝ) :
    dealerPayoffMon γc γd f g P = payoffEReal (fun y ↦
      let n := optTradeSym 1 γc P y
      (P n - g y * n - (γd / 2) * n ^ 2) * f y) := by
  rfl

/-- Dealer 1's oligopolistic objective `J_d^P(P_1)` when dealers `2, ..., K` quote `P`
(`July26.tex:372`). -/
noncomputable def dealerPayoffOli (K : ℕ) (γc γd : ℝ) (f g P P1 : ℝ → ℝ) : EReal :=
  payoffEReal (fun y ↦
    if hK : 0 < K then
      let n1 := optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else P) y ⟨0, hK⟩
      (P1 n1 - g y * n1 - (γd / 2) * n1 ^ 2) * f y
    else 0)

theorem dealerPayoffOli_def (K : ℕ) (γc γd : ℝ) (f g P P1 : ℝ → ℝ) :
    dealerPayoffOli K γc γd f g P P1 = payoffEReal (fun y ↦
      if hK : 0 < K then
        let n1 := optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else P) y ⟨0, hK⟩
        (P1 n1 - g y * n1 - (γd / 2) * n1 ^ 2) * f y
      else 0) := by
  rfl

/-- Symmetric Nash equilibrium predicate (`July26.tex:368`): `P` is admissible for `K` dealers and
no unilateral compatible deviation `P_1` yields strictly higher expected payoff for dealer 1. -/
def IsSymmetricNashEquilibrium (K : ℕ) (γc γd : ℝ) (f g P : ℝ → ℝ) : Prop :=
  IsAdmissible K γc P ∧ ∀ P1 : ℝ → ℝ,
    AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else P) →
    dealerPayoffOli K γc γd f g P P1 ≤ dealerPayoffOli K γc γd f g P P

theorem isSymmetricNashEquilibrium_def (K : ℕ) (γc γd : ℝ) (f g P : ℝ → ℝ) :
    IsSymmetricNashEquilibrium K γc γd f g P = (IsAdmissible K γc P ∧ ∀ P1 : ℝ → ℝ,
      AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else P) →
      dealerPayoffOli K γc γd f g P P1 ≤ dealerPayoffOli K γc γd f g P P) := by
  rfl

@[grind =]
theorem isSymmetricNashEquilibrium_iff {K : ℕ} {γc γd : ℝ} {f g P : ℝ → ℝ} :
    IsSymmetricNashEquilibrium K γc γd f g P ↔ IsAdmissible K γc P ∧ ∀ P1 : ℝ → ℝ,
      AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else P) →
      dealerPayoffOli K γc γd f g P P1 ≤ dealerPayoffOli K γc γd f g P P := by
  rw [isSymmetricNashEquilibrium_def]

end ProbabilityAndDealers

section EquilibriumODEAndAssumptions

/-- Numerator `A(n, z) = (γ_d + K γ_c) n - (z + K γ_c n - g(z + K γ_c n))` in the oligopoly
ODE (`July26.tex:969`). -/
noncomputable def odeNumA (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n z : ℝ) : ℝ :=
  γd * n - z + g (z + (K : ℝ) * γc * n)

theorem odeNumA_def (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n z : ℝ) :
    odeNumA K γc γd g n z = γd * n - z + g (z + (K : ℝ) * γc * n) := by
  rfl

@[simp, grind =]
theorem odeNumA_apply (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n z : ℝ) :
    odeNumA K γc γd g n z = γd * n - z + g (z + (K : ℝ) * γc * n) := by
  rw [odeNumA_def]

/-- Left denominator `B_-(n, z) = (F/f)(z + K γ_c n) - A(n, z)` for `n < 0`
(`July26.tex:970, 986`). -/
noncomputable def odeDenMinus (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n z : ℝ) : ℝ :=
  effCDF f (z + (K : ℝ) * γc * n) / f (z + (K : ℝ) * γc * n) - odeNumA K γc γd g n z

theorem odeDenMinus_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n z : ℝ) :
    odeDenMinus K γc γd f g n z =
      effCDF f (z + (K : ℝ) * γc * n) / f (z + (K : ℝ) * γc * n) - odeNumA K γc γd g n z := by
  rfl

/-- Right denominator `B_+(n, z) = -(\ol F/f)(z + K γ_c n) - A(n, z)` for `n > 0`
(`July26.tex:971, 986`). -/
noncomputable def odeDenPlus (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n z : ℝ) : ℝ :=
  -(effSurvival f (z + (K : ℝ) * γc * n) / f (z + (K : ℝ) * γc * n)) - odeNumA K γc γd g n z

theorem odeDenPlus_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n z : ℝ) :
    odeDenPlus K γc γd f g n z =
      -(effSurvival f (z + (K : ℝ) * γc * n) / f (z + (K : ℝ) * γc * n)) -
        odeNumA K γc γd g n z := by
  rfl

/-- Solution predicate for the oligopoly equilibrium ODE `\label{eq:lem:dealer:oli:unique:ODE}`:
`p : ℝ → ℝ` is strictly increasing on `{0}ᶜ`, continuously differentiable on `{0}ᶜ`, satisfies
the nonvanishing denominator condition and the ODE on `(-∞, 0)` and `(0, ∞)`. -/
def IsOligopolyODESol (K : ℕ) (γc γd : ℝ) (f g p : ℝ → ℝ) : Prop :=
  StrictMonoOn p ({0}ᶜ) ∧ ContDiffOn ℝ 1 p ({0}ᶜ) ∧
    (∀ n < 0, odeDenMinus K γc γd f g n (p n) ≠ 0 ∧
      deriv p n = ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
        odeDenMinus K γc γd f g n (p n)) ∧
    (∀ n > 0, odeDenPlus K γc γd f g n (p n) ≠ 0 ∧
      deriv p n = ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
        odeDenPlus K γc γd f g n (p n))

theorem isOligopolyODESol_def (K : ℕ) (γc γd : ℝ) (f g p : ℝ → ℝ) :
    IsOligopolyODESol K γc γd f g p =
      (StrictMonoOn p ({0}ᶜ) ∧ ContDiffOn ℝ 1 p ({0}ᶜ) ∧
        (∀ n < 0, odeDenMinus K γc γd f g n (p n) ≠ 0 ∧
          deriv p n = ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
            odeDenMinus K γc γd f g n (p n)) ∧
        (∀ n > 0, odeDenPlus K γc γd f g n (p n) ≠ 0 ∧
          deriv p n = ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
            odeDenPlus K γc γd f g n (p n))) := by
  rfl

@[grind =]
theorem isOligopolyODESol_iff {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} :
    IsOligopolyODESol K γc γd f g p ↔
      StrictMonoOn p ({0}ᶜ) ∧ ContDiffOn ℝ 1 p ({0}ᶜ) ∧
        (∀ n < 0, odeDenMinus K γc γd f g n (p n) ≠ 0 ∧
          deriv p n = ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
            odeDenMinus K γc γd f g n (p n)) ∧
        (∀ n > 0, odeDenPlus K γc γd f g n (p n) ≠ 0 ∧
          deriv p n = ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
            odeDenPlus K γc γd f g n (p n)) := by
  rw [isOligopolyODESol_def]

/-- Assumption `\label{ass:g}` (`Ass B.1`): `g` is `C¹` and has linear growth. -/
def AssG (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ ∃ C > 0, ∀ y : ℝ, |g y| ≤ C * (1 + |y|)

theorem assG_def (g : ℝ → ℝ) :
    AssG g = (ContDiff ℝ 1 g ∧ ∃ C > 0, ∀ y : ℝ, |g y| ≤ C * (1 + |y|)) := by
  rfl

@[grind =]
theorem assG_iff {g : ℝ → ℝ} :
    AssG g ↔ ContDiff ℝ 1 g ∧ ∃ C > 0, ∀ y : ℝ, |g y| ≤ C * (1 + |y|) := by
  rw [assG_def]

/-- Literal source formulation of Assumption `\label{ass:mon}` (`Ass B.2`, omitting the `±∞`
coercivity hypotheses; see `README.md`). -/
def AssMonLiteral (f g : ℝ → ℝ) : Prop :=
  (∀ y : ℝ, 0 < f y) ∧ Continuous f ∧ Integrable f volume ∧ (∫ y, f y = 1) ∧
    Integrable (fun y ↦ y ^ 2 * f y) volume ∧
    let yMinus := sInf {y : ℝ | effCDF f y / f y + y - g y = 0}
    let yPlus := sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0}
    (ContDiffOn ℝ 1 (fun y ↦ effCDF f y / f y + y - g y) (Set.Iio yMinus) ∧
      (∀ y < yMinus, 0 < deriv (fun u ↦ effCDF f u / f u + u - g u) y) ∧
      (∀ y ≥ yMinus, 0 ≤ effCDF f y / f y + y - g y)) ∧
    (ContDiffOn ℝ 1 (fun y ↦ -(effSurvival f y / f y) + y - g y) (Set.Ioi yPlus) ∧
      (∀ y > yPlus, 0 < deriv (fun u ↦ -(effSurvival f u / f u) + u - g u) y) ∧
      (∀ y ≤ yPlus, -(effSurvival f y / f y) + y - g y ≤ 0))

theorem assMonLiteral_def (f g : ℝ → ℝ) :
    AssMonLiteral f g =
      ((∀ y : ℝ, 0 < f y) ∧ Continuous f ∧ Integrable f volume ∧ (∫ y, f y = 1) ∧
        Integrable (fun y ↦ y ^ 2 * f y) volume ∧
        let yMinus := sInf {y : ℝ | effCDF f y / f y + y - g y = 0}
        let yPlus := sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0}
        (ContDiffOn ℝ 1 (fun y ↦ effCDF f y / f y + y - g y) (Set.Iio yMinus) ∧
          (∀ y < yMinus, 0 < deriv (fun u ↦ effCDF f u / f u + u - g u) y) ∧
          (∀ y ≥ yMinus, 0 ≤ effCDF f y / f y + y - g y)) ∧
        (ContDiffOn ℝ 1 (fun y ↦ -(effSurvival f y / f y) + y - g y) (Set.Ioi yPlus) ∧
          (∀ y > yPlus, 0 < deriv (fun u ↦ -(effSurvival f u / f u) + u - g u) y) ∧
          (∀ y ≤ yPlus, -(effSurvival f y / f y) + y - g y ≤ 0))) := by
  rfl

/-- Repaired Assumption `\label{ass:mon}` (`Ass B.2`): requires existence of roots `y_-`, `y_+`
and unboundedness `→ -∞` at `-∞`, `→ +∞` at `+∞` in addition to `AssMonLiteral` (holding
automatically under `AssType` + `AssGOli`). -/
def AssMon (f g : ℝ → ℝ) : Prop :=
  AssMonLiteral f g ∧
    {y : ℝ | effCDF f y / f y + y - g y = 0}.Nonempty ∧
    {y : ℝ | -(effSurvival f y / f y) + y - g y = 0}.Nonempty ∧
    Tendsto (fun y ↦ effCDF f y / f y + y - g y) atBot atBot ∧
    Tendsto (fun y ↦ -(effSurvival f y / f y) + y - g y) atTop atTop

theorem assMon_def (f g : ℝ → ℝ) :
    AssMon f g = (AssMonLiteral f g ∧
      {y : ℝ | effCDF f y / f y + y - g y = 0}.Nonempty ∧
      {y : ℝ | -(effSurvival f y / f y) + y - g y = 0}.Nonempty ∧
      Tendsto (fun y ↦ effCDF f y / f y + y - g y) atBot atBot ∧
      Tendsto (fun y ↦ -(effSurvival f y / f y) + y - g y) atTop atTop) := by
  rfl

/-- Assumption `\label{ass:g:oli}` (`Ass 2.15`): `g` is `C¹` and `limsup_{w → ±∞} g'(w) < 1`
(guarded explicitly against unboundedness via `∃ c < 1, ...`). -/
def AssGOli (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ ∃ c < (1 : ℝ),
    (∀ᶠ w in atTop, deriv g w ≤ c) ∧ (∀ᶠ w in atBot, deriv g w ≤ c)

theorem assGOli_def (g : ℝ → ℝ) :
    AssGOli g = (ContDiff ℝ 1 g ∧ ∃ c < (1 : ℝ),
      (∀ᶠ w in atTop, deriv g w ≤ c) ∧ (∀ᶠ w in atBot, deriv g w ≤ c)) := by
  rfl

@[grind =]
theorem assGOli_iff {g : ℝ → ℝ} :
    AssGOli g ↔ ContDiff ℝ 1 g ∧ ∃ c < (1 : ℝ),
      (∀ᶠ w in atTop, deriv g w ≤ c) ∧ (∀ᶠ w in atBot, deriv g w ≤ c) := by
  rw [assGOli_def]

/-- Guarded equivalence between `AssGOli` and the literal `limsup < 1` formulation when `deriv g`
is bounded above and cobounded near `±∞`. -/
theorem assGOli_iff_limsup {g : ℝ → ℝ}
    (hb_top : IsBoundedUnder (· ≤ ·) atTop (deriv g))
    (hcb_top : IsCoboundedUnder (· ≤ ·) atTop (deriv g))
    (hb_bot : IsBoundedUnder (· ≤ ·) atBot (deriv g))
    (hcb_bot : IsCoboundedUnder (· ≤ ·) atBot (deriv g)) :
    AssGOli g ↔ ContDiff ℝ 1 g ∧
      Filter.limsup (deriv g) atTop < 1 ∧ Filter.limsup (deriv g) atBot < 1 := by
  rw [assGOli_iff]
  refine ⟨fun ⟨hg, c, hc1, htop, hbot⟩ ↦ ⟨hg, ?_, ?_⟩, fun ⟨hg, hlt1, hlt2⟩ ↦ ⟨hg, ?_⟩⟩
  · exact (limsup_le_of_le (hf := hcb_top) htop).trans_lt hc1
  · exact (limsup_le_of_le (hf := hcb_bot) hbot).trans_lt hc1
  · obtain ⟨c1, hc1_gt, hc1_lt⟩ := exists_between hlt1
    obtain ⟨c2, hc2_gt, hc2_lt⟩ := exists_between hlt2
    refine ⟨max c1 c2, max_lt hc1_lt hc2_lt, ?_, ?_⟩
    · exact (eventually_lt_of_limsup_lt hc1_gt hb_top).mono fun _ h ↦ h.le.trans (le_max_left _ _)
    · exact (eventually_lt_of_limsup_lt hc2_gt hb_bot).mono fun _ h ↦ h.le.trans (le_max_right _ _)

/-- Literal source formulation of Assumption `\label{ass:f:oli}` (`Ass 2.18`, `July26.tex:431`),
carrying the missing minus sign on `\ol F/f` for counterexample verification in `README.md`. -/
def AssFOliLiteral (γc γd : ℝ) (f g pStar : ℝ → ℝ) : Prop :=
  let p0Minus := Filter.limUnder (𝓝[<] 0) pStar
  let p0Plus := Filter.limUnder (𝓝[>] 0) pStar
  (∀ y ≤ p0Minus, deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ γd / γc) ∧
    (∀ y ≥ p0Plus, deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ≤ γd / γc)

theorem assFOliLiteral_def (γc γd : ℝ) (f g pStar : ℝ → ℝ) :
    AssFOliLiteral γc γd f g pStar =
      (let p0Minus := Filter.limUnder (𝓝[<] 0) pStar
      let p0Plus := Filter.limUnder (𝓝[>] 0) pStar
      (∀ y ≤ p0Minus, deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ γd / γc) ∧
        (∀ y ≥ p0Plus, deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ≤ γd / γc)) := by
  rfl

/-- Repaired Assumption `\label{ass:f:oli}` (`Ass 2.18`): includes the missing minus sign on
`(-\ol F/f)'` on `[P'_*(0+), ∞)`. -/
def AssFOli (γc γd : ℝ) (f g pStar : ℝ → ℝ) : Prop :=
  let p0Minus := Filter.limUnder (𝓝[<] 0) pStar
  let p0Plus := Filter.limUnder (𝓝[>] 0) pStar
  (∀ y ≤ p0Minus, deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ γd / γc) ∧
    (∀ y ≥ p0Plus, deriv (fun u ↦ -(effSurvival f u / f u)) y - deriv g y ≤ γd / γc)

theorem assFOli_def (γc γd : ℝ) (f g pStar : ℝ → ℝ) :
    AssFOli γc γd f g pStar =
      (let p0Minus := Filter.limUnder (𝓝[<] 0) pStar
      let p0Plus := Filter.limUnder (𝓝[>] 0) pStar
      (∀ y ≤ p0Minus, deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ γd / γc) ∧
        (∀ y ≥ p0Plus, deriv (fun u ↦ -(effSurvival f u / f u)) y - deriv g y ≤ γd / γc)) := by
  rfl

/-- Appendix Assumption `\label{ass:ODE:ex}` (`Ass B.3`) for ODE existence. -/
def AssODEEx (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ (∀ y, 0 < f y) ∧
    let yMinus := sInf {y : ℝ | effCDF f y / f y + y - g y = 0}
    let yPlus := sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0}
    ∃ δ Cg Cf : ℝ, 0 < δ ∧ 0 < Cg ∧ 0 < Cf ∧
      Cg < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc) ∧
      (∀ y : ℝ, δ ≤ 1 - deriv g y ∧ 1 - deriv g y ≤ Cg) ∧
      (∀ y ≤ yMinus, δ ≤ 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ∧
        1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ Cf) ∧
      (∀ y ≥ yPlus, δ ≤ 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ∧
        1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ≤ Cf)

theorem assODEEx_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) :
    AssODEEx K γc γd f g =
      (ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ (∀ y, 0 < f y) ∧
        let yMinus := sInf {y : ℝ | effCDF f y / f y + y - g y = 0}
        let yPlus := sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0}
        ∃ δ Cg Cf : ℝ, 0 < δ ∧ 0 < Cg ∧ 0 < Cf ∧
          Cg < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc) ∧
          (∀ y : ℝ, δ ≤ 1 - deriv g y ∧ 1 - deriv g y ≤ Cg) ∧
          (∀ y ≤ yMinus, δ ≤ 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ∧
            1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ Cf) ∧
          (∀ y ≥ yPlus, δ ≤ 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ∧
            1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ≤ Cf)) := by
  rfl

/-- Literal source formulation of Appendix Assumption `\label{ass:ODE:uni}` (`Ass B.4`,
`July26.tex:941`) carrying the inverted polynomial exponent `(K - 1) / (δ±² (K + γ_d/γ_c))`. -/
def AssODEUniLiteral (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧
    ∃ nMinus nPlus δMinus δPlus : ℝ, nMinus ≤ 0 ∧ 0 ≤ nPlus ∧ 0 < δMinus ∧ 0 < δPlus ∧
      (∀ y ≤ nMinus, δMinus ≤ 1 - deriv g y) ∧
      (∀ y ≥ nPlus, δPlus ≤ 1 - deriv g y) ∧
      Tendsto (fun z : ℝ ↦ |z| ^ (((K : ℝ) - 1) / (δMinus ^ 2 * ((K : ℝ) + γd / γc))) *
        effCDF f z) atBot (𝓝 0) ∧
      Tendsto (fun z : ℝ ↦ |z| ^ (((K : ℝ) - 1) / (δPlus ^ 2 * ((K : ℝ) + γd / γc))) *
        effSurvival f z) atTop (𝓝 0)

theorem assODEUniLiteral_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) :
    AssODEUniLiteral K γc γd f g =
      (ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧
        ∃ nMinus nPlus δMinus δPlus : ℝ, nMinus ≤ 0 ∧ 0 ≤ nPlus ∧ 0 < δMinus ∧ 0 < δPlus ∧
          (∀ y ≤ nMinus, δMinus ≤ 1 - deriv g y) ∧
          (∀ y ≥ nPlus, δPlus ≤ 1 - deriv g y) ∧
          Tendsto (fun z : ℝ ↦ |z| ^ (((K : ℝ) - 1) / (δMinus ^ 2 * ((K : ℝ) + γd / γc))) *
            effCDF f z) atBot (𝓝 0) ∧
          Tendsto (fun z : ℝ ↦ |z| ^ (((K : ℝ) - 1) / (δPlus ^ 2 * ((K : ℝ) + γd / γc))) *
            effSurvival f z) atTop (𝓝 0)) := by
  rfl

/-- Appendix Assumption `\label{ass:ODE:uni}` (`Ass B.4`) for ODE uniqueness using the reciprocal
polynomial tail exponent `(K + γ_d/γ_c) / ((K - 1) δ±²)` matching the proof at
`July26.tex:1091, 1104`. -/
def AssODEUni (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧
    ∃ nMinus nPlus δMinus δPlus : ℝ, nMinus ≤ 0 ∧ 0 ≤ nPlus ∧ 0 < δMinus ∧ 0 < δPlus ∧
      (∀ y ≤ nMinus, δMinus ≤ 1 - deriv g y) ∧
      (∀ y ≥ nPlus, δPlus ≤ 1 - deriv g y) ∧
      Tendsto (fun z : ℝ ↦ |z| ^ (((K : ℝ) + γd / γc) / (((K : ℝ) - 1) * δMinus ^ 2)) *
        effCDF f z) atBot (𝓝 0) ∧
      Tendsto (fun z : ℝ ↦ |z| ^ (((K : ℝ) + γd / γc) / (((K : ℝ) - 1) * δPlus ^ 2)) *
        effSurvival f z) atTop (𝓝 0)

theorem assODEUni_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) :
    AssODEUni K γc γd f g =
      (ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧
        ∃ nMinus nPlus δMinus δPlus : ℝ, nMinus ≤ 0 ∧ 0 ≤ nPlus ∧ 0 < δMinus ∧ 0 < δPlus ∧
          (∀ y ≤ nMinus, δMinus ≤ 1 - deriv g y) ∧
          (∀ y ≥ nPlus, δPlus ≤ 1 - deriv g y) ∧
          Tendsto (fun z : ℝ ↦ |z| ^ (((K : ℝ) + γd / γc) / (((K : ℝ) - 1) * δMinus ^ 2)) *
            effCDF f z) atBot (𝓝 0) ∧
          Tendsto (fun z : ℝ ↦ |z| ^ (((K : ℝ) + γd / γc) / (((K : ℝ) - 1) * δPlus ^ 2)) *
            effSurvival f z) atTop (𝓝 0)) := by
  rfl

end EquilibriumODEAndAssumptions

end Papers.arxiv_2107_12094

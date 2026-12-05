module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Assyr Abdulle, Lia Gander, and Giacomo Rosilho de Souza, "Optimal explicit stabilized postprocessed
tau-leap method for the simulation of chemical kinetics", arXiv:2106.09339 (v1),
https://arxiv.org/abs/2106.09339. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2106_09339.AmplificationAnalysis
public import Papers.arxiv_2106_09339.ChemicalReaction

/-!
# The PSK-tau-ROCK method, stability polynomial `A_s(z)`, and test-system reduction

Formalization of Section 3 (``), the Section 5 single-stage remark
(`src/num_exp.tex`, line 40), and the Section 4 (``) stability-polynomial and
test-system polynomial reduction results (Lemma 4.2, ``) of
`arXiv:2106.09339v1`: SK-$\tau$-ROCK and PSK-$\tau$-ROCK coefficient identities, vector and scalar
stage recurrences, the single-stage reduction `skTauRockStep_one`, the low-memory three-vector loop
and stage selection of Algorithm 1, properties of the damped stability polynomial `A_s(z)` with
Lemma 4.2, and the exact polynomial reduction on the reversible isomerization system.

Shared core definitions (`skTauRockMu1`, `skTauRockNu1`, `skTauRockKappa1`, `pskAlpha`, `stabA`,
`stabB`) live in `Papers.arxiv_2106_09339.Defs`; properties of `B_s(z)` and amplification factors
live in `Papers.arxiv_2106_09339.AmplificationAnalysis`; and the Ornstein--Uhlenbeck postprocessor
analysis lives in `Papers.arxiv_2106_09339.OrnsteinUhlenbeck`. All results in this module are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_09339.skTauRockKappa1_eq_two_mul_nu1`,
  `Papers.arxiv_2106_09339.pskAlpha_nonneg`, `Papers.arxiv_2106_09339.pskAlpha_sq`,
  `Papers.arxiv_2106_09339.pskAlpha_zero_damping`: identities for the Section 3 stage-1
  weights and postprocessing parameter.
* `Papers.arxiv_2106_09339.skTauRockStages`, `Papers.arxiv_2106_09339.skTauRockStep`,
  `Papers.arxiv_2106_09339.skTauRockStep_one`, `Papers.arxiv_2106_09339.pskPostprocess`,
  `Papers.arxiv_2106_09339.skTauRockLoopState`, `Papers.arxiv_2106_09339.skTauRockMinStages`,
  `Papers.arxiv_2106_09339.skTauRockTrajectory`,
  `Papers.arxiv_2106_09339.pskTauRockTrajectory`,
  `Papers.arxiv_2106_09339.skTauRockScalarStages`,
  `Papers.arxiv_2106_09339.skTauRockScalarStep`, `Papers.arxiv_2106_09339.pskScalarPostprocess`:
  vector and scalar SK-$\tau$-ROCK steps, postprocessor, Algorithm 1 loop and stage selection,
  and conservation invariants.
* `Papers.arxiv_2106_09339.stabA_apply`, `Papers.arxiv_2106_09339.stabA_zero`,
  `Papers.arxiv_2106_09339.stabA_neg_limit`, `Papers.arxiv_2106_09339.stabA_zero_damping`,
  `Papers.arxiv_2106_09339.lemma_resultsAs`,
  `Papers.arxiv_2106_09339.abs_stabA_lt_one_of_tau_rho_le`:
  stability polynomial `A_s(z)` and Section 4 Lemma 4.2 (``).
* `Papers.arxiv_2106_09339.skTauRockStep_reversibleIsomerization`:
  exact reduction of SK-$\tau$-ROCK on the reversible isomerization system.

## Source correspondence

* SK-$\tau$-ROCK step and coefficients (Section 3, ``, ``,
  ``, ``--``, ``):
  `skTauRockKappa1_eq_two_mul_nu1`, `skTauRockStages`, `skTauRockStep`, `skTauRockScalarStages`,
  `skTauRockScalarStep`.
* Single-stage comparison remark (`src/num_exp.tex`, line 40): `skTauRockStep_one`.
* Postprocessing and Algorithm 1 (Section 3, ``, ``,
  ``, ``, ``): `pskAlpha_nonneg`,
  `pskAlpha_sq`, `pskAlpha_zero_damping`, `pskPostprocess`, `pskScalarPostprocess`,
  `skTauRockLoopState`, `skTauRockMinStages`, `le_rkcBeta_mul_sq_skTauRockMinStages`,
  `skTauRockTrajectory`, `pskTauRockTrajectory`.
* Stability polynomial `A_s(z)` and Lemma 4.2 (Section 4, ``,
  ``): `stabA_apply`, `stabA_zero`, `stabA_neg_limit`,
  `stabA_zero_damping`, `lemma_resultsAs`, `abs_stabA_lt_one_of_tau_rho_le`.
* Reversible isomerization reduction (Section 4, ``,
  ``, ``):
  `skTauRockScalarStages_reversibleIsomerization_one`,
  `skTauRockScalarStages_reversibleIsomerization_of_two_le`,
  `skTauRockScalarStep_reversibleIsomerization`, `skTauRockStages_reversibleIsomerization_one`,
  `skTauRockStages_reversibleIsomerization_of_two_le`, `skTauRockStep_reversibleIsomerization`,
  `skTauRockTrajectory_reversibleIsomerization_step`.
-/

public section

open NumericalAnalysis Polynomial Polynomial.Chebyshev

namespace Papers.arxiv_2106_09339

/-! ### Stage-1 SK-tau-ROCK coefficient identities and postprocessing parameter (Section 3) -/

/-- Exact relation `κ₁(s, ε) = 2 ν₁(s, ε)` between the stage-1 noise weights (Section 3,
``, ``). -/
theorem skTauRockKappa1_eq_two_mul_nu1 (s : ℕ) (ε : ℝ) :
    skTauRockKappa1 s ε = 2 * skTauRockNu1 s ε := by
  rw [skTauRockKappa1_def, skTauRockNu1_def]; ring

/-- Nonnegativity of the postprocessing weight `α(s, ε)` (Section 3, ``). -/
theorem pskAlpha_nonneg (s : ℕ) (ε : ℝ) : 0 ≤ pskAlpha s ε := by rw [pskAlpha_def]; positivity

/-- Squared postprocessing parameter: `α(s, ε)² = ω₁(s, ε) / (4 ω₀(s, ε))` for `s ≥ 1`, `ε ≥ 0`
(Section 3, ``). -/
theorem pskAlpha_sq {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    pskAlpha s ε ^ 2 = rkcOmegaOne s ε / (4 * rkcOmegaZero s ε) := by
  rw [pskAlpha_def, div_pow, Real.sq_sqrt (div_pos (rkcOmegaOne_pos hs hε)
    (rkcOmegaZero_pos s hε)).le]
  ring

/-- Undamped postprocessing parameter: `α(s, 0) = 1 / (2 s)` (Section 3, ``). -/
theorem pskAlpha_zero_damping (s : ℕ) : pskAlpha s 0 = 1 / (2 * (s : ℝ)) := by
  rw [pskAlpha_def, rkcOmegaOne_zero_damping, rkcOmegaZero_zero_damping, div_one]
  by_cases hs : s = 0
  · subst hs; simp
  · rw [one_div, ← inv_pow, Real.sqrt_sq (inv_nonneg.mpr (Nat.cast_nonneg s))]; ring

/-! ### Vector and scalar SK-tau-ROCK stage recurrences, postprocessor, and Algorithm 1 -/

section Scheme

variable {N M : ℕ}

/-- Recursive stage sequence `K_j` of the `s`-stage SK-τ-ROCK step applied to `net` at state `x`,
with step size `τ`, damping `ε ≥ 0`, and compensated noise vector `q`
(Section 3, ``, ``). -/
noncomputable def skTauRockStages (net : ChemicalReactionNetwork N M) (s : ℕ) (ε τ : ℝ)
    (x q : Fin N → ℝ) : ℕ → (Fin N → ℝ)
  | 0 => x
  | 1 => x + (skTauRockMu1 s ε * τ) • net.drift (x + skTauRockNu1 s ε • q) +
      skTauRockKappa1 s ε • q
  | j + 2 =>
      rkcNu s ε (j + 2) • skTauRockStages net s ε τ x q (j + 1) +
        rkcKappa s ε (j + 2) • skTauRockStages net s ε τ x q j +
        (rkcMu s ε (j + 2) * τ) • net.drift (skTauRockStages net s ε τ x q (j + 1))

section StagesAPI
variable (net : ChemicalReactionNetwork N M) (s : ℕ) (ε τ : ℝ) (x q : Fin N → ℝ)

@[simp, grind =]
theorem skTauRockStages_zero : skTauRockStages net s ε τ x q 0 = x := by rfl

@[simp, grind =]
theorem skTauRockStages_one :
    skTauRockStages net s ε τ x q 1 =
      x + (skTauRockMu1 s ε * τ) • net.drift (x + skTauRockNu1 s ε • q) +
        skTauRockKappa1 s ε • q := by rfl

@[simp, grind =]
theorem skTauRockStages_add_two (j : ℕ) :
    skTauRockStages net s ε τ x q (j + 2) =
      rkcNu s ε (j + 2) • skTauRockStages net s ε τ x q (j + 1) +
        rkcKappa s ε (j + 2) • skTauRockStages net s ε τ x q j +
        (rkcMu s ε (j + 2) * τ) • net.drift (skTauRockStages net s ε τ x q (j + 1)) := by rfl

/-- Recurrence form of `skTauRockStages` for any stage index `j ≥ 2`
(Section 3, ``). -/
theorem skTauRockStages_of_two_le {j : ℕ} (hj : 2 ≤ j) :
    skTauRockStages net s ε τ x q j =
      rkcNu s ε j • skTauRockStages net s ε τ x q (j - 1) +
        rkcKappa s ε j • skTauRockStages net s ε τ x q (j - 2) +
        (rkcMu s ε j * τ) • net.drift (skTauRockStages net s ε τ x q (j - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj; simp

/-- One step `X_{n+1} = K_s` of the `s`-stage SK-τ-ROCK time-marching scheme
(Section 3, ``, ``). -/
noncomputable def skTauRockStep : Fin N → ℝ := skTauRockStages net s ε τ x q s

theorem skTauRockStep_def : skTauRockStep net s ε τ x q = skTauRockStages net s ε τ x q s := by rfl

end StagesAPI

/-- Single-stage (`s = 1`) reduction of `skTauRockStep` (`src/num_exp.tex`, line 40):
for `ε ≥ 0`, `skTauRockStep net 1 ε τ x q = x + τ • f(x + (1 / 2) • q) + q`, which differs from
the standard explicit τ-leap method `x + τ • f(x) + q` by evaluating the drift at `x + q / 2`. -/
theorem skTauRockStep_one (net : ChemicalReactionNetwork N M) {ε : ℝ} (hε : 0 ≤ ε) (τ : ℝ)
    (x q : Fin N → ℝ) :
    skTauRockStep net 1 ε τ x q = x + τ • net.drift (x + (1 / 2 : ℝ) • q) + q := by
  have hω1 : rkcOmegaOne 1 ε = rkcOmegaZero 1 ε := rkcOmegaOne_one ε
  have hω0 : rkcOmegaZero 1 ε ≠ 0 := ne_of_gt (rkcOmegaZero_pos 1 hε)
  have hmu : skTauRockMu1 1 ε = 1 := by rw [skTauRockMu1_def, hω1, div_self hω0]
  have hnu : skTauRockNu1 1 ε = 1 / 2 := by
    rw [skTauRockNu1_def, hω1, Nat.cast_one, one_mul]
    field_simp [hω0]
  have hkap : skTauRockKappa1 1 ε = 1 := by
    rw [skTauRockKappa1_def, hω1, Nat.cast_one, one_mul, div_self hω0]
  rw [skTauRockStep_def, skTauRockStages_one, hmu, hnu, hkap, one_mul, one_smul]

/-- PSK-τ-ROCK postprocessing operator `x ↦ x + α(s, ε) • qPost`
(Section 3, ``, ``). -/
noncomputable def pskPostprocess (s : ℕ) (ε : ℝ) (x qPost : Fin N → ℝ) : Fin N → ℝ :=
  x + pskAlpha s ε • qPost

theorem pskPostprocess_def (s : ℕ) (ε : ℝ) (x qPost : Fin N → ℝ) :
    pskPostprocess s ε x qPost = x + pskAlpha s ε • qPost := by rfl

@[simp, grind =]
theorem pskPostprocess_apply (s : ℕ) (ε : ℝ) (x qPost : Fin N → ℝ) (i : Fin N) :
    pskPostprocess s ε x qPost i = x i + pskAlpha s ε * qPost i := by simp [pskPostprocess]

/-- Low-memory two-register pair `(K_k, K_{k+1})` implementing the three-vector swap loop of
Algorithm 1 (`K_{-1} ← K_0`, `K_0 ← K_1`, `K_1 ← ν_j K_0 + κ_j K_{-1} + μ_j τ f(K_0)`)
(Section 3, ``, ``). -/
noncomputable def skTauRockLoopState (net : ChemicalReactionNetwork N M) (s : ℕ) (ε τ : ℝ)
    (x q : Fin N → ℝ) : ℕ → (Fin N → ℝ) × (Fin N → ℝ)
  | 0 => (x, skTauRockStages net s ε τ x q 1)
  | k + 1 =>
      let st := skTauRockLoopState net s ε τ x q k
      (st.2, rkcNu s ε (k + 2) • st.2 + rkcKappa s ε (k + 2) • st.1 +
        (rkcMu s ε (k + 2) * τ) • net.drift st.2)

/-- Memory-swapping loop invariant: after `k` iterations it holds `(K_k, K_{k+1})`
(Section 3, ``). -/
theorem skTauRockLoopState_eq (net : ChemicalReactionNetwork N M) (s : ℕ) (ε τ : ℝ)
    (x q : Fin N → ℝ) (k : ℕ) :
    skTauRockLoopState net s ε τ x q k =
      (skTauRockStages net s ε τ x q k, skTauRockStages net s ε τ x q (k + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [skTauRockLoopState, ih, skTauRockStages_add_two]

/-- For every `s ≥ 1`, executing `s - 1` iterations of the low-memory loop returns `K_s`
(Section 3, ``). -/
theorem skTauRockLoopState_snd_sub_one (net : ChemicalReactionNetwork N M) {s : ℕ} (hs : 1 ≤ s)
    (ε τ : ℝ) (x q : Fin N → ℝ) :
    (skTauRockLoopState net s ε τ x q (s - 1)).2 = skTauRockStep net s ε τ x q := by
  rw [skTauRockLoopState_eq, Nat.sub_add_cancel hs, skTauRockStep_def]

/-- Any linear invariant orthogonal to all stoichiometric vectors and to `q` is conserved across
all SK-τ-ROCK stages when `ε ≥ 0` (Section 3, ``). -/
theorem sum_mul_skTauRockStages_eq (net : ChemicalReactionNetwork N M) (w : Fin N → ℝ)
    (hw : ∀ j : Fin M, ∑ i : Fin N, w i * net.stoich j i = 0)
    (s : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (τ : ℝ) (x q : Fin N → ℝ)
    (hq : ∑ i : Fin N, w i * q i = 0) (k : ℕ) :
    ∑ i : Fin N, w i * skTauRockStages net s ε τ x q k i = ∑ i : Fin N, w i * x i := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hsum : ∀ i : Fin N, w i * skTauRockStages net s ε τ x q 1 i =
        w i * x i + (skTauRockMu1 s ε * τ) * (w i * net.drift (x + skTauRockNu1 s ε • q) i) +
          skTauRockKappa1 s ε * (w i * q i) := fun i ↦ by
      simp only [skTauRockStages_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [net.sum_mul_drift_eq_zero w hw, hq, mul_zero, mul_zero, add_zero, add_zero]
  | more m ih0 ih1 =>
    have hsum : ∀ i : Fin N, w i * skTauRockStages net s ε τ x q (m + 2) i =
        rkcNu s ε (m + 2) * (w i * skTauRockStages net s ε τ x q (m + 1) i) +
          rkcKappa s ε (m + 2) * (w i * skTauRockStages net s ε τ x q m i) +
          (rkcMu s ε (m + 2) * τ) *
            (w i * net.drift (skTauRockStages net s ε τ x q (m + 1)) i) := fun i ↦ by
      simp only [skTauRockStages_add_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ih1, ih0, net.sum_mul_drift_eq_zero w hw, mul_zero, add_zero, ← add_mul,
      rkcNu_add_rkcKappa hε (by omega : 2 ≤ m + 2), one_mul]

/-- Any linear invariant orthogonal to all stoichiometric vectors and to `q` is conserved by
`skTauRockStep` when `ε ≥ 0` (Section 3, ``). -/
theorem sum_mul_skTauRockStep_eq (net : ChemicalReactionNetwork N M) (w : Fin N → ℝ)
    (hw : ∀ j : Fin M, ∑ i : Fin N, w i * net.stoich j i = 0)
    (s : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (τ : ℝ) (x q : Fin N → ℝ)
    (hq : ∑ i : Fin N, w i * q i = 0) :
    ∑ i : Fin N, w i * skTauRockStep net s ε τ x q i = ∑ i : Fin N, w i * x i := by
  rw [skTauRockStep_def]; exact sum_mul_skTauRockStages_eq net w hw s hε τ x q hq s

/-- Stage-count selection rule of Algorithm 1: the smallest positive integer `s ≥ 1` satisfying
`τ * ρ ≤ β(ε) * s²` (for `β(ε) > 0` and `τ * ρ ≥ 0`)
(Section 3, ``, ``). -/
noncomputable def skTauRockMinStages (τ ρ ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.sqrt (τ * ρ / rkcBeta ε)))

theorem skTauRockMinStages_def (τ ρ ε : ℝ) :
    skTauRockMinStages τ ρ ε = max 1 (Nat.ceil (Real.sqrt (τ * ρ / rkcBeta ε))) := by rfl

/-- `skTauRockMinStages` always returns at least one stage
(Section 3, ``). -/
theorem one_le_skTauRockMinStages (τ ρ ε : ℝ) : 1 ≤ skTauRockMinStages τ ρ ε := by
  rw [skTauRockMinStages_def]; exact le_max_left _ _

/-- Stability condition satisfied by `skTauRockMinStages`: `τ * ρ ≤ β(ε) * s²` whenever
`0 < β(ε)` and `0 ≤ τ * ρ` (Section 3, ``). -/
theorem le_rkcBeta_mul_sq_skTauRockMinStages {τ ρ ε : ℝ} (hβ : 0 < rkcBeta ε)
    (hnonneg : 0 ≤ τ * ρ) :
    τ * ρ ≤ rkcBeta ε * (skTauRockMinStages τ ρ ε : ℝ) ^ 2 := by
  have hle : Real.sqrt (τ * ρ / rkcBeta ε) ≤ (skTauRockMinStages τ ρ ε : ℝ) := by
    rw [skTauRockMinStages_def]
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  have hsq : τ * ρ / rkcBeta ε ≤ (skTauRockMinStages τ ρ ε : ℝ) ^ 2 := by
    rw [← Real.sq_sqrt (div_nonneg hnonneg hβ.le)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  linarith [(div_le_iff₀ hβ).mp hsq]

/-- Minimality of `skTauRockMinStages`: any positive integer `s ≥ 1` satisfying
`τ * ρ ≤ β(ε) * s²` with `0 < β(ε)` satisfies `skTauRockMinStages τ ρ ε ≤ s`
(Section 3, ``). -/
theorem skTauRockMinStages_le_of_le {τ ρ ε : ℝ} (hβ : 0 < rkcBeta ε) {s : ℕ} (hs : 1 ≤ s)
    (hle : τ * ρ ≤ rkcBeta ε * (s : ℝ) ^ 2) : skTauRockMinStages τ ρ ε ≤ s := by
  rw [skTauRockMinStages_def]
  refine max_le hs (Nat.ceil_le.mpr ?_)
  have hdiv : τ * ρ / rkcBeta ε ≤ (s : ℝ) ^ 2 := (div_le_iff₀ hβ).mpr (by linarith)
  simpa [Real.sqrt_sq (Nat.cast_nonneg s)] using Real.sqrt_le_sqrt hdiv

section Trajectory
variable (net : ChemicalReactionNetwork N M) (rho : (Fin N → ℝ) → ℝ) (ε τ : ℝ)
  (x₀ : Fin N → ℝ) (counts : ℕ → Fin M → ℕ)

/-- Fixed-step SK-τ-ROCK trajectory `X_n` generated by Algorithm 1 using spectral-radius
estimate `rho` and reaction-count realizations `counts`
(Section 3, ``, ``). -/
noncomputable def skTauRockTrajectory : ℕ → (Fin N → ℝ)
  | 0 => x₀
  | n + 1 =>
      let x := skTauRockTrajectory n
      skTauRockStep net (skTauRockMinStages τ (rho x) ε) ε τ x
        (net.compensatedNoise x τ (counts n))

@[simp, grind =]
theorem skTauRockTrajectory_zero : skTauRockTrajectory net rho ε τ x₀ counts 0 = x₀ := by rfl

@[simp, grind =]
theorem skTauRockTrajectory_succ (n : ℕ) :
    skTauRockTrajectory net rho ε τ x₀ counts (n + 1) =
      let x := skTauRockTrajectory net rho ε τ x₀ counts n
      skTauRockStep net (skTauRockMinStages τ (rho x) ε) ε τ x
        (net.compensatedNoise x τ (counts n)) := by rfl

/-- Postprocessed PSK-τ-ROCK trajectory output `X̄_n` of Algorithm 1 at step `n`, applying the
postprocessor at the final time using the stage count of the last step
(Section 3, ``, ``). -/
noncomputable def pskTauRockTrajectory (n : ℕ) : Fin N → ℝ :=
  let xN := skTauRockTrajectory net rho ε τ x₀ counts n
  let sLast :=
    match n with
    | 0 => skTauRockMinStages τ (rho x₀) ε
    | m + 1 => skTauRockMinStages τ (rho (skTauRockTrajectory net rho ε τ x₀ counts m)) ε
  pskPostprocess sLast ε xN (net.compensatedNoise xN τ (counts n))

theorem pskTauRockTrajectory_def (n : ℕ) :
    pskTauRockTrajectory net rho ε τ x₀ counts n =
      let xN := skTauRockTrajectory net rho ε τ x₀ counts n
      let sLast :=
        match n with
        | 0 => skTauRockMinStages τ (rho x₀) ε
        | m + 1 => skTauRockMinStages τ (rho (skTauRockTrajectory net rho ε τ x₀ counts m)) ε
      pskPostprocess sLast ε xN (net.compensatedNoise xN τ (counts n)) := by rfl

end Trajectory

/-- When the spectral radius estimate is constant (`rho = fun _ ↦ ρ`), every step and final
postprocessor of `pskTauRockTrajectory` uses the constant stage count `skTauRockMinStages τ ρ ε`
(Section 3, ``). -/
theorem pskTauRockTrajectory_eq_of_const_rho (net : ChemicalReactionNetwork N M) (ρ ε τ : ℝ)
    (x₀ : Fin N → ℝ) (counts : ℕ → Fin M → ℕ) (n : ℕ) :
    pskTauRockTrajectory net (fun _ ↦ ρ) ε τ x₀ counts n =
      pskPostprocess (skTauRockMinStages τ ρ ε) ε
        (skTauRockTrajectory net (fun _ ↦ ρ) ε τ x₀ counts n)
        (net.compensatedNoise (skTauRockTrajectory net (fun _ ↦ ρ) ε τ x₀ counts n) τ
          (counts n)) := by
  cases n <;> rw [pskTauRockTrajectory_def]

end Scheme

/-! ### Scalar SK-tau-ROCK specialization and bridge to one-species networks (Sections 3–4) -/

section ScalarScheme
variable (f : ℝ → ℝ) (s : ℕ) (ε τ x q : ℝ)

/-- Scalar SK-τ-ROCK stage recurrence for a real drift map `f : ℝ → ℝ`
(Section 3, ``, ``). -/
noncomputable def skTauRockScalarStages : ℕ → ℝ
  | 0 => x
  | 1 => x + skTauRockMu1 s ε * τ * f (x + skTauRockNu1 s ε * q) + skTauRockKappa1 s ε * q
  | j + 2 =>
      rkcNu s ε (j + 2) * skTauRockScalarStages (j + 1) +
        rkcKappa s ε (j + 2) * skTauRockScalarStages j +
        rkcMu s ε (j + 2) * τ * f (skTauRockScalarStages (j + 1))

@[simp, grind =]
theorem skTauRockScalarStages_zero : skTauRockScalarStages f s ε τ x q 0 = x := by rfl

@[simp, grind =]
theorem skTauRockScalarStages_one :
    skTauRockScalarStages f s ε τ x q 1 =
      x + skTauRockMu1 s ε * τ * f (x + skTauRockNu1 s ε * q) + skTauRockKappa1 s ε * q := by rfl

@[simp, grind =]
theorem skTauRockScalarStages_add_two (j : ℕ) :
    skTauRockScalarStages f s ε τ x q (j + 2) =
      rkcNu s ε (j + 2) * skTauRockScalarStages f s ε τ x q (j + 1) +
        rkcKappa s ε (j + 2) * skTauRockScalarStages f s ε τ x q j +
        rkcMu s ε (j + 2) * τ * f (skTauRockScalarStages f s ε τ x q (j + 1)) := by rfl

/-- Scalar SK-τ-ROCK one-step map `K_s`
(Section 3, ``, ``). -/
noncomputable def skTauRockScalarStep : ℝ := skTauRockScalarStages f s ε τ x q s

theorem skTauRockScalarStep_def :
    skTauRockScalarStep f s ε τ x q = skTauRockScalarStages f s ε τ x q s := by rfl

end ScalarScheme

/-- Scalar PSK-τ-ROCK postprocessor `x + α(s, ε) * qPost`
(Section 3, ``). -/
noncomputable def pskScalarPostprocess (s : ℕ) (ε x qPost : ℝ) : ℝ := x + pskAlpha s ε * qPost

theorem pskScalarPostprocess_def (s : ℕ) (ε x qPost : ℝ) :
    pskScalarPostprocess s ε x qPost = x + pskAlpha s ε * qPost := by rfl

/-- On any single-species network (`N = 1`), coordinate `0` of `skTauRockStages` coincides with
`skTauRockScalarStages` (Section 4, ``). -/
theorem skTauRockStages_one_species_coord_zero {M : ℕ} (net : ChemicalReactionNetwork 1 M)
    (s : ℕ) (ε τ : ℝ) (x q : Fin 1 → ℝ) (j : ℕ) :
    skTauRockStages net s ε τ x q j 0 =
      skTauRockScalarStages (fun y ↦ net.drift (fun _ ↦ y) 0) s ε τ (x 0) (q 0) j := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have harg : x + skTauRockNu1 s ε • q = fun _ ↦ x 0 + skTauRockNu1 s ε * q 0 := by
      ext i; rw [Fin.eq_zero i]; simp
    simp only [skTauRockStages_one, skTauRockScalarStages_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, harg]
  | more m ih0 ih1 =>
    have harg : skTauRockStages net s ε τ x q (m + 1) =
        fun _ ↦ skTauRockStages net s ε τ x q (m + 1) 0 := by ext i; rw [Fin.eq_zero i]
    simp only [skTauRockStages_add_two, skTauRockScalarStages_add_two, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [← ih0, ← ih1]; nth_rw 2 [harg]

/-- On `reversibleIsomerizationNetwork`, coordinate `0` of `skTauRockStep` equals
`skTauRockScalarStep (reversibleIsomerizationDrift c₁ c₂ XT)` (Section 4,
  ``). -/
theorem skTauRockStep_reversibleIsomerization_eq_scalar (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ)
    (x q : Fin 1 → ℝ) :
    skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ x q 0 =
      skTauRockScalarStep (reversibleIsomerizationDrift c₁ c₂ XT) s ε τ (x 0) (q 0) := by
  rw [skTauRockStep_def, skTauRockScalarStep_def, skTauRockStages_one_species_coord_zero]
  simp only [reversibleIsomerizationNetwork_drift_eq]

/-! ### Stability polynomial `A_s(z)` and Lemma 4.2 (Section 4) -/

/-- Explicit Chebyshev quotient representation of `stabA` (Section 4, ``). -/
@[simp, grind =]
theorem stabA_apply (s : ℕ) (ε z : ℝ) :
    stabA s ε z =
      (T ℝ s).eval (rkcOmegaZero s ε + rkcOmegaOne s ε * z) /
        (T ℝ s).eval (rkcOmegaZero s ε) := by
  rw [stabA_def, rkcStabilityPoly_def]

/-- Consistency at `z = 0`: `A_s(0) = 1` for `ε ≥ 0` (Section 4, ``). -/
theorem stabA_zero (s : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : stabA s ε 0 = 1 := by
  rw [stabA_def, rkcStabilityPoly_zero s hε]

/-- Left stability-endpoint value `A_s(-ℓ_s^ε) = (-1)^s` for `s ≥ 1` and `ε ≥ 0`
(Section 4, ``). -/
theorem stabA_neg_limit {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    stabA s ε (-rkcStabilityLimit s ε) = (-1 : ℝ) ^ s := by
  rw [stabA_def, rkcStabilityPoly_neg_limit hs hε]

/-- Undamped stability polynomial `A_s(z) = T_s(1 + z / s²)` at `ε = 0`
(Section 4, ``). -/
theorem stabA_zero_damping (s : ℕ) (z : ℝ) :
    stabA s 0 z = (T ℝ s).eval (1 + z / (s : ℝ) ^ 2) := by
  rw [stabA_def, rkcStabilityPoly_zero_damping]

/-- Section 4, Lemma 4.2 (``): quadratic stability-domain lower bound
`β(ε) s² ≤ ℓ_s^ε` and uniform bound `|A_s(z)| ≤ 1` on `[-ℓ_s^ε, 0]` for `ε ≥ 0`, sharpening to
`β(ε) s² < ℓ_s^ε` and strict contraction `|A_s(z)| < 1` on `(-ℓ_s^ε, 0)` when `ε > 0`. -/
theorem lemma_resultsAs {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    (rkcBeta ε * (s : ℝ) ^ 2 ≤ rkcStabilityLimit s ε ∧
        ∀ z ∈ Set.Icc (-rkcStabilityLimit s ε) 0, |stabA s ε z| ≤ 1) ∧
      (0 < ε →
        rkcBeta ε * (s : ℝ) ^ 2 < rkcStabilityLimit s ε ∧
          ∀ z ∈ Set.Ioo (-rkcStabilityLimit s ε) 0, |stabA s ε z| < 1) := by
  refine ⟨⟨rkcBeta_mul_sq_le_rkcStabilityLimit hs hε, fun z hz ↦ ?_⟩, fun hpos ↦
    ⟨rkcBeta_mul_sq_lt_rkcStabilityLimit hs hpos, fun z hz ↦ ?_⟩⟩
  · rw [stabA_def]; exact abs_rkcStabilityPoly_le_one hs hε hz
  · rw [stabA_def]; exact abs_rkcStabilityPoly_lt_one hs hpos hz

/-- Under positive damping `ε > 0` and the SK-τ-ROCK stability condition
`τ |λ| ≤ β(ε) s²` for the reversible isomerization system with `c₁ + c₂ > 0` and `τ > 0`,
Section 4 Lemma 4.2 (``) yields strict contraction `|A_s(τ λ)| < 1`. -/
theorem abs_stabA_lt_one_of_tau_rho_le {s : ℕ} (hs : 1 ≤ s) {ε τ c₁ c₂ : ℝ} (hε : 0 < ε)
    (hpos : 0 < c₁ + c₂) (htau : 0 < τ)
    (hstab : τ * |reversibleIsomerizationLambda c₁ c₂| ≤ rkcBeta ε * (s : ℝ) ^ 2) :
    |stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂)| < 1 := by
  have hlam : reversibleIsomerizationLambda c₁ c₂ = -(c₁ + c₂) :=
    reversibleIsomerizationLambda_def c₁ c₂
  have habs : |reversibleIsomerizationLambda c₁ c₂| = c₁ + c₂ := by
    rw [hlam, abs_neg, abs_of_pos hpos]
  have hlim := ((lemma_resultsAs hs hε.le).2 hε).1
  have hz_lt_zero : τ * reversibleIsomerizationLambda c₁ c₂ < 0 := by rw [hlam]; nlinarith
  have hlow : -rkcStabilityLimit s ε < τ * reversibleIsomerizationLambda c₁ c₂ := by
    rw [habs] at hstab; rw [hlam]; linarith
  exact ((lemma_resultsAs hs hε.le).2 hε).2 _ ⟨hlow, hz_lt_zero⟩

/-! ### Polynomial reduction of SK-tau-ROCK on the reversible isomerization test system -/

/-- Centered stage-1 identity on `reversibleIsomerizationDrift` (Section 4, ``):
`K̃₁ = (1 + μ₁ z) K̃₀ + (μ₁ ν₁ z + κ₁) q`, where `K̃_j = K_j + c₂ XT / λ` and `z = τ λ`. -/
theorem skTauRockScalarStages_reversibleIsomerization_one {c₁ c₂ XT : ℝ} (hsum : c₁ + c₂ ≠ 0)
    (s : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (τ x₀ q : ℝ) :
    let lam := reversibleIsomerizationLambda c₁ c₂
    let z := τ * lam
    skTauRockScalarStages (reversibleIsomerizationDrift c₁ c₂ XT) s ε τ x₀ q 1 + c₂ * XT / lam =
      (1 + rkcOmegaOne s ε / rkcOmegaZero s ε * z) * (x₀ + c₂ * XT / lam) +
        (skTauRockMu1 s ε * skTauRockNu1 s ε * z + skTauRockKappa1 s ε) * q := by
  dsimp only
  have hlam : reversibleIsomerizationLambda c₁ c₂ = -(c₁ + c₂) :=
    reversibleIsomerizationLambda_def c₁ c₂
  have hω0_ne : rkcOmegaZero s ε ≠ 0 := ne_of_gt (rkcOmegaZero_pos s hε)
  rw [skTauRockScalarStages_one, reversibleIsomerizationDrift_def, skTauRockMu1_def,
    skTauRockNu1_def, skTauRockKappa1_def, hlam]
  field_simp [hsum, hω0_ne]; ring

/-- Centered three-term recurrence (`j ≥ 2`) on `reversibleIsomerizationDrift`
(Section 4, ``):
`K̃_j = ν_j K̃_{j-1} + κ_j K̃_{j-2} + μ_j z K̃_{j-1}`. -/
theorem skTauRockScalarStages_reversibleIsomerization_of_two_le {c₁ c₂ XT : ℝ}
    (hsum : c₁ + c₂ ≠ 0) (s : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (τ x₀ q : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    let lam := reversibleIsomerizationLambda c₁ c₂
    let z := τ * lam
    let K := skTauRockScalarStages (reversibleIsomerizationDrift c₁ c₂ XT) s ε τ x₀ q
    K j + c₂ * XT / lam =
      rkcNu s ε j * (K (j - 1) + c₂ * XT / lam) + rkcKappa s ε j * (K (j - 2) + c₂ * XT / lam) +
        rkcMu s ε j * z * (K (j - 1) + c₂ * XT / lam) := by
  dsimp only; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hlam : reversibleIsomerizationLambda c₁ c₂ = -(c₁ + c₂) :=
    reversibleIsomerizationLambda_def c₁ c₂
  have hpart : rkcNu s ε (m + 2) + rkcKappa s ε (m + 2) = 1 := rkcNu_add_rkcKappa hε hj
  have hdiv : -(c₁ + c₂) * (c₂ * XT / -(c₁ + c₂)) = c₂ * XT :=
    mul_div_cancel₀ _ (neg_ne_zero.mpr hsum)
  simp only [skTauRockScalarStages_add_two, Nat.add_sub_cancel,
    show m + 2 - 1 = m + 1 by omega, reversibleIsomerizationDrift_def, hlam]
  linear_combination -(c₂ * XT / -(c₁ + c₂)) * hpart - (rkcMu s ε (m + 2) * τ) * hdiv

/-- Centered stage-1 network identity (Section 4, ``) at coordinate `0`. -/
theorem skTauRockStages_reversibleIsomerization_one {c₁ c₂ XT : ℝ} (hsum : c₁ + c₂ ≠ 0)
    (s : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (τ : ℝ) (x q : Fin 1 → ℝ) :
    let lam := reversibleIsomerizationLambda c₁ c₂
    let z := τ * lam
    skTauRockStages (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ x q 1 0 + c₂ * XT / lam =
      (1 + skTauRockMu1 s ε * z) * (x 0 + c₂ * XT / lam) +
        (skTauRockMu1 s ε * skTauRockNu1 s ε * z + skTauRockKappa1 s ε) * q 0 := by
  rw [skTauRockStages_one_species_coord_zero]; simp only [reversibleIsomerizationNetwork_drift_eq]
  rw [skTauRockScalarStages_reversibleIsomerization_one (XT := XT) hsum s hε τ (x 0) (q 0),
    skTauRockMu1_def]

/-- Centered three-term network recurrence (Section 4, ``) for `j ≥ 2`. -/
theorem skTauRockStages_reversibleIsomerization_of_two_le {c₁ c₂ XT : ℝ} (hsum : c₁ + c₂ ≠ 0)
    (s : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (τ : ℝ) (x q : Fin 1 → ℝ) {j : ℕ} (hj : 2 ≤ j) :
    let lam := reversibleIsomerizationLambda c₁ c₂
    let z := τ * lam
    let K := fun i ↦ skTauRockStages (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ x q i 0
    K j + c₂ * XT / lam =
      rkcNu s ε j * (K (j - 1) + c₂ * XT / lam) + rkcKappa s ε j * (K (j - 2) + c₂ * XT / lam) +
        rkcMu s ε j * z * (K (j - 1) + c₂ * XT / lam) := by
  dsimp only
  simp_rw [skTauRockStages_one_species_coord_zero, reversibleIsomerizationNetwork_drift_eq]
  exact skTauRockScalarStages_reversibleIsomerization_of_two_le hsum s hε τ (x 0) (q 0) hj

/-- Exact scalar polynomial reduction (Section 4, ``) on
`reversibleIsomerizationDrift`: `K̃_s = A_s(τ λ) K̃₀ + B_s(τ λ) q` for `s ≥ 1`, `ε ≥ 0`. -/
theorem skTauRockScalarStep_reversibleIsomerization {c₁ c₂ XT : ℝ} (hsum : c₁ + c₂ ≠ 0)
    {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) (τ x₀ q : ℝ) :
    let lam := reversibleIsomerizationLambda c₁ c₂
    let z := τ * lam
    skTauRockScalarStep (reversibleIsomerizationDrift c₁ c₂ XT) s ε τ x₀ q + c₂ * XT / lam =
      stabA s ε z * (x₀ + c₂ * XT / lam) + stabB s ε z * q := by
  dsimp only; set z := τ * reversibleIsomerizationLambda c₁ c₂
  set k : ℕ → ℝ := fun j ↦
    skTauRockScalarStages (reversibleIsomerizationDrift c₁ c₂ XT) s ε τ x₀ q j +
      c₂ * XT / reversibleIsomerizationLambda c₁ c₂
  set c : ℝ := (s : ℝ) * rkcOmegaOne s ε * (1 + rkcOmegaOne s ε / (2 * rkcOmegaZero s ε) * z) * q
  have hω0_ne : rkcOmegaZero s ε ≠ 0 := ne_of_gt (rkcOmegaZero_pos s hε)
  have hk0 : k 0 = x₀ + c₂ * XT / reversibleIsomerizationLambda c₁ c₂ := by simp [k]
  have hk1 : k 1 = (1 + rkcOmegaOne s ε / rkcOmegaZero s ε * z) * k 0 + c / rkcOmegaZero s ε := by
    have h1 := skTauRockScalarStages_reversibleIsomerization_one (XT := XT) hsum s hε τ x₀ q
    dsimp only at h1
    rw [show k 1 = skTauRockScalarStages (reversibleIsomerizationDrift c₁ c₂ XT) s ε τ x₀ q 1 +
      c₂ * XT / reversibleIsomerizationLambda c₁ c₂ from rfl, h1, hk0]
    congr 1; rw [skTauRockMu1_def, skTauRockNu1_def, skTauRockKappa1_def]; dsimp only [c]
    field_simp [hω0_ne]; ring
  have hrec : ∀ j, 2 ≤ j →
      k j = rkcNu s ε j * k (j - 1) + rkcKappa s ε j * k (j - 2) + rkcMu s ε j * z * k (j - 1) :=
    fun j hj ↦ skTauRockScalarStages_reversibleIsomerization_of_two_le hsum s hε τ x₀ q hj
  have hstage := rkc_linear_recurrence_eq_stage hs hε z c hk1 hrec
  rw [hk0] at hstage
  rw [skTauRockScalarStep_def, show skTauRockScalarStages (reversibleIsomerizationDrift c₁ c₂ XT)
    s ε τ x₀ q s + c₂ * XT / reversibleIsomerizationLambda c₁ c₂ = k s from rfl, hstage, stabA_def,
    stabB_def]
  congr 1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hω1_pos : 0 < rkcOmegaOne s ε := rkcOmegaOne_pos hs hε
  have hU_pos : 0 < (U ℝ (s - 1 : ℕ)).eval (rkcOmegaZero s ε) :=
    eval_U_real_pos_of_one_le (s - 1) (one_le_rkcOmegaZero s hε)
  have hT_eq : (T ℝ s).eval (rkcOmegaZero s ε) =
      rkcOmegaOne s ε * ((s : ℝ) * (U ℝ (s - 1 : ℕ)).eval (rkcOmegaZero s ε)) := by
    rw [rkcOmegaOne_eq_div_U hs ε]; field_simp [hs_pos.ne', hU_pos.ne']
  dsimp only [c]; rw [hT_eq]; field_simp [hs_pos.ne', hω1_pos.ne', hU_pos.ne']

/-- Exact network polynomial reduction (Section 4, ``) on
`reversibleIsomerizationNetwork`: `K̃_s = A_s(τ λ) K̃₀ + B_s(τ λ) q` for `s ≥ 1`, `ε ≥ 0`. -/
theorem skTauRockStep_reversibleIsomerization {c₁ c₂ XT : ℝ} (hsum : c₁ + c₂ ≠ 0)
    {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) (τ x₀ q : ℝ) :
    let lam := reversibleIsomerizationLambda c₁ c₂
    let z := τ * lam
    skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ (fun _ ↦ x₀) (fun _ ↦ q) 0 +
        c₂ * XT / lam =
      stabA s ε z * (x₀ + c₂ * XT / lam) + stabB s ε z * q := by
  rw [skTauRockStep_reversibleIsomerization_eq_scalar]
  exact skTauRockScalarStep_reversibleIsomerization hsum hs hε τ x₀ q

/-- One-step trajectory reduction on the reversible isomerization network with constant spectral
radius `|λ|` (Section 4, ``). -/
theorem skTauRockTrajectory_reversibleIsomerization_step {c₁ c₂ XT : ℝ} (hsum : c₁ + c₂ ≠ 0)
    {ε : ℝ} (hε : 0 ≤ ε) (τ : ℝ) (x₀ : Fin 1 → ℝ) (counts : ℕ → Fin 2 → ℕ) (n : ℕ) :
    let lam := reversibleIsomerizationLambda c₁ c₂
    let s := skTauRockMinStages τ |lam| ε
    let X := skTauRockTrajectory (reversibleIsomerizationNetwork c₁ c₂ XT) (fun _ ↦ |lam|)
      ε τ x₀ counts
    X (n + 1) 0 + c₂ * XT / lam =
      stabA s ε (τ * lam) * (X n 0 + c₂ * XT / lam) +
        stabB s ε (τ * lam) *
          (reversibleIsomerizationNetwork c₁ c₂ XT).compensatedNoise (X n) τ (counts n) 0 := by
  dsimp only; rw [skTauRockTrajectory_succ, skTauRockStep_reversibleIsomerization_eq_scalar]
  exact skTauRockScalarStep_reversibleIsomerization hsum (one_le_skTauRockMinStages _ _ _) hε τ _ _

end Papers.arxiv_2106_09339

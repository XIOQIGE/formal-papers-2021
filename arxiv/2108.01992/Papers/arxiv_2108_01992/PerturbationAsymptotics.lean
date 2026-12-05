module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Tanaka, Mohamed Sabri, Renato
   Portugal, "Spatial Search on Johnson Graphs by Continuous-Time Quantum Walk",
   arXiv:2108.01992, https://arxiv.org/abs/2108.01992, DOI:
   https://doi.org/10.1007/s11128-022-03417-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01992.PerturbationBranches

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Asymptotic Expansions, Optimal Coupling $\eta^\circ, \gamma^\circ$, and Section 3.2 Closed Forms

This module formalizes under standard Lean axioms the asymptotic expansions of the implicit
branches (`lambdaBranch`, `etaBranch`, `etaRealBranch`), the optimal coupling parameters
$\eta^\circ(\epsilon)$ and $\gamma^\circ(\epsilon)$, and the closed-form rational formulas for
$k \in \{3, 4, 5\}$ together with Wong's expansion at $k = 3$ from Sections 2.2 and 3.2 of Hajime
Tanaka, Mohamed Sabri, and Renato Portugal, *Spatial Search on Johnson Graphs by Continuous-Time
Quantum Walk* (`arXiv:2108.01992v1`).

## Main declarations

* `Papers.arxiv_2108_01992.isBigO_lambdaBranch`: asymptotic expansion
  $\lambda(\epsilon) = r_0(\epsilon) + \frac{\sqrt{k!}\,k}{a}\epsilon^k + O(\epsilon^{k+1})$.
* `Papers.arxiv_2108_01992.etaCirc`, `Papers.arxiv_2108_01992.etaCircReal`,
  `Papers.arxiv_2108_01992.gammaCirc`, `Papers.arxiv_2108_01992.gammaCircReal`: optimal
  parameters $\eta^\circ(\epsilon)$ and
  $\gamma^\circ(\epsilon) = \epsilon^2 / \eta^\circ(\epsilon)$.
* `Papers.arxiv_2108_01992.isBigO_etaBranch`,
  `Papers.arxiv_2108_01992.isBigO_etaBranch_of_sq_eq_one`,
  `Papers.arxiv_2108_01992.isBigO_etaRealBranch_of_sq_eq_one`: expansions around
  $\eta^\circ(\epsilon)$ showing $\eta^\pm(\epsilon) = \eta^\circ(\epsilon) + O(\epsilon^{k+1})$
  when $a^2 = 1$.
* `Papers.arxiv_2108_01992.gammaCirc_three`, `Papers.arxiv_2108_01992.gammaCircReal_three`,
  `Papers.arxiv_2108_01992.gammaCirc_four`, `Papers.arxiv_2108_01992.gammaCircReal_four`,
  `Papers.arxiv_2108_01992.gammaCirc_five`, `Papers.arxiv_2108_01992.gammaCircReal_five`:
  closed-form rational evaluations of $\gamma^\circ(\epsilon)$ for $k \in \{3, 4, 5\}$.
* `Papers.arxiv_2108_01992.isBigO_gammaCircReal_three`: Wong's asymptotic expansion
  $\gamma^\circ(\epsilon) = \frac{\epsilon^2}{3} + \frac{7\epsilon^4}{6} + O(\epsilon^6)$ at
  $k = 3$.

## Source correspondence

* ``: `Papers.arxiv_2108_01992.isBigO_lambdaBranch`.
* `` and $\eta(\epsilon)$ expansion:
  `Papers.arxiv_2108_01992.eventually_one_eq_add_etaBranch_mul_sum`,
  `Papers.arxiv_2108_01992.isBigO_inv_lambdaBranch_sub_rescaledEig`,
  `Papers.arxiv_2108_01992.isBigO_sum_projWeight_sq_div_lambdaBranch_sub_rescaledEig`,
  `Papers.arxiv_2108_01992.isBigO_etaBranch`.
* ``, ``:
  `Papers.arxiv_2108_01992.etaCirc`,
  `Papers.arxiv_2108_01992.isBigO_etaBranch_of_sq_eq_one`,
  `Papers.arxiv_2108_01992.isBigO_etaRealBranch_of_sq_eq_one`.
* Section 3.2 (closed forms $k = 3, 4, 5$ and Wong's expansion):
  `Papers.arxiv_2108_01992.gammaCircReal_three`,
  `Papers.arxiv_2108_01992.gammaCircReal_four`,
  `Papers.arxiv_2108_01992.gammaCircReal_five`,
  `Papers.arxiv_2108_01992.isBigO_gammaCircReal_three`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Matrix Asymptotics Topology

namespace Papers.arxiv_2108_01992

/-! ### Asymptotic expansions of $\lambda(\epsilon)$ and $\eta(\epsilon)$ -/

/-- Expansion $\lambda(\epsilon) = r_0(\epsilon) + \frac{\sqrt{k!}\,k}{a}\epsilon^k +
O(\epsilon^{k+1})$ as $\epsilon \to 0$. -/
theorem isBigO_lambdaBranch {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    (fun ε : ℂ ↦ lambdaBranch k a ε -
      (rescaledEig k 0 ε + (((Real.sqrt k.factorial : ℝ) : ℂ) * (k : ℂ) / a) * ε ^ k)) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by
  have hp0 := isBigO_projWeight hk (Nat.zero_le k)
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, Nat.sub_zero] at hp0
  have heta : (fun ε : ℂ ↦ etaBranch k a ε - (k : ℂ)) =O[𝓝 0] (fun ε ↦ ε) := by
    simpa using (analyticAt_etaBranch hk ha).differentiableAt.isBigO_sub
  have hp0_big : projWeight k 0 =O[𝓝 0] (fun ε : ℂ ↦ ε ^ k) := by
    have hlead : (fun ε : ℂ ↦ ((Real.sqrt k.factorial : ℝ) : ℂ) * ε ^ k) =O[𝓝 0]
        (fun ε ↦ ε ^ k) := (Asymptotics.isBigO_refl _ _).const_mul_left _
    have hpow : (fun ε : ℂ ↦ ε ^ (k + 1)) =O[𝓝 0] (fun ε ↦ ε ^ k) := by
      have h1 : (fun ε : ℂ ↦ ε) =O[𝓝 0] (fun _ ↦ (1 : ℂ)) :=
        (continuous_id.continuousAt (x := (0 : ℂ))).isBigO_one _
      simpa [pow_succ] using (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε ^ k) (𝓝 0)).mul h1
    simpa using (hp0.trans hpow).add hlead
  have hterm1 : (fun ε : ℂ ↦ (etaBranch k a ε - (k : ℂ)) * projWeight k 0 ε) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by
    simpa [pow_succ'] using heta.mul hp0_big
  have hterm2 : (fun ε : ℂ ↦ (k : ℂ) *
      (projWeight k 0 ε - ((Real.sqrt k.factorial : ℝ) : ℂ) * ε ^ k)) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := hp0.const_mul_left _
  have hsum : (fun ε : ℂ ↦ (etaBranch k a ε * projWeight k 0 ε -
      ((Real.sqrt k.factorial : ℝ) : ℂ) * (k : ℂ) * ε ^ k) / a) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by
    have hcomb := (hterm1.add hterm2).const_mul_left a⁻¹
    refine hcomb.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; ring
  refine hsum.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_xiBranch_zero hk ha, eventually_lambdaBranch_mul_xiBranch hk ha]
    with ε hξ0 hsys
  have h0 := hsys 0
  rw [hξ0, Fin.val_zero] at h0
  have hlam : lambdaBranch k a ε = rescaledEig k 0 ε + etaBranch k a ε * projWeight k 0 ε / a := by
    have hsub : (lambdaBranch k a ε - rescaledEig k 0 ε) * a =
        etaBranch k a ε * projWeight k 0 ε := by
      calc (lambdaBranch k a ε - rescaledEig k 0 ε) * a
          = lambdaBranch k a ε * a - rescaledEig k 0 ε * a := by ring
        _ = etaBranch k a ε * projWeight k 0 ε := by rw [h0]; ring
    have hdiv : lambdaBranch k a ε - rescaledEig k 0 ε =
        etaBranch k a ε * projWeight k 0 ε / a := eq_div_of_mul_eq ha hsub
    linear_combination hdiv
  change (etaBranch k a ε * projWeight k 0 ε -
      ((Real.sqrt ↑k.factorial : ℝ) : ℂ) * ↑k * ε ^ k) / a =
    lambdaBranch k a ε - (rescaledEig k 0 ε +
      ((Real.sqrt ↑k.factorial : ℝ) : ℂ) * ↑k / a * ε ^ k)
  rw [hlam]
  ring

/-- Nonvanishing of $\lambda(0) - r_\ell(0) = \ell \ne 0$ for $1 \le \ell \le k$. -/
theorem lambdaBranch_zero_sub_rescaledEig_zero {k : ℕ} (a : ℂ) (ℓ : Fin (k + 1)) :
    lambdaBranch k a 0 - rescaledEig k ℓ.1 0 = (ℓ.1 : ℂ) := by
  have hle : ℓ.1 ≤ k := Nat.le_of_lt_succ ℓ.2
  rw [lambdaBranch_zero, rescaledEig_zero, Nat.cast_sub hle]; ring

/-- Analyticity of $(\lambda(\epsilon) - r_\ell(\epsilon))^{-1}$ at $0$ for $1 \le \ell \le k$. -/
theorem analyticAt_inv_lambdaBranch_sub_rescaledEig {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0)
    {ℓ : Fin (k + 1)} (hℓ : 1 ≤ (ℓ : ℕ)) :
    AnalyticAt ℂ (fun ε ↦ (lambdaBranch k a ε - rescaledEig k ℓ.1 ε)⁻¹) 0 := by
  refine ((analyticAt_lambdaBranch hk ha).sub (analyticAt_rescaledEig k ℓ.1 0)).inv ?_
  change lambdaBranch k a 0 - rescaledEig k ℓ.1 0 ≠ 0
  rw [lambdaBranch_zero_sub_rescaledEig_zero a ℓ]
  exact Nat.cast_ne_zero.mpr (by omega)

/-- Formula $\xi_\ell(\epsilon) = \frac{\eta(\epsilon)p_\ell(\epsilon)}{\lambda(\epsilon) -
r_\ell(\epsilon)}$ near $\epsilon = 0$ for $1 \le \ell \le k$. -/
theorem eventually_xiBranch_eq_of_one_le {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0)
    {ℓ : Fin (k + 1)} (hℓ : 1 ≤ (ℓ : ℕ)) :
    ∀ᶠ ε : ℂ in 𝓝 0,
      xiBranch k a ε ℓ =
        etaBranch k a ε * projWeight k ℓ.1 ε / (lambdaBranch k a ε - rescaledEig k ℓ.1 ε) := by
  have hcont : ContinuousAt (fun ε ↦ lambdaBranch k a ε - rescaledEig k ℓ.1 ε) 0 :=
    ((analyticAt_lambdaBranch hk ha).sub (analyticAt_rescaledEig k ℓ.1 0)).continuousAt
  have hne : ∀ᶠ ε : ℂ in 𝓝 0, lambdaBranch k a ε - rescaledEig k ℓ.1 ε ≠ 0 :=
    hcont.eventually_ne (by
      rw [lambdaBranch_zero_sub_rescaledEig_zero a ℓ]
      exact Nat.cast_ne_zero.mpr (by omega))
  filter_upwards [eventually_lambdaBranch_mul_xiBranch hk ha, hne] with ε hsys hε
  refine eq_div_of_mul_eq hε ?_
  calc xiBranch k a ε ℓ * (lambdaBranch k a ε - rescaledEig k ℓ.1 ε)
      = lambdaBranch k a ε * xiBranch k a ε ℓ - rescaledEig k ℓ.1 ε * xiBranch k a ε ℓ := by ring
    _ = etaBranch k a ε * projWeight k ℓ.1 ε := by rw [hsys ℓ]; ring

/-- Normalization identity
$1 = a p_0(\epsilon) + \eta(\epsilon)\sum_{\ell=1}^k
\frac{p_\ell(\epsilon)^2}{\lambda(\epsilon) - r_\ell(\epsilon)}$ near $\epsilon = 0$. -/
theorem eventually_one_eq_add_etaBranch_mul_sum {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    ∀ᶠ ε : ℂ in 𝓝 0,
      1 = a * projWeight k 0 ε + etaBranch k a ε *
        ∑ ℓ ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun (j : Fin (k + 1)) ↦ 1 ≤ (j : ℕ)),
          projWeight k ℓ.1 ε ^ 2 / (lambdaBranch k a ε - rescaledEig k ℓ.1 ε) := by
  have hxi_all : ∀ᶠ ε : ℂ in 𝓝 0, ∀ ℓ : Fin (k + 1), 1 ≤ (ℓ : ℕ) →
      xiBranch k a ε ℓ =
        etaBranch k a ε * projWeight k ℓ.1 ε / (lambdaBranch k a ε - rescaledEig k ℓ.1 ε) :=
    eventually_all.mpr fun ℓ ↦
      by by_cases hℓ : 1 ≤ (ℓ : ℕ)
         · filter_upwards [eventually_xiBranch_eq_of_one_le hk ha hℓ] with ε hε _; exact hε
         · exact Eventually.of_forall fun _ h ↦ absurd h hℓ
  filter_upwards [eventually_sum_projWeight_mul_xiBranch_and_eigenvector hk ha,
    eventually_xiBranch_zero hk ha, hxi_all] with ε hnorm hξ0 hξℓ
  let s1 : Finset (Fin (k + 1)) :=
    (Finset.univ : Finset (Fin (k + 1))).filter (fun (j : Fin (k + 1)) ↦ 1 ≤ (j : ℕ))
  have hsplit : (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * xiBranch k a ε ℓ) =
      projWeight k 0 ε * xiBranch k a ε 0 +
        ∑ ℓ ∈ s1, projWeight k ℓ.1 ε * xiBranch k a ε ℓ := by
    have hzero : (0 : Fin (k + 1)) ∉ s1 := by simp [s1]
    have hunion : insert (0 : Fin (k + 1)) s1 = Finset.univ := by
      ext j; simp only [s1, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro _; trivial
      · intro _; by_cases hj : (j : ℕ) = 0
        · exact .inl (Fin.ext hj)
        · exact .inr (Nat.pos_of_ne_zero hj)
    rw [← hunion, Finset.sum_insert hzero, Fin.val_zero]
  rw [← hnorm.1, hsplit, hξ0, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ' : 1 ≤ (ℓ : ℕ) := (Finset.mem_filter.mp hℓ).2
    rw [hξℓ ℓ hℓ']
    ring

/-- Expansion $\frac{1}{\lambda(\epsilon) - r_\ell(\epsilon)} = \frac{1}{r_0(\epsilon) -
r_\ell(\epsilon)} - \frac{\sqrt{k!}\,k}{\ell^2 a}\epsilon^k + O(\epsilon^{k+1})$ for $1 \le \ell
\le k$. -/
theorem isBigO_inv_lambdaBranch_sub_rescaledEig {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0)
    {ℓ : Fin (k + 1)} (hℓ : 1 ≤ (ℓ : ℕ)) :
    (fun ε : ℂ ↦ (lambdaBranch k a ε - rescaledEig k ℓ.1 ε)⁻¹ -
      ((rescaledEig k 0 ε - rescaledEig k ℓ.1 ε)⁻¹ -
        (((Real.sqrt k.factorial : ℝ) : ℂ) * (k : ℂ) / ((ℓ.1 : ℂ) ^ 2 * a)) * ε ^ k)) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by
  let c : ℂ := ((Real.sqrt k.factorial : ℝ) : ℂ) * (k : ℂ) / a
  let δ : ℂ → ℂ := fun ε ↦ lambdaBranch k a ε - rescaledEig k 0 ε
  let A : ℂ → ℂ := fun ε ↦ lambdaBranch k a ε - rescaledEig k ℓ.1 ε
  let B : ℂ → ℂ := fun ε ↦ rescaledEig k 0 ε - rescaledEig k ℓ.1 ε
  have hle : ℓ.1 ≤ k := Nat.le_of_lt_succ ℓ.2
  have hℓ_ne : (ℓ.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hδ : (fun ε : ℂ ↦ δ ε - c * ε ^ k) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) := by
    simpa [δ, c, sub_sub] using isBigO_lambdaBranch hk ha
  have hAB_tend : Tendsto (fun ε : ℂ ↦ A ε * B ε) (𝓝 0) (𝓝 ((ℓ.1 : ℂ) ^ 2)) := by
    have hA : ContinuousAt A 0 :=
      ((analyticAt_lambdaBranch hk ha).sub (analyticAt_rescaledEig k ℓ.1 0)).continuousAt
    have hB : ContinuousAt B 0 :=
      ((analyticAt_rescaledEig k 0 0).sub (analyticAt_rescaledEig k ℓ.1 0)).continuousAt
    have hval : A 0 * B 0 = (ℓ.1 : ℂ) ^ 2 := by
      simp only [A, B, lambdaBranch_zero, rescaledEig_zero, Nat.sub_zero, Nat.cast_sub hle]
      ring
    exact hval ▸ (hA.mul hB).tendsto
  have hAB_diff : (fun ε : ℂ ↦ (A ε * B ε)⁻¹ - ((ℓ.1 : ℂ) ^ 2)⁻¹) =O[𝓝 0] (fun ε ↦ ε) := by
    have hAB_ana : AnalyticAt ℂ (fun ε ↦ (A ε * B ε)⁻¹) 0 := by
      refine (((analyticAt_lambdaBranch hk ha).sub (analyticAt_rescaledEig k ℓ.1 0)).mul
        ((analyticAt_rescaledEig k 0 0).sub (analyticAt_rescaledEig k ℓ.1 0))).inv ?_
      change (lambdaBranch k a 0 - rescaledEig k ℓ.1 0) *
        (rescaledEig k 0 0 - rescaledEig k ℓ.1 0) ≠ 0
      simp only [lambdaBranch_zero, rescaledEig_zero, Nat.sub_zero, Nat.cast_sub hle]
      ring_nf; exact pow_ne_zero 2 hℓ_ne
    have h0val : (A 0 * B 0)⁻¹ = ((ℓ.1 : ℂ) ^ 2)⁻¹ := by
      simp only [A, B, lambdaBranch_zero, rescaledEig_zero, Nat.sub_zero, Nat.cast_sub hle]
      ring_nf
    simpa [h0val] using hAB_ana.differentiableAt.isBigO_sub
  have hinvAB_O1 : (fun ε : ℂ ↦ (A ε * B ε)⁻¹) =O[𝓝 0] (fun _ ↦ (1 : ℂ)) :=
    (tendsto_inv₀ (pow_ne_zero 2 hℓ_ne) |>.comp hAB_tend).isBigO_one _
  have hterm1 : (fun ε : ℂ ↦ -(δ ε - c * ε ^ k) * (A ε * B ε)⁻¹) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by
    simpa using (hδ.neg_left).mul hinvAB_O1
  have hterm2 : (fun ε : ℂ ↦ -(c * ε ^ k) * ((A ε * B ε)⁻¹ - ((ℓ.1 : ℂ) ^ 2)⁻¹)) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by
    simpa [pow_succ] using
      ((Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε ^ k) (𝓝 0)).const_mul_left (-c)).mul hAB_diff
  have hcomb : (fun ε : ℂ ↦ -(δ ε / (A ε * B ε)) + c / (ℓ.1 : ℂ) ^ 2 * ε ^ k) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by
    refine (hterm1.add hterm2).congr' (Eventually.of_forall fun ε ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; ring
  have hneA : ∀ᶠ ε : ℂ in 𝓝 0, A ε ≠ 0 := by
    refine ((analyticAt_lambdaBranch hk ha).sub
      (analyticAt_rescaledEig k ℓ.1 0)).continuousAt.eventually_ne ?_
    simp [Nat.cast_sub hle, hℓ_ne]
  have hneB : ∀ᶠ ε : ℂ in 𝓝 0, B ε ≠ 0 := by
    refine ((analyticAt_rescaledEig k 0 0).sub
      (analyticAt_rescaledEig k ℓ.1 0)).continuousAt.eventually_ne ?_
    simp [Nat.cast_sub hle, hℓ_ne]
  refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hneA, hneB] with ε hA hB
  have hinv : -(δ ε / (A ε * B ε)) = (A ε)⁻¹ - (B ε)⁻¹ := by
    have hAB_eq : B ε - A ε = -δ ε := by simp only [A, B, δ]; ring
    field_simp [hA, hB]
    exact hAB_eq.symm
  change -(δ ε / (A ε * B ε)) + c / (ℓ.1 : ℂ) ^ 2 * ε ^ k =
    (A ε)⁻¹ - ((B ε)⁻¹ -
      (((Real.sqrt k.factorial : ℝ) : ℂ) * (k : ℂ) / ((ℓ.1 : ℂ) ^ 2 * a)) * ε ^ k)
  rw [hinv]
  dsimp only [c]
  ring

/-! ### Optimal coupling parameters $\eta^\circ, \gamma^\circ$ and $\eta^\pm \approx \eta^\circ$ -/

/-- Optimal coupling parameter
$\eta^\circ(\epsilon) = \left(\sum_{\ell=1}^k \frac{p_\ell(\epsilon)^2}{r_0(\epsilon) -
r_\ell(\epsilon)}\right)^{-1}$ over $\mathbb{C}$. -/
noncomputable def etaCirc (k : ℕ) (ε : ℂ) : ℂ :=
  (∑ ℓ ∈ Finset.Icc 1 k, projWeight k ℓ ε ^ 2 / (rescaledEig k 0 ε - rescaledEig k ℓ ε))⁻¹

theorem etaCirc_def (k : ℕ) (ε : ℂ) :
    etaCirc k ε =
      (∑ ℓ ∈ Finset.Icc 1 k, projWeight k ℓ ε ^ 2 / (rescaledEig k 0 ε - rescaledEig k ℓ ε))⁻¹ :=
  rfl

/-- Real optimal coupling parameter $\eta^\circ(\epsilon)$ over $\mathbb{R}$. -/
noncomputable def etaCircReal (k : ℕ) (ε : ℝ) : ℝ :=
  (∑ ℓ ∈ Finset.Icc 1 k,
    projWeightReal k ℓ ε ^ 2 / (rescaledEigReal k 0 ε - rescaledEigReal k ℓ ε))⁻¹

theorem etaCircReal_def (k : ℕ) (ε : ℝ) :
    etaCircReal k ε =
      (∑ ℓ ∈ Finset.Icc 1 k,
        projWeightReal k ℓ ε ^ 2 / (rescaledEigReal k 0 ε - rescaledEigReal k ℓ ε))⁻¹ := rfl

/-- Rescaled optimal coupling $\gamma^\circ(\epsilon) = \epsilon^2 / \eta^\circ(\epsilon)$
over $\mathbb{C}$. -/
noncomputable def gammaCirc (k : ℕ) (ε : ℂ) : ℂ :=
  ε ^ 2 * ∑ ℓ ∈ Finset.Icc 1 k, projWeight k ℓ ε ^ 2 / (rescaledEig k 0 ε - rescaledEig k ℓ ε)

theorem gammaCirc_def (k : ℕ) (ε : ℂ) :
    gammaCirc k ε =
      ε ^ 2 *
        ∑ ℓ ∈ Finset.Icc 1 k, projWeight k ℓ ε ^ 2 / (rescaledEig k 0 ε - rescaledEig k ℓ ε) :=
  rfl

/-- Real optimal search parameter $\gamma^\circ(\epsilon) = \epsilon^2 / \eta^\circ(\epsilon)$
over $\mathbb{R}$. -/
noncomputable def gammaCircReal (k : ℕ) (ε : ℝ) : ℝ :=
  ε ^ 2 *
    ∑ ℓ ∈ Finset.Icc 1 k,
      projWeightReal k ℓ ε ^ 2 / (rescaledEigReal k 0 ε - rescaledEigReal k ℓ ε)

theorem gammaCircReal_def (k : ℕ) (ε : ℝ) :
    gammaCircReal k ε =
      ε ^ 2 *
        ∑ ℓ ∈ Finset.Icc 1 k,
          projWeightReal k ℓ ε ^ 2 / (rescaledEigReal k 0 ε - rescaledEigReal k ℓ ε) := rfl

private lemma sum_Icc_etaCirc_zero {k : ℕ} (hk : 1 ≤ k) :
    (∑ ℓ ∈ Finset.Icc 1 k, projWeight k ℓ 0 ^ 2 / (rescaledEig k 0 0 - rescaledEig k ℓ 0)) =
      (k : ℂ)⁻¹ := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro ℓ hℓ hne
    have hlt : ℓ < k := lt_of_le_of_ne (Finset.mem_Icc.mp hℓ).2 hne
    simp [projWeight_zero_of_lt hlt]
  · intro hk_mem; exact absurd (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) hk_mem

@[simp]
theorem etaCirc_zero {k : ℕ} (hk : 1 ≤ k) : etaCirc k 0 = (k : ℂ) := by
  rw [etaCirc, sum_Icc_etaCirc_zero hk, inv_inv]

@[simp]
theorem etaCircReal_zero {k : ℕ} (hk : 1 ≤ k) : etaCircReal k 0 = (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [etaCircReal, Finset.sum_eq_single k]
  · simp
  · intro ℓ hℓ hne
    have hlt : ℓ < k := lt_of_le_of_ne (Finset.mem_Icc.mp hℓ).2 hne
    simp [projWeightReal_zero_of_lt hlt]
  · intro hk_mem; exact absurd (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) hk_mem

/-- For $1 \le k$, $\eta^\circ(\epsilon)$ is complex analytic at $0$. -/
theorem analyticAt_etaCirc {k : ℕ} (hk : 1 ≤ k) : AnalyticAt ℂ (etaCirc k) 0 := by
  have hsum : AnalyticAt ℂ
      (fun ε ↦ ∑ ℓ ∈ Finset.Icc 1 k,
        projWeight k ℓ ε ^ 2 / (rescaledEig k 0 ε - rescaledEig k ℓ ε)) 0 := by
    have hfin : ∀ s : Finset ℕ,
        (∀ ℓ ∈ s, AnalyticAt ℂ
          (fun ε ↦ projWeight k ℓ ε ^ 2 / (rescaledEig k 0 ε - rescaledEig k ℓ ε)) 0) →
        AnalyticAt ℂ (fun ε ↦ ∑ ℓ ∈ s,
          projWeight k ℓ ε ^ 2 / (rescaledEig k 0 ε - rescaledEig k ℓ ε)) 0 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; simpa using analyticAt_const
      | cons a t ha ih =>
        intro hs
        have hstep : (fun ε ↦ ∑ ℓ ∈ Finset.cons a t ha,
            projWeight k ℓ ε ^ 2 / (rescaledEig k 0 ε - rescaledEig k ℓ ε)) =
            fun ε ↦ projWeight k a ε ^ 2 / (rescaledEig k 0 ε - rescaledEig k a ε) +
              ∑ ℓ ∈ t, projWeight k ℓ ε ^ 2 / (rescaledEig k 0 ε - rescaledEig k ℓ ε) := by
          ext ε; exact Finset.sum_cons ha
        rw [hstep]
        exact (hs a (Finset.mem_cons_self a t)).add
          (ih fun ℓ hℓ ↦ hs ℓ (Finset.mem_cons.mpr (.inr hℓ)))
    refine hfin (Finset.Icc 1 k) fun ℓ hℓ ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hℓ
    refine ((analyticAt_projWeight_zero hk h2).pow 2).div
      ((analyticAt_rescaledEig k 0 0).sub (analyticAt_rescaledEig k ℓ 0)) ?_
    change rescaledEig k 0 0 - rescaledEig k ℓ 0 ≠ 0
    simp only [rescaledEig_zero, Nat.sub_zero, Nat.cast_sub h2]
    ring_nf; exact Nat.cast_ne_zero.mpr (by omega)
  refine hsum.inv ?_
  change (∑ ℓ ∈ Finset.Icc 1 k,
    projWeight k ℓ 0 ^ 2 / (rescaledEig k 0 0 - rescaledEig k ℓ 0)) ≠ 0
  rw [sum_Icc_etaCirc_zero hk]
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))

/-- Sum asymptotic
$\sum_{\ell=1}^k \frac{p_\ell(\epsilon)^2}{\lambda(\epsilon) - r_\ell(\epsilon)} =
\sum_{\ell=1}^k \frac{p_\ell(\epsilon)^2}{r_0(\epsilon) - r_\ell(\epsilon)} -
\frac{\sqrt{k!}}{k a}\epsilon^k + O(\epsilon^{k+1})$. -/
theorem isBigO_sum_projWeight_sq_div_lambdaBranch_sub_rescaledEig {k : ℕ} {a : ℂ}
    (hk : 1 ≤ k) (ha : a ≠ 0) :
    (fun ε : ℂ ↦
      (∑ ℓ ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun (j : Fin (k + 1)) ↦ 1 ≤ (j : ℕ)),
        projWeight k ℓ.1 ε ^ 2 / (lambdaBranch k a ε - rescaledEig k ℓ.1 ε)) -
      ((∑ ℓ ∈ Finset.Icc 1 k, projWeight k ℓ ε ^ 2 / (rescaledEig k 0 ε - rescaledEig k ℓ ε)) -
        (((Real.sqrt k.factorial : ℝ) : ℂ) / ((k : ℂ) * a)) * ε ^ k)) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by
  let s1 : Finset (Fin (k + 1)) :=
    (Finset.univ : Finset (Fin (k + 1))).filter (fun (j : Fin (k + 1)) ↦ 1 ≤ (j : ℕ))
  let invDiff : Fin (k + 1) → ℂ → ℂ := fun ℓ ε ↦
    (lambdaBranch k a ε - rescaledEig k ℓ.1 ε)⁻¹ - (rescaledEig k 0 ε - rescaledEig k ℓ.1 ε)⁻¹
  have hsum_eq (ε : ℂ) :
      (∑ ℓ ∈ s1, projWeight k ℓ.1 ε ^ 2 / (lambdaBranch k a ε - rescaledEig k ℓ.1 ε)) -
      (∑ ℓ ∈ Finset.Icc 1 k, projWeight k ℓ ε ^ 2 / (rescaledEig k 0 ε - rescaledEig k ℓ ε)) =
      ∑ ℓ ∈ s1, projWeight k ℓ.1 ε ^ 2 * invDiff ℓ ε := by
    have hbij : (∑ ℓ ∈ s1, projWeight k ℓ.1 ε ^ 2 / (rescaledEig k 0 ε - rescaledEig k ℓ.1 ε)) =
        ∑ ℓ ∈ Finset.Icc 1 k, projWeight k ℓ ε ^ 2 / (rescaledEig k 0 ε - rescaledEig k ℓ ε) := by
      refine Finset.sum_bij (fun (ℓ : Fin (k + 1)) _ ↦ ℓ.1) ?_ ?_ ?_ ?_
      · intro ℓ hℓ; exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hℓ).2, Nat.le_of_lt_succ ℓ.2⟩
      · intro ℓ₁ _ ℓ₂ _ h; exact Fin.ext h
      · intro j hj
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        exact ⟨⟨j, Nat.lt_succ_of_le hj2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩, rfl⟩
      · intro _ _; rfl
    rw [← hbij, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [invDiff, div_eq_mul_inv]; ring
  have hterm : ∀ ℓ ∈ s1,
      (fun ε : ℂ ↦ projWeight k ℓ.1 ε ^ 2 * invDiff ℓ ε +
        (if (ℓ : ℕ) = k then (((Real.sqrt k.factorial : ℝ) : ℂ) / ((k : ℂ) * a)) * ε ^ k
          else 0)) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) := by
    intro ℓ hℓ
    have hℓ1 : 1 ≤ (ℓ : ℕ) := (Finset.mem_filter.mp hℓ).2
    have hℓk : ℓ.1 ≤ k := Nat.le_of_lt_succ ℓ.2
    have hp := isBigO_projWeight hk hℓk
    have hp_big : projWeight k ℓ.1 =O[𝓝 0] (fun ε : ℂ ↦ ε ^ (k - ℓ.1)) := by
      have hlead : (fun ε : ℂ ↦
          ((Real.sqrt ((k.factorial : ℝ) / (ℓ.1.factorial : ℝ)) : ℝ) : ℂ) * ε ^ (k - ℓ.1)) =O[𝓝 0]
          (fun ε ↦ ε ^ (k - ℓ.1)) := (Asymptotics.isBigO_refl _ _).const_mul_left _
      have hpow : (fun ε : ℂ ↦ ε ^ (k - ℓ.1 + 1)) =O[𝓝 0] (fun ε ↦ ε ^ (k - ℓ.1)) := by
        have h1 : (fun ε : ℂ ↦ ε) =O[𝓝 0] (fun _ ↦ (1 : ℂ)) :=
          (continuous_id.continuousAt (x := (0 : ℂ))).isBigO_one _
        simpa [pow_succ] using (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε ^ (k - ℓ.1)) (𝓝 0)).mul h1
      simpa using (hp.trans hpow).add hlead
    have hinv_O := isBigO_inv_lambdaBranch_sub_rescaledEig hk ha hℓ1
    have hinv_lead : invDiff ℓ =O[𝓝 0] (fun ε : ℂ ↦ ε ^ k) := by
      have hlead : (fun ε : ℂ ↦
          -(((Real.sqrt k.factorial : ℝ) : ℂ) * (k : ℂ) / ((ℓ.1 : ℂ) ^ 2 * a)) * ε ^ k) =O[𝓝 0]
          (fun ε ↦ ε ^ k) := (Asymptotics.isBigO_refl _ _).const_mul_left _
      have hpow : (fun ε : ℂ ↦ ε ^ (k + 1)) =O[𝓝 0] (fun ε ↦ ε ^ k) := by
        have h1 : (fun ε : ℂ ↦ ε) =O[𝓝 0] (fun _ ↦ (1 : ℂ)) :=
          (continuous_id.continuousAt (x := (0 : ℂ))).isBigO_one _
        simpa [pow_succ] using (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε ^ k) (𝓝 0)).mul h1
      refine ((hinv_O.trans hpow).add hlead).congr' (Eventually.of_forall fun ε ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      dsimp only [invDiff]; ring
    by_cases hlast : (ℓ : ℕ) = k
    · have hp_sq : (fun ε : ℂ ↦ projWeight k ℓ.1 ε ^ 2 - 1) =O[𝓝 0] (fun ε ↦ ε) := by
        simpa [hlast] using ((analyticAt_projWeight_zero hk hℓk).pow 2).differentiableAt.isBigO_sub
      have hp_O1 : (fun ε : ℂ ↦ projWeight k ℓ.1 ε ^ 2) =O[𝓝 0] (fun _ ↦ (1 : ℂ)) := by
        have h1 : (fun ε : ℂ ↦ ε) =O[𝓝 0] (fun _ ↦ (1 : ℂ)) :=
          (continuous_id.continuousAt (x := (0 : ℂ))).isBigO_one _
        simpa using (hp_sq.trans h1).add (Asymptotics.isBigO_refl _ _)
      have hinv_last : (fun ε : ℂ ↦ invDiff ℓ ε +
          (((Real.sqrt k.factorial : ℝ) : ℂ) * (k : ℂ) / ((k : ℂ) ^ 2 * a)) * ε ^ k) =O[𝓝 0]
          (fun ε ↦ ε ^ (k + 1)) := by
        refine hinv_O.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
        dsimp only [invDiff]; rw [hlast]; ring
      have ht1 : (fun ε : ℂ ↦ projWeight k ℓ.1 ε ^ 2 *
          (invDiff ℓ ε + (((Real.sqrt k.factorial : ℝ) : ℂ) * (k : ℂ) / ((k : ℂ) ^ 2 * a)) *
            ε ^ k)) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) := by
        simpa using hp_O1.mul hinv_last
      have ht2 : (fun ε : ℂ ↦ (projWeight k ℓ.1 ε ^ 2 - 1) *
          (-(((Real.sqrt k.factorial : ℝ) : ℂ) * (k : ℂ) / ((k : ℂ) ^ 2 * a)) * ε ^ k)) =O[𝓝 0]
          (fun ε ↦ ε ^ (k + 1)) := by
        have hright : (fun ε : ℂ ↦
            -(((Real.sqrt k.factorial : ℝ) : ℂ) * (k : ℂ) / ((k : ℂ) ^ 2 * a)) * ε ^ k) =O[𝓝 0]
            (fun ε ↦ ε ^ k) := (Asymptotics.isBigO_refl _ _).const_mul_left _
        simpa [mul_comm, pow_succ] using hp_sq.mul hright
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine (ht1.add ht2).congr' (Eventually.of_forall fun ε ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      dsimp only
      simp [hlast]
      field_simp [hk_ne, ha]; ring
    · have hlt : (ℓ : ℕ) < k := Nat.lt_of_le_of_ne hℓk hlast
      have hp2 : (fun ε : ℂ ↦ projWeight k ℓ.1 ε ^ 2) =O[𝓝 0]
          (fun ε ↦ ε ^ (2 * (k - ℓ.1))) := by
        have hmul := hp_big.mul hp_big
        refine hmul.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun ε ↦ ?_)
        · dsimp only; rw [sq]
        · dsimp only; rw [← pow_add, two_mul]
      have hpow_ge : k + 1 ≤ 2 * (k - ℓ.1) + k := by omega
      have hpow : (fun ε : ℂ ↦ ε ^ (2 * (k - ℓ.1)) * ε ^ k) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) := by
        have hrem : (fun ε : ℂ ↦ ε ^ (2 * (k - ℓ.1) + k - (k + 1))) =O[𝓝 0]
            (fun _ ↦ (1 : ℂ)) :=
          (continuous_pow _).continuousAt.isBigO_one _
        have hO := (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε ^ (k + 1)) (𝓝 0)).mul hrem
        refine hO.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun ε ↦ ?_)
        · dsimp only; rw [← pow_add, ← pow_add, Nat.add_sub_of_le hpow_ge]
        · simp
      refine ((hp2.mul hinv_lead).trans hpow).congr' (Eventually.of_forall fun ε ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      dsimp only; simp [hlast]
  have hsum_O := Asymptotics.IsBigO.sum hterm
  have hlast_mem : (Fin.last k) ∈ s1 := by simp [s1, hk]
  have hif_sum (ε : ℂ) :
      (∑ ℓ ∈ s1, if (ℓ : ℕ) = k then
        (((Real.sqrt k.factorial : ℝ) : ℂ) / ((k : ℂ) * a)) * ε ^ k else 0) =
      (((Real.sqrt k.factorial : ℝ) : ℂ) / ((k : ℂ) * a)) * ε ^ k := by
    rw [Finset.sum_eq_single (Fin.last k)]
    · simp
    · intro ℓ _ hne
      have hnot : (ℓ : ℕ) ≠ k := fun h ↦ hne (Fin.ext h)
      simp [hnot]
    · intro hnot; exact absurd hlast_mem hnot
  refine hsum_O.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  rw [Finset.sum_apply, Finset.sum_add_distrib, hif_sum]
  change (∑ ℓ ∈ s1, projWeight k ℓ.1 ε ^ 2 * invDiff ℓ ε) +
      ((Real.sqrt ↑k.factorial : ℝ) : ℂ) / ((k : ℂ) * a) * ε ^ k = _
  rw [← hsum_eq ε]
  ring

/-- Expansion of $\eta(\epsilon)$ around $\eta^\circ(\epsilon)$:
$\eta(\epsilon) = \eta^\circ(\epsilon) + \sqrt{k!}\,k(a^{-1} - a)\epsilon^k + O(\epsilon^{k+1})$
as $\epsilon \to 0$. -/
theorem isBigO_etaBranch {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    (fun ε : ℂ ↦ etaBranch k a ε -
      (etaCirc k ε + ((Real.sqrt k.factorial : ℝ) : ℂ) * (k : ℂ) * (a⁻¹ - a) * ε ^ k)) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by
  let s1 : Finset (Fin (k + 1)) :=
    (Finset.univ : Finset (Fin (k + 1))).filter (fun (j : Fin (k + 1)) ↦ 1 ≤ (j : ℕ))
  let S : ℂ → ℂ := fun ε ↦
    ∑ ℓ ∈ s1, projWeight k ℓ.1 ε ^ 2 / (lambdaBranch k a ε - rescaledEig k ℓ.1 ε)
  let S0 : ℂ → ℂ := fun ε ↦
    ∑ ℓ ∈ Finset.Icc 1 k, projWeight k ℓ ε ^ 2 / (rescaledEig k 0 ε - rescaledEig k ℓ ε)
  let c₁ : ℂ := ((Real.sqrt k.factorial : ℝ) : ℂ) / ((k : ℂ) * a)
  let c₂ : ℂ := ((Real.sqrt k.factorial : ℝ) : ℂ) * (k : ℂ) / a
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ana : AnalyticAt ℂ S 0 := by
    have hfin : ∀ s : Finset (Fin (k + 1)),
        (∀ ℓ ∈ s, 1 ≤ (ℓ : ℕ)) →
        AnalyticAt ℂ (fun ε ↦ ∑ ℓ ∈ s,
          projWeight k ℓ.1 ε ^ 2 / (lambdaBranch k a ε - rescaledEig k ℓ.1 ε)) 0 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; simpa using analyticAt_const
      | cons b t hb ih =>
        intro hs
        have hstep : (fun ε ↦ ∑ ℓ ∈ Finset.cons b t hb,
            projWeight k ℓ.1 ε ^ 2 / (lambdaBranch k a ε - rescaledEig k ℓ.1 ε)) =
            fun ε ↦ projWeight k b.1 ε ^ 2 / (lambdaBranch k a ε - rescaledEig k b.1 ε) +
              ∑ ℓ ∈ t, projWeight k ℓ.1 ε ^ 2 / (lambdaBranch k a ε - rescaledEig k ℓ.1 ε) := by
          ext ε; exact Finset.sum_cons hb
        rw [hstep]
        have hb1 : 1 ≤ (b : ℕ) := hs b (Finset.mem_cons_self b t)
        have hbt : AnalyticAt ℂ
            (fun ε ↦ projWeight k b.1 ε ^ 2 / (lambdaBranch k a ε - rescaledEig k b.1 ε)) 0 := by
          refine ((analyticAt_projWeight_zero hk (Nat.le_of_lt_succ b.2)).pow 2).div
            ((analyticAt_lambdaBranch hk ha).sub (analyticAt_rescaledEig k b.1 0)) ?_
          rw [lambdaBranch_zero_sub_rescaledEig_zero a b]
          exact Nat.cast_ne_zero.mpr (by omega)
        exact hbt.add (ih fun ℓ hℓ ↦ hs ℓ (Finset.mem_cons.mpr (.inr hℓ)))
    exact hfin s1 fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2
  have hS_zero : S 0 = (k : ℂ)⁻¹ := by
    have hlast : (Fin.last k) ∈ s1 := by simp [s1, hk]
    change (∑ ℓ ∈ s1, projWeight k ℓ.1 0 ^ 2 / (lambdaBranch k a 0 - rescaledEig k ℓ.1 0)) =
      (k : ℂ)⁻¹
    rw [Finset.sum_eq_single (Fin.last k)]
    · rw [lambdaBranch_zero_sub_rescaledEig_zero a (Fin.last k), Fin.val_last,
        projWeight_self_zero, one_pow, one_div]
    · intro ℓ _ hne
      have hlt : ℓ.1 < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ℓ.2) fun h ↦ hne (Fin.ext h)
      rw [projWeight_zero_of_lt hlt, zero_pow two_ne_zero, zero_div]
    · intro hnot; exact absurd hlast hnot
  have hS_ne : ∀ᶠ ε : ℂ in 𝓝 0, S ε ≠ 0 :=
    hS_ana.continuousAt.eventually_ne (by rw [hS_zero]; exact inv_ne_zero hk_ne)
  have hS0_ana : AnalyticAt ℂ S0 0 := by
    have hS0_eq : S0 = fun ε ↦ (etaCirc k ε)⁻¹ := by ext ε; simp [etaCirc, S0]
    rw [hS0_eq]; exact (analyticAt_etaCirc hk).inv (by rw [etaCirc_zero hk]; exact hk_ne)
  have hS0_ne : ∀ᶠ ε : ℂ in 𝓝 0, S0 ε ≠ 0 :=
    hS0_ana.continuousAt.eventually_ne (by
      dsimp only [S0]; rw [sum_Icc_etaCirc_zero hk]; exact inv_ne_zero hk_ne)
  have hS_O : (fun ε : ℂ ↦ S ε - (S0 ε - c₁ * ε ^ k)) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) :=
    isBigO_sum_projWeight_sq_div_lambdaBranch_sub_rescaledEig hk ha
  have hpow1 : (fun ε : ℂ ↦ ε ^ (k + 1)) =O[𝓝 0] (fun ε ↦ ε ^ k) := by
    have h1 : (fun ε : ℂ ↦ ε) =O[𝓝 0] (fun _ ↦ (1 : ℂ)) :=
      (continuous_id.continuousAt (x := (0 : ℂ))).isBigO_one _
    simpa [pow_succ] using (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε ^ k) (𝓝 0)).mul h1
  have hS_diff : (fun ε : ℂ ↦ (S ε)⁻¹ - (etaCirc k ε + c₂ * ε ^ k)) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by
    have hprod_ana : AnalyticAt ℂ (fun ε ↦ (S ε * S0 ε)⁻¹) 0 := by
      refine (hS_ana.mul hS0_ana).inv ?_
      change S 0 * S0 0 ≠ 0
      rw [hS_zero]; dsimp only [S0]; rw [sum_Icc_etaCirc_zero hk]
      exact mul_ne_zero (inv_ne_zero hk_ne) (inv_ne_zero hk_ne)
    have hprod_diff : (fun ε : ℂ ↦ (S ε * S0 ε)⁻¹ - (k : ℂ) ^ 2) =O[𝓝 0] (fun ε ↦ ε) := by
      have hval : (S 0 * S0 0)⁻¹ = (k : ℂ) ^ 2 := by
        rw [hS_zero]; dsimp only [S0]; rw [sum_Icc_etaCirc_zero hk, ← mul_inv, inv_inv, sq]
      simpa [hval] using hprod_ana.differentiableAt.isBigO_sub
    have hprod_O1 : (fun ε : ℂ ↦ (S ε * S0 ε)⁻¹) =O[𝓝 0] (fun _ ↦ (1 : ℂ)) :=
      hprod_ana.continuousAt.isBigO_one _
    have ht1 : (fun ε : ℂ ↦ -(S ε - (S0 ε - c₁ * ε ^ k)) * (S ε * S0 ε)⁻¹) =O[𝓝 0]
        (fun ε ↦ ε ^ (k + 1)) := by
      simpa using (hS_O.neg_left).mul hprod_O1
    have ht2 : (fun ε : ℂ ↦ (c₁ * ε ^ k) * ((S ε * S0 ε)⁻¹ - (k : ℂ) ^ 2)) =O[𝓝 0]
        (fun ε ↦ ε ^ (k + 1)) := by
      have hleft : (fun ε : ℂ ↦ c₁ * ε ^ k) =O[𝓝 0] (fun ε ↦ ε ^ k) :=
        (Asymptotics.isBigO_refl _ _).const_mul_left _
      simpa [pow_succ] using hleft.mul hprod_diff
    have hcomb := ht1.add ht2
    refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hS_ne, hS0_ne] with ε hSε hS0ε
    have hc2 : c₂ = c₁ * (k : ℂ) ^ 2 := by dsimp only [c₁, c₂]; field_simp [hk_ne, ha]
    have heta_eq : etaCirc k ε = (S0 ε)⁻¹ := rfl
    rw [heta_eq, hc2]
    change -(S ε - (S0 ε - c₁ * ε ^ k)) * (S ε * S0 ε)⁻¹ +
        c₁ * ε ^ k * ((S ε * S0 ε)⁻¹ - (k : ℂ) ^ 2) =
      (S ε)⁻¹ - ((S0 ε)⁻¹ + c₁ * (k : ℂ) ^ 2 * ε ^ k)
    field_simp [hSε, hS0ε]
    ring
  have hp0 := isBigO_projWeight hk (Nat.zero_le k)
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, Nat.sub_zero] at hp0
  have hp0_pow : projWeight k 0 =O[𝓝 0] (fun ε : ℂ ↦ ε ^ k) := by
    have hlead : (fun ε : ℂ ↦ ((Real.sqrt k.factorial : ℝ) : ℂ) * ε ^ k) =O[𝓝 0]
        (fun ε ↦ ε ^ k) := (Asymptotics.isBigO_refl _ _).const_mul_left _
    simpa using (hp0.trans hpow1).add hlead
  have h1ap0_O1 : (fun ε : ℂ ↦ 1 - a * projWeight k 0 ε) =O[𝓝 0] (fun _ ↦ (1 : ℂ)) := by
    have hc : ContinuousAt (fun ε : ℂ ↦ 1 - a * projWeight k 0 ε) 0 :=
      (analyticAt_const.sub (analyticAt_const.mul (analyticAt_projWeight_zero hk
        (Nat.zero_le k)))).continuousAt
    exact hc.isBigO_one _
  have hmain1 : (fun ε : ℂ ↦ ((S ε)⁻¹ - (etaCirc k ε + c₂ * ε ^ k)) *
      (1 - a * projWeight k 0 ε)) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) := by
    simpa using hS_diff.mul h1ap0_O1
  have hmain2 : (fun ε : ℂ ↦ (etaCirc k ε - (k : ℂ)) * (-a * projWeight k 0 ε)) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by
    have hec : (fun ε : ℂ ↦ etaCirc k ε - (k : ℂ)) =O[𝓝 0] (fun ε ↦ ε) := by
      simpa [etaCirc_zero hk] using (analyticAt_etaCirc hk).differentiableAt.isBigO_sub
    simpa [pow_succ'] using hec.mul (hp0_pow.const_mul_left (-a))
  have hmain3 : (fun ε : ℂ ↦ c₂ * ε ^ k * (-a * projWeight k 0 ε)) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := by
    have h1 : (fun ε : ℂ ↦ c₂ * ε ^ k) =O[𝓝 0] (fun ε ↦ ε ^ k) :=
      (Asymptotics.isBigO_refl _ _).const_mul_left _
    have hpow2 : (fun ε : ℂ ↦ ε ^ (2 * k)) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) := by
      have hk1 : k + 1 ≤ 2 * k := by omega
      have hrem : (fun ε : ℂ ↦ ε ^ (2 * k - (k + 1))) =O[𝓝 0] (fun _ ↦ (1 : ℂ)) :=
        (continuous_pow _).continuousAt.isBigO_one _
      have hO := (Asymptotics.isBigO_refl (fun ε : ℂ ↦ ε ^ (k + 1)) (𝓝 0)).mul hrem
      refine hO.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun ε ↦ ?_)
      · dsimp only; rw [← pow_add, Nat.add_sub_of_le hk1]
      · simp
    exact (h1.mul (hp0_pow.const_mul_left (-a))).trans (by simpa [two_mul, pow_add] using hpow2)
  have hmain4 : (fun ε : ℂ ↦ (-a * (k : ℂ)) *
      (projWeight k 0 ε - ((Real.sqrt k.factorial : ℝ) : ℂ) * ε ^ k)) =O[𝓝 0]
      (fun ε ↦ ε ^ (k + 1)) := hp0.const_mul_left _
  have htot := ((hmain1.add hmain2).add hmain3).add hmain4
  refine htot.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_one_eq_add_etaBranch_mul_sum hk ha, hS_ne] with ε h1eq hSε
  have hS_eq : etaBranch k a ε * S ε = 1 - a * projWeight k 0 ε := by
    have h1eq' : 1 = a * projWeight k 0 ε + etaBranch k a ε * S ε := h1eq
    rw [h1eq']; ring
  have heta_eq : etaBranch k a ε = (S ε)⁻¹ * (1 - a * projWeight k 0 ε) := by
    rw [← hS_eq, mul_comm (S ε)⁻¹, mul_assoc, mul_inv_cancel₀ hSε, mul_one]
  dsimp only [c₂]
  rw [heta_eq]
  calc ((S ε)⁻¹ - (etaCirc k ε + ((Real.sqrt ↑k.factorial : ℝ) : ℂ) * ↑k / a * ε ^ k)) *
        (1 - a * projWeight k 0 ε) +
      (etaCirc k ε - ↑k) * (-a * projWeight k 0 ε) +
      ((Real.sqrt ↑k.factorial : ℝ) : ℂ) * ↑k / a * ε ^ k * (-a * projWeight k 0 ε) +
      -a * ↑k * (projWeight k 0 ε - ((Real.sqrt ↑k.factorial : ℝ) : ℂ) * ε ^ k)
      = (S ε)⁻¹ * (1 - a * projWeight k 0 ε) -
          (etaCirc k ε + ((Real.sqrt ↑k.factorial : ℝ) : ℂ) * ↑k / a * ε ^ k -
            a * ((Real.sqrt ↑k.factorial : ℝ) : ℂ) * ↑k * ε ^ k) := by
        field_simp [ha]; ring
    _ = (S ε)⁻¹ * (1 - a * projWeight k 0 ε) -
          (etaCirc k ε + ((Real.sqrt ↑k.factorial : ℝ) : ℂ) * ↑k * (a⁻¹ - a) * ε ^ k) := by
        rw [div_eq_mul_inv]; ring

/-- When $a^2 = 1$ (i.e. $a = \pm 1$), $\eta^\pm(\epsilon) = \eta^\circ(\epsilon) +
O(\epsilon^{k+1})$ as $\epsilon \to 0$. -/
theorem isBigO_etaBranch_of_sq_eq_one {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ^ 2 = 1) :
    (fun ε : ℂ ↦ etaBranch k a ε - etaCirc k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hinv : a⁻¹ - a = 0 := by field_simp [ha0]; rw [ha]; ring
  simpa [hinv] using isBigO_etaBranch hk ha0

/-- Real counterpart of $\eta^\circ(1/a - a)$-term vanishing when $a \in \{\pm 1\}$. -/
theorem isBigO_etaRealBranch_of_sq_eq_one {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : a ^ 2 = 1) :
    (fun ε : ℝ ↦ etaRealBranch k a ε - etaCircReal k ε) =O[𝓝 0] (fun ε ↦ ε ^ (k + 1)) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hac : (a : ℂ) ^ 2 = 1 := by exact_mod_cast ha
  have hofR : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have h := Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))
    simpa only [Complex.ofReal_zero] using h.tendsto
  have hO := (isBigO_etaBranch_of_sq_eq_one hk hac).comp_tendsto hofR
  have hO' : (fun ε : ℝ ↦ ((etaBranch k (a : ℂ) (ε : ℂ) - etaCirc k (ε : ℂ) : ℂ))) =O[𝓝 0]
      (fun ε : ℝ ↦ ((ε : ℂ) ^ (k + 1))) := hO
  have hdisk : ∀ᶠ ε : ℝ in 𝓝 0, ε ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹ := by
    have hk' : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * k - 1 by omega)
    have hcont : Continuous (fun ε : ℝ ↦ ε ^ 2) := by fun_prop
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using inv_pos.mpr hk'))
  rw [Asymptotics.isBigO_iff] at hO' ⊢
  obtain ⟨C, hC⟩ := hO'
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ofReal_etaRealBranch hk ha0, hdisk] with ε hε h_eta hε_disk
  have hcirc : ((etaCircReal k ε : ℝ) : ℂ) = etaCirc k (ε : ℂ) := by
    rw [etaCircReal, etaCirc, Complex.ofReal_inv, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓk : ℓ ≤ k := (Finset.mem_Icc.mp hℓ).2
    rw [Complex.ofReal_div, Complex.ofReal_pow, ofReal_projWeightReal hk hℓk hε_disk,
      Complex.ofReal_sub, ofReal_rescaledEigReal, ofReal_rescaledEigReal]
  have hLHS : ‖etaRealBranch k a ε - etaCircReal k ε‖ =
      ‖etaBranch k (a : ℂ) (ε : ℂ) - etaCirc k (ε : ℂ)‖ := by
    rw [← h_eta, ← hcirc, ← Complex.ofReal_sub, Complex.norm_real]
  have hRHS : ‖ε ^ (k + 1)‖ = ‖(ε : ℂ) ^ (k + 1)‖ := by
    rw [← Complex.ofReal_pow, Complex.norm_real]
  rw [hLHS, hRHS]
  exact hε

/-! ### Closed forms for $\gamma^\circ$ when $k \in \{3, 4, 5\}$ and Wong's expansion -/

private lemma gammaCirc_eq_rational_sum {k : ℕ} (hk : 1 ≤ k) {ε : ℂ}
    (hε : ‖ε‖ ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) :
    gammaCirc k ε =
      ε ^ 2 * ∑ ℓ ∈ Finset.Icc 1 k,
        (ε ^ (2 * (k - ℓ)) *
          ((k.factorial : ℂ) * (1 - ((2 * (ℓ : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2)) /
          ((ℓ.factorial : ℂ) *
            ∏ j ∈ Finset.Icc ℓ k, (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2))) /
          ((ℓ : ℂ) * (1 - (((ℓ : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2)) := by
  rw [gammaCirc]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓk : ℓ ≤ k := (Finset.mem_Icc.mp hℓ).2
  rw [projWeight_sq hk hℓk hε, rescaledEig_zero_sub hℓk]

private lemma prod_Icc_1_3 (x : ℂ) :
    (∏ j ∈ Finset.Icc (1 : ℕ) 3, (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * x)) =
      (1 - x) * (1 - 2 * x) := by
  rw [show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num

private lemma prod_Icc_2_3 (x : ℂ) :
    (∏ j ∈ Finset.Icc (2 : ℕ) 3, (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * x)) =
      (1 - x) * (1 - 2 * x) := by
  rw [show Finset.Icc (2 : ℕ) 3 = {2, 3} by decide,
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num

private lemma prod_Icc_3_3 (x : ℂ) :
    (∏ j ∈ Finset.Icc (3 : ℕ) 3, (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * x)) = 1 - 2 * x := by
  rw [Finset.Icc_self, Finset.prod_singleton]; norm_num

private lemma prod_Icc_1_4 (x : ℂ) :
    (∏ j ∈ Finset.Icc (1 : ℕ) 4, (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * x)) =
      (1 - x) * (1 - 2 * x) * (1 - 3 * x) := by
  rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num; ring

private lemma prod_Icc_2_4 (x : ℂ) :
    (∏ j ∈ Finset.Icc (2 : ℕ) 4, (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * x)) =
      (1 - x) * (1 - 2 * x) * (1 - 3 * x) := by
  rw [show Finset.Icc (2 : ℕ) 4 = {2, 3, 4} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num; ring

private lemma prod_Icc_3_4 (x : ℂ) :
    (∏ j ∈ Finset.Icc (3 : ℕ) 4, (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * x)) =
      (1 - 2 * x) * (1 - 3 * x) := by
  rw [show Finset.Icc (3 : ℕ) 4 = {3, 4} by decide,
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num

private lemma prod_Icc_4_4 (x : ℂ) :
    (∏ j ∈ Finset.Icc (4 : ℕ) 4, (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * x)) = 1 - 3 * x := by
  rw [Finset.Icc_self, Finset.prod_singleton]; norm_num

private lemma prod_Icc_1_5 (x : ℂ) :
    (∏ j ∈ Finset.Icc (1 : ℕ) 5, (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * x)) =
      (1 - x) * (1 - 2 * x) * (1 - 3 * x) * (1 - 4 * x) := by
  rw [show Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num; ring

private lemma prod_Icc_2_5 (x : ℂ) :
    (∏ j ∈ Finset.Icc (2 : ℕ) 5, (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * x)) =
      (1 - x) * (1 - 2 * x) * (1 - 3 * x) * (1 - 4 * x) := by
  rw [show Finset.Icc (2 : ℕ) 5 = {2, 3, 4, 5} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num; ring

private lemma prod_Icc_3_5 (x : ℂ) :
    (∏ j ∈ Finset.Icc (3 : ℕ) 5, (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * x)) =
      (1 - 2 * x) * (1 - 3 * x) * (1 - 4 * x) := by
  rw [show Finset.Icc (3 : ℕ) 5 = {3, 4, 5} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num; ring

private lemma prod_Icc_4_5 (x : ℂ) :
    (∏ j ∈ Finset.Icc (4 : ℕ) 5, (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * x)) =
      (1 - 3 * x) * (1 - 4 * x) := by
  rw [show Finset.Icc (4 : ℕ) 5 = {4, 5} by decide,
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num

private lemma prod_Icc_5_5 (x : ℂ) :
    (∏ j ∈ Finset.Icc (5 : ℕ) 5, (1 - (((j : ℤ) - 1 : ℤ) : ℂ) * x)) = 1 - 4 * x := by
  rw [Finset.Icc_self, Finset.prod_singleton]; norm_num

private lemma one_sub_nat_mul_sq_ne_zero {k j : ℕ} (hk : 1 ≤ k) (hj : j ∈ Finset.Icc 1 k) {ε : ℂ}
    (hε : ‖ε‖ ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) :
    1 - (((j : ℤ) - 1 : ℤ) : ℂ) * ε ^ 2 ≠ 0 :=
  Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr
    (.inl (projWeight_den_re_pos hk hj hε)))

/-- Closed-form expression for $\gamma^\circ(\epsilon)$ at $k = 3$ over $\mathbb{C}$ on the disk
$\|\epsilon\|^2 < 1 / 5$. -/
theorem gammaCirc_three {ε : ℂ} (hε : ‖ε‖ ^ 2 < (5 : ℝ)⁻¹) :
    gammaCirc 3 ε =
      ε ^ 2 * (1 - 3 * ε ^ 2) *
        (2 + ε ^ 2 + 16 * ε ^ 4 - 52 * ε ^ 6 + 24 * ε ^ 8) /
        (6 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2) := by
  have hε' : ‖ε‖ ^ 2 < ((2 * 3 - 1 : ℕ) : ℝ)⁻¹ := by norm_num at hε ⊢; exact hε
  rw [gammaCirc_eq_rational_sum (by omega) hε']
  have h1 : 1 - ε ^ 2 ≠ 0 := by
    have h := one_sub_nat_mul_sq_ne_zero (k := 3) (j := 2) (by omega) (by decide) hε'
    norm_num at h; exact h
  have h2 : 1 - 2 * ε ^ 2 ≠ 0 := by
    have h := one_sub_nat_mul_sq_ne_zero (k := 3) (j := 3) (by omega) (by decide) hε'
    norm_num at h; exact h
  rw [show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [prod_Icc_1_3, prod_Icc_2_3, prod_Icc_3_3]
  norm_num
  field_simp [h1, h2]
  ring

/-- Closed-form expression for $\gamma^\circ(\epsilon)$ at $k = 3$ over $\mathbb{R}$ when
$\epsilon^2 < 1 / 5$. -/
theorem gammaCircReal_three {ε : ℝ} (hε : ε ^ 2 < (5 : ℝ)⁻¹) :
    gammaCircReal 3 ε =
      ε ^ 2 * (1 - 3 * ε ^ 2) *
        (2 + ε ^ 2 + 16 * ε ^ 4 - 52 * ε ^ 6 + 24 * ε ^ 8) /
        (6 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2) := by
  have hεc : ‖(ε : ℂ)‖ ^ 2 < (5 : ℝ)⁻¹ := by simpa [Complex.norm_real, sq_abs] using hε
  have hε' : ε ^ 2 < ((2 * 3 - 1 : ℕ) : ℝ)⁻¹ := by norm_num at hε ⊢; exact hε
  refine Complex.ofReal_inj.mp ?_
  have hlhs : ((gammaCircReal 3 ε : ℝ) : ℂ) = gammaCirc 3 (ε : ℂ) := by
    rw [gammaCircReal, gammaCirc, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓk : ℓ ≤ 3 := (Finset.mem_Icc.mp hℓ).2
    rw [Complex.ofReal_div, Complex.ofReal_pow, ofReal_projWeightReal (by omega) hℓk hε',
      Complex.ofReal_sub, ofReal_rescaledEigReal, ofReal_rescaledEigReal]
  rw [hlhs, gammaCirc_three hεc]
  push_cast; rfl

/-- Closed-form expression for $\gamma^\circ(\epsilon)$ at $k = 4$ over $\mathbb{C}$ on the disk
$\|\epsilon\|^2 < 1 / 7$. -/
theorem gammaCirc_four {ε : ℂ} (hε : ‖ε‖ ^ 2 < (7 : ℝ)⁻¹) :
    gammaCirc 4 ε =
      ε ^ 2 * (1 - 4 * ε ^ 2) *
        (3 - 11 * ε ^ 2 + 33 * ε ^ 4 + 47 * ε ^ 6 - 660 * ε ^ 8 +
          1116 * ε ^ 10 - 432 * ε ^ 12) /
        (12 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) ^ 2) := by
  have hε' : ‖ε‖ ^ 2 < ((2 * 4 - 1 : ℕ) : ℝ)⁻¹ := by norm_num at hε ⊢; exact hε
  rw [gammaCirc_eq_rational_sum (by omega) hε']
  have h1 : 1 - ε ^ 2 ≠ 0 := by
    have h := one_sub_nat_mul_sq_ne_zero (k := 4) (j := 2) (by omega) (by decide) hε'
    norm_num at h; exact h
  have h2 : 1 - 2 * ε ^ 2 ≠ 0 := by
    have h := one_sub_nat_mul_sq_ne_zero (k := 4) (j := 3) (by omega) (by decide) hε'
    norm_num at h; exact h
  have h3 : 1 - 3 * ε ^ 2 ≠ 0 := by
    have h := one_sub_nat_mul_sq_ne_zero (k := 4) (j := 4) (by omega) (by decide) hε'
    norm_num at h; exact h
  have hden : 12 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1)) (pow_ne_zero 2 h2))
      (pow_ne_zero 2 h3)
  rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [prod_Icc_1_4, prod_Icc_2_4, prod_Icc_3_4, prod_Icc_4_4]
  norm_num
  refine eq_div_of_mul_eq hden ?_
  have ht1 : (ε ^ 6 * (24 * (1 - ε ^ 2)) / ((1 - ε ^ 2) * (1 - 2 * ε ^ 2) * (1 - 3 * ε ^ 2))) *
      (12 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) ^ 2) =
      288 * ε ^ 6 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) * (1 - 3 * ε ^ 2) := by
    have ha : (1 - ε ^ 2) * (1 - 2 * ε ^ 2) * (1 - 3 * ε ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h1 h2) h3
    rw [div_mul_eq_mul_div, div_eq_iff ha]
    ring
  have ht2 : (ε ^ 4 * (24 * (1 - 3 * ε ^ 2)) / (2 * ((1 - ε ^ 2) * (1 - 2 * ε ^ 2) *
      (1 - 3 * ε ^ 2))) / (2 * (1 - ε ^ 2))) *
      (12 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) ^ 2) =
      72 * ε ^ 4 * (1 - 2 * ε ^ 2) * (1 - 3 * ε ^ 2) ^ 2 := by
    have ha : 2 * ((1 - ε ^ 2) * (1 - 2 * ε ^ 2) * (1 - 3 * ε ^ 2)) * (2 * (1 - ε ^ 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero h1 h2) h3))
        (mul_ne_zero (by norm_num) h1)
    rw [div_div, div_mul_eq_mul_div, div_eq_iff ha]
    ring
  have ht3 : (ε ^ 2 * (24 * (1 - 5 * ε ^ 2)) / (6 * ((1 - 2 * ε ^ 2) * (1 - 3 * ε ^ 2))) /
      (3 * (1 - 2 * ε ^ 2))) *
      (12 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) ^ 2) =
      16 * ε ^ 2 * (1 - 5 * ε ^ 2) * (1 - ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) := by
    have ha : 6 * ((1 - 2 * ε ^ 2) * (1 - 3 * ε ^ 2)) * (3 * (1 - 2 * ε ^ 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero h2 h3)) (mul_ne_zero (by norm_num) h2)
    rw [div_div, div_mul_eq_mul_div, div_eq_iff ha]
    ring
  have ht4 : (24 * (1 - 7 * ε ^ 2) / (24 * (1 - 3 * ε ^ 2)) / (4 * (1 - 3 * ε ^ 2))) *
      (12 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) ^ 2) =
      3 * (1 - 7 * ε ^ 2) * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 := by
    have ha : 24 * (1 - 3 * ε ^ 2) * (4 * (1 - 3 * ε ^ 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) h3) (mul_ne_zero (by norm_num) h3)
    rw [div_div, div_mul_eq_mul_div, div_eq_iff ha]
    ring
  rw [mul_assoc, add_mul, add_mul, add_mul, ht1, ht2, ht3, ht4]
  ring

/-- Closed-form expression for $\gamma^\circ(\epsilon)$ at $k = 4$ over $\mathbb{R}$ when
$\epsilon^2 < 1 / 7$. -/
theorem gammaCircReal_four {ε : ℝ} (hε : ε ^ 2 < (7 : ℝ)⁻¹) :
    gammaCircReal 4 ε =
      ε ^ 2 * (1 - 4 * ε ^ 2) *
        (3 - 11 * ε ^ 2 + 33 * ε ^ 4 + 47 * ε ^ 6 - 660 * ε ^ 8 +
          1116 * ε ^ 10 - 432 * ε ^ 12) /
        (12 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) ^ 2) := by
  have hεc : ‖(ε : ℂ)‖ ^ 2 < (7 : ℝ)⁻¹ := by simpa [Complex.norm_real, sq_abs] using hε
  have hε' : ε ^ 2 < ((2 * 4 - 1 : ℕ) : ℝ)⁻¹ := by norm_num at hε ⊢; exact hε
  refine Complex.ofReal_inj.mp ?_
  have hlhs : ((gammaCircReal 4 ε : ℝ) : ℂ) = gammaCirc 4 (ε : ℂ) := by
    rw [gammaCircReal, gammaCirc, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓk : ℓ ≤ 4 := (Finset.mem_Icc.mp hℓ).2
    rw [Complex.ofReal_div, Complex.ofReal_pow, ofReal_projWeightReal (by omega) hℓk hε',
      Complex.ofReal_sub, ofReal_rescaledEigReal, ofReal_rescaledEigReal]
  rw [hlhs, gammaCirc_four hεc]
  push_cast; rfl

/-- Closed-form expression for $\gamma^\circ(\epsilon)$ at $k = 5$ over $\mathbb{C}$ on the disk
$\|\epsilon\|^2 < 1 / 9$. -/
theorem gammaCirc_five {ε : ℂ} (hε : ‖ε‖ ^ 2 < (9 : ℝ)⁻¹) :
    gammaCirc 5 ε =
      ε ^ 2 * (1 - 5 * ε ^ 2) *
        (12 - 117 * ε ^ 2 + 532 * ε ^ 4 - 1107 * ε ^ 6 + 2508 * ε ^ 8 -
          22588 * ε ^ 10 + 80448 * ε ^ 12 - 99648 * ε ^ 14 + 34560 * ε ^ 16) /
        (60 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) ^ 2 *
          (1 - 4 * ε ^ 2) ^ 2) := by
  have hε' : ‖ε‖ ^ 2 < ((2 * 5 - 1 : ℕ) : ℝ)⁻¹ := by norm_num at hε ⊢; exact hε
  rw [gammaCirc_eq_rational_sum (by omega) hε']
  have h1 : 1 - ε ^ 2 ≠ 0 := by
    have h := one_sub_nat_mul_sq_ne_zero (k := 5) (j := 2) (by omega) (by decide) hε'
    norm_num at h; exact h
  have h2 : 1 - 2 * ε ^ 2 ≠ 0 := by
    have h := one_sub_nat_mul_sq_ne_zero (k := 5) (j := 3) (by omega) (by decide) hε'
    norm_num at h; exact h
  have h3 : 1 - 3 * ε ^ 2 ≠ 0 := by
    have h := one_sub_nat_mul_sq_ne_zero (k := 5) (j := 4) (by omega) (by decide) hε'
    norm_num at h; exact h
  have h4 : 1 - 4 * ε ^ 2 ≠ 0 := by
    have h := one_sub_nat_mul_sq_ne_zero (k := 5) (j := 5) (by omega) (by decide) hε'
    norm_num at h; exact h
  have hden : 60 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) ^ 2 *
      (1 - 4 * ε ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1))
      (pow_ne_zero 2 h2)) (pow_ne_zero 2 h3)) (pow_ne_zero 2 h4)
  rw [show Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [prod_Icc_1_5, prod_Icc_2_5, prod_Icc_3_5, prod_Icc_4_5, prod_Icc_5_5]
  norm_num
  refine eq_div_of_mul_eq hden ?_
  have ht1 : (ε ^ 8 * (120 * (1 - ε ^ 2)) / ((1 - ε ^ 2) * (1 - 2 * ε ^ 2) * (1 - 3 * ε ^ 2) *
      (1 - 4 * ε ^ 2))) *
      (60 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) ^ 2 *
        (1 - 4 * ε ^ 2) ^ 2) =
      7200 * ε ^ 8 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) * (1 - 3 * ε ^ 2) * (1 - 4 * ε ^ 2) := by
    have ha : (1 - ε ^ 2) * (1 - 2 * ε ^ 2) * (1 - 3 * ε ^ 2) * (1 - 4 * ε ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
    rw [div_mul_eq_mul_div, div_eq_iff ha]
    ring
  have ht2 : (ε ^ 6 * (120 * (1 - 3 * ε ^ 2)) / (2 * ((1 - ε ^ 2) * (1 - 2 * ε ^ 2) *
      (1 - 3 * ε ^ 2) * (1 - 4 * ε ^ 2))) / (2 * (1 - ε ^ 2))) *
      (60 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) ^ 2 *
        (1 - 4 * ε ^ 2) ^ 2) =
      1800 * ε ^ 6 * (1 - 2 * ε ^ 2) * (1 - 3 * ε ^ 2) ^ 2 * (1 - 4 * ε ^ 2) := by
    have ha : 2 * ((1 - ε ^ 2) * (1 - 2 * ε ^ 2) * (1 - 3 * ε ^ 2) * (1 - 4 * ε ^ 2)) *
        (2 * (1 - ε ^ 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4))
        (mul_ne_zero (by norm_num) h1)
    rw [div_div, div_mul_eq_mul_div, div_eq_iff ha]
    ring
  have ht3 : (ε ^ 4 * (120 * (1 - 5 * ε ^ 2)) / (6 * ((1 - 2 * ε ^ 2) * (1 - 3 * ε ^ 2) *
      (1 - 4 * ε ^ 2))) / (3 * (1 - 2 * ε ^ 2))) *
      (60 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) ^ 2 *
        (1 - 4 * ε ^ 2) ^ 2) =
      400 * ε ^ 4 * (1 - 5 * ε ^ 2) * (1 - ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) * (1 - 4 * ε ^ 2) := by
    have ha : 6 * ((1 - 2 * ε ^ 2) * (1 - 3 * ε ^ 2) * (1 - 4 * ε ^ 2)) *
        (3 * (1 - 2 * ε ^ 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero h2 h3) h4))
        (mul_ne_zero (by norm_num) h2)
    rw [div_div, div_mul_eq_mul_div, div_eq_iff ha]
    ring
  have ht4 : (ε ^ 2 * (120 * (1 - 7 * ε ^ 2)) / (24 * ((1 - 3 * ε ^ 2) * (1 - 4 * ε ^ 2))) /
      (4 * (1 - 3 * ε ^ 2))) *
      (60 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) ^ 2 *
        (1 - 4 * ε ^ 2) ^ 2) =
      75 * ε ^ 2 * (1 - 7 * ε ^ 2) * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 4 * ε ^ 2) := by
    have ha : 24 * ((1 - 3 * ε ^ 2) * (1 - 4 * ε ^ 2)) * (4 * (1 - 3 * ε ^ 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero h3 h4)) (mul_ne_zero (by norm_num) h3)
    rw [div_div, div_mul_eq_mul_div, div_eq_iff ha]
    ring
  have ht5 : (120 * (1 - 9 * ε ^ 2) / (120 * (1 - 4 * ε ^ 2)) / (5 * (1 - 4 * ε ^ 2))) *
      (60 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) ^ 2 *
        (1 - 4 * ε ^ 2) ^ 2) =
      12 * (1 - 9 * ε ^ 2) * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) ^ 2 := by
    have ha : 120 * (1 - 4 * ε ^ 2) * (5 * (1 - 4 * ε ^ 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) h4) (mul_ne_zero (by norm_num) h4)
    rw [div_div, div_mul_eq_mul_div, div_eq_iff ha]
    ring
  rw [mul_assoc, add_mul, add_mul, add_mul, add_mul, ht1, ht2, ht3, ht4, ht5]
  ring

/-- Closed-form expression for $\gamma^\circ(\epsilon)$ at $k = 5$ over $\mathbb{R}$ when
$\epsilon^2 < 1 / 9$. -/
theorem gammaCircReal_five {ε : ℝ} (hε : ε ^ 2 < (9 : ℝ)⁻¹) :
    gammaCircReal 5 ε =
      ε ^ 2 * (1 - 5 * ε ^ 2) *
        (12 - 117 * ε ^ 2 + 532 * ε ^ 4 - 1107 * ε ^ 6 + 2508 * ε ^ 8 -
          22588 * ε ^ 10 + 80448 * ε ^ 12 - 99648 * ε ^ 14 + 34560 * ε ^ 16) /
        (60 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 * (1 - 3 * ε ^ 2) ^ 2 *
          (1 - 4 * ε ^ 2) ^ 2) := by
  have hεc : ‖(ε : ℂ)‖ ^ 2 < (9 : ℝ)⁻¹ := by simpa [Complex.norm_real, sq_abs] using hε
  have hε' : ε ^ 2 < ((2 * 5 - 1 : ℕ) : ℝ)⁻¹ := by norm_num at hε ⊢; exact hε
  refine Complex.ofReal_inj.mp ?_
  have hlhs : ((gammaCircReal 5 ε : ℝ) : ℂ) = gammaCirc 5 (ε : ℂ) := by
    rw [gammaCircReal, gammaCirc, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓk : ℓ ≤ 5 := (Finset.mem_Icc.mp hℓ).2
    rw [Complex.ofReal_div, Complex.ofReal_pow, ofReal_projWeightReal (by omega) hℓk hε',
      Complex.ofReal_sub, ofReal_rescaledEigReal, ofReal_rescaledEigReal]
  rw [hlhs, gammaCirc_five hεc]
  push_cast; rfl

/-- Wong's asymptotic expansion for $k = 3$:
$\gamma^\circ(\epsilon) = \frac{\epsilon^2}{3} + \frac{7\epsilon^4}{6} + O(\epsilon^6)$ as
$\epsilon \to 0$. -/
theorem isBigO_gammaCircReal_three :
    (fun ε : ℝ ↦ gammaCircReal 3 ε - (ε ^ 2 / 3 + 7 * ε ^ 4 / 6)) =O[𝓝 0]
      (fun ε ↦ ε ^ 6) := by
  let Q : ℝ → ℝ := fun ε ↦
    (29 - 167 * ε ^ 2 + 256 * ε ^ 4 - 100 * ε ^ 6) /
      (6 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2)
  have hQ_cont : ContinuousAt Q 0 := by
    dsimp only [Q]
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hQ_O : (fun ε : ℝ ↦ ε ^ 6 * Q ε) =O[𝓝 0] (fun ε ↦ ε ^ 6) := by
    have hO := (hQ_cont.isBigO_one ℝ).mul (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 6) (𝓝 0))
    refine hO.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun ε ↦ by simp)
    dsimp only; ring
  have hdisk : ∀ᶠ ε : ℝ in 𝓝 0, ε ^ 2 < (5 : ℝ)⁻¹ :=
    (continuous_pow 2 : Continuous fun ε : ℝ ↦ ε ^ 2).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  refine hQ_O.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hdisk] with ε hε
  have h1 : 1 - ε ^ 2 ≠ 0 := by linarith
  have h2 : 1 - 2 * ε ^ 2 ≠ 0 := by linarith
  have hden : 6 * (1 - ε ^ 2) ^ 2 * (1 - 2 * ε ^ 2) ^ 2 ≠ 0 := by positivity
  rw [gammaCircReal_three hε]
  dsimp only [Q]
  refine eq_sub_iff_add_eq.mpr (eq_div_of_mul_eq hden ?_)
  rw [add_mul, ← mul_div_assoc, div_mul_cancel₀ _ hden]
  ring

end Papers.arxiv_2108_01992

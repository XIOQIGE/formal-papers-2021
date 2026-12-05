module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyeok Byeon, Seung-Yeal Ha, Hansol Park,
   "Asymptotic interplay of states and adapted coupling gains in the Lohe hermitian sphere
   model", arXiv:2101.03450 (v1), https://arxiv.org/abs/2101.03450. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03450.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_03450.BasicProperties
import Papers.arxiv_2101_03450.Existence
import Papers.arxiv_2101_03450.ODETools

/-!
# Stuart–Landau Gain Pair Propagation and Anti-Hebbian Emergent Dynamics

Propagation of the Stuart–Landau coupling gain relation `\lambda_{ij} = -\kappa_{ij} / 2` along
the Lohe hermitian sphere model with adaptive couplings (LHS-AC), Lyapunov dissipation and
strict inner-product positivity under the anti-Hebbian coupling law, complete state aggregation
with asymptotic vanishing of adaptive coupling gains, and a concrete non-degenerate global
trajectory witness, proved under standard Lean axioms.

## Main declarations

- `lhs_sl_gain_pair_propagated`: propagation of `\lambda_{ij}(t) = -\kappa_{ij}(t) / 2` along
  classical solutions of the LHS-AC system (`L4.1`).
- `isSLSol_of_isLHSSol_sl_pair`: reduction of zero-frequency unit-sphere `IsLHSSol` trajectories
  with Stuart–Landau initial gains and `\Gamma_0 + 2 \Gamma_1 = 0` on the unit sphere to `IsSLSol`
  (`D-0-2`).
- `hasDerivAt_lyapunovL_sl_antiHebbian`: exact time derivative of `\mathcal{L}_{ij}` along
  anti-Hebbian `IsSLSol` trajectories (`L4.2`).
- `sl_antiHebbian_rePair_pos_and_lyapunovL_antitone`, `sl_antiHebbian_lyapunovL_le_init`:
  strict positivity of `R_{ij}(t)` and `\kappa_{ij}(t)` and monotonicity of `\mathcal{L}_{ij}`
  when `\max_{i,j} \mathcal{L}_{ij}^0 < 1` (`L4.3`).
- `sl_antiHebbian_complete_aggregation`: asymptotic pairwise state convergence, coupling-gain
  vanishing, and `CompleteAggregation` under the anti-Hebbian coupling law (`T3.1`).
- `exists_sl_antiHebbian_witness`: non-degenerate `N = 2, d = 1` global classical trajectory
  satisfying all hypotheses of `sl_antiHebbian_complete_aggregation` with distinct complex states
  and asymmetric initial coupling gains.

## Source correspondence

- `arXiv:2101.03450v1`, `main.tex`:
  - Section 3.1.1 (`C-1-0`, `C-1-1`, `C-1-2`, `C-1-3`, `C-1-3-1`, `T3.1`)
  - Section 4 (`D-0`, `L4.1`, `D-0-0`, `D-0-1`, `D-0-2`)
  - Section 4.1 (`D-1-0`–`D-1-6`, `L4.2`, `L4.3`, `D-2`–`D-2-0-6`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03450

open Filter MeasureTheory Matrix Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix

section GainPairPropagation

variable {N d : ℕ}

private lemma lhs_sl_gain_pair_propagated_of_on_sol
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} {γ μ : ℝ}
    {Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lam : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsLHSSol Ω γ γ μ μ Γ₀ Γ₁ z κ lam)
    (hΓ : ∀ s > 0, ∀ i j : Fin N, Γ₀ (z i s) (z j s) + 2 * Γ₁ (z i s) (z j s) = 0)
    (hinit : ∀ i j : Fin N, lam i j 0 = -κ i j 0 / 2) :
    ∀ t ≥ 0, ∀ i j : Fin N, lam i j t = -κ i j t / 2 := by
  rw [isLHSSol_iff] at hsol
  obtain ⟨_, hκ_cont, hlam_cont, _, hκ_deriv, hlam_deriv⟩ := hsol
  intro t ht i j
  have hy_cont : ContinuousOn (fun s ↦ κ i j s + 2 * lam i j s) (Ici 0) :=
    (hκ_cont i j).add (continuousOn_const.mul (hlam_cont i j))
  have hy_deriv : ∀ s > 0,
      HasDerivAt (fun r ↦ κ i j r + 2 * lam i j r) (-γ * (κ i j s + 2 * lam i j s)) s := by
    intro s hs
    refine ((hκ_deriv i j s hs).add ((hlam_deriv i j s hs).const_mul 2)).congr_deriv ?_
    linear_combination μ * hΓ s hs i j
  have hode := linear_ode_eq_exp hy_cont hy_deriv t ht
  have hy0 : κ i j 0 + 2 * lam i j 0 = 0 := by rw [hinit i j]; ring
  rw [hy0, zero_mul] at hode
  linarith

/-- Propagation of the Stuart–Landau coupling gain relation `\lambda_{ij}(t) = -\kappa_{ij}(t) / 2`
for all `t \ge 0` along classical solutions of the LHS-AC system with equal damping and adaptation
rates `\gamma_0 = \gamma_1 = \gamma`, `\mu_0 = \mu_1 = \mu`, coupling laws satisfying
`\Gamma_0 + 2 \Gamma_1 = 0`, and initial data satisfying `\lambda_{ij}(0) = -\kappa_{ij}(0) / 2`. -/
theorem lhs_sl_gain_pair_propagated
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} {γ μ : ℝ}
    {Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lam : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsLHSSol Ω γ γ μ μ Γ₀ Γ₁ z κ lam)
    (hΓ : ∀ u v, Γ₀ u v + 2 * Γ₁ u v = 0)
    (hinit : ∀ i j : Fin N, lam i j 0 = -κ i j 0 / 2) :
    ∀ t ≥ 0, ∀ i j : Fin N, lam i j t = -κ i j t / 2 :=
  lhs_sl_gain_pair_propagated_of_on_sol hsol (fun s _ i j ↦ hΓ (z i s) (z j s)) hinit

/-- Reduction of a zero-frequency unit-sphere solution of the LHS-AC system with equal damping and
adaptation rates, sphere-restricted coupling law relation `\Gamma_0 + 2 \Gamma_1 = 0`, and initial
Stuart–Landau gain relation `\lambda_{ij}(0) = -\kappa_{ij}(0) / 2` to the reduced Stuart–Landau
system `IsSLSol`. -/
theorem isSLSol_of_isLHSSol_sl_pair {γ μ : ℝ}
    {Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lam : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsLHSSol (0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) γ γ μ μ Γ₀ Γ₁ z κ lam)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hΓ : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → Γ₀ u v + 2 * Γ₁ u v = 0)
    (hinit : ∀ i j : Fin N, lam i j 0 = -κ i j 0 / 2) :
    (∀ t ≥ 0, ∀ i j : Fin N, lam i j t = -κ i j t / 2) ∧ IsSLSol γ μ Γ₀ z κ := by
  let Z0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := 0
  have hnorm := lhs_norm_eq_one (Ω := Z0) hsol (Matrix.conjTranspose_zero.trans neg_zero.symm) hz0
  have hlam_eq := lhs_sl_gain_pair_propagated_of_on_sol hsol
    (fun s hs i j ↦ hΓ (z i s) (z j s) (hnorm i s hs.le) (hnorm j s hs.le)) hinit
  have hsol' : IsLHSSol Z0 γ γ μ μ Γ₀ Γ₁ z κ lam := hsol
  rw [isLHSSol_iff] at hsol'
  obtain ⟨hz_cont, hκ_cont, _, hz_deriv, hκ_deriv, _⟩ := hsol'
  refine ⟨hlam_eq, (isSLSol_iff _ _ _ _ _).mpr ⟨hz_cont, hκ_cont, ?_, hκ_deriv⟩⟩
  intro j t ht
  exact (hz_deriv j t ht).congr_deriv (lhsStateRHS_zero_eq_slStateRHS (z := fun i ↦ z i t)
    (κ := fun a b ↦ κ a b t) (lam := fun a b ↦ lam a b t)
    (hnorm j t ht.le) (fun k ↦ hlam_eq t ht.le j k))

end GainPairPropagation

section AntiHebbianLyapunovCalculus

variable {N d : ℕ}

private lemma continuousOn_finset_sum_real {ι : Type*} (s : Finset ι) {S : Set ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ k ∈ s, ContinuousOn (f k) S) :
    ContinuousOn (fun t ↦ ∑ k ∈ s, f k t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s' ha ih =>
    simpa [Finset.sum_insert ha, Pi.add_def] using
      (hf a (Finset.mem_insert_self a s')).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma hasDerivAt_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ} (hf : ∀ k ∈ s, HasDerivAt (f k) (f' k) t) :
    HasDerivAt (fun r ↦ ∑ k ∈ s, f k r) (∑ k ∈ s, f' k) t :=
  funext (fun r ↦ Finset.sum_apply r s f) ▸ HasDerivAt.sum hf

private lemma continuousOn_rePair_sl {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    (hz : ∀ j, ContinuousOn (z j) (Ici 0)) (i j : Fin N) :
    ContinuousOn (fun t ↦ rePair (fun l ↦ z l t) i j) (Ici 0) := by
  have heq : (fun t ↦ rePair (fun l ↦ z l t) i j) = fun t ↦ (inner ℂ (z i t) (z j t)).re := by
    ext t; rw [rePair_apply]
  rw [heq]; exact Complex.continuous_re.comp_continuousOn ((hz i).inner (hz j))

private lemma continuousOn_lyapunovL_sl {μ : ℝ} {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ} (hz : ∀ j, ContinuousOn (z j) (Ici 0))
    (hκ : ∀ i j, ContinuousOn (κ i j) (Ici 0)) (i j : Fin N) :
    ContinuousOn (fun t ↦ lyapunovL μ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j) (Ici 0) := by
  have heq : (fun t ↦ lyapunovL μ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j) =
      fun t ↦ ‖z i t - z j t‖ ^ 2 / 2 +
        (4 * μ * (N : ℝ))⁻¹ * ∑ k : Fin N, (κ i k t - κ j k t) ^ 2 := by
    ext t; exact lyapunovL_def μ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j
  rw [heq]
  exact ((((continuous_pow 2).comp_continuousOn ((hz i).sub (hz j)).norm)).div_const 2).add
    (continuousOn_const.mul (continuousOn_finset_sum_real Finset.univ fun k _ ↦
      (continuous_pow 2).comp_continuousOn ((hκ i k).sub (hκ j k))))

/-- Exact time derivative of the pairwise Lyapunov functional `\mathcal{L}_{ij}` along unit-sphere
classical solutions of the Stuart–Landau reduced system under the anti-Hebbian coupling law. -/
theorem hasDerivAt_lyapunovL_sl_antiHebbian [NeZero N] {γ μ : ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ antiHebbianLaw z κ) (hμ : μ ≠ 0) (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (i j : Fin N) {t : ℝ} (ht : t > 0) :
    HasDerivAt (fun s ↦ lyapunovL μ (fun l ↦ z l s) (fun a b ↦ κ a b s) i j)
      (-(N : ℝ)⁻¹ * ∑ k : Fin N,
          (κ i k t * rePair (fun l ↦ z l t) i k + κ j k t * rePair (fun l ↦ z l t) j k) *
            (1 - rePair (fun l ↦ z l t) i j) -
        (γ / (2 * μ * (N : ℝ))) * ∑ k : Fin N, (κ i k t - κ j k t) ^ 2) t := by
  have hnorm := norm_eq_one_of_isSLSol hsol hz0
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsol' := hsol
  rw [isSLSol_iff] at hsol'
  obtain ⟨_, _, _, hκ_deriv⟩ := hsol'
  set zt : Fin N → EuclideanSpace ℂ (Fin (d + 1)) := fun l ↦ z l t
  have hev : (fun s ↦ lyapunovL μ (fun l ↦ z l s) (fun a b ↦ κ a b s) i j) =ᶠ[𝓝 t]
      ((fun s ↦ 1 - rePair (fun l ↦ z l s) i j) +
        fun s ↦ (4 * μ * (N : ℝ))⁻¹ * ∑ k : Fin N, (κ i k s - κ j k s) ^ 2) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact lyapunovL_eq_rePair (μ := μ) (z := fun l ↦ z l s) (κ := fun a b ↦ κ a b s)
      (hnorm i s hs.le) (hnorm j s hs.le)
  have hd_re := (hasDerivAt_rePair_sl hsol i j ht).const_sub 1
  have hd_sum : HasDerivAt (fun s ↦ ∑ k : Fin N, (κ i k s - κ j k s) ^ 2)
      (∑ k : Fin N, 2 * (κ i k t - κ j k t) *
        (-γ * (κ i k t - κ j k t) + 2 * μ * (rePair zt j k - rePair zt i k))) t := by
    refine hasDerivAt_finset_sum_real Finset.univ fun k _ ↦ ?_
    refine (((hκ_deriv i k t ht).sub (hκ_deriv j k t ht)).pow 2).congr_deriv ?_
    simp only [Pi.sub_apply]
    rw [antiHebbianLaw_eq_rePair (z := zt) (hnorm i t ht.le) (hnorm k t ht.le),
      antiHebbianLaw_eq_rePair (z := zt) (hnorm j t ht.le) (hnorm k t ht.le)]
    ring
  refine ((hd_re.add (hd_sum.const_mul (4 * μ * (N : ℝ))⁻¹)).congr_of_eventuallyEq hev).congr_deriv
    ?_
  have h2_eq : (4 * μ * (N : ℝ))⁻¹ *
      (∑ k : Fin N, 2 * (κ i k t - κ j k t) *
        (-γ * (κ i k t - κ j k t) + 2 * μ * (rePair zt j k - rePair zt i k))) =
      -(γ / (2 * μ * (N : ℝ))) * (∑ k : Fin N, (κ i k t - κ j k t) ^ 2) +
        (N : ℝ)⁻¹ * ∑ k : Fin N, (κ i k t - κ j k t) * (rePair zt j k - rePair zt i k) := by
    have hsplit : ∑ k : Fin N, 2 * (κ i k t - κ j k t) *
          (-γ * (κ i k t - κ j k t) + 2 * μ * (rePair zt j k - rePair zt i k)) =
        (-2 * γ) * (∑ k : Fin N, (κ i k t - κ j k t) ^ 2) +
          (4 * μ) * ∑ k : Fin N, (κ i k t - κ j k t) * (rePair zt j k - rePair zt i k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit]
    field_simp
    ring
  change -((N : ℝ)⁻¹ * ∑ k : Fin N,
        ((κ i k t - κ j k t) * (rePair zt j k - rePair zt i k) +
          (κ i k t * rePair zt i k + κ j k t * rePair zt j k) * (1 - rePair zt i j))) +
      (4 * μ * (N : ℝ))⁻¹ * (∑ k : Fin N, 2 * (κ i k t - κ j k t) *
        (-γ * (κ i k t - κ j k t) + 2 * μ * (rePair zt j k - rePair zt i k))) = _
  rw [h2_eq, Finset.sum_add_distrib]
  ring

private lemma lyapunovL_deriv_nonpos_of_rePair_nonneg {γ μ : ℝ}
    (hγ : 0 ≤ γ) (hμ : 0 < μ)
    {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ}
    (hnorm : ∀ l : Fin N, ‖z l‖ = 1)
    (hκ_pos : ∀ a b : Fin N, 0 < κ a b)
    (hR_nn : ∀ a b : Fin N, 0 ≤ rePair z a b)
    (i j : Fin N) :
    -(N : ℝ)⁻¹ * ∑ k : Fin N,
        (κ i k * rePair z i k + κ j k * rePair z j k) * (1 - rePair z i j) -
      (γ / (2 * μ * (N : ℝ))) * ∑ k : Fin N, (κ i k - κ j k) ^ 2 ≤ 0 := by
  have h1mr : 0 ≤ 1 - rePair z i j := sub_nonneg.mpr (rePair_le_one (z := z) (hnorm i) (hnorm j))
  have hsum1 : 0 ≤ ∑ k : Fin N,
      (κ i k * rePair z i k + κ j k * rePair z j k) * (1 - rePair z i j) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (add_nonneg (mul_nonneg (hκ_pos i k).le (hR_nn i k))
        (mul_nonneg (hκ_pos j k).le (hR_nn j k))) h1mr
  have hterm1 : 0 ≤ (N : ℝ)⁻¹ * ∑ k : Fin N,
      (κ i k * rePair z i k + κ j k * rePair z j k) * (1 - rePair z i j) :=
    mul_nonneg (by positivity) hsum1
  have hterm2 : 0 ≤ (γ / (2 * μ * (N : ℝ))) * ∑ k : Fin N, (κ i k - κ j k) ^ 2 :=
    mul_nonneg (div_nonneg hγ (by positivity)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Strict positivity of `R_{ij}(t)` and `\kappa_{ij}(t)` on `[0, \infty)` together with
monotonicity (`AntitoneOn`) of every pairwise Lyapunov functional `\mathcal{L}_{ij}` along
classical unit-sphere solutions of the anti-Hebbian Stuart–Landau system when
`\max_{i,j} \mathcal{L}_{ij}(0) < 1`. -/
theorem sl_antiHebbian_rePair_pos_and_lyapunovL_antitone [NeZero N] {γ μ : ℝ}
    (hγ : 0 ≤ γ) (hμ : 0 < μ)
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ antiHebbianLaw z κ)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hκ0 : ∀ i j : Fin N, 0 < κ i j 0)
    (hL0 : Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin N × Fin N ↦ lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) p.1 p.2) < 1) :
    (∀ t ≥ 0, ∀ i j : Fin N, 0 < rePair (fun l ↦ z l t) i j ∧ 0 < κ i j t) ∧
      (∀ i j : Fin N,
        AntitoneOn (fun t ↦ lyapunovL μ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j) (Ici 0)) := by
  have hnorm := norm_eq_one_of_isSLSol hsol hz0
  have hκ_pos := kappa_pos_of_isSLSol hsol hz0 hμ.le (fun u v _ _ ↦ antiHebbianLaw_nonneg u v) hκ0
  have hsol' := hsol
  rw [isSLSol_iff] at hsol'
  obtain ⟨hz_cont, hκ_cont, _, _⟩ := hsol'
  have hL0_pair : ∀ i j : Fin N,
      lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) i j < 1 := fun i j ↦
    lt_of_le_of_lt (Finset.le_sup'
      (f := fun p : Fin N × Fin N ↦ lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) p.1 p.2)
      (Finset.mem_univ (i, j))) hL0
  have hR0_pos : ∀ i j : Fin N, 0 < rePair (fun l ↦ z l 0) i j := fun i j ↦ by
    have h1 := one_sub_rePair_le_lyapunovL hμ (z := fun l ↦ z l 0) (κ := fun a b ↦ κ a b 0)
      (hz0 i) (hz0 j)
    linarith [hL0_pair i j]
  have hR_pos : ∀ t ≥ 0, ∀ i j : Fin N, 0 < rePair (fun l ↦ z l t) i j := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₀, ht₀, i_bad, j_bad, hbad⟩ := hnot
    let S : Set ℝ := ⋃ p : Fin N × Fin N, (Ici 0 ∩ {t | rePair (fun l ↦ z l t) p.1 p.2 ≤ 0})
    have hS_ne : S.Nonempty := ⟨t₀, mem_iUnion.mpr ⟨(i_bad, j_bad), ht₀, hbad⟩⟩
    have hS_closed : IsClosed S :=
      isClosed_iUnion_of_finite fun p ↦
        (continuousOn_rePair_sl hz_cont p.1 p.2).preimage_isClosed_of_isClosed
          isClosed_Ici isClosed_Iic
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ by obtain ⟨p, hp⟩ := mem_iUnion.mp ht; exact hp.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    obtain ⟨⟨i₀, j₀⟩, ht₁_ge, ht₁_le⟩ := mem_iUnion.mp ht₁_mem
    have ht₁_le' : rePair (fun l ↦ z l t₁) i₀ j₀ ≤ 0 := ht₁_le
    have h0_not : (0 : ℝ) ∉ S := fun h0S ↦ by
      obtain ⟨p, _, hp0⟩ := mem_iUnion.mp h0S
      exact (hR0_pos p.1 p.2).not_ge hp0
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_ge (fun h ↦ h0_not (h ▸ ht₁_mem))
    have hbefore : ∀ s ∈ Ico 0 t₁, ∀ a b : Fin N, 0 < rePair (fun l ↦ z l s) a b := by
      intro s hs a b
      by_contra hle
      push Not at hle
      linarith [csInf_le hS_bdd (mem_iUnion.mpr ⟨(a, b), hs.1, hle⟩), hs.2]
    have hanti_Icc := antitoneOn_Icc_of_hasDerivAt_nonpos
      ((continuousOn_lyapunovL_sl hz_cont hκ_cont i₀ j₀).mono Icc_subset_Ici_self)
      (fun s hs ↦ hasDerivAt_lyapunovL_sl_antiHebbian hsol hμ.ne' hz0 i₀ j₀ hs.1)
      (fun s hs ↦ lyapunovL_deriv_nonpos_of_rePair_nonneg hγ hμ
        (fun l ↦ hnorm l s hs.1.le) (fun a b ↦ hκ_pos a b s hs.1.le)
        (fun a b ↦ (hbefore s ⟨hs.1.le, hs.2⟩ a b).le) i₀ j₀)
    have hLt₁ := hanti_Icc (left_mem_Icc.mpr ht₁_pos.le) (right_mem_Icc.mpr ht₁_pos.le) ht₁_pos.le
    have h1mr := one_sub_rePair_le_lyapunovL hμ (z := fun l ↦ z l t₁) (κ := fun a b ↦ κ a b t₁)
      (hnorm i₀ t₁ ht₁_pos.le) (hnorm j₀ t₁ ht₁_pos.le)
    linarith [hL0_pair i₀ j₀]
  refine ⟨fun t ht i j ↦ ⟨hR_pos t ht i j, hκ_pos i j t ht⟩, fun i j ↦ ?_⟩
  exact antitoneOn_Ici_of_hasDerivAt_nonpos
    (continuousOn_lyapunovL_sl hz_cont hκ_cont i j)
    (fun t ht ↦ hasDerivAt_lyapunovL_sl_antiHebbian hsol hμ.ne' hz0 i j ht)
    (fun t ht ↦ lyapunovL_deriv_nonpos_of_rePair_nonneg hγ hμ
      (fun l ↦ hnorm l t ht.le) (fun a b ↦ hκ_pos a b t ht.le)
      (fun a b ↦ (hR_pos t ht.le a b).le) i j)

/-- Pointwise upper bound `\mathcal{L}_{ij}(t) \le \mathcal{L}_{ij}(0)` for all `t \ge 0` along
classical unit-sphere solutions of the anti-Hebbian Stuart–Landau system when
`\max_{i,j} \mathcal{L}_{ij}(0) < 1`. -/
theorem sl_antiHebbian_lyapunovL_le_init [NeZero N] {γ μ : ℝ}
    (hγ : 0 ≤ γ) (hμ : 0 < μ)
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ antiHebbianLaw z κ)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hκ0 : ∀ i j : Fin N, 0 < κ i j 0)
    (hL0 : Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin N × Fin N ↦ lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) p.1 p.2) < 1) :
    ∀ t ≥ 0, ∀ i j : Fin N,
      lyapunovL μ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j ≤
        lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) i j := by
  have hanti := (sl_antiHebbian_rePair_pos_and_lyapunovL_antitone hγ hμ hsol hz0 hκ0 hL0).2
  exact fun t ht i j ↦ hanti i j (mem_Ici.mpr le_rfl) ht ht

end AntiHebbianLyapunovCalculus

section AntiHebbianCompleteAggregation

variable {N d : ℕ}

private lemma sl_antiHebbian_kappa_upper_and_uc [NeZero N] {γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ)
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ antiHebbianLaw z κ)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hκ0 : ∀ i j : Fin N, 0 < κ i j 0) :
    let κmax0 := Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin N × Fin N ↦ κ p.1 p.2 0)
    (∀ t ≥ 0, ∀ i j : Fin N, κ i j t ≤ κmax0 + 4 * μ / γ) ∧
      (∀ i j : Fin N, UniformContinuousOn (κ i j) (Ici 0)) := by
  have hnorm := norm_eq_one_of_isSLSol hsol hz0
  have hκ_pos := kappa_pos_of_isSLSol hsol hz0 hμ.le (fun u v _ _ ↦ antiHebbianLaw_nonneg u v) hκ0
  rw [isSLSol_iff] at hsol
  obtain ⟨_, hκ_cont, _, hκ_deriv⟩ := hsol
  set κmax0 : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin N × Fin N ↦ κ p.1 p.2 0)
  have hκ_ub : ∀ t ≥ 0, ∀ i j : Fin N, κ i j t ≤ κmax0 + 4 * μ / γ := by
    intro t ht i j
    have hup := linear_ode_const_upper hγ.ne' (hκ_cont i j) (fun s hs ↦ hκ_deriv i j s hs)
      (C := 4 * μ) (fun s hs ↦ by
        rw [antiHebbianLaw_apply]
        have h4 := norm_sub_sq_le_four (hnorm i s hs.le) (hnorm j s hs.le)
        nlinarith) t ht
    have hexp_pos : 0 < Real.exp (-γ * t) := Real.exp_pos _
    have hexp_le : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hκ0_le : κ i j 0 ≤ κmax0 :=
      Finset.le_sup' (f := fun p : Fin N × Fin N ↦ κ p.1 p.2 0) (Finset.mem_univ (i, j))
    have h1 : κ i j 0 * Real.exp (-γ * t) ≤ κ i j 0 := by
      simpa using mul_le_mul_of_nonneg_left hexp_le (hκ0 i j).le
    have h2 : 0 ≤ (4 * μ / γ) * Real.exp (-γ * t) := mul_nonneg (by positivity) hexp_pos.le
    linarith
  refine ⟨hκ_ub, fun i j ↦ ?_⟩
  set Mκ : ℝ := κmax0 + 4 * μ / γ
  have hMκ_pos : 0 < Mκ := lt_of_lt_of_le (hκ_pos 0 0 0 le_rfl) (hκ_ub 0 le_rfl 0 0)
  refine uniformContinuousOn_Ici_of_hasDerivAt_bdd (M := γ * Mκ + 4 * μ) (by positivity)
    (hκ_cont i j) (fun t ht ↦ hκ_deriv i j t ht) fun t ht ↦ ?_
  rw [antiHebbianLaw_apply, abs_le]
  have hκt_pos := hκ_pos i j t ht.le
  have hκt_ub : κ i j t ≤ Mκ := hκ_ub t ht.le i j
  have h0 : 0 ≤ ‖z i t - z j t‖ ^ 2 := sq_nonneg _
  have h4 : ‖z i t - z j t‖ ^ 2 ≤ 4 := norm_sub_sq_le_four (hnorm i t ht.le) (hnorm j t ht.le)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma sl_antiHebbian_lyapunovL_exp_neg_integral [NeZero N] {γ μ δ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ)
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ antiHebbianLaw z κ)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hnorm : ∀ l : Fin N, ∀ t ≥ 0, ‖z l t‖ = 1)
    (hκ_pos : ∀ a b : Fin N, ∀ t ≥ 0, 0 < κ a b t)
    (hR_ge_δ : ∀ t ≥ 0, ∀ a b : Fin N, δ ≤ rePair (fun l ↦ z l t) a b)
    {i j : Fin N}
    (hK_cont : ContinuousOn
      (fun t ↦ min ((N : ℝ)⁻¹ * ∑ k : Fin N, δ * (κ i k t + κ j k t)) (2 * γ)) (Ici 0)) :
    let K := fun t ↦ min ((N : ℝ)⁻¹ * ∑ k : Fin N, δ * (κ i k t + κ j k t)) (2 * γ)
    ∀ t ≥ 0,
      lyapunovL μ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j ≤
        lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) i j *
          Real.exp (-∫ s in (0 : ℝ)..t, K s) := by
  have hsol' := hsol
  rw [isSLSol_iff] at hsol'
  obtain ⟨hz_cont, hκ_cont, _, _⟩ := hsol'
  set S : ℝ → ℝ := fun t ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, δ * (κ i k t + κ j k t)
  set K : ℝ → ℝ := fun t ↦ min (S t) (2 * γ)
  refine ode_le_mul_exp_neg_integral (continuousOn_lyapunovL_sl hz_cont hκ_cont i j) hK_cont
    (fun t ht ↦ hasDerivAt_lyapunovL_sl_antiHebbian hsol hμ.ne' hz0 i j ht) fun t ht ↦ ?_
  set zt : Fin N → EuclideanSpace ℂ (Fin (d + 1)) := fun l ↦ z l t
  have h1mr : 0 ≤ 1 - rePair zt i j :=
    sub_nonneg.mpr (rePair_le_one (z := zt) (hnorm i t ht.le) (hnorm j t ht.le))
  have hsum_ge : ∑ k : Fin N, (δ * (κ i k t + κ j k t)) * (1 - rePair zt i j) ≤
      ∑ k : Fin N, (κ i k t * rePair zt i k + κ j k t * rePair zt j k) * (1 - rePair zt i j) := by
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ h1mr
    have hκik := (hκ_pos i k t ht.le).le; have hκjk := (hκ_pos j k t ht.le).le
    have hRik := hR_ge_δ t ht.le i k; have hRjk := hR_ge_δ t ht.le j k
    nlinarith
  have hpart1 : K t * (1 - rePair zt i j) ≤ (N : ℝ)⁻¹ * ∑ k : Fin N,
      (κ i k t * rePair zt i k + κ j k t * rePair zt j k) * (1 - rePair zt i j) := by
    calc K t * (1 - rePair zt i j)
        ≤ S t * (1 - rePair zt i j) := mul_le_mul_of_nonneg_right (min_le_left _ _) h1mr
      _ = (N : ℝ)⁻¹ * ∑ k : Fin N, (δ * (κ i k t + κ j k t)) * (1 - rePair zt i j) := by
          dsimp [S]; rw [mul_assoc, Finset.sum_mul]
      _ ≤ (N : ℝ)⁻¹ * ∑ k : Fin N,
            (κ i k t * rePair zt i k + κ j k t * rePair zt j k) * (1 - rePair zt i j) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hpart2 : K t * ((4 * μ * (N : ℝ))⁻¹ * ∑ k : Fin N, (κ i k t - κ j k t) ^ 2) ≤
      (γ / (2 * μ * (N : ℝ))) * ∑ k : Fin N, (κ i k t - κ j k t) ^ 2 := by
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hμ' : μ ≠ 0 := hμ.ne'
    have hsq_nn : 0 ≤ (4 * μ * (N : ℝ))⁻¹ * ∑ k : Fin N, (κ i k t - κ j k t) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hid : (2 * γ) * ((4 * μ * (N : ℝ))⁻¹ * ∑ k : Fin N, (κ i k t - κ j k t) ^ 2) =
        (γ / (2 * μ * (N : ℝ))) * ∑ k : Fin N, (κ i k t - κ j k t) ^ 2 := by field_simp; ring
    rw [← hid]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hsq_nn
  rw [lyapunovL_eq_rePair (μ := μ) (z := zt) (κ := fun a b ↦ κ a b t)
    (hnorm i t ht.le) (hnorm j t ht.le)]
  linarith

private lemma sl_antiHebbian_caseA {γ μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ)
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ antiHebbianLaw z κ)
    (hκ_pos : ∀ a b : Fin N, ∀ t ≥ 0, 0 < κ a b t)
    {K : ℝ → ℝ} {i j : Fin N}
    (hL_exp : ∀ t ≥ 0,
      lyapunovL μ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j ≤
        lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) i j *
          Real.exp (-∫ s in (0 : ℝ)..t, K s))
    (hdiv : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, K s) atTop atTop) :
    Tendsto (fun t ↦ ‖z i t - z j t‖) atTop (𝓝 0) ∧ Tendsto (κ i j) atTop (𝓝 0) := by
  rw [isSLSol_iff] at hsol
  obtain ⟨hz_cont, hκ_cont, _, hκ_deriv⟩ := hsol
  have hexp0 : Tendsto (fun t ↦ lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) i j *
      Real.exp (-∫ s in (0 : ℝ)..t, K s)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)).const_mul
      (lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) i j)
  have hL0_tend : Tendsto
      (fun t ↦ lyapunovL μ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0 ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      exact lyapunovL_nonneg hμ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hL_exp t ht
  have hsq_tend : Tendsto (fun t ↦ ‖z i t - z j t‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ ?_) (by simpa using hL0_tend.const_mul 2)
    have hle := pairDistSqHalf_le_lyapunovL hμ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j
    rw [pairDistSqHalf_apply] at hle; linarith
  have hnorm_tend : Tendsto (fun t ↦ ‖z i t - z j t‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tend.sqrt
  set f : ℝ → ℝ := fun t ↦ μ * ‖z i t - z j t‖ ^ 2
  have hf_cont : ContinuousOn f (Ici 0) :=
    continuousOn_const.mul ((continuous_pow 2).comp_continuousOn ((hz_cont i).sub (hz_cont j)).norm)
  refine ⟨hnorm_tend, damped_ode_tendsto_zero hγ (hκ_cont i j) (fun t ht ↦ (hκ_pos i j t ht).le)
    (fun t ht ↦ hκ_deriv i j t ht) hf_cont (by simpa [f] using hsq_tend.const_mul μ) fun t _ ↦ ?_⟩
  rw [antiHebbianLaw_apply]

private lemma sl_antiHebbian_caseB_deriv_kappa_uc [NeZero N] {γ μ Mκ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hMκ : 0 < Mκ)
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ antiHebbianLaw z κ) (hnorm : ∀ l : Fin N, ∀ t ≥ 0, ‖z l t‖ = 1)
    (hκ_pos : ∀ a b : Fin N, ∀ t ≥ 0, 0 < κ a b t) (hκ_ub : ∀ t ≥ 0, ∀ a b : Fin N, κ a b t ≤ Mκ)
    (i j : Fin N) :
    UniformContinuousOn (fun t ↦ -γ * κ i j t + μ * ‖z i t - z j t‖ ^ 2) (Ici 0) := by
  have hsol' := hsol; rw [isSLSol_iff] at hsol'; obtain ⟨hz_cont, hκ_cont, _, hκ_deriv⟩ := hsol'
  set g : ℝ → ℝ := fun t ↦ -γ * κ i j t + μ * ‖z i t - z j t‖ ^ 2
  have hg_cont : ContinuousOn g (Ici 0) := (continuousOn_const.mul (hκ_cont i j)).add
    (continuousOn_const.mul ((continuous_pow 2).comp_continuousOn
      ((hz_cont i).sub (hz_cont j)).norm))
  set Rterm : ℝ → Fin N → ℝ := fun t k ↦
    (κ i k t - κ j k t) * (rePair (fun l ↦ z l t) j k - rePair (fun l ↦ z l t) i k) +
      (κ i k t * rePair (fun l ↦ z l t) i k + κ j k t * rePair (fun l ↦ z l t) j k) *
        (1 - rePair (fun l ↦ z l t) i j)
  set Rderiv : ℝ → ℝ := fun t ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, Rterm t k
  have hg_deriv : ∀ t > 0, HasDerivAt g (-γ * g t - 2 * μ * Rderiv t) t := by
    intro t ht
    have hev : g =ᶠ[𝓝 t]
        ((fun s ↦ -γ * κ i j s) + fun s ↦ 2 * μ * (1 - rePair (fun l ↦ z l s) i j)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      change -γ * κ i j s + μ * ‖z i s - z j s‖ ^ 2 =
        -γ * κ i j s + 2 * μ * (1 - rePair (fun l ↦ z l s) i j)
      rw [norm_sub_sq_eq_of_norm_eq_one (hnorm i s hs.le) (hnorm j s hs.le), rePair_apply]; ring
    have hd1 : HasDerivAt (fun s ↦ -γ * κ i j s) (-γ * g t) t := by
      convert (hκ_deriv i j t ht).const_mul (-γ) using 1; simp [g, antiHebbianLaw_apply]
    have hd2 : HasDerivAt (fun s ↦ 2 * μ * (1 - rePair (fun l ↦ z l s) i j))
        (-(2 * μ * Rderiv t)) t := by
      convert ((hasDerivAt_rePair_sl hsol i j ht).const_sub 1).const_mul (2 * μ) using 1
      dsimp [Rderiv, Rterm]; ring
    exact ((hd1.add hd2).congr_of_eventuallyEq hev).congr_deriv (by ring)
  refine uniformContinuousOn_Ici_of_hasDerivAt_bdd
    (M := γ * (γ * Mκ + 4 * μ) + 2 * μ * (8 * Mκ)) (by positivity) hg_cont hg_deriv fun t ht ↦ ?_
  have hgt_abs : |g t| ≤ γ * Mκ + 4 * μ := by
    dsimp [g]; rw [abs_le]
    have hκt_pos := hκ_pos i j t ht.le; have hκt_ub := hκ_ub t ht.le i j
    have h0 : 0 ≤ ‖z i t - z j t‖ ^ 2 := sq_nonneg _
    have h4 := norm_sub_sq_le_four (hnorm i t ht.le) (hnorm j t ht.le)
    exact ⟨by nlinarith, by nlinarith⟩
  have hRd_abs : |Rderiv t| ≤ 8 * Mκ := by
    dsimp [Rderiv]; rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsum_le : |∑ k : Fin N, Rterm t k| ≤ (N : ℝ) * (8 * Mκ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ 8 * Mκ) fun k _ ↦ ?_).trans (by simp))
      dsimp [Rterm]
      set zt : Fin N → EuclideanSpace ℂ (Fin (d + 1)) := fun l ↦ z l t
      have hκik_p := (hκ_pos i k t ht.le).le; have hκjk_p := (hκ_pos j k t ht.le).le
      have hκik_u := hκ_ub t ht.le i k; have hκjk_u := hκ_ub t ht.le j k
      have hRjk := abs_le.mp (abs_rePair_le_one (z := zt) (hnorm j t ht.le) (hnorm k t ht.le))
      have hRik := abs_le.mp (abs_rePair_le_one (z := zt) (hnorm i t ht.le) (hnorm k t ht.le))
      have hRij := abs_le.mp (abs_rePair_le_one (z := zt) (hnorm i t ht.le) (hnorm j t ht.le))
      have hb1 : |(κ i k t - κ j k t) * (rePair zt j k - rePair zt i k)| ≤ 4 * Mκ := by
        rw [abs_mul]
        exact (mul_le_mul (b := 2 * Mκ) (d := 2) (abs_le.mpr ⟨by linarith, by linarith⟩)
          (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hb2 : |(κ i k t * rePair zt i k + κ j k t * rePair zt j k) *
          (1 - rePair zt i j)| ≤ 4 * Mκ := by
        rw [abs_mul]
        exact (mul_le_mul (b := 2 * Mκ) (d := 2) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
          (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact (abs_add_le _ _).trans (by linarith)
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp)
  have h1 : |-γ * g t - 2 * μ * Rderiv t| ≤ |-γ * g t| + |2 * μ * Rderiv t| := by
    simpa [sub_eq_add_neg] using abs_add_le (-γ * g t) (-(2 * μ * Rderiv t))
  have h2 : |-γ * g t| = γ * |g t| := by rw [abs_mul, abs_neg, abs_of_pos hγ]
  have h3 : |2 * μ * Rderiv t| = (2 * μ) * |Rderiv t| := by rw [abs_mul, abs_of_pos (by positivity)]
  nlinarith

private lemma sl_antiHebbian_caseB [NeZero N] {γ μ δ Mκ LK : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hδ : 0 < δ) (hMκ : 0 < Mκ)
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ antiHebbianLaw z κ) (hnorm : ∀ l : Fin N, ∀ t ≥ 0, ‖z l t‖ = 1)
    (hκ_pos : ∀ a b : Fin N, ∀ t ≥ 0, 0 < κ a b t) (hκ_ub : ∀ t ≥ 0, ∀ a b : Fin N, κ a b t ≤ Mκ)
    {i j : Fin N} (hκ_uc : UniformContinuousOn (κ i j) (Ici 0))
    (hK_cont : ContinuousOn
      (fun s ↦ min ((N : ℝ)⁻¹ * ∑ k : Fin N, δ * (κ i k s + κ j k s)) (2 * γ)) (Ici 0))
    (hK_le : ∀ t ≥ 0,
      ∫ s in (0 : ℝ)..t,
        min ((N : ℝ)⁻¹ * ∑ k : Fin N, δ * (κ i k s + κ j k s)) (2 * γ) ≤ LK) :
    Tendsto (fun t ↦ ‖z i t - z j t‖) atTop (𝓝 0) ∧ Tendsto (κ i j) atTop (𝓝 0) := by
  have hsol' := hsol; rw [isSLSol_iff] at hsol'; obtain ⟨hz_cont, hκ_cont, _, hκ_deriv⟩ := hsol'
  set S : ℝ → ℝ := fun s ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, δ * (κ i k s + κ j k s)
  set K : ℝ → ℝ := fun s ↦ min (S s) (2 * γ)
  set MS : ℝ := 2 * δ * Mκ
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  set C_int : ℝ := ((N : ℝ) / δ) * (MS / (2 * γ) + 1)
  have hC_int_pos : 0 < C_int := by positivity
  have hκ_le_K : ∀ s ≥ 0, κ i j s ≤ C_int * K s := by
    intro s hs
    have hS_nn : 0 ≤ S s := mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg hδ.le (add_nonneg (hκ_pos i k s hs).le (hκ_pos j k s hs).le))
    have hS_ub : S s ≤ MS := by
      dsimp [S, MS]
      have hsum_ub : ∑ k : Fin N, δ * (κ i k s + κ j k s) ≤ (N : ℝ) * (2 * δ * Mκ) :=
        (Finset.sum_le_sum (g := fun _ ↦ 2 * δ * Mκ) fun k _ ↦ by
          have h1 := hκ_ub s hs i k; have h2 := hκ_ub s hs j k; nlinarith).trans_eq (by simp)
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      exact (mul_le_mul_of_nonneg_left hsum_ub (by positivity)).trans_eq (by field_simp)
    have hS_le_K : S s ≤ (MS / (2 * γ) + 1) * K s := by
      by_cases hge : 2 * γ ≤ S s
      · rw [show K s = 2 * γ from min_eq_right hge]
        linarith [div_mul_cancel₀ MS (by positivity : (2 * γ) ≠ 0)]
      · push Not at hge; rw [show K s = S s from min_eq_left hge.le]
        linarith [mul_nonneg (by positivity : 0 ≤ MS / (2 * γ)) hS_nn]
    have hκ_le_S : κ i j s ≤ ((N : ℝ) / δ) * S s := by
      have hsingle : δ * (κ i j s + κ j j s) ≤ ∑ k : Fin N, δ * (κ i k s + κ j k s) :=
        Finset.single_le_sum (fun k _ ↦
          mul_nonneg hδ.le (add_nonneg (hκ_pos i k s hs).le (hκ_pos j k s hs).le))
          (Finset.mem_univ j)
      have h1 : δ * κ i j s ≤ (N : ℝ) * S s := by
        dsimp [S]; rw [mul_inv_cancel_left₀ hN_pos.ne']; nlinarith [(hκ_pos j j s hs).le]
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
    exact hκ_le_S.trans ((mul_le_mul_of_nonneg_left hS_le_K (by positivity)).trans_eq
      (by dsimp [C_int]; ring))
  have hint_κ_bdd : ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, κ i j s ≤ C_int * LK := by
    intro t ht
    have hint1 : IntervalIntegrable (κ i j) volume 0 t :=
      ((hκ_cont i j).mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s ↦ C_int * K s) volume 0 t :=
      ((continuousOn_const.mul hK_cont).mono
        (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on ht hint1 hint2 fun s hs ↦ hκ_le_K s hs.1
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (hK_le t ht) hC_int_pos.le)
  have hκ_int_conv : ∃ Lκ : ℝ, Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, κ i j s) atTop (𝓝 Lκ) := by
    rcases tendsto_integral_atTop_or_exists_tendsto (hκ_cont i j)
        (fun t ht ↦ (hκ_pos i j t ht).le) with hdiv | ⟨Lκ, _, _, hconv⟩
    · exfalso
      obtain ⟨T, hT⟩ := (tendsto_atTop.mp hdiv (C_int * LK + 1)).exists_forall_of_atTop
      linarith [hint_κ_bdd (max T 0) (le_max_right T 0), hT (max T 0) (le_max_left T 0)]
    · exact ⟨Lκ, hconv⟩
  have hκ_tend0 : Tendsto (κ i j) atTop (𝓝 0) := barbalat_lemma hκ_uc hκ_int_conv
  set g : ℝ → ℝ := fun t ↦ -γ * κ i j t + μ * ‖z i t - z j t‖ ^ 2
  have hg_cont : ContinuousOn g (Ici 0) := (continuousOn_const.mul (hκ_cont i j)).add
    (continuousOn_const.mul ((continuous_pow 2).comp_continuousOn
      ((hz_cont i).sub (hz_cont j)).norm))
  have hg_ftc : ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, g s = κ i j t - κ i j 0 := fun t ht ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      ((hκ_cont i j).mono Icc_subset_Ici_self)
      (fun s hs ↦ by convert hκ_deriv i j s hs.1 using 1; simp [g, antiHebbianLaw_apply])
      ((hg_cont.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
  have hg_int_tend : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, g s) atTop (𝓝 (-κ i j 0)) := by
    refine (by simpa using hκ_tend0.sub_const (κ i j 0) :
      Tendsto (fun t ↦ κ i j t - κ i j 0) atTop (𝓝 (-κ i j 0))).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hg_ftc t ht).symm
  have hg_tend0 : Tendsto g atTop (𝓝 0) :=
    barbalat_lemma (sl_antiHebbian_caseB_deriv_kappa_uc hγ hμ hMκ hsol hnorm hκ_pos hκ_ub i j)
      ⟨-κ i j 0, hg_int_tend⟩
  have hsq_tend0 : Tendsto (fun t ↦ ‖z i t - z j t‖ ^ 2) atTop (𝓝 0) := by
    have hmul_tend0 : Tendsto (fun t ↦ g t + γ * κ i j t) atTop (𝓝 0) := by
      simpa using hg_tend0.add (hκ_tend0.const_mul γ)
    have heq : (fun t ↦ ‖z i t - z j t‖ ^ 2) = fun t ↦ μ⁻¹ * (g t + γ * κ i j t) := by
      ext t; dsimp [g]; have hμ' : μ ≠ 0 := hμ.ne'; field_simp; ring
    rw [heq]; simpa using hmul_tend0.const_mul μ⁻¹
  exact ⟨by simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tend0.sqrt, hκ_tend0⟩

/-- Asymptotic complete state aggregation and vanishing of all adaptive coupling gains for
classical unit-sphere solutions of the Stuart–Landau reduced system under the anti-Hebbian
coupling law when `\max_{i,j} \mathcal{L}_{ij}(0) < 1` and `\kappa_{ij}(0) > 0`. -/
theorem sl_antiHebbian_complete_aggregation [NeZero N] {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ antiHebbianLaw z κ) (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hκ0 : ∀ i j : Fin N, 0 < κ i j 0)
    (hL0 : Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin N × Fin N ↦ lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) p.1 p.2) < 1) :
    (∀ i j : Fin N,
      Tendsto (fun t ↦ ‖z i t - z j t‖) atTop (𝓝 0) ∧ Tendsto (κ i j) atTop (𝓝 0)) ∧
      CompleteAggregation z := by
  have hnorm := norm_eq_one_of_isSLSol hsol hz0
  have h43 := sl_antiHebbian_rePair_pos_and_lyapunovL_antitone hγ.le hμ hsol hz0 hκ0 hL0
  have hL_le := sl_antiHebbian_lyapunovL_le_init hγ.le hμ hsol hz0 hκ0 hL0
  have hκ_pos : ∀ a b : Fin N, ∀ t ≥ 0, 0 < κ a b t := fun a b t ht ↦ (h43.1 t ht a b).2
  obtain ⟨hκ_ub, hκ_uc⟩ := sl_antiHebbian_kappa_upper_and_uc hγ hμ hsol hz0 hκ0
  have hMκ : 0 < (Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦ κ p.1 p.2 0) +
      4 * μ / γ := lt_of_lt_of_le (hκ_pos 0 0 0 le_rfl) (hκ_ub 0 le_rfl 0 0)
  have hsol' := hsol; rw [isSLSol_iff] at hsol'; obtain ⟨_, hκ_cont, _, _⟩ := hsol'
  set Lmax0 : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin N × Fin N ↦ lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) p.1 p.2)
  set δ : ℝ := 1 - Lmax0
  have hδ_pos : 0 < δ := sub_pos.mpr hL0
  have hR_ge_δ : ∀ t ≥ 0, ∀ a b : Fin N, δ ≤ rePair (fun l ↦ z l t) a b := fun t ht a b ↦ by
    have h1 := one_sub_rePair_le_lyapunovL hμ (z := fun l ↦ z l t) (κ := fun u v ↦ κ u v t)
      (hnorm a t ht) (hnorm b t ht)
    have h3 : lyapunovL μ (fun l ↦ z l 0) (fun u v ↦ κ u v 0) a b ≤ Lmax0 := Finset.le_sup'
      (f := fun p : Fin N × Fin N ↦ lyapunovL μ (fun l ↦ z l 0) (fun u v ↦ κ u v 0) p.1 p.2)
      (Finset.mem_univ (a, b))
    dsimp [δ]; linarith [hL_le t ht a b]
  have hpair : ∀ i j : Fin N,
      Tendsto (fun t ↦ ‖z i t - z j t‖) atTop (𝓝 0) ∧ Tendsto (κ i j) atTop (𝓝 0) := by
    intro i j
    set K : ℝ → ℝ := fun t ↦ min ((N : ℝ)⁻¹ * ∑ k : Fin N, δ * (κ i k t + κ j k t)) (2 * γ)
    have hK_cont : ContinuousOn K (Ici 0) :=
      (continuousOn_const.mul (continuousOn_finset_sum_real Finset.univ fun k _ ↦
        continuousOn_const.mul ((hκ_cont i k).add (hκ_cont j k)))).inf continuousOn_const
    have hK_nn : ∀ t ≥ 0, 0 ≤ K t := fun t ht ↦
      le_min (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
        mul_nonneg hδ_pos.le (add_nonneg (hκ_pos i k t ht).le (hκ_pos j k t ht).le)))
        (by positivity)
    have hL_exp := sl_antiHebbian_lyapunovL_exp_neg_integral hγ hμ hsol hz0 hnorm hκ_pos hR_ge_δ
      hK_cont
    rcases tendsto_integral_atTop_or_exists_tendsto hK_cont hK_nn with hdiv | ⟨LK, _, hK_le, _⟩
    · exact sl_antiHebbian_caseA hγ hμ hsol hκ_pos hL_exp hdiv
    · exact sl_antiHebbian_caseB hγ hμ hδ_pos hMκ hsol hnorm hκ_pos hκ_ub (hκ_uc i j) hK_cont hK_le
  exact ⟨hpair, (completeAggregation_iff_forall z).mpr fun i j ↦ (hpair i j).1⟩

end AntiHebbianCompleteAggregation

section AntiHebbianNonVacuity

private noncomputable def witnessVec0 : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℂ), 0]

private noncomputable def witnessVec1 : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(4 / 5 : ℂ), (3 / 5 : ℂ) * Complex.I]

private lemma norm_witnessVec0 : ‖witnessVec0‖ = 1 := by
  have hsq : ‖witnessVec0‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [witnessVec0]
  nlinarith [norm_nonneg witnessVec0]

private lemma norm_witnessVec1 : ‖witnessVec1‖ = 1 := by
  have hsq : ‖witnessVec1‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [witnessVec1, Complex.norm_I]; norm_num
  nlinarith [norm_nonneg witnessVec1]

private lemma rePair_witness :
    rePair (![witnessVec0, witnessVec1] : Fin 2 → EuclideanSpace ℂ (Fin 2)) 0 1 = 4 / 5 := by
  rw [rePair_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [witnessVec0, witnessVec1]

/-- Non-degenerate `N = 2, d = 1` global classical trajectory of the anti-Hebbian Stuart–Landau
system with distinct complex initial states (`z 0 0 \ne z 1 0`, nonzero imaginary coordinate) and
asymmetric initial coupling gains (`\kappa 0 1 0 \ne \kappa 1 0 0`) satisfying all hypotheses and
conclusions of `sl_antiHebbian_complete_aggregation`. -/
theorem exists_sl_antiHebbian_witness :
    ∃ (z : Fin 2 → ℝ → EuclideanSpace ℂ (Fin 2)) (κ : Fin 2 → Fin 2 → ℝ → ℝ),
      IsSLSol 1 1 antiHebbianLaw z κ ∧ (∀ j : Fin 2, ‖z j 0‖ = 1) ∧
      z 0 0 ≠ z 1 0 ∧ (z 1 0 1).im ≠ 0 ∧
      (∀ i j : Fin 2, 0 < κ i j 0) ∧ κ 0 1 0 ≠ κ 1 0 0 ∧
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin 2 × Fin 2 ↦ lyapunovL 1 (fun l ↦ z l 0) (fun a b ↦ κ a b 0) p.1 p.2) < 1 ∧
      CompleteAggregation z ∧ (∀ i j : Fin 2, Tendsto (κ i j) atTop (𝓝 0)) := by
  let z0 : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![witnessVec0, witnessVec1]
  let κ0 : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 2 else 1
  have hz0_norm : ∀ j : Fin 2, ‖z0 j‖ = 1 := fun j ↦ by
    fin_cases j
    · exact norm_witnessVec0
    · exact norm_witnessVec1
  obtain ⟨z, κ, hsol, hz_init, hκ_init⟩ :=
    exists_isSLSol_antiHebbian (N := 2) (d := 1) one_pos one_pos z0 hz0_norm κ0
  have hz0_eq : (fun l ↦ z l 0) = z0 := funext hz_init
  have hκ0_eq : (fun a b ↦ κ a b 0) = κ0 := funext fun a ↦ funext fun b ↦ hκ_init a b
  have hz_unit : ∀ j : Fin 2, ‖z j 0‖ = 1 := fun j ↦ by rw [hz_init j]; exact hz0_norm j
  have hκ_pos : ∀ i j : Fin 2, 0 < κ i j 0 := fun i j ↦ by
    rw [hκ_init i j]; dsimp [κ0]; split_ifs <;> norm_num
  have hL0 : Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin 2 × Fin 2 ↦ lyapunovL 1 (fun l ↦ z l 0) (fun a b ↦ κ a b 0) p.1 p.2) < 1 := by
    rw [hz0_eq, hκ0_eq, Finset.sup'_lt_iff]
    rintro ⟨i, j⟩ _
    rw [lyapunovL_eq_rePair (μ := 1) (z := z0) (κ := κ0) (hz0_norm i) (hz0_norm j),
      Fin.sum_univ_two]
    have hR00 : rePair z0 0 0 = 1 := rePair_self_of_norm_eq_one (z := z0) (hz0_norm 0)
    have hR11 : rePair z0 1 1 = 1 := rePair_self_of_norm_eq_one (z := z0) (hz0_norm 1)
    have hR01 : rePair z0 0 1 = 4 / 5 := rePair_witness
    have hR10 : rePair z0 1 0 = 4 / 5 := (rePair_symm z0 1 0).trans hR01
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, hR00, hR11, hR01, hR10, κ0] <;> norm_num
  have hagg := sl_antiHebbian_complete_aggregation one_pos one_pos hsol hz_unit hκ_pos hL0
  refine ⟨z, κ, hsol, hz_unit, ?_, ?_, hκ_pos, ?_, hL0, hagg.2, fun i j ↦ (hagg.1 i j).2⟩
  · rw [hz_init 0, hz_init 1]; intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v 0).re) heq
    dsimp [z0, witnessVec0, witnessVec1] at h0; norm_num at h0
  · rw [hz_init 1]; simp [z0, witnessVec1]
  · rw [hκ_init 0 1, hκ_init 1 0]; dsimp [κ0]; norm_num

end AntiHebbianNonVacuity

end Papers.arxiv_2101_03450

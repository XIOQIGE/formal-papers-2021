module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Zhang, Aidin Ferdowsi, Walid Saad,
   "Distributed Generative Adversarial Networks for mmWaveChannel Modeling in Wireless UAV
   Networks", arXiv:2102.10836 (v1), https://arxiv.org/abs/2102.10836. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2102_10836.DistributedGAN
import Mathlib.Topology.Algebra.Order.Field

/-!
# Directed Ring Equilibrium, 4-UAV Counterexample, Large-Sharing Limit, and Ring Nash Equilibrium

Formalizes the closed-form directed-ring equilibrium analysis of Section IV-B (lines 438–440) and
the 4-UAV disjoint-region setting of Section V (line 482) of `arXiv:2102.10836v1` under standard
Lean axioms:

1. **Closed-form cyclic equilibrium weights and distribution**: `ringEquilibriumWeight`,
   `ringEquilibriumDist`, positivity, integrability, probability conservation, fixed-point
   existence (`ringEquilibriumDist_fixed_point`, `ringEquilibriumDist_fixed_point_eta_one`),
   uniqueness (`eq_ringEquilibriumDist_of_fixed_point`), support coverage
   (`ringEquilibriumDist_pos_iff_globalDist_pos`), average conservation
   (`avg_ringEquilibriumDist_eq_globalDist`), and pointwise consensus characterization
   (`ringEquilibriumDist_eq_globalDist_iff`).
2. **4-UAV counterexample to the finite-$\eta$ consensus claim**:
   `counterexample_ringEquilibriumDist_ne_globalChannelDist_fin4` (disjoint regions, $8/15 \ne 1/4$
   at $\eta = 1$) and `counterexample_ringEquilibriumDist_ne_globalChannelDist_pos_fin4` (strictly
   positive densities, $47/120 \ne 1/4$ at $\eta = 1$).
3. **Sharp repair ($\eta \to +\infty$ consensus limit)**: `tendsto_ringEquilibriumWeight_atTop` and
   `tendsto_ringEquilibriumDist_atTop` prove that every UAV's ring equilibrium generator density
   converges pointwise to `globalChannelDist` as $\eta \to +\infty$.
4. **Canonical directed ring digraph and Nash equilibrium**: `ringDigraph`,
   `inNeighbors_ringDigraph`, `mixtureDist_ringDigraph`, and
   `isNashEquilibriumOn_ringDistributedGANGame`.
-/

public section

namespace Papers.arxiv_2102_10836

open Filter Finset MeasureTheory
open scoped Topology

/-! ### Closed-Form Ring Equilibrium Weights and Distribution -/

section RingEquilibrium

/-- The cyclic geometric weight
$w_d(\eta, I) = \frac{\eta^d (1 + \eta)^{I - 1 - d}}{(1 + \eta)^I - \eta^I}$ assigned to the
$d$-hop predecessor's local channel distribution $f_{i - d}$ in the equilibrium generator
distribution on a directed ring of $I$ UAVs. -/
noncomputable def ringEquilibriumWeight (I : ℕ) (eta : ℝ) (d : ℕ) : ℝ :=
  (eta ^ d * (1 + eta) ^ (I - 1 - d)) / ((1 + eta) ^ I - eta ^ I)

/-- Definitional unfolding of `ringEquilibriumWeight`. -/
lemma ringEquilibriumWeight_def (I : ℕ) (eta : ℝ) (d : ℕ) :
    ringEquilibriumWeight I eta d =
      (eta ^ d * (1 + eta) ^ (I - 1 - d)) / ((1 + eta) ^ I - eta ^ I) := by
  rfl

/-- For $I \ge 1$ and $\eta > 0$, $(1 + \eta)^I - \eta^I > 0$. -/
theorem ringEquilibriumDenom_pos {I : ℕ} [NeZero I] {eta : ℝ} (heta : 0 < eta) :
    0 < (1 + eta) ^ I - eta ^ I :=
  sub_pos.mpr (pow_lt_pow_left₀ (by linarith) heta.le (NeZero.ne I))

/-- For $I \ge 1$ and $\eta > 0$, every cyclic weight `ringEquilibriumWeight I eta d` is strictly
positive. -/
theorem ringEquilibriumWeight_pos {I : ℕ} [NeZero I] {eta : ℝ} (heta : 0 < eta) (d : ℕ) :
    0 < ringEquilibriumWeight I eta d := by
  rw [ringEquilibriumWeight_def]
  exact div_pos (mul_pos (pow_pos heta d) (pow_pos (by linarith) _))
    (ringEquilibriumDenom_pos heta)

/-- **Algebraic identity**:
$\sum_{d=0}^{I-1} \eta^d (1 + \eta)^{I - 1 - d} = (1 + \eta)^I - \eta^I$. -/
theorem sum_pow_mul_pow_eq_sub (I : ℕ) (eta : ℝ) :
    (∑ d ∈ Finset.range I, eta ^ d * (1 + eta) ^ (I - 1 - d)) =
      (1 + eta) ^ I - eta ^ I := by
  have htel :
      ∀ d ∈ Finset.range I,
        eta ^ d * (1 + eta) ^ (I - 1 - d) =
          eta ^ d * (1 + eta) ^ (I - d) - eta ^ (d + 1) * (1 + eta) ^ (I - (d + 1)) := by
    intro d hd
    have hlt : d < I := Finset.mem_range.mp hd
    have hsub : I - d = (I - 1 - d) + 1 := by omega
    have hsub2 : I - (d + 1) = I - 1 - d := by omega
    rw [hsub, hsub2, pow_succ, pow_succ]
    ring
  rw [Finset.sum_congr rfl htel,
    Finset.sum_range_sub' (fun d ↦ eta ^ d * (1 + eta) ^ (I - d)) I]
  simp

/-- **Partition of unity for the cyclic ring equilibrium weights**:
$\sum_{d=0}^{I-1} w_d(\eta, I) = 1$. -/
theorem sum_ringEquilibriumWeight_eq_one {I : ℕ} [NeZero I] {eta : ℝ} (heta : 0 < eta) :
    ∑ d ∈ Finset.range I, ringEquilibriumWeight I eta d = 1 := by
  simp only [ringEquilibriumWeight_def, ← Finset.sum_div, sum_pow_mul_pow_eq_sub]
  exact div_self (ringEquilibriumDenom_pos heta).ne'

/-- The unique equilibrium generator distribution
$${f^g_i}^*(x) = \sum_{d=0}^{I-1} \frac{\eta^d (1 + \eta)^{I - 1 - d}}{(1 + \eta)^I - \eta^I}
  f_{i - d}(x)$$
of UAV $i \in \mathrm{ZMod}\ I$ on a directed ring of $I$ UAVs. -/
noncomputable def ringEquilibriumDist {Ω : Type*} (I : ℕ) (eta : ℝ)
    (f : ZMod I → Ω → ℝ) (i : ZMod I) (x : Ω) : ℝ :=
  ∑ d ∈ Finset.range I, ringEquilibriumWeight I eta d * f (i - (d : ZMod I)) x

/-- Definitional unfolding of `ringEquilibriumDist`. -/
lemma ringEquilibriumDist_def {Ω : Type*} (I : ℕ) (eta : ℝ)
    (f : ZMod I → Ω → ℝ) (i : ZMod I) (x : Ω) :
    ringEquilibriumDist I eta f i x =
      ∑ d ∈ Finset.range I, ringEquilibriumWeight I eta d * f (i - (d : ZMod I)) x := by
  rfl

/-- Strict positivity of `ringEquilibriumDist` from strictly positive local densities. -/
theorem ringEquilibriumDist_pos {Ω : Type*} (I : ℕ) [NeZero I] {eta : ℝ} (heta : 0 < eta)
    {f : ZMod I → Ω → ℝ} (hf_pos : ∀ k x, 0 < f k x) (i : ZMod I) (x : Ω) :
    0 < ringEquilibriumDist I eta f i x := by
  rw [ringEquilibriumDist_def]
  exact Finset.sum_pos
    (fun d _ ↦ mul_pos (ringEquilibriumWeight_pos heta d) (hf_pos _ x))
    (Finset.nonempty_range_iff.mpr (NeZero.ne I))

private lemma integrable_and_integral_weighted_sum_nat {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (w : ℕ → ℝ) {g : ℕ → Ω → ℝ} (s : Finset ℕ)
    (hint : ∀ d ∈ s, Integrable (g d) μ) :
    Integrable (fun x ↦ ∑ d ∈ s, w d * g d x) μ ∧
      (∫ x, (∑ d ∈ s, w d * g d x) ∂μ) = ∑ d ∈ s, w d * ∫ x, g d x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert d s hd ih =>
    obtain ⟨ih_i, ih_e⟩ := ih fun k hk ↦ hint k (Finset.mem_insert_of_mem hk)
    have hd_i := (hint d (Finset.mem_insert_self d s)).const_mul (w d)
    simp only [Finset.sum_insert hd]
    exact ⟨hd_i.add ih_i, by rw [integral_add hd_i ih_i, integral_const_mul, ih_e]⟩

/-- Integrability of `ringEquilibriumDist` from integrable local densities. -/
theorem integrable_ringEquilibriumDist {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : ℕ) (eta : ℝ) {f : ZMod I → Ω → ℝ} (hf_int : ∀ k, Integrable (f k) μ) (i : ZMod I) :
    Integrable (ringEquilibriumDist I eta f i) μ := by
  have hEq : ringEquilibriumDist I eta f i = fun x ↦
      ∑ d ∈ Finset.range I, ringEquilibriumWeight I eta d * f (i - (d : ZMod I)) x :=
    funext fun x ↦ ringEquilibriumDist_def I eta f i x
  rw [hEq]
  exact (integrable_and_integral_weighted_sum_nat μ (ringEquilibriumWeight I eta)
    (g := fun d x ↦ f (i - (d : ZMod I)) x) (Finset.range I) (fun d _ ↦ hf_int _)).1

/-- **Probability conservation**: $\int_\Omega {f^g_i}^*(x)\,d\mu(x) = 1$ for integrable
unit-integral local channel densities $f_k$. -/
theorem integral_ringEquilibriumDist_eq_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : ℕ) [NeZero I] {eta : ℝ} (heta : 0 < eta) {f : ZMod I → Ω → ℝ}
    (hf_int : ∀ k, Integrable (f k) μ) (hf_one : ∀ k, ∫ x, f k x ∂μ = 1) (i : ZMod I) :
    ∫ x, ringEquilibriumDist I eta f i x ∂μ = 1 := by
  simp_rw [ringEquilibriumDist_def]
  rw [(integrable_and_integral_weighted_sum_nat μ (ringEquilibriumWeight I eta)
    (g := fun d x ↦ f (i - (d : ZMod I)) x) (Finset.range I) (fun d _ ↦ hf_int _)).2]
  simp_rw [hf_one, mul_one]
  exact sum_ringEquilibriumWeight_eq_one heta

/-- **Ring equilibrium fixed-point theorem**: on a directed ring of $I \ge 1$ UAVs where each
UAV $i$ receives generated samples from its predecessor $i - 1$, `ringEquilibriumDist` satisfies
$${f^g_i}^*(x) = \frac{f_i(x) + \eta {f^g_{i - 1}}^*(x)}{1 + \eta}.$$ -/
theorem ringEquilibriumDist_fixed_point {Ω : Type*} (I : ℕ) [NeZero I] {eta : ℝ}
    (heta : 0 < eta) (f : ZMod I → Ω → ℝ) (i : ZMod I) (x : Ω) :
    ringEquilibriumDist I eta f i x =
      (f i x + eta * ringEquilibriumDist I eta f (i - 1) x) / (1 + eta) := by
  obtain ⟨m, rfl⟩ : ∃ m, I = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne I)
  have hden : (1 + eta) ^ (m + 1) - eta ^ (m + 1) ≠ 0 := (ringEquilibriumDenom_pos heta).ne'
  have h1eta : 1 + eta ≠ 0 := by linarith
  let term : ℕ → ZMod (m + 1) → ℝ := fun d j ↦
    eta ^ d * (1 + eta) ^ (m - d) * f (j - (d : ZMod (m + 1))) x
  have hSi :
      ringEquilibriumDist (m + 1) eta f i x =
        (∑ d ∈ Finset.range (m + 1), term d i) / ((1 + eta) ^ (m + 1) - eta ^ (m + 1)) := by
    simp only [ringEquilibriumDist_def, ringEquilibriumWeight_def, ← Finset.sum_div,
      Nat.add_sub_cancel, div_mul_eq_mul_div, term]
  have hSim1 :
      ringEquilibriumDist (m + 1) eta f (i - 1) x =
        (∑ d ∈ Finset.range (m + 1), term d (i - 1)) /
          ((1 + eta) ^ (m + 1) - eta ^ (m + 1)) := by
    simp only [ringEquilibriumDist_def, ringEquilibriumWeight_def, ← Finset.sum_div,
      Nat.add_sub_cancel, div_mul_eq_mul_div, term]
  have hrel :
      (1 + eta) * (∑ d ∈ Finset.range (m + 1), term d i) -
          eta * (∑ d ∈ Finset.range (m + 1), term d (i - 1)) =
        ((1 + eta) ^ (m + 1) - eta ^ (m + 1)) * f i x := by
    rw [Finset.sum_range_succ' (fun d ↦ term d i) m,
      Finset.sum_range_succ (fun d ↦ term d (i - 1)) m,
      mul_add, mul_add]
    have hmid :
        (1 + eta) * (∑ k ∈ Finset.range m, term (k + 1) i) =
          eta * (∑ k ∈ Finset.range m, term k (i - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : k < m := Finset.mem_range.mp hk
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      have hidx : i - ((k + 1 : ℕ) : ZMod (m + 1)) = i - 1 - (k : ZMod (m + 1)) := by
        push_cast
        ring
      dsimp only [term]
      rw [hidx, pow_succ eta k, hsub, pow_succ (1 + eta) (m - (k + 1))]
      ring
    have h0 : (1 + eta) * term 0 i = (1 + eta) ^ (m + 1) * f i x := by
      dsimp only [term]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.cast_zero, sub_zero, pow_succ']
      ring
    have hm : eta * term m (i - 1) = eta ^ (m + 1) * f i x := by
      dsimp only [term]
      have hidx : i - 1 - (m : ZMod (m + 1)) = i := by
        have hzero : ((m + 1 : ℕ) : ZMod (m + 1)) = 0 := ZMod.natCast_self (m + 1)
        push_cast at hzero
        calc
          i - 1 - (m : ZMod (m + 1)) = i - ((m : ZMod (m + 1)) + 1) := by ring
          _ = i - 0 := by rw [hzero]
          _ = i := sub_zero i
      rw [Nat.sub_self, pow_zero, mul_one, hidx, ← mul_assoc, ← pow_succ']
    linarith
  rw [hSi, hSim1, eq_div_iff h1eta]
  calc
    (∑ d ∈ Finset.range (m + 1), term d i) / ((1 + eta) ^ (m + 1) - eta ^ (m + 1)) * (1 + eta)
      = ((1 + eta) * ∑ d ∈ Finset.range (m + 1), term d i) /
          ((1 + eta) ^ (m + 1) - eta ^ (m + 1)) := by ring
    _ = (((1 + eta) ^ (m + 1) - eta ^ (m + 1)) * f i x +
          eta * ∑ d ∈ Finset.range (m + 1), term d (i - 1)) /
          ((1 + eta) ^ (m + 1) - eta ^ (m + 1)) := by
        congr 1
        linarith
    _ = f i x + eta * ((∑ d ∈ Finset.range (m + 1), term d (i - 1)) /
          ((1 + eta) ^ (m + 1) - eta ^ (m + 1))) := by
        rw [add_div, mul_div_cancel_left₀ _ hden, mul_div_assoc]

/-- At $\eta = 1$, `ringEquilibriumDist` satisfies the midpoint ring fixed-point equation
${f^g_i}^*(x) = \frac{f_i(x) + {f^g_{i - 1}}^*(x)}{2}$. -/
theorem ringEquilibriumDist_fixed_point_eta_one {Ω : Type*} (I : ℕ) [NeZero I]
    (f : ZMod I → Ω → ℝ) (i : ZMod I) (x : Ω) :
    ringEquilibriumDist I 1 f i x =
      (f i x + ringEquilibriumDist I 1 f (i - 1) x) / 2 := by
  have h := ringEquilibriumDist_fixed_point I one_pos f i x
  linarith

/-- **Uniqueness of the ring equilibrium generator distribution**:
any generator distribution profile $g : \mathrm{ZMod}\ I \to \Omega \to \mathbb{R}$ satisfying
$g_i(x) = \frac{f_i(x) + \eta g_{i - 1}(x)}{1 + \eta}$ for all $i \in \mathrm{ZMod}\ I$ coincides
with `ringEquilibriumDist I eta f`. -/
theorem eq_ringEquilibriumDist_of_fixed_point {Ω : Type*} (I : ℕ) [NeZero I] {eta : ℝ}
    (heta : 0 < eta) {f g : ZMod I → Ω → ℝ}
    (hg : ∀ i x, g i x = (f i x + eta * g (i - 1) x) / (1 + eta)) (i : ZMod I) (x : Ω) :
    g i x = ringEquilibriumDist I eta f i x := by
  have h1eta : 1 + eta ≠ 0 := by linarith
  have hden : (1 + eta) ^ I - eta ^ I ≠ 0 := (ringEquilibriumDenom_pos heta).ne'
  have hstep : ∀ j : ZMod I, f j x = (1 + eta) * g j x - eta * g (j - 1) x := fun j ↦ by
    have h := (eq_div_iff h1eta).mp (hg j x)
    linarith
  have htel :
      ∀ d ∈ Finset.range I,
        (eta ^ d * (1 + eta) ^ (I - 1 - d)) * f (i - (d : ZMod I)) x =
          eta ^ d * (1 + eta) ^ (I - d) * g (i - (d : ZMod I)) x -
            eta ^ (d + 1) * (1 + eta) ^ (I - (d + 1)) * g (i - ((d + 1 : ℕ) : ZMod I)) x := by
    intro d hd
    have hlt : d < I := Finset.mem_range.mp hd
    have hsub1 : I - d = (I - 1 - d) + 1 := by omega
    have hsub2 : I - (d + 1) = I - 1 - d := by omega
    have hidx : i - ((d + 1 : ℕ) : ZMod I) = i - (d : ZMod I) - 1 := by
      push_cast
      ring
    rw [hstep (i - (d : ZMod I)), hidx, hsub1, hsub2, pow_succ (1 + eta), pow_succ eta]
    ring
  rw [ringEquilibriumDist_def]
  simp only [ringEquilibriumWeight_def, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [Finset.sum_congr rfl htel,
    Finset.sum_range_sub'
      (fun d ↦ eta ^ d * (1 + eta) ^ (I - d) * g (i - (d : ZMod I)) x) I]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.cast_zero, sub_zero, Nat.sub_self, mul_one,
    ZMod.natCast_self]
  rw [show (1 + eta) ^ I * g i x - eta ^ I * g i x = ((1 + eta) ^ I - eta ^ I) * g i x by ring,
    mul_div_cancel_left₀ _ hden]

/-- The global channel distribution $f(x) = \frac{1}{I} \sum_{i \in \mathrm{ZMod}\ I} f_i(x)$ on a
homogeneous network of $I \ge 1$ UAVs. -/
noncomputable def globalChannelDist {Ω : Type*} (I : ℕ) [NeZero I]
    (f : ZMod I → Ω → ℝ) (x : Ω) : ℝ :=
  (∑ i : ZMod I, f i x) / (I : ℝ)

/-- Definitional unfolding of `globalChannelDist`. -/
lemma globalChannelDist_def {Ω : Type*} (I : ℕ) [NeZero I] (f : ZMod I → Ω → ℝ) (x : Ω) :
    globalChannelDist I f x = (∑ i : ZMod I, f i x) / (I : ℝ) := by
  rfl

/-- **Full support coverage of the ring equilibrium generator distribution**:
when the local channel densities $f_k$ are nonnegative, for every UAV $i \in \mathrm{ZMod}\ I$,
${f^g_i}^*(x) > 0$ holds if and only if the global channel distribution satisfies $f(x) > 0$. -/
theorem ringEquilibriumDist_pos_iff_globalDist_pos {Ω : Type*} (I : ℕ) [NeZero I] {eta : ℝ}
    (heta : 0 < eta) {f : ZMod I → Ω → ℝ} (hf : ∀ k x, 0 ≤ f k x) (i : ZMod I) (x : Ω) :
    0 < ringEquilibriumDist I eta f i x ↔ 0 < globalChannelDist I f x := by
  have hIpos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne I))
  rw [ringEquilibriumDist_def, globalChannelDist_def, div_pos_iff_of_pos_right hIpos,
    Finset.sum_pos_iff_of_nonneg fun d _ ↦
      mul_nonneg (ringEquilibriumWeight_pos heta d).le (hf _ x),
    Finset.sum_pos_iff_of_nonneg fun k _ ↦ hf k x]
  refine ⟨fun ⟨d, _, hd⟩ ↦ ⟨i - (d : ZMod I), Finset.mem_univ _,
    pos_of_mul_pos_right hd (ringEquilibriumWeight_pos heta d).le⟩, fun ⟨k, _, hk⟩ ↦ ?_⟩
  refine ⟨(i - k).val, Finset.mem_range.mpr (ZMod.val_lt (i - k)), ?_⟩
  rw [ZMod.natCast_zmod_val, sub_sub_cancel]
  exact mul_pos (ringEquilibriumWeight_pos heta _) hk

/-- **Network-wide average conservation at the ring equilibrium**:
averaging the equilibrium generator distributions ${f^g_i}^*$ across all $I$ UAVs recovers the
global channel distribution $f(x) = \frac{1}{I} \sum_{i=1}^I f_i(x)$ exactly. -/
theorem avg_ringEquilibriumDist_eq_globalDist {Ω : Type*} (I : ℕ) [NeZero I] {eta : ℝ}
    (heta : 0 < eta) (f : ZMod I → Ω → ℝ) (x : Ω) :
    (∑ i : ZMod I, ringEquilibriumDist I eta f i x) / (I : ℝ) = globalChannelDist I f x := by
  have hsum : (∑ i : ZMod I, ringEquilibriumDist I eta f i x) = ∑ i : ZMod I, f i x := by
    simp only [ringEquilibriumDist_def]
    rw [Finset.sum_comm]
    have hshift :
        ∀ d : ℕ,
          (∑ i : ZMod I, ringEquilibriumWeight I eta d * f (i - (d : ZMod I)) x) =
            ringEquilibriumWeight I eta d * (∑ i : ZMod I, f i x) := fun d ↦ by
      rw [← Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp (Equiv.subRight (d : ZMod I)) (fun k ↦ f k x)
    simp only [hshift, ← Finset.sum_mul, sum_ringEquilibriumWeight_eq_one heta, one_mul]
  rw [globalChannelDist_def, hsum]

/-- **Pointwise consensus characterization on a ring of $I$ UAVs**:
for any finite $\eta > 0$, ${f^g_i}^*(x) = f(x)$ holds for all $i \in \mathrm{ZMod}\ I$ if and
only if $f_i(x) = f(x)$ for all $i \in \mathrm{ZMod}\ I$. -/
theorem ringEquilibriumDist_eq_globalDist_iff {Ω : Type*} (I : ℕ) [NeZero I] {eta : ℝ}
    (heta : 0 < eta) (f : ZMod I → Ω → ℝ) (x : Ω) :
    (∀ i : ZMod I, ringEquilibriumDist I eta f i x = globalChannelDist I f x) ↔
      (∀ i : ZMod I, f i x = globalChannelDist I f x) := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hfp := ringEquilibriumDist_fixed_point I heta f i x
    rw [h i, h (i - 1)] at hfp
    have hmul := (eq_div_iff (by linarith : 1 + eta ≠ 0)).mp hfp
    linarith
  · rw [ringEquilibriumDist_def]
    simp only [h, ← Finset.sum_mul, sum_ringEquilibriumWeight_eq_one heta, one_mul]

end RingEquilibrium

/-! ### 4-UAV Counterexamples to Exact Finite-$\eta$ Consensus -/

section FourUAVCounterexample

private lemma ringEquilibriumWeight_four_zero_gt_quarter {eta : ℝ} (heta : 0 < eta) :
    (1 / 4 : ℝ) < ringEquilibriumWeight 4 eta 0 := by
  rw [ringEquilibriumWeight_def,
    div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (ringEquilibriumDenom_pos heta)]
  have hpoly :
      4 * (eta ^ 0 * (1 + eta) ^ (4 - 1 - 0)) - 1 * ((1 + eta) ^ 4 - eta ^ 4) =
        3 + 8 * eta + 6 * eta ^ 2 := by
    norm_num; ring
  nlinarith

private lemma sum_ringWeight_four_indicator (eta : ℝ) :
    (∑ d ∈ Finset.range 4,
      ringEquilibriumWeight 4 eta d * if (0 : ZMod 4) = 0 - (d : ZMod 4) then (1 : ℝ) else 0) =
      ringEquilibriumWeight 4 eta 0 := by
  have h1 : (1 : ZMod 4) ≠ 0 := by decide
  have h2 : (2 : ZMod 4) ≠ 0 := by decide
  have h3 : (3 : ZMod 4) ≠ 0 := by decide
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [h1, h2, h3]

/-- **4-UAV disjoint-region counterexample to finite-$\eta$ ring consensus**:
on a 4-UAV directed ring (`ZMod 4`) covering 4 disjoint regions ($\Omega = \mathrm{ZMod}\ 4$,
$f_k(x) = \mathbf{1}_{x = k}$), every $f_k$ is a probability density w.r.t. `Measure.count`, yet
for every $\eta > 0$ we have $f(0) = 1/4 < {f^g_0}^*(0)$, and at $\eta = 1$ specifically
${f^g_0}^*(0) = 8/15 \ne 1/4 = f(0)$. -/
theorem counterexample_ringEquilibriumDist_ne_globalChannelDist_fin4 :
    ∃ f : ZMod 4 → ZMod 4 → ℝ,
      (∀ k x, 0 ≤ f k x) ∧
      (∀ k, Integrable (f k) Measure.count) ∧
      (∀ k, ∫ x, f k x ∂Measure.count = 1) ∧
      (∀ k l, k ≠ l → ∀ x, f k x * f l x = 0) ∧
      (∀ {eta : ℝ}, 0 < eta →
        globalChannelDist 4 f 0 < ringEquilibriumDist 4 eta f 0 0 ∧
          ringEquilibriumDist 4 eta f 0 0 ≠ globalChannelDist 4 f 0) ∧
      ringEquilibriumDist 4 1 f 0 0 = 8 / 15 ∧
      globalChannelDist 4 f 0 = 1 / 4 := by
  let f : ZMod 4 → ZMod 4 → ℝ := fun k x ↦ if x = k then 1 else 0
  have hglob : globalChannelDist 4 f 0 = 1 / 4 := by
    rw [globalChannelDist_def]; simp [f]
  have hring : ∀ eta : ℝ, ringEquilibriumDist 4 eta f 0 0 = ringEquilibriumWeight 4 eta 0 :=
    fun eta ↦ by rw [ringEquilibriumDist_def]; exact sum_ringWeight_four_indicator eta
  refine ⟨f, fun k x ↦ by dsimp only [f]; split_ifs <;> norm_num, fun _ ↦ Integrable.of_finite,
    fun k ↦ by rw [MeasureTheory.integral_count]; simp [f], fun k l hkl x ↦ ?_,
    fun {eta} heta ↦ ?_, by rw [hring 1, ringEquilibriumWeight_def]; norm_num, hglob⟩
  · dsimp only [f]
    split_ifs with h1 h2
    · exact False.elim (hkl (h1.symm.trans h2))
    · ring
    · ring
    · ring
  · have hlt : globalChannelDist 4 f 0 < ringEquilibriumDist 4 eta f 0 0 := by
      rw [hglob, hring]; exact ringEquilibriumWeight_four_zero_gt_quarter heta
    exact ⟨hlt, hlt.ne'⟩

/-- **Strictly positive 4-UAV counterexample to finite-$\eta$ ring consensus**:
even when all local channel densities $f_k$ are strictly positive everywhere on
$\Omega = \mathrm{ZMod}\ 4$, for every $\eta > 0$ the ring equilibrium satisfies
$f(0) = 1/4 < {f^g_0}^*(0)$, and at $\eta = 1$ we have ${f^g_0}^*(0) = 47/120 \ne 1/4$. -/
theorem counterexample_ringEquilibriumDist_ne_globalChannelDist_pos_fin4 :
    ∃ f : ZMod 4 → ZMod 4 → ℝ,
      (∀ k x, 0 < f k x) ∧
      (∀ k, Integrable (f k) Measure.count) ∧
      (∀ k, ∫ x, f k x ∂Measure.count = 1) ∧
      (∀ {eta : ℝ}, 0 < eta →
        globalChannelDist 4 f 0 < ringEquilibriumDist 4 eta f 0 0 ∧
          ringEquilibriumDist 4 eta f 0 0 ≠ globalChannelDist 4 f 0) ∧
      ringEquilibriumDist 4 1 f 0 0 = 47 / 120 ∧
      globalChannelDist 4 f 0 = 1 / 4 := by
  let f : ZMod 4 → ZMod 4 → ℝ := fun k x ↦ if x = k then 5 / 8 else 1 / 8
  have hdecomp : ∀ k x : ZMod 4, f k x = 1 / 8 + (1 / 2) * (if x = k then 1 else 0) :=
    fun k x ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hglob : globalChannelDist 4 f 0 = 1 / 4 := by
    rw [globalChannelDist_def]
    simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    norm_num
  have hring :
      ∀ {eta : ℝ}, 0 < eta →
        ringEquilibriumDist 4 eta f 0 0 = 1 / 8 + (1 / 2) * ringEquilibriumWeight 4 eta 0 := by
    intro eta heta
    rw [ringEquilibriumDist_def]
    have hsplit :
        ∀ d ∈ Finset.range 4,
          ringEquilibriumWeight 4 eta d * f (0 - (d : ZMod 4)) 0 =
            (1 / 8) * ringEquilibriumWeight 4 eta d +
              (1 / 2) * (ringEquilibriumWeight 4 eta d *
                if (0 : ZMod 4) = 0 - (d : ZMod 4) then 1 else 0) := fun d _ ↦ by
      rw [hdecomp]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_ringEquilibriumWeight_eq_one heta, mul_one, sum_ringWeight_four_indicator]
  refine ⟨f, fun k x ↦ by dsimp only [f]; split_ifs <;> norm_num, fun _ ↦ Integrable.of_finite,
    fun k ↦ ?_, fun {eta} heta ↦ ?_,
    by rw [hring one_pos, ringEquilibriumWeight_def]; norm_num, hglob⟩
  · rw [MeasureTheory.integral_count]
    simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  · have hlt : globalChannelDist 4 f 0 < ringEquilibriumDist 4 eta f 0 0 := by
      rw [hglob, hring heta]; linarith [ringEquilibriumWeight_four_zero_gt_quarter heta]
    exact ⟨hlt, hlt.ne'⟩

end FourUAVCounterexample

/-! ### Sharp Repair: Large-Sharing Consensus Limit ($\eta \to +\infty$) -/

section LargeSharingConsensus

private lemma tendsto_finset_sum_real {α : Type*} {s : Finset α} {F : α → ℝ → ℝ} {L : α → ℝ}
    (h : ∀ a ∈ s, Tendsto (F a) atTop (𝓝 (L a))) :
    Tendsto (fun eta ↦ ∑ a ∈ s, F a eta) atTop (𝓝 (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private lemma ringEquilibriumWeight_eq_inv_form {I d : ℕ} (hd : d < I) {eta : ℝ}
    (heta : 0 < eta) :
    ringEquilibriumWeight I eta d =
      (1 + eta⁻¹) ^ (I - 1 - d) /
        ∑ k ∈ Finset.range I, (1 + eta⁻¹) ^ (I - 1 - k) := by
  have hterm :
      ∀ k < I,
        (eta ^ k * (1 + eta) ^ (I - 1 - k)) / eta ^ (I - 1) = (1 + eta⁻¹) ^ (I - 1 - k) := by
    intro k hk
    have hpow : eta ^ (I - 1) = eta ^ k * eta ^ (I - 1 - k) := by
      rw [← pow_add, show k + (I - 1 - k) = I - 1 by omega]
    rw [hpow, mul_div_mul_left _ _ (pow_ne_zero k heta.ne'), ← div_pow, add_div,
      div_self heta.ne', one_div, add_comm]
  rw [ringEquilibriumWeight_def, ← sum_pow_mul_pow_eq_sub I eta,
    ← div_div_div_cancel_right₀ (pow_ne_zero (I - 1) heta.ne'),
    hterm d hd, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ hterm k (Finset.mem_range.mp hk)

/-- **Large-sharing limit of cyclic equilibrium weights**:
for every $I \ge 1$ and $d < I$, $w_d(\eta, I) \to 1 / I$ as $\eta \to +\infty$. -/
theorem tendsto_ringEquilibriumWeight_atTop {I : ℕ} [NeZero I] {d : ℕ} (hd : d < I) :
    Tendsto (fun eta : ℝ ↦ ringEquilibriumWeight I eta d) atTop (𝓝 (1 / (I : ℝ))) := by
  have hpow : ∀ m : ℕ, Tendsto (fun eta : ℝ ↦ (1 + eta⁻¹) ^ m) atTop (𝓝 1) := fun m ↦ by
    have h1 : Tendsto (fun eta : ℝ ↦ 1 + eta⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_zero
    simpa using h1.pow m
  have hden :
      Tendsto (fun eta : ℝ ↦ ∑ k ∈ Finset.range I, (1 + eta⁻¹) ^ (I - 1 - k))
        atTop (𝓝 (I : ℝ)) := by
    have hsum := tendsto_finset_sum_real (s := Finset.range I)
      (F := fun k eta ↦ (1 + eta⁻¹) ^ (I - 1 - k)) (L := fun _ ↦ (1 : ℝ))
      fun k _ ↦ hpow (I - 1 - k)
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hsum
  have hlim :
      Tendsto (fun eta : ℝ ↦
        (1 + eta⁻¹) ^ (I - 1 - d) / ∑ k ∈ Finset.range I, (1 + eta⁻¹) ^ (I - 1 - k))
        atTop (𝓝 (1 / (I : ℝ))) :=
    (hpow (I - 1 - d)).div hden (Nat.cast_ne_zero.mpr (NeZero.ne I))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with eta heta
  exact (ringEquilibriumWeight_eq_inv_form hd heta).symm

/-- **Large-sharing consensus theorem**:
on any directed ring of $I \ge 1$ UAVs, as the sharing ratio $\eta \to +\infty$, every UAV's
equilibrium generator distribution ${f^g_i}^*(x)$ converges pointwise to the global channel
distribution $f(x) = \frac{1}{I} \sum_{k=1}^I f_k(x)$. -/
theorem tendsto_ringEquilibriumDist_atTop {Ω : Type*} (I : ℕ) [NeZero I]
    (f : ZMod I → Ω → ℝ) (i : ZMod I) (x : Ω) :
    Tendsto (fun eta : ℝ ↦ ringEquilibriumDist I eta f i x)
      atTop (𝓝 (globalChannelDist I f x)) := by
  have hsum :
      Tendsto
        (fun eta : ℝ ↦ ∑ d ∈ Finset.range I,
          ringEquilibriumWeight I eta d * f (i - (d : ZMod I)) x)
        atTop (𝓝 (∑ d ∈ Finset.range I, (1 / (I : ℝ)) * f (i - (d : ZMod I)) x)) :=
    tendsto_finset_sum_real fun d hd ↦
      (tendsto_ringEquilibriumWeight_atTop (Finset.mem_range.mp hd)).mul_const _
  have hlim_eq :
      (∑ d ∈ Finset.range I, (1 / (I : ℝ)) * f (i - (d : ZMod I)) x) =
        globalChannelDist I f x := by
    rw [← Finset.mul_sum, globalChannelDist_def, one_div_mul_eq_div]
    congr 1
    have hbij :
        (∑ d ∈ Finset.range I, f (i - (d : ZMod I)) x) = ∑ k : ZMod I, f (i - k) x := by
      refine Finset.sum_bij (fun d _ ↦ (d : ZMod I)) (fun _ _ ↦ Finset.mem_univ _)
        (fun d₁ hd₁ d₂ hd₂ h ↦ ?_) (fun k _ ↦ ⟨k.val, Finset.mem_range.mpr (ZMod.val_lt k),
          ZMod.natCast_zmod_val k⟩) (fun _ _ ↦ rfl)
      rw [← ZMod.val_natCast_of_lt (Finset.mem_range.mp hd₁),
        ← ZMod.val_natCast_of_lt (Finset.mem_range.mp hd₂), h]
    rw [hbij]
    exact Equiv.sum_comp (Equiv.subLeft i) (fun k ↦ f k x)
  rw [← hlim_eq]
  simpa only [ringEquilibriumDist_def] using hsum

end LargeSharingConsensus

/-! ### Canonical Directed Ring Digraph and Ring Nash Equilibrium -/

section RingDigraphAndNash

/-- Canonical directed ring topology on `ZMod I` with directed edges $u \to u + 1$. -/
def ringDigraph (I : ℕ) : Digraph (ZMod I) where
  Adj u v := v = u + 1

/-- Adjacency in `ringDigraph I`: $u \to v$ holds iff $v = u + 1$. -/
@[simp, grind =]
theorem ringDigraph_adj (I : ℕ) (u v : ZMod I) : (ringDigraph I).Adj u v ↔ v = u + 1 :=
  Iff.rfl

/-- In `ringDigraph I` ($I \ge 1$), the unique in-neighbor of UAV $i$ is $i - 1$. -/
@[simp]
theorem inNeighbors_ringDigraph (I : ℕ) [NeZero I] (i : ZMod I) :
    inNeighbors (ringDigraph I) i = {i - 1} := by
  ext j
  simp only [mem_inNeighbors_iff, ringDigraph_adj, Finset.mem_singleton]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    rw [h]
    ring

/-- On `ringDigraph I` with homogeneous dataset sizes $S_k = s_0 \ne 0$, the mixture density at
UAV $i$ simplifies to $(f_i(x) + \eta f^g_{i - 1}(x)) / (1 + \eta)$. -/
theorem mixtureDist_ringDigraph {Ω : Type*} (I : ℕ) [NeZero I] {s0 : ℝ} (hs0 : s0 ≠ 0)
    (eta : ℝ) (f fg : ZMod I → Ω → ℝ) (i : ZMod I) (x : Ω) :
    mixtureDist (ringDigraph I) (fun _ ↦ s0) eta f fg i x =
      (f i x + eta * fg (i - 1) x) / (1 + eta) :=
  mixtureDist_singleton_inNeighbor (ringDigraph I) hs0 eta f fg (inNeighbors_ringDigraph I i) x

/-- **Directed-ring distributed GAN Nash equilibrium**:
on `ringDigraph I` with homogeneous sample sizes $S_k = s_0 > 0$ and sharing ratio $\eta > 0$,
pairing constant discriminators $D^*_i \equiv 1/2$ with the closed-form ring equilibrium generator
densities `ringEquilibriumDist I eta f` yields a `GameTheory.IsNashEquilibriumOn` for the
two-team zero-sum distributed GAN game. -/
theorem isNashEquilibriumOn_ringDistributedGANGame {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (I : ℕ) [NeZero I] {s0 eta : ℝ} (hs0 : 0 < s0) (heta : 0 < eta)
    {f : ZMod I → Ω → ℝ} (hf_pos : ∀ i s, 0 < f i s) (hf_int : ∀ i, Integrable (f i) μ)
    (hf_one : ∀ i, ∫ s, f i s ∂μ = 1) :
    GameTheory.IsNashEquilibriumOn
      (X := fun _ : Fin 2 ↦ ZMod I → Ω → ℝ)
      (fun p ↦
        if p = 0 then
          {D : ZMod I → Ω → ℝ | ∀ i, (∀ s, 0 < D i s ∧ D i s < 1) ∧
            Integrable (fun s ↦ ganIntegrand (ringEquilibriumDist I eta f i s)
              (ringEquilibriumDist I eta f i s) (D i s)) μ}
        else
          {fg : ZMod I → Ω → ℝ | ∀ i, (∀ s, 0 < fg i s) ∧ Integrable (fg i) μ ∧
            ∫ s, fg i s ∂μ = 1})
      (fun p x ↦
        if p = 0 then totalUtility μ (ringDigraph I) (fun _ ↦ s0) eta f (x 1) (x 0)
        else -totalUtility μ (ringDigraph I) (fun _ ↦ s0) eta f (x 1) (x 0))
      (fun p ↦ if p = 0 then (fun _ _ ↦ 1 / 2) else ringEquilibriumDist I eta f) :=
  isNashEquilibriumOn_distributedGANGame μ (ringDigraph I) (fun _ ↦ hs0) heta hf_int hf_one
    (ringEquilibriumDist_pos I heta hf_pos)
    (integrable_ringEquilibriumDist μ I eta hf_int)
    (integral_ringEquilibriumDist_eq_one μ I heta hf_int hf_one)
    fun i s ↦ by
      rw [mixtureDist_ringDigraph I hs0.ne' eta f (ringEquilibriumDist I eta f) i s]
      exact ringEquilibriumDist_fixed_point I heta f i s

end RingDigraphAndNash

end Papers.arxiv_2102_10836

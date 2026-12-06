module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Son Doan, Peter E. Kloeden,
   "Attractors of Caputo fractional differential equations with triangular vector fields",
   arXiv:2108.11715 (v1), https://arxiv.org/abs/2108.11715. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11715.Defs
public import Papers.arxiv_2108_11715.VolterraTheory
public import PaperLib.Dynamics.Semigroup.Defs
public import PaperLib.Dynamics.Semigroup.OmegaLimit
public import PaperLib.Dynamics.Semigroup.GlobalAttractor
public import Mathlib.Topology.CompactOpen

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Caputo Semigroup on $C(\mathbb{R}^+, \mathbb{R}^d)$ and Global Attractors

Formalizes Section 5 of Doan and Kloeden (arXiv:2108.11715v1), Eqs. \eqref{Semigroup}–\eqref{SVIE}
and Theorem 5.1 (``):
1. Fréchet metric space `HalfLineCont d` ($\mathfrak{C} = C(\mathbb{R}^+, \mathbb{R}^d)$) and
   equivalence with uniform convergence on compact subsets and the compact-open topology.
2. Well-posedness, shift identity, continuity, and semigroup property of `caputoSemigroupOp`
   ($T_\tau$).
3. Evaluation at $0$ for constant forcings (`caputoSemigroupOp_const_eval_zero`), steady-state
   invariance (`caputoSemigroupOp_constHalfLine_eq_self`), fixed-point attractor membership
   (`fixedPoint_mem_compactGlobalAttractor`), full-space obstruction for `caputoSemigroupOp` in
   dimension $d \ge 1$ (`not_isAsymptoticallyCompact_caputoSemigroupOp`,
   `not_exists_isCompactGlobalAttractor_caputoSemigroupOp`), Theorem 5.1 (`theorem_thmattr`), and
   the non-vacuity witness `radialShrinkSemigroup` (`theorem_thmattr_nonvacuous`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2108_11715

open MeasureTheory Set Filter Topology Bornology

private lemma rpow_inv_cancel {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) : (x ^ (1 / α)) ^ α = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hα.ne', Real.rpow_one]

private lemma exists_pow_half_lt {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, (1 / 2 : ℝ) ^ (N + 1) < ε := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1))) ε hε
  refine ⟨N, ?_⟩
  have h1 := hN N le_rfl
  simp only [Function.comp_apply, Real.dist_eq, sub_zero] at h1
  rwa [abs_of_nonneg (by positivity)] at h1

private lemma uniformlyAttracts_singleton_of_bound {H : Type*} [PseudoMetricSpace H]
    {S : ℝ → H → H} {x₀ : H} {D : Set H} {φ : ℝ → ℝ} (hφ_lim : Tendsto φ atTop (𝓝 0))
    (hbd : ∀ᶠ t in atTop, ∀ y ∈ D, dist (S t y) x₀ ≤ φ t) :
    Dynamics.Semigroup.UniformlyAttracts S {x₀} D := by
  rw [Dynamics.Semigroup.uniformlyAttracts_iff, ENNReal.tendsto_nhds_zero]; intro ε hε
  obtain ⟨δ, _, hδ_pos, hδ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hφ_lim δ (ENNReal.ofReal_pos.mp hδ_pos)
  filter_upwards [hbd, eventually_ge_atTop T] with t htD htT
  have htφ : φ t < δ := by
    have h1 := hT t htT; rw [Real.dist_eq, sub_zero] at h1; exact (abs_lt.mp h1).2
  refine (Metric.hausdorffESemidist_le_iff.mpr ?_).trans hδ_lt.le
  rintro _ ⟨y, hy, rfl⟩; rw [Metric.infEDist_singleton, edist_dist]
  exact ENNReal.ofReal_le_ofReal ((htD y hy).trans htφ.le)

/-! ### Part 3: Section 5 — Fréchet Space $\mathfrak{C} = C(\mathbb{R}^+, \mathbb{R}^d)$ -/

/-- The Fréchet space $\mathfrak{C} = C(\mathbb{R}^+, \mathbb{R}^d)$ of continuous functions from
$[0, \infty)$ to $\mathbb{R}^d$, endowed with the metric of uniform convergence on compact subsets
(Section 5, `AttractorFDE_Revision.tex:663-666`). -/
structure HalfLineCont (d : ℕ) where
  /-- Underlying continuous map on $[0, \infty)$. -/
  toContinuousMap : C(Ici (0 : ℝ), EuclideanSpace ℝ (Fin d))

/-- Extensionality for `HalfLineCont`. -/
@[ext]
theorem HalfLineCont.ext {d : ℕ} {f h : HalfLineCont d}
    (heq : ∀ t : Ici (0 : ℝ), f.toContinuousMap t = h.toContinuousMap t) : f = h := by
  cases f; cases h; congr 1; exact ContinuousMap.ext heq

/-- Zero function in `HalfLineCont d`. -/
instance {d : ℕ} : Zero (HalfLineCont d) := ⟨⟨0⟩⟩

/-- Pointwise evaluation of `0 : HalfLineCont d`. -/
@[simp]
lemma HalfLineCont.zero_apply {d : ℕ} (t : Ici (0 : ℝ)) :
    (0 : HalfLineCont d).toContinuousMap t = 0 := by rfl

/-- Constant function $t \mapsto x_0$ in `HalfLineCont d`. -/
def constHalfLine {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) : HalfLineCont d :=
  ⟨ContinuousMap.const _ x₀⟩

/-- Pointwise evaluation of `constHalfLine`. -/
@[simp]
lemma constHalfLine_apply {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (t : Ici (0 : ℝ)) :
    (constHalfLine x₀).toContinuousMap t = x₀ := by rfl

/-- Continuous extension of $f \in \mathfrak{C}$ to $\mathbb{R}$ via $t \mapsto f(\max(t, 0))$. -/
def extendHalfLine {d : ℕ} (f : HalfLineCont d) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  f.toContinuousMap ⟨max t 0, le_max_right t 0⟩

/-- Function-level definition of `extendHalfLine`. -/
lemma extendHalfLine_def {d : ℕ} (f : HalfLineCont d) :
    extendHalfLine f = fun t ↦ f.toContinuousMap ⟨max t 0, le_max_right t 0⟩ := by rfl

/-- Evaluation of `extendHalfLine f` at $t \ge 0$. -/
@[simp]
lemma extendHalfLine_of_nonneg {d : ℕ} (f : HalfLineCont d) {t : ℝ} (ht : 0 ≤ t) :
    extendHalfLine f t = f.toContinuousMap ⟨t, ht⟩ := by simp [extendHalfLine, max_eq_left ht]

/-- `extendHalfLine f` is continuous on $\mathbb{R}$. -/
lemma continuous_extendHalfLine {d : ℕ} (f : HalfLineCont d) : Continuous (extendHalfLine f) := by
  rw [extendHalfLine_def]
  exact f.toContinuousMap.continuous.comp
    ((continuous_id.max continuous_const).subtype_mk fun t ↦ le_max_right t 0)

private lemma isCompact_Iic_halfLine (n : ℕ) :
    IsCompact ({t : Ici (0 : ℝ) | t.1 ≤ (n : ℝ)}) := by
  let φ : ℝ → Ici (0 : ℝ) := fun r ↦ ⟨max r 0, le_max_right r 0⟩
  have hφ : Continuous φ :=
    (continuous_id.max continuous_const).subtype_mk fun r ↦ le_max_right r 0
  have heq : {t : Ici (0 : ℝ) | t.1 ≤ (n : ℝ)} = φ '' Icc 0 (n : ℝ) := by
    ext ⟨t, ht⟩
    refine ⟨fun hle ↦ ⟨t, ⟨ht, hle⟩, Subtype.ext (max_eq_left ht)⟩, ?_⟩
    rintro ⟨r, ⟨hr0, hrn⟩, hrt⟩
    have hval : max r 0 = t := congrArg Subtype.val hrt
    rw [max_eq_left hr0] at hval; exact hval ▸ hrn
  rw [heq]; exact isCompact_Icc.image hφ

/-- Compact-interval supremum seminorm $\sup_{t \in [0, n]} \|f(t) - h(t)\|$ on `HalfLineCont d`. -/
noncomputable def seminorm {d : ℕ} (n : ℕ) (f h : HalfLineCont d) : ℝ :=
  sSup ((fun t : Ici (0 : ℝ) ↦ ‖f.toContinuousMap t - h.toContinuousMap t‖) ''
    {t : Ici (0 : ℝ) | t.1 ≤ (n : ℝ)})

/-- Pointwise norm bound by `seminorm`. -/
lemma norm_sub_le_seminorm {d : ℕ} {n : ℕ} {f h : HalfLineCont d} {t : Ici (0 : ℝ)}
    (ht : t.1 ≤ (n : ℝ)) : ‖f.toContinuousMap t - h.toContinuousMap t‖ ≤ seminorm n f h :=
  le_csSup ((isCompact_Iic_halfLine n).image
    (f.toContinuousMap.continuous.sub h.toContinuousMap.continuous).norm).bddAbove ⟨t, ht, rfl⟩

/-- Nonnegativity of `seminorm`. -/
lemma seminorm_nonneg {d : ℕ} (n : ℕ) (f h : HalfLineCont d) : 0 ≤ seminorm n f h :=
  (norm_nonneg _).trans (norm_sub_le_seminorm (t := ⟨0, le_rfl⟩) (Nat.cast_nonneg n))

/-- Upper bound criterion for `seminorm`. -/
lemma seminorm_le_iff {d : ℕ} {n : ℕ} {f h : HalfLineCont d} {C : ℝ} :
    seminorm n f h ≤ C ↔
      ∀ t : Ici (0 : ℝ), t.1 ≤ (n : ℝ) → ‖f.toContinuousMap t - h.toContinuousMap t‖ ≤ C :=
  ⟨fun hle t ht ↦ (norm_sub_le_seminorm ht).trans hle, fun hle ↦
    csSup_le ⟨_, ⟨⟨0, le_rfl⟩, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n, rfl⟩⟩ <| by
      rintro _ ⟨t, ht, rfl⟩; exact hle t ht⟩

/-- `seminorm n f f = 0`. -/
@[simp]
lemma seminorm_self {d : ℕ} (n : ℕ) (f : HalfLineCont d) : seminorm n f f = 0 :=
  le_antisymm (seminorm_le_iff.mpr fun _ _ ↦ by simp) (seminorm_nonneg n f f)

/-- Symmetry of `seminorm`. -/
lemma seminorm_comm {d : ℕ} (n : ℕ) (f h : HalfLineCont d) : seminorm n f h = seminorm n h f := by
  simp only [seminorm, norm_sub_rev]

/-- Triangle inequality for `seminorm`. -/
lemma seminorm_triangle {d : ℕ} (n : ℕ) (f g h : HalfLineCont d) :
    seminorm n f h ≤ seminorm n f g + seminorm n g h :=
  seminorm_le_iff.mpr fun _ ht ↦
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (norm_sub_le_seminorm ht) (norm_sub_le_seminorm ht))

/-- Monotonicity of `seminorm` in the interval endpoint $n$. -/
lemma seminorm_mono {d : ℕ} {m n : ℕ} (hmn : m ≤ n) (f h : HalfLineCont d) :
    seminorm m f h ≤ seminorm n f h :=
  seminorm_le_iff.mpr fun _ ht ↦ norm_sub_le_seminorm (ht.trans (Nat.cast_le.mpr hmn))

/-- The $n$-th summand $2^{-(n+1)} \frac{\rho'_{n+1}(f, h)}{1 + \rho'_{n+1}(f, h)}$ of the
Fréchet metric $\rho$ on `HalfLineCont d`. -/
noncomputable def frechetTerm {d : ℕ} (n : ℕ) (f h : HalfLineCont d) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1) * (seminorm (n + 1) f h / (1 + seminorm (n + 1) f h))

private lemma frechetTerm_nonneg {d : ℕ} (n : ℕ) (f h : HalfLineCont d) :
    0 ≤ frechetTerm n f h := by
  dsimp only [frechetTerm]; have := seminorm_nonneg (n + 1) f h; positivity

private lemma frechetTerm_le_pow {d : ℕ} (n : ℕ) (f h : HalfLineCont d) :
    frechetTerm n f h ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  dsimp only [frechetTerm]; have := seminorm_nonneg (n + 1) f h
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    ((div_le_one (by linarith)).mpr (by linarith)) (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (n + 1))

private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
  (summable_geometric_two.mul_left (1 / 2)).congr fun n ↦ by rw [pow_succ']

private lemma tsum_half_pow_succ : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  rw [show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n by
    ext n; rw [pow_succ'], tsum_mul_left, tsum_geometric_two]; norm_num

private lemma summable_frechetTerm {d : ℕ} (f h : HalfLineCont d) :
    Summable (fun n : ℕ ↦ frechetTerm n f h) :=
  Summable.of_nonneg_of_le (fun n ↦ frechetTerm_nonneg n f h)
    (fun n ↦ frechetTerm_le_pow n f h) summable_half_pow_succ

/-- Fréchet metric space structure on `HalfLineCont d` with metric
$\rho(f, h) = \sum_{n=1}^\infty 2^{-n} \frac{\rho'_n(f, h)}{1 + \rho'_n(f, h)}$. -/
noncomputable instance instMetricSpaceHalfLineCont {d : ℕ} : MetricSpace (HalfLineCont d) where
  dist f h := ∑' n : ℕ, frechetTerm n f h
  dist_self f := by simp [frechetTerm]
  dist_comm f h := by simp only [frechetTerm, seminorm_comm]
  dist_triangle f g h := by
    refine ((summable_frechetTerm f h).tsum_le_tsum (fun n ↦ ?_)
      ((summable_frechetTerm f g).add (summable_frechetTerm g h))).trans_eq
      ((summable_frechetTerm f g).tsum_add (summable_frechetTerm g h))
    dsimp only [frechetTerm]
    set a := seminorm (n + 1) f g; set b := seminorm (n + 1) g h; set c := seminorm (n + 1) f h
    have ha : 0 ≤ a := seminorm_nonneg (n + 1) f g
    have hb : 0 ≤ b := seminorm_nonneg (n + 1) g h
    have hc : 0 ≤ c := seminorm_nonneg (n + 1) f h
    have htri : c ≤ a + b := seminorm_triangle (n + 1) f g h
    have h1 : c / (1 + c) ≤ (a + b) / (1 + (a + b)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have : c * (1 + (a + b)) - (a + b) * (1 + c) = c - (a + b) := by ring
      linarith
    have h2 : (a + b) / (1 + (a + b)) ≤ a / (1 + a) + b / (1 + b) := by
      rw [add_div]
      exact add_le_add (div_le_div_of_nonneg_left ha (by linarith) (by linarith))
        (div_le_div_of_nonneg_left hb (by linarith) (by linarith))
    linarith [mul_le_mul_of_nonneg_left (h1.trans h2)
      (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (n + 1))]
  eq_of_dist_eq_zero {f h} h0 := HalfLineCont.ext fun t ↦ by
    set n : ℕ := Nat.ceil t.1
    have ht_le : t.1 ≤ ((n + 1 : ℕ) : ℝ) := (Nat.le_ceil t.1).trans (by push_cast; linarith)
    have hterm : frechetTerm n f h = 0 :=
      le_antisymm (((summable_frechetTerm f h).le_tsum n fun k _ ↦
        frechetTerm_nonneg k f h).trans_eq h0) (frechetTerm_nonneg n f h)
    dsimp only [frechetTerm] at hterm
    have hdiv := (mul_eq_zero.mp hterm).resolve_left (pow_ne_zero _ (by norm_num))
    have hsn := (div_eq_zero_iff.mp hdiv).resolve_right (by linarith [seminorm_nonneg (n + 1) f h])
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ((norm_sub_le_seminorm ht_le).trans_eq hsn))

/-- Explicit series formula for the distance on `HalfLineCont d`. -/
lemma dist_halfLineCont_def {d : ℕ} (f h : HalfLineCont d) :
    dist f h = ∑' n : ℕ, frechetTerm n f h := by rfl

/-- Every distance in `HalfLineCont d` is at most $1$. -/
lemma dist_halfLineCont_le_one {d : ℕ} (f h : HalfLineCont d) : dist f h ≤ 1 := by
  rw [dist_halfLineCont_def, ← tsum_half_pow_succ]
  exact (summable_frechetTerm f h).tsum_le_tsum (fun n ↦ frechetTerm_le_pow n f h)
    summable_half_pow_succ

/-- Lower bound on `dist f h` from a single `frechetTerm`. -/
lemma frechetTerm_le_dist {d : ℕ} (n : ℕ) (f h : HalfLineCont d) :
    frechetTerm n f h ≤ dist f h :=
  (summable_frechetTerm f h).le_tsum n fun k _ ↦ frechetTerm_nonneg k f h

/-- Quantitative upper bound on `dist f h` via `seminorm (N + 1) f h` plus the geometric tail. -/
lemma dist_halfLineCont_le_seminorm_add_tail {d : ℕ} (N : ℕ) (f h : HalfLineCont d) :
    dist f h ≤ seminorm (N + 1) f h + (1 / 2 : ℝ) ^ (N + 1) := by
  rw [dist_halfLineCont_def, ← (summable_frechetTerm f h).sum_add_tsum_nat_add (N + 1)]
  have hsum_le : ∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (n + 1) ≤ 1 :=
    (summable_half_pow_succ.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq tsum_half_pow_succ
  have hhead : ∑ n ∈ Finset.range (N + 1), frechetTerm n f h ≤ seminorm (N + 1) f h :=
    (Finset.sum_le_sum fun n hn ↦ by
      dsimp only [frechetTerm]
      have hsn_nn := seminorm_nonneg (n + 1) f h
      exact mul_le_mul_of_nonneg_left ((div_le_self hsn_nn (by linarith)).trans
        (seminorm_mono (Nat.add_le_add_right (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) 1) f h))
        (by positivity)).trans <| by
      rw [← Finset.sum_mul]; simpa using mul_le_mul_of_nonneg_right hsum_le (seminorm_nonneg _ f h)
  have htail : ∑' k : ℕ, frechetTerm (k + (N + 1)) f h ≤ (1 / 2 : ℝ) ^ (N + 1) := by
    have hshift : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + (N + 1) + 1)) = (1 / 2 : ℝ) ^ (N + 1) := by
      rw [show (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + (N + 1) + 1)) =
          fun k ↦ (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (k + 1) by
            ext k; rw [← pow_add]; congr 1; omega,
        tsum_mul_left, tsum_half_pow_succ, mul_one]
    rw [← hshift]
    exact ((summable_nat_add_iff (N + 1)).mpr (summable_frechetTerm f h)).tsum_le_tsum
      (fun k ↦ frechetTerm_le_pow (k + (N + 1)) f h)
      ((summable_nat_add_iff (N + 1)).mpr summable_half_pow_succ)
  linarith

private lemma seminorm_lt_of_dist_lt {d : ℕ} {N : ℕ} {ε : ℝ} {f h : HalfLineCont d}
    (hε : 0 < ε) (hdist : dist f h < (1 / 2 : ℝ) ^ (N + 1) * (ε / (1 + ε))) :
    seminorm (N + 1) f h < ε := by
  have h1 := (frechetTerm_le_dist N f h).trans_lt hdist; dsimp only [frechetTerm] at h1
  have h2 := lt_of_mul_lt_mul_left h1 (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (N + 1))
  have hs := seminorm_nonneg (N + 1) f h
  rw [div_lt_div_iff₀ (by linarith) (by linarith)] at h2; nlinarith

/-- Convergence in the Fréchet metric space `HalfLineCont d` is equivalent to uniform convergence
on every compact subset of $[0, \infty)$. -/
theorem halfLineCont_tendsto_iff_tendstoUniformlyOn {d : ℕ} {ι : Type*} {l : Filter ι}
    {u : ι → HalfLineCont d} {f : HalfLineCont d} :
    Tendsto u l (𝓝 f) ↔
      ∀ K : Set (Ici (0 : ℝ)), IsCompact K →
        TendstoUniformlyOn (fun i t ↦ (u i).toContinuousMap t)
          (fun t ↦ f.toContinuousMap t) l K := by
  constructor
  · intro hu K hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hKbdd : BddAbove (Subtype.val '' K) := (hK.image continuous_subtype_val).bddAbove
    set N : ℕ := Nat.ceil (max (sSup (Subtype.val '' K)) 0)
    have hK_le : ∀ t ∈ K, t.1 ≤ ((N + 1 : ℕ) : ℝ) := fun t ht ↦ by
      have htM := le_csSup hKbdd ⟨t, ht, rfl⟩
      push_cast [N]; linarith [Nat.le_ceil (max (sSup (Subtype.val '' K)) 0),
        le_max_left (sSup (Subtype.val '' K)) 0]
    filter_upwards [(Metric.tendsto_nhds.mp hu) ((1 / 2 : ℝ) ^ (N + 1) * (ε / (1 + ε)))
      (by positivity)] with i hi t ht
    rw [dist_comm, dist_eq_norm]
    exact (norm_sub_le_seminorm (hK_le t ht)).trans_lt (seminorm_lt_of_dist_lt hε hi)
  · intro hunif; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, htail⟩ := exists_pow_half_lt (half_pos hε)
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp
      (hunif _ (isCompact_Iic_halfLine (N + 1)))) (ε / 2) (half_pos hε)] with i hi
    have hsn : seminorm (N + 1) (u i) f ≤ ε / 2 := seminorm_le_iff.mpr fun t ht ↦ by
      have := hi t ht; rw [dist_comm, dist_eq_norm] at this; exact this.le
    exact (dist_halfLineCont_le_seminorm_add_tail N (u i) f).trans_lt (by linarith)

/-- Convergence in `HalfLineCont d` coincides with convergence in the compact-open topology on
$C([0, \infty), \mathbb{R}^d)$. -/
theorem halfLineCont_tendsto_iff_compactOpen {d : ℕ} {ι : Type*} {l : Filter ι}
    {u : ι → HalfLineCont d} {f : HalfLineCont d} :
    Tendsto u l (𝓝 f) ↔
      Tendsto (fun i ↦ (u i).toContinuousMap) l (𝓝 f.toContinuousMap) := by
  let _ : LocallyCompactSpace (Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  rw [halfLineCont_tendsto_iff_tendstoUniformlyOn,
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
    tendstoLocallyUniformly_iff_forall_isCompact]

/-! ### Part 4: Caputo Semigroup Operator (Eqs. \eqref{Semigroup}–\eqref{SVIE}) -/

/-- Solution $x_f$ of the singular Volterra integral equation Eq. \eqref{SVIE} associated with
$f \in \mathfrak{C}$. Outside the Lipschitz domain it defaults to `extendHalfLine f`. -/
noncomputable def forcingSol {d : ℕ} (α : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : HalfLineCont d) : ℝ → EuclideanSpace ℝ (Fin d) :=
  @dite _ (α ∈ Ioo 0 1 ∧ ∃ L ≥ (0 : ℝ), ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (Classical.propDecidable _)
    (fun h ↦ (existsUnique_isForcingVolterraSol_of_lipschitz h.1
      (continuous_extendHalfLine f).continuousOn h.2).choose)
    (fun _ ↦ extendHalfLine f)

/-- `forcingSol α g f` solves the singular Volterra integral equation Eq. \eqref{SVIE}. -/
theorem isForcingVolterraSol_forcingSol {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ Ioo 0 1) (hg : ∃ L ≥ (0 : ℝ), ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (f : HalfLineCont d) :
    IsForcingVolterraSol α g (extendHalfLine f) (forcingSol α g f) := by
  have hcond : α ∈ Ioo 0 1 ∧ ∃ L ≥ (0 : ℝ), ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖ := ⟨hα, hg⟩
  have heq : forcingSol α g f = (existsUnique_isForcingVolterraSol_of_lipschitz hα
      (continuous_extendHalfLine f).continuousOn hg).choose := by
    simp only [forcingSol]; split_ifs; rfl
  rw [heq]
  exact (existsUnique_isForcingVolterraSol_of_lipschitz hα
    (continuous_extendHalfLine f).continuousOn hg).choose_spec.1

/-- Uniqueness of solutions of Eq. \eqref{SVIE}: any solution agrees with `forcingSol α g f` on
$[0, \infty)$. -/
theorem forcingSol_unique {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {f : HalfLineCont d}
    {y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ Ioo 0 1) (hg : ∃ L ≥ (0 : ℝ), ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hy : IsForcingVolterraSol α g (extendHalfLine f) y) :
    ∀ t ≥ (0 : ℝ), y t = forcingSol α g f t := by
  have hcond : α ∈ Ioo 0 1 ∧ ∃ L ≥ (0 : ℝ), ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖ := ⟨hα, hg⟩
  intro t ht; simp only [forcingSol]; split_ifs
  exact (existsUnique_isForcingVolterraSol_of_lipschitz hα
    (continuous_extendHalfLine f).continuousOn hg).choose_spec.2 y hy t ht

private lemma continuous_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    {g : E → E} (hg : ∃ L ≥ (0 : ℝ), ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) : Continuous g := by
  obtain ⟨L, hL, hLip⟩ := hg
  exact (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hLip u v).continuous

private lemma integral_shifted_rpow {α τ θ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) :
    IntegrableOn (fun s : ℝ ↦ (τ + θ - s) ^ (α - 1)) (Ioo 0 τ) ∧
      (∫ s in Ioo 0 τ, (τ + θ - s) ^ (α - 1)) = ((τ + θ) ^ α - θ ^ α) / α := by
  have hInt : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume θ (τ + θ) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hτ).mp (by
    simpa [sub_sub_cancel_left] using (hInt.comp_sub_left (τ + θ)).symm), ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (α - 1)) (τ + θ),
    sub_zero, add_sub_cancel_left, integral_rpow (Or.inl (by linarith)),
    show α - 1 + 1 = α by ring]

private lemma integrableOn_shifted_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α τ θ : ℝ} {φ : ℝ → E} (hα : α ∈ Ioo 0 1) (hτ : 0 ≤ τ) (hθ : 0 ≤ θ)
    (hφ : ContinuousOn φ (Icc 0 τ)) :
    IntegrableOn (fun s : ℝ ↦ ((τ + θ - s) ^ (α - 1)) • φ s) (Ioo 0 τ) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine ((integral_shifted_rpow hα.1 hτ (θ := θ)).1.mul_const (max M 0)).mono'
    ((((continuousOn_const.sub continuousOn_id).rpow_const fun s (hs : s ∈ Ioo 0 τ) ↦
      Or.inl (by change τ + θ - s ≠ 0; linarith [hs.2])).smul
      (hφ.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hpos : 0 < τ + θ - s := by linarith [hs.2]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  exact mul_le_mul_of_nonneg_left ((hM s (Ioo_subset_Icc_self hs)).trans (le_max_left M 0))
    (Real.rpow_pos_of_pos hpos _).le

private lemma continuous_shifted_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α τ : ℝ} {φ : ℝ → E} (hα : α ∈ Ioo 0 1) (hτ : 0 ≤ τ) (hφ : ContinuousOn φ (Icc 0 τ)) :
    Continuous (fun θ : Ici (0 : ℝ) ↦
      (1 / Real.Gamma α) • ∫ s in Ioo 0 τ, ((τ + θ.1 - s) ^ (α - 1)) • φ s) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  set M : ℝ := max M₀ 0 + 1
  have hM : ∀ s ∈ Icc 0 τ, ‖φ s‖ ≤ M := fun s hs ↦
    (hM₀ s hs).trans ((le_max_left M₀ 0).trans (by dsimp only [M]; linarith))
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hdiff_le : ∀ {θ₁ θ₂ : ℝ}, 0 ≤ θ₁ → θ₁ ≤ θ₂ →
      ‖(∫ s in Ioo 0 τ, ((τ + θ₁ - s) ^ (α - 1)) • φ s) -
          (∫ s in Ioo 0 τ, ((τ + θ₂ - s) ^ (α - 1)) • φ s)‖ ≤ M * ((θ₂ ^ α - θ₁ ^ α) / α) := by
    intro θ₁ θ₂ hθ₁ hθ₁₂
    have h1 := integrableOn_shifted_kernel hα hτ hθ₁ hφ
    have h2 := integrableOn_shifted_kernel hα hτ (hθ₁.trans hθ₁₂) hφ
    rw [← integral_sub h1 h2,
      setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (sub_smul _ _ _).symm]
    have hker_nn : ∀ s ∈ Ioo 0 τ, 0 ≤ (τ + θ₁ - s) ^ (α - 1) - (τ + θ₂ - s) ^ (α - 1) :=
      fun s hs ↦ sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by linarith [hs.2])
        (by linarith) (by linarith [hα.2]))
    have hker1 := integral_shifted_rpow hα.1 hτ (θ := θ₁)
    have hker2 := integral_shifted_rpow hα.1 hτ (θ := θ₂)
    have hint_diff : IntegrableOn
        (fun s ↦ ((τ + θ₁ - s) ^ (α - 1) - (τ + θ₂ - s) ^ (α - 1)) • φ s) (Ioo 0 τ) :=
      (h1.sub h2).congr_fun (fun s _ ↦ (sub_smul _ _ _).symm) measurableSet_Ioo
    have hnorm := (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hint_diff.norm ((hker1.1.sub hker2.1).mul_const M) measurableSet_Ioo
        fun s hs ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hker_nn s hs)]
          exact mul_le_mul_of_nonneg_left (hM s (Ioo_subset_Icc_self hs)) (hker_nn s hs))
    rw [integral_mul_const] at hnorm
    simp only [Pi.sub_apply] at hnorm
    rw [integral_sub hker1.1 hker2.1, hker1.2, hker2.2] at hnorm
    have hbd : ((τ + θ₁) ^ α - θ₁ ^ α) / α - ((τ + θ₂) ^ α - θ₂ ^ α) / α ≤
        (θ₂ ^ α - θ₁ ^ α) / α := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right
        (by linarith [Real.rpow_le_rpow (by linarith) (by linarith : τ + θ₁ ≤ τ + θ₂) hα.1.le])
        hα.1.le
    exact hnorm.trans ((mul_le_mul_of_nonneg_right hbd hM_pos.le).trans_eq (mul_comm _ _))
  refine continuous_const.smul (Metric.continuous_iff.mpr fun θ₀ ε hε ↦ ?_)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    ((Real.continuous_rpow_const hα.1.le).continuousAt (x := θ₀.1)) (ε * α / M)
    (div_pos (mul_pos hε hα.1) hM_pos)
  refine ⟨δ, hδ, fun θ hθ ↦ ?_⟩
  have hpow_dist : |θ.1 ^ α - θ₀.1 ^ α| < ε * α / M := by
    simpa [Real.dist_eq] using hball (by simpa [Subtype.dist_eq] using hθ)
  have haux : ∀ {a : ℝ}, a < ε * α / M → M * (a / α) < ε := fun {a} ha ↦
    (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right ha hα.1) hM_pos).trans_eq
      (by field_simp [hM_pos.ne', hα.1.ne'])
  rw [dist_eq_norm]
  rcases le_total θ₀.1 θ.1 with hle | hle
  · rw [norm_sub_rev]; exact (hdiff_le θ₀.2 hle).trans_lt (haux (abs_lt.mp hpow_dist).2)
  · exact (hdiff_le θ.2 hle).trans_lt (haux (by linarith [(abs_lt.mp hpow_dist).1]))

/-- The Caputo semigroup operator $T_\tau : \mathfrak{C} \to \mathfrak{C}$ from Eq.
\eqref{Semigroup}:
$$(T_\tau f)(\theta) = f(\tau + \theta) + \frac{1}{\Gamma(\alpha)} \int_0^\tau
(\tau + \theta - s)^{\alpha - 1} g(x_f(s))\,ds$$
for $\tau \ge 0$ (and $T_\tau f = f$ outside the well-posedness domain or for $\tau < 0$). -/
noncomputable def caputoSemigroupOp {d : ℕ} (α : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (f : HalfLineCont d) : HalfLineCont d :=
  @dite _ (0 ≤ τ ∧ α ∈ Ioo 0 1 ∧ ∃ L ≥ (0 : ℝ), ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (Classical.propDecidable _)
    (fun h ↦
      ⟨⟨fun θ ↦ f.toContinuousMap ⟨τ + θ.1, add_nonneg h.1 θ.2⟩ +
          (1 / Real.Gamma α) •
            ∫ s in Ioo 0 τ, ((τ + θ.1 - s) ^ (α - 1)) • g (forcingSol α g f s),
        (f.toContinuousMap.continuous.comp
          ((continuous_const.add continuous_subtype_val).subtype_mk fun θ ↦
            add_nonneg h.1 θ.2)).add
          (continuous_shifted_integral h.2.1 h.1
            ((continuous_of_lipschitz h.2.2).comp_continuousOn
              ((isForcingVolterraSol_iff.mp
                (isForcingVolterraSol_forcingSol h.2.1 h.2.2 f)).1.mono Icc_subset_Ici_self)))⟩⟩)
    (fun _ ↦ f)

/-- Pointwise evaluation of `caputoSemigroupOp α g τ f` for $\tau \ge 0$ on the Lipschitz domain. -/
lemma caputoSemigroupOp_apply {d : ℕ} {α τ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ Ioo 0 1) (hg : ∃ L ≥ (0 : ℝ), ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hτ : 0 ≤ τ) (f : HalfLineCont d) (θ : Ici (0 : ℝ)) :
    (caputoSemigroupOp α g τ f).toContinuousMap θ =
      f.toContinuousMap ⟨τ + θ.1, add_nonneg hτ θ.2⟩ +
        (1 / Real.Gamma α) •
          ∫ s in Ioo 0 τ, ((τ + θ.1 - s) ^ (α - 1)) • g (forcingSol α g f s) := by
  have hcond : 0 ≤ τ ∧ α ∈ Ioo 0 1 ∧ ∃ L ≥ (0 : ℝ), ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖ :=
    ⟨hτ, hα, hg⟩
  simp only [caputoSemigroupOp]; split_ifs; rfl

private lemma shifted_integral_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α a b c : ℝ} {φ : ℝ → E} (hα : α ∈ Ioo 0 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hφ : ContinuousOn φ (Icc 0 (a + b))) :
    (∫ s in Ioo 0 (a + b), ((a + b + c - s) ^ (α - 1)) • φ s) =
      (∫ s in Ioo 0 a, ((a + b + c - s) ^ (α - 1)) • φ s) +
      (∫ s in Ioo 0 b, ((b + c - s) ^ (α - 1)) • φ (a + s)) := by
  have hIoc_all := (intervalIntegrable_iff_integrableOn_Ioo_of_le (add_nonneg ha hb)).mpr
    (integrableOn_shifted_kernel hα (add_nonneg ha hb) hc hφ)
  have hmem : a ∈ uIcc 0 (a + b) := by rw [uIcc_of_le (add_nonneg ha hb)]; exact ⟨ha, by linarith⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (add_nonneg ha hb),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hIoc_all.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem))
      (hIoc_all.mono_set (uIcc_subset_uIcc hmem right_mem_uIcc)),
    intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_left
    (f := fun s ↦ ((a + b + c - s) ^ (α - 1)) • φ s) (a := 0) (b := b) a
  rw [add_zero] at hshift
  rw [← hshift, intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
    rw [show a + b + c - (a + s) = b + c - s by ring]

/-- Shift property of the forcing Volterra solution:
$x_{T_\tau f}(\theta) = x_f(\tau + \theta)$ for all $\tau, \theta \ge 0$. -/
theorem forcingSol_shift {d : ℕ} {α τ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ Ioo 0 1) (hg : ∃ L ≥ (0 : ℝ), ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hτ : 0 ≤ τ) (f : HalfLineCont d) :
    ∀ θ ≥ (0 : ℝ), forcingSol α g (caputoSemigroupOp α g τ f) θ = forcingSol α g f (τ + θ) := by
  have hsol := isForcingVolterraSol_iff.mp (isForcingVolterraSol_forcingSol hα hg f)
  have hsmul_pull : ∀ (T : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin d)),
      (∫ s in Ioo 0 T, ((T - s) ^ (α - 1) / Real.Gamma α) • φ s) =
        (1 / Real.Gamma α) • ∫ s in Ioo 0 T, ((T - s) ^ (α - 1)) • φ s := fun T φ ↦ by
    rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      rw [smul_smul, one_div, div_eq_mul_inv, mul_comm]
  refine fun θ hθ ↦ (forcingSol_unique hα hg (y := fun r ↦ forcingSol α g f (τ + r))
    (isForcingVolterraSol_iff.mpr
      ⟨hsol.1.comp (continuousOn_const.add continuousOn_id) (fun r hr ↦ add_nonneg hτ hr),
        fun r hr ↦ ?_⟩) θ hθ).symm
  rw [extendHalfLine_of_nonneg _ hr, caputoSemigroupOp_apply hα hg hτ f ⟨r, hr⟩,
    hsol.2 (τ + r) (add_nonneg hτ hr), extendHalfLine_of_nonneg _ (add_nonneg hτ hr),
    riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
    hsmul_pull (τ + r) (g ∘ forcingSol α g f),
    hsmul_pull r (g ∘ fun s ↦ forcingSol α g f (τ + s))]
  have hsplit := shifted_integral_split (φ := fun s ↦ g (forcingSol α g f s)) hα hτ hr le_rfl
    ((continuous_of_lipschitz hg).comp_continuousOn (hsol.1.mono Icc_subset_Ici_self))
  simp only [add_zero, Function.comp_apply] at hsplit ⊢
  rw [hsplit, smul_add, add_assoc]

/-- The Caputo operators `caputoSemigroupOp α g` form a continuous dynamical semigroup on
`HalfLineCont d` (Section 5, `AttractorFDE_Revision.tex:668-678`). -/
theorem isContinuousSemigroup_caputoSemigroupOp {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ Ioo 0 1) (hg : ∃ L ≥ (0 : ℝ), ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    Dynamics.Semigroup.IsContinuousSemigroup (caputoSemigroupOp α g) := by
  rw [Dynamics.Semigroup.isContinuousSemigroup_iff]
  refine ⟨fun f ↦ HalfLineCont.ext fun θ ↦ ?_, fun τ₁ τ₂ hτ₁ hτ₂ f ↦ HalfLineCont.ext fun θ ↦ ?_,
    fun τ hτ ↦ ?_⟩
  · rw [caputoSemigroupOp_apply hα hg le_rfl f θ, Ioo_self, setIntegral_empty, smul_zero, add_zero]
    exact congrArg f.toContinuousMap (Subtype.ext (zero_add θ.1))
  · have hθ0 : 0 ≤ θ.1 := θ.2
    have hL1 := caputoSemigroupOp_apply hα hg (add_nonneg hτ₁ hτ₂) f θ
    have hR1 := caputoSemigroupOp_apply hα hg hτ₁ (caputoSemigroupOp α g τ₂ f) θ
    have hR2 := caputoSemigroupOp_apply hα hg hτ₂ f ⟨τ₁ + θ.1, add_nonneg hτ₁ hθ0⟩
    rw [hL1, hR1, hR2, add_assoc (f.toContinuousMap _), ← smul_add]
    have hsol := isForcingVolterraSol_iff.mp (isForcingVolterraSol_forcingSol hα hg f)
    have hsplit := shifted_integral_split (φ := fun s ↦ g (forcingSol α g f s)) hα hτ₂ hτ₁ hθ0
      ((continuous_of_lipschitz hg).comp_continuousOn (hsol.1.mono Icc_subset_Ici_self))
    congr 1
    · exact congrArg f.toContinuousMap (Subtype.ext (by ring))
    · congr 1
      have hcongr : (∫ s in Ioo 0 τ₁, ((τ₁ + θ.1 - s) ^ (α - 1)) •
          g (forcingSol α g (caputoSemigroupOp α g τ₂ f) s)) =
          ∫ s in Ioo 0 τ₁, ((τ₁ + θ.1 - s) ^ (α - 1)) • g (forcingSol α g f (τ₂ + s)) :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [forcingSol_shift hα hg hτ₂ f s hs.1.le]
      have h2 : (∫ s in Ioo 0 (τ₁ + τ₂), ((τ₁ + τ₂ + θ.1 - s) ^ (α - 1)) • g (forcingSol α g f s)) =
          ∫ s in Ioo 0 (τ₂ + τ₁), ((τ₂ + τ₁ + θ.1 - s) ^ (α - 1)) • g (forcingSol α g f s) := by
        rw [add_comm τ₁ τ₂]
      have h3 : (∫ s in Ioo 0 τ₂, ((τ₂ + (τ₁ + θ.1) - s) ^ (α - 1)) • g (forcingSol α g f s)) =
          ∫ s in Ioo 0 τ₂, ((τ₂ + τ₁ + θ.1 - s) ^ (α - 1)) • g (forcingSol α g f s) :=
        setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
          rw [show τ₂ + (τ₁ + θ.1) - s = τ₂ + τ₁ + θ.1 - s by ring]
      rw [hcongr, h2, h3, hsplit]
  · obtain ⟨L, hL, hLip⟩ := hg
    have hg_cont : Continuous g := continuous_of_lipschitz ⟨L, hL, hLip⟩
    set β : ℝ := (2 * L + 1) ^ (1 / α)
    have hβ_pos : 0 < β := Real.rpow_pos_of_pos (by linarith) _
    have hLβ : L / β ^ α ≤ 1 / 2 := by
      rw [rpow_inv_cancel hα.1 (by linarith), div_le_div_iff₀ (by linarith) two_pos]; linarith
    have hΓ := Real.Gamma_pos_of_pos hα.1
    set K : ℝ := 1 + L * (2 * Real.exp (β * τ)) * (τ ^ α / (α * Real.Gamma α))
    have hK_pos : 0 < K := by
      have : 0 ≤ L * (2 * Real.exp (β * τ)) * (τ ^ α / (α * Real.Gamma α)) :=
        mul_nonneg (mul_nonneg hL (by positivity))
          (div_nonneg (Real.rpow_nonneg hτ α) (mul_pos hα.1 hΓ).le)
      dsimp only [K]; linarith
    rw [Metric.continuous_iff]; intro f ε hε
    obtain ⟨N, htail⟩ := exists_pow_half_lt (half_pos hε)
    set M_idx : ℕ := Nat.ceil τ + N + 1; set η_val : ℝ := (ε / 2) / K
    have hη_pos : 0 < η_val := div_pos (half_pos hε) hK_pos
    refine ⟨(1 / 2 : ℝ) ^ (M_idx + 1) * (η_val / (1 + η_val)), by positivity, fun h hdist ↦ ?_⟩
    have hsn_fh := seminorm_lt_of_dist_lt hη_pos hdist
    have hxf := isForcingVolterraSol_iff.mp (isForcingVolterraSol_forcingSol hα ⟨L, hL, hLip⟩ f)
    have hxh := isForcingVolterraSol_iff.mp (isForcingVolterraSol_forcingSol hα ⟨L, hL, hLip⟩ h)
    have hτ_le : τ ≤ ((M_idx + 1 : ℕ) : ℝ) := (Nat.le_ceil τ).trans (by push_cast [M_idx]; linarith)
    have hbielecki := volterra_bielecki_dist_le hα.1 hτ hL hβ_pos hLβ (G := fun _ u ↦ g u)
      (fun _ _ u v ↦ hLip u v) (hxh.1.mono Icc_subset_Ici_self) (hxf.1.mono Icc_subset_Ici_self)
      (hg_cont.comp_continuousOn (hxh.1.mono Icc_subset_Ici_self))
      (hg_cont.comp_continuousOn (hxf.1.mono Icc_subset_Ici_self))
      (fun s hs ↦ hxh.2 s hs.1) (fun s hs ↦ hxf.2 s hs.1) (M := seminorm (M_idx + 1) h f)
      fun s hs ↦ by
        rw [extendHalfLine_of_nonneg _ hs.1, extendHalfLine_of_nonneg _ hs.1]
        exact norm_sub_le_seminorm (hs.2.trans hτ_le)
    have hker0 := integral_shifted_rpow hα.1 hτ (θ := 0)
    have hker0_int : IntegrableOn (fun s ↦ (τ - s) ^ (α - 1)) (Ioo 0 τ) := by
      simpa only [add_zero] using hker0.1
    have hker0_val : (∫ s in Ioo 0 τ, (τ - s) ^ (α - 1)) = τ ^ α / α := by
      simpa [add_zero, Real.zero_rpow hα.1.ne', sub_zero] using hker0.2
    have hsn_T : seminorm (N + 1) (caputoSemigroupOp α g τ h) (caputoSemigroupOp α g τ f) ≤
        ε / 2 := seminorm_le_iff.mpr fun θ hθ ↦ by
      have hθ0 : 0 ≤ θ.1 := θ.2
      rw [caputoSemigroupOp_apply hα ⟨L, hL, hLip⟩ hτ h θ,
        caputoSemigroupOp_apply hα ⟨L, hL, hLip⟩ hτ f θ]
      have hint_h := integrableOn_shifted_kernel (φ := fun s ↦ g (forcingSol α g h s)) hα hτ hθ0
        (hg_cont.comp_continuousOn (hxh.1.mono Icc_subset_Ici_self))
      have hint_f := integrableOn_shifted_kernel (φ := fun s ↦ g (forcingSol α g f s)) hα hτ hθ0
        (hg_cont.comp_continuousOn (hxf.1.mono Icc_subset_Ici_self))
      rw [add_sub_add_comm, ← smul_sub, ← integral_sub hint_h hint_f,
        setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (smul_sub _ _ _).symm]
      have h1 : ‖h.toContinuousMap ⟨τ + θ.1, add_nonneg hτ hθ0⟩ -
          f.toContinuousMap ⟨τ + θ.1, add_nonneg hτ hθ0⟩‖ ≤ seminorm (M_idx + 1) h f :=
        norm_sub_le_seminorm (t := ⟨τ + θ.1, add_nonneg hτ hθ0⟩) (by
          have hθ' : θ.1 ≤ (N : ℝ) + 1 := by simpa using hθ
          push_cast [M_idx]; linarith [Nat.le_ceil τ])
      set B_int : ℝ := L * (2 * Real.exp (β * τ) * seminorm (M_idx + 1) h f)
      have hint_diff := integrableOn_shifted_kernel
        (φ := fun s ↦ g (forcingSol α g h s) - g (forcingSol α g f s)) hα hτ hθ0
        ((hg_cont.comp_continuousOn (hxh.1.mono Icc_subset_Ici_self)).sub
          (hg_cont.comp_continuousOn (hxf.1.mono Icc_subset_Ici_self)))
      have h2 : ‖∫ s in Ioo 0 τ, ((τ + θ.1 - s) ^ (α - 1)) •
            (g (forcingSol α g h s) - g (forcingSol α g f s))‖ ≤ B_int * (τ ^ α / α) :=
        (norm_integral_le_integral_norm _).trans
          ((setIntegral_mono_on hint_diff.norm (hker0_int.mul_const B_int) measurableSet_Ioo
            fun s hs ↦ by
              have hpos : 0 < τ - s := sub_pos.mpr hs.2
              rw [norm_smul, Real.norm_eq_abs,
                abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < τ + θ.1 - s) _)]
              exact mul_le_mul
                (Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith [hα.2]))
                ((hLip _ _).trans (mul_le_mul_of_nonneg_left
                  (hbielecki s (Ioo_subset_Icc_self hs)) hL))
                (norm_nonneg _) (Real.rpow_pos_of_pos hpos _).le).trans_eq
            (by rw [integral_mul_const, hker0_val, mul_comm]))
      have h3 : ‖(1 / Real.Gamma α) • ∫ s in Ioo 0 τ, ((τ + θ.1 - s) ^ (α - 1)) •
            (g (forcingSol α g h s) - g (forcingSol α g f s))‖ ≤
          (L * (2 * Real.exp (β * τ)) * (τ ^ α / (α * Real.Gamma α))) *
            seminorm (M_idx + 1) h f := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hΓ)]
        exact (mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hΓ).le).trans_eq
          (by dsimp only [B_int]; ring)
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ K * seminorm (M_idx + 1) h f := by dsimp only [K]; linarith
        _ ≤ K * η_val := mul_le_mul_of_nonneg_left hsn_fh.le hK_pos.le
        _ = ε / 2 := mul_div_cancel₀ (ε / 2) hK_pos.ne'
    exact (dist_halfLineCont_le_seminorm_add_tail N _ _).trans_lt (by linarith)

/-- Evaluation at $\theta = 0$ on a constant initial function recovers the autonomous Caputo FDE
solution (Section 5, `AttractorFDE_Revision.tex:692`): $(T_t f_0)(0) = x(t, x_0)$. -/
theorem caputoSemigroupOp_const_eval_zero {d : ℕ} {α t : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ Ioo 0 1) (hg : ∃ L ≥ (0 : ℝ), ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (ht : 0 ≤ t) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (caputoSemigroupOp α g t (constHalfLine x₀)).toContinuousMap ⟨0, le_rfl⟩ =
      forcingSol α g (constHalfLine x₀) t := by
  have hsol := isForcingVolterraSol_iff.mp
    (isForcingVolterraSol_forcingSol hα hg (constHalfLine x₀))
  rw [caputoSemigroupOp_apply hα hg ht (constHalfLine x₀) ⟨0, le_rfl⟩,
    constHalfLine_apply, hsol.2 t ht, extendHalfLine_of_nonneg _ ht, constHalfLine_apply,
    riemannLiouvilleIntegral_def, ← integral_smul]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
    rw [Function.comp_apply, add_zero, smul_smul, one_div, div_eq_mul_inv, mul_comm]

/-- Steady-state invariance (Section 5, `AttractorFDE_Revision.tex:695`): if $g(x_0) = 0$, then
the constant function $f_0 \equiv x_0$ is fixed by `caputoSemigroupOp α g τ` for all
$\tau \ge 0$. -/
theorem caputoSemigroupOp_constHalfLine_eq_self {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ Ioo 0 1) (hg : ∃ L ≥ (0 : ℝ), ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : g x₀ = 0) :
    ∀ τ ≥ (0 : ℝ), caputoSemigroupOp α g τ (constHalfLine x₀) = constHalfLine x₀ := by
  have hconst_sol : IsForcingVolterraSol α g (extendHalfLine (constHalfLine x₀)) (fun _ ↦ x₀) := by
    rw [isForcingVolterraSol_iff]; refine ⟨continuousOn_const, fun t ht ↦ ?_⟩
    rw [extendHalfLine_of_nonneg _ ht, constHalfLine_apply]
    have hcomp : g ∘ (fun _ : ℝ ↦ x₀) = (0 : ℝ → EuclideanSpace ℝ (Fin d)) := by ext _; simp [hx₀]
    rw [hcomp, riemannLiouvilleIntegral_zero, add_zero]
  intro τ hτ; refine HalfLineCont.ext fun θ ↦ ?_
  rw [caputoSemigroupOp_apply hα hg hτ (constHalfLine x₀) θ, constHalfLine_apply,
    constHalfLine_apply]
  have hcongr : EqOn (fun s ↦ ((τ + θ.1 - s) ^ (α - 1)) •
      g (forcingSol α g (constHalfLine x₀) s)) (fun _ ↦ 0) (Ioo 0 τ) := fun s hs ↦ by
    change ((τ + θ.1 - s) ^ (α - 1)) • g (forcingSol α g (constHalfLine x₀) s) = 0
    rw [← forcingSol_unique hα hg hconst_sol s hs.1.le, hx₀, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_zero, smul_zero, add_zero]

/-- Any fixed point of a semigroup on `HalfLineCont d` belongs to every compact global attractor
of that semigroup (Section 5, `AttractorFDE_Revision.tex:695`). -/
theorem fixedPoint_mem_compactGlobalAttractor {d : ℕ} {T : ℝ → HalfLineCont d → HalfLineCont d}
    {A : Set (HalfLineCont d)} {f : HalfLineCont d}
    (hA : Dynamics.Semigroup.IsCompactGlobalAttractor T A) (hfix : ∀ τ ≥ (0 : ℝ), T τ f = f) :
    f ∈ A :=
  Dynamics.Semigroup.subset_of_isStrictlyInvariant_of_uniformlyAttracts
    (fun τ hτ ↦ by ext y; simp [hfix τ hτ]) hA.isCompact.isClosed
    (hA.uniformlyAttracts isBounded_singleton) rfl

/-! ### Part 5: Section 5 — Theorem 5.1 (``), Full-Space Obstruction, and
Non-Vacuity -/

/-- Theorem 5.1 (``, `AttractorFDE_Revision.tex:683-689`): if a continuous
semigroup $\{T_\tau\}_{\tau \ge 0}$ on $\mathfrak{C}$ admits a closed, bounded, positively
invariant absorbing set $\mathfrak{B}$ and is asymptotically compact, then
$\mathfrak{A} = \bigcap_{t \ge 0} T_t(\mathfrak{B}) = \omega(\mathfrak{B})$ is its unique compact
global attractor. -/
theorem theorem_thmattr {d : ℕ} {T : ℝ → HalfLineCont d → HalfLineCont d}
    {B : Set (HalfLineCont d)}
    (hT : Dynamics.Semigroup.IsContinuousSemigroup T) (hB_closed : IsClosed B)
    (hB_bdd : IsBounded B) (hB_inv : IsForwardInvariant T B)
    (hB_abs : Dynamics.Semigroup.IsAbsorbingSet T B)
    (hT_ac : Dynamics.Semigroup.IsAsymptoticallyCompact T) :
    Dynamics.Semigroup.IsCompactGlobalAttractor T (⋂ t ≥ (0 : ℝ), T t '' B) ∧
      (⋂ t ≥ (0 : ℝ), T t '' B) = omegaLimit atTop T B := by
  have hattr := Dynamics.Semigroup.isCompactGlobalAttractor_omegaLimit_of_isAsymptoticallySmooth
    hT hB_bdd hB_abs (Dynamics.Semigroup.isAsymptoticallySmooth_of_isAsymptoticallyCompact hT_ac)
  have heq : (⋂ t ≥ (0 : ℝ), T t '' B) = omegaLimit atTop T B := by
    refine Subset.antisymm ?_ ?_
    · rw [Dynamics.Semigroup.omegaLimit_atTop_eq_biInter_tailOrbit]
      exact iInter₂_mono fun t ht ↦ by
        rw [Dynamics.Semigroup.tailOrbit_eq_image_of_isForwardInvariant hT hB_inv ht]
        exact subset_closure
    · have hsubB : omegaLimit atTop T B ⊆ B := by
        simpa only [hB_closed.closure_eq] using
          Dynamics.Semigroup.omegaLimit_subset_closure_of_isForwardInvariant hB_inv
      exact subset_iInter₂ fun t ht ↦ by
        rw [← hattr.isStrictlyInvariant ht]; exact image_mono hsubB
  exact ⟨heq ▸ hattr, heq⟩

/-- Full-space obstruction for Section 5: on the full Fréchet space
$(\mathfrak{C}, \rho) = \mathrm{HalfLineCont}\, d$ with bounded metric $\rho \le 1$, for every
dimension $d \ge 1$, $\alpha \in (0, 1)$, and globally Lipschitz $g : \mathbb{R}^d \to
\mathbb{R}^d$, the Caputo semigroup `caputoSemigroupOp α g` is not asymptotically compact.
Indeed, $\mathfrak{C}$ itself is metric-bounded, while forcings vanishing on $[0, \tau]$ and
growing linearly after $\tau$ yield arbitrarily large values of $(T_\tau f)(1)$ for every
$\tau \ge 0$. -/
theorem not_isAsymptoticallyCompact_caputoSemigroupOp {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hα : α ∈ Ioo 0 1)
    (hg : ∃ L ≥ (0 : ℝ), ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    ¬ Dynamics.Semigroup.IsAsymptoticallyCompact (caputoSemigroupOp α g) := by
  rw [Dynamics.Semigroup.isAsymptoticallyCompact_iff]
  rintro ⟨K, hK_comp, hK_attr⟩
  have huniv_bdd : IsBounded (Set.univ : Set (HalfLineCont d)) :=
    Metric.isBounded_iff.mpr ⟨1, fun f _ h _ ↦ dist_halfLineCont_le_one f h⟩
  have hattr_univ := Dynamics.Semigroup.uniformlyAttracts_iff.mp (hK_attr Set.univ huniv_bdd)
  let t₁ : Ici (0 : ℝ) := ⟨1, zero_le_one⟩
  have heval_cont : Continuous (fun f : HalfLineCont d ↦ f.toContinuousMap t₁) := by
    rw [continuous_iff_continuousAt]
    intro f
    have hunif := (halfLineCont_tendsto_iff_tendstoUniformlyOn (u := id) (l := 𝓝 f)
      (f := f)).mp tendsto_id {t₁} isCompact_singleton
    exact hunif.tendsto_at (mem_singleton t₁)
  obtain ⟨R, hR⟩ := (hK_comp.image heval_cont).isBounded.subset_closedBall 0
  set R₀ : ℝ := max R 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right R 0
  have hK_bd : ∀ k ∈ K, ‖k.toContinuousMap t₁‖ ≤ R₀ := fun k hk ↦ by
    have hmem : k.toContinuousMap t₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
      hR ⟨k, hk, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨L, hL_nn, hLip⟩ := hg
  have hg_cont : Continuous g := continuous_of_lipschitz ⟨L, hL_nn, hLip⟩
  have hlow : ∀ τ ≥ (0 : ℝ),
      ENNReal.ofReal (1 / 4) ≤
        Metric.hausdorffESemidist (caputoSemigroupOp α g τ '' Set.univ) K := by
    intro τ hτ
    let cτ : EuclideanSpace ℝ (Fin d) := (caputoSemigroupOp α g τ 0).toContinuousMap t₁
    let v : EuclideanSpace ℝ (Fin d) := (R₀ + 2) • e₀ - cτ
    let f : HalfLineCont d :=
      ⟨⟨fun r ↦ (max (r.1 - τ) 0) • v,
        ((continuous_subtype_val.sub continuous_const).max continuous_const).smul
          continuous_const⟩⟩
    have hf_zero_on :
        ∀ s ∈ Icc 0 τ, extendHalfLine f s = extendHalfLine (0 : HalfLineCont d) s := by
      intro s hs
      rw [extendHalfLine_of_nonneg f hs.1, extendHalfLine_of_nonneg 0 hs.1,
        HalfLineCont.zero_apply]
      change (max (s - τ) 0) • v = 0
      rw [max_eq_right (sub_nonpos.mpr hs.2), zero_smul]
    have hxf_sol :=
      isForcingVolterraSol_iff.mp (isForcingVolterraSol_forcingSol hα ⟨L, hL_nn, hLip⟩ f)
    have hx0_sol :=
      isForcingVolterraSol_iff.mp (isForcingVolterraSol_forcingSol hα ⟨L, hL_nn, hLip⟩ 0)
    have hsol_eq : ∀ s ∈ Icc 0 τ, forcingSol α g f s = forcingSol α g 0 s :=
      volterra_unique_on_Icc (G := fun _ u ↦ g u) (f := extendHalfLine (0 : HalfLineCont d))
        hα.1 hτ hL_nn (fun _ _ u v ↦ hLip u v)
        (hxf_sol.1.mono Icc_subset_Ici_self) (hx0_sol.1.mono Icc_subset_Ici_self)
        (hg_cont.comp_continuousOn (hxf_sol.1.mono Icc_subset_Ici_self))
        (hg_cont.comp_continuousOn (hx0_sol.1.mono Icc_subset_Ici_self))
        (fun s hs ↦ by rw [hxf_sol.2 s hs.1, hf_zero_on s hs]; rfl)
        (fun s hs ↦ by rw [hx0_sol.2 s hs.1]; rfl)
    have heval_Tf : (caputoSemigroupOp α g τ f).toContinuousMap t₁ = (R₀ + 2) • e₀ := by
      rw [caputoSemigroupOp_apply hα ⟨L, hL_nn, hLip⟩ hτ f t₁]
      have hT0 := caputoSemigroupOp_apply hα ⟨L, hL_nn, hLip⟩ hτ 0 t₁
      rw [HalfLineCont.zero_apply, zero_add] at hT0
      have hint_eq :
          (∫ s in Ioo 0 τ, ((τ + t₁.1 - s) ^ (α - 1)) • g (forcingSol α g f s)) =
            ∫ s in Ioo 0 τ, ((τ + t₁.1 - s) ^ (α - 1)) • g (forcingSol α g 0 s) :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [hsol_eq s ⟨hs.1.le, hs.2.le⟩]
      rw [hint_eq, ← hT0]
      change (max (τ + 1 - τ) 0) • v + cτ = (R₀ + 2) • e₀
      rw [show τ + 1 - τ = 1 by ring, max_eq_left zero_le_one, one_smul]
      simp [v]
    have hdist_ge : ∀ k ∈ K, (1 / 4 : ℝ) ≤ dist (caputoSemigroupOp α g τ f) k := by
      intro k hk
      have hnorm_ge : (1 : ℝ) ≤ ‖(caputoSemigroupOp α g τ f).toContinuousMap t₁ -
          k.toContinuousMap t₁‖ := by
        have h1 : ‖(R₀ + 2) • e₀‖ = R₀ + 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), he₀_norm, mul_one]
        have h2 := norm_sub_norm_le ((R₀ + 2) • e₀) (k.toContinuousMap t₁)
        rw [heval_Tf]
        linarith [hK_bd k hk]
      have hsn_ge : (1 : ℝ) ≤ seminorm 1 (caputoSemigroupOp α g τ f) k :=
        hnorm_ge.trans (norm_sub_le_seminorm (t := t₁) (by norm_num [t₁]))
      have hft_ge : (1 / 4 : ℝ) ≤ frechetTerm 0 (caputoSemigroupOp α g τ f) k := by
        dsimp only [frechetTerm]
        have hdiv : (1 / 2 : ℝ) ≤ seminorm 1 (caputoSemigroupOp α g τ f) k /
            (1 + seminorm 1 (caputoSemigroupOp α g τ f) k) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]
          linarith
        norm_num
        linarith
      exact hft_ge.trans (frechetTerm_le_dist 0 _ _)
    have hinf_ge : ENNReal.ofReal (1 / 4) ≤ Metric.infEDist (caputoSemigroupOp α g τ f) K := by
      rw [Metric.le_infEDist]
      intro k hk
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hdist_ge k hk)
    rw [Metric.hausdorffESemidist_def]
    exact hinf_ge.trans (le_iSup₂_of_le (caputoSemigroupOp α g τ f) ⟨f, mem_univ f, rfl⟩ le_rfl)
  have hev := (ENNReal.tendsto_nhds_zero.mp hattr_univ) (ENNReal.ofReal (1 / 8))
    (ENNReal.ofReal_pos.mpr (by norm_num))
  rcases (hev.and (eventually_ge_atTop (0 : ℝ))).exists with ⟨τ, hτ_le, hτ_nn⟩
  have hlt : ENNReal.ofReal (1 / 8) < ENNReal.ofReal (1 / 4) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact not_lt_of_ge ((hlow τ hτ_nn).trans hτ_le) hlt

/-- Full-space corollary for Section 5: for every $d \ge 1$, $\alpha \in (0, 1)$, and globally
Lipschitz $g$, the Caputo semigroup `caputoSemigroupOp α g` admits no compact global attractor on
the full bounded-metric Fréchet space `HalfLineCont d`. -/
theorem not_exists_isCompactGlobalAttractor_caputoSemigroupOp {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hα : α ∈ Ioo 0 1)
    (hg : ∃ L ≥ (0 : ℝ), ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    ¬ ∃ A : Set (HalfLineCont d),
      Dynamics.Semigroup.IsCompactGlobalAttractor (caputoSemigroupOp α g) A :=
  fun ⟨_, hA⟩ ↦ not_isAsymptoticallyCompact_caputoSemigroupOp hd hα hg hA.isAsymptoticallyCompact

/-- Nonlinear radial-shrink semigroup on `HalfLineCont d` given by
$(T_\tau f)(\theta) = (1 + \max(\tau, 0) \|f(\theta)\|)^{-1} f(\theta)$, used to witness
non-vacuity of `theorem_thmattr`. -/
noncomputable def radialShrinkSemigroup (d : ℕ) (τ : ℝ) (f : HalfLineCont d) : HalfLineCont d :=
  ⟨⟨fun θ ↦ (((1 : ℝ) + max τ 0 * ‖f.toContinuousMap θ‖)⁻¹ : ℝ) • f.toContinuousMap θ,
    (Continuous.inv₀ (continuous_const.add
      (continuous_const.mul f.toContinuousMap.continuous.norm)) fun θ ↦ by
        change (1 : ℝ) + max τ 0 * ‖f.toContinuousMap θ‖ ≠ 0
        linarith [mul_nonneg (le_max_right τ 0) (norm_nonneg (f.toContinuousMap θ))]).smul
      f.toContinuousMap.continuous⟩⟩

/-- Pointwise evaluation of `radialShrinkSemigroup`. -/
@[simp]
lemma radialShrinkSemigroup_apply (d : ℕ) (τ : ℝ) (f : HalfLineCont d) (θ : Ici (0 : ℝ)) :
    (radialShrinkSemigroup d τ f).toContinuousMap θ =
      (1 + max τ 0 * ‖f.toContinuousMap θ‖)⁻¹ • f.toContinuousMap θ := by rfl

/-- Non-vacuity witness for Theorem 5.1 (``): `radialShrinkSemigroup d` satisfies
every hypothesis of `theorem_thmattr` with the closed unit sup-norm ball
$B = \{f \in \mathfrak{C} : \forall \theta \ge 0,\; \|f(\theta)\| \le 1\}$, yielding the compact
global attractor $\{0\}$. -/
theorem theorem_thmattr_nonvacuous (d : ℕ) :
    let B : Set (HalfLineCont d) := {f | ∀ θ : Ici (0 : ℝ), ‖f.toContinuousMap θ‖ ≤ 1}
    Dynamics.Semigroup.IsContinuousSemigroup (radialShrinkSemigroup d) ∧
    IsClosed B ∧
    IsBounded B ∧
    IsForwardInvariant (radialShrinkSemigroup d) B ∧
    Dynamics.Semigroup.IsAbsorbingSet (radialShrinkSemigroup d) B ∧
    Dynamics.Semigroup.IsAsymptoticallyCompact (radialShrinkSemigroup d) ∧
    (⋂ t ≥ (0 : ℝ), radialShrinkSemigroup d t '' B) = {0} ∧
    Dynamics.Semigroup.IsCompactGlobalAttractor (radialShrinkSemigroup d) {0} := by
  intro B
  have hnorm_apply : ∀ (τ : ℝ) (f : HalfLineCont d) (θ : Ici (0 : ℝ)),
      ‖(radialShrinkSemigroup d τ f).toContinuousMap θ‖ =
        ‖f.toContinuousMap θ‖ / (1 + max τ 0 * ‖f.toContinuousMap θ‖) := fun τ f θ ↦ by
    have hden : 0 < 1 + max τ 0 * ‖f.toContinuousMap θ‖ := by
      linarith [mul_nonneg (le_max_right τ 0) (norm_nonneg (f.toContinuousMap θ))]
    rw [radialShrinkSemigroup_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden),
      inv_mul_eq_div]
  have hnorm_le_inv : ∀ {τ : ℝ} (hτ : 0 < τ) (f : HalfLineCont d) (θ : Ici (0 : ℝ)),
      ‖(radialShrinkSemigroup d τ f).toContinuousMap θ‖ ≤ 1 / τ := fun {τ} hτ f θ ↦ by
    rw [hnorm_apply, max_eq_left hτ.le]; have hv := norm_nonneg (f.toContinuousMap θ)
    rw [div_le_div_iff₀ (by nlinarith) hτ]; nlinarith
  have hcont_semi : Dynamics.Semigroup.IsContinuousSemigroup (radialShrinkSemigroup d) := by
    rw [Dynamics.Semigroup.isContinuousSemigroup_iff]
    refine ⟨fun f ↦ HalfLineCont.ext fun θ ↦ by simp,
      fun τ₁ τ₂ hτ₁ hτ₂ f ↦ HalfLineCont.ext fun θ ↦ ?_, fun τ hτ ↦ ?_⟩
    · simp only [radialShrinkSemigroup_apply, max_eq_left hτ₁, max_eq_left hτ₂,
        max_eq_left (add_nonneg hτ₁ hτ₂)]
      rw [smul_smul]; congr 1
      have hden2 : 0 < 1 + τ₂ * ‖f.toContinuousMap θ‖ := by
        linarith [mul_nonneg hτ₂ (norm_nonneg (f.toContinuousMap θ))]
      have hnorm2 : ‖(1 + τ₂ * ‖f.toContinuousMap θ‖)⁻¹ • f.toContinuousMap θ‖ =
          ‖f.toContinuousMap θ‖ / (1 + τ₂ * ‖f.toContinuousMap θ‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden2), inv_mul_eq_div]
      rw [hnorm2,
        show 1 + τ₁ * (‖f.toContinuousMap θ‖ / (1 + τ₂ * ‖f.toContinuousMap θ‖)) =
          (1 + (τ₁ + τ₂) * ‖f.toContinuousMap θ‖) / (1 + τ₂ * ‖f.toContinuousMap θ‖) by
            field_simp [hden2.ne']; ring,
        inv_div, div_mul_eq_mul_div, mul_inv_cancel₀ hden2.ne', one_div]
    · refine Metric.continuous_iff.mpr fun f ε hε ↦ ?_
      obtain ⟨N, htail⟩ := exists_pow_half_lt (half_pos hε)
      set η_val : ℝ := ε / 4
      refine ⟨(1 / 2 : ℝ) ^ (N + 1) * (η_val / (1 + η_val)), by positivity, fun h hdist ↦ ?_⟩
      have hsn_fh := seminorm_lt_of_dist_lt (by positivity : 0 < η_val) hdist
      have hsn_T : seminorm (N + 1) (radialShrinkSemigroup d τ h)
          (radialShrinkSemigroup d τ f) ≤ 2 * seminorm (N + 1) h f :=
        seminorm_le_iff.mpr fun θ hθ ↦ by
          simp only [radialShrinkSemigroup_apply, max_eq_left hτ]
          set u := h.toContinuousMap θ; set v := f.toContinuousMap θ
          set a : ℝ := 1 + τ * ‖u‖; set b : ℝ := 1 + τ * ‖v‖
          have ha : 1 ≤ a := by dsimp only [a]; linarith [mul_nonneg hτ (norm_nonneg u)]
          have hb : 1 ≤ b := by dsimp only [b]; linarith [mul_nonneg hτ (norm_nonneg v)]
          have hsplit : a⁻¹ • u - b⁻¹ • v = a⁻¹ • (u - v) + ((b - a) / (a * b)) • v := by
            have hcoeff : ((b - a) / (a * b)) - a⁻¹ = -b⁻¹ := by
              field_simp [show a ≠ 0 by linarith, show b ≠ 0 by linarith]; ring
            rw [smul_sub, sub_eq_add_neg, sub_eq_add_neg, add_assoc]; congr 1
            rw [← neg_smul, ← neg_smul, ← add_smul, add_comm, ← sub_eq_add_neg, hcoeff]
          have hba : |b - a| ≤ τ * ‖u - v‖ := by
            rw [show b - a = τ * (‖v‖ - ‖u‖) by dsimp only [a, b]; ring, abs_mul,
              abs_of_nonneg hτ, norm_sub_rev]
            exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le v u) hτ
          have h1 : ‖a⁻¹ • (u - v)‖ ≤ ‖u - v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
            exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ha)
          have h2 : ‖((b - a) / (a * b)) • v‖ ≤ ‖u - v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < a * b)]
            have hτv : τ * ‖v‖ ≤ a * b :=
              (show τ * ‖v‖ ≤ b by dsimp only [b]; linarith).trans
                (le_mul_of_one_le_left (by linarith) ha)
            calc |b - a| / (a * b) * ‖v‖ ≤ (τ * ‖u - v‖) / (a * b) * ‖v‖ := by gcongr
              _ = (τ * ‖v‖ / (a * b)) * ‖u - v‖ := by ring
              _ ≤ 1 * ‖u - v‖ :=
                  mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hτv) (norm_nonneg _)
              _ = ‖u - v‖ := one_mul _
          have htot : ‖a⁻¹ • u - b⁻¹ • v‖ ≤ 2 * ‖u - v‖ := by
            rw [hsplit]; linarith [norm_add_le (a⁻¹ • (u - v)) (((b - a) / (a * b)) • v)]
          exact htot.trans (mul_le_mul_of_nonneg_left (norm_sub_le_seminorm hθ) zero_le_two)
      have hle := dist_halfLineCont_le_seminorm_add_tail N
        (radialShrinkSemigroup d τ h) (radialShrinkSemigroup d τ f)
      dsimp only [η_val] at hsn_fh; linarith
  have hB_closed : IsClosed B := by
    rw [show B = ⋂ θ : Ici (0 : ℝ), {f : HalfLineCont d | ‖f.toContinuousMap θ‖ ≤ 1} by
      ext f; simp [B]]
    refine isClosed_iInter fun θ ↦ isClosed_le ?_ continuous_const
    exact (continuous_iff_continuousAt.mpr fun f ↦
      ((halfLineCont_tendsto_iff_tendstoUniformlyOn (u := id) (l := 𝓝 f) (f := f)).mp
        tendsto_id {θ} isCompact_singleton).tendsto_at (mem_singleton θ)).norm
  have hB_bdd : IsBounded B :=
    Metric.isBounded_iff.mpr ⟨1, fun f _ h _ ↦ dist_halfLineCont_le_one f h⟩
  have hB_inv : IsForwardInvariant (radialShrinkSemigroup d) B := fun τ hτ f hf θ ↦ by
    rw [hnorm_apply, max_eq_left hτ]
    exact (div_le_self (norm_nonneg _)
      (by linarith [mul_nonneg hτ (norm_nonneg (f.toContinuousMap θ))])).trans (hf θ)
  have hB_abs : Dynamics.Semigroup.IsAbsorbingSet (radialShrinkSemigroup d) B := by
    rw [Dynamics.Semigroup.isAbsorbingSet_iff]; intro D _
    refine ⟨1, zero_le_one, fun t ht _ ⟨f, _, hf⟩ θ ↦ ?_⟩
    rw [← hf]
    exact (hnorm_le_inv (lt_of_lt_of_le zero_lt_one ht) f θ).trans
      (div_le_one_of_le₀ ht (by linarith))
  have hdist_zero : ∀ {t : ℝ} (ht : 0 < t) (f : HalfLineCont d),
      dist (radialShrinkSemigroup d t f) 0 ≤ 1 / t := fun {t} ht f ↦ by
    rw [dist_halfLineCont_def]
    refine ((summable_frechetTerm _ _).tsum_le_tsum (fun n ↦ ?_)
      (summable_half_pow_succ.mul_right (1 / t))).trans_eq
      (by rw [tsum_mul_right, tsum_half_pow_succ, one_mul])
    dsimp only [frechetTerm]
    have hsn_nn := seminorm_nonneg (n + 1) (radialShrinkSemigroup d t f) 0
    have hsn : seminorm (n + 1) (radialShrinkSemigroup d t f) 0 ≤ 1 / t :=
      seminorm_le_iff.mpr fun θ _ ↦ by
        simpa only [HalfLineCont.zero_apply, sub_zero] using hnorm_le_inv ht f θ
    exact mul_le_mul_of_nonneg_left ((div_le_self hsn_nn (by linarith)).trans hsn) (by positivity)
  have hT_ac : Dynamics.Semigroup.IsAsymptoticallyCompact (radialShrinkSemigroup d) := by
    rw [Dynamics.Semigroup.isAsymptoticallyCompact_iff]
    refine ⟨{0}, isCompact_singleton, fun D _ ↦
      uniformlyAttracts_singleton_of_bound (φ := fun t ↦ 1 / t)
        (tendsto_const_nhds.div_atTop tendsto_id) ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht f _; exact hdist_zero ht f
  have hA_eq : (⋂ t ≥ (0 : ℝ), radialShrinkSemigroup d t '' B) = {0} := by
    ext f; simp only [mem_iInter, mem_image, mem_singleton_iff]
    refine ⟨fun h ↦ eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg),
      fun hf t _ ↦ ⟨0, fun _ ↦ by simp, HalfLineCont.ext fun _ ↦ by simp [hf]⟩⟩
    by_contra hpos; push Not at hpos
    set t : ℝ := 2 / dist f 0; obtain ⟨g, _, hgf⟩ := h t (by positivity)
    have hd := hdist_zero (by positivity : 0 < t) g; rw [hgf] at hd
    have : 1 / t = dist f 0 / 2 := by dsimp only [t]; field_simp [hpos.ne']
    linarith
  have hmain := theorem_thmattr hcont_semi hB_closed hB_bdd hB_inv hB_abs hT_ac
  rw [hA_eq] at hmain
  exact ⟨hcont_semi, hB_closed, hB_bdd, hB_inv, hB_abs, hT_ac, hA_eq, hmain.1⟩

end Papers.arxiv_2108_11715

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Gyuyoung Hwang, Hansol Park,
   "Emergent behaviors of homogeneous Lohe Hermitian sphere particles under time-delayed
   interactions", arXiv:2101.03451 (v1), https://arxiv.org/abs/2101.03451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03451.Defs

import PaperLib.Analysis.ODE.Razumikhin
import PaperLib.Analysis.ODE.UnitaryPropagator
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2101_03451.SystemReductions
import Papers.arxiv_2101_03451.WellPosednessSpecial
import Papers.arxiv_2101_03451.ZeroDelaySplitting

/-!
# Delayed Real Lohe Sphere Complete Aggregation

This module formalizes Section 2.3 (`Proposition 2.2`, `\eqref{B-6}`) of `arXiv:2101.03451v1`
under standard Lean axioms: rotating-frame orthogonal reduction, initial-interval diameter trapping
on `[0, τ]`, and Razumikhin-type upper-right Dini decay for the squared ensemble diameter yield
`Tendsto (fun t ↦ realEnsembleDiam hN (x t)) atTop (𝓝 0)` under `N ≥ 3`, `κ > 0`,
`0 < τ < 1 / (8 * (d * ‖Ω‖_∞ + 2 * κ))`, and initial diameter `< 1 / 8`
for any given solution (`delayedLS_completeAggregation_of_sol`) and unconditionally from the
continuous initial history `φ` (`delayedLS_completeAggregation`).

## Main declarations

* `delayedLS_completeAggregation_of_sol`, `delayedLS_completeAggregation`

## Source correspondence

* `arXiv:2101.03451v1`, Section 2.3 (`Proposition 2.2`, `\eqref{B-6}`):
  `delayedLS_completeAggregation_of_sol`, `delayedLS_completeAggregation`.

## Formalization notes

None.
-/

public section

open Filter Finset Function Metric Real Set Topology
open scoped BigOperators ComplexConjugate Matrix NNReal

namespace Papers.arxiv_2101_03451

/-! ### Delayed Real Lohe Sphere Complete Aggregation -/

section DelayedSphere

open scoped Matrix.Norms.Operator

private lemma realEnsembleDiam_nonneg {d N : ℕ} (hN : 0 < N) (x : Fin N → RealSphereVec d) :
    0 ≤ realEnsembleDiam hN x :=
  le_trans (norm_nonneg _) (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖x p.1 - x p.2‖)
    (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))

private lemma norm_sub_le_realEnsembleDiam {d N : ℕ} (hN : 0 < N) (x : Fin N → RealSphereVec d)
    (i j : Fin N) :
    ‖x i - x j‖ ≤ realEnsembleDiam hN x :=
  Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖x p.1 - x p.2‖) (Finset.mem_univ (i, j))

private lemma realEnsembleDiam_le {d N : ℕ} (hN : 0 < N) {x : Fin N → RealSphereVec d} {c : ℝ}
    (h : ∀ i j : Fin N, ‖x i - x j‖ ≤ c) :
    realEnsembleDiam hN x ≤ c :=
  Finset.sup'_le _ _ fun p _ ↦ h p.1 p.2

private lemma continuousOn_realEnsembleDiam {d N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin N → RealSphereVec d} {s : Set ℝ} (hx : ContinuousOn x s) :
    ContinuousOn (fun t ↦ realEnsembleDiam hN (x t)) s := by
  have h_ic : ∀ i j : Fin N, ContinuousOn (fun t ↦ ‖x t i - x t j‖) s :=
    fun i j ↦ ((continuousOn_pi.mp hx i).sub (continuousOn_pi.mp hx j)).norm
  classical
  have hind : ∀ (T : Finset (Fin N × Fin N)) (hT : T.Nonempty),
      ContinuousOn (fun t ↦ T.sup' hT (fun p ↦ ‖x t p.1 - x t p.2‖)) s := fun T hT ↦ by
    induction T using Finset.induction_on with
    | empty => exact absurd rfl hT.ne_empty
    | @insert a T _ ih =>
      rcases T.eq_empty_or_nonempty with rfl | hT'
      · simpa using h_ic a.1 a.2
      · rw [show (fun t ↦ (insert a T).sup' hT (fun p ↦ ‖x t p.1 - x t p.2‖)) =
          fun t ↦ ‖x t a.1 - x t a.2‖ ⊔ T.sup' hT' (fun p ↦ ‖x t p.1 - x t p.2‖) from
            funext fun t ↦ Finset.sup'_insert hT' (f := fun p ↦ ‖x t p.1 - x t p.2‖)]
        exact (h_ic a.1 a.2).sup (ih hT')
  simpa only [realEnsembleDiam_def] using
    hind Finset.univ ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩

private lemma norm_toEuclideanLin_le_dim_mul_entryMaxNorm {d : ℕ}
    (Ω : Matrix (Fin d) (Fin d) ℝ) (v : RealSphereVec d) :
    ‖Ω.toEuclideanLin v‖ ≤ (d : ℝ) * Matrix.entryMaxNorm Ω * ‖v‖ := by
  let m : ℝ := Matrix.entryMaxNorm Ω
  have hm : 0 ≤ m := Matrix.entryMaxNorm_nonneg Ω
  have hsq : ‖Ω.toEuclideanLin v‖ ^ 2 ≤ ((d : ℝ) * m * ‖v‖) ^ 2 := by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hv_sq : ∑ β : Fin d, |v β| ^ 2 = ‖v‖ ^ 2 := by
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Real.norm_eq_abs]
    have hrow : ∀ α : Fin d,
        ‖(Ω.toEuclideanLin v) α‖ ^ 2 ≤ m ^ 2 * ((d : ℝ) * ‖v‖ ^ 2) := fun α ↦ by
      have h1 : ‖(Ω.toEuclideanLin v) α‖ ≤ m * ∑ β : Fin d, |v β| := by
        change |∑ β : Fin d, Ω α β * v β| ≤ m * ∑ β : Fin d, |v β|
        rw [Finset.mul_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (Matrix.abs_entry_le_entryMaxNorm Ω α β) (abs_nonneg _))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun β ↦ |v β|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
        hv_sq] at hcs
      calc
        ‖(Ω.toEuclideanLin v) α‖ ^ 2 ≤ (m * ∑ β : Fin d, |v β|) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg ((Ω.toEuclideanLin v) α)]) h1
        _ = m ^ 2 * (∑ β : Fin d, |v β|) ^ 2 := by ring
        _ ≤ m ^ 2 * ((d : ℝ) * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg m)
    calc
      ∑ α : Fin d, ‖(Ω.toEuclideanLin v) α‖ ^ 2 ≤ ∑ _α : Fin d, m ^ 2 * ((d : ℝ) * ‖v‖ ^ 2) :=
        Finset.sum_le_sum fun α _ ↦ hrow α
      _ = ((d : ℝ) * m * ‖v‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hdmv : 0 ≤ (d : ℝ) * m * ‖v‖ := by positivity
  nlinarith [norm_nonneg (Ω.toEuclideanLin v), hdmv]

private lemma norm_exp_smul_sub_self_le {d : ℕ}
    (Ω : Matrix (Fin d) (Fin d) ℝ) (hΩ : Ω ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℝ))
    (s : ℝ) (v : RealSphereVec d) :
    ‖(NormedSpace.exp (s • Ω)).toEuclideanLin v - v‖ ≤
      (d : ℝ) * Matrix.entryMaxNorm Ω * |s| * ‖v‖ := by
  have hΩ_skew : Ωᴴ = -Ω := by
    simpa [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose] using hΩ
  let γ : ℝ → RealSphereVec d := fun r ↦ (NormedSpace.exp (r • Ω)).toEuclideanLin v
  have hderiv : ∀ r : ℝ,
      HasDerivWithinAt γ ((NormedSpace.exp (r • Ω)).toEuclideanLin (Ω.toEuclideanLin v))
        Set.univ r := fun r ↦
    (hasDerivAt_exp_smul_toEuclideanLin Ω (hasDerivAt_const r v)).hasDerivWithinAt.congr_deriv
      (by rw [add_zero])
  have hbound : ∀ r ∈ (Set.univ : Set ℝ),
      ‖(NormedSpace.exp (r • Ω)).toEuclideanLin (Ω.toEuclideanLin v)‖ ≤
        (d : ℝ) * Matrix.entryMaxNorm Ω * ‖v‖ := fun r _ ↦ by
    rw [norm_toEuclideanLin_unitary (Matrix.exp_mem_unitaryGroup_of_isSkewAdjoint hΩ_skew r)]
    exact norm_toEuclideanLin_le_dim_mul_entryMaxNorm Ω v
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun r _ ↦ hderiv r) hbound
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
  have hγ0 : γ 0 = v := by simp [γ, NormedSpace.exp_zero]
  rw [hγ0, sub_zero, Real.norm_eq_abs] at hmvt
  exact hmvt.trans_eq (by ring)

private lemma realEnsembleDiam_sq_eq_sup' {d N : ℕ} (hN : 0 < N)
    (x : Fin N → RealSphereVec d) :
    (realEnsembleDiam hN x) ^ 2 =
      (Finset.univ : Finset (Fin N × Fin N)).sup'
        ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ (fun p ↦ ‖x p.1 - x p.2‖ ^ 2) := by
  refine le_antisymm ?_ ?_
  · rw [realEnsembleDiam_def]
    have hM_nonneg : 0 ≤ (Finset.univ : Finset (Fin N × Fin N)).sup'
        ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ (fun p ↦ ‖x p.1 - x p.2‖ ^ 2) :=
      le_trans (sq_nonneg _) (Finset.le_sup'
        (f := fun p : Fin N × Fin N ↦ ‖x p.1 - x p.2‖ ^ 2)
        (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))
    have hsup_le : (Finset.univ : Finset (Fin N × Fin N)).sup'
        ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ (fun p ↦ ‖x p.1 - x p.2‖) ≤
        Real.sqrt ((Finset.univ : Finset (Fin N × Fin N)).sup'
          ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ (fun p ↦ ‖x p.1 - x p.2‖ ^ 2)) :=
      Finset.sup'_le _ _ fun p hp ↦ le_trans (by simp) (Real.le_sqrt_of_sq_le
        (Finset.le_sup' (f := fun q : Fin N × Fin N ↦ ‖x q.1 - x q.2‖ ^ 2) hp))
    calc
      ((Finset.univ : Finset (Fin N × Fin N)).sup'
          ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ (fun p ↦ ‖x p.1 - x p.2‖)) ^ 2
          ≤ (Real.sqrt ((Finset.univ : Finset (Fin N × Fin N)).sup'
              ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ (fun p ↦ ‖x p.1 - x p.2‖ ^ 2))) ^ 2 :=
            sq_le_sq'
              (by linarith [realEnsembleDiam_nonneg hN x, realEnsembleDiam_def hN x]) hsup_le
      _ = (Finset.univ : Finset (Fin N × Fin N)).sup'
            ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ (fun p ↦ ‖x p.1 - x p.2‖ ^ 2) :=
            Real.sq_sqrt hM_nonneg
  · exact Finset.sup'_le _ _ fun p hp ↦
      sq_le_sq' (by linarith [norm_nonneg (x p.1 - x p.2), realEnsembleDiam_nonneg hN x])
        (Finset.le_sup' (f := fun q : Fin N × Fin N ↦ ‖x q.1 - x q.2‖) hp)

private lemma eq_of_sq_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [sq_eq_zero_iff, eq_comm] using h.symm
  · nlinarith [ha_pos, hb]

private lemma le_of_sq_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · exact hb
  · nlinarith [ha_pos, hb]

private lemma delayedLS_rotated_pair_deriv_le (κ : ℝ) {d N : ℕ} (hN_pos : 0 < N) (hN : 3 ≤ N)
    (hκ : 0 < κ) {τ ω : ℝ} (hτ : 0 < τ) (hω_nonneg : 0 ≤ ω) (hω1κ_tau : (ω + κ) * τ < 1 / 8)
    (R : Matrix (Fin d) (Fin d) ℝ) (hR_unit : R ∈ Matrix.unitaryGroup (Fin d) ℝ)
    (hR_diff : ∀ v : RealSphereVec d, ‖v‖ = 1 → ‖R.toEuclideanLin v - v‖ ≤ ω * τ)
    (w w' : ℝ → Fin N → RealSphereVec d)
    (hw_norm : ∀ t ∈ Set.Ici (-τ), ∀ j : Fin N, ‖w t j‖ = 1)
    (hw_lip_tau : ∀ t ≥ τ, ∀ j : Fin N, ‖w t j - w (t - τ) j‖ ≤ κ * τ)
    (hw_deriv : ∀ t ∈ Set.Ioi 0, ∀ j : Fin N, HasDerivAt (fun u ↦ w u j) (w' t j) t)
    (hw'_eq : ∀ t > 0, ∀ j : Fin N, w' t j = (κ / (N : ℝ)) • ∑ k ∈ Finset.univ.erase j,
      (R.toEuclideanLin (w (t - τ) k) -
        inner ℝ (R.toEuclideanLin (w (t - τ) k)) (w t j) • w t j))
    (s Dt Ds : ℝ) (hs : 0 ≤ s) (i j : Fin N) (hij : i ≠ j)
    (hDt_norm_le : ∀ a b : Fin N, ‖w (τ + s) a - w (τ + s) b‖ ≤ Dt)
    (hDs_norm_le : ∀ a b : Fin N, ‖w s a - w s b‖ ≤ Ds)
    (hDs_ub : Dt ≤ 17 / 64)
    (hDdel_ub : Ds ≤ (8 / 7) * Dt)
    (hij_eq : ‖w (τ + s) i - w (τ + s) j‖ = Dt) :
    HasDerivAt (fun u ↦ ‖w (τ + u) i - w (τ + u) j‖ ^ 2)
      (2 * inner ℝ (w (τ + s) i - w (τ + s) j) (w' (τ + s) i - w' (τ + s) j)) s ∧
      2 * inner ℝ (w (τ + s) i - w (τ + s) j) (w' (τ + s) i - w' (τ + s) j) ≤
        -(κ / 20) * Dt ^ 2 := by
  have hN_real : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have hts_pos : 0 < τ + s := by linarith
  have hts_mem : τ + s ∈ Set.Ici (-τ) := Set.mem_Ici.mpr (by linarith)
  have hs_mem : s ∈ Set.Ici (-τ) := Set.mem_Ici.mpr (by linarith)
  have hd_i : HasDerivAt (fun u ↦ w (τ + u) i) (w' (τ + s) i) s :=
    ((hw_deriv (τ + s) hts_pos i).scomp s ((hasDerivAt_id s).const_add τ)).congr_deriv
      (one_smul ℝ _)
  have hd_j : HasDerivAt (fun u ↦ w (τ + u) j) (w' (τ + s) j) s :=
    ((hw_deriv (τ + s) hts_pos j).scomp s ((hasDerivAt_id s).const_add τ)).congr_deriv
      (one_smul ℝ _)
  have hd_sq : HasDerivAt (fun u ↦ ‖w (τ + u) i - w (τ + u) j‖ ^ 2)
      (2 * inner ℝ (w (τ + s) i - w (τ + s) j) (w' (τ + s) i - w' (τ + s) j)) s := by
    rw [show (fun u ↦ ‖w (τ + u) i - w (τ + u) j‖ ^ 2) =
      fun u ↦ inner ℝ (w (τ + u) i - w (τ + u) j) (w (τ + u) i - w (τ + u) j) from
        funext fun u ↦ (real_inner_self_eq_norm_sq _).symm]
    refine ((hd_i.sub hd_j).inner ℝ (hd_i.sub hd_j)).congr_deriv ?_
    dsimp only [Pi.sub_apply]
    rw [real_inner_comm (w' (τ + s) i - w' (τ + s) j)]; ring
  refine ⟨hd_sq, ?_⟩
  set t := τ + s
  have hDt_nonneg : 0 ≤ Dt := (norm_nonneg (w t i - w t j)).trans_eq hij_eq
  have hDs_nonneg : 0 ≤ Ds := (norm_nonneg (w s i - w s j)).trans (hDs_norm_le i j)
  have hdel_eq : t - τ = s := by ring
  let wc_del : RealSphereVec d := (N : ℝ)⁻¹ • ∑ k : Fin N, w s k
  let vτ : RealSphereVec d := R.toEuclideanLin wc_del
  let η : Fin N → RealSphereVec d := fun k ↦ R.toEuclideanLin (w s k - wc_del)
  have hu_eq : ∀ k : Fin N, R.toEuclideanLin (w s k) = vτ + η k := fun k ↦ by
    simp only [η, vτ, map_sub, add_sub_cancel]
  have hη_norm : ∀ k : Fin N, ‖η k‖ ≤ Ds := fun k ↦ by
    rw [norm_toEuclideanLin_unitary hR_unit]
    have hwc_eq : w s k - wc_del = (N : ℝ)⁻¹ • ∑ m : Fin N, (w s k - w s m) := by
      dsimp only [wc_del]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_sub, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hN_real.ne', one_smul]
    rw [hwc_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_real.le)]
    calc
      (N : ℝ)⁻¹ * ‖∑ m : Fin N, (w s k - w s m)‖
          ≤ (N : ℝ)⁻¹ * ∑ m : Fin N, ‖w s k - w s m‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_real.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _m : Fin N, Ds :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hDs_norm_le k m)
          (inv_nonneg.mpr hN_real.le)
      _ = Ds := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hN_real.ne', one_mul]
  have hwi : ‖w t i‖ = 1 := hw_norm t hts_mem i
  have hwj : ‖w t j‖ = 1 := hw_norm t hts_mem j
  have hvτ_inner : ∀ q : Fin N,
      1 - (1 / 2 : ℝ) * ((ω + κ) * τ + Dt) ^ 2 ≤ inner ℝ vτ (w t q) := fun q ↦ by
    have hwq : ‖w t q‖ = 1 := hw_norm t hts_mem q
    have hterm_k : ∀ k : Fin N,
        1 - (1 / 2 : ℝ) * ((ω + κ) * τ + Dt) ^ 2 ≤
          inner ℝ (R.toEuclideanLin (w s k)) (w t q) := fun k ↦ by
      have hRk : ‖R.toEuclideanLin (w s k)‖ = 1 :=
        (norm_toEuclideanLin_unitary hR_unit _).trans (hw_norm s hs_mem k)
      have hin_eq : inner ℝ (R.toEuclideanLin (w s k)) (w t q) =
          1 - (1 / 2 : ℝ) * ‖R.toEuclideanLin (w s k) - w t q‖ ^ 2 := by
        rw [norm_sub_sq_real, hRk, hwq]; ring
      have hdist_le : ‖R.toEuclideanLin (w s k) - w t q‖ ≤ (ω + κ) * τ + Dt := by
        have h1 := hR_diff (w s k) (hw_norm s hs_mem k)
        have h2 : ‖w s k - w t k‖ ≤ κ * τ := by
          rw [norm_sub_rev]; simpa [hdel_eq] using hw_lip_tau t (by linarith) k
        have h3 : ‖w t k - w t q‖ ≤ Dt := hDt_norm_le k q
        rw [show R.toEuclideanLin (w s k) - w t q =
          (R.toEuclideanLin (w s k) - w s k) + (w s k - w t k) + (w t k - w t q) by abel]
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
      have hsq_le : ‖R.toEuclideanLin (w s k) - w t q‖ ^ 2 ≤ ((ω + κ) * τ + Dt) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (R.toEuclideanLin (w s k) - w t q)]) hdist_le
      linarith
    rw [show vτ = (N : ℝ)⁻¹ • ∑ k : Fin N, R.toEuclideanLin (w s k) from by
      simp only [vτ, wc_del, map_smul, map_sum], inner_smul_left, RCLike.conj_to_real, sum_inner]
    calc
      1 - (1 / 2 : ℝ) * ((ω + κ) * τ + Dt) ^ 2
          = (N : ℝ)⁻¹ * ∑ _k : Fin N, (1 - (1 / 2 : ℝ) * ((ω + κ) * τ + Dt) ^ 2) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hN_real.ne', one_mul]
      _ ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, inner ℝ (R.toEuclideanLin (w s k)) (w t q) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm_k k)
          (inv_nonneg.mpr hN_real.le)
  have hvτ_lb : 2 * (7567 / 8192 : ℝ) ≤ inner ℝ vτ (w t i) + inner ℝ vτ (w t j) := by
    have hsq_lt : ((ω + κ) * τ + Dt) ^ 2 < (25 / 64 : ℝ) ^ 2 :=
      sq_lt_sq' (by linarith [mul_nonneg hω_nonneg hτ.le, mul_nonneg hκ.le hτ.le]) (by linarith)
    linarith [hvτ_inner i, hvτ_inner j]
  have hdecomp_w' : ∀ q : Fin N,
      w' t q = (κ / (N : ℝ)) • (((N - 1 : ℕ) : ℝ) • (vτ - inner ℝ vτ (w t q) • w t q) +
        ∑ k ∈ Finset.univ.erase q, (η k - inner ℝ (η k) (w t q) • w t q)) := fun q ↦ by
    rw [hw'_eq t hts_pos q, hdel_eq]
    congr 1
    have hsum_split : ∑ k ∈ Finset.univ.erase q,
        (R.toEuclideanLin (w s k) - inner ℝ (R.toEuclideanLin (w s k)) (w t q) • w t q) =
        ∑ k ∈ Finset.univ.erase q,
          ((vτ - inner ℝ vτ (w t q) • w t q) + (η k - inner ℝ (η k) (w t q) • w t q)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hu_eq k, inner_add_left, add_smul]; abel
    rw [hsum_split, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_fin, Nat.cast_smul_eq_nsmul]
  have hdiff_inner_self : inner ℝ (w t i - w t j) (w t i) = (1 / 2 : ℝ) * Dt ^ 2 ∧
      inner ℝ (w t i - w t j) (w t j) = -(1 / 2 : ℝ) * Dt ^ 2 := by
    have hij_sq : ‖w t i - w t j‖ ^ 2 = Dt ^ 2 := by rw [hij_eq]
    rw [norm_sub_sq_real, hwi, hwj, one_pow] at hij_sq
    have hin_ij : inner ℝ (w t i) (w t j) = 1 - (1 / 2 : ℝ) * Dt ^ 2 := by linarith
    constructor
    · rw [inner_sub_left, real_inner_self_eq_norm_sq, hwi, one_pow, real_inner_comm, hin_ij]; ring
    · rw [inner_sub_left, real_inner_self_eq_norm_sq, hwj, one_pow, hin_ij]; ring
  have hvτ_term : inner ℝ (w t i - w t j)
      ((vτ - inner ℝ vτ (w t i) • w t i) - (vτ - inner ℝ vτ (w t j) • w t j)) =
      -(1 / 2 : ℝ) * (inner ℝ vτ (w t i) + inner ℝ vτ (w t j)) * Dt ^ 2 := by
    rw [show (vτ - inner ℝ vτ (w t i) • w t i) - (vτ - inner ℝ vτ (w t j) • w t j) =
      inner ℝ vτ (w t j) • w t j - inner ℝ vτ (w t i) • w t i by abel,
      inner_sub_right, inner_smul_right, inner_smul_right, hdiff_inner_self.1,
      hdiff_inner_self.2]
    ring
  let f_η : Fin N → RealSphereVec d := fun k ↦ η k - inner ℝ (η k) (w t i) • w t i
  let g_η : Fin N → RealSphereVec d := fun k ↦ η k - inner ℝ (η k) (w t j) • w t j
  let S : Finset (Fin N) := (Finset.univ.erase i).erase j
  have hsum_η : ∑ k ∈ Finset.univ.erase i, f_η k - ∑ k ∈ Finset.univ.erase j, g_η k =
      (f_η j - g_η i) + ∑ k ∈ S, (f_η k - g_η k) := by
    have hS1 : Finset.univ.erase i = insert j S := by
      ext k; simp only [S, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases hkj : k = j <;> simp [hkj, hij.symm]
    have hS2 : Finset.univ.erase j = insert i S := by
      ext k; simp only [S, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases hki : k = i <;> simp [hki, hij]
    have hjS : j ∉ S := by simp [S]
    have hiS : i ∉ S := by simp [S]
    rw [hS1, Finset.sum_insert hjS, hS2, Finset.sum_insert hiS]
    simp only [f_η, g_η, Finset.sum_sub_distrib]
    abel
  have hS_card : S.card = N - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    omega
  have hcross : ∀ a b : Fin N,
      inner ℝ (η a) (w t j) * (-(1 / 2 : ℝ) * Dt ^ 2) -
        inner ℝ (η b) (w t i) * ((1 / 2 : ℝ) * Dt ^ 2) ≤ Ds * Dt ^ 2 := fun a b ↦ by
    have h1 : |inner ℝ (η b) (w t i)| ≤ Ds :=
      (abs_real_inner_le_norm (η b) (w t i)).trans (by rw [hwi, mul_one]; exact hη_norm b)
    have h2 : |inner ℝ (η a) (w t j)| ≤ Ds :=
      (abs_real_inner_le_norm (η a) (w t j)).trans (by rw [hwj, mul_one]; exact hη_norm a)
    have hsum_le : -(inner ℝ (η b) (w t i) + inner ℝ (η a) (w t j)) ≤ 2 * Ds := by
      linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
    calc
      inner ℝ (η a) (w t j) * (-(1 / 2 : ℝ) * Dt ^ 2) -
          inner ℝ (η b) (w t i) * ((1 / 2 : ℝ) * Dt ^ 2)
          = (-(inner ℝ (η b) (w t i) + inner ℝ (η a) (w t j))) * ((1 / 2 : ℝ) * Dt ^ 2) := by ring
      _ ≤ (2 * Ds) * ((1 / 2 : ℝ) * Dt ^ 2) := mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = Ds * Dt ^ 2 := by ring
  have hk_S_bound : ∀ k ∈ S, inner ℝ (w t i - w t j) (f_η k - g_η k) ≤ Ds * Dt ^ 2 := fun k _ ↦ by
    rw [show f_η k - g_η k = inner ℝ (η k) (w t j) • w t j - inner ℝ (η k) (w t i) • w t i by
      dsimp [f_η, g_η]; abel, inner_sub_right, inner_smul_right, inner_smul_right,
      hdiff_inner_self.1, hdiff_inner_self.2]
    exact hcross k k
  have hji_bound : inner ℝ (w t i - w t j) (f_η j - g_η i) ≤ Ds * Dt + Ds * Dt ^ 2 := by
    rw [show f_η j - g_η i =
      (η j - η i) + (inner ℝ (η i) (w t j) • w t j - inner ℝ (η j) (w t i) • w t i) by
        dsimp [f_η, g_η]; abel, inner_add_right, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, hdiff_inner_self.1, hdiff_inner_self.2]
    have h1 : inner ℝ (w t i - w t j) (η j) - inner ℝ (w t i - w t j) (η i) ≤ Dt * Ds := by
      rw [← inner_sub_right, show η j - η i = R.toEuclideanLin (w s j - w s i) from by
        simp only [η, ← map_sub]; congr 1; abel]
      calc
        inner ℝ (w t i - w t j) (R.toEuclideanLin (w s j - w s i))
            ≤ ‖w t i - w t j‖ * ‖R.toEuclideanLin (w s j - w s i)‖ := real_inner_le_norm _ _
        _ = Dt * ‖w s j - w s i‖ := by rw [hij_eq, norm_toEuclideanLin_unitary hR_unit]
        _ ≤ Dt * Ds := mul_le_mul_of_nonneg_left (hDs_norm_le j i) hDt_nonneg
    have hc := hcross i j
    linarith
  have hη_all : inner ℝ (w t i - w t j)
      (∑ k ∈ Finset.univ.erase i, f_η k - ∑ k ∈ Finset.univ.erase j, g_η k) ≤
      ((N : ℝ) - 1) * Ds * Dt ^ 2 + Ds * Dt := by
    rw [hsum_η, inner_add_right, inner_sum]
    have hS_le : ∑ k ∈ S, inner ℝ (w t i - w t j) (f_η k - g_η k) ≤
        ((N : ℝ) - 2) * (Ds * Dt ^ 2) := by
      calc
        ∑ k ∈ S, inner ℝ (w t i - w t j) (f_η k - g_η k)
            ≤ ∑ _k ∈ S, Ds * Dt ^ 2 := Finset.sum_le_sum hk_S_bound
        _ = (S.card : ℝ) * (Ds * Dt ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((N : ℝ) - 2) * (Ds * Dt ^ 2) := by
          rw [hS_card, Nat.cast_sub (by omega : 2 ≤ N)]; norm_num
    linarith
  have hdiff_w' : w' t i - w' t j =
      (κ / (N : ℝ)) • (((N - 1 : ℕ) : ℝ) •
        ((vτ - inner ℝ vτ (w t i) • w t i) - (vτ - inner ℝ vτ (w t j) • w t j)) +
        (∑ k ∈ Finset.univ.erase i, f_η k - ∑ k ∈ Finset.univ.erase j, g_η k)) := by
    rw [hdecomp_w' i, hdecomp_w' j, ← smul_sub]
    congr 1; simp only [smul_sub]; abel
  have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]; norm_num
  have hinner_full : 2 * inner ℝ (w t i - w t j) (w' t i - w' t j) ≤
      (2 * κ / (N : ℝ)) *
        (-((N : ℝ) - 1) * (7567 / 8192 : ℝ) * Dt ^ 2 +
          (((N : ℝ) - 1) * Ds * Dt ^ 2 + Ds * Dt)) := by
    rw [hdiff_w', inner_smul_right, inner_add_right, inner_smul_right, hvτ_term, hN1_cast]
    have hvτ_le :
        -(1 / 2 : ℝ) * (inner ℝ vτ (w t i) + inner ℝ vτ (w t j)) ≤ -(7567 / 8192 : ℝ) := by
      linarith only [hvτ_lb]
    have hN1_nonneg : 0 ≤ (N : ℝ) - 1 := by
      have h3N : (3 : ℝ) ≤ N := by exact_mod_cast hN
      linarith only [h3N]
    have hvτ_bound : ((N : ℝ) - 1) *
        (-(1 / 2 : ℝ) * (inner ℝ vτ (w t i) + inner ℝ vτ (w t j)) * Dt ^ 2) ≤
        -((N : ℝ) - 1) * (7567 / 8192 : ℝ) * Dt ^ 2 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvτ_le (sq_nonneg _))
        hN1_nonneg).trans_eq (by ring)
    exact (show 2 * ((κ / (N : ℝ)) * _) = (2 * κ / (N : ℝ)) * _ by ring).trans_le
      (mul_le_mul_of_nonneg_left (add_le_add hvτ_bound hη_all) (by positivity))
  have h3N : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdelay_quad : ((N : ℝ) - 1) * Ds * Dt ^ 2 + Ds * Dt ≤
      ((N : ℝ) - 1) * (7 / 8 : ℝ) * Dt ^ 2 := by
    have hN1_half : (1 : ℝ) ≤ ((N : ℝ) - 1) / 2 := by linarith
    have hpos1 : 0 ≤ ((N : ℝ) - 1) * (17 / 64 : ℝ) + ((N : ℝ) - 1) / 2 := by linarith
    calc
      ((N : ℝ) - 1) * Ds * Dt ^ 2 + Ds * Dt = (((N : ℝ) - 1) * Dt + 1) * (Ds * Dt) := by ring
      _ ≤ (((N : ℝ) - 1) * (17 / 64 : ℝ) + ((N : ℝ) - 1) / 2) * (((8 / 7 : ℝ) * Dt) * Dt) :=
          mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_right hDdel_ub hDt_nonneg)
            (mul_nonneg hDs_nonneg hDt_nonneg) hpos1
      _ = ((N : ℝ) - 1) * (7 / 8 : ℝ) * Dt ^ 2 := by ring
  have hN_ratio : (2 / 3 : ℝ) ≤ ((N : ℝ) - 1) / (N : ℝ) := by
    rw [le_div_iff₀ hN_real]; linarith
  have hκ_nonneg : 0 ≤ κ * Dt ^ 2 := mul_nonneg hκ.le (sq_nonneg Dt)
  calc
    2 * inner ℝ (w t i - w t j) (w' t i - w' t j)
        ≤ (2 * κ / (N : ℝ)) *
            (-((N : ℝ) - 1) * (7567 / 8192 : ℝ) * Dt ^ 2 +
              ((N : ℝ) - 1) * (7 / 8 : ℝ) * Dt ^ 2) :=
      hinner_full.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right hdelay_quad (-((N : ℝ) - 1) * (7567 / 8192 : ℝ) * Dt ^ 2))
        (by positivity))
    _ = (((N : ℝ) - 1) / (N : ℝ)) * (-(399 / 4096 : ℝ) * (κ * Dt ^ 2)) := by ring
    _ ≤ (2 / 3 : ℝ) * (-(399 / 4096 : ℝ) * (κ * Dt ^ 2)) :=
      mul_le_mul_of_nonpos_right hN_ratio
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hκ_nonneg)
    _ = -(399 / 6144 : ℝ) * (κ * Dt ^ 2) := by ring
    _ ≤ -(1 / 20 : ℝ) * (κ * Dt ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hκ_nonneg
    _ = -(κ / 20) * Dt ^ 2 := by ring

private lemma delayedLS_rotated_deriv_norm_le {d N : ℕ} (hN : 0 < N) {κ : ℝ} (hκ : 0 ≤ κ)
    (R : Matrix (Fin d) (Fin d) ℝ) (hR_unit : R ∈ Matrix.unitaryGroup (Fin d) ℝ)
    (u : Fin N → RealSphereVec d) (hu : ∀ k : Fin N, ‖u k‖ = 1)
    (v : RealSphereVec d) (hv : ‖v‖ = 1) (j : Fin N) :
    ‖(κ / (N : ℝ)) • ∑ k ∈ Finset.univ.erase j,
      (R.toEuclideanLin (u k) - inner ℝ (R.toEuclideanLin (u k)) v • v)‖ ≤ κ := by
  have hN_real : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ k : Fin N,
      ‖R.toEuclideanLin (u k) - inner ℝ (R.toEuclideanLin (u k)) v • v‖ ≤ 1 := fun k ↦ by
    have hsq : ‖R.toEuclideanLin (u k) - inner ℝ (R.toEuclideanLin (u k)) v • v‖ ^ 2 =
        1 - (inner ℝ (R.toEuclideanLin (u k)) v) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs,
        (norm_toEuclideanLin_unitary hR_unit (u k)).trans (hu k), one_pow,
        inner_smul_right]
      ring
    nlinarith [sq_nonneg (inner ℝ (R.toEuclideanLin (u k)) v),
      norm_nonneg (R.toEuclideanLin (u k) - inner ℝ (R.toEuclideanLin (u k)) v • v)]
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hκ hN_real.le)]
  have hcard : ((Finset.univ.erase j).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Finset.card_erase_le.trans_eq (Finset.card_fin N)
  calc
    (κ / (N : ℝ)) * ‖∑ k ∈ Finset.univ.erase j,
        (R.toEuclideanLin (u k) - inner ℝ (R.toEuclideanLin (u k)) v • v)‖
        ≤ (κ / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j,
            ‖R.toEuclideanLin (u k) - inner ℝ (R.toEuclideanLin (u k)) v • v‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (div_nonneg hκ hN_real.le)
    _ ≤ (κ / (N : ℝ)) * ∑ _k ∈ Finset.univ.erase j, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) (div_nonneg hκ hN_real.le)
    _ = (κ / (N : ℝ)) * ((Finset.univ.erase j).card : ℝ) := by simp
    _ ≤ (κ / (N : ℝ)) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hcard (div_nonneg hκ hN_real.le)
    _ = κ := div_mul_cancel₀ κ hN_real.ne'

private lemma delayedLS_diam_sq_trapping {τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ)
    (V : ℝ → ℝ) (hV_cont : ContinuousOn V (Set.Ici (-τ)))
    (hV_init : ∀ s ∈ Set.Icc (-τ) 0, V s < 1 / 16)
    (hV_dini : ∀ s ≥ 0, 0 < V s → V s ≤ (17 / 64 : ℝ) ^ 2 → V (s - τ) ≤ V s →
      Real.upperRightDini V s ≤ ((-(κ / 20) * V s : ℝ) : EReal)) :
    ∀ s ≥ -τ, V s ≤ (17 / 64 : ℝ) ^ 2 := by
  have hV_trapping_on : ∀ T ≥ 0, (∀ s ∈ Set.Icc (-τ) T, V s ≤ (17 / 64 : ℝ) ^ 2) →
      ∀ s ≥ -τ, s ≤ T → V s ≤ 1 / 16 := by
    intro T hT hT_ub
    let vT : ℝ → ℝ := fun s ↦ if s ≤ T then V s else V T - (s - T)
    have hvT_cont : ContinuousOn vT (Set.Ici (-τ)) := by
      have h1 : ContinuousOn vT (Set.Icc (-τ) T) :=
        (hV_cont.mono Icc_subset_Ici_self).congr fun s hs ↦ by simp [vT, hs.2]
      have hlin : ContinuousOn (fun s : ℝ ↦ V T - (s - T)) (Set.Ici T) :=
        continuousOn_const.sub (continuousOn_id.sub continuousOn_const)
      have h2 : ContinuousOn vT (Set.Ici T) := hlin.congr fun s hs ↦ by
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hsT
        · simp [vT]
        · simp [vT, not_le.mpr hsT]
      rw [← Icc_union_Ici_eq_Ici (by linarith : -τ ≤ T)]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici
    have hvT_init : ∀ s ∈ Set.Icc (-τ) 0, vT s ≤ 1 / 16 := fun s hs ↦ by
      simp only [vT, hs.2.trans hT, ↓reduceIte]; exact (hV_init s hs).le
    have hvT_raz : ∀ s : ℝ, 0 ≤ s → vT s = ODE.delayWindowSup vT τ s → 1 / 16 < vT s →
        Real.upperRightDini vT s < 0 := by
      intro s hs hvT_eq hvT_gt
      by_cases hsT : s < T
      · have hvT_s : vT s = V s := by simp [vT, hsT.le]
        have hsup_eq : ODE.delayWindowSup vT τ s = ODE.delayWindowSup V τ s :=
          ODE.delayWindowSup_congr fun u hu ↦ by simp [vT, hu.2.trans hsT.le]
        have hVs_gt : 1 / 16 < V s := hvT_s ▸ hvT_gt
        have hVs_pos : 0 < V s := lt_trans (by norm_num) hVs_gt
        have hdel_le : V (s - τ) ≤ V s := by
          have hle1 : V (s + -τ) ≤ ODE.delayWindowSup V τ s :=
            ODE.le_delayWindowSup (hV_cont.mono (fun u hu ↦ Set.mem_Ici.mpr (by linarith [hu.1])))
              (left_mem_Icc.mpr (neg_nonpos.mpr hτ.le))
          rw [← hsup_eq, ← hvT_eq, hvT_s] at hle1
          simpa [sub_eq_add_neg] using hle1
        have hd_V := hV_dini s hs hVs_pos (hT_ub s ⟨by linarith, hsT.le⟩) hdel_le
        have hev : vT =ᶠ[𝓝[>] s] V := by
          filter_upwards [inter_mem_nhdsWithin (Set.Ioi s) (Iio_mem_nhds hsT)] with u hu
          simp [vT, hu.2.le]
        rw [Real.upperRightDini_congr hev hvT_s]
        exact hd_V.trans_lt (EReal.coe_neg'.mpr
          (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hVs_pos))
      · have hTs : T ≤ s := not_lt.mp hsT
        have hslope : ∀ y ∈ Set.Ioi s, slope vT s y = -1 := fun y (hy : s < y) ↦ by
          have hvs : vT s = V T - (s - T) := by
            rcases eq_or_lt_of_le hTs with rfl | hlt
            · simp [vT]
            · simp [vT, not_le.mpr hlt]
          have hvy : vT y = V T - (y - T) := by simp [vT, not_le.mpr (lt_of_le_of_lt hTs hy)]
          rw [slope_def_field, hvy, hvs]
          have hne : y - s ≠ 0 := sub_ne_zero.mpr hy.ne'
          field_simp [hne]; ring
        have hd_eq : Real.upperRightDini vT s = ((-1 : ℝ) : EReal) := by
          rw [Real.upperRightDini_def]
          have hev : (fun y ↦ ((slope vT s y : ℝ) : EReal)) =ᶠ[𝓝[>] s]
              fun _ ↦ ((-1 : ℝ) : EReal) := by
            filter_upwards [self_mem_nhdsWithin] with y hy; rw [hslope y hy]
          rw [Filter.limsup_congr hev, Filter.limsup_const]
        rw [hd_eq]; exact EReal.coe_neg'.mpr (by norm_num)
    intro s hs_ge hs_le
    simpa [vT, hs_le] using
      ODE.le_of_delayWindowSup_razumikhin hτ.le hvT_cont hvT_init hvT_raz s hs_ge
  by_contra! hnot
  obtain ⟨s₁, hs₁_ge, hs₁_gt⟩ := hnot
  have hs₁_pos : 0 < s₁ := by by_contra! hle; linarith [hV_init s₁ ⟨hs₁_ge, hle⟩]
  let S : Set ℝ := {s ∈ Set.Icc 0 s₁ | (17 / 64 : ℝ) ^ 2 < V s}
  have hS_ne : S.Nonempty := ⟨s₁, right_mem_Icc.mpr hs₁_pos.le, hs₁_gt⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hu ↦ hu.1.1⟩
  let T : ℝ := sInf S
  have hT_ge : 0 ≤ T := le_csInf hS_ne fun _ hu ↦ hu.1.1
  have hT_le : T ≤ s₁ := csInf_le hS_bdd ⟨right_mem_Icc.mpr hs₁_pos.le, hs₁_gt⟩
  have hT_mem : T ∈ Set.Icc 0 s₁ := ⟨hT_ge, hT_le⟩
  have hsub_Ici : Set.Icc 0 s₁ ⊆ Set.Ici (-τ) :=
    Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ.le))
  have hVT_ge : (17 / 64 : ℝ) ^ 2 ≤ V T := by
    by_contra! hlt
    obtain ⟨η, hη_pos, hball_η⟩ := Metric.mem_nhdsWithin_iff.mp
      (((hV_cont.mono hsub_Ici) T hT_mem).eventually (gt_mem_nhds hlt))
    obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right T hη_pos)
    have hy_ge : T ≤ y := csInf_le hS_bdd hyS
    exact not_lt_of_gt hyS.2 (hball_η ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_ge)]; linarith, hyS.1⟩)
  have hT_ub : ∀ s ∈ Set.Icc (-τ) T, V s ≤ (17 / 64 : ℝ) ^ 2 := fun s hs ↦ by
    rcases le_or_gt s 0 with hs0 | hs0
    · exact (hV_init s ⟨hs.1, hs0⟩).le.trans (by norm_num)
    · rcases eq_or_lt_of_le hs.2 with rfl | hsT
      · by_contra! hgt
        refine absurd (le_of_tendsto ((hV_cont T (hsub_Ici hT_mem)).mono_left <|
          nhdsWithin_le_iff.mpr <| mem_of_superset (Ioo_mem_nhdsLT hs0) fun u hu ↦
            hsub_Ici ⟨hu.1.le, hu.2.le.trans hT_le⟩) ?_) (not_le_of_gt hgt)
        filter_upwards [Ioo_mem_nhdsLT hs0] with u hu
        by_contra! hu_gt
        exact not_le_of_gt hu.2 (csInf_le hS_bdd ⟨⟨hu.1.le, hu.2.le.trans hT_le⟩, hu_gt⟩)
      · by_contra! hgt
        exact not_le_of_gt hsT (csInf_le hS_bdd ⟨⟨hs0.le, hsT.le.trans hT_le⟩, hgt⟩)
  linarith [hV_trapping_on T hT_ge hT_ub T (by linarith) le_rfl]

/-- **Complete aggregation for the homogeneous delayed real Lohe sphere system**: under `N ≥ 3`,
`κ > 0`, skew-symmetric free-flow matrix `Ω`, `0 < τ < 1 / (8 * (d * ‖Ω‖_∞ + 2 * κ))`, and
unit-sphere initial history `φ` on `[-τ, 0]` satisfying `realEnsembleDiam hN (φ t) < 1 / 8`, any
global solution `x` to the homogeneous delayed real Lohe sphere system satisfies
`Tendsto (fun t ↦ realEnsembleDiam hN (x t)) atTop (𝓝 0)`. -/
theorem delayedLS_completeAggregation_of_sol (κ : ℝ) {d N : ℕ} (hN : 3 ≤ N) (hκ : 0 < κ)
    (Ω : Matrix (Fin d) (Fin d) ℝ) (hΩ : Ω ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℝ))
    (φ : ℝ → Fin N → RealSphereVec d) {τ : ℝ} (hτ : 0 < τ)
    (hτ_ub : τ < 1 / (8 * ((d : ℝ) * Matrix.entryMaxNorm Ω + 2 * κ)))
    (hφ_norm : ∀ t ∈ Set.Icc (-τ) 0, ∀ j : Fin N, ‖φ t j‖ = 1)
    (hφ_diam : ∀ t ∈ Set.Icc (-τ) 0, realEnsembleDiam (by omega : 0 < N) (φ t) < 1 / 8)
    {x : ℝ → Fin N → RealSphereVec d}
    (hx : IsGlobalDelayedLSSol κ (fun _ ↦ Ω) φ τ x) :
    Tendsto (fun t ↦ realEnsembleDiam (by omega : 0 < N) (x t)) atTop (𝓝 0) := by
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have hd_ne : d ≠ 0 := by
    rintro rfl
    have h0 := hφ_norm 0 ⟨neg_nonpos.mpr hτ.le, le_rfl⟩ ⟨0, hN_pos⟩
    rw [Subsingleton.elim (φ 0 ⟨0, hN_pos⟩) 0, norm_zero] at h0
    norm_num at h0
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd_ne⟩⟩
  have hΩ_skew : Ωᴴ = -Ω := by
    simpa [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose] using hΩ
  have hx_norm : ∀ t ∈ Set.Ici (-τ), ∀ j : Fin N, ‖x t j‖ = 1 := fun t ht j ↦ by
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [((isGlobalDelayedLSSol_iff _ _ _ _ _).mp hx).1 t ⟨ht, ht0⟩]; exact hφ_norm t ⟨ht, ht0⟩ j
    · have hz := (isGlobalDelayedLSSol_iff_isGlobalLHSSol κ 0 (fun _ ↦ Ω) φ τ x).mp hx
      have hnorm_z := norm_eq_one_of_isGlobalLHSSol κ 0 (fun _ _ ↦ 1)
        (fun _ ↦ Ω.map Complex.ofReal) (fun _ ↦ mem_skewAdjoint_map_ofReal hΩ)
        (fun s k ↦ realToHS (φ s k)) τ hτ.le
        (fun k s hs ↦ by rw [realToHS.norm_map]; exact hφ_norm s hs k) hz j t ht0.le
      simpa [realToHS.norm_map] using hnorm_z
  let w : ℝ → Fin N → RealSphereVec d :=
    fun t j ↦ (NormedSpace.exp (-t • Ω)).toEuclideanLin (x t j)
  have hw_norm : ∀ t ∈ Set.Ici (-τ), ∀ j : Fin N, ‖w t j‖ = 1 := fun t ht j ↦ by
    rw [norm_toEuclideanLin_unitary (Matrix.exp_mem_unitaryGroup_of_isSkewAdjoint hΩ_skew (-t))]
    exact hx_norm t ht j
  have hdiam_eq : ∀ t ∈ Set.Ici (-τ),
      realEnsembleDiam hN_pos (x t) = realEnsembleDiam hN_pos (w t) := fun t _ ↦ by
    simp only [realEnsembleDiam_def]
    congr 1; ext p; rw [← map_sub]
    exact (norm_toEuclideanLin_unitary
      (Matrix.exp_mem_unitaryGroup_of_isSkewAdjoint hΩ_skew (-t)) _).symm
  let R : Matrix (Fin d) (Fin d) ℝ := NormedSpace.exp (-τ • Ω)
  have hR_unit : R ∈ Matrix.unitaryGroup (Fin d) ℝ :=
    Matrix.exp_mem_unitaryGroup_of_isSkewAdjoint hΩ_skew (-τ)
  let w' : ℝ → Fin N → RealSphereVec d := fun t j ↦
    (κ / (N : ℝ)) • ∑ k ∈ Finset.univ.erase j,
      (R.toEuclideanLin (w (t - τ) k) -
        inner ℝ (R.toEuclideanLin (w (t - τ) k)) (w t j) • w t j)
  have hw_cont : ContinuousOn w (Set.Ici (-τ)) := by
    refine continuousOn_pi.mpr fun j ↦ ?_
    have hexp_cont : Continuous (fun t : ℝ ↦ matrixToRealCLM (NormedSpace.exp (-t • Ω))) := by
      simp_rw [exp_neg_smul_eq_smul_neg Ω]
      exact continuous_matrixToRealCLM_exp_smul (-Ω)
    simpa only [w, matrixToRealCLM_apply] using
      hexp_cont.continuousOn.clm_apply (((isGlobalDelayedLSSol_iff _ _ _ _ _).mp hx).2.1 j)
  have hw_deriv : ∀ t ∈ Set.Ioi 0, ∀ j : Fin N, HasDerivAt (fun s ↦ w s j) (w' t j) t := by
    intro t ht j
    have hneg : (fun s ↦ w s j) = fun s ↦ (NormedSpace.exp (s • (-Ω))).toEuclideanLin (x s j) :=
      funext fun s ↦ by dsimp [w]; rw [exp_neg_smul_eq_smul_neg]
    rw [hneg]
    have hx' := ((isGlobalDelayedLSSol_iff _ _ _ _ _).mp hx).2.2 j t ht
    refine (hasDerivAt_exp_smul_toEuclideanLin (-Ω) hx').congr_deriv ?_
    have hU := Matrix.exp_mem_unitaryGroup_of_isSkewAdjoint hΩ_skew (-t)
    have hR_exp : R * NormedSpace.exp (-(t - τ) • Ω) = NormedSpace.exp (-t • Ω) := by
      have hcomm : Commute (-τ • Ω) (-(t - τ) • Ω) :=
        ((Commute.refl Ω).smul_left (-τ)).smul_right (-(t - τ))
      have hexp : NormedSpace.exp (-τ • Ω) * NormedSpace.exp (-(t - τ) • Ω) =
          NormedSpace.exp (-τ • Ω + -(t - τ) • Ω) := (NormedSpace.exp_add_of_commute hcomm).symm
      dsimp [R]
      rw [hexp, ← add_smul]
      congr 2; ring
    have hR_vec : ∀ k : Fin N,
        R.toEuclideanLin (w (t - τ) k) = (NormedSpace.exp (-t • Ω)).toEuclideanLin (x (t - τ) k) :=
      fun k ↦ by dsimp [w]; rw [← toEuclideanLin_mul, hR_exp]
    have hx_norm_t : ‖x t j‖ = 1 :=
      hx_norm t (Set.mem_Ici.mpr (by linarith [hτ, mem_Ioi.mp ht])) j
    change (NormedSpace.exp (t • (-Ω))).toEuclideanLin ((-Ω).toEuclideanLin (x t j) +
      (Ω.toEuclideanLin (x t j) + (κ / (N : ℝ)) • ∑ k ∈ Finset.univ.erase j,
        (‖x t j‖ ^ 2 • x (t - τ) k - inner ℝ (x (t - τ) k) (x t j) • x t j))) = w' t j
    have hcancel : (-Ω).toEuclideanLin (x t j) + Ω.toEuclideanLin (x t j) = 0 := by
      rw [← toEuclideanLin_add, neg_add_cancel]; simp
    rw [← add_assoc, hcancel, zero_add, ← exp_neg_smul_eq_smul_neg Ω t, hx_norm_t, one_pow]
    simp_rw [one_smul]
    rw [map_smul, map_sum]
    dsimp [w']
    congr 1; congr 1; funext k
    rw [map_sub, map_smul, hR_vec k]
    congr 2
    exact (inner_toEuclideanLin_unitary hU (x (t - τ) k) (x t j)).symm
  have hw'_norm : ∀ t ∈ Set.Ioi 0, ∀ j : Fin N, ‖w' t j‖ ≤ κ := fun t ht j ↦
    delayedLS_rotated_deriv_norm_le hN_pos hκ.le R hR_unit (w (t - τ))
      (fun k ↦ hw_norm (t - τ) (Set.mem_Ici.mpr (by linarith [mem_Ioi.mp ht])) k)
      (w t j) (hw_norm t (Set.mem_Ici.mpr (by linarith [hτ, mem_Ioi.mp ht])) j) j
  let ω : ℝ := (d : ℝ) * Matrix.entryMaxNorm Ω
  have hω_nonneg : 0 ≤ ω := mul_nonneg (Nat.cast_nonneg d) (Matrix.entryMaxNorm_nonneg Ω)
  have hωκ_tau : (ω + 2 * κ) * τ < 1 / 8 := by
    have h1 : 8 * (ω + 2 * κ) * τ < 1 :=
      (lt_div_iff₀' (by positivity : (0 : ℝ) < 8 * (ω + 2 * κ))).mp hτ_ub
    linarith only [h1]
  have h2κ_tau : 2 * κ * τ < 1 / 8 := by nlinarith [hω_nonneg, hτ]
  have hω1κ_tau : (ω + κ) * τ < 1 / 8 := by nlinarith [hκ, hτ]
  have hw_lip_0 : ∀ t ≥ 0, ∀ j : Fin N, ‖w t j - w 0 j‖ ≤ κ * t := fun t ht j ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · have hcont_j : ContinuousOn (fun s ↦ w s j) (Set.Icc 0 t) :=
        (continuousOn_pi.mp hw_cont j).mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ.le)))
      have htend1 : Tendsto (fun ε : ℝ ↦ ‖w t j - w ε j‖) (𝓝[>] 0) (𝓝 ‖w t j - w 0 j‖) :=
        ((tendsto_const_nhds (x := w t j)).sub ((hcont_j 0 (left_mem_Icc.mpr ht_pos.le)).mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT ht_pos)
            fun x hx ↦ ⟨hx.1.le, hx.2.le⟩)))).norm
      have htend2 : Tendsto (fun ε : ℝ ↦ κ * (t - ε)) (𝓝[>] 0) (𝓝 (κ * t)) := by
        simpa using ((((continuous_const : Continuous fun _ : ℝ ↦ t).sub continuous_id).const_mul
          κ).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto htend1 htend2
        (eventually_of_mem (Ioo_mem_nhdsGT ht_pos) fun ε hε ↦ ?_)
      exact norm_image_sub_le_of_norm_deriv_right_le_segment
        (hcont_j.mono (Icc_subset_Icc_left hε.1.le))
        (fun s hs ↦ (hw_deriv s (lt_of_lt_of_le hε.1 hs.1) j).hasDerivWithinAt)
        (fun s hs ↦ hw'_norm s (lt_of_lt_of_le hε.1 hs.1) j) t (right_mem_Icc.mpr hε.2.le)
  have hw_lip_tau : ∀ t ≥ τ, ∀ j : Fin N, ‖w t j - w (t - τ) j‖ ≤ κ * τ := fun t ht j ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_gt
    · simpa using hw_lip_0 τ hτ.le j
    · refine norm_image_sub_le_of_norm_deriv_right_le_segment
        ((continuousOn_pi.mp hw_cont j).mono fun s hs ↦ Set.mem_Ici.mpr
          (by have h1 := (Set.mem_Icc.mp hs).1; linarith only [hτ, ht, h1]))
        (fun s hs ↦ (hw_deriv s (Set.mem_Ioi.mpr
          (by have h1 := (Set.mem_Ico.mp hs).1; linarith only [ht_gt, h1])) j).hasDerivWithinAt)
        (fun s hs ↦ hw'_norm s (Set.mem_Ioi.mpr
          (by have h1 := (Set.mem_Ico.mp hs).1; linarith only [ht_gt, h1])) j)
        t (right_mem_Icc.mpr (sub_le_self t hτ.le)) |>.trans_eq (by ring)
  have hdiam_init : ∀ t ∈ Set.Icc (-τ) τ, realEnsembleDiam hN_pos (w t) < 1 / 4 := fun t ht ↦ by
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [← hdiam_eq t ht.1, ((isGlobalDelayedLSSol_iff _ _ _ _ _).mp hx).1 t ⟨ht.1, ht0⟩]
      exact (hφ_diam t ⟨ht.1, ht0⟩).trans (by norm_num : (1 / 8 : ℝ) < 1 / 4)
    · obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
        ⟨(⟨0, hN_pos⟩, ⟨0, hN_pos⟩), Finset.mem_univ _⟩
        (fun q : Fin N × Fin N ↦ ‖w t q.1 - w t q.2‖)
      rw [realEnsembleDiam_def, hp]
      have h0 : ‖w 0 p.1 - w 0 p.2‖ < 1 / 8 := by
        have hle := norm_sub_le_realEnsembleDiam hN_pos (w 0) p.1 p.2
        have hdiam0 : realEnsembleDiam hN_pos (w 0) = realEnsembleDiam hN_pos (φ 0) := by
          rw [← hdiam_eq 0 (neg_nonpos.mpr hτ.le)]
          congr 1; exact ((isGlobalDelayedLSSol_iff _ _ _ _ _).mp hx).1 0
            ⟨neg_nonpos.mpr hτ.le, le_rfl⟩
        rw [hdiam0] at hle
        exact lt_of_le_of_lt hle (hφ_diam 0 ⟨neg_nonpos.mpr hτ.le, le_rfl⟩)
      have h1 := hw_lip_0 t ht0.le p.1
      have h2 := hw_lip_0 t ht0.le p.2
      have hkt : κ * t ≤ κ * τ := mul_le_mul_of_nonneg_left ht.2 hκ.le
      rw [show w t p.1 - w t p.2 =
        (w t p.1 - w 0 p.1) + (w 0 p.1 - w 0 p.2) - (w t p.2 - w 0 p.2) by abel]
      exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)
  let V : ℝ → ℝ := fun s ↦ (Finset.univ : Finset (Fin N × Fin N)).sup'
    ⟨(⟨0, hN_pos⟩, ⟨0, hN_pos⟩), Finset.mem_univ _⟩
    (fun p ↦ ‖w (τ + s) p.1 - w (τ + s) p.2‖ ^ 2)
  have hV_def : ∀ s : ℝ, V s = (realEnsembleDiam hN_pos (w (τ + s))) ^ 2 :=
    fun s ↦ (realEnsembleDiam_sq_eq_sup' hN_pos (w (τ + s))).symm
  have hshift_cont : ContinuousOn (fun s : ℝ ↦ τ + s) (Set.Ici (-τ)) :=
    (continuous_const.add continuous_id).continuousOn
  have hV_cont : ContinuousOn V (Set.Ici (-τ)) := by
    have h1 : ContinuousOn (fun s ↦ (realEnsembleDiam hN_pos (w (τ + s))) ^ 2) (Set.Ici (-τ)) :=
      ((continuousOn_realEnsembleDiam hN_pos hw_cont).comp hshift_cont
        fun s hs ↦ Set.mem_Ici.mpr (by have h1 := Set.mem_Ici.mp hs; linarith only [hτ, h1])).pow 2
    exact h1.congr fun s _ ↦ hV_def s
  have hV_init : ∀ s ∈ Set.Icc (-τ) 0, V s < 1 / 16 := fun s hs ↦ by
    have hD_lt := hdiam_init (τ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hD_nonneg := realEnsembleDiam_nonneg hN_pos (w (τ + s))
    rw [hV_def s]; nlinarith
  have hR_diff_le :
      ∀ v : RealSphereVec d, ‖v‖ = 1 → ‖R.toEuclideanLin v - v‖ ≤ ω * τ := fun v hv ↦ by
    have h := norm_exp_smul_sub_self_le Ω hΩ (-τ) v
    rw [abs_neg, abs_of_pos hτ, hv, mul_one] at h; exact h
  have hV_dini : ∀ s ≥ 0, 0 < V s → V s ≤ (17 / 64 : ℝ) ^ 2 →
      realEnsembleDiam hN_pos (w s) ≤ (8 / 7 : ℝ) * realEnsembleDiam hN_pos (w (τ + s)) →
      Real.upperRightDini V s ≤ ((-(κ / 20) * V s : ℝ) : EReal) := by
    intro s hs hVs_pos hVs_ub hD_ratio
    have hDs_nonneg := realEnsembleDiam_nonneg hN_pos (w (τ + s))
    have hDs_ub : realEnsembleDiam hN_pos (w (τ + s)) ≤ 17 / 64 :=
      le_of_sq_le_of_nonneg hDs_nonneg (by norm_num) (hV_def s ▸ hVs_ub)
    refine Real.upperRightDini_finset_sup'_le _ (fun p _ ↦ ?_) (fun p _ hp ↦ ?_)
    · have hw1 := (continuousOn_pi.mp hw_cont p.1).comp hshift_cont
        (fun u hu ↦ Set.mem_Ici.mpr (by have h1 := Set.mem_Ici.mp hu; linarith only [hτ, h1]))
      have hw2 := (continuousOn_pi.mp hw_cont p.2).comp hshift_cont
        (fun u hu ↦ Set.mem_Ici.mpr (by have h1 := Set.mem_Ici.mp hu; linarith only [hτ, h1]))
      exact (((hw1.sub hw2).norm.pow 2) s (Set.mem_Ici.mpr (by linarith only [hτ, hs]))).mono
        (Ici_subset_Ici.mpr (by linarith only [hτ, hs]))
    · have hp_eq_V : ‖w (τ + s) p.1 - w (τ + s) p.2‖ ^ 2 = V s := hp
      have hp_ne : p.1 ≠ p.2 := by
        rintro heq; rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at hp_eq_V
        linarith only [hp_eq_V, hVs_pos]
      have hp_norm_eq : ‖w (τ + s) p.1 - w (τ + s) p.2‖ = realEnsembleDiam hN_pos (w (τ + s)) :=
        eq_of_sq_eq_of_nonneg (norm_nonneg _) hDs_nonneg (hp_eq_V.trans (hV_def s))
      obtain ⟨hd_p, hle_p⟩ := delayedLS_rotated_pair_deriv_le κ hN_pos hN hκ hτ hω_nonneg hω1κ_tau
        R hR_unit hR_diff_le w w' hw_norm hw_lip_tau hw_deriv (fun _ _ _ ↦ rfl)
        s (realEnsembleDiam hN_pos (w (τ + s))) (realEnsembleDiam hN_pos (w s))
        hs p.1 p.2 hp_ne (norm_sub_le_realEnsembleDiam hN_pos (w (τ + s)))
        (norm_sub_le_realEnsembleDiam hN_pos (w s)) hDs_ub hD_ratio hp_norm_eq
      rw [Real.upperRightDini_eq_of_hasDerivAt hd_p, hV_def s, EReal.coe_le_coe_iff]
      exact hle_p
  have hV_ub_17 : ∀ s ≥ -τ, V s ≤ (17 / 64 : ℝ) ^ 2 :=
    delayedLS_diam_sq_trapping hτ hκ V hV_cont hV_init fun s hs hVs_pos hVs_ub hdel_le ↦ by
      have h1 : realEnsembleDiam hN_pos (w s) ≤ realEnsembleDiam hN_pos (w (τ + s)) := by
        refine le_of_sq_le_of_nonneg (realEnsembleDiam_nonneg hN_pos (w s))
          (realEnsembleDiam_nonneg hN_pos (w (τ + s))) ?_
        have h1' := hV_def (s - τ); rw [add_sub_cancel] at h1'
        have h2' := hV_def s
        linarith only [hdel_le, h1', h2']
      exact hV_dini s hs hVs_pos hVs_ub
        (by linarith [realEnsembleDiam_nonneg hN_pos (w (τ + s))])
  have hV_tend : Tendsto V atTop (𝓝 0) := by
    refine ODE.tendsto_zero_of_razumikhin_mul (w := fun r ↦ (κ / 20) * r) (κ := 49 / 64)
      hτ.le ⟨by norm_num, by norm_num⟩ hV_cont (fun s _ ↦ by rw [hV_def s]; exact sq_nonneg _)
      (continuous_const.mul continuous_id).continuousOn (fun r hr ↦ mul_pos (by positivity) hr)
      fun s hs hVs_pos hsup ↦ ?_
    have hdel_le : V (s - τ) ≤ ODE.delayWindowSup V τ s := by
      simpa [sub_eq_add_neg] using ODE.le_delayWindowSup
        (hV_cont.mono (fun u hu ↦ Set.mem_Ici.mpr (by linarith [hu.1])))
        (left_mem_Icc.mpr (neg_nonpos.mpr hτ.le))
    have hVdel_le : V (s - τ) ≤ (64 / 49 : ℝ) * V s := by linarith only [hdel_le, hsup]
    have hD_ratio : realEnsembleDiam hN_pos (w s) ≤
        (8 / 7 : ℝ) * realEnsembleDiam hN_pos (w (τ + s)) := by
      refine le_of_sq_le_of_nonneg (realEnsembleDiam_nonneg hN_pos (w s))
        (mul_nonneg (by norm_num) (realEnsembleDiam_nonneg hN_pos (w (τ + s)))) ?_
      have h1 : (realEnsembleDiam hN_pos (w s)) ^ 2 = V (s - τ) := by
        have h1' := hV_def (s - τ); rw [add_sub_cancel] at h1'; exact h1'.symm
      have h2 : ((8 / 7 : ℝ) * realEnsembleDiam hN_pos (w (τ + s))) ^ 2 =
          (64 / 49 : ℝ) * V s := by
        rw [hV_def s]; ring
      linarith only [hVdel_le, h1, h2]
    have hdini := hV_dini s hs hVs_pos (hV_ub_17 s (by linarith only [hτ, hs])) hD_ratio
    rwa [show -((κ / 20) * V s) = -(κ / 20) * V s by ring]
  have hsub_top : Tendsto (fun t : ℝ ↦ t - τ) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-τ) tendsto_id
  refine (by simpa using (hV_tend.comp hsub_top).sqrt :
    Tendsto (fun t : ℝ ↦ Real.sqrt (V (t - τ))) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop τ] with t ht
  rw [hdiam_eq t (Set.mem_Ici.mpr (by linarith only [ht, hτ])), hV_def (t - τ), add_sub_cancel,
    Real.sqrt_sq (realEnsembleDiam_nonneg hN_pos (w t))]

/-- **Complete aggregation for the homogeneous delayed real Lohe sphere system (Proposition 2.2)**:
under `N ≥ 3`, `κ > 0`, skew-symmetric free-flow matrix `Ω`,
`0 < τ < 1 / (8 * (d * ‖Ω‖_∞ + 2 * κ))`, and continuous unit-sphere initial history `φ` on
`[-τ, 0]` satisfying `realEnsembleDiam hN (φ t) < 1 / 8`, the unique global solution `x` on
`[-τ, ∞)` satisfies `Tendsto (fun t ↦ realEnsembleDiam hN (x t)) atTop (𝓝 0)`. -/
theorem delayedLS_completeAggregation (κ : ℝ) {d N : ℕ} (hN : 3 ≤ N) (hκ : 0 < κ)
    (Ω : Matrix (Fin d) (Fin d) ℝ) (hΩ : Ω ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℝ))
    (φ : ℝ → Fin N → RealSphereVec d) {τ : ℝ} (hτ : 0 < τ)
    (hτ_ub : τ < 1 / (8 * ((d : ℝ) * Matrix.entryMaxNorm Ω + 2 * κ)))
    (hφ_cont : ContinuousOn φ (Set.Icc (-τ) 0))
    (hφ_norm : ∀ t ∈ Set.Icc (-τ) 0, ∀ j : Fin N, ‖φ t j‖ = 1)
    (hφ_diam : ∀ t ∈ Set.Icc (-τ) 0, realEnsembleDiam (by omega : 0 < N) (φ t) < 1 / 8) :
    ∃ x : ℝ → Fin N → RealSphereVec d,
      IsGlobalDelayedLSSol κ (fun _ ↦ Ω) φ τ x ∧
      (∀ y : ℝ → Fin N → RealSphereVec d, IsGlobalDelayedLSSol κ (fun _ ↦ Ω) φ τ y →
        Set.EqOn y x (Set.Ici (-τ))) ∧
      Tendsto (fun t ↦ realEnsembleDiam (by omega : 0 < N) (x t)) atTop (𝓝 0) := by
  obtain ⟨x, hx, huniq⟩ :=
    existsUnique_isGlobalDelayedLSSol κ (fun _ ↦ Ω) (fun _ ↦ hΩ) φ hτ hφ_cont
  exact ⟨x, hx, huniq, delayedLS_completeAggregation_of_sol κ hN hκ Ω hΩ φ hτ hτ_ub
    hφ_norm hφ_diam hx⟩

end DelayedSphere

end Papers.arxiv_2101_03451

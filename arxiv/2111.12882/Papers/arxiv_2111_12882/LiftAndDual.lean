module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Garibaldi, Irene Inoquio-Renteria,
   "A Ruelle–Perron–Frobenius theorem for expanding circle maps with an indifferent fixed
   point", arXiv:2111.12882, https://arxiv.org/abs/2111.12882, DOI:
   https://doi.org/10.1007/s11005-022-01573-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12882.Defs
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

import PaperLib.Dynamics.Circle.MapLift
import PaperLib.MeasureTheory.Integral.WeakSemicontinuity
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Order.Interval.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Circle Lifts, Inverse Branches, and Transfer Operator Foundations (`arXiv:2111.12882`)

Proves continuity, strict monotonicity, and 1-Lipschitz invertibility of the real lift
`liftOfCoeff V` for `V` satisfying `IsIndifferentExpandingCoeff V σ`, constructs the $N_V$
inverse branches and preimage zero breakpoints, proves continuity of `circleMapOfCoeff V`,
constructs the bounded linear transfer operators $\mathscr{L}_f$ on $C(\mathbb{T}, \mathbb{R})$
and $C(\mathbb{T}, \mathbb{C})$ and their duals $\mathscr{L}_f^*$, and establishes continuity
of the normalized dual map on `ProbabilityMeasure UnitAddCircle`.
-/

public section

namespace Papers.arxiv_2111_12882

open scoped Topology ENNReal NNReal BigOperators
open Filter Function MeasureTheory Set

/-! ### Real Lift, Inverse Branches, and Continuity of `circleMapOfCoeff` -/

private lemma unitLift_sub_ge {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * (1 + V (b - a)) ≤ b * (1 + V b) - a * (1 + V a) := by
  have h1 : V a ≤ V b := hV.monotoneOn ha (ha.trans hab) hab
  have h2 : V (b - a) ≤ V b :=
    hV.monotoneOn (sub_nonneg.mpr hab) (ha.trans hab) (sub_le_self b ha)
  calc
    (b - a) * (1 + V (b - a)) ≤ (b - a) * (1 + V b) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (sub_nonneg.mpr hab)
    _ ≤ (b - a) * (1 + V b) + a * (V b - V a) :=
      le_add_of_nonneg_right (mul_nonneg ha (sub_nonneg.mpr h1))
    _ = b * (1 + V b) - a * (1 + V a) := by ring

private lemma liftOfCoeff_eq_on_unit {V : ℝ → ℝ} {k : ℤ} {x : ℝ}
    (hx : (k : ℝ) ≤ x) (hx1 : x ≤ (k : ℝ) + 1) :
    liftOfCoeff V x = (k : ℝ) * (1 + V 1) + (x - k) * (1 + V (x - k)) := by
  have hx0 : 0 ≤ x - k := sub_nonneg.mpr hx
  rcases eq_or_lt_of_le hx1 with hx_eq1 | hx_lt1
  · have hsub1 : x - (k : ℝ) = 1 := by linarith
    calc
      liftOfCoeff V x = liftOfCoeff V (0 + ((k + 1 : ℤ) : ℝ)) := by
        congr 1; push_cast; linarith
      _ = ((k + 1 : ℤ) : ℝ) * (1 + V 1) := by rw [liftOfCoeff_add_int, liftOfCoeff_zero, zero_add]
      _ = (k : ℝ) * (1 + V 1) + (x - k) * (1 + V (x - k)) := by
        rw [hsub1]; push_cast; ring
  · have hmem : x - (k : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨hx0, sub_lt_iff_lt_add'.mpr hx_lt1⟩
    calc
      liftOfCoeff V x = liftOfCoeff V ((x - k) + k) := by congr 1; ring
      _ = liftOfCoeff V (x - k) + (k : ℝ) * (1 + V 1) := liftOfCoeff_add_int V (x - k) k
      _ = (k : ℝ) * (1 + V 1) + (x - k) * (1 + V (x - k)) := by
        rw [liftOfCoeff_eq_of_mem_Ico V hmem]; ring

private lemma liftOfCoeff_sub_ge_on_unit {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) {k : ℤ} {x y : ℝ}
    (hx : (k : ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ (k : ℝ) + 1) :
    y - x ≤ liftOfCoeff V y - liftOfCoeff V x := by
  have hx0 : 0 ≤ x - k := sub_nonneg.mpr hx
  have hxy' : x - k ≤ y - k := sub_le_sub_right hxy _
  rw [liftOfCoeff_eq_on_unit hx (hxy.trans hy), liftOfCoeff_eq_on_unit (hx.trans hxy) hy]
  have hsub := unitLift_sub_ge hV hx0 hxy'
  have hVnn : 0 ≤ V (y - k - (x - k)) := hV.nonneg (sub_nonneg.mpr hxy')
  have h1 : y - x = (y - k - (x - k)) * 1 := by ring
  calc
    y - x = (y - k - (x - k)) * 1 := h1
    _ ≤ (y - k - (x - k)) * (1 + V (y - k - (x - k))) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hVnn) (sub_nonneg.mpr hxy')
    _ ≤ (y - k) * (1 + V (y - k)) - (x - k) * (1 + V (x - k)) := hsub
    _ = ((k : ℝ) * (1 + V 1) + (y - k) * (1 + V (y - k))) -
        ((k : ℝ) * (1 + V 1) + (x - k) * (1 + V (x - k))) := by ring

lemma liftOfCoeff_sub_ge {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    {x y : ℝ} (hxy : x ≤ y) :
    y - x ≤ liftOfCoeff V y - liftOfCoeff V x := by
  have hx_ge : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hy_ge : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have hfloor : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy
  have hdiff : ∀ n : ℕ, ∀ x₀ y₀ : ℝ, ⌊y₀⌋ - ⌊x₀⌋ = n → x₀ ≤ y₀ →
      y₀ - x₀ ≤ liftOfCoeff V y₀ - liftOfCoeff V x₀ := by
    intro n
    induction n with
    | zero =>
      intro x₀ y₀ hn hle
      have hfl : ⌊x₀⌋ = ⌊y₀⌋ := by omega
      have hy0_lt : y₀ ≤ (⌊x₀⌋ : ℝ) + 1 := by
        rw [hfl]
        exact (Int.lt_floor_add_one y₀).le
      exact liftOfCoeff_sub_ge_on_unit hV (Int.floor_le x₀) hle hy0_lt
    | succ n ih =>
      intro x₀ y₀ hn hle
      let m : ℤ := ⌊x₀⌋ + 1
      have hxm : x₀ ≤ (m : ℝ) := by
        dsimp [m]
        push_cast
        exact (Int.lt_floor_add_one x₀).le
      have hmy : (m : ℝ) ≤ y₀ := by
        have hm_le : m ≤ ⌊y₀⌋ := by omega
        exact (Int.cast_le.mpr hm_le).trans (Int.floor_le y₀)
      have h1 := liftOfCoeff_sub_ge_on_unit hV (Int.floor_le x₀) hxm (by simp [m])
      have h2 := ih (m : ℝ) y₀ (by simp [m]; omega) hmy
      linarith
  exact hdiff (⌊y⌋ - ⌊x⌋).toNat x y (by omega) hxy

lemma strictMono_liftOfCoeff {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ) :
    StrictMono (liftOfCoeff V) := by
  intro x y hxy
  have h1 := liftOfCoeff_sub_ge hV hxy.le
  linarith

lemma continuous_liftOfCoeff {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ) :
    Continuous (liftOfCoeff V) := by
  rw [continuous_iff_continuousAt]
  intro x
  let g : ℝ → ℝ := fun t ↦ t * (1 + V t)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    continuousOn_id.mul (continuousOn_const.add (hV.continuousOn.mono Set.Icc_subset_Ici_self))
  by_cases hx_int : ∃ k : ℤ, x = k
  · obtain ⟨k, rfl⟩ := hx_int
    rw [continuousAt_iff_continuous_left'_right']
    refine ⟨?_, ?_⟩
    · have hleft : Tendsto (fun t : ℝ ↦ (k - 1 : ℝ) * (1 + V 1) + g (t - (k - 1)))
          (𝓝[<] (k : ℝ)) (𝓝 (liftOfCoeff V (k : ℝ))) := by
        have h1 : Tendsto (fun t : ℝ ↦ t - ((k : ℝ) - 1))
            (𝓝[<] (k : ℝ)) (𝓝[Set.Icc (0 : ℝ) 1] 1) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have htend : Tendsto (fun t : ℝ ↦ t - ((k : ℝ) - 1)) (𝓝 (k : ℝ))
                (𝓝 ((k : ℝ) - ((k : ℝ) - 1))) :=
              (continuous_id.sub continuous_const).tendsto (k : ℝ)
            rw [show (k : ℝ) - ((k : ℝ) - 1) = 1 by ring] at htend
            exact htend.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsLT (by linarith : (k : ℝ) - 1 < k)] with t ht
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have h01 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
        have hg1 : ContinuousWithinAt g (Set.Icc (0 : ℝ) 1) 1 := hg_cont 1 h01
        have hcomp : Tendsto (fun t : ℝ ↦ g (t - ((k : ℝ) - 1))) (𝓝[<] (k : ℝ)) (𝓝 (g 1)) :=
          hg1.tendsto.comp h1
        have hlim : (k - 1 : ℝ) * (1 + V 1) + g 1 = liftOfCoeff V (k : ℝ) := by
          have hk0 : liftOfCoeff V (k : ℝ) = (k : ℝ) * (1 + V 1) := by
            simpa using liftOfCoeff_add_int V 0 k
          dsimp [g]
          rw [hk0]
          ring
        rw [← hlim]
        exact tendsto_const_nhds.add hcomp
      refine hleft.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by linarith : (k : ℝ) - 1 < k)] with t ht
      have hmem : t - ((k : ℝ) - 1) ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have heq := liftOfCoeff_eq_on_unit (V := V) (k := k - 1) (x := t)
        (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2])
      push_cast at heq
      dsimp [g]
      linarith
    · have hright : Tendsto (fun t : ℝ ↦ (k : ℝ) * (1 + V 1) + g (t - k))
          (𝓝[>] (k : ℝ)) (𝓝 (liftOfCoeff V (k : ℝ))) := by
        have h1 : Tendsto (fun t : ℝ ↦ t - (k : ℝ))
            (𝓝[>] (k : ℝ)) (𝓝[Set.Icc (0 : ℝ) 1] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have htend : Tendsto (fun t : ℝ ↦ t - (k : ℝ)) (𝓝 (k : ℝ)) (𝓝 ((k : ℝ) - k)) :=
              (continuous_id.sub continuous_const).tendsto (k : ℝ)
            rw [sub_self] at htend
            exact htend.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT (by linarith : (k : ℝ) < k + 1)] with t ht
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have h00 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        have hg0 : ContinuousWithinAt g (Set.Icc (0 : ℝ) 1) 0 := hg_cont 0 h00
        have hcomp : Tendsto (fun t : ℝ ↦ g (t - (k : ℝ))) (𝓝[>] (k : ℝ)) (𝓝 (g 0)) :=
          hg0.tendsto.comp h1
        have hlim : (k : ℝ) * (1 + V 1) + g 0 = liftOfCoeff V (k : ℝ) := by
          have hk0 : liftOfCoeff V (k : ℝ) = (k : ℝ) * (1 + V 1) := by
            simpa using liftOfCoeff_add_int V 0 k
          dsimp [g]
          rw [hk0, hV.map_zero]
          ring
        rw [← hlim]
        exact tendsto_const_nhds.add hcomp
      refine hright.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith : (k : ℝ) < k + 1)] with t ht
      have heq := liftOfCoeff_eq_on_unit (V := V) (k := k) (x := t)
        (by linarith [ht.1]) (by linarith [ht.2])
      dsimp [g]
      linarith
  · have hlt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) fun h ↦ hx_int ⟨⌊x⌋, h.symm⟩
    have hgt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    have hopen : Set.Ioo (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨hlt, hgt⟩
    have hcont_on : ContinuousOn (fun t ↦ (⌊x⌋ : ℝ) * (1 + V 1) + g (t - ⌊x⌋))
        (Set.Ioo (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1)) := by
      refine continuousOn_const.add
        (hg_cont.comp (continuous_id.sub continuous_const).continuousOn ?_)
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heq : Set.EqOn (liftOfCoeff V) (fun t ↦ (⌊x⌋ : ℝ) * (1 + V 1) + g (t - ⌊x⌋))
        (Set.Ioo (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1)) := by
      intro t ht
      exact liftOfCoeff_eq_on_unit (V := V) (k := ⌊x⌋) (x := t) ht.1.le ht.2.le
    exact (hcont_on.continuousAt hopen).congr (eventuallyEq_of_mem hopen fun t ht ↦ (heq ht).symm)

lemma surjective_liftOfCoeff {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ) :
    Surjective (liftOfCoeff V) := by
  intro y
  let A : ℝ := min 0 y - 1
  let B : ℝ := max 0 y + 1
  have hAB : A ≤ B := by
    dsimp [A, B]
    linarith [min_le_left (0 : ℝ) y, le_max_left (0 : ℝ) y]
  have hA_le : liftOfCoeff V A ≤ y := by
    have h1 := liftOfCoeff_sub_ge hV (by dsimp [A]; linarith [min_le_left (0 : ℝ) y] : A ≤ 0)
    rw [liftOfCoeff_zero] at h1
    dsimp [A] at h1 ⊢
    linarith [min_le_right (0 : ℝ) y]
  have hy_le : y ≤ liftOfCoeff V B := by
    have h1 := liftOfCoeff_sub_ge hV (by dsimp [B]; linarith [le_max_left (0 : ℝ) y] : 0 ≤ B)
    rw [liftOfCoeff_zero] at h1
    dsimp [B] at h1 ⊢
    linarith [le_max_right (0 : ℝ) y]
  obtain ⟨x, _, hx⟩ :=
    intermediate_value_Icc hAB (continuous_liftOfCoeff hV).continuousOn ⟨hA_le, hy_le⟩
  exact ⟨x, hx⟩

lemma bijective_liftOfCoeff {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ) :
    Bijective (liftOfCoeff V) :=
  ⟨(strictMono_liftOfCoeff hV).injective, surjective_liftOfCoeff hV⟩

/-- Global inverse $G^{-1} : \mathbb{R} \to \mathbb{R}$ of the real lift `liftOfCoeff V`. -/
noncomputable def invLiftOfCoeff (V : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFun (liftOfCoeff V)

lemma invLiftOfCoeff_def (V : ℝ → ℝ) :
    invLiftOfCoeff V = Function.invFun (liftOfCoeff V) := by
  rw [invLiftOfCoeff]

lemma liftOfCoeff_invLiftOfCoeff {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    (y : ℝ) : liftOfCoeff V (invLiftOfCoeff V y) = y := by
  rw [invLiftOfCoeff]
  exact Function.rightInverse_invFun (surjective_liftOfCoeff hV) y

lemma invLiftOfCoeff_liftOfCoeff {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    (x : ℝ) : invLiftOfCoeff V (liftOfCoeff V x) = x := by
  rw [invLiftOfCoeff]
  exact Function.leftInverse_invFun (strictMono_liftOfCoeff hV).injective x

lemma strictMono_invLiftOfCoeff {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ) :
    StrictMono (invLiftOfCoeff V) := by
  intro y₁ y₂ hy
  by_contra hnot
  have hle : invLiftOfCoeff V y₂ ≤ invLiftOfCoeff V y₁ := le_of_not_gt hnot
  have hlift := (strictMono_liftOfCoeff hV).monotone hle
  rw [liftOfCoeff_invLiftOfCoeff hV, liftOfCoeff_invLiftOfCoeff hV] at hlift
  linarith

lemma abs_invLiftOfCoeff_sub_le {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    (y₁ y₂ : ℝ) : |invLiftOfCoeff V y₁ - invLiftOfCoeff V y₂| ≤ |y₁ - y₂| := by
  rcases le_total y₁ y₂ with hy | hy
  · have hx : invLiftOfCoeff V y₁ ≤ invLiftOfCoeff V y₂ :=
      (strictMono_invLiftOfCoeff hV).monotone hy
    have hgap := liftOfCoeff_sub_ge hV hx
    rw [liftOfCoeff_invLiftOfCoeff hV, liftOfCoeff_invLiftOfCoeff hV] at hgap
    rw [abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr hy)]
    linarith
  · have hx : invLiftOfCoeff V y₂ ≤ invLiftOfCoeff V y₁ :=
      (strictMono_invLiftOfCoeff hV).monotone hy
    have hgap := liftOfCoeff_sub_ge hV hx
    rw [liftOfCoeff_invLiftOfCoeff hV, liftOfCoeff_invLiftOfCoeff hV] at hgap
    rw [abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg (sub_nonneg.mpr hy)]
    linarith

lemma continuous_invLiftOfCoeff {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ) :
    Continuous (invLiftOfCoeff V) := by
  rw [Metric.continuous_iff]
  intro y ε hε
  refine ⟨ε, hε, fun y' hy' ↦ ?_⟩
  rw [Real.dist_eq] at hy' ⊢
  exact (abs_invLiftOfCoeff_sub_le hV y' y).trans_lt hy'

lemma invLiftOfCoeff_add_branchCount_int {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (y : ℝ) (k : ℤ) :
    invLiftOfCoeff V (y + (k : ℝ) * (branchCount V : ℝ)) = invLiftOfCoeff V y + (k : ℝ) := by
  apply (strictMono_liftOfCoeff hV).injective
  rw [liftOfCoeff_invLiftOfCoeff hV, liftOfCoeff_add_int, liftOfCoeff_invLiftOfCoeff hV,
    coe_branchCount_eq hV]

/-- Real breakpoint $a_i \in [0, 1]$ (`a₀ = 0`, `a_{N_V} = 1`) satisfying
`liftOfCoeff V (preimageZeroReal V i) = i`. -/
noncomputable def preimageZeroReal (V : ℝ → ℝ) (i : ℕ) : ℝ :=
  invLiftOfCoeff V (i : ℝ)

lemma preimageZeroReal_zero {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ) :
    preimageZeroReal V 0 = 0 := by
  rw [preimageZeroReal, Nat.cast_zero]
  calc
    invLiftOfCoeff V 0 = invLiftOfCoeff V (liftOfCoeff V 0) := by rw [liftOfCoeff_zero]
    _ = 0 := invLiftOfCoeff_liftOfCoeff hV 0

lemma preimageZeroReal_branchCount {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ) :
    preimageZeroReal V (branchCount V) = 1 := by
  rw [preimageZeroReal, coe_branchCount_eq hV, ← liftOfCoeff_one V]
  exact invLiftOfCoeff_liftOfCoeff hV 1

lemma strictMono_preimageZeroReal {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ) :
    StrictMono (preimageZeroReal V) :=
  fun _ _ h ↦ strictMono_invLiftOfCoeff hV (Nat.cast_lt.mpr h)

/-- $i$-th inverse branch of `circleMapOfCoeff V` on `UnitAddCircle`. -/
noncomputable def branchInv (V : ℝ → ℝ) (i : ℕ) (x : UnitAddCircle) : UnitAddCircle :=
  ((invLiftOfCoeff V (circleRep x + (i : ℝ)) : ℝ) : UnitAddCircle)

lemma branchInv_def (V : ℝ → ℝ) (i : ℕ) (x : UnitAddCircle) :
    branchInv V i x = ((invLiftOfCoeff V (circleRep x + (i : ℝ)) : ℝ) : UnitAddCircle) := by
  rw [branchInv]

lemma circleMapOfCoeff_branchInv {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    (i : ℕ) (x : UnitAddCircle) :
    circleMapOfCoeff V (branchInv V i x) = x := by
  rw [branchInv, ← coe_liftOfCoeff hV, liftOfCoeff_invLiftOfCoeff hV]
  rw [← Int.cast_natCast i, UnitAddCircle.coe_add_int (circleRep x) (i : ℤ)]
  exact coe_circleRep x

lemma bijOn_branchInv {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    (x : UnitAddCircle) :
    Set.BijOn (fun i : Fin (branchCount V) ↦ branchInv V i.1 x) Set.univ
      {y : UnitAddCircle | circleMapOfCoeff V y = x} := by
  refine ⟨fun i _ ↦ circleMapOfCoeff_branchInv hV i.1 x, ?_, ?_⟩
  · intro i _ j _ hij
    have hi_mem : invLiftOfCoeff V (circleRep x + (i.1 : ℝ)) ∈ Set.Ico (0 : ℝ) 1 := by
      have h0 : (0 : ℝ) ≤ circleRep x + (i.1 : ℝ) :=
        add_nonneg (circleRep_nonneg x) (Nat.cast_nonneg _)
      have h1 : circleRep x + (i.1 : ℝ) < (branchCount V : ℝ) := by
        have hi_lt : (i.1 : ℝ) + 1 ≤ (branchCount V : ℝ) := by exact_mod_cast i.isLt
        linarith [circleRep_lt_one x]
      refine ⟨?_, ?_⟩
      · calc
          0 = invLiftOfCoeff V (liftOfCoeff V 0) := (invLiftOfCoeff_liftOfCoeff hV 0).symm
          _ ≤ invLiftOfCoeff V (circleRep x + (i.1 : ℝ)) := by
            rw [liftOfCoeff_zero]
            exact (strictMono_invLiftOfCoeff hV).monotone h0
      · rw [← preimageZeroReal_branchCount hV, preimageZeroReal]
        exact strictMono_invLiftOfCoeff hV h1
    have hj_mem : invLiftOfCoeff V (circleRep x + (j.1 : ℝ)) ∈ Set.Ico (0 : ℝ) 1 := by
      have h0 : (0 : ℝ) ≤ circleRep x + (j.1 : ℝ) :=
        add_nonneg (circleRep_nonneg x) (Nat.cast_nonneg _)
      have h1 : circleRep x + (j.1 : ℝ) < (branchCount V : ℝ) := by
        have hj_lt : (j.1 : ℝ) + 1 ≤ (branchCount V : ℝ) := by exact_mod_cast j.isLt
        linarith [circleRep_lt_one x]
      refine ⟨?_, ?_⟩
      · calc
          0 = invLiftOfCoeff V (liftOfCoeff V 0) := (invLiftOfCoeff_liftOfCoeff hV 0).symm
          _ ≤ invLiftOfCoeff V (circleRep x + (j.1 : ℝ)) := by
            rw [liftOfCoeff_zero]
            exact (strictMono_invLiftOfCoeff hV).monotone h0
      · rw [← preimageZeroReal_branchCount hV, preimageZeroReal]
        exact strictMono_invLiftOfCoeff hV h1
    have hreal := UnitAddCircle.injOn_coe_Ico 0 (by simpa using hi_mem) (by simpa using hj_mem) hij
    have harg := (strictMono_invLiftOfCoeff hV).injective hreal
    have hnat : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hnat)
  · intro y hy
    change circleMapOfCoeff V y = x at hy
    let u := circleRep y
    have hu_mem : u ∈ Set.Ico (0 : ℝ) 1 := circleRep_mem_Ico y
    have hlift_ge : 0 ≤ liftOfCoeff V u := by
      calc
        0 = liftOfCoeff V 0 := (liftOfCoeff_zero V).symm
        _ ≤ liftOfCoeff V u := (strictMono_liftOfCoeff hV).monotone hu_mem.1
    have hlift_lt : liftOfCoeff V u < (branchCount V : ℝ) := by
      calc
        liftOfCoeff V u < liftOfCoeff V 1 := strictMono_liftOfCoeff hV hu_mem.2
        _ = (branchCount V : ℝ) := by rw [liftOfCoeff_one, coe_branchCount_eq hV]
    have hcoe_eq : ((liftOfCoeff V u : ℝ) : UnitAddCircle) = x := by
      rw [coe_liftOfCoeff hV, coe_circleRep, hy]
    obtain ⟨k, hk⟩ :=
      (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (liftOfCoeff V u) (circleRep x)).mp
        (by simpa [coe_circleRep] using hcoe_eq)
    have hk_eq : (k : ℝ) = liftOfCoeff V u - circleRep x := hk.symm
    have hk_ge : 0 ≤ k := by
      have hk_real : (-1 : ℝ) < (k : ℝ) := by linarith [circleRep_lt_one x]
      have hk_int : (-1 : ℤ) < k := by exact_mod_cast hk_real
      omega
    have hk_lt : k < (branchCount V : ℤ) := by
      have hk_real : (k : ℝ) < (branchCount V : ℝ) := by linarith [circleRep_nonneg x]
      exact_mod_cast hk_real
    refine ⟨⟨k.toNat, by omega⟩, Set.mem_univ _, ?_⟩
    dsimp only [branchInv]
    have hk_nat : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_ge
    rw [hk_nat, show circleRep x + (k : ℝ) = liftOfCoeff V u by linarith,
      invLiftOfCoeff_liftOfCoeff hV, coe_circleRep]

lemma continuous_circleMapOfCoeff {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ) :
    Continuous (circleMapOfCoeff V) :=
  Dynamics.IsCircleMapLift.continuous_circleMap
    ⟨continuous_liftOfCoeff hV, fun x ↦ coe_liftOfCoeff hV x⟩

/-! ### Continuity of Regular Functions, Transfer Operators, and Dual Maps -/

lemma HasModulus.continuous {ω : ℝ → ℝ} (hω : IsConcaveModulus ω) {φ : UnitAddCircle → ℝ}
    (hφ : HasModulus ω φ) : Continuous φ := by
  obtain ⟨C, hC, hbound⟩ := hasModulus_iff.mp hφ
  rw [Metric.continuous_iff]
  intro x ε hε
  have hω_lim : Tendsto ω (𝓝[≥] 0) (𝓝 0) := by
    simpa [hω.map_zero] using (hω.continuousOn 0 (Set.mem_Ici.mpr le_rfl)).tendsto
  rw [Metric.tendsto_nhdsWithin_nhds] at hω_lim
  obtain ⟨δ, hδ, hδ_bound⟩ := hω_lim (ε / C) (div_pos hε hC)
  refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq]
  have hdist : dist x y < δ := by simpa [dist_comm] using hy
  have hω_le : ω (dist x y) < ε / C := by
    simpa [Real.dist_eq, hω.map_zero, abs_of_nonneg (hω.nonneg dist_nonneg),
      abs_of_nonneg dist_nonneg] using hδ_bound dist_nonneg (by simpa [Real.dist_eq] using hdist)
  calc
    |φ y - φ x| = |φ x - φ y| := abs_sub_comm _ _
    _ ≤ C * ω (dist x y) := hbound x y
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hω_le hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

lemma transferOpFun_eq_sum {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    (f φ : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    transferOpFun (circleMapOfCoeff V) f φ x =
      ∑ i : Fin (branchCount V),
        Real.exp (f (branchInv V i.1 x)) * φ (branchInv V i.1 x) := by
  rw [transferOpFun_def]
  let g : UnitAddCircle → ℝ := fun y ↦ Real.exp (f y) * φ y
  have hsupp : (Function.support fun y ↦ if circleMapOfCoeff V y = x then g y else 0) ⊆
      {y | circleMapOfCoeff V y = x} := by
    intro y hy
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp,
      Set.mem_ofPred_eq] at hy ⊢
    exact hy.1
  have hfin : {y : UnitAddCircle | circleMapOfCoeff V y = x}.Finite :=
    Set.Finite.image (fun i : Fin (branchCount V) ↦ branchInv V i.1 x)
      Set.finite_univ |>.subset (by
        rw [Set.image_univ]
        intro y hy
        obtain ⟨i, _, hi⟩ := (bijOn_branchInv hV x).2.2 hy
        exact ⟨i, hi⟩)
  rw [finsum_eq_sum_of_support_subset _ (hsupp.trans hfin.coe_toFinset.superset)]
  calc
    ∑ y ∈ hfin.toFinset, (if circleMapOfCoeff V y = x then g y else 0)
      = ∑ y ∈ hfin.toFinset, g y := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hy' : circleMapOfCoeff V y = x := hfin.mem_toFinset.mp hy
          simp [hy']
    _ = ∑ i : Fin (branchCount V), g (branchInv V i.1 x) := by
          symm
          refine Finset.sum_nbij (fun i : Fin (branchCount V) ↦ branchInv V i.1 x)
            (fun i _ ↦ hfin.mem_toFinset.mpr (circleMapOfCoeff_branchInv hV i.1 x))
            (fun i _ j _ h ↦ (bijOn_branchInv hV x).injOn (Set.mem_univ i) (Set.mem_univ j) h)
            (fun y hy ↦ by
              obtain ⟨i, _, hi⟩ := (bijOn_branchInv hV x).2.2 (hfin.mem_toFinset.mp hy)
              exact ⟨i, Finset.mem_univ i, hi⟩)
            (fun _ _ ↦ rfl)

lemma transferOpComplexFun_eq_sum {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    (f : UnitAddCircle → ℝ) (φ : UnitAddCircle → ℂ) (x : UnitAddCircle) :
    transferOpComplexFun (circleMapOfCoeff V) f φ x =
      ∑ i : Fin (branchCount V),
        ((Real.exp (f (branchInv V i.1 x)) : ℝ) : ℂ) * φ (branchInv V i.1 x) := by
  rw [transferOpComplexFun_def]
  let g : UnitAddCircle → ℂ := fun y ↦ ((Real.exp (f y) : ℝ) : ℂ) * φ y
  have hsupp : (Function.support fun y ↦ if circleMapOfCoeff V y = x then g y else 0) ⊆
      {y | circleMapOfCoeff V y = x} := by
    intro y hy
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp,
      Set.mem_ofPred_eq] at hy ⊢
    exact hy.1
  have hfin : {y : UnitAddCircle | circleMapOfCoeff V y = x}.Finite :=
    Set.Finite.image (fun i : Fin (branchCount V) ↦ branchInv V i.1 x)
      Set.finite_univ |>.subset (by
        rw [Set.image_univ]
        intro y hy
        obtain ⟨i, _, hi⟩ := (bijOn_branchInv hV x).2.2 hy
        exact ⟨i, hi⟩)
  rw [finsum_eq_sum_of_support_subset _ (hsupp.trans hfin.coe_toFinset.superset)]
  calc
    ∑ y ∈ hfin.toFinset, (if circleMapOfCoeff V y = x then g y else 0)
      = ∑ y ∈ hfin.toFinset, g y := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hy' : circleMapOfCoeff V y = x := hfin.mem_toFinset.mp hy
          simp [hy']
    _ = ∑ i : Fin (branchCount V), g (branchInv V i.1 x) := by
          symm
          refine Finset.sum_nbij (fun i : Fin (branchCount V) ↦ branchInv V i.1 x)
            (fun i _ ↦ hfin.mem_toFinset.mpr (circleMapOfCoeff_branchInv hV i.1 x))
            (fun i _ j _ h ↦ (bijOn_branchInv hV x).injOn (Set.mem_univ i) (Set.mem_univ j) h)
            (fun y hy ↦ by
              obtain ⟨i, _, hi⟩ := (bijOn_branchInv hV x).2.2 (hfin.mem_toFinset.mp hy)
              exact ⟨i, Finset.mem_univ i, hi⟩)
            (fun _ _ ↦ rfl)

private lemma sum_branchShift_eq {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    {M : Type*} [AddCommMonoid M] (g : UnitAddCircle → M) (u : ℝ) (k : ℤ) :
    ∑ i : Fin (branchCount V),
        g ((invLiftOfCoeff V (u + (k : ℝ) + (i.1 : ℝ)) : ℝ) : UnitAddCircle) =
      ∑ i : Fin (branchCount V),
        g ((invLiftOfCoeff V (u + (i.1 : ℝ)) : ℝ) : UnitAddCircle) := by
  have hN_pos : 0 < branchCount V := by linarith [branchCount_ge_two hV]
  have : NeZero (branchCount V) := ⟨hN_pos.ne'⟩
  let kFin : Fin (branchCount V) := Fin.ofNat (branchCount V) (Int.toNat (k % (branchCount V : ℤ)))
  have hk_eq : ∃ q : ℤ, k = q * (branchCount V : ℤ) + (kFin.1 : ℤ) := by
    have hk_mod_nn : 0 ≤ k % (branchCount V : ℤ) := Int.emod_nonneg k (by exact_mod_cast hN_pos.ne')
    have hk_mod_lt : k % (branchCount V : ℤ) < (branchCount V : ℤ) :=
      Int.emod_lt_of_pos k (by exact_mod_cast hN_pos)
    have hkfin_val : (kFin.1 : ℤ) = k % (branchCount V : ℤ) := by
      have hnat : kFin.1 = (k % (branchCount V : ℤ)).toNat % branchCount V := by
        simp [kFin]
      rw [hnat, Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg hk_mod_nn]
    refine ⟨k / (branchCount V : ℤ), ?_⟩
    rw [hkfin_val, Int.emod_def]
    ring
  obtain ⟨q, hkq⟩ := hk_eq
  refine Finset.sum_equiv (Equiv.addRight kFin) (by simp) fun i _ ↦ ?_
  change g ((invLiftOfCoeff V (u + (k : ℝ) + (i.1 : ℝ)) : ℝ) : UnitAddCircle) =
    g ((invLiftOfCoeff V (u + ((i + kFin).1 : ℝ)) : ℝ) : UnitAddCircle)
  have hi_sum : ∃ q' : ℤ,
      (k : ℝ) + (i.1 : ℝ) = ((i + kFin).1 : ℝ) + (q' : ℝ) * (branchCount V : ℝ) := by
    have hval : ((i + kFin).1 : ℤ) = ((i.1 : ℤ) + (kFin.1 : ℤ)) % (branchCount V : ℤ) := by
      simp [Fin.val_add]
    let s : ℤ := ((i.1 : ℤ) + (kFin.1 : ℤ)) / (branchCount V : ℤ)
    have hs : (i.1 : ℤ) + (kFin.1 : ℤ) = ((i + kFin).1 : ℤ) + s * (branchCount V : ℤ) := by
      rw [hval, Int.emod_def]
      dsimp [s]
      ring
    refine ⟨q + s, ?_⟩
    have hZ : k + (i.1 : ℤ) = ((i + kFin).1 : ℤ) + (q + s) * (branchCount V : ℤ) := by linarith
    exact_mod_cast hZ
  obtain ⟨q', hq'⟩ := hi_sum
  rw [add_assoc u, hq', ← add_assoc u, invLiftOfCoeff_add_branchCount_int hV]
  rw [UnitAddCircle.coe_add_int]

private lemma continuousAt_finset_sum' {X ι M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M} {x : X}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun z ↦ ∑ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma continuous_transferOpFun {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    {f φ : UnitAddCircle → ℝ} (hf : Continuous f) (hφ : Continuous φ) :
    Continuous (transferOpFun (circleMapOfCoeff V) f φ) := by
  let g : UnitAddCircle → ℝ := fun y ↦ Real.exp (f y) * φ y
  have hg : Continuous g := (Real.continuous_exp.comp hf).mul hφ
  rw [continuous_iff_continuousAt]
  intro x₀
  let y₀ := circleRep x₀
  have hloc : ContinuousAt (fun x ↦ ∑ i : Fin (branchCount V),
      g ((invLiftOfCoeff V (Dynamics.circleNearestLift y₀ x + (i.1 : ℝ)) : ℝ) : UnitAddCircle))
      x₀ := by
    refine continuousAt_finset_sum' Finset.univ fun i _ ↦ ?_
    have hnl : ContinuousAt (Dynamics.circleNearestLift y₀) x₀ := by
      refine Dynamics.continuousAt_circleNearestLift ?_
      rw [coe_circleRep, dist_self]
      norm_num
    exact hg.continuousAt.comp (continuous_quotient_mk'.continuousAt.comp
      ((continuous_invLiftOfCoeff hV).continuousAt.comp (hnl.add continuousAt_const)))
  refine hloc.congr (Eventually.of_forall fun x ↦ ?_)
  rw [transferOpFun_eq_sum hV f φ x]
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub
    (Dynamics.circleNearestLift y₀ x) (circleRep x)).mp (by
      rw [Dynamics.coe_circleNearestLift, coe_circleRep])
  have hnl_eq : Dynamics.circleNearestLift y₀ x = circleRep x + k := by linarith
  have hsum := sum_branchShift_eq hV g (circleRep x) k
  rw [← hnl_eq] at hsum
  dsimp only [g, branchInv] at hsum ⊢
  exact hsum

lemma continuous_transferOpComplexFun {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    {f : UnitAddCircle → ℝ} (hf : Continuous f) {φ : UnitAddCircle → ℂ} (hφ : Continuous φ) :
    Continuous (transferOpComplexFun (circleMapOfCoeff V) f φ) := by
  let g : UnitAddCircle → ℂ := fun y ↦ ((Real.exp (f y) : ℝ) : ℂ) * φ y
  have hg : Continuous g := (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hf)).mul hφ
  rw [continuous_iff_continuousAt]
  intro x₀
  let y₀ := circleRep x₀
  have hloc : ContinuousAt (fun x ↦ ∑ i : Fin (branchCount V),
      g ((invLiftOfCoeff V (Dynamics.circleNearestLift y₀ x + (i.1 : ℝ)) : ℝ) : UnitAddCircle))
      x₀ := by
    refine continuousAt_finset_sum' Finset.univ fun i _ ↦ ?_
    have hnl : ContinuousAt (Dynamics.circleNearestLift y₀) x₀ := by
      refine Dynamics.continuousAt_circleNearestLift ?_
      rw [coe_circleRep, dist_self]
      norm_num
    exact hg.continuousAt.comp (continuous_quotient_mk'.continuousAt.comp
      ((continuous_invLiftOfCoeff hV).continuousAt.comp (hnl.add continuousAt_const)))
  refine hloc.congr (Eventually.of_forall fun x ↦ ?_)
  rw [transferOpComplexFun_eq_sum hV f φ x]
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub
    (Dynamics.circleNearestLift y₀ x) (circleRep x)).mp (by
      rw [Dynamics.coe_circleNearestLift, coe_circleRep])
  have hnl_eq : Dynamics.circleNearestLift y₀ x = circleRep x + k := by linarith
  have hsum := sum_branchShift_eq hV g (circleRep x) k
  rw [← hnl_eq] at hsum
  dsimp only [g, branchInv] at hsum ⊢
  exact hsum

private noncomputable def transferOpLM {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) : C(UnitAddCircle, ℝ) →ₗ[ℝ] C(UnitAddCircle, ℝ) :=
  let V := (inFamilyF_iff.mp hT).choose
  let hV := (inFamilyF_iff.mp hT).choose_spec.choose_spec.1
  let hTeq := (inFamilyF_iff.mp hT).choose_spec.choose_spec.2
  { toFun := fun φ ↦
      ⟨transferOpFun T f φ, by
        rw [hTeq]
        exact continuous_transferOpFun hV f.continuous φ.continuous⟩
    map_add' := fun φ ψ ↦ by
      ext x
      simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
      have heq1 := congrArg (fun S ↦ transferOpFun S f (⇑(φ + ψ)) x) hTeq
      have heq2 := congrArg (fun S ↦ transferOpFun S f φ x) hTeq
      have heq3 := congrArg (fun S ↦ transferOpFun S f ψ x) hTeq
      rw [heq1, heq2, heq3, transferOpFun_eq_sum hV, transferOpFun_eq_sum hV,
        transferOpFun_eq_sum hV, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ContinuousMap.add_apply, mul_add]
    map_smul' := fun c φ ↦ by
      ext x
      simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
      have heq1 := congrArg (fun S ↦ transferOpFun S f (⇑(c • φ)) x) hTeq
      have heq2 := congrArg (fun S ↦ transferOpFun S f φ x) hTeq
      rw [heq1, heq2, transferOpFun_eq_sum hV, transferOpFun_eq_sum hV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      ring }

/-- Bounded linear transfer operator $\mathscr{L}_f : C(\mathbb{T}, \mathbb{R}) \to
C(\mathbb{T}, \mathbb{R})$ for $T \in \mathscr{F}$ and continuous $f$. -/
noncomputable def transferOp {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) : C(UnitAddCircle, ℝ) →L[ℝ] C(UnitAddCircle, ℝ) :=
  let V := (inFamilyF_iff.mp hT).choose
  let hV := (inFamilyF_iff.mp hT).choose_spec.choose_spec.1
  let hTeq := (inFamilyF_iff.mp hT).choose_spec.choose_spec.2
  LinearMap.mkContinuous
    (transferOpLM hT f)
    ((branchCount V : ℝ) * Real.exp ‖f‖)
    fun φ ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Real.exp_pos _).le) (norm_nonneg _))]
      intro x
      change |transferOpFun T f φ x| ≤ _
      have heq1 := congrArg (fun S ↦ transferOpFun S f φ x) hTeq
      rw [heq1, transferOpFun_eq_sum hV]
      calc
        |∑ i : Fin (branchCount V), Real.exp (f (branchInv V i.1 x)) * φ (branchInv V i.1 x)|
          ≤ ∑ i : Fin (branchCount V),
              |Real.exp (f (branchInv V i.1 x)) * φ (branchInv V i.1 x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (branchCount V), Real.exp ‖f‖ * ‖φ‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (f.norm_coe_le_norm _)))
              (φ.norm_coe_le_norm _) (abs_nonneg _) (Real.exp_pos _).le
        _ = (branchCount V : ℝ) * Real.exp ‖f‖ * ‖φ‖ := by simp [mul_assoc]

@[simp]
lemma transferOp_apply {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f φ : C(UnitAddCircle, ℝ)) (x : UnitAddCircle) :
    transferOp hT f φ x = transferOpFun T f φ x := by
  rw [transferOp]
  rfl

lemma transferOp_nonneg {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) {φ : C(UnitAddCircle, ℝ)} (hφ : ∀ x, 0 ≤ φ x)
    (x : UnitAddCircle) :
    0 ≤ transferOp hT f φ x := by
  obtain ⟨V, σ, hV, rfl⟩ := inFamilyF_iff.mp hT
  rw [transferOp_apply, transferOpFun_eq_sum hV]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos _).le (hφ _)

lemma transferOp_one_pos {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) (x : UnitAddCircle) :
    0 < transferOp hT f 1 x := by
  obtain ⟨V, σ, hV, rfl⟩ := inFamilyF_iff.mp hT
  rw [transferOp_apply, transferOpFun_eq_sum hV]
  have hge := branchCount_ge_two hV
  have hpos : 0 < ∑ i : Fin (branchCount V), Real.exp (f (branchInv V i.1 x)) := by
    have : Nonempty (Fin (branchCount V)) := ⟨⟨0, by omega⟩⟩
    exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  simpa using hpos

private lemma finite_preimage_iterate_circleMap {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) :
    ∀ (n : ℕ) (x : UnitAddCircle), {y : UnitAddCircle | (circleMapOfCoeff V)^[n] y = x}.Finite
  | 0, x => by simp
  | n + 1, x => by
    have heq : {y : UnitAddCircle | (circleMapOfCoeff V)^[n + 1] y = x} =
        ⋃ i : Fin (branchCount V),
          {y : UnitAddCircle | (circleMapOfCoeff V)^[n] y = branchInv V i.1 x} := by
      ext y
      simp only [Set.mem_ofPred_eq, Function.iterate_succ_apply', Set.mem_iUnion]
      constructor
      · intro hy
        obtain ⟨i, _, hi⟩ := (bijOn_branchInv hV x).2.2 hy
        exact ⟨i, hi.symm⟩
      · rintro ⟨i, hi⟩
        rw [hi]
        exact circleMapOfCoeff_branchInv hV i.1 x
    rw [heq]
    exact Set.finite_iUnion fun i ↦ finite_preimage_iterate_circleMap hV n (branchInv V i.1 x)

lemma transferOp_iterate_apply {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f φ : C(UnitAddCircle, ℝ)) (n : ℕ) (x : UnitAddCircle) :
    ((transferOp hT f)^[n] φ) x =
      ∑ᶠ y : UnitAddCircle, if T^[n] y = x then Real.exp (birkhoffSum T f n y) * φ y else 0 := by
  obtain ⟨V, σ, hV, rfl⟩ := inFamilyF_iff.mp hT
  induction n generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq, birkhoffSum_zero, Pi.zero_apply, Real.exp_zero,
      one_mul]
    symm
    have hsupp : (Function.support fun y : UnitAddCircle ↦ if y = x then φ y else 0) ⊆
        ({x} : Finset UnitAddCircle) := by
      intro y hy
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp,
        Finset.coe_singleton, Set.mem_singleton_iff] at hy ⊢
      exact hy.1
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', transferOp_apply, transferOpFun_eq_sum hV]
    simp_rw [ih]
    have hfin_pre (i : Fin (branchCount V)) :
        {y : UnitAddCircle | (circleMapOfCoeff V)^[n] y = branchInv V i.1 x}.Finite :=
      finite_preimage_iterate_circleMap hV n (branchInv V i.1 x)
    have hfin_all :
        {y : UnitAddCircle | (circleMapOfCoeff V)^[n + 1] y = x}.Finite :=
      finite_preimage_iterate_circleMap hV (n + 1) x
    have hterm (i : Fin (branchCount V)) :
        Real.exp (f (branchInv V i.1 x)) *
          (∑ᶠ y : UnitAddCircle,
            if (circleMapOfCoeff V)^[n] y = branchInv V i.1 x then
              Real.exp (birkhoffSum (circleMapOfCoeff V) f n y) * φ y
            else 0) =
          ∑ y ∈ (hfin_pre i).toFinset,
            Real.exp (birkhoffSum (circleMapOfCoeff V) f (n + 1) y) * φ y := by
      have hsupp : (Function.support fun y : UnitAddCircle ↦
          if (circleMapOfCoeff V)^[n] y = branchInv V i.1 x then
            Real.exp (birkhoffSum (circleMapOfCoeff V) f n y) * φ y
          else 0) ⊆ (hfin_pre i).toFinset := by
        intro y hy
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp,
          Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hy ⊢
        exact hy.1
      rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy_eq : (circleMapOfCoeff V)^[n] y = branchInv V i.1 x := by
        simpa using (hfin_pre i).mem_toFinset.mp hy
      simp only [hy_eq, ↓reduceIte, birkhoffSum_succ, Pi.add_apply, Function.comp_apply,
        Real.exp_add]
      ring
    simp_rw [hterm]
    have hdisj : Pairwise fun i j : Fin (branchCount V) ↦
        Disjoint (hfin_pre i).toFinset (hfin_pre j).toFinset := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro y hyi hyj
      rw [Set.Finite.mem_toFinset] at hyi hyj
      have hbi : branchInv V i.1 x = branchInv V j.1 x := hyi.symm.trans hyj
      exact hij ((bijOn_branchInv hV x).injOn (Set.mem_univ i) (Set.mem_univ j) hbi)
    rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij)]
    have hset_eq : Finset.univ.biUnion (fun i : Fin (branchCount V) ↦ (hfin_pre i).toFinset) =
        hfin_all.toFinset := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_univ, Set.Finite.mem_toFinset, true_and,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi⟩
        rw [Function.iterate_succ_apply', hi]
        exact circleMapOfCoeff_branchInv hV i.1 x
      · intro hy
        rw [Function.iterate_succ_apply'] at hy
        obtain ⟨i, _, hi⟩ := (bijOn_branchInv hV x).2.2 hy
        exact ⟨i, hi.symm⟩
    rw [hset_eq]
    symm
    have hsupp_all : (Function.support fun y : UnitAddCircle ↦
        if (circleMapOfCoeff V)^[n + 1] y = x then
          Real.exp (birkhoffSum (circleMapOfCoeff V) f (n + 1) y) * φ y
        else 0) ⊆ hfin_all.toFinset := by
      intro y hy
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp,
        Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hy ⊢
      exact hy.1
    rw [finsum_eq_sum_of_support_subset _ hsupp_all]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' : (circleMapOfCoeff V)^[n + 1] y = x := hfin_all.mem_toFinset.mp hy
    simp [hy']

private noncomputable def transferOpComplexLM {T : UnitAddCircle → UnitAddCircle}
    (hT : InFamilyF T) (f : C(UnitAddCircle, ℝ)) :
    C(UnitAddCircle, ℂ) →ₗ[ℂ] C(UnitAddCircle, ℂ) :=
  let V := (inFamilyF_iff.mp hT).choose
  let hV := (inFamilyF_iff.mp hT).choose_spec.choose_spec.1
  let hTeq := (inFamilyF_iff.mp hT).choose_spec.choose_spec.2
  { toFun := fun φ ↦
      ⟨transferOpComplexFun T f φ, by
        rw [hTeq]
        exact continuous_transferOpComplexFun hV f.continuous φ.continuous⟩
    map_add' := fun φ ψ ↦ by
      ext x
      simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
      have heq1 := congrArg (fun S ↦ transferOpComplexFun S f (⇑(φ + ψ)) x) hTeq
      have heq2 := congrArg (fun S ↦ transferOpComplexFun S f φ x) hTeq
      have heq3 := congrArg (fun S ↦ transferOpComplexFun S f ψ x) hTeq
      rw [heq1, heq2, heq3, transferOpComplexFun_eq_sum hV, transferOpComplexFun_eq_sum hV,
        transferOpComplexFun_eq_sum hV, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ContinuousMap.add_apply, mul_add]
    map_smul' := fun c φ ↦ by
      ext x
      simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
      have heq1 := congrArg (fun S ↦ transferOpComplexFun S f (⇑(c • φ)) x) hTeq
      have heq2 := congrArg (fun S ↦ transferOpComplexFun S f φ x) hTeq
      rw [heq1, heq2, transferOpComplexFun_eq_sum hV, transferOpComplexFun_eq_sum hV,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      ring }

/-- Bounded $\mathbb{C}$-linear transfer operator $\mathscr{L}_f : C(\mathbb{T}, \mathbb{C}) \to
C(\mathbb{T}, \mathbb{C})$ for $T \in \mathscr{F}$ and continuous $f$. -/
noncomputable def transferOpComplex {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) : C(UnitAddCircle, ℂ) →L[ℂ] C(UnitAddCircle, ℂ) :=
  let V := (inFamilyF_iff.mp hT).choose
  let hV := (inFamilyF_iff.mp hT).choose_spec.choose_spec.1
  let hTeq := (inFamilyF_iff.mp hT).choose_spec.choose_spec.2
  LinearMap.mkContinuous
    (transferOpComplexLM hT f)
    ((branchCount V : ℝ) * Real.exp ‖f‖)
    fun φ ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Real.exp_pos _).le) (norm_nonneg _))]
      intro x
      change ‖transferOpComplexFun T f φ x‖ ≤ _
      rw [hTeq, transferOpComplexFun_eq_sum hV]
      calc
        ‖∑ i : Fin (branchCount V),
            ((Real.exp (f (branchInv V i.1 x)) : ℝ) : ℂ) * φ (branchInv V i.1 x)‖
          ≤ ∑ i : Fin (branchCount V),
              ‖((Real.exp (f (branchInv V i.1 x)) : ℝ) : ℂ) * φ (branchInv V i.1 x)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _i : Fin (branchCount V), Real.exp ‖f‖ * ‖φ‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (f.norm_coe_le_norm _)))
              (φ.norm_coe_le_norm _) (norm_nonneg _) (Real.exp_pos _).le
        _ = (branchCount V : ℝ) * Real.exp ‖f‖ * ‖φ‖ := by simp [mul_assoc]

@[simp]
lemma transferOpComplex_apply {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) (φ : C(UnitAddCircle, ℂ)) (x : UnitAddCircle) :
    transferOpComplex hT f φ x = transferOpComplexFun T f φ x := by
  rw [transferOpComplex]
  rfl

private noncomputable def transferDualLin {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] :
    C(UnitAddCircle, ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun φ ↦ ∫ x, transferOp hT f φ x ∂μ
    map_add' := fun φ ψ ↦ by
      simp only [map_add, ContinuousMap.add_apply]
      exact integral_add ((transferOp hT f φ).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
        ((transferOp hT f ψ).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    map_smul' := fun c φ ↦ by
      simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
      exact integral_const_mul c _ }

private lemma transferDualLin_nonneg {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) (μ : Measure UnitAddCircle) [IsFiniteMeasure μ]
    (φ : C(UnitAddCircle, ℝ)) (hφ : 0 ≤ φ) : 0 ≤ transferDualLin hT f μ φ :=
  integral_nonneg fun x ↦ transferOp_nonneg hT f hφ x

private lemma transferDualLin_one_pos {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) (μ : ProbabilityMeasure UnitAddCircle) :
    0 < transferDualLin hT f (μ : Measure UnitAddCircle) 1 := by
  have hcont : Continuous (transferOp hT f 1) := (transferOp hT f 1).continuous
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hpos0 : 0 < transferOp hT f 1 x₀ := transferOp_one_pos hT f x₀
  have hle : ∀ x, transferOp hT f 1 x₀ ≤ transferOp hT f 1 x := fun x ↦ hx₀ (Set.mem_univ x)
  change 0 < ∫ x, transferOp hT f 1 x ∂(μ : Measure UnitAddCircle)
  calc
    0 < transferOp hT f 1 x₀ := hpos0
    _ = ∫ _x, transferOp hT f 1 x₀ ∂(μ : Measure UnitAddCircle) := by simp
    _ ≤ ∫ x, transferOp hT f 1 x ∂(μ : Measure UnitAddCircle) :=
      integral_mono (integrable_const _) (hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hle

/-- Dual transfer operator $\mathscr{L}_f^* \mu$ acting on finite Borel measures on
`UnitAddCircle`, constructed via Riesz–Markov–Kakutani representation. -/
noncomputable def transferDualMeasure {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] :
    Measure UnitAddCircle :=
  (LinearMap.exists_regular_integral_eq
    (transferDualLin hT f μ) (transferDualLin_nonneg hT f μ)).choose

lemma transferDualMeasure_regular {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] :
    (transferDualMeasure hT f μ).Regular :=
  (LinearMap.exists_regular_integral_eq
    (transferDualLin hT f μ) (transferDualLin_nonneg hT f μ)).choose_spec.1

lemma integral_transferDualMeasure {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) (μ : Measure UnitAddCircle) [IsFiniteMeasure μ]
    (φ : C(UnitAddCircle, ℝ)) :
    ∫ x, φ x ∂(transferDualMeasure hT f μ) = ∫ x, transferOp hT f φ x ∂μ :=
  (LinearMap.exists_regular_integral_eq
    (transferDualLin hT f μ) (transferDualLin_nonneg hT f μ)).choose_spec.2 φ

/-- Normalized dual transfer map $\Phi(\mu) := \frac{\mathscr{L}_f^* \mu}{\int \mathscr{L}_f
\mathbf{1}\,d\mu}$ on `ProbabilityMeasure UnitAddCircle`. -/
noncomputable def normalizedTransferDual {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) (μ : ProbabilityMeasure UnitAddCircle) :
    ProbabilityMeasure UnitAddCircle :=
  ⟨(LinearMap.exists_isProbabilityMeasure_integral_eq_div
      (transferDualLin hT f (μ : Measure UnitAddCircle))
      (transferDualLin_one_pos hT f μ)
      (transferDualLin_nonneg hT f (μ : Measure UnitAddCircle))).choose,
    (LinearMap.exists_isProbabilityMeasure_integral_eq_div
      (transferDualLin hT f (μ : Measure UnitAddCircle))
      (transferDualLin_one_pos hT f μ)
      (transferDualLin_nonneg hT f (μ : Measure UnitAddCircle))).choose_spec.1⟩

lemma integral_normalizedTransferDual {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) (μ : ProbabilityMeasure UnitAddCircle) (φ : C(UnitAddCircle, ℝ)) :
    ∫ x, φ x ∂(normalizedTransferDual hT f μ : Measure UnitAddCircle) =
      (∫ x, transferOp hT f φ x ∂(μ : Measure UnitAddCircle)) /
        (∫ x, transferOp hT f 1 x ∂(μ : Measure UnitAddCircle)) := by
  rw [normalizedTransferDual]
  exact (LinearMap.exists_isProbabilityMeasure_integral_eq_div
    (transferDualLin hT f (μ : Measure UnitAddCircle))
    (transferDualLin_one_pos hT f μ)
    (transferDualLin_nonneg hT f (μ : Measure UnitAddCircle))).choose_spec.2.2 φ

lemma continuous_normalizedTransferDual {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    (f : C(UnitAddCircle, ℝ)) : Continuous (normalizedTransferDual hT f) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  intro φ
  have heq : (fun μ : ProbabilityMeasure UnitAddCircle ↦
      ∫ x, φ x ∂(normalizedTransferDual hT f μ)) =
      fun μ : ProbabilityMeasure UnitAddCircle ↦
        (∫ x, transferOp hT f φ x ∂(μ : Measure UnitAddCircle)) /
          (∫ x, transferOp hT f 1 x ∂(μ : Measure UnitAddCircle)) := by
    ext μ
    exact integral_normalizedTransferDual hT f μ φ
  rw [heq]
  refine Continuous.div
    ((transferOp hT f φ).continuous.continuous_integral_probabilityMeasure)
    ((transferOp hT f 1).continuous.continuous_integral_probabilityMeasure)
    fun μ ↦ (transferDualLin_one_pos hT f μ).ne'

end Papers.arxiv_2111_12882

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.VinogradovMeanValue
public import Papers.arxiv_2107_14536.Kernels
public import Papers.arxiv_2107_14536.LinearFormCount

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Arkhipov–Zhitkov–Poulias Mean-Value Reduction

Reduction of the $2t$-th moment of the dyadic fractional-power exponential sum
$g(\alpha; P) = \sum_{P < x \le 2P} e(\alpha x^\theta)$ to the degree-$k$ Vinogradov solution
count $J_{t, k}(1 + \lfloor \sqrt{P} \rfloor)$ for $k = \lfloor 2\theta \rfloor + 1$, formalizing
the short-interval localization and fractional Taylor expansion in Constantinos Poulias,
*Diophantine Inequalities of Fractional Degree*, *Mathematika* (2021), `arXiv:2107.14536v1`,
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.14536».inhomogVinogradovCount`,
  `Papers.«arxiv-2107.14536».inhomogVinogradovCount_def`,
  `Papers.«arxiv-2107.14536».inhomogVinogradovCount_zero`,
  `Papers.«arxiv-2107.14536».inhomogVinogradovCount_le_vinogradovCount`: inhomogeneous Vinogradov
  system count $J_{t, k}(Y; \mathbf{h})$ and its Cauchy–Schwarz upper bound by the homogeneous
  count `MeasureTheory.vinogradovCount t k Y`.
- `Papers.«arxiv-2107.14536».dyadicFracExpSum_meanValue_le_vinogradovCount`: for non-integral
  $\theta > 2$, $k = \lfloor 2\theta \rfloor + 1$, and $t \ge 1$, there exist $C > 0$ and
  $P_0 \ge 1$ depending only on $\theta$ and $t$ such that for all $P \ge P_0$ and $\kappa \ge 1$,
  $\int_{-\kappa}^\kappa \|g(\alpha; P)\|^{2t}\,d\alpha \le
  C \kappa P^{t + k(k+1)/4 - \theta} J_{t, k}(1 + \lfloor \sqrt{P} \rfloor)$.

## Source correspondence

- `main.tex` (`\label{eq2.3.6}`–`\label{eq2.3.18}`,
  `\label{eq.2.3.19}`, `\label{eq2.3.20}`–`\label{eq2.3.30}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set
open scoped BigOperators

/-! ### Part 1: Inhomogeneous-to-homogeneous Vinogradov Cauchy–Schwarz inequality -/

/-- Inhomogeneous Vinogradov solution count $J_{t, k}(Y; \mathbf{h})$: the number of pairs
$(x, y) \in (\mathrm{Fin}\,t \to \mathrm{Fin}\,Y)^2$ satisfying
$\sum_{i=1}^t ((x_i + 1)^j - (y_i + 1)^j) = h_j$ for every $1 \le j \le k$. -/
def inhomogVinogradovCount (t k Y : ℕ) (h : Fin k → ℤ) : ℕ :=
  (Finset.univ.filter fun p : (Fin t → Fin Y) × (Fin t → Fin Y) ↦
    ∀ j : Fin k,
      (∑ i : Fin t, (((p.1 i : ℕ) + 1 : ℤ) ^ ((j : ℕ) + 1) -
        ((p.2 i : ℕ) + 1 : ℤ) ^ ((j : ℕ) + 1))) = h j).card

/-- Definitional unfolding of `inhomogVinogradovCount`. -/
theorem inhomogVinogradovCount_def (t k Y : ℕ) (h : Fin k → ℤ) :
    inhomogVinogradovCount t k Y h =
      (Finset.univ.filter fun p : (Fin t → Fin Y) × (Fin t → Fin Y) ↦
        ∀ j : Fin k,
          (∑ i : Fin t, (((p.1 i : ℕ) + 1 : ℤ) ^ ((j : ℕ) + 1) -
            ((p.2 i : ℕ) + 1 : ℤ) ^ ((j : ℕ) + 1))) = h j).card := by rfl

@[simp, grind =]
theorem inhomogVinogradovCount_zero (t k Y : ℕ) :
    inhomogVinogradovCount t k Y 0 = MeasureTheory.vinogradovCount t k Y := by
  rw [inhomogVinogradovCount_def, MeasureTheory.vinogradovCount_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply,
    Finset.sum_sub_distrib, sub_eq_zero]
  refine forall_congr' fun j ↦ ?_
  norm_cast

private def vinogradovPowVec {t k Y : ℕ} (x : Fin t → Fin Y) : Fin k → ℤ :=
  fun j ↦ ∑ i : Fin t, (((x i : ℕ) + 1 : ℤ) ^ ((j : ℕ) + 1))

private lemma inhomogVinogradovCount_eq_fiber_sum (t k Y : ℕ) (h : Fin k → ℤ) :
    let F : (Fin k → ℤ) → ℕ := fun u ↦
      (Finset.univ.filter fun x : Fin t → Fin Y ↦ vinogradovPowVec x = u).card
    inhomogVinogradovCount t k Y h =
      ∑ u ∈ Finset.univ.image (@vinogradovPowVec t k Y), F u * F (u - h) := by
  classical
  intro F
  have hpred : (Finset.univ.filter fun p : (Fin t → Fin Y) × (Fin t → Fin Y) ↦
      ∀ j : Fin k,
        (∑ i : Fin t, (((p.1 i : ℕ) + 1 : ℤ) ^ ((j : ℕ) + 1) -
          ((p.2 i : ℕ) + 1 : ℤ) ^ ((j : ℕ) + 1))) = h j) =
      Finset.univ.filter fun p : (Fin t → Fin Y) × (Fin t → Fin Y) ↦
        vinogradovPowVec p.2 = vinogradovPowVec p.1 - h := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vinogradovPowVec,
      Finset.sum_sub_distrib, funext_iff, Pi.sub_apply]
    exact forall_congr' fun j ↦ ⟨fun hj ↦ by omega, fun hj ↦ by omega⟩
  rw [inhomogVinogradovCount_def, hpred]
  have hprod : (Finset.univ : Finset ((Fin t → Fin Y) × (Fin t → Fin Y))) =
      Finset.univ ×ˢ Finset.univ := by ext p; simp
  rw [hprod, Finset.card_filter, Finset.sum_product]
  have hinner : ∀ x : Fin t → Fin Y,
      (∑ y : Fin t → Fin Y, if vinogradovPowVec y = vinogradovPowVec x - h then 1 else 0) =
        F (vinogradovPowVec x - h) := fun x ↦ by
    dsimp [F]; rw [Finset.card_filter]
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (g := @vinogradovPowVec t k Y)
    (fun x _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hcongr : (∑ x ∈ Finset.univ.filter (fun x : Fin t → Fin Y ↦ vinogradovPowVec x = u),
      F (vinogradovPowVec x - h)) =
      ∑ _x ∈ Finset.univ.filter (fun x : Fin t → Fin Y ↦ vinogradovPowVec x = u), F (u - h) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul]

/-- Every inhomogeneous Vinogradov solution count $J_{t, k}(Y; \mathbf{h})$ is bounded above by
the homogeneous Vinogradov count $J_{t, k}(Y)$. -/
theorem inhomogVinogradovCount_le_vinogradovCount (t k Y : ℕ) (h : Fin k → ℤ) :
    inhomogVinogradovCount t k Y h ≤ MeasureTheory.vinogradovCount t k Y := by
  classical
  let F : (Fin k → ℤ) → ℕ := fun u ↦
    (Finset.univ.filter fun x : Fin t → Fin Y ↦ vinogradovPowVec x = u).card
  let U : Finset (Fin k → ℤ) := Finset.univ.image (@vinogradovPowVec t k Y)
  have hF_zero : ∀ u ∉ U, F u = 0 := fun u hu ↦ by
    dsimp [F]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hxu
    exact hu (hxu ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hshift_le : (∑ u ∈ U, (F (u - h) : ℝ) ^ 2) ≤ ∑ u ∈ U, (F u : ℝ) ^ 2 := by
    have hinj : Set.InjOn (fun u : Fin k → ℤ ↦ u - h) (U : Set (Fin k → ℤ)) :=
      fun u₁ _ u₂ _ heq ↦ sub_left_inj.mp heq
    rw [← Finset.sum_image (f := fun v ↦ (F v : ℝ) ^ 2) hinj]
    let V : Finset (Fin k → ℤ) := U ∪ U.image (fun u ↦ u - h)
    have hleV : (∑ v ∈ U.image (fun u ↦ u - h), (F v : ℝ) ^ 2) ≤ ∑ v ∈ V, (F v : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun _ _ _ ↦ sq_nonneg _)
    have heqV : (∑ v ∈ V, (F v : ℝ) ^ 2) = ∑ u ∈ U, (F u : ℝ) ^ 2 :=
      (Finset.sum_subset Finset.subset_union_left fun v _ hvU ↦ by simp [hF_zero v hvU]).symm
    exact hleV.trans_eq heqV
  have hcs : ((inhomogVinogradovCount t k Y h : ℝ)) ^ 2 ≤
      ((MeasureTheory.vinogradovCount t k Y : ℝ)) ^ 2 := by
    have heq1 := inhomogVinogradovCount_eq_fiber_sum t k Y h
    have heq0 := inhomogVinogradovCount_eq_fiber_sum t k Y 0
    rw [← inhomogVinogradovCount_zero t k Y, heq1, heq0]
    simp only [sub_zero, Nat.cast_sum, Nat.cast_mul]
    calc (∑ u ∈ U, (F u : ℝ) * (F (u - h) : ℝ)) ^ 2
        ≤ (∑ u ∈ U, (F u : ℝ) ^ 2) * (∑ u ∈ U, (F (u - h) : ℝ) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq U (fun u ↦ (F u : ℝ)) (fun u ↦ (F (u - h) : ℝ))
      _ ≤ (∑ u ∈ U, (F u : ℝ) ^ 2) * (∑ u ∈ U, (F u : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hshift_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (∑ u ∈ U, (F u : ℝ) * (F u : ℝ)) ^ 2 := by
          simp_rw [← sq]
  have hnat : (inhomogVinogradovCount t k Y h) ^ 2 ≤ (MeasureTheory.vinogradovCount t k Y) ^ 2 :=
    by exact_mod_cast hcs
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hnat

/-! ### Part 2: Dyadic and short-interval integer sets -/

private noncomputable def dyadicIntFinset (P : ℝ) : Finset ℤ :=
  (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).map ⟨Nat.cast, Nat.cast_injective⟩

private noncomputable def shortLeft (P : ℝ) (m : ℕ) : ℝ :=
  P + (m : ℝ) * Real.sqrt P

private noncomputable def shortIntFinset (P : ℝ) (m : ℕ) : Finset ℤ :=
  (Finset.Ioc ⌊shortLeft P m⌋₊ ⌊shortLeft P (m + 1)⌋₊).map ⟨Nat.cast, Nat.cast_injective⟩

private noncomputable def shortCount (P : ℝ) : ℕ :=
  ⌊Real.sqrt P⌋₊ + 1

private noncomputable def shortCoverIntFinset (P : ℝ) : Finset ℤ :=
  (Finset.range (shortCount P)).biUnion (shortIntFinset P)

private lemma mem_map_natCast_Ioc_iff {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) {z : ℤ} :
    z ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).map ⟨Nat.cast, Nat.cast_injective⟩ ↔
      A < (z : ℝ) ∧ (z : ℝ) ≤ B := by
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_Ioc]
  constructor
  · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
    rw [Int.cast_natCast]
    exact ⟨(Nat.floor_lt hA).mp hn1, (Nat.le_floor_iff (hA.trans hAB)).mp hn2⟩
  · rintro ⟨hz1, hz2⟩
    have hz_pos : (0 : ℝ) < (z : ℝ) := hA.trans_lt hz1
    have hz_nn : 0 ≤ z := by exact_mod_cast hz_pos.le
    refine ⟨z.toNat, ?_, Int.toNat_of_nonneg hz_nn⟩
    have hcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz_nn]
    rw [Nat.floor_lt hA, Nat.le_floor_iff (hA.trans hAB), hcast]
    exact ⟨hz1, hz2⟩

private lemma mem_dyadicIntFinset_iff {P : ℝ} (hP : 0 ≤ P) {z : ℤ} :
    z ∈ dyadicIntFinset P ↔ P < (z : ℝ) ∧ (z : ℝ) ≤ 2 * P :=
  mem_map_natCast_Ioc_iff hP (by linarith)

private lemma shortLeft_succ (P : ℝ) (m : ℕ) :
    shortLeft P (m + 1) = shortLeft P m + Real.sqrt P := by
  dsimp [shortLeft]; push_cast; ring

private lemma shortLeft_nonneg {P : ℝ} (hP : 0 ≤ P) (m : ℕ) : 0 ≤ shortLeft P m := by
  dsimp [shortLeft]; positivity

private lemma shortLeft_mono {P : ℝ} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    shortLeft P m₁ ≤ shortLeft P m₂ := by
  dsimp [shortLeft]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Real.sqrt_nonneg P)) P

private lemma mem_shortIntFinset_iff {P : ℝ} (hP : 0 ≤ P) {m : ℕ} {z : ℤ} :
    z ∈ shortIntFinset P m ↔ shortLeft P m < (z : ℝ) ∧ (z : ℝ) ≤ shortLeft P (m + 1) :=
  mem_map_natCast_Ioc_iff (shortLeft_nonneg hP m) (shortLeft_mono (Nat.le_succ m))

private lemma setFracExpSum_dyadicIntFinset (θ P α : ℝ) :
    setFracExpSum θ (dyadicIntFinset P) α = dyadicFracExpSum θ P α := by
  rw [setFracExpSum_def, dyadicFracExpSum_def, dyadicIntFinset, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Int.cast_natCast]

private lemma pairwiseDisjoint_shortIntFinset {P : ℝ} (hP : 0 ≤ P) :
    Set.PairwiseDisjoint (↑(Finset.range (shortCount P)) : Set ℕ) (shortIntFinset P) := by
  intro m₁ _ m₂ _ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rw [mem_shortIntFinset_iff hP] at hz1 hz2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := shortLeft_mono (P := P) (Nat.succ_le_of_lt hlt)
    linarith
  · have hle := shortLeft_mono (P := P) (Nat.succ_le_of_lt hgt)
    linarith

private lemma dyadicIntFinset_subset_shortCoverIntFinset {P : ℝ} (hP : 0 < P) :
    dyadicIntFinset P ⊆ shortCoverIntFinset P := by
  intro z hz
  rw [mem_dyadicIntFinset_iff hP.le] at hz
  rw [shortCoverIntFinset, Finset.mem_biUnion]
  have hsq_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  let u : ℝ := ((z : ℝ) - P) / Real.sqrt P
  have hu_pos : 0 < u := div_pos (by linarith) hsq_pos
  have hu_le : u ≤ (shortCount P : ℝ) := by
    rw [div_le_iff₀ hsq_pos]
    have hlt : Real.sqrt P < (shortCount P : ℝ) := by
      dsimp [shortCount]; push_cast; exact Nat.lt_floor_add_one _
    have hmul : P < (shortCount P : ℝ) * Real.sqrt P := by
      calc P = Real.sqrt P * Real.sqrt P := (Real.mul_self_sqrt hP.le).symm
        _ < (shortCount P : ℝ) * Real.sqrt P := mul_lt_mul_of_pos_right hlt hsq_pos
    linarith
  have hc_pos : 1 ≤ ⌈u⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hu_pos).ne'
  have hc_le : ⌈u⌉₊ ≤ shortCount P := Nat.ceil_le.mpr hu_le
  refine ⟨⌈u⌉₊ - 1, Finset.mem_range.mpr (by omega), (mem_shortIntFinset_iff hP.le).mpr ?_⟩
  have hm_lt : ((⌈u⌉₊ - 1 : ℕ) : ℝ) < u := Nat.lt_ceil.mp (by omega)
  have hu_le_c : u ≤ ((⌈u⌉₊ - 1 + 1 : ℕ) : ℝ) := by
    rw [Nat.sub_add_cancel hc_pos]; exact Nat.le_ceil u
  rw [lt_div_iff₀ hsq_pos] at hm_lt
  rw [div_le_iff₀ hsq_pos] at hu_le_c
  dsimp [shortLeft]
  exact ⟨by linarith, by linarith⟩

private lemma setFracExpSum_shortCoverIntFinset {θ P : ℝ} (hP : 0 ≤ P) (α : ℝ) :
    setFracExpSum θ (shortCoverIntFinset P) α =
      ∑ m ∈ Finset.range (shortCount P), setFracExpSum θ (shortIntFinset P m) α := by
  simp only [setFracExpSum_def, shortCoverIntFinset]
  exact Finset.sum_biUnion (pairwiseDisjoint_shortIntFinset hP)

private lemma fracDiffCount_mono {t : ℕ} {θ : ℝ} {I₁ I₁' I₂ I₂' : Finset ℤ} {δ δ' : ℝ}
    (h₁ : I₁ ⊆ I₁') (h₂ : I₂ ⊆ I₂') (hδ : δ ≤ δ') :
    fracDiffCount t θ I₁ I₂ δ ≤ fracDiffCount t θ I₁' I₂' δ' := by
  rw [fracDiffCount_def, fracDiffCount_def]
  refine Finset.card_le_card fun q hq ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hq ⊢
  exact ⟨⟨⟨h₁ hq.1.1.1, h₁ hq.1.1.2⟩, ⟨fun i ↦ h₂ (hq.1.2.1 i), fun i ↦ h₂ (hq.1.2.2 i)⟩⟩,
    hq.2.trans_le hδ⟩

private lemma integral_dyadicFracExpSum_le_fracDiffCount {θ P κ : ℝ} {t : ℕ}
    (ht : 1 ≤ t) (hκ : 1 ≤ κ) :
    ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t) ≤
      (Real.pi ^ 2 / 2) * κ *
        (fracDiffCount t θ (dyadicIntFinset P) (dyadicIntFinset P) (1 / 2) : ℝ) := by
  set I := dyadicIntFinset P
  set δ : ℝ := 1 / (2 * κ)
  have hκ_pos : 0 < κ := by linarith
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hΔ : 1 / (2 * δ) = κ := by dsimp [δ]; field_simp [hκ_pos.ne']
  have hlow := integral_le_fracDiffCount (t := t) θ I I hδ_pos
  rw [hΔ] at hlow
  have hint_eq : (∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t)) =
      ∫ α in Set.Icc (-κ) κ,
        ‖(setFracExpSum θ I α) ^ 2 * (setFracExpSum θ I α) ^ (2 * (t - 1))‖ := by
    refine setIntegral_congr_fun measurableSet_Icc fun α _ ↦ ?_
    rw [setFracExpSum_dyadicIntFinset, ← pow_add, show 2 + 2 * (t - 1) = 2 * t by omega,
      norm_pow]
  have hmono : fracDiffCount t θ I I δ ≤ fracDiffCount t θ I I (1 / 2) := by
    refine fracDiffCount_mono Finset.Subset.rfl Finset.Subset.rfl ?_
    dsimp [δ]
    exact div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
  have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hcoef : (Real.pi ^ 2 / 2) * κ * ((4 / Real.pi ^ 2) * δ) = 1 := by
    dsimp [δ]; field_simp [hpi_pos.ne', hκ_pos.ne']; ring
  rw [hint_eq]
  calc (∫ α in Set.Icc (-κ) κ,
          ‖(setFracExpSum θ I α) ^ 2 * (setFracExpSum θ I α) ^ (2 * (t - 1))‖)
      = ((Real.pi ^ 2 / 2) * κ) *
          ((4 / Real.pi ^ 2) * δ *
            ∫ α in Set.Icc (-κ) κ,
              ‖(setFracExpSum θ I α) ^ 2 * (setFracExpSum θ I α) ^ (2 * (t - 1))‖) := by
          linear_combination -hcoef *
            (∫ α in Set.Icc (-κ) κ,
              ‖(setFracExpSum θ I α) ^ 2 * (setFracExpSum θ I α) ^ (2 * (t - 1))‖)
    _ ≤ (Real.pi ^ 2 / 2) * κ * (fracDiffCount t θ I I δ : ℝ) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
    _ ≤ (Real.pi ^ 2 / 2) * κ * (fracDiffCount t θ I I (1 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hmono) (by positivity)

/-! ### Part 3: Mean-value theorem bounds and short-interval localization -/

private lemma rpow_sub_rpow_bounds_of_le {θ P B x y : ℝ} (hθ : 1 < θ) (hP : 0 ≤ P)
    (hyP : P ≤ y) (hyx : y ≤ x) (hxB : x ≤ B) :
    θ * P ^ (θ - 1) * |x - y| ≤ |x ^ θ - y ^ θ| ∧
      |x ^ θ - y ^ θ| ≤ θ * B ^ (θ - 1) * |x - y| := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun u : ℝ ↦ u ^ θ) (Set.Icc y x) :=
      (Real.continuous_rpow_const (by linarith)).continuousOn
    have hderiv : ∀ u ∈ Set.Ioo y x,
        HasDerivAt (fun u : ℝ ↦ u ^ θ) (θ * u ^ (θ - 1)) u :=
      fun u _ ↦ Real.hasDerivAt_rpow_const (Or.inr (by linarith))
    obtain ⟨c, ⟨hcy, hcx⟩, hc_eq⟩ :=
      exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ θ) (fun u : ℝ ↦ θ * u ^ (θ - 1))
        hlt hcont hderiv
    have hsub_pos : 0 < x - y := sub_pos.mpr hlt
    have hdiff : x ^ θ - y ^ θ = θ * c ^ (θ - 1) * (x - y) := by
      rw [eq_div_iff hsub_pos.ne'] at hc_eq; exact hc_eq.symm
    have hc_nn : 0 ≤ c := (hP.trans hyP).trans hcy.le
    have hlo : P ^ (θ - 1) ≤ c ^ (θ - 1) :=
      Real.rpow_le_rpow hP (hyP.trans hcy.le) (by linarith)
    have hhi : c ^ (θ - 1) ≤ B ^ (θ - 1) :=
      Real.rpow_le_rpow hc_nn (hcx.le.trans hxB) (by linarith)
    have hval_nn : 0 ≤ x ^ θ - y ^ θ := by rw [hdiff]; positivity
    rw [abs_of_pos hsub_pos, abs_of_nonneg hval_nn, hdiff]
    exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo (by linarith)) hsub_pos.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi (by linarith)) hsub_pos.le⟩

private lemma rpow_sub_rpow_bounds {θ P B x y : ℝ} (hθ : 1 < θ) (hP : 0 ≤ P)
    (hxP : P ≤ x) (hyP : P ≤ y) (hxB : x ≤ B) (hyB : y ≤ B) :
    θ * P ^ (θ - 1) * |x - y| ≤ |x ^ θ - y ^ θ| ∧
      |x ^ θ - y ^ θ| ≤ θ * B ^ (θ - 1) * |x - y| := by
  rcases le_total y x with hyx | hxy
  · exact rpow_sub_rpow_bounds_of_le hθ hP hyP hyx hxB
  · rw [abs_sub_comm x y, abs_sub_comm (x ^ θ) (y ^ θ)]
    exact rpow_sub_rpow_bounds_of_le hθ hP hxP hxy hyB

private lemma fracDiffCount_one_le {θ P : ℝ} (hθ : 2 < θ) (hP : 1 ≤ P) :
    (fracDiffCount 1 θ (dyadicIntFinset P) (dyadicIntFinset P) (1 / 2) : ℝ) ≤ 2 * P := by
  classical
  set I := dyadicIntFinset P
  let Q := ((I ×ˢ I) ×ˢ
    ((Fintype.piFinset fun _ : Fin (1 - 1) ↦ I) ×ˢ
      (Fintype.piFinset fun _ : Fin (1 - 1) ↦ I))).filter
    fun q ↦
      |(q.1.1 : ℝ) ^ θ - (q.1.2 : ℝ) ^ θ +
          ∑ i : Fin (1 - 1), ((q.2.1 i : ℝ) ^ θ - (q.2.2 i : ℝ) ^ θ)| < 1 / 2
  have hdiag : ∀ q ∈ Q, q.1.1 = q.1.2 := by
    intro q hq
    simp only [Q, Finset.mem_filter, Finset.mem_product] at hq
    have hx := (mem_dyadicIntFinset_iff (by linarith)).mp hq.1.1.1
    have hy := (mem_dyadicIntFinset_iff (by linarith)).mp hq.1.1.2
    have hsum0 : (∑ i : Fin (1 - 1), ((q.2.1 i : ℝ) ^ θ - (q.2.2 i : ℝ) ^ θ)) = 0 := by simp
    rw [hsum0, add_zero] at hq
    have hlo := (rpow_sub_rpow_bounds (θ := θ) (P := P) (B := 2 * P)
      (by linarith) (by linarith) hx.1.le hy.1.le hx.2 hy.2).1
    have hPpow : 1 ≤ P ^ (θ - 1) := Real.one_le_rpow hP (by linarith)
    have hmul :
        2 * |(q.1.1 : ℝ) - (q.1.2 : ℝ)| ≤ θ * P ^ (θ - 1) * |(q.1.1 : ℝ) - (q.1.2 : ℝ)| :=
      mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
    have habs_lt : |((q.1.1 - q.1.2 : ℤ) : ℝ)| < 1 := by push_cast; linarith [hq.2]
    have hint_lt : -1 < q.1.1 - q.1.2 ∧ q.1.1 - q.1.2 < 1 :=
      abs_lt.mp (by exact_mod_cast habs_lt)
    omega
  have hinj : Set.InjOn (fun q : (ℤ × ℤ) × ((Fin (1 - 1) → ℤ) × (Fin (1 - 1) → ℤ)) ↦ q.1.1)
      (↑Q : Set _) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hd₁ := hdiag q₁ hq₁
    have hd₂ := hdiag q₂ hq₂
    refine Prod.ext (Prod.ext heq (hd₁.symm.trans (heq.trans hd₂))) ?_
    exact Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i)
  have hmaps : Set.MapsTo (fun q : (ℤ × ℤ) × ((Fin (1 - 1) → ℤ) × (Fin (1 - 1) → ℤ)) ↦ q.1.1)
      (↑Q : Set _) (↑I : Set ℤ) :=
    fun q hq ↦ (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).1
  have hcard : Q.card ≤ I.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hI_card : (I.card : ℝ) ≤ 2 * P := by
    dsimp [I, dyadicIntFinset]
    rw [Finset.card_map, Nat.card_Ioc]
    calc ((⌊2 * P⌋₊ - ⌊P⌋₊ : ℕ) : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
      _ ≤ 2 * P := Nat.floor_le (by positivity)
  rw [fracDiffCount_def]
  exact (by exact_mod_cast hcard : (Q.card : ℝ) ≤ (I.card : ℝ)).trans hI_card

private lemma exists_short_mixed_fracDiffCount_ge {θ P : ℝ} {t : ℕ} (ht : 2 ≤ t) (hP : 1 ≤ P) :
    ∃ m₀ < shortCount P,
      (fracDiffCount t θ (dyadicIntFinset P) (dyadicIntFinset P) (1 / 2) : ℝ) ≤
        (Real.pi ^ 4 / 8) * (4 : ℝ) ^ (t - 1) * P ^ ((t : ℝ) - 1) *
          (fracDiffCount t θ (dyadicIntFinset P) (shortIntFinset P m₀) (1 / 2) : ℝ) := by
  set I := dyadicIntFinset P
  set Itilde := shortCoverIntFinset P
  set L := shortCount P
  have hP_pos : 0 < P := by linarith
  have hmono_cnt : fracDiffCount t θ I I (1 / 2) ≤ fracDiffCount t θ I Itilde (1 / 2) :=
    fracDiffCount_mono Finset.Subset.rfl (dyadicIntFinset_subset_shortCoverIntFinset hP_pos) le_rfl
  have hup := fracDiffCount_le_integral (t := t) θ I Itilde (by norm_num : (0 : ℝ) < 1 / 2)
  have hΔ : (1 : ℝ) / (2 * (1 / 2)) = 1 := by norm_num
  rw [hΔ] at hup
  let F : ℕ → ℝ := fun m ↦
    ∫ α in Set.Icc (-1 : ℝ) 1,
      ‖setFracExpSum θ I α‖ ^ 2 * ‖setFracExpSum θ (shortIntFinset P m) α‖ ^ (2 * (t - 1))
  have hF_cont : ∀ m, Continuous (fun α : ℝ ↦
      ‖setFracExpSum θ I α‖ ^ 2 * ‖setFracExpSum θ (shortIntFinset P m) α‖ ^ (2 * (t - 1))) :=
    fun m ↦ by simp only [setFracExpSum_def]; fun_prop
  have hpoint : ∀ α : ℝ,
      ‖(setFracExpSum θ I α) ^ 2 * (setFracExpSum θ Itilde α) ^ (2 * (t - 1))‖ ≤
        (L : ℝ) ^ (2 * t - 3) * ∑ m ∈ Finset.range L,
          ‖setFracExpSum θ I α‖ ^ 2 *
            ‖setFracExpSum θ (shortIntFinset P m) α‖ ^ (2 * (t - 1)) := fun α ↦ by
    rw [norm_mul, norm_pow, norm_pow, setFracExpSum_shortCoverIntFinset hP_pos.le α]
    have htri : ‖∑ m ∈ Finset.range L, setFracExpSum θ (shortIntFinset P m) α‖ ≤
        ∑ m ∈ Finset.range L, ‖setFracExpSum θ (shortIntFinset P m) α‖ :=
      norm_sum_le _ _
    have hexp : 2 * (t - 1) = (2 * t - 3) + 1 := by omega
    have hhold :
        (∑ m ∈ Finset.range L, ‖setFracExpSum θ (shortIntFinset P m) α‖) ^ (2 * (t - 1)) ≤
          (L : ℝ) ^ (2 * t - 3) *
            ∑ m ∈ Finset.range L, ‖setFracExpSum θ (shortIntFinset P m) α‖ ^ (2 * (t - 1)) := by
      rw [hexp]
      simpa [L] using pow_sum_le_card_mul_sum_pow
        (s := Finset.range L) (f := fun m ↦ ‖setFracExpSum θ (shortIntFinset P m) α‖)
        (fun _ _ ↦ norm_nonneg _) (2 * t - 3)
    calc ‖setFracExpSum θ I α‖ ^ 2 *
            ‖∑ m ∈ Finset.range L, setFracExpSum θ (shortIntFinset P m) α‖ ^ (2 * (t - 1))
        ≤ ‖setFracExpSum θ I α‖ ^ 2 *
            ((L : ℝ) ^ (2 * t - 3) *
              ∑ m ∈ Finset.range L, ‖setFracExpSum θ (shortIntFinset P m) α‖ ^ (2 * (t - 1))) :=
          mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (norm_nonneg _) htri _).trans hhold) (sq_nonneg _)
      _ = (L : ℝ) ^ (2 * t - 3) * ∑ m ∈ Finset.range L,
            ‖setFracExpSum θ I α‖ ^ 2 *
              ‖setFracExpSum θ (shortIntFinset P m) α‖ ^ (2 * (t - 1)) := by
          rw [← mul_assoc, mul_comm (‖setFracExpSum θ I α‖ ^ 2), mul_assoc, Finset.mul_sum]
  have hint_le : (∫ α in Set.Icc (-1 : ℝ) 1,
        ‖(setFracExpSum θ I α) ^ 2 * (setFracExpSum θ Itilde α) ^ (2 * (t - 1))‖) ≤
      (L : ℝ) ^ (2 * t - 3) * ∑ m ∈ Finset.range L, F m := by
    have h1 : Continuous (fun α : ℝ ↦
        ‖(setFracExpSum θ I α) ^ 2 * (setFracExpSum θ Itilde α) ^ (2 * (t - 1))‖) := by
      simp only [setFracExpSum_def]; fun_prop
    have h2 : Continuous (fun α : ℝ ↦
        (L : ℝ) ^ (2 * t - 3) * ∑ m ∈ Finset.range L,
          ‖setFracExpSum θ I α‖ ^ 2 *
            ‖setFracExpSum θ (shortIntFinset P m) α‖ ^ (2 * (t - 1))) := by
      simp only [setFracExpSum_def]; fun_prop
    refine (setIntegral_mono_on h1.integrableOn_Icc h2.integrableOn_Icc measurableSet_Icc
      fun α _ ↦ hpoint α).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ (hF_cont m).integrableOn_Icc]
  have hne : (Finset.range L).Nonempty :=
    ⟨0, Finset.mem_range.mpr (by dsimp [L, shortCount]; omega)⟩
  obtain ⟨m₀, hm₀_mem, hm₀_max⟩ := Finset.exists_max_image (Finset.range L) F hne
  have hsum_le : ∑ m ∈ Finset.range L, F m ≤ (L : ℝ) * F m₀ := by
    calc ∑ m ∈ Finset.range L, F m ≤ ∑ _m ∈ Finset.range L, F m₀ := Finset.sum_le_sum hm₀_max
      _ = (L : ℝ) * F m₀ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hFm₀_nn : 0 ≤ F m₀ :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity
  have hL_le : (L : ℝ) ≤ 2 * Real.sqrt P := by
    have hsq1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP
    have hfl : (⌊Real.sqrt P⌋₊ : ℝ) ≤ Real.sqrt P := Nat.floor_le (by positivity)
    dsimp [L, shortCount]; push_cast; linarith
  have hL_pow : (L : ℝ) ^ (2 * (t - 1)) ≤ (4 : ℝ) ^ (t - 1) * P ^ ((t : ℝ) - 1) := by
    calc (L : ℝ) ^ (2 * (t - 1))
        ≤ (2 * Real.sqrt P) ^ (2 * (t - 1)) :=
          pow_le_pow_left₀ (by positivity) hL_le _
      _ = ((2 * Real.sqrt P) ^ 2) ^ (t - 1) := pow_mul _ 2 (t - 1)
      _ = (4 * P) ^ (t - 1) := by rw [mul_pow, Real.sq_sqrt hP_pos.le]; norm_num
      _ = (4 : ℝ) ^ (t - 1) * P ^ ((t : ℝ) - 1) := by
          rw [mul_pow, ← Real.rpow_natCast P (t - 1), Nat.cast_sub (by omega : 1 ≤ t),
            Nat.cast_one]
  have hlow := integral_le_fracDiffCount (t := t) θ I (shortIntFinset P m₀)
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [hΔ] at hlow
  have hF_eq : F m₀ = ∫ α in Set.Icc (-1 : ℝ) 1,
      ‖(setFracExpSum θ I α) ^ 2 *
        (setFracExpSum θ (shortIntFinset P m₀) α) ^ (2 * (t - 1))‖ := by
    refine setIntegral_congr_fun measurableSet_Icc fun α _ ↦ ?_
    rw [norm_mul, norm_pow, norm_pow]
  rw [← hF_eq, show (4 / Real.pi ^ 2) * (1 / 2 : ℝ) = 2 / Real.pi ^ 2 by ring] at hlow
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hF_bound : F m₀ ≤ (Real.pi ^ 2 / 2) *
      (fracDiffCount t θ I (shortIntFinset P m₀) (1 / 2) : ℝ) := by
    calc F m₀ = (Real.pi ^ 2 / 2) * ((2 / Real.pi ^ 2) * F m₀) := by
            field_simp [hpi2.ne']
      _ ≤ (Real.pi ^ 2 / 2) * (fracDiffCount t θ I (shortIntFinset P m₀) (1 / 2) : ℝ) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
  refine ⟨m₀, Finset.mem_range.mp hm₀_mem, ?_⟩
  have hL_comb : (L : ℝ) ^ (2 * t - 3) * ((L : ℝ) * F m₀) =
      (L : ℝ) ^ (2 * (t - 1)) * F m₀ := by
    rw [← mul_assoc, ← pow_succ, show 2 * t - 3 + 1 = 2 * (t - 1) by omega]
  rw [show (Real.pi ^ 2 / 2) * (1 / 2 : ℝ) = Real.pi ^ 2 / 4 by ring] at hup
  have hc_nn : 0 ≤ Real.pi ^ 2 / 4 := by positivity
  calc (fracDiffCount t θ I I (1 / 2) : ℝ)
      ≤ (fracDiffCount t θ I Itilde (1 / 2) : ℝ) := by exact_mod_cast hmono_cnt
    _ ≤ (Real.pi ^ 2 / 4) * ((L : ℝ) ^ (2 * t - 3) * ∑ m ∈ Finset.range L, F m) :=
          hup.trans (mul_le_mul_of_nonneg_left hint_le hc_nn)
    _ ≤ (Real.pi ^ 2 / 4) * ((L : ℝ) ^ (2 * t - 3) * ((L : ℝ) * F m₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity))
            (by positivity)
    _ = (Real.pi ^ 2 / 4) * (L : ℝ) ^ (2 * (t - 1)) * F m₀ := by rw [hL_comb]; ring
    _ ≤ (Real.pi ^ 2 / 4) * ((4 : ℝ) ^ (t - 1) * P ^ ((t : ℝ) - 1)) *
          ((Real.pi ^ 2 / 2) * (fracDiffCount t θ I (shortIntFinset P m₀) (1 / 2) : ℝ)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hL_pow (by positivity))
            hF_bound hFm₀_nn (by positivity)
    _ = (Real.pi ^ 4 / 8) * (4 : ℝ) ^ (t - 1) * P ^ ((t : ℝ) - 1) *
          (fracDiffCount t θ I (shortIntFinset P m₀) (1 / 2) : ℝ) := by ring

private lemma mul_mul_pow_le_add_pow_three {a b c : ℝ} {t : ℕ} (ht : 2 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ^ (2 * (t - 1)) ≤ a ^ (2 * t) + b ^ (2 * t) + c ^ (2 * t) := by
  let w₁ : ℝ := 1 / (2 * (t : ℝ))
  let w₂ : ℝ := 1 / (2 * (t : ℝ))
  let w₃ : ℝ := ((2 * (t - 1) : ℕ) : ℝ) / (2 * (t : ℝ))
  have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < 2 * (t : ℝ) := by positivity
  have hw_sum : w₁ + w₂ + w₃ = 1 := by
    dsimp [w₁, w₂, w₃]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    field_simp [ht_pos.ne']; ring
  have hgm := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := w₁) (w₂ := w₂) (w₃ := w₃)
    (p₁ := a ^ (2 * t)) (p₂ := b ^ (2 * t)) (p₃ := c ^ (2 * t))
    (by positivity) (by positivity) (by positivity)
    (pow_nonneg ha _) (pow_nonneg hb _) (pow_nonneg hc _) hw_sum
  have hp1 : (a ^ (2 * t)) ^ w₁ = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; dsimp [w₁]
    push_cast; rw [mul_one_div_cancel ht_pos.ne', Real.rpow_one]
  have hp2 : (b ^ (2 * t)) ^ w₂ = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; dsimp [w₂]
    push_cast; rw [mul_one_div_cancel ht_pos.ne', Real.rpow_one]
  have hp3 : (c ^ (2 * t)) ^ w₃ = c ^ (2 * (t - 1)) := by
    rw [← Real.rpow_natCast c (2 * t), ← Real.rpow_mul hc]; dsimp [w₃]
    have hmul : ((2 * t : ℕ) : ℝ) * (((2 * (t - 1) : ℕ) : ℝ) / (2 * (t : ℝ))) =
        ((2 * (t - 1) : ℕ) : ℝ) := by
      have : ((2 * t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; ring
      rw [this, mul_div_cancel₀ _ ht_pos.ne']
    rw [hmul, Real.rpow_natCast]
  rw [hp1, hp2, hp3] at hgm
  have hw1_le : w₁ ≤ 1 := by dsimp [w₁]; rw [div_le_one ht_pos]; linarith
  have hw2_le : w₂ ≤ 1 := hw1_le
  have hw3_le : w₃ ≤ 1 := by linarith [show 0 ≤ w₁ by positivity, show 0 ≤ w₂ by positivity]
  exact hgm.trans (add_le_add (add_le_add
    (mul_le_of_le_one_left (pow_nonneg ha _) hw1_le)
    (mul_le_of_le_one_left (pow_nonneg hb _) hw2_le))
    (mul_le_of_le_one_left (pow_nonneg hc _) hw3_le))

private lemma exists_short_diag_fracDiffCount_ge {θ P : ℝ} {t m₀ : ℕ}
    (hθ : 2 < θ) (ht : 2 ≤ t) (hP : 1 ≤ P) (hm₀ : m₀ < shortCount P) :
    let C₁ : ℝ := 1 + ((t - 1 : ℕ) : ℝ) * (3 : ℝ) ^ (θ - 1)
    let M₁ : ℕ := ⌈C₁⌉₊ + 1
    ∃ m < shortCount P,
      (fracDiffCount t θ (dyadicIntFinset P) (shortIntFinset P m₀) (1 / 2) : ℝ) ≤
        (3 * Real.pi ^ 4 / 4) * (2 * (M₁ : ℝ) + 1) * P ^ ((1 : ℝ) / 2) *
          (fracDiffCount t θ (shortIntFinset P m) (shortIntFinset P m) (1 / 2) : ℝ) := by
  classical
  intro C₁ M₁
  set I := dyadicIntFinset P
  set L := shortCount P
  have hP_pos : 0 < P := by linarith
  have hsq_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
  let Ppairs : Finset (ℕ × ℕ) :=
    ((Finset.range L) ×ˢ (Finset.range L)).filter fun p ↦ |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (M₁ : ℤ)
  let S' : Finset (ℤ × ℤ) := Ppairs.biUnion fun p ↦ (shortIntFinset P p.1) ×ˢ (shortIntFinset P p.2)
  have hm₀_top : shortLeft P (m₀ + 1) ≤ 3 * P := by
    have hm_le : ((m₀ + 1 : ℕ) : ℝ) ≤ Real.sqrt P + 1 := by
      have h2 : (⌊Real.sqrt P⌋₊ : ℝ) ≤ Real.sqrt P := Nat.floor_le hsq_pos.le
      have h3 : ((m₀ + 1 : ℕ) : ℝ) ≤ ((⌊Real.sqrt P⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hm₀
      push_cast at h3 ⊢; linarith
    have hsq_le : Real.sqrt P ≤ P := by
      simpa [Real.mul_self_sqrt hP_pos.le] using
        le_mul_of_one_le_right hsq_pos.le (Real.one_le_sqrt.mpr hP)
    calc shortLeft P (m₀ + 1) ≤ P + (Real.sqrt P + 1) * Real.sqrt P :=
          add_le_add_right (mul_le_mul_of_nonneg_right hm_le hsq_pos.le) P
      _ = 2 * P + Real.sqrt P := by rw [add_mul, one_mul, Real.mul_self_sqrt hP_pos.le]; ring
      _ ≤ 3 * P := by linarith
  have hcnt_le : fracDiffCount t θ I (shortIntFinset P m₀) (1 / 2) ≤
      pairFracDiffCount t θ S' (shortIntFinset P m₀) (1 / 2) := by
    rw [fracDiffCount_def, pairFracDiffCount_def]
    refine Finset.card_le_card fun q hq ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hq ⊢
    refine ⟨⟨?_, hq.1.2⟩, hq.2⟩
    have hx₁ := (mem_dyadicIntFinset_iff hP_pos.le).mp hq.1.1.1
    have hy₁ := (mem_dyadicIntFinset_iff hP_pos.le).mp hq.1.1.2
    have hsum_bd : |∑ i : Fin (t - 1), ((q.2.1 i : ℝ) ^ θ - (q.2.2 i : ℝ) ^ θ)| ≤
        ((t - 1 : ℕ) : ℝ) * (θ * (3 * P) ^ (θ - 1) * Real.sqrt P) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      have hu := (mem_shortIntFinset_iff hP_pos.le).mp (hq.1.2.1 i)
      have hv := (mem_shortIntFinset_iff hP_pos.le).mp (hq.1.2.2 i)
      have hP_le_s : P ≤ shortLeft P m₀ := le_add_of_nonneg_right (by positivity)
      have huv_diff : |(q.2.1 i : ℝ) - (q.2.2 i : ℝ)| ≤ Real.sqrt P := by
        rw [shortLeft_succ] at hu hv; exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact ((rpow_sub_rpow_bounds (θ := θ) (P := P) (B := 3 * P) (by linarith) hP_pos.le
        (hP_le_s.trans hu.1.le) (hP_le_s.trans hv.1.le)
        (hu.2.trans hm₀_top) (hv.2.trans hm₀_top)).2).trans
        (mul_le_mul_of_nonneg_left huv_diff (by positivity))
    have h1_rpow : |(q.1.1 : ℝ) ^ θ - (q.1.2 : ℝ) ^ θ| ≤ θ * C₁ * P ^ (θ - 1) * Real.sqrt P := by
      have hab := abs_sub_abs_le_abs_sub ((q.1.1 : ℝ) ^ θ - (q.1.2 : ℝ) ^ θ)
        (-(∑ i : Fin (t - 1), ((q.2.1 i : ℝ) ^ θ - (q.2.2 i : ℝ) ^ θ)))
      rw [abs_neg, sub_neg_eq_add] at hab
      have h12 : 1 ≤ P ^ (θ - 1) * Real.sqrt P :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hP (by linarith)) (Real.one_le_sqrt.mpr hP)
      rw [Real.mul_rpow (by norm_num) hP_pos.le] at hsum_bd
      dsimp [C₁]; nlinarith [hq.2]
    have hlo1 := (rpow_sub_rpow_bounds (θ := θ) (P := P) (B := 2 * P) (by linarith) hP_pos.le
      hx₁.1.le hy₁.1.le hx₁.2 hy₁.2).1
    have hx1_diff : |(q.1.1 : ℝ) - (q.1.2 : ℝ)| ≤ C₁ * Real.sqrt P :=
      le_of_mul_le_mul_left (a := θ * P ^ (θ - 1)) (by linarith)
        (mul_pos (by linarith) (Real.rpow_pos_of_pos hP_pos _))
    obtain ⟨m₁, hm₁_mem, hm₁_in⟩ := Finset.mem_biUnion.mp
      (dyadicIntFinset_subset_shortCoverIntFinset hP_pos hq.1.1.1)
    obtain ⟨m₂, hm₂_mem, hm₂_in⟩ := Finset.mem_biUnion.mp
      (dyadicIntFinset_subset_shortCoverIntFinset hP_pos hq.1.1.2)
    rw [Finset.mem_biUnion]
    refine ⟨(m₁, m₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁_mem, hm₂_mem⟩, ?_⟩,
      Finset.mem_product.mpr ⟨hm₁_in, hm₂_in⟩⟩
    have hb₁ := (mem_shortIntFinset_iff hP_pos.le).mp hm₁_in
    have hb₂ := (mem_shortIntFinset_iff hP_pos.le).mp hm₂_in
    rw [shortLeft_succ] at hb₁ hb₂
    have hxy := abs_le.mp hx1_diff
    have hleft_diff : |shortLeft P m₁ - shortLeft P m₂| ≤ (C₁ + 1) * Real.sqrt P :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have heq : shortLeft P m₁ - shortLeft P m₂ = ((m₁ : ℝ) - (m₂ : ℝ)) * Real.sqrt P := by
      dsimp [shortLeft]; ring
    rw [heq, abs_mul, abs_of_pos hsq_pos] at hleft_diff
    have hm_le_C : |(m₁ : ℝ) - (m₂ : ℝ)| ≤ (M₁ : ℝ) := by
      have h1 := le_of_mul_le_mul_right hleft_diff hsq_pos
      have h2 := Nat.le_ceil C₁
      dsimp [M₁]; push_cast; linarith
    have hint : |((m₁ : ℤ) - (m₂ : ℤ) : ℝ)| ≤ ((M₁ : ℤ) : ℝ) := by simpa using hm_le_C
    exact_mod_cast hint
  have hdisj_pairs : Set.PairwiseDisjoint (↑Ppairs : Set (ℕ × ℕ))
      (fun p : ℕ × ℕ ↦ (shortIntFinset P p.1) ×ˢ (shortIntFinset P p.2)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [Finset.mem_product] at hz₁ hz₂
    have hm₁ := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
    have hm₂ := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
    have hn₁ := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
    have hn₂ := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
    have heq1 : p₁.1 = p₂.1 := by
      by_contra h1
      exact Finset.disjoint_left.mp
        (pairwiseDisjoint_shortIntFinset hP_pos.le hm₁ hm₂ h1) hz₁.1 hz₂.1
    have heq2 : p₁.2 = p₂.2 := by
      by_contra h2
      exact Finset.disjoint_left.mp
        (pairwiseDisjoint_shortIntFinset hP_pos.le hn₁ hn₂ h2) hz₁.2 hz₂.2
    exact hne (Prod.ext heq1 heq2)
  have hpair_sum : ∀ α : ℝ, ‖pairFracExpSum θ S' α‖ ≤
      ∑ p ∈ Ppairs, ‖setFracExpSum θ (shortIntFinset P p.1) α‖ *
        ‖setFracExpSum θ (shortIntFinset P p.2) α‖ := fun α ↦ by
    have hbi : pairFracExpSum θ S' α =
        ∑ p ∈ Ppairs, pairFracExpSum θ ((shortIntFinset P p.1) ×ˢ (shortIntFinset P p.2)) α := by
      simp only [pairFracExpSum_def, S']; exact Finset.sum_biUnion hdisj_pairs
    rw [hbi]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ le_of_eq ?_)
    rw [pairFracExpSum_def, Finset.sum_product]
    have hprod : (∑ x ∈ shortIntFinset P p.1, ∑ y ∈ shortIntFinset P p.2,
          CircleMethod.stdExp (α * ((x : ℝ) ^ θ - (y : ℝ) ^ θ))) =
        setFracExpSum θ (shortIntFinset P p.1) α *
          star (setFracExpSum θ (shortIntFinset P p.2) α) := by
      rw [setFracExpSum_def, setFracExpSum_def, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]; congr 1; ring
    rw [hprod, norm_mul, norm_star]
  have hup := pairFracDiffCount_le_integral (t := t) θ S' (shortIntFinset P m₀)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hΔ : (1 : ℝ) / (2 * (1 / 2)) = 1 := by norm_num
  rw [hΔ] at hup
  let G : ℕ × ℕ → ℝ := fun p ↦
    ∫ α in Set.Icc (-1 : ℝ) 1,
      ‖setFracExpSum θ (shortIntFinset P p.1) α‖ *
        ‖setFracExpSum θ (shortIntFinset P p.2) α‖ *
          ‖setFracExpSum θ (shortIntFinset P m₀) α‖ ^ (2 * (t - 1))
  have hG_cont : ∀ p : ℕ × ℕ, Continuous (fun α : ℝ ↦
      ‖setFracExpSum θ (shortIntFinset P p.1) α‖ *
        ‖setFracExpSum θ (shortIntFinset P p.2) α‖ *
          ‖setFracExpSum θ (shortIntFinset P m₀) α‖ ^ (2 * (t - 1))) :=
    fun p ↦ by simp only [setFracExpSum_def]; fun_prop
  have hint_S : (∫ α in Set.Icc (-1 : ℝ) 1,
        ‖pairFracExpSum θ S' α *
          (setFracExpSum θ (shortIntFinset P m₀) α) ^ (2 * (t - 1))‖) ≤
      ∑ p ∈ Ppairs, G p := by
    have h1 : Continuous (fun α : ℝ ↦
        ‖pairFracExpSum θ S' α * (setFracExpSum θ (shortIntFinset P m₀) α) ^ (2 * (t - 1))‖) := by
      simp only [pairFracExpSum_def, setFracExpSum_def]; fun_prop
    have h2 : Continuous (fun α : ℝ ↦ ∑ p ∈ Ppairs,
        ‖setFracExpSum θ (shortIntFinset P p.1) α‖ *
          ‖setFracExpSum θ (shortIntFinset P p.2) α‖ *
            ‖setFracExpSum θ (shortIntFinset P m₀) α‖ ^ (2 * (t - 1))) := by
      simp only [setFracExpSum_def]; fun_prop
    refine (setIntegral_mono_on h1.integrableOn_Icc h2.integrableOn_Icc measurableSet_Icc
      fun α _ ↦ ?_).trans_eq
      (integral_finsetSum _ fun p _ ↦ (hG_cont p).integrableOn_Icc)
    rw [norm_mul, norm_pow, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hpair_sum α) (by positivity)
  have hPpairs_ne : Ppairs.Nonempty := ⟨(0, 0), by
    simp only [Ppairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by dsimp [L, shortCount]; omega, by dsimp [L, shortCount]; omega⟩, by simp⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := Finset.exists_max_image Ppairs G hPpairs_ne
  have hPpairs_card : (Ppairs.card : ℝ) ≤ 2 * (2 * (M₁ : ℝ) + 1) * P ^ ((1 : ℝ) / 2) := by
    let box := (Finset.range L) ×ˢ (Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ))
    have hmaps : Set.MapsTo (fun p : ℕ × ℕ ↦ (p.1, (p.1 : ℤ) - (p.2 : ℤ)))
        (↑Ppairs : Set (ℕ × ℕ)) (↑box : Set (ℕ × ℤ)) := fun p hp ↦ by
      simp only [Finset.mem_coe, Ppairs, box, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1.1, abs_le.mp hp.2⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ (p.1, (p.1 : ℤ) - (p.2 : ℤ)))
        (↑Ppairs : Set (ℕ × ℕ)) := fun p₁ _ p₂ _ heq ↦ by
      have h1 := congr_arg Prod.fst heq; have h2 := congr_arg Prod.snd heq
      dsimp at h1 h2; exact Prod.ext h1 (by omega)
    have hcard_nat : Ppairs.card ≤ L * (2 * M₁ + 1) := by
      refine (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq ?_
      dsimp [box]; rw [Finset.card_product, Finset.card_range, Int.card_Icc]
      have harg : (M₁ : ℤ) + 1 - -(M₁ : ℤ) = ((2 * M₁ + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [harg, Int.toNat_natCast]
    have hL_le : (L : ℝ) ≤ 2 * P ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq1 := Real.one_le_sqrt.mpr hP; have hfl := Nat.floor_le hsq_pos.le
      dsimp [L, shortCount]; push_cast; linarith
    calc (Ppairs.card : ℝ) ≤ ((L * (2 * M₁ + 1) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = (L : ℝ) * (2 * (M₁ : ℝ) + 1) := by push_cast; ring
      _ ≤ (2 * P ^ ((1 : ℝ) / 2)) * (2 * (M₁ : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hL_le (by positivity)
      _ = 2 * (2 * (M₁ : ℝ) + 1) * P ^ ((1 : ℝ) / 2) := by ring
  let J : ℕ → ℝ := fun m ↦
    ∫ α in Set.Icc (-1 : ℝ) 1, ‖setFracExpSum θ (shortIntFinset P m) α‖ ^ (2 * t)
  have hJ_cont : ∀ m, Continuous (fun α : ℝ ↦
      ‖setFracExpSum θ (shortIntFinset P m) α‖ ^ (2 * t)) :=
    fun m ↦ by simp only [setFracExpSum_def]; fun_prop
  have hGp₀_le : G p₀ ≤ J p₀.1 + J p₀.2 + J m₀ := by
    have hsum_cont := ((hJ_cont p₀.1).add (hJ_cont p₀.2)).add (hJ_cont m₀)
    refine (setIntegral_mono_on (hG_cont p₀).integrableOn_Icc hsum_cont.integrableOn_Icc
      measurableSet_Icc fun α _ ↦
        mul_mul_pow_le_add_pow_three ht (norm_nonneg _) (norm_nonneg _)
          (norm_nonneg _)).trans_eq ?_
    have h12 := integral_add (μ := volume.restrict (Set.Icc (-1 : ℝ) 1))
      (hJ_cont p₀.1).integrableOn_Icc (hJ_cont p₀.2).integrableOn_Icc
    have h123 := integral_add (μ := volume.restrict (Set.Icc (-1 : ℝ) 1))
      (((hJ_cont p₀.1).add (hJ_cont p₀.2)).integrableOn_Icc) (hJ_cont m₀).integrableOn_Icc
    exact h123.trans (congrArg (· + J m₀) h12)
  let cand : Finset ℕ := {p₀.1, p₀.2, m₀}
  obtain ⟨m, hm_cand, hm_max⟩ := Finset.exists_max_image cand J ⟨m₀, by simp [cand]⟩
  have hm_lt : m < L := by
    have hp₀_rng := (Finset.mem_filter.mp hp₀_mem).1
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₀_rng
    simp only [cand, Finset.mem_insert, Finset.mem_singleton] at hm_cand
    rcases hm_cand with rfl | rfl | rfl
    · exact hp₀_rng.1
    · exact hp₀_rng.2
    · exact hm₀
  have hJ_three : J p₀.1 + J p₀.2 + J m₀ ≤ 3 * J m := by
    linarith [hm_max p₀.1 (by simp [cand]), hm_max p₀.2 (by simp [cand]),
      hm_max m₀ (by simp [cand])]
  have hlow := integral_le_fracDiffCount (t := t) θ (shortIntFinset P m) (shortIntFinset P m)
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [hΔ] at hlow
  have hJm_eq : J m = ∫ α in Set.Icc (-1 : ℝ) 1,
      ‖(setFracExpSum θ (shortIntFinset P m) α) ^ 2 *
        (setFracExpSum θ (shortIntFinset P m) α) ^ (2 * (t - 1))‖ :=
    setIntegral_congr_fun measurableSet_Icc fun α _ ↦ by
      rw [← pow_add, show 2 + 2 * (t - 1) = 2 * t by omega, norm_pow]
  rw [← hJm_eq, show (4 / Real.pi ^ 2) * (1 / 2 : ℝ) = 2 / Real.pi ^ 2 by ring] at hlow
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hJ_bound : J m ≤ (Real.pi ^ 2 / 2) *
      (fracDiffCount t θ (shortIntFinset P m) (shortIntFinset P m) (1 / 2) : ℝ) := by
    calc J m = (Real.pi ^ 2 / 2) * ((2 / Real.pi ^ 2) * J m) := by field_simp [hpi2.ne']
      _ ≤ (Real.pi ^ 2 / 2) *
            (fracDiffCount t θ (shortIntFinset P m) (shortIntFinset P m) (1 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  have hGp₀_nn : 0 ≤ G p₀ := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity
  have hsum_G : ∑ p ∈ Ppairs, G p ≤ (Ppairs.card : ℝ) * G p₀ :=
    (Finset.sum_le_sum hp₀_max).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  rw [show (Real.pi ^ 2 / 2) * (1 / 2 : ℝ) = Real.pi ^ 2 / 4 by ring] at hup
  refine ⟨m, hm_lt, ?_⟩
  calc (fracDiffCount t θ I (shortIntFinset P m₀) (1 / 2) : ℝ)
      ≤ (pairFracDiffCount t θ S' (shortIntFinset P m₀) (1 / 2) : ℝ) := by exact_mod_cast hcnt_le
    _ ≤ (Real.pi ^ 2 / 4) * ∑ p ∈ Ppairs, G p :=
          hup.trans (mul_le_mul_of_nonneg_left hint_S (by positivity))
    _ ≤ (Real.pi ^ 2 / 4) * ((Ppairs.card : ℝ) * G p₀) :=
          mul_le_mul_of_nonneg_left hsum_G (by positivity)
    _ ≤ (Real.pi ^ 2 / 4) * ((2 * (2 * (M₁ : ℝ) + 1) * P ^ ((1 : ℝ) / 2)) * (3 * J m)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hPpairs_card (hGp₀_le.trans hJ_three) hGp₀_nn (by positivity))
            (by positivity)
    _ ≤ (Real.pi ^ 2 / 4) * ((2 * (2 * (M₁ : ℝ) + 1) * P ^ ((1 : ℝ) / 2)) *
          (3 * ((Real.pi ^ 2 / 2) *
            (fracDiffCount t θ (shortIntFinset P m) (shortIntFinset P m) (1 / 2) : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ_bound (by norm_num))
              (by positivity)) (by positivity)
    _ = (3 * Real.pi ^ 4 / 4) * (2 * (M₁ : ℝ) + 1) * P ^ ((1 : ℝ) / 2) *
          (fracDiffCount t θ (shortIntFinset P m) (shortIntFinset P m) (1 / 2) : ℝ) := by ring

/-! ### Part 4: Fractional Taylor expansion and reduction to `vinogradovCount` -/

private noncomputable def taylorRem (β : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  (1 + z) ^ β - ∑ j ∈ Finset.range (k + 1), genBinom β j * z ^ j

private lemma mul_genBinom_succ (β : ℝ) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * genBinom β (j + 1) = β * genBinom (β - 1) j := by
  rw [genBinom_def, genBinom_def, Finset.prod_range_succ', Nat.factorial_succ]
  have hprod : (∏ i ∈ Finset.range j, (β - ((i + 1 : ℕ) : ℝ))) =
      ∏ i ∈ Finset.range j, (β - 1 - (i : ℝ)) :=
    Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
  rw [hprod]
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  push_cast; field_simp; ring

private lemma taylorRem_zero_right (β : ℝ) (k : ℕ) : taylorRem β k 0 = 0 := by
  rw [taylorRem, add_zero, Real.one_rpow, Finset.sum_range_succ']; simp

private lemma hasDerivAt_one_add_rpow_sub_one (β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun u : ℝ ↦ (1 + u) ^ β - 1) (β * (1 + t) ^ (β - 1)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
  have h2 := (Real.hasDerivAt_rpow_const (x := 1 + t) (p := β) (Or.inl (by linarith))).comp t h1
  simpa using h2.sub_const 1

private lemma hasDerivAt_taylorRem_zero (β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (taylorRem β 0) (β * (1 + t) ^ (β - 1)) t := by
  have hfun : taylorRem β 0 = fun u : ℝ ↦ (1 + u) ^ β - 1 := by ext u; simp [taylorRem]
  rw [hfun]; exact hasDerivAt_one_add_rpow_sub_one β ht

private lemma hasDerivAt_taylorRem_succ (β : ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (taylorRem β (k + 1)) (β * taylorRem (β - 1) k t) t := by
  have hfun : taylorRem β (k + 1) = fun u : ℝ ↦
      ((1 + u) ^ β - 1) - ∑ j ∈ Finset.range (k + 1), genBinom β (j + 1) * u ^ (j + 1) := by
    ext u; rw [taylorRem, Finset.sum_range_succ']; simp [sub_sub, add_comm]
  rw [hfun]
  have hpoly : HasDerivAt
      (fun u : ℝ ↦ ∑ j ∈ Finset.range (k + 1), genBinom β (j + 1) * u ^ (j + 1))
      (∑ j ∈ Finset.range (k + 1), β * (genBinom (β - 1) j * t ^ j)) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hp := (hasDerivAt_pow (j + 1) t).const_mul (genBinom β (j + 1))
    simp only [Nat.add_sub_cancel] at hp
    convert hp using 1
    calc β * (genBinom (β - 1) j * t ^ j)
        = (β * genBinom (β - 1) j) * t ^ j := (mul_assoc _ _ _).symm
      _ = (((j + 1 : ℕ) : ℝ) * genBinom β (j + 1)) * t ^ j := by rw [← mul_genBinom_succ]
      _ = genBinom β (j + 1) * (((j + 1 : ℕ) : ℝ) * t ^ j) := by ring
  convert (hasDerivAt_one_add_rpow_sub_one β ht).sub hpoly using 1
  rw [← Finset.mul_sum, taylorRem, mul_sub]

private lemma continuous_taylorRem (β : ℝ) (k : ℕ) :
    ContinuousOn (taylorRem β k) (Set.Ici 0) := by
  intro t ht
  rw [Set.mem_Ici] at ht
  rcases k with _ | k
  · exact (hasDerivAt_taylorRem_zero β ht).continuousAt.continuousWithinAt
  · exact (hasDerivAt_taylorRem_succ β k ht).continuousAt.continuousWithinAt

private lemma abs_taylorRem_le (k : ℕ) :
    ∀ {β z : ℝ}, β - (k : ℝ) ≤ 1 → 0 ≤ z →
      |taylorRem β k z| ≤ |genBinom β (k + 1)| * z ^ (k + 1) := by
  induction k with
  | zero =>
    intro β z hβ hz
    have huIcc : Set.uIcc 0 z = Set.Icc 0 z := Set.uIcc_of_le hz
    have hderiv : ∀ t ∈ Set.uIcc 0 z, HasDerivAt (taylorRem β 0) (β * (1 + t) ^ (β - 1)) t :=
      fun t ht ↦ hasDerivAt_taylorRem_zero β (by rw [huIcc] at ht; exact ht.1)
    have hcont' : ContinuousOn (fun t : ℝ ↦ β * (1 + t) ^ (β - 1)) (Set.uIcc 0 z) := by
      intro t ht
      have ht0 : 0 ≤ t := by rw [huIcc] at ht; exact ht.1
      have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
      have hd2 := ((Real.hasDerivAt_rpow_const (x := 1 + t) (p := β - 1)
        (Or.inl (by linarith))).comp t hd1).const_mul β
      exact hd2.continuousAt.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont'.intervalIntegrable
    rw [taylorRem_zero_right, sub_zero] at hftc
    have hbd : ∀ t ∈ Set.uIoc 0 z, ‖β * (1 + t) ^ (β - 1)‖ ≤ |genBinom β 1| := by
      intro t ht
      rw [Set.uIoc_of_le hz] at ht
      have h1t : 0 ≤ (1 + t) ^ (β - 1) := Real.rpow_nonneg (by linarith [ht.1]) _
      have hrle : (1 + t) ^ (β - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by simp at hβ; linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1t, genBinom_one]
      exact mul_le_of_le_one_right (abs_nonneg β) hrle
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [hftc, Real.norm_eq_abs, sub_zero, abs_of_nonneg hz] at hint
    simpa using hint
  | succ k ih =>
    intro β z hβ hz
    have huIcc : Set.uIcc 0 z = Set.Icc 0 z := Set.uIcc_of_le hz
    have hderiv : ∀ t ∈ Set.uIcc 0 z,
        HasDerivAt (taylorRem β (k + 1)) (β * taylorRem (β - 1) k t) t :=
      fun t ht ↦ hasDerivAt_taylorRem_succ β k (by rw [huIcc] at ht; exact ht.1)
    have hcont' : ContinuousOn (fun t : ℝ ↦ β * taylorRem (β - 1) k t) (Set.uIcc 0 z) :=
      continuousOn_const.mul ((continuous_taylorRem (β - 1) k).mono fun t ht ↦ by
        rw [huIcc] at ht; exact ht.1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont'.intervalIntegrable
    rw [taylorRem_zero_right, sub_zero] at hftc
    let Ck : ℝ := |β| * |genBinom (β - 1) (k + 1)|
    have hmaj_int : IntervalIntegrable (fun t : ℝ ↦ Ck * t ^ (k + 1)) volume 0 z :=
      Continuous.intervalIntegrable (by fun_prop) 0 z
    have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioc 0 z →
        ‖β * taylorRem (β - 1) k t‖ ≤ Ck * t ^ (k + 1) :=
      Filter.Eventually.of_forall fun t ht ↦ by
        have hβ1 : (β - 1) - (k : ℝ) ≤ 1 := by push_cast at hβ; linarith
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (ih hβ1 ht.1.le) (abs_nonneg β)).trans_eq
          (mul_assoc _ _ _).symm
    have hint := intervalIntegral.norm_integral_le_of_norm_le hz hae hmaj_int
    rw [hftc, Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_pow] at hint
    have hrec : Ck * ((z ^ (k + 2) - 0 ^ (k + 2)) / ((k + 1 : ℕ) + 1 : ℝ)) =
        |genBinom β (k + 2)| * z ^ (k + 2) := by
      have hid := congrArg abs (mul_genBinom_succ β (k + 1))
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))] at hid
      dsimp [Ck]; rw [← hid, zero_pow (by omega), sub_zero]
      have hne : ((k + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
      rw [show ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) + 1 : ℝ) by push_cast; ring]
      field_simp [hne]
    exact hint.trans_eq hrec

private lemma rpow_add_taylor_expand {θ Q u : ℝ} (hQ : 0 < Q) (hu : 0 ≤ u) (k : ℕ) :
    (Q + u) ^ θ = Q ^ θ +
      (∑ j : Fin k,
        genBinom θ (j.val + 1) * Q ^ (θ - ((j.val + 1 : ℕ) : ℝ)) * u ^ (j.val + 1)) +
      Q ^ θ * taylorRem θ k (u / Q) := by
  have hfactor : (Q + u) ^ θ = Q ^ θ * (1 + u / Q) ^ θ := by
    rw [show Q + u = Q * (1 + u / Q) by field_simp [hQ.ne'], Real.mul_rpow hQ.le (by positivity)]
  have hexp : (1 + u / Q) ^ θ =
      (∑ j ∈ Finset.range (k + 1), genBinom θ j * (u / Q) ^ j) + taylorRem θ k (u / Q) := by
    dsimp [taylorRem]; ring
  rw [hfactor, hexp, mul_add, Finset.sum_range_succ', genBinom_zero, pow_zero, mul_one,
    mul_add, mul_one, add_comm _ (Q ^ θ), Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_pow, ← Real.rpow_natCast Q (j.val + 1)]
  have hQpow := (Real.rpow_sub hQ θ ((j.val + 1 : ℕ) : ℝ)).symm
  calc Q ^ θ * (genBinom θ (j.val + 1) * (u ^ (j.val + 1) / Q ^ ((j.val + 1 : ℕ) : ℝ)))
      = genBinom θ (j.val + 1) * (Q ^ θ / Q ^ ((j.val + 1 : ℕ) : ℝ)) * u ^ (j.val + 1) := by ring
    _ = genBinom θ (j.val + 1) * Q ^ (θ - ((j.val + 1 : ℕ) : ℝ)) * u ^ (j.val + 1) := by
          rw [hQpow]

private lemma short_fracDiffCount_le_vinogradovCount {θ P : ℝ} {k t m : ℕ}
    (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hk : k = ⌊2 * θ⌋₊ + 1) (ht : 1 ≤ t)
    (hm : m < shortCount P) (hP16 : 16 ≤ P) (hPk : (k : ℝ) ^ (2 * k) + 1 ≤ P)
    (hPrem : (4 * (t : ℝ) * ((2 : ℝ) ^ θ * (2 : ℝ) ^ (k + 1) * |genBinom θ (k + 1)|) + 1) ^ 2 ≤
      P) :
    (fracDiffCount t θ (shortIntFinset P m) (shortIntFinset P m) (1 / 2) : ℝ) ≤
      4 * ((8 * ((2 ^ k * t : ℕ) : ℝ)) ^ k) *
        (2 : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - θ + 1 / 2) *
        P ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - θ + 1 / 2) *
        (MeasureTheory.vinogradovCount t k (1 + ⌊Real.sqrt P⌋₊) : ℝ) := by
  classical
  have hP_pos : 0 < P := by linarith
  have hsq_ge4 : 4 ≤ Real.sqrt P := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by norm_num; linarith)
  set Pm : ℝ := shortLeft P m
  set Q : ℕ := ⌊Pm⌋₊
  set Y : ℕ := 1 + ⌊Real.sqrt P⌋₊
  set t' : ℕ := 2 ^ k * t
  have hPm_ge : P ≤ Pm := le_add_of_nonneg_right (by positivity)
  have hPm_le : Pm ≤ 2 * P := by
    have hm_le : (m : ℝ) ≤ Real.sqrt P := by
      have hm_fl : m ≤ ⌊Real.sqrt P⌋₊ := by dsimp [shortCount] at hm; omega
      exact (by exact_mod_cast hm_fl : (m : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    calc Pm ≤ P + Real.sqrt P * Real.sqrt P :=
          add_le_add_right (mul_le_mul_of_nonneg_right hm_le (by positivity)) P
      _ = 2 * P := by rw [Real.mul_self_sqrt hP_pos.le]; ring
  have hQ_gt : Pm - 1 < (Q : ℝ) := by have := Nat.lt_floor_add_one Pm; dsimp [Q]; linarith
  have hQ_le_Pm : (Q : ℝ) ≤ Pm := Nat.floor_le (hP_pos.le.trans hPm_ge)
  have hQ_le_2P : (Q : ℝ) ≤ 2 * P := hQ_le_Pm.trans hPm_le
  have hQ_ge_15 : (15 / 16 : ℝ) * P ≤ (Q : ℝ) := by linarith
  have hQ_pos : 0 < (Q : ℝ) := by linarith
  have hQ_ge_k : (k : ℝ) ^ (2 * k) ≤ (Q : ℝ) := by linarith
  have hY_le_sqP : (Y : ℝ) ≤ (5 / 4 : ℝ) * Real.sqrt P := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ Real.sqrt P); dsimp [Y]; push_cast; linarith
  have hY_le_2sqQ : (Y : ℝ) ≤ 2 * (Q : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : (Y : ℝ) ^ 2 ≤ (2 * Real.sqrt (Q : ℝ)) ^ 2 := by
      calc (Y : ℝ) ^ 2 ≤ ((5 / 4 : ℝ) * Real.sqrt P) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hY_le_sqP 2
        _ = (25 / 16 : ℝ) * P := by rw [mul_pow, Real.sq_sqrt hP_pos.le]; ring
        _ ≤ 4 * (Q : ℝ) := by linarith
        _ = (2 * Real.sqrt (Q : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hQ_pos.le]; norm_num
    nlinarith [Real.sqrt_nonneg (Q : ℝ), show (0 : ℝ) ≤ (Y : ℝ) by positivity]
  have hY_pos : 0 < Y := by dsimp [Y]; omega
  let toFinY (z : ℤ) : Fin Y :=
    if hz : (z - (Q : ℤ)).toNat - 1 < Y then ⟨(z - (Q : ℤ)).toNat - 1, hz⟩ else ⟨0, hY_pos⟩
  have htoFinY_spec : ∀ z ∈ shortIntFinset P m,
      z = (Q : ℤ) + (((toFinY z : ℕ) + 1 : ℕ) : ℤ) ∧
        (z : ℝ) = (Q : ℝ) + (((toFinY z : ℕ) + 1 : ℕ) : ℝ) := by
    intro z hz
    have hmem := (mem_shortIntFinset_iff hP_pos.le).mp hz
    rw [shortLeft_succ] at hmem
    have hQz : (Q : ℤ) < z := by exact_mod_cast hQ_le_Pm.trans_lt hmem.1
    let yn : ℕ := (z - (Q : ℤ)).toNat
    have hyn_eq : (yn : ℤ) = z - (Q : ℤ) := Int.toNat_of_nonneg (by omega)
    have hyn_lt_real : (yn : ℝ) < 1 + Real.sqrt P := by
      have hcast : (yn : ℝ) = (z : ℝ) - (Q : ℝ) := by
        rw [← Int.cast_natCast, hyn_eq, Int.cast_sub, Int.cast_natCast]
      linarith
    have hyn_le_Y : yn ≤ Y := by
      by_contra! hgt
      have hge2_r : (⌊Real.sqrt P⌋₊ : ℝ) + 2 ≤ (yn : ℝ) := by
        exact_mod_cast (by dsimp [Y] at hgt; omega : ⌊Real.sqrt P⌋₊ + 2 ≤ yn)
      linarith [Nat.lt_floor_add_one (Real.sqrt P)]
    have hlt_Y : yn - 1 < Y := by omega
    have hval : (toFinY z : ℕ) + 1 = yn := by
      dsimp [toFinY, yn] at hlt_Y ⊢
      simp only [hlt_Y, ↓reduceDIte]
      omega
    have hz_int : z = (Q : ℤ) + (((toFinY z : ℕ) + 1 : ℕ) : ℤ) := by rw [hval]; omega
    exact ⟨hz_int, by exact_mod_cast hz_int⟩
  set Im := shortIntFinset P m
  let W := ((Im ×ˢ Im) ×ˢ
    ((Fintype.piFinset fun _ : Fin (t - 1) ↦ Im) ×ˢ
      (Fintype.piFinset fun _ : Fin (t - 1) ↦ Im))).filter
    fun q ↦
      |(q.1.1 : ℝ) ^ θ - (q.1.2 : ℝ) ^ θ +
          ∑ i : Fin (t - 1), ((q.2.1 i : ℝ) ^ θ - (q.2.2 i : ℝ) ^ θ)| < 1 / 2
  let shiftTuple (q : (ℤ × ℤ) × ((Fin (t - 1) → ℤ) × (Fin (t - 1) → ℤ))) :
      (Fin t → Fin Y) × (Fin t → Fin Y) :=
    (fun i : Fin t ↦ if hi : i.val = 0 then toFinY q.1.1 else toFinY (q.2.1 ⟨i.val - 1, by omega⟩),
     fun i : Fin t ↦ if hi : i.val = 0 then toFinY q.1.2 else toFinY (q.2.2 ⟨i.val - 1, by omega⟩))
  have hinj_shift : Set.InjOn shiftTuple (↑W : Set _) := by
    intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_coe, W, Finset.mem_filter, Finset.mem_product,
      Fintype.mem_piFinset] at hq₁ hq₂
    have heq1 := congr_arg Prod.fst heq; have heq2 := congr_arg Prod.snd heq
    have h0_1 := congr_fun heq1 ⟨0, ht⟩; have h0_2 := congr_fun heq2 ⟨0, ht⟩
    dsimp [shiftTuple] at h0_1 h0_2
    have hx1 : q₁.1.1 = q₂.1.1 := by
      rw [(htoFinY_spec q₁.1.1 hq₁.1.1.1).1, (htoFinY_spec q₂.1.1 hq₂.1.1.1).1, h0_1]
    have hy1 : q₁.1.2 = q₂.1.2 := by
      rw [(htoFinY_spec q₁.1.2 hq₁.1.1.2).1, (htoFinY_spec q₂.1.2 hq₂.1.1.2).1, h0_2]
    have hx' : q₁.2.1 = q₂.2.1 := by
      ext r; have hr := congr_fun heq1 ⟨r.val + 1, by omega⟩; dsimp [shiftTuple] at hr
      rw [(htoFinY_spec (q₁.2.1 r) (hq₁.1.2.1 r)).1,
        (htoFinY_spec (q₂.2.1 r) (hq₂.1.2.1 r)).1, hr]
    have hy' : q₁.2.2 = q₂.2.2 := by
      ext r; have hr := congr_fun heq2 ⟨r.val + 1, by omega⟩; dsimp [shiftTuple] at hr
      rw [(htoFinY_spec (q₁.2.2 r) (hq₁.1.2.2 r)).1,
        (htoFinY_spec (q₂.2.2 r) (hq₂.1.2.2 r)).1, hr]
    exact Prod.ext (Prod.ext hx1 hy1) (Prod.ext hx' hy')
  have hrem_each : ∀ y : Fin Y,
      |(Q : ℝ) ^ θ * taylorRem θ k ((((y : ℕ) + 1 : ℕ) : ℝ) / (Q : ℝ))| ≤ 1 / (4 * (t : ℝ)) := by
    intro y
    set u : ℝ := (((y : ℕ) + 1 : ℕ) : ℝ)
    have hu_nn : 0 ≤ u := by positivity
    have hu_le_Y : u ≤ (Y : ℝ) := by dsimp [u]; exact_mod_cast (by omega : (y : ℕ) + 1 ≤ Y)
    have hz_nn : 0 ≤ u / (Q : ℝ) := div_nonneg hu_nn hQ_pos.le
    have hz_le : u / (Q : ℝ) ≤ 2 / Real.sqrt P := by
      have hsq_pos : 0 < Real.sqrt P := by linarith
      rw [div_le_div_iff₀ hQ_pos hsq_pos]
      have h1 : u * Real.sqrt P ≤ (5 / 4 : ℝ) * P := by
        calc u * Real.sqrt P ≤ ((5 / 4 : ℝ) * Real.sqrt P) * Real.sqrt P :=
              mul_le_mul_of_nonneg_right (hu_le_Y.trans hY_le_sqP) hsq_pos.le
          _ = (5 / 4 : ℝ) * P := by rw [mul_assoc, Real.mul_self_sqrt hP_pos.le]
      linarith
    have hk_gt : 2 * θ < (k : ℝ) := by
      rw [hk, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (2 * θ)
    have hrem1 := abs_taylorRem_le k (β := θ) (by linarith) hz_nn
    have hQθ : (Q : ℝ) ^ θ ≤ (2 : ℝ) ^ θ * P ^ θ :=
      (Real.rpow_le_rpow hQ_pos.le hQ_le_2P (by linarith)).trans_eq
        (Real.mul_rpow (by norm_num) hP_pos.le)
    have hz_pow : (u / (Q : ℝ)) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) * P ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
      calc (u / (Q : ℝ)) ^ (k + 1) ≤ (2 / Real.sqrt P) ^ (k + 1) :=
            pow_le_pow_left₀ hz_nn hz_le (k + 1)
        _ = (2 : ℝ) ^ (k + 1) / (Real.sqrt P) ^ (k + 1) := div_pow _ _ _
        _ = (2 : ℝ) ^ (k + 1) * P ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
            rw [div_eq_mul_inv, Real.sqrt_eq_rpow,
              ← Real.rpow_natCast (P ^ ((1 : ℝ) / 2)) (k + 1),
              ← Real.rpow_mul hP_pos.le, ← Real.rpow_neg hP_pos.le]
            congr 2; ring
    have hexp_le : P ^ θ * P ^ (-(((k + 1 : ℕ) : ℝ) / 2)) ≤ (Real.sqrt P)⁻¹ := by
      rw [← Real.rpow_add hP_pos, Real.sqrt_eq_rpow, ← Real.rpow_neg hP_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    let B_rem : ℝ := 4 * (t : ℝ) * ((2 : ℝ) ^ θ * (2 : ℝ) ^ (k + 1) * |genBinom θ (k + 1)|) + 1
    have hB_le_sq : B_rem ≤ Real.sqrt P := by
      have hB_nn : 0 ≤ B_rem := by dsimp [B_rem]; positivity
      rw [← Real.sqrt_sq hB_nn]
      exact Real.sqrt_le_sqrt hPrem
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hQ_pos θ)]
    calc (Q : ℝ) ^ θ * |taylorRem θ k (u / (Q : ℝ))|
        ≤ ((2 : ℝ) ^ θ * P ^ θ) *
            (|genBinom θ (k + 1)| * ((2 : ℝ) ^ (k + 1) * P ^ (-(((k + 1 : ℕ) : ℝ) / 2)))) :=
          mul_le_mul hQθ (hrem1.trans (mul_le_mul_of_nonneg_left hz_pow (abs_nonneg _)))
            (abs_nonneg _) (by positivity)
      _ = ((2 : ℝ) ^ θ * (2 : ℝ) ^ (k + 1) * |genBinom θ (k + 1)|) *
            (P ^ θ * P ^ (-(((k + 1 : ℕ) : ℝ) / 2))) := by ring
      _ ≤ ((2 : ℝ) ^ θ * (2 : ℝ) ^ (k + 1) * |genBinom θ (k + 1)|) * (Real.sqrt P)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ ((2 : ℝ) ^ θ * (2 : ℝ) ^ (k + 1) * |genBinom θ (k + 1)|) * B_rem⁻¹ :=
          mul_le_mul_of_nonneg_left
            (inv_anti₀ (by dsimp [B_rem]; positivity) hB_le_sq) (by positivity)
      _ ≤ 1 / (4 * (t : ℝ)) := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by dsimp [B_rem]; positivity) (by positivity)]
          dsimp [B_rem]; linarith
  let Hbox := (Fintype.piFinset fun j : Fin k ↦
      Finset.Icc (-⌊(t' : ℝ) * (Q : ℝ) ^ (((j.val + 1 : ℕ) : ℝ) / 2)⌋)
        ⌊(t' : ℝ) * (Q : ℝ) ^ (((j.val + 1 : ℕ) : ℝ) / 2)⌋).filter
    fun h ↦ |linearTaylorForm θ (Q : ℝ) k h| ≤ 2 * (t' : ℝ)
  have hshift_in_Hbox : ∀ q ∈ W,
      let p := shiftTuple q
      vinogradovPowVec (k := k) p.1 - vinogradovPowVec (k := k) p.2 ∈ Hbox := by
    intro q hq
    dsimp only
    set p := shiftTuple q
    set h : Fin k → ℤ := vinogradovPowVec (k := k) p.1 - vinogradovPowVec (k := k) p.2
    simp only [W, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hq
    have hphase_eq : (∑ i : Fin t,
          (((Q : ℝ) + (((p.1 i : ℕ) + 1 : ℕ) : ℝ)) ^ θ -
            ((Q : ℝ) + (((p.2 i : ℕ) + 1 : ℕ) : ℝ)) ^ θ)) =
        (q.1.1 : ℝ) ^ θ - (q.1.2 : ℝ) ^ θ +
          ∑ r : Fin (t - 1), ((q.2.1 r : ℝ) ^ θ - (q.2.2 r : ℝ) ^ θ) := by
      let e : Fin ((t - 1) + 1) ≃ Fin t := finCongr (by omega)
      rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
      congr 1
      · have he0 : (e 0).val = 0 := rfl
        have hp10 : p.1 (e 0) = toFinY q.1.1 := by simp only [p, shiftTuple, he0, ↓reduceDIte]
        have hp20 : p.2 (e 0) = toFinY q.1.2 := by simp only [p, shiftTuple, he0, ↓reduceDIte]
        rw [hp10, hp20, ← (htoFinY_spec q.1.1 hq.1.1.1).2, ← (htoFinY_spec q.1.2 hq.1.1.2).2]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have her : (e r.succ).val = r.val + 1 := rfl
        have hne0 : (e r.succ).val ≠ 0 := by rw [her]; omega
        have hsub : (⟨(e r.succ).val - 1, by omega⟩ : Fin (t - 1)) = r := by ext; simp [her]
        have hp1r : p.1 (e r.succ) = toFinY (q.2.1 r) := by
          simp only [p, shiftTuple, hne0, ↓reduceDIte, hsub]
        have hp2r : p.2 (e r.succ) = toFinY (q.2.2 r) := by
          simp only [p, shiftTuple, hne0, ↓reduceDIte, hsub]
        rw [hp1r, hp2r, ← (htoFinY_spec (q.2.1 r) (hq.1.2.1 r)).2,
          ← (htoFinY_spec (q.2.2 r) (hq.1.2.2 r)).2]
    have htaylor_split : (∑ i : Fin t,
          (((Q : ℝ) + (((p.1 i : ℕ) + 1 : ℕ) : ℝ)) ^ θ -
            ((Q : ℝ) + (((p.2 i : ℕ) + 1 : ℕ) : ℝ)) ^ θ)) =
        linearTaylorForm θ (Q : ℝ) k h +
          ∑ i : Fin t,
            ((Q : ℝ) ^ θ * taylorRem θ k ((((p.1 i : ℕ) + 1 : ℕ) : ℝ) / (Q : ℝ)) -
              (Q : ℝ) ^ θ * taylorRem θ k ((((p.2 i : ℕ) + 1 : ℕ) : ℝ) / (Q : ℝ))) := by
      have hterm : ∀ i : Fin t,
          (((Q : ℝ) + (((p.1 i : ℕ) + 1 : ℕ) : ℝ)) ^ θ -
            ((Q : ℝ) + (((p.2 i : ℕ) + 1 : ℕ) : ℝ)) ^ θ) =
          (∑ j : Fin k, genBinom θ (j.val + 1) * (Q : ℝ) ^ (θ - ((j.val + 1 : ℕ) : ℝ)) *
              ((((p.1 i : ℕ) + 1 : ℕ) : ℝ) ^ (j.val + 1) -
                (((p.2 i : ℕ) + 1 : ℕ) : ℝ) ^ (j.val + 1))) +
            ((Q : ℝ) ^ θ * taylorRem θ k ((((p.1 i : ℕ) + 1 : ℕ) : ℝ) / (Q : ℝ)) -
              (Q : ℝ) ^ θ * taylorRem θ k ((((p.2 i : ℕ) + 1 : ℕ) : ℝ) / (Q : ℝ))) := fun i ↦ by
        rw [rpow_add_taylor_expand hQ_pos (by positivity) k,
          rpow_add_taylor_expand hQ_pos (by positivity) k]
        have hsub_sum : (∑ j : Fin k,
              genBinom θ (j.val + 1) * (Q : ℝ) ^ (θ - ((j.val + 1 : ℕ) : ℝ)) *
                (((p.1 i : ℕ) + 1 : ℕ) : ℝ) ^ (j.val + 1)) -
            (∑ j : Fin k,
              genBinom θ (j.val + 1) * (Q : ℝ) ^ (θ - ((j.val + 1 : ℕ) : ℝ)) *
                (((p.2 i : ℕ) + 1 : ℕ) : ℝ) ^ (j.val + 1)) =
            ∑ j : Fin k, genBinom θ (j.val + 1) * (Q : ℝ) ^ (θ - ((j.val + 1 : ℕ) : ℝ)) *
              ((((p.1 i : ℕ) + 1 : ℕ) : ℝ) ^ (j.val + 1) -
                (((p.2 i : ℕ) + 1 : ℕ) : ℝ) ^ (j.val + 1)) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm, linearTaylorForm_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum]; congr 1; dsimp [h, vinogradovPowVec]; push_cast
      rw [Finset.sum_sub_distrib]
    have hrem_sum : |∑ i : Fin t,
          ((Q : ℝ) ^ θ * taylorRem θ k ((((p.1 i : ℕ) + 1 : ℕ) : ℝ) / (Q : ℝ)) -
            (Q : ℝ) ^ θ * taylorRem θ k ((((p.2 i : ℕ) + 1 : ℕ) : ℝ) / (Q : ℝ)))| ≤ 1 / 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have ht_ne : (t : ℝ) ≠ 0 := by positivity
      calc ∑ i : Fin t,
              |(Q : ℝ) ^ θ * taylorRem θ k ((((p.1 i : ℕ) + 1 : ℕ) : ℝ) / (Q : ℝ)) -
                (Q : ℝ) ^ θ * taylorRem θ k ((((p.2 i : ℕ) + 1 : ℕ) : ℝ) / (Q : ℝ))|
          ≤ ∑ _i : Fin t, (1 / (4 * (t : ℝ)) + 1 / (4 * (t : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans
              (add_le_add (hrem_each (p.1 i)) (hrem_each (p.2 i)))
        _ = (t : ℝ) * (1 / (4 * (t : ℝ)) + 1 / (4 * (t : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 1 / 2 := by field_simp [ht_ne]; ring
    have hform_lt1 : |linearTaylorForm θ (Q : ℝ) k h| < 1 := by
      have hlt := hq.2
      rw [← hphase_eq, htaylor_split] at hlt
      have hab := abs_sub_abs_le_abs_sub (linearTaylorForm θ (Q : ℝ) k h)
        (-(∑ i : Fin t,
            ((Q : ℝ) ^ θ * taylorRem θ k ((((p.1 i : ℕ) + 1 : ℕ) : ℝ) / (Q : ℝ)) -
              (Q : ℝ) ^ θ * taylorRem θ k ((((p.2 i : ℕ) + 1 : ℕ) : ℝ) / (Q : ℝ)))))
      rw [abs_neg, sub_neg_eq_add] at hab; linarith
    have ht'_ge1 : 1 ≤ t' := Nat.mul_pos (Nat.two_pow_pos k) ht
    have hform_le : |linearTaylorForm θ (Q : ℝ) k h| ≤ 2 * (t' : ℝ) := by
      have : (1 : ℝ) ≤ (t' : ℝ) := by exact_mod_cast ht'_ge1
      linarith
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, hform_le⟩
    have hhj_le : |(h j : ℝ)| ≤ (t' : ℝ) * (Q : ℝ) ^ (((j.val + 1 : ℕ) : ℝ) / 2) := by
      have hhj_Y : |(h j : ℝ)| ≤ (t : ℝ) * (Y : ℝ) ^ (j.val + 1) := by
        have heq_j : (h j : ℝ) = ∑ i : Fin t,
            ((((p.1 i : ℕ) + 1 : ℕ) : ℝ) ^ (j.val + 1) -
              (((p.2 i : ℕ) + 1 : ℕ) : ℝ) ^ (j.val + 1)) := by
          dsimp [h, vinogradovPowVec]; push_cast; rw [Finset.sum_sub_distrib]
        rw [heq_j]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
        have ha : (((p.1 i : ℕ) + 1 : ℕ) : ℝ) ^ (j.val + 1) ≤ (Y : ℝ) ^ (j.val + 1) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : (p.1 i : ℕ) + 1 ≤ Y)) _
        have hb : (((p.2 i : ℕ) + 1 : ℕ) : ℝ) ^ (j.val + 1) ≤ (Y : ℝ) ^ (j.val + 1) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : (p.2 i : ℕ) + 1 ≤ Y)) _
        have ha0 : 0 ≤ (((p.1 i : ℕ) + 1 : ℕ) : ℝ) ^ (j.val + 1) := by positivity
        have hb0 : 0 ≤ (((p.2 i : ℕ) + 1 : ℕ) : ℝ) ^ (j.val + 1) := by positivity
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h2j_le : (2 : ℝ) ^ (j.val + 1) ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt j.isLt)
      have hY_pow : (Y : ℝ) ^ (j.val + 1) ≤
          (2 : ℝ) ^ k * (Q : ℝ) ^ (((j.val + 1 : ℕ) : ℝ) / 2) := by
        calc (Y : ℝ) ^ (j.val + 1)
            ≤ (2 * (Q : ℝ) ^ ((1 : ℝ) / 2)) ^ (j.val + 1) :=
              pow_le_pow_left₀ (by positivity) hY_le_2sqQ _
          _ = (2 : ℝ) ^ (j.val + 1) * ((Q : ℝ) ^ ((1 : ℝ) / 2)) ^ (j.val + 1) := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ k * (Q : ℝ) ^ (((j.val + 1 : ℕ) : ℝ) / 2) := by
              rw [← Real.rpow_natCast ((Q : ℝ) ^ ((1 : ℝ) / 2)) (j.val + 1),
                ← Real.rpow_mul hQ_pos.le, show (1 : ℝ) / 2 * ((j.val + 1 : ℕ) : ℝ) =
                  ((j.val + 1 : ℕ) : ℝ) / 2 by ring]
              exact mul_le_mul_of_nonneg_right h2j_le (by positivity)
      calc |(h j : ℝ)| ≤ (t : ℝ) * ((2 : ℝ) ^ k * (Q : ℝ) ^ (((j.val + 1 : ℕ) : ℝ) / 2)) :=
            hhj_Y.trans (mul_le_mul_of_nonneg_left hY_pow (by positivity))
        _ = (t' : ℝ) * (Q : ℝ) ^ (((j.val + 1 : ℕ) : ℝ) / 2) := by dsimp [t']; push_cast; ring
    have hbounds := abs_le.mp hhj_le
    rw [Finset.mem_Icc]
    refine ⟨?_, Int.le_floor.mpr hbounds.2⟩
    have hneg : ((-h j : ℤ) : ℝ) ≤ (t' : ℝ) * (Q : ℝ) ^ (((j.val + 1 : ℕ) : ℝ) / 2) := by
      rw [Int.cast_neg]; linarith [hbounds.1]
    have hfl := Int.le_floor.mpr hneg
    omega
  let AllPairs := Finset.univ.filter fun p : (Fin t → Fin Y) × (Fin t → Fin Y) ↦
    vinogradovPowVec (k := k) p.1 - vinogradovPowVec (k := k) p.2 ∈ Hbox
  have hsub_all : W.image shiftTuple ⊆ AllPairs := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hshift_in_Hbox q hq⟩
  have hW_card : W.card ≤ Hbox.card * MeasureTheory.vinogradovCount t k Y := by
    have h1 : W.card ≤ AllPairs.card :=
      (Finset.card_image_of_injOn hinj_shift).symm ▸ Finset.card_le_card hsub_all
    have h2 := Finset.card_eq_sum_card_fiberwise (f := fun p : (Fin t → Fin Y) × (Fin t → Fin Y) ↦
      vinogradovPowVec (k := k) p.1 - vinogradovPowVec (k := k) p.2)
      (s := AllPairs) (t := Hbox) fun p hp ↦ (Finset.mem_filter.mp hp).2
    have hfib_le : ∀ h ∈ Hbox,
        (AllPairs.filter fun p ↦
          vinogradovPowVec (k := k) p.1 - vinogradovPowVec (k := k) p.2 = h).card ≤
          MeasureTheory.vinogradovCount t k Y := fun h hh ↦ by
      have heq_fib : (AllPairs.filter fun p ↦
          vinogradovPowVec (k := k) p.1 - vinogradovPowVec (k := k) p.2 = h) =
          Finset.univ.filter fun p : (Fin t → Fin Y) × (Fin t → Fin Y) ↦
            ∀ j : Fin k,
              (∑ i : Fin t, (((p.1 i : ℕ) + 1 : ℤ) ^ ((j : ℕ) + 1) -
                ((p.2 i : ℕ) + 1 : ℤ) ^ ((j : ℕ) + 1))) = h j := by
        ext p
        simp only [AllPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨_, heq⟩ j ↦ ?_, fun hj ↦ ?_⟩
        · have hj' := congr_fun heq j; dsimp [vinogradovPowVec] at hj'
          rw [Finset.sum_sub_distrib]; exact hj'
        · have heq : vinogradovPowVec (k := k) p.1 - vinogradovPowVec (k := k) p.2 = h := by
            ext j; dsimp [vinogradovPowVec]; rw [← Finset.sum_sub_distrib]; exact hj j
          exact ⟨heq ▸ hh, heq⟩
      rw [heq_fib, ← inhomogVinogradovCount_def]
      exact inhomogVinogradovCount_le_vinogradovCount t k Y h
    exact h1.trans (h2.trans_le ((Finset.sum_le_sum hfib_le).trans_eq
      (by simp [Finset.sum_const, smul_eq_mul])))
  have ht'_ge1 : 1 ≤ t' := Nat.mul_pos (Nat.two_pow_pos k) ht
  have hbox_le := linearTaylorBoxCount_le hθ hθ_nint hk ht'_ge1 hQ_ge_k
  have hexp_pos : 0 ≤ ((k * (k + 1) : ℕ) : ℝ) / 4 - θ + 1 / 2 := by
    have hk_gt : 2 * θ < (k : ℝ) := by
      rw [hk, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (2 * θ)
    have hk5 : (5 : ℝ) ≤ (k : ℝ) := by
      have h4 : 4 ≤ ⌊2 * θ⌋₊ := Nat.le_floor (by norm_num; linarith)
      exact_mod_cast (by omega : 5 ≤ k)
    push_cast; nlinarith
  have hQ_rpow : (Q : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - θ + 1 / 2) ≤
      (2 : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - θ + 1 / 2) *
        P ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - θ + 1 / 2) :=
    (Real.rpow_le_rpow hQ_pos.le hQ_le_2P hexp_pos).trans_eq
      (Real.mul_rpow (by norm_num) hP_pos.le)
  rw [fracDiffCount_def]
  have hW_real : (W.card : ℝ) ≤
      (linearTaylorBoxCount θ (Q : ℝ) k t' : ℝ) * (MeasureTheory.vinogradovCount t k Y : ℝ) := by
    rw [linearTaylorBoxCount_def]
    have hHbox_eq : Hbox = ((Fintype.piFinset fun j : Fin k ↦
          Finset.Icc (-⌊(t' : ℝ) * (Q : ℝ) ^ (((j.val + 1 : ℕ) : ℝ) / 2)⌋)
            ⌊(t' : ℝ) * (Q : ℝ) ^ (((j.val + 1 : ℕ) : ℝ) / 2)⌋).filter
        fun h ↦ |linearTaylorForm θ (Q : ℝ) k h| ≤ 2 * (t' : ℝ)) := rfl
    have hW' : W.card ≤ ((Fintype.piFinset fun j : Fin k ↦
          Finset.Icc (-⌊(t' : ℝ) * (Q : ℝ) ^ (((j.val + 1 : ℕ) : ℝ) / 2)⌋)
            ⌊(t' : ℝ) * (Q : ℝ) ^ (((j.val + 1 : ℕ) : ℝ) / 2)⌋).filter
        fun h ↦ |linearTaylorForm θ (Q : ℝ) k h| ≤ 2 * (t' : ℝ)).card *
          MeasureTheory.vinogradovCount t k Y := hHbox_eq ▸ hW_card
    exact_mod_cast hW'
  rw [show ((k : ℝ) * ((k : ℝ) + 1)) / 4 - θ + 1 / 2 =
      ((k * (k + 1) : ℕ) : ℝ) / 4 - θ + 1 / 2 by push_cast; ring] at hbox_le
  calc (W.card : ℝ)
      ≤ (4 * ((8 * (t' : ℝ)) ^ k) * (Q : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - θ + 1 / 2)) *
          (MeasureTheory.vinogradovCount t k Y : ℝ) :=
        hW_real.trans (mul_le_mul_of_nonneg_right hbox_le (Nat.cast_nonneg _))
    _ ≤ (4 * ((8 * (t' : ℝ)) ^ k) *
          ((2 : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - θ + 1 / 2) *
            P ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - θ + 1 / 2))) *
          (MeasureTheory.vinogradovCount t k Y : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQ_rpow (by positivity)) (Nat.cast_nonneg _)
    _ = 4 * ((8 * ((2 ^ k * t : ℕ) : ℝ)) ^ k) *
          (2 : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - θ + 1 / 2) *
          P ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - θ + 1 / 2) *
          (MeasureTheory.vinogradovCount t k (1 + ⌊Real.sqrt P⌋₊) : ℝ) := by
        dsimp [t', Y]; ring

/-- Arkhipov–Zhitkov–Poulias mean-value reduction: for non-integral $\theta > 2$,
$k = \lfloor 2\theta \rfloor + 1$, and $t \ge 1$, there exist $C > 0$ and $P_0 \ge 1$ depending
only on $\theta$ and $t$ such that for all $P \ge P_0$ and $\kappa \ge 1$,
$\int_{-\kappa}^\kappa \|g(\alpha; P)\|^{2t}\,d\alpha \le C \kappa P^{t + k(k+1)/4 - \theta}
J_{t, k}(1 + \lfloor \sqrt{P} \rfloor)$. -/
theorem dyadicFracExpSum_meanValue_le_vinogradovCount {θ : ℝ} {k t : ℕ}
    (hθ : 2 < θ) (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hk : k = ⌊2 * θ⌋₊ + 1) (ht : 1 ≤ t) :
    ∃ C P₀ : ℝ, 0 < C ∧ 1 ≤ P₀ ∧ ∀ {P κ : ℝ}, P₀ ≤ P → 1 ≤ κ →
      ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t) ≤
        C * κ * P ^ ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) *
          (MeasureTheory.vinogradovCount t k (1 + ⌊Real.sqrt P⌋₊) : ℝ) := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · refine ⟨Real.pi ^ 2, 1, by positivity, le_rfl, fun {P κ} hP hκ ↦ ?_⟩
    have hint := integral_dyadicFracExpSum_le_fracDiffCount (θ := θ) (P := P) (κ := κ) le_rfl hκ
    have hcnt := fracDiffCount_one_le hθ hP
    have hk_gt : 2 * θ < (k : ℝ) := by
      rw [hk, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (2 * θ)
    have hk5 : (5 : ℝ) ≤ (k : ℝ) := by
      have h4 : 4 ≤ ⌊2 * θ⌋₊ := Nat.le_floor (by norm_num; linarith)
      exact_mod_cast (by omega : 5 ≤ k)
    have hexp_ge1 : 1 ≤ ((1 : ℕ) : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ := by
      push_cast; nlinarith
    have hP_rpow : P ≤ P ^ (((1 : ℕ) : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hP hexp_ge1
    have hJ_ge1 : (1 : ℝ) ≤ (MeasureTheory.vinogradovCount 1 k (1 + ⌊Real.sqrt P⌋₊) : ℝ) := by
      have h1 : 1 ≤ (1 + ⌊Real.sqrt P⌋₊) ^ 1 := by simp
      exact_mod_cast h1.trans (MeasureTheory.pow_le_vinogradovCount 1 k _)
    calc ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ P α‖ ^ (2 * 1)
        ≤ (Real.pi ^ 2 / 2) * κ * (2 * P) :=
          hint.trans (mul_le_mul_of_nonneg_left hcnt (by positivity))
      _ = Real.pi ^ 2 * κ * P * 1 := by ring
      _ ≤ Real.pi ^ 2 * κ * P ^ (((1 : ℕ) : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) *
            (MeasureTheory.vinogradovCount 1 k (1 + ⌊Real.sqrt P⌋₊) : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP_rpow (by positivity))
            hJ_ge1 zero_le_one (by positivity)
  · have ht_ge2 : 2 ≤ t := ht2
    let C₁ : ℝ := 1 + ((t - 1 : ℕ) : ℝ) * (3 : ℝ) ^ (θ - 1)
    let M₁ : ℕ := ⌈C₁⌉₊ + 1
    let B_rem : ℝ :=
      4 * (t : ℝ) * ((2 : ℝ) ^ θ * (2 : ℝ) ^ (k + 1) * |genBinom θ (k + 1)|) + 1
    let P₀ : ℝ := max 16 (max ((k : ℝ) ^ (2 * k) + 1) (B_rem ^ 2))
    let C_loc : ℝ :=
      (Real.pi ^ 2 / 2) * ((Real.pi ^ 4 / 8) * (4 : ℝ) ^ (t - 1)) *
        ((3 * Real.pi ^ 4 / 4) * (2 * (M₁ : ℝ) + 1))
    let C_tay : ℝ :=
      4 * ((8 * ((2 ^ k * t : ℕ) : ℝ)) ^ k) *
        (2 : ℝ) ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - θ + 1 / 2)
    refine ⟨C_loc * C_tay, P₀, by dsimp [C_loc, C_tay]; positivity,
      le_trans (by norm_num : (1 : ℝ) ≤ 16) (le_max_left _ _), fun {P κ} hP hκ ↦ ?_⟩
    have hP16 : 16 ≤ P := (le_max_left _ _).trans hP
    have hP_max2 : max ((k : ℝ) ^ (2 * k) + 1) (B_rem ^ 2) ≤ P := (le_max_right _ _).trans hP
    have hPk : (k : ℝ) ^ (2 * k) + 1 ≤ P := (le_max_left _ _).trans hP_max2
    have hPrem : B_rem ^ 2 ≤ P := (le_max_right _ _).trans hP_max2
    have hP1 : 1 ≤ P := by linarith
    have hP_pos : 0 < P := by linarith
    have hint := integral_dyadicFracExpSum_le_fracDiffCount (θ := θ) (P := P) (κ := κ) ht hκ
    obtain ⟨m₀, hm₀_lt, hm₀_bd⟩ := exists_short_mixed_fracDiffCount_ge (θ := θ) ht_ge2 hP1
    obtain ⟨m, hm_lt, hm_bd⟩ := exists_short_diag_fracDiffCount_ge hθ ht_ge2 hP1 hm₀_lt
    have htay := short_fracDiffCount_le_vinogradovCount hθ hθ_nint hk ht hm_lt hP16 hPk hPrem
    have hexp_sum : P ^ ((t : ℝ) - 1) * P ^ ((1 : ℝ) / 2) *
          P ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - θ + 1 / 2) =
        P ^ ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) := by
      rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]; congr 1; ring
    calc ∫ α in Set.Icc (-κ) κ, ‖dyadicFracExpSum θ P α‖ ^ (2 * t)
        ≤ (Real.pi ^ 2 / 2) * κ *
            (fracDiffCount t θ (dyadicIntFinset P) (dyadicIntFinset P) (1 / 2) : ℝ) := hint
      _ ≤ (Real.pi ^ 2 / 2) * κ *
            ((Real.pi ^ 4 / 8) * (4 : ℝ) ^ (t - 1) * P ^ ((t : ℝ) - 1) *
              ((3 * Real.pi ^ 4 / 4) * (2 * (M₁ : ℝ) + 1) * P ^ ((1 : ℝ) / 2) *
                (C_tay * P ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - θ + 1 / 2) *
                  (MeasureTheory.vinogradovCount t k (1 + ⌊Real.sqrt P⌋₊) : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (hm₀_bd.trans (mul_le_mul_of_nonneg_left
              (hm_bd.trans (mul_le_mul_of_nonneg_left htay (by positivity)))
              (by positivity)))
            (by positivity)
      _ = (C_loc * C_tay) * κ *
            (P ^ ((t : ℝ) - 1) * P ^ ((1 : ℝ) / 2) *
              P ^ (((k * (k + 1) : ℕ) : ℝ) / 4 - θ + 1 / 2)) *
            (MeasureTheory.vinogradovCount t k (1 + ⌊Real.sqrt P⌋₊) : ℝ) := by
          dsimp [C_loc]; ring
      _ = (C_loc * C_tay) * κ * P ^ ((t : ℝ) + ((k * (k + 1) : ℕ) : ℝ) / 4 - θ) *
            (MeasureTheory.vinogradovCount t k (1 + ⌊Real.sqrt P⌋₊) : ℝ) := by
          rw [hexp_sum]

end Papers.arxiv_2107_14536

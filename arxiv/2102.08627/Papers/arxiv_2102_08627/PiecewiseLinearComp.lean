/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Dynamics.IntervalMap.PiecewiseMonotone
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2102_08627.AlternateBase

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Constant-Slope Piecewise-Linear Compositions and Góra's Invariant Density Formula

Formalizes composition stability of expanding constant-slope piecewise-linear maps on $[0, 1)$,
Góra's (2009) Perron–Frobenius fixed-point density formula, and the worked example for
`racine13Base` from É. Charlier, C. Cisternino, and K. Dajani, *Dynamical behavior of alternate
base expansions* (`arXiv:2102.08627v1`).

## Main declarations

- `Papers.«arxiv-2102.08627».IsConstSlopePartitionMap`,
  `Papers.«arxiv-2102.08627».IsConstSlopePartitionMap.mapsTo_Ico`,
  `Papers.«arxiv-2102.08627».IsConstSlopePartitionMap.isPiecewiseMonotoneWith`,
  `Papers.«arxiv-2102.08627».IsConstSlopePartitionMap.isUniformlyExpandingWith`,
  `Papers.«arxiv-2102.08627».IsConstSlopePartitionMap.exists_comp`,
  `Papers.«arxiv-2102.08627».exists_isConstSlopePartitionMap_betaMap`,
  `Papers.«arxiv-2102.08627».exists_isConstSlopePartitionMap_seqGreedyCompose`,
  `Papers.«arxiv-2102.08627».seqGreedyCompose_eq_mul_on_first_branch`,
  `Papers.«arxiv-2102.08627».isConstSlopePartitionMap_betaMap_two`,
  `Papers.«arxiv-2102.08627».not_isConstSlopePartitionMap_id`.
- `Papers.«arxiv-2102.08627».notOntoBranchSet`, `Papers.«arxiv-2102.08627».notOntoBranch`,
  `Papers.«arxiv-2102.08627».notOntoEndpoint`,
  `Papers.«arxiv-2102.08627».goraMap`, `Papers.«arxiv-2102.08627».tendsto_goraMap_notOntoEndpoint`,
  `Papers.«arxiv-2102.08627».goraMap_iterate_notOntoEndpoint_mem_Ico`,
  `Papers.«arxiv-2102.08627».goraMatrix`,
  `Papers.«arxiv-2102.08627».not_hasEigenvalue_one_iff_isUnit`,
  `Papers.«arxiv-2102.08627».goraWeights`,
  `Papers.«arxiv-2102.08627».goraUnnormDensity`, `Papers.«arxiv-2102.08627».constSlopePF`,
  `Papers.«arxiv-2102.08627».measurable_goraUnnormDensity`,
  `Papers.«arxiv-2102.08627».exists_abs_goraUnnormDensity_le`,
  `Papers.«arxiv-2102.08627».integrableOn_goraUnnormDensity_Ico`,
  `Papers.«arxiv-2102.08627».exists_Ioo_half_le_goraUnnormDensity`,
  `Papers.«arxiv-2102.08627».setIntegral_constSlopePF`,
  `Papers.«arxiv-2102.08627».constSlopePF_goraUnnormDensity_ae_eq`.
- `Papers.«arxiv-2102.08627».racine13CompPartition`,
  `Papers.«arxiv-2102.08627».isConstSlopePartitionMap_racine13Comp`,
  `Papers.«arxiv-2102.08627».card_notOntoBranchSet_racine13Comp`,
  `Papers.«arxiv-2102.08627».goraMatrix_racine13Comp`,
  `Papers.«arxiv-2102.08627».goraWeights_racine13Comp`,
  `Papers.«arxiv-2102.08627».goraUnnormDensity_racine13Comp`,
  `Papers.«arxiv-2102.08627».setIntegral_goraUnnormDensity_racine13Comp_Ico`,
  `Papers.«arxiv-2102.08627».normalized_setIntegral_goraUnnormDensity_racine13Comp`.

## Source correspondence

Corresponds to `Charlier-Cisternino-Dajani.tex`:
- Section 4 (`Lem : CompositionPiecewiseLinear`, lines 929–948): `IsConstSlopePartitionMap`,
  `IsConstSlopePartitionMap.exists_comp`, `exists_isConstSlopePartitionMap_betaMap`,
  `exists_isConstSlopePartitionMap_seqGreedyCompose`, `seqGreedyCompose_eq_mul_on_first_branch`.
- Section 4.3 (`Pro : Density-Mu-i`, lines 1191–1227): `notOntoBranchSet`, `notOntoBranch`,
  `notOntoEndpoint`, `goraMap`, `goraMatrix`, `not_hasEigenvalue_one_iff_isUnit`, `goraWeights`,
  `goraUnnormDensity`, `constSlopePF`, `setIntegral_constSlopePF`,
  `constSlopePF_goraUnnormDensity_ae_eq`, `exists_Ioo_half_le_goraUnnormDensity`.
- Section 4.3 (`Fig : TBsquared13-01`, lines 1233–1265): `racine13CompPartition`,
  `isConstSlopePartitionMap_racine13Comp`, `card_notOntoBranchSet_racine13Comp`,
  `goraMatrix_racine13Comp`, `goraWeights_racine13Comp`, `goraUnnormDensity_racine13Comp`,
  `setIntegral_goraUnnormDensity_racine13Comp_Ico`,
  `normalized_setIntegral_goraUnnormDensity_racine13Comp`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_08627

open Dynamics

section ConstSlopePartitionMaps
open Filter Function Set
/-- Family $\mathcal{I}$ of expanding constant-slope piecewise-linear transformations on $[0, 1)$
with breakpoint partition `a : Fin (K + 1) → ℝ` and slope `s > 1`: each branch $[a_k, a_{k+1})$
has length at most $1 / s$ and satisfies $T(x) = s(x - a_k)$ on $[a_k, a_{k+1})$. -/
def IsConstSlopePartitionMap (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ) (s : ℝ) : Prop :=
  0 < K ∧ 1 < s ∧ a 0 = 0 ∧ a (Fin.last K) = 1 ∧ StrictMono a ∧
    (∀ k : Fin K, a k.succ - a k.castSucc ≤ 1 / s) ∧
    (∀ k : Fin K, ∀ x ∈ Ico (a k.castSucc) (a k.succ), T x = s * (x - a k.castSucc))
lemma isConstSlopePartitionMap_def (T : ℝ → ℝ) {K : ℕ} (a : Fin (K + 1) → ℝ) (s : ℝ) :
    IsConstSlopePartitionMap T a s =
      (0 < K ∧ 1 < s ∧ a 0 = 0 ∧ a (Fin.last K) = 1 ∧ StrictMono a ∧
        (∀ k : Fin K, a k.succ - a k.castSucc ≤ 1 / s) ∧
        (∀ k : Fin K, ∀ x ∈ Ico (a k.castSucc) (a k.succ), T x = s * (x - a k.castSucc))) := rfl
@[simp, grind =]
lemma isConstSlopePartitionMap_iff {T : ℝ → ℝ} {K : ℕ} {a : Fin (K + 1) → ℝ} {s : ℝ} :
    IsConstSlopePartitionMap T a s ↔
      0 < K ∧ 1 < s ∧ a 0 = 0 ∧ a (Fin.last K) = 1 ∧ StrictMono a ∧
        (∀ k : Fin K, a k.succ - a k.castSucc ≤ 1 / s) ∧
        (∀ k : Fin K, ∀ x ∈ Ico (a k.castSucc) (a k.succ), T x = s * (x - a k.castSucc)) := .rfl

namespace IsConstSlopePartitionMap
variable {T : ℝ → ℝ} {K : ℕ} {a : Fin (K + 1) → ℝ} {s : ℝ}
lemma numBranches_pos (h : IsConstSlopePartitionMap T a s) : 0 < K := h.1
lemma one_lt_slope (h : IsConstSlopePartitionMap T a s) : 1 < s := h.2.1
lemma slope_pos (h : IsConstSlopePartitionMap T a s) : 0 < s := zero_lt_one.trans h.one_lt_slope
lemma breakpoint_zero (h : IsConstSlopePartitionMap T a s) : a 0 = 0 := h.2.2.1
lemma breakpoint_last (h : IsConstSlopePartitionMap T a s) : a (Fin.last K) = 1 := h.2.2.2.1
lemma strictMono_breakpoint (h : IsConstSlopePartitionMap T a s) : StrictMono a := h.2.2.2.2.1
lemma branch_len_le (h : IsConstSlopePartitionMap T a s) (k : Fin K) :
    a k.succ - a k.castSucc ≤ 1 / s := h.2.2.2.2.2.1 k
lemma apply_on_branch (h : IsConstSlopePartitionMap T a s) (k : Fin K) {x : ℝ}
    (hx : x ∈ Ico (a k.castSucc) (a k.succ)) : T x = s * (x - a k.castSucc) :=
  h.2.2.2.2.2.2 k x hx
lemma branch_img_le_one (h : IsConstSlopePartitionMap T a s) (k : Fin K) :
    s * (a k.succ - a k.castSucc) ≤ 1 := by
  have hle := mul_le_mul_of_nonneg_left (h.branch_len_le k) h.slope_pos.le
  rwa [mul_one_div_cancel h.slope_pos.ne'] at hle
lemma branch_img_pos (h : IsConstSlopePartitionMap T a s) (k : Fin K) :
    0 < s * (a k.succ - a k.castSucc) :=
  mul_pos h.slope_pos (sub_pos.mpr (h.strictMono_breakpoint k.castSucc_lt_succ))
lemma breakpoint_mem_Icc (h : IsConstSlopePartitionMap T a s) (j : Fin (K + 1)) :
    a j ∈ Icc (0 : ℝ) 1 :=
  ⟨h.breakpoint_zero ▸ h.strictMono_breakpoint.monotone (Fin.zero_le j),
   h.breakpoint_last ▸ h.strictMono_breakpoint.monotone (Fin.le_last j)⟩
lemma branch_Ico_subset_Ico (h : IsConstSlopePartitionMap T a s) (k : Fin K) :
    Ico (a k.castSucc) (a k.succ) ⊆ Ico (0 : ℝ) 1 := fun _ hx ↦
  ⟨(h.breakpoint_mem_Icc k.castSucc).1.trans hx.1, hx.2.trans_le (h.breakpoint_mem_Icc k.succ).2⟩
lemma pairwise_disjoint_Ico (h : IsConstSlopePartitionMap T a s) :
    Pairwise (Function.onFun Disjoint fun k : Fin K ↦ Ico (a k.castSucc) (a k.succ)) := by
  have hlt : ∀ {i j : Fin K}, i < j →
      Disjoint (Ico (a i.castSucc) (a i.succ)) (Ico (a j.castSucc) (a j.succ)) :=
    fun {i j} hij ↦ disjoint_left.mpr fun _ hxi hxj ↦ by
      linarith [h.strictMono_breakpoint.monotone (Fin.succ_le_castSucc_iff.mpr hij), hxi.2, hxj.1]
  exact fun _ _ hij ↦ (lt_or_gt_of_ne hij).elim hlt fun hg ↦ (hlt hg).symm
lemma iUnion_Ico (h : IsConstSlopePartitionMap T a s) :
    (⋃ k : Fin K, Ico (a k.castSucc) (a k.succ)) = Ico (0 : ℝ) 1 := by
  refine Subset.antisymm (iUnion_subset h.branch_Ico_subset_Ico) fun x hx ↦ ?_
  have hcov := biUnion_range_Ico_eq_Ico_of_monotone
    (u := fun r ↦ if hr : r < K + 1 then a ⟨r, hr⟩ else 1) 0 K fun r hr ↦ by
      simp only [zero_add, show r < K + 1 by omega, show r + 1 < K + 1 by omega, dite_true]
      exact (h.strictMono_breakpoint (Nat.lt_succ_self r)).le
  have h0 : (if hr : 0 < K + 1 then a ⟨0, hr⟩ else 1) = 0 := by simp [h.breakpoint_zero]
  have hK : (if hr : 0 + K < K + 1 then a ⟨0 + K, hr⟩ else 1) = 1 := by
    simpa [Fin.last] using h.breakpoint_last
  rw [h0, hK] at hcov
  obtain ⟨r, hr_mem, hxr⟩ := mem_iUnion₂.mp (hcov.symm ▸ hx)
  have hr_lt : r < K := Finset.mem_range.mp hr_mem
  refine mem_iUnion.mpr ⟨⟨r, hr_lt⟩, ?_⟩
  simpa [Fin.castSucc, Fin.succ, show r < K + 1 by omega, show r + 1 < K + 1 by omega] using hxr
/-- Every constant-slope partition map preserves $[0, 1)$. -/
theorem mapsTo_Ico (h : IsConstSlopePartitionMap T a s) :
    MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1) := fun _ hx ↦ by
  obtain ⟨k, hxk⟩ := mem_iUnion.mp (h.iUnion_Ico.symm ▸ hx)
  rw [h.apply_on_branch k hxk]
  exact ⟨mul_nonneg h.slope_pos.le (sub_nonneg.mpr hxk.1),
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hxk.2 _) h.slope_pos).trans_le
      (h.branch_img_le_one k)⟩
/-- Every constant-slope partition map is piecewise strictly monotone with respect to `a`. -/
theorem isPiecewiseMonotoneWith (h : IsConstSlopePartitionMap T a s) :
    IsPiecewiseMonotoneWith T a := by
  rw [isPiecewiseMonotoneWith_iff]
  refine ⟨h.numBranches_pos, h.breakpoint_zero, h.breakpoint_last, h.strictMono_breakpoint,
    h.mapsTo_Ico, fun k ↦ (Continuous.continuousOn (by fun_prop)).congr fun _ hx ↦
      h.apply_on_branch k (openBranch_subset_branchAtom a k hx),
    fun k ↦ Or.inl fun _ hx _ hy hxy ↦ ?_⟩
  rw [h.apply_on_branch k (openBranch_subset_branchAtom a k hx),
    h.apply_on_branch k (openBranch_subset_branchAtom a k hy)]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) h.slope_pos
/-- Every constant-slope partition map is uniformly expanding at rate `s`. -/
theorem isUniformlyExpandingWith (h : IsConstSlopePartitionMap T a s) :
    IsUniformlyExpandingWith T a s := by
  rw [isUniformlyExpandingWith_iff]
  refine ⟨h.isPiecewiseMonotoneWith, h.one_lt_slope, fun k x hx y hy ↦ ?_⟩
  rw [h.apply_on_branch k (openBranch_subset_branchAtom a k hx),
    h.apply_on_branch k (openBranch_subset_branchAtom a k hy),
    show s * (x - a k.castSucc) - s * (y - a k.castSucc) = s * (x - y) by ring,
    abs_mul, abs_of_pos h.slope_pos]
/-- Closure of the family $\mathcal{I}$ under composition (`Lem : CompositionPiecewiseLinear`):
the composition of two constant-slope partition maps with slopes `s` and `t` is a constant-slope
partition map with slope `t * s`. -/
theorem exists_comp {S : ℝ → ℝ} {L : ℕ} {b : Fin (L + 1) → ℝ} {t : ℝ}
    (hS : IsConstSlopePartitionMap S a s) (hT : IsConstSlopePartitionMap T b t) :
    ∃ (M : ℕ) (c : Fin (M + 1) → ℝ), IsConstSlopePartitionMap (T ∘ S) c (t * s) := by
  classical
  have hs0 : 0 < s := hS.slope_pos
  let P : Finset ℝ :=
    (Finset.univ.image a) ∪ Finset.univ.biUnion fun k : Fin K ↦
      (Finset.univ.filter fun ℓ : Fin (L + 1) ↦ a k.castSucc + b ℓ / s < a k.succ).image
        fun ℓ ↦ a k.castSucc + b ℓ / s
  have ha_mem : ∀ j, a j ∈ P := fun j ↦
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have h0P : (0 : ℝ) ∈ P := hS.breakpoint_zero ▸ ha_mem 0
  have h1P : (1 : ℝ) ∈ P := hS.breakpoint_last ▸ ha_mem (Fin.last K)
  have hP_Icc : ∀ x ∈ P, x ∈ Icc (0 : ℝ) 1 := fun _ hx ↦ by
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1; exact hS.breakpoint_mem_Icc j
    · obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx2
      obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hxk
      exact ⟨add_nonneg (hS.breakpoint_mem_Icc k.castSucc).1
        (div_nonneg (hT.breakpoint_mem_Icc ℓ).1 hs0.le),
        (Finset.mem_filter.mp hℓ).2.le.trans (hS.breakpoint_mem_Icc k.succ).2⟩
  have hcard : 2 ≤ P.card := Finset.one_lt_card.mpr ⟨0, h0P, 1, h1P, by norm_num⟩
  let M : ℕ := P.card - 1
  let e : Fin (M + 1) ≃o P := P.orderIsoOfFin (by omega)
  let c : Fin (M + 1) → ℝ := fun i ↦ (e i : ℝ)
  have hc_mono : StrictMono c := fun _ _ hij ↦ Subtype.coe_lt_coe.mpr (e.strictMono hij)
  have hc0 : c 0 = 0 := le_antisymm
    ((Subtype.coe_le_coe.mpr (e.monotone (Fin.zero_le (e.symm ⟨0, h0P⟩)))).trans_eq (by simp))
    (hP_Icc _ (e 0).2).1
  have hcM : c (Fin.last M) = 1 := le_antisymm (hP_Icc _ (e (Fin.last M)).2).2
    ((by simp : (1 : ℝ) = e (e.symm ⟨1, h1P⟩)).trans_le
      (Subtype.coe_le_coe.mpr (e.monotone (Fin.le_last _))))
  have hno_between : ∀ (m : Fin M) {z : ℝ}, z ∈ P → c m.castSucc < z → c m.succ ≤ z :=
    fun m z hz hlt ↦ by
      have hlt_idx : m.castSucc < e.symm ⟨z, hz⟩ := by
        rw [← e.lt_iff_lt, e.apply_symm_apply]; exact Subtype.mk_lt_mk.mpr hlt
      have hle_idx : m.succ ≤ e.symm ⟨z, hz⟩ := by
        rw [Fin.le_iff_val_le_val, Fin.val_succ]; exact Nat.succ_le_of_lt (Fin.lt_def.mp hlt_idx)
      exact Subtype.coe_le_coe.mpr (by simpa only [e.apply_symm_apply] using e.monotone hle_idx)
  have hbranch : ∀ m : Fin M, ∃ (k : Fin K) (ℓ : Fin L),
      c m.castSucc = a k.castSucc + b ℓ.castSucc / s ∧
      c m.succ ≤ a k.succ ∧ c m.succ ≤ a k.castSucc + b ℓ.succ / s := fun m ↦ by
    have hm_Ico : c m.castSucc ∈ Ico (0 : ℝ) 1 :=
      ⟨hc0 ▸ hc_mono.monotone (Fin.zero_le _), hcM ▸ hc_mono (Fin.castSucc_lt_last m)⟩
    obtain ⟨k, hmk⟩ := mem_iUnion.mp (hS.iUnion_Ico.symm ▸ hm_Ico)
    have hm_le_ak : c m.succ ≤ a k.succ := hno_between m (ha_mem k.succ) hmk.2
    obtain ⟨ℓ, hℓ⟩ := mem_iUnion.mp (hT.iUnion_Ico.symm ▸ hS.mapsTo_Ico hm_Ico)
    have hSy_eq : S (c m.castSucc) = b ℓ.castSucc := by
      rw [hS.apply_on_branch k hmk] at hℓ ⊢
      rcases Finset.mem_union.mp (e m.castSucc).2 with hx1 | hx2
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx1
        have hjk : j = k.castSucc := le_antisymm
          (Fin.le_castSucc_iff.mpr (hS.strictMono_breakpoint.lt_iff_lt.mp (hj.symm ▸ hmk.2)))
          (hS.strictMono_breakpoint.le_iff_le.mp (hj.symm ▸ hmk.1))
        have h0 : s * (c m.castSucc - a k.castSucc) = 0 := by
          change s * ((e m.castSucc : ℝ) - a k.castSucc) = 0; rw [← hj, hjk, sub_self, mul_zero]
        rw [h0] at hℓ ⊢
        have hℓ0 : ℓ.castSucc = 0 := le_antisymm
          (hT.strictMono_breakpoint.le_iff_le.mp (hT.breakpoint_zero.symm ▸ hℓ.1)) (Fin.zero_le _)
        rw [hℓ0, hT.breakpoint_zero]
      · obtain ⟨k', _, hxk'⟩ := Finset.mem_biUnion.mp hx2
        obtain ⟨r, hr, hr_eq⟩ := Finset.mem_image.mp hxk'
        have hm_k' : c m.castSucc ∈ Ico (a k'.castSucc) (a k'.succ) := by
          change (e m.castSucc : ℝ) ∈ _; rw [← hr_eq]
          exact ⟨le_add_of_nonneg_right (div_nonneg (hT.breakpoint_mem_Icc r).1 hs0.le),
            (Finset.mem_filter.mp hr).2⟩
        have hkk' : k' = k := by_contra fun hne ↦
          disjoint_left.mp (hS.pairwise_disjoint_Ico hne) hm_k' hmk
        subst hkk'
        have hval : s * (c m.castSucc - a k'.castSucc) = b r := by
          change s * ((e m.castSucc : ℝ) - a k'.castSucc) = b r
          rw [← hr_eq, add_sub_cancel_left, mul_div_cancel₀ _ hs0.ne']
        rw [hval] at hℓ ⊢
        rw [le_antisymm (Fin.le_castSucc_iff.mpr (hT.strictMono_breakpoint.lt_iff_lt.mp hℓ.2))
          (hT.strictMono_breakpoint.le_iff_le.mp hℓ.1)]
    have hcm_eq : c m.castSucc = a k.castSucc + b ℓ.castSucc / s := by
      rw [hS.apply_on_branch k hmk] at hSy_eq
      linarith [(eq_div_iff hs0.ne').mpr (show (c m.castSucc - a k.castSucc) * s = b ℓ.castSucc
        by linarith)]
    refine ⟨k, ℓ, hcm_eq, hm_le_ak, ?_⟩
    by_cases hlt : a k.castSucc + b ℓ.succ / s < a k.succ
    · refine hno_between m (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
        Finset.mem_image.mpr ⟨ℓ.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩⟩)) ?_
      linarith [div_lt_div_of_pos_right (hT.strictMono_breakpoint ℓ.castSucc_lt_succ) hs0]
    · exact hm_le_ak.trans (not_lt.mp hlt)
  refine ⟨M, c, by omega, by nlinarith [hT.one_lt_slope, hS.one_lt_slope], hc0, hcM, hc_mono,
    fun m ↦ ?_, fun m x hx ↦ ?_⟩
  · obtain ⟨k, ℓ, hcm, _, hle⟩ := hbranch m
    calc c m.succ - c m.castSucc ≤ (b ℓ.succ - b ℓ.castSucc) / s := by rw [sub_div]; linarith
      _ ≤ (1 / t) / s := div_le_div_of_nonneg_right (hT.branch_len_le ℓ) hs0.le
      _ = 1 / (t * s) := by rw [div_div]
  · obtain ⟨k, ℓ, hcm, hle_ak, hle_bl⟩ := hbranch m
    have hxk : x ∈ Ico (a k.castSucc) (a k.succ) :=
      ⟨(le_add_of_nonneg_right (div_nonneg (hT.breakpoint_mem_Icc ℓ.castSucc).1 hs0.le)).trans
        (hcm ▸ hx.1), hx.2.trans_le hle_ak⟩
    have hSx : S x = s * (x - a k.castSucc) := hS.apply_on_branch k hxk
    have hSx_mem : S x ∈ Ico (b ℓ.castSucc) (b ℓ.succ) := by
      rw [hSx]
      exact ⟨by have h1 := mul_le_mul_of_nonneg_left (show b ℓ.castSucc / s ≤ x - a k.castSucc
            by linarith [hx.1]) hs0.le; rwa [mul_div_cancel₀ _ hs0.ne'] at h1,
        by have h1 := mul_lt_mul_of_pos_left (show x - a k.castSucc < b ℓ.succ / s
            by linarith [hx.2]) hs0; rwa [mul_div_cancel₀ _ hs0.ne'] at h1⟩
    change T (S x) = (t * s) * (x - c m.castSucc)
    rw [hT.apply_on_branch ℓ hSx_mem, hSx, hcm]
    linear_combination t * mul_div_cancel₀ (b ℓ.castSucc) hs0.ne'
end IsConstSlopePartitionMap

/-- For every $\beta > 1$, `betaMap β` belongs to the family $\mathcal{I}$ with breakpoint tuple
`betaBreakpoint β` and slope `β`. -/
theorem isConstSlopePartitionMap_betaMap {β : ℝ} (hβ : 1 < β) :
    IsConstSlopePartitionMap (betaMap β) (betaBreakpoint β) β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hpm := isPiecewiseMonotoneWith_betaMap hβ0
  rw [isConstSlopePartitionMap_iff]
  refine ⟨hpm.numBranches_pos, hβ, hpm.breakpoint_zero, hpm.breakpoint_last,
    hpm.strictMono_breakpoint, fun k ↦ ?_, fun k x hx ↦ ?_⟩
  · rw [betaBreakpoint_apply, betaBreakpoint_apply]
    simp only [Fin.val_castSucc, k.2, ↓reduceIte, Fin.val_succ]
    split_ifs with hk1
    · push_cast; ring_nf; exact le_rfl
    · have hdiv : 1 ≤ ((k.1 : ℝ) + 1) / β :=
        (one_le_div hβ0).mpr (by exact_mod_cast Nat.ceil_le.mp (not_lt.mp hk1))
      linarith [show ((k.1 : ℝ) + 1) / β - (k.1 : ℝ) / β = 1 / β by ring]
  · have hxbr : x ∈ betaBranch β k.1 := by
      rw [← branchAtom_betaBreakpoint hβ0 k, branchAtom_def]; exact hx
    rw [betaMap_eq_on_betaBranch β k.1 hxbr, betaBreakpoint_apply]
    simp only [Fin.val_castSucc, k.2, ↓reduceIte]; rw [mul_sub, mul_div_cancel₀ _ hβ0.ne']
/-- Existential form of `isConstSlopePartitionMap_betaMap` for $\beta > 1$. -/
theorem exists_isConstSlopePartitionMap_betaMap {β : ℝ} (hβ : 1 < β) :
    ∃ (K : ℕ) (a : Fin (K + 1) → ℝ), IsConstSlopePartitionMap (betaMap β) a β :=
  ⟨Nat.ceil β, betaBreakpoint β, isConstSlopePartitionMap_betaMap hβ⟩
/-- For $n \ge 1$ and $\beta_k > 1$, `seqGreedyCompose β n` belongs to $\mathcal{I}$ with slope
`baseProd β 0 n`. -/
theorem exists_isConstSlopePartitionMap_seqGreedyCompose {β : ℕ → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hβ : ∀ k < n, 1 < β k) :
    ∃ (K : ℕ) (a : Fin (K + 1) → ℝ),
      IsConstSlopePartitionMap (seqGreedyCompose β n) a (baseProd β 0 n) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨K, a, ha⟩ := exists_isConstSlopePartitionMap_betaMap (hβ 0 Nat.zero_lt_one)
      have hfun : seqGreedyCompose β 1 = betaMap (β 0) := funext fun x ↦ by
        simp [seqGreedyCompose_succ, seqGreedyCompose_zero]
      have hprod : baseProd β 0 1 = β 0 := by simp [baseProd_zero_succ, baseWeight_zero]
      exact ⟨K, a, by rwa [hfun, hprod]⟩
    · obtain ⟨_, _, h₁⟩ := ih hm (fun k hk ↦ hβ k (Nat.lt_succ_of_lt hk))
      obtain ⟨_, _, h₂⟩ := exists_isConstSlopePartitionMap_betaMap (hβ m (Nat.lt_succ_self m))
      obtain ⟨M, c, hc⟩ := h₁.exists_comp h₂
      have hfun : seqGreedyCompose β (m + 1) = betaMap (β m) ∘ seqGreedyCompose β m :=
        funext fun _ ↦ seqGreedyCompose_succ β m _
      have hprod : baseProd β 0 (m + 1) = β m * baseProd β 0 m := by
        rw [baseProd_succ_right _ (Nat.zero_le m), mul_comm]
      exact ⟨M, c, by rwa [hfun, hprod]⟩
/-- On $[0, 1 / (\beta_0 \cdots \beta_{n-1}))$, `seqGreedyCompose β n` acts by multiplication by
`baseProd β 0 n`. -/
theorem seqGreedyCompose_eq_mul_on_first_branch {β : ℕ → ℝ} {n : ℕ}
    (hβ : ∀ k < n, 1 < β k) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (1 / baseProd β 0 n)) :
    seqGreedyCompose β n x = baseProd β 0 n * x := by
  induction n with
  | zero => simp [seqGreedyCompose_zero, baseProd_self]
  | succ m ih =>
    have hm1 : 1 < β m := hβ m (Nat.lt_succ_self m)
    have hp : 0 < baseProd β 0 m := Finset.prod_pos fun k hk ↦
      zero_lt_one.trans (hβ k (by rw [Finset.mem_Ico] at hk; omega))
    have hprod := baseProd_succ_right β (Nat.zero_le m)
    have hp1 : 0 < baseProd β 0 (m + 1) := hprod ▸ mul_pos hp (zero_lt_one.trans hm1)
    have hle : baseProd β 0 m ≤ baseProd β 0 (m + 1) :=
      hprod ▸ le_mul_of_one_le_right hp.le hm1.le
    rw [seqGreedyCompose_succ, ih (fun k hk ↦ hβ k (Nat.lt_succ_of_lt hk))
      ⟨hx.1, hx.2.trans_le (one_div_le_one_div_of_le hp hle)⟩, betaMap_apply,
      show β m * (baseProd β 0 m * x) = baseProd β 0 (m + 1) * x by rw [hprod]; ring,
      Int.fract_eq_self]
    have hlt := mul_lt_mul_of_pos_left hx.2 hp1
    rw [mul_one_div_cancel hp1.ne'] at hlt
    exact ⟨mul_nonneg hp1.le hx.1, hlt⟩
/-- Positive witness: `betaMap 2` is a constant-slope partition map with slope `2`. -/
theorem isConstSlopePartitionMap_betaMap_two :
    IsConstSlopePartitionMap (betaMap 2) (betaBreakpoint 2) 2 :=
  isConstSlopePartitionMap_betaMap one_lt_two
/-- Negative witness: `id : ℝ → ℝ` fails `IsConstSlopePartitionMap` for every partition and
slope. -/
theorem not_isConstSlopePartitionMap_id {K : ℕ} (a : Fin (K + 1) → ℝ) (s : ℝ) :
    ¬ IsConstSlopePartitionMap id a s := fun h ↦ by
  let k0 : Fin K := ⟨0, h.numBranches_pos⟩
  have hlt := h.strictMono_breakpoint k0.castSucc_lt_succ
  have ha0 : a k0.castSucc = 0 := h.breakpoint_zero
  have heq := h.apply_on_branch k0 (x := a k0.succ / 2) ⟨by linarith, by linarith⟩
  simp only [id_eq, ha0, sub_zero] at heq; nlinarith [h.one_lt_slope]
end ConstSlopePartitionMaps

section GoraDensityFormula
open Filter Function MeasureTheory Set
open scoped Topology
/-- Index set of not-onto branches of `(a, s)`, i.e., branches with $s (a_{k+1} - a_k) < 1$. -/
noncomputable def notOntoBranchSet {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ) : Finset (Fin M) :=
  Finset.univ.filter fun k ↦ s * (a k.succ - a k.castSucc) < 1
lemma notOntoBranchSet_def {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ) :
    notOntoBranchSet a s = Finset.univ.filter fun k ↦ s * (a k.succ - a k.castSucc) < 1 := rfl
@[simp, grind =] lemma mem_notOntoBranchSet_iff {M : ℕ} {a : Fin (M + 1) → ℝ} {s : ℝ} {k : Fin M} :
    k ∈ notOntoBranchSet a s ↔ s * (a k.succ - a k.castSucc) < 1 := by simp [notOntoBranchSet]
/-- Increasing enumeration of the not-onto branch indices `notOntoBranchSet a s`. -/
noncomputable def notOntoBranch {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ) :
    Fin (notOntoBranchSet a s).card ↪o Fin M :=
  (notOntoBranchSet a s).orderEmbOfFin rfl
lemma notOntoBranch_def {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ) :
    notOntoBranch a s = (notOntoBranchSet a s).orderEmbOfFin rfl := rfl
lemma notOntoBranch_mem {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ)
    (j : Fin (notOntoBranchSet a s).card) : notOntoBranch a s j ∈ notOntoBranchSet a s :=
  Finset.orderEmbOfFin_mem (notOntoBranchSet a s) rfl j
private lemma exists_notOntoBranch_eq {M : ℕ} {a : Fin (M + 1) → ℝ} {s : ℝ} {k : Fin M}
    (hk : k ∈ notOntoBranchSet a s) :
    ∃ j : Fin (notOntoBranchSet a s).card, notOntoBranch a s j = k := by
  have hk' : k ∈ Set.range (notOntoBranch a s) := by
    rw [notOntoBranch_def, Finset.range_orderEmbOfFin]; exact hk
  exact hk'
lemma notOntoBranch_img_lt_one {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ)
    (j : Fin (notOntoBranchSet a s).card) :
    s * (a (notOntoBranch a s j).succ - a (notOntoBranch a s j).castSucc) < 1 :=
  mem_notOntoBranchSet_iff.mp (notOntoBranch_mem a s j)
/-- Right-hand endpoint $c_j = a_{k_j + 1}$ of the $j$-th not-onto branch. -/
noncomputable def notOntoEndpoint {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ)
    (j : Fin (notOntoBranchSet a s).card) : ℝ := a (notOntoBranch a s j).succ
lemma notOntoEndpoint_def {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ) :
    notOntoEndpoint a s = fun j ↦ a (notOntoBranch a s j).succ := rfl
@[simp, grind =] lemma notOntoEndpoint_apply {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ)
    (j : Fin (notOntoBranchSet a s).card) :
    notOntoEndpoint a s j = a (notOntoBranch a s j).succ := rfl
/-- Left-limit modified transformation $T$ from Góra's formula: equals the left limit
$s(a_{k_j + 1} - a_{k_j})$ at each not-onto endpoint $c_j$, and coincides with `F` elsewhere. -/
noncomputable def goraMap (F : ℝ → ℝ) {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ j : Fin (notOntoBranchSet a s).card, x = notOntoEndpoint a s j then
    s * (a (notOntoBranch a s h.choose).succ - a (notOntoBranch a s h.choose).castSucc)
  else F x
lemma goraMap_def (F : ℝ → ℝ) {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ) (x : ℝ) :
    goraMap F a s x = (by
      classical
      exact if h : ∃ j : Fin (notOntoBranchSet a s).card, x = notOntoEndpoint a s j then
        s * (a (notOntoBranch a s h.choose).succ - a (notOntoBranch a s h.choose).castSucc)
      else F x) := rfl
/-- Góra's $K \times K$ matrix $S_{i, j} = \sum_{m=1}^{\infty} \delta(T^m(c_i) > c_j) / s^m$. -/
noncomputable def goraMatrix (F : ℝ → ℝ) {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ) :
    Matrix (Fin (notOntoBranchSet a s).card) (Fin (notOntoBranchSet a s).card) ℝ :=
  Matrix.of fun i j ↦
    ∑' m : ℕ, (if notOntoEndpoint a s j < (goraMap F a s)^[m + 1] (notOntoEndpoint a s i)
      then (1 : ℝ) else 0) / s ^ (m + 1)
lemma goraMatrix_def (F : ℝ → ℝ) {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ) :
    goraMatrix F a s = Matrix.of fun i j ↦
      ∑' m : ℕ, (if notOntoEndpoint a s j < (goraMap F a s)^[m + 1] (notOntoEndpoint a s i)
        then (1 : ℝ) else 0) / s ^ (m + 1) := rfl
@[simp, grind =] lemma goraMatrix_apply (F : ℝ → ℝ) {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ)
    (i j : Fin (notOntoBranchSet a s).card) :
    goraMatrix F a s i j =
      ∑' m : ℕ, (if notOntoEndpoint a s j < (goraMap F a s)^[m + 1] (notOntoEndpoint a s i)
        then (1 : ℝ) else 0) / s ^ (m + 1) := rfl
/-- For a finite square real matrix `S`, $1$ is not an eigenvalue of `Matrix.toLin' S` iff
`-S + 1` is an invertible matrix (`IsUnit (-S + 1)`). -/
theorem not_hasEigenvalue_one_iff_isUnit {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) :
    ¬ Module.End.HasEigenvalue (Matrix.toLin' S) 1 ↔ IsUnit (-S + 1) := by
  have hlin : Matrix.toLin' S - (1 : ℝ) • (1 : Module.End ℝ (Fin K → ℝ)) =
      -Matrix.toLin' (-S + 1) := by ext v i; simp [Matrix.toLin'_apply]; ring
  have hker : LinearMap.ker (Matrix.toLin' S - (1 : ℝ) • (1 : Module.End ℝ (Fin K → ℝ))) =
      LinearMap.ker (Matrix.toLin' (-S + 1)) := by rw [hlin, LinearMap.ker_neg]
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, not_not, hker, LinearMap.ker_eq_bot]
  refine ⟨fun hinj ↦ ?_, fun hu v w hvw ↦ ?_⟩
  · let e := LinearEquiv.ofBijective (Matrix.toLin' (-S + 1))
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    refine isUnit_iff_exists_inv.mpr ⟨Matrix.toLin'.symm e.symm.toLinearMap, ?_⟩
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, LinearEquiv.apply_symm_apply, Matrix.toLin'_one]
    exact LinearMap.ext e.apply_symm_apply
  · obtain ⟨B, hB⟩ := isUnit_iff_exists_inv'.mp hu
    simpa only [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hB, Matrix.toLin'_one,
      LinearMap.id_apply] using congr_arg (Matrix.toLin' B) hvw
/-- Góra's weight vector $d = (1, \dots, 1) (-S + I)^{-1}$. -/
noncomputable def goraWeights (F : ℝ → ℝ) {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ) :
    Fin (notOntoBranchSet a s).card → ℝ :=
  Matrix.vecMul (fun _ ↦ (1 : ℝ)) (-goraMatrix F a s + 1)⁻¹
lemma goraWeights_def (F : ℝ → ℝ) {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ) :
    goraWeights F a s = Matrix.vecMul (fun _ ↦ (1 : ℝ)) (-goraMatrix F a s + 1)⁻¹ := rfl
/-- Góra's unnormalized invariant density candidate
$h(x) = 1 + \sum_{j=1}^K d_j \sum_{m=1}^{\infty} \chi_{[0, T^m(c_j)]}(x) / s^m$. -/
noncomputable def goraUnnormDensity (F : ℝ → ℝ) {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ)
    (x : ℝ) : ℝ :=
  1 + ∑ j : Fin (notOntoBranchSet a s).card, goraWeights F a s j *
    ∑' m : ℕ, ((Icc (0 : ℝ) ((goraMap F a s)^[m + 1] (notOntoEndpoint a s j))).indicator
      (fun _ ↦ (1 : ℝ)) x) / s ^ (m + 1)
lemma goraUnnormDensity_def (F : ℝ → ℝ) {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ) (x : ℝ) :
    goraUnnormDensity F a s x =
      1 + ∑ j : Fin (notOntoBranchSet a s).card, goraWeights F a s j *
        ∑' m : ℕ, ((Icc (0 : ℝ) ((goraMap F a s)^[m + 1] (notOntoEndpoint a s j))).indicator
          (fun _ ↦ (1 : ℝ)) x) / s ^ (m + 1) := rfl
/-- Perron–Frobenius transfer operator associated with a constant-slope partition `(a, s)`. -/
noncomputable def constSlopePF {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  s⁻¹ * ∑ k : Fin M,
    (Ico (0 : ℝ) (s * (a k.succ - a k.castSucc))).indicator
      (fun t ↦ f (a k.castSucc + t / s)) x
lemma constSlopePF_def {M : ℕ} (a : Fin (M + 1) → ℝ) (s : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    constSlopePF a s f x = s⁻¹ * ∑ k : Fin M,
      (Ico (0 : ℝ) (s * (a k.succ - a k.castSucc))).indicator
        (fun t ↦ f (a k.castSucc + t / s)) x := rfl
private lemma indicator_one_bounds (A : Set ℝ) (x : ℝ) :
    0 ≤ A.indicator (fun _ ↦ (1 : ℝ)) x ∧ A.indicator (fun _ ↦ (1 : ℝ)) x ≤ 1 := by
  by_cases hx : x ∈ A <;> [rw [indicator_of_mem hx]; rw [indicator_of_notMem hx]] <;> norm_num
private lemma summable_inv_pow_succ {s : ℝ} (hs : 1 < s) :
    Summable fun m : ℕ ↦ (1 : ℝ) / s ^ (m + 1) :=
  ((summable_geometric_of_lt_one (by positivity)
    ((div_lt_one (zero_lt_one.trans hs)).mpr hs)).mul_left (1 / s)).congr
    fun _ ↦ by rw [pow_succ', one_div_pow, one_div_mul_one_div]
private lemma tsum_inv_pow_succ {s : ℝ} (hs : 1 < s) :
    (∑' m : ℕ, (1 : ℝ) / s ^ (m + 1)) = (s - 1)⁻¹ := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hEq : (fun m : ℕ ↦ (1 : ℝ) / s ^ (m + 1)) = fun m ↦ (1 / s) * (1 / s) ^ m :=
    funext fun _ ↦ by rw [pow_succ', one_div_pow, one_div_mul_one_div]
  rw [hEq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) ((div_lt_one hs0).mpr hs)]
  field_simp [hs0.ne', (sub_pos.mpr hs).ne']

section GoraAnalysis
variable {F : ℝ → ℝ} {M : ℕ} {a : Fin (M + 1) → ℝ} {s : ℝ}
/-- When `hF : IsConstSlopePartitionMap F a s`, the not-onto endpoints are strictly increasing. -/
lemma strictMono_notOntoEndpoint (hF : IsConstSlopePartitionMap F a s) :
    StrictMono (notOntoEndpoint a s) :=
  fun _ _ hij ↦
    hF.strictMono_breakpoint (Fin.succ_lt_succ_iff.mpr ((notOntoBranch a s).strictMono hij))
/-- Every not-onto endpoint lies in $(0, 1]$. -/
lemma notOntoEndpoint_mem_Ioc (hF : IsConstSlopePartitionMap F a s)
    (j : Fin (notOntoBranchSet a s).card) : notOntoEndpoint a s j ∈ Ioc (0 : ℝ) 1 :=
  ⟨hF.breakpoint_zero ▸ hF.strictMono_breakpoint (Fin.succ_pos _),
   hF.breakpoint_last ▸ hF.strictMono_breakpoint.monotone (Fin.le_last _)⟩
lemma goraMap_notOntoEndpoint (hF : IsConstSlopePartitionMap F a s)
    (j : Fin (notOntoBranchSet a s).card) :
    goraMap F a s (notOntoEndpoint a s j) =
      s * (a (notOntoBranch a s j).succ - a (notOntoBranch a s j).castSucc) := by
  classical
  have hex : ∃ j', notOntoEndpoint a s j = notOntoEndpoint a s j' := ⟨j, rfl⟩
  rw [goraMap_def, dite_eq_left_of_eq_true (eq_true hex),
    (strictMono_notOntoEndpoint hF).injective hex.choose_spec.symm]
lemma goraMap_of_ne_notOntoEndpoint {x : ℝ}
    (hx : ∀ j : Fin (notOntoBranchSet a s).card, x ≠ notOntoEndpoint a s j) :
    goraMap F a s x = F x := by
  classical
  have hno : ¬ ∃ j, x = notOntoEndpoint a s j := fun ⟨j, hj⟩ ↦ hx j hj
  rw [goraMap_def, dite_eq_right_of_eq_false (eq_false hno)]
/-- At each not-onto endpoint $c_j$, `goraMap F a s c_j` equals the left-hand limit
$\lim_{x \to c_j^-} F(x)$. -/
theorem tendsto_goraMap_notOntoEndpoint (hF : IsConstSlopePartitionMap F a s)
    (j : Fin (notOntoBranchSet a s).card) :
    Tendsto F (𝓝[<] notOntoEndpoint a s j) (𝓝 (goraMap F a s (notOntoEndpoint a s j))) := by
  rw [goraMap_notOntoEndpoint hF j]
  let k := notOntoBranch a s j
  have hcont : Continuous fun x : ℝ ↦ s * (x - a k.castSucc) := by fun_prop
  exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo (a k.castSucc) (a k.succ),
      Ioo_mem_nhdsLT (hF.strictMono_breakpoint k.castSucc_lt_succ),
      fun _ hx ↦ (hF.apply_on_branch k (Ioo_subset_Ico_self hx)).symm⟩)
lemma mapsTo_goraMap_Ico (hF : IsConstSlopePartitionMap F a s) :
    MapsTo (goraMap F a s) (Ico (0 : ℝ) 1) (Ico 0 1) := fun x hx ↦ by
  by_cases h : ∃ j : Fin (notOntoBranchSet a s).card, x = notOntoEndpoint a s j
  · obtain ⟨j, rfl⟩ := h; rw [goraMap_notOntoEndpoint hF j]
    exact ⟨(hF.branch_img_pos (notOntoBranch a s j)).le, notOntoBranch_img_lt_one a s j⟩
  · push Not at h; rw [goraMap_of_ne_notOntoEndpoint h]; exact hF.mapsTo_Ico hx
/-- Every positive iterate of a not-onto endpoint under `goraMap F a s` lies in $[0, 1)$. -/
theorem goraMap_iterate_notOntoEndpoint_mem_Ico (hF : IsConstSlopePartitionMap F a s)
    (j : Fin (notOntoBranchSet a s).card) {m : ℕ} (hm : 1 ≤ m) :
    (goraMap F a s)^[m] (notOntoEndpoint a s j) ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Function.iterate_succ_apply]
  have h1 : goraMap F a s (notOntoEndpoint a s j) ∈ Ico (0 : ℝ) 1 := by
    rw [goraMap_notOntoEndpoint hF j]
    exact ⟨(hF.branch_img_pos (notOntoBranch a s j)).le, notOntoBranch_img_lt_one a s j⟩
  exact ((mapsTo_goraMap_Ico hF).iterate r) h1
private lemma summable_goraBranchTerm (hs : 1 < s)
    (j : Fin (notOntoBranchSet a s).card) (x : ℝ) :
    Summable fun m : ℕ ↦
      ((Icc (0 : ℝ) ((goraMap F a s)^[m + 1] (notOntoEndpoint a s j))).indicator
        (fun _ ↦ (1 : ℝ)) x) / s ^ (m + 1) :=
  .of_nonneg_of_le (fun _ ↦ div_nonneg (indicator_one_bounds _ x).1
      (pow_nonneg (zero_lt_one.trans hs).le _))
    (fun _ ↦ div_le_div_of_nonneg_right (indicator_one_bounds _ x).2
      (pow_nonneg (zero_lt_one.trans hs).le _)) (summable_inv_pow_succ hs)
/-- `goraUnnormDensity F a s` is Borel measurable whenever `1 < s`. -/
theorem measurable_goraUnnormDensity (hs : 1 < s) : Measurable (goraUnnormDensity F a s) :=
  measurable_const.add (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
    (measurable_of_tendsto_metrizable
      (fun _ ↦ Finset.measurable_sum _ fun _ _ ↦
        (measurable_const.indicator measurableSet_Icc).div_const _)
      (tendsto_pi_nhds.mpr fun x ↦ (summable_goraBranchTerm hs j x).hasSum.tendsto_sum_nat)))
/-- `goraUnnormDensity F a s` is uniformly bounded on $\mathbb{R}$ whenever `1 < s`. -/
theorem exists_abs_goraUnnormDensity_le (hs : 1 < s) :
    ∃ C : ℝ, ∀ x : ℝ, |goraUnnormDensity F a s x| ≤ C := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  refine ⟨1 + (∑ j : Fin (notOntoBranchSet a s).card, |goraWeights F a s j|) * (s - 1)⁻¹,
    fun x ↦ ?_⟩
  rw [goraUnnormDensity_def]
  have hsum_le : |∑ j : Fin (notOntoBranchSet a s).card, goraWeights F a s j *
      ∑' m : ℕ, ((Icc (0 : ℝ) ((goraMap F a s)^[m + 1] (notOntoEndpoint a s j))).indicator
        (fun _ ↦ (1 : ℝ)) x) / s ^ (m + 1)| ≤
      (∑ j : Fin (notOntoBranchSet a s).card, |goraWeights F a s j|) * (s - 1)⁻¹ :=
    calc _ ≤ ∑ j : Fin (notOntoBranchSet a s).card, |goraWeights F a s j * _| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (notOntoBranchSet a s).card, |goraWeights F a s j| * (s - 1)⁻¹ :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_of_nonneg (tsum_nonneg fun _ ↦ div_nonneg (indicator_one_bounds _ x).1
            (pow_nonneg hs0.le _)), ← tsum_inv_pow_succ hs]
          exact (summable_goraBranchTerm hs j x).tsum_le_tsum
            (fun _ ↦ div_le_div_of_nonneg_right (indicator_one_bounds _ x).2 (pow_nonneg hs0.le _))
            (summable_inv_pow_succ hs)
      _ = _ := (Finset.sum_mul _ _ _).symm
  calc |1 + ∑ j, goraWeights F a s j * _| ≤ |1| + |∑ j, goraWeights F a s j * _| := abs_add_le _ _
    _ ≤ _ := by rw [abs_one]; linarith
/-- `goraUnnormDensity F a s` is Lebesgue integrable on $[0, 1)$ whenever `1 < s`. -/
theorem integrableOn_goraUnnormDensity_Ico (hs : 1 < s) :
    IntegrableOn (goraUnnormDensity F a s) (Ico (0 : ℝ) 1) volume := by
  obtain ⟨C, hC⟩ := exists_abs_goraUnnormDensity_le (F := F) (a := a) hs
  exact (integrableOn_const (C := C) (hs := by simp) (hC := by simp)).mono'
    (measurable_goraUnnormDensity hs).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
/-- Near the right endpoint $1$, `goraUnnormDensity F a s` is bounded below by $1 / 2$ on some
nonempty open interval $(r, 1)$ with $r \in [0, 1)$. -/
theorem exists_Ioo_half_le_goraUnnormDensity (hF : IsConstSlopePartitionMap F a s) :
    ∃ r ∈ Ico (0 : ℝ) 1, ∀ x ∈ Ioo r 1, (1 : ℝ) / 2 ≤ goraUnnormDensity F a s x := by
  have hs := hF.one_lt_slope; have hs0 := hF.slope_pos; have hsub := sub_pos.mpr hs
  let T := goraMap F a s; let c := notOntoEndpoint a s
  let W : ℝ := ∑ j : Fin (notOntoBranchSet a s).card, |goraWeights F a s j|
  have hlim : Tendsto (fun N : ℕ ↦ W / (s ^ N * (s - 1))) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := W / (s - 1))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hs0).mpr hs))
    rw [mul_zero] at h1
    exact h1.congr fun N ↦ by rw [one_div_pow]; field_simp [hsub.ne', (pow_pos hs0 N).ne']
  obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  let S : Finset ℝ := insert 0 ((Finset.univ ×ˢ Finset.range N).image
    fun p : Fin (notOntoBranchSet a s).card × ℕ ↦ T^[p.2 + 1] (c p.1))
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  let r : ℝ := S.max' hSne
  have hr1 : r < 1 := (Finset.max'_lt_iff S hSne).mpr fun _ hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact zero_lt_one
    · obtain ⟨⟨j, m⟩, _, rfl⟩ := Finset.mem_image.mp hy'
      exact (goraMap_iterate_notOntoEndpoint_mem_Ico hF j (Nat.succ_pos m)).2
  refine ⟨r, ⟨Finset.le_max' S 0 (Finset.mem_insert_self _ _), hr1⟩, fun x hx ↦ ?_⟩
  have htail_le : ∀ j, |∑' m : ℕ, ((Icc (0 : ℝ) (T^[m + 1] (c j))).indicator
      (fun _ ↦ (1 : ℝ)) x) / s ^ (m + 1)| ≤ 1 / (s ^ N * (s - 1)) := fun j ↦ by
    have hsum := summable_goraBranchTerm (F := F) hs j x
    rw [← hsum.sum_add_tsum_nat_add N]
    have hhead : ∑ m ∈ Finset.range N, ((Icc (0 : ℝ) (T^[m + 1] (c j))).indicator
        (fun _ ↦ (1 : ℝ)) x) / s ^ (m + 1) = 0 := Finset.sum_eq_zero fun m hm ↦ by
      have hle_r : T^[m + 1] (c j) ≤ r := Finset.le_max' S _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨(j, m), Finset.mem_product.mpr ⟨Finset.mem_univ j, hm⟩, rfl⟩))
      have hnot : x ∉ Icc (0 : ℝ) (T^[m + 1] (c j)) :=
        fun h ↦ not_lt_of_ge h.2 (hle_r.trans_lt hx.1)
      rw [indicator_of_notMem hnot, zero_div]
    rw [hhead, zero_add]
    have hshift : Summable fun m : ℕ ↦ ((Icc (0 : ℝ) (T^[m + N + 1] (c j))).indicator
        (fun _ ↦ (1 : ℝ)) x) / s ^ (m + N + 1) := by
      simpa only [Nat.add_right_comm] using (summable_nat_add_iff N).mpr hsum
    have htsum_eq : (∑' m : ℕ, (1 : ℝ) / s ^ (m + N + 1)) = 1 / (s ^ N * (s - 1)) := by
      have hfac : (fun m : ℕ ↦ (1 : ℝ) / s ^ (m + N + 1)) =
          fun m ↦ (1 / s ^ N) * ((1 : ℝ) / s ^ (m + 1)) :=
        funext fun m ↦ by rw [show m + N + 1 = N + (m + 1) by omega, pow_add]; ring
      rw [hfac, tsum_mul_left, tsum_inv_pow_succ hs]; field_simp [hsub.ne', (pow_pos hs0 N).ne']
    rw [abs_of_nonneg (tsum_nonneg fun _ ↦ div_nonneg (indicator_one_bounds _ x).1
      (pow_nonneg hs0.le _)), ← htsum_eq]
    exact hshift.tsum_le_tsum
      (fun _ ↦ div_le_div_of_nonneg_right (indicator_one_bounds _ x).2 (pow_nonneg hs0.le _))
      ((summable_inv_pow_succ hs).comp_injective (add_left_injective N))
  have hsum_abs : |∑ j : Fin (notOntoBranchSet a s).card, goraWeights F a s j *
      ∑' m : ℕ, ((Icc (0 : ℝ) (T^[m + 1] (c j))).indicator (fun _ ↦ (1 : ℝ)) x) / s ^ (m + 1)| ≤
      1 / 2 :=
    calc _ ≤ ∑ j, |goraWeights F a s j * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |goraWeights F a s j| * (1 / (s ^ N * (s - 1))) := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (htail_le j) (abs_nonneg _)
      _ = W / (s ^ N * (s - 1)) := by rw [← Finset.sum_mul, mul_one_div]
      _ ≤ 1 / 2 := hN.le
  rw [goraUnnormDensity_def]; linarith [(abs_le.mp hsum_abs).1]
/-- Integral duality for `constSlopePF`: for every Lebesgue-integrable `f` on $[0, 1)$ and
measurable set $B \subseteq \mathbb{R}$,
$\int_B P f \, d\lambda = \int_{F^{-1}(B) \cap [0, 1)} f \, d\lambda$. -/
theorem setIntegral_constSlopePF (hF : IsConstSlopePartitionMap F a s) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico (0 : ℝ) 1) volume) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ x in B, constSlopePF a s f x = ∫ x in F ⁻¹' B ∩ Ico (0 : ℝ) 1, f x := by
  have hs0 := hF.slope_pos
  let L : Fin M → ℝ := fun k ↦ s * (a k.succ - a k.castSucc)
  have hmeas_branch : ∀ k : Fin M, MeasurableSet (F ⁻¹' B ∩ Ico (a k.castSucc) (a k.succ)) :=
    fun k ↦ by
      have heq : F ⁻¹' B ∩ Ico (a k.castSucc) (a k.succ) =
          ((fun x : ℝ ↦ s * (x - a k.castSucc)) ⁻¹' B) ∩ Ico (a k.castSucc) (a k.succ) := by
        ext x; simp only [mem_inter_iff, mem_preimage]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [← hF.apply_on_branch k h2], h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by rwa [hF.apply_on_branch k h2], h2⟩⟩
      rw [heq]; exact (hB.preimage (by fun_prop)).inter measurableSet_Ico
  have hcov : F ⁻¹' B ∩ Ico (0 : ℝ) 1 =
      ⋃ k ∈ (Finset.univ : Finset (Fin M)), F ⁻¹' B ∩ Ico (a k.castSucc) (a k.succ) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_iUnion, Finset.mem_univ]
    rw [← hF.iUnion_Ico]; simp [exists_and_left]
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Fin M)))
      (Disjoint on fun k : Fin M ↦ F ⁻¹' B ∩ Ico (a k.castSucc) (a k.succ)) := fun _ _ _ _ hk ↦
    (hF.pairwise_disjoint_Ico hk).mono inter_subset_right inter_subset_right
  have hint_branch : ∀ k : Fin M,
      IntegrableOn f (F ⁻¹' B ∩ Ico (a k.castSucc) (a k.succ)) volume := fun k ↦
    hf.mono_set (inter_subset_right.trans (hF.branch_Ico_subset_Ico k))
  have hbranch_eq : ∀ k : Fin M,
      IntegrableOn ((Ico (0 : ℝ) (L k)).indicator (fun t ↦ f (a k.castSucc + t / s))) B volume ∧
      s⁻¹ * ∫ t in B, (Ico (0 : ℝ) (L k)).indicator (fun t ↦ f (a k.castSucc + t / s)) t =
        ∫ x in F ⁻¹' B ∩ Ico (a k.castSucc) (a k.succ), f x := fun k ↦ by
    let h : ℝ → ℝ := (F ⁻¹' B ∩ Ico (a k.castSucc) (a k.succ)).indicator f
    have hh_int : Integrable h volume :=
      (integrable_indicator_iff (hmeas_branch k)).mpr (hint_branch k)
    have hcomp_eq : (fun t : ℝ ↦ h (a k.castSucc + t / s)) =
        B.indicator ((Ico (0 : ℝ) (L k)).indicator (fun t ↦ f (a k.castSucc + t / s))) := by
      ext t
      have hmem : a k.castSucc + t / s ∈ Ico (a k.castSucc) (a k.succ) ↔ t ∈ Ico (0 : ℝ) (L k) := by
        simp only [mem_Ico, le_add_iff_nonneg_right, div_nonneg_iff, hs0.le, and_true, L]
        refine ⟨fun ⟨ht0, hlt⟩ ↦ ⟨ht0.elim id fun h' ↦ (not_le_of_gt hs0 h'.2).elim, ?_⟩,
          fun ⟨ht0, hlt⟩ ↦ ⟨Or.inl ht0, ?_⟩⟩
        · have h1 : t / s < a k.succ - a k.castSucc := by linarith
          linarith [(div_lt_iff₀ hs0).mp h1]
        · have h1 : t < (a k.succ - a k.castSucc) * s := by linarith
          linarith [(div_lt_iff₀ hs0).mpr h1]
      by_cases htI : t ∈ Ico (0 : ℝ) (L k)
      · have hxI := hmem.mpr htI
        have hFx : F (a k.castSucc + t / s) = t := by
          rw [hF.apply_on_branch k hxI, add_sub_cancel_left, mul_div_cancel₀ _ hs0.ne']
        by_cases htB : t ∈ B
        · have hxmem : a k.castSucc + t / s ∈ F ⁻¹' B ∩ Ico (a k.castSucc) (a k.succ) :=
            ⟨by simpa [mem_preimage, hFx] using htB, hxI⟩
          simp [h, indicator_of_mem hxmem, indicator_of_mem htB, indicator_of_mem htI]
        · have hxnot : a k.castSucc + t / s ∉ F ⁻¹' B ∩ Ico (a k.castSucc) (a k.succ) :=
            fun hm ↦ htB (by simpa [mem_preimage, hFx] using hm.1)
          simp [h, indicator_of_notMem hxnot, indicator_of_notMem htB]
      · have hxnot : a k.castSucc + t / s ∉ F ⁻¹' B ∩ Ico (a k.castSucc) (a k.succ) :=
          fun hm ↦ htI (hmem.mp hm.2)
        dsimp only [h]; rw [indicator_of_notMem hxnot]
        by_cases htB : t ∈ B <;> simp [htB, indicator_of_notMem htI]
    have hcomp_int := (hh_int.comp_add_left (a k.castSucc)).comp_div hs0.ne'
    refine ⟨by rw [← integrable_indicator_iff hB, ← hcomp_eq]; exact hcomp_int, ?_⟩
    rw [← integral_indicator hB, ← hcomp_eq]
    have hint_val : (∫ t : ℝ, h (a k.castSucc + t / s)) = s * ∫ x : ℝ, h x := by
      have h1 := Measure.integral_comp_div (fun u : ℝ ↦ h (a k.castSucc + u)) s
      rwa [abs_of_pos hs0, smul_eq_mul, integral_add_left_eq_self h (a k.castSucc)] at h1
    rw [hint_val, inv_mul_cancel_left₀ hs0.ne', integral_indicator (hmeas_branch k)]
  dsimp only [L] at hbranch_eq
  rw [hcov, integral_biUnion_finset Finset.univ (fun k _ ↦ hmeas_branch k) hdisj
    (fun k _ ↦ hint_branch k)]
  simp_rw [constSlopePF_def, integral_const_mul,
    integral_finsetSum _ (fun k _ ↦ (hbranch_eq k).1), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (hbranch_eq k).2
private lemma sum_branch_len_range {n : ℕ} (hn : n ≤ M) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < n), (a k.succ - a k.castSucc) =
      a ⟨n, Nat.lt_succ_of_le hn⟩ - a 0 := by
  have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < n), (a k.succ - a k.castSucc) =
      ∑ r ∈ Finset.range n, ((if hr : r + 1 < M + 1 then a ⟨r + 1, hr⟩ else 0) -
        (if hr : r < M + 1 then a ⟨r, hr⟩ else 0)) :=
    Finset.sum_bij (fun k _ ↦ k.1)
      (fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun r hr ↦ ⟨⟨r, (Finset.mem_range.mp hr).trans_le hn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
      (fun k _ ↦ by
        simp only [show k.1 + 1 < M + 1 by omega, show k.1 < M + 1 by omega, dite_true]; rfl)
  rw [hbij, Finset.sum_range_sub (fun r ↦ if hr : r < M + 1 then a ⟨r, hr⟩ else 0) n]
  simp only [Nat.lt_succ_of_le hn, Nat.zero_lt_succ, dite_true]; rfl
private lemma indicator_Ico_eq_Icc_of_ne {x y : ℝ} (hx0 : 0 ≤ x) (hne : x ≠ y) :
    (Ico (0 : ℝ) y).indicator (fun _ ↦ (1 : ℝ)) x =
      (Icc (0 : ℝ) y).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hlt : x < y
  · rw [indicator_of_mem (mem_Ico.mpr ⟨hx0, hlt⟩), indicator_of_mem (mem_Icc.mpr ⟨hx0, hlt.le⟩)]
  · have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have h1 : x ∉ Ico (0 : ℝ) y := fun h ↦ hlt h.2
    have h2 : x ∉ Icc (0 : ℝ) y := fun h ↦ not_lt_of_ge h.2 hgt
    rw [indicator_of_notMem h1, indicator_of_notMem h2]
private lemma sum_branch_indicator_filter (hF : IsConstSlopePartitionMap F a s)
    (P : Fin M → Prop) [DecidablePred P] {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hne : ∀ j : Fin (notOntoBranchSet a s).card, x ≠ goraMap F a s (notOntoEndpoint a s j)) :
    (∑ k ∈ Finset.univ.filter P,
      (Ico (0 : ℝ) (s * (a k.succ - a k.castSucc))).indicator (fun _ ↦ (1 : ℝ)) x) =
    (∑ k ∈ Finset.univ.filter P, s * (a k.succ - a k.castSucc)) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (notOntoBranchSet a s).card ↦ P (notOntoBranch a s j)),
        ((Icc (0 : ℝ) (goraMap F a s (notOntoEndpoint a s j))).indicator (fun _ ↦ (1 : ℝ)) x -
          goraMap F a s (notOntoEndpoint a s j)) := by
  let L (k : Fin M) := s * (a k.succ - a k.castSucc)
  have hdiff : (∑ k ∈ Finset.univ.filter P, ((Ico (0 : ℝ) (L k)).indicator (fun _ ↦ 1) x - L k)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (notOntoBranchSet a s).card ↦ P (notOntoBranch a s j)),
        ((Icc (0 : ℝ) (goraMap F a s (notOntoEndpoint a s j))).indicator (fun _ ↦ 1) x -
          goraMap F a s (notOntoEndpoint a s j)) := by
    have hsub : ∀ k ∈ Finset.univ.filter P,
        (Ico (0 : ℝ) (L k)).indicator (fun _ ↦ (1 : ℝ)) x - L k =
        if k ∈ notOntoBranchSet a s then
          (Ico (0 : ℝ) (L k)).indicator (fun _ ↦ (1 : ℝ)) x - L k else 0 := fun k _ ↦ by
      split_ifs with hk
      · rfl
      · have heq : L k = 1 :=
          le_antisymm (hF.branch_img_le_one k) (not_lt.mp (mem_notOntoBranchSet_iff.not.mp hk))
        rw [heq, indicator_of_mem (mem_Ico.mpr ⟨hx.1.le, hx.2⟩), sub_self]
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
    refine (Finset.sum_bij (fun j _ ↦ notOntoBranch a s j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, notOntoBranch_mem a s j⟩)
      (fun _ _ _ _ h ↦ (notOntoBranch a s).injective h)
      (fun k hk ↦ let ⟨j, hj⟩ := exists_notOntoBranch_eq (Finset.mem_filter.mp hk).2
        ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, hj ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2⟩, hj⟩)
      (fun j _ ↦ by
        dsimp only [L]
        rw [← goraMap_notOntoEndpoint hF j, indicator_Ico_eq_Icc_of_ne hx.1.le (hne j)])).symm
  rw [Finset.sum_sub_distrib] at hdiff; linarith
private lemma gora_branch_k0_term (hF : IsConstSlopePartitionMap F a s) {y x : ℝ} (hy1 : y < 1)
    {k₀ : Fin M} (hk0 : y ∈ Ioc (a k₀.castSucc) (a k₀.succ)) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hne_y : x ≠ goraMap F a s y) :
    (Ico (0 : ℝ) (s * (a k₀.succ - a k₀.castSucc))).indicator
        (fun t ↦ (Icc (0 : ℝ) y).indicator (fun _ ↦ (1 : ℝ)) (a k₀.castSucc + t / s)) x =
      (s * (y - a k₀.castSucc) - goraMap F a s y) +
        (Icc (0 : ℝ) (goraMap F a s y)).indicator (fun _ ↦ (1 : ℝ)) x := by
  have hs0 := hF.slope_pos; have ha0 := (hF.breakpoint_mem_Icc k₀.castSucc).1
  rcases lt_or_eq_of_le hk0.2 with hylt | hyeq
  · have hy_not_c : ∀ j : Fin (notOntoBranchSet a s).card, y ≠ notOntoEndpoint a s j := fun j h ↦ by
      rw [notOntoEndpoint_apply] at h
      have h1 := Fin.lt_def.mp (hF.strictMono_breakpoint.lt_iff_lt.mp (h ▸ hk0.1))
      have h2 := Fin.lt_def.mp (hF.strictMono_breakpoint.lt_iff_lt.mp (h ▸ hylt))
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
    have hTy : goraMap F a s y = s * (y - a k₀.castSucc) := by
      rw [goraMap_of_ne_notOntoEndpoint hy_not_c, hF.apply_on_branch k₀ ⟨hk0.1.le, hylt⟩]
    rw [hTy, sub_self, zero_add]
    by_cases hle : x ≤ s * (y - a k₀.castSucc)
    · have hlt_L := hle.trans_lt (mul_lt_mul_of_pos_left (sub_lt_sub_right hylt _) hs0)
      have hxy : a k₀.castSucc + x / s ≤ y := by
        linarith [(div_le_iff₀ hs0).mpr (show x ≤ (y - a k₀.castSucc) * s by linarith)]
      rw [indicator_of_mem (mem_Ico.mpr ⟨hx.1.le, hlt_L⟩),
        indicator_of_mem (mem_Icc.mpr ⟨add_nonneg ha0 (div_nonneg hx.1.le hs0.le), hxy⟩),
        indicator_of_mem (mem_Icc.mpr ⟨hx.1.le, hle⟩)]
    · have hnot_r : x ∉ Icc (0 : ℝ) (s * (y - a k₀.castSucc)) := fun h ↦ hle h.2
      rw [indicator_of_notMem hnot_r]
      by_cases hlt_L : x < s * (a k₀.succ - a k₀.castSucc)
      · rw [indicator_of_mem (mem_Ico.mpr ⟨hx.1.le, hlt_L⟩), indicator_of_notMem]
        intro hmem; have h1 : x / s ≤ y - a k₀.castSucc := by linarith [hmem.2]
        exact hle (by linarith [(div_le_iff₀ hs0).mp h1])
      · have hnot_l : x ∉ Ico (0 : ℝ) (s * (a k₀.succ - a k₀.castSucc)) := fun h ↦ hlt_L h.2
        exact indicator_of_notMem hnot_l _
  · by_cases hk0_no : k₀ ∈ notOntoBranchSet a s
    · obtain ⟨j₀, hj₀⟩ := exists_notOntoBranch_eq hk0_no
      have hTy : goraMap F a s y = s * (y - a k₀.castSucc) := by
        rw [show y = notOntoEndpoint a s j₀ by rw [hyeq, notOntoEndpoint_apply, hj₀],
          goraMap_notOntoEndpoint hF j₀, notOntoEndpoint_apply, hj₀]
      rw [hTy, sub_self, zero_add]
      by_cases hlt_L : x < s * (a k₀.succ - a k₀.castSucc)
      · have hxy : a k₀.castSucc + x / s < y := by
          rw [hyeq]; linarith [(div_lt_iff₀ hs0).mpr
            (show x < (a k₀.succ - a k₀.castSucc) * s by linarith)]
        rw [indicator_of_mem (mem_Ico.mpr ⟨hx.1.le, hlt_L⟩),
          indicator_of_mem (mem_Icc.mpr ⟨add_nonneg ha0 (div_nonneg hx.1.le hs0.le), hxy.le⟩),
          indicator_of_mem (mem_Icc.mpr ⟨hx.1.le, hyeq ▸ hlt_L.le⟩)]
      · have hgt : s * (y - a k₀.castSucc) < x :=
          lt_of_le_of_ne (hyeq ▸ not_lt.mp hlt_L) (by simpa [hTy] using hne_y.symm)
        have h1 : x ∉ Ico (0 : ℝ) (s * (a k₀.succ - a k₀.castSucc)) := fun h ↦ hlt_L h.2
        have h2 : x ∉ Icc (0 : ℝ) (s * (y - a k₀.castSucc)) := fun h ↦ not_lt_of_ge h.2 hgt
        rw [indicator_of_notMem h1, indicator_of_notMem h2]
    · have hL1 : s * (a k₀.succ - a k₀.castSucc) = 1 :=
        le_antisymm (hF.branch_img_le_one k₀) (not_lt.mp (mem_notOntoBranchSet_iff.not.mp hk0_no))
      have hy_not_c : ∀ j : Fin (notOntoBranchSet a s).card, y ≠ notOntoEndpoint a s j := fun j h ↦
        hk0_no (Fin.succ_injective _ (hF.strictMono_breakpoint.injective (hyeq ▸ h)) ▸
          notOntoBranch_mem a s j)
      have hk0_lt_last : k₀.1 + 1 < M := by
        by_contra hge
        have hlast : k₀.succ = Fin.last M := Fin.ext (by simp [Fin.succ, Fin.last]; omega)
        rw [hlast, hF.breakpoint_last] at hyeq; linarith
      let k₁ : Fin M := ⟨k₀.1 + 1, hk0_lt_last⟩
      have hk1_eq : a k₁.castSucc = y := by rw [hyeq]; rfl
      have hTy : goraMap F a s y = 0 := by
        rw [goraMap_of_ne_notOntoEndpoint hy_not_c,
          hF.apply_on_branch k₁ ⟨hk1_eq.le, hk1_eq ▸ hF.strictMono_breakpoint k₁.castSucc_lt_succ⟩,
          hk1_eq, sub_self, mul_zero]
      have hxy : a k₀.castSucc + x / s < y := by
        rw [hyeq]; linarith [(div_lt_iff₀ hs0).mpr
          (show x < (a k₀.succ - a k₀.castSucc) * s by linarith [hx.2])]
      have hnot0 : x ∉ Icc (0 : ℝ) 0 := fun h ↦ not_lt_of_ge h.2 hx.1
      rw [hTy, hyeq, hL1, sub_zero, indicator_of_mem (mem_Ico.mpr ⟨hx.1.le, hx.2⟩),
        indicator_of_mem (mem_Icc.mpr ⟨add_nonneg ha0 (div_nonneg hx.1.le hs0.le),
          (hyeq ▸ hxy).le⟩), indicator_of_notMem hnot0, add_zero]
private lemma sum_branch_indicator_Icc (hF : IsConstSlopePartitionMap F a s) {y x : ℝ}
    (hy : y ∈ Ico (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) (hne_y : x ≠ goraMap F a s y)
    (hne_c : ∀ j : Fin (notOntoBranchSet a s).card, x ≠ goraMap F a s (notOntoEndpoint a s j)) :
    (∑ k : Fin M, (Ico (0 : ℝ) (s * (a k.succ - a k.castSucc))).indicator
        (fun t ↦ (Icc (0 : ℝ) y).indicator (fun _ ↦ (1 : ℝ)) (a k.castSucc + t / s)) x) =
      (s * y - goraMap F a s y) + (Icc (0 : ℝ) (goraMap F a s y)).indicator (fun _ ↦ (1 : ℝ)) x +
      ∑ j : Fin (notOntoBranchSet a s).card, (if notOntoEndpoint a s j < y then
        (Icc (0 : ℝ) (goraMap F a s (notOntoEndpoint a s j))).indicator (fun _ ↦ (1 : ℝ)) x -
          goraMap F a s (notOntoEndpoint a s j) else 0) := by
  have hs0 := hF.slope_pos
  let L (k : Fin M) := s * (a k.succ - a k.castSucc)
  rcases eq_or_lt_of_le hy.1 with rfl | hypos
  · have hT0 : goraMap F a s 0 = 0 := by
      rw [goraMap_of_ne_notOntoEndpoint (fun j h ↦ (notOntoEndpoint_mem_Ioc hF j).1.ne h)]
      have h0mem : (0 : ℝ) ∈ Ico (a (⟨0, hF.numBranches_pos⟩ : Fin M).castSucc)
          (a (⟨0, hF.numBranches_pos⟩ : Fin M).succ) :=
        ⟨by simp [hF.breakpoint_zero],
         hF.breakpoint_zero ▸ hF.strictMono_breakpoint (Fin.succ_pos _)⟩
      rw [hF.apply_on_branch ⟨0, hF.numBranches_pos⟩ h0mem]; simp [hF.breakpoint_zero]
    have hnot0 : x ∉ Icc (0 : ℝ) 0 := fun h ↦ not_lt_of_ge h.2 hx.1
    have hlhs : ∑ k : Fin M, (Ico (0 : ℝ) (L k)).indicator
        (fun t ↦ (Icc (0 : ℝ) 0).indicator (fun _ ↦ (1 : ℝ)) (a k.castSucc + t / s)) x = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        by_cases hxk : x ∈ Ico (0 : ℝ) (L k)
        · rw [indicator_of_mem hxk, indicator_of_notMem]; intro hmem
          have hpos := add_pos_of_nonneg_of_pos (hF.breakpoint_mem_Icc k.castSucc).1
            (div_pos hx.1 hs0)
          linarith [hmem.2]
        · exact indicator_of_notMem hxk _
    have hrhs : ∑ j : Fin (notOntoBranchSet a s).card, (if notOntoEndpoint a s j < 0 then
        (Icc (0 : ℝ) (goraMap F a s (notOntoEndpoint a s j))).indicator (fun _ ↦ (1 : ℝ)) x -
          goraMap F a s (notOntoEndpoint a s j) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (notOntoEndpoint_mem_Ioc hF j).1.le)
    rw [hT0, hlhs, hrhs, mul_zero, sub_zero, indicator_of_notMem hnot0]; ring
  · have hex_k0 : ∃ k₀ : Fin M, y ∈ Ioc (a k₀.castSucc) (a k₀.succ) := by
      have hne_set : (Finset.univ.filter fun k : Fin M ↦ a k.castSucc < y).Nonempty :=
        ⟨⟨0, hF.numBranches_pos⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [hF.breakpoint_zero] using hypos⟩⟩
      let k₀ := (Finset.univ.filter fun k : Fin M ↦ a k.castSucc < y).max' hne_set
      refine ⟨k₀, (Finset.mem_filter.mp (Finset.max'_mem _ hne_set)).2, ?_⟩
      by_contra hgt; push Not at hgt
      by_cases hlast : k₀.1 + 1 < M
      · let k₁ : Fin M := ⟨k₀.1 + 1, hlast⟩
        have hk1_mem : k₁ ∈ Finset.univ.filter fun k : Fin M ↦ a k.castSucc < y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [k₁, Fin.castSucc, Fin.succ] using hgt⟩
        exact not_lt_of_ge (Finset.le_max' _ k₁ hk1_mem) (show k₀ < k₁ by simp [k₁, Fin.lt_def])
      · have hk0_eq : k₀.succ = Fin.last M := Fin.ext (by simp [Fin.succ, Fin.last]; omega)
        rw [hk0_eq, hF.breakpoint_last] at hgt; linarith [hy.2]
    obtain ⟨k₀, hk0⟩ := hex_k0
    have hsplit : ∀ f : Fin M → ℝ, (∑ k : Fin M, f k) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < k₀.1), f k) + f k₀ +
        (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k₀.1 < k.1), f k) := fun f ↦ by
      have hunion : (Finset.univ : Finset (Fin M)) =
          insert k₀ (Finset.univ.filter (fun k : Fin M ↦ k.1 < k₀.1) ∪
            Finset.univ.filter (fun k : Fin M ↦ k₀.1 < k.1)) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy k.1 k₀.1 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inr h)
      have hdisj : Disjoint (Finset.univ.filter (fun k : Fin M ↦ k.1 < k₀.1))
          (Finset.univ.filter (fun k : Fin M ↦ k₀.1 < k.1)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Nat.lt_asymm h1 h2
      conv_lhs => rw [hunion]
      rw [Finset.sum_insert (by simp), Finset.sum_union hdisj]; ring
    rw [hsplit]
    have hgt_zero : ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k₀.1 < k.1),
        (Ico (0 : ℝ) (L k)).indicator
          (fun t ↦ (Icc (0 : ℝ) y).indicator (fun _ ↦ (1 : ℝ)) (a k.castSucc + t / s)) x = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hle : y ≤ a k.castSucc := hk0.2.trans (hF.strictMono_breakpoint.monotone
          (Fin.succ_le_castSucc_iff.mpr (Fin.lt_def.mpr (Finset.mem_filter.mp hk).2)))
        by_cases hxk : x ∈ Ico (0 : ℝ) (L k)
        · rw [indicator_of_mem hxk, indicator_of_notMem]; intro hmem
          linarith [div_pos hx.1 hs0, hmem.2]
        · exact indicator_of_notMem hxk _
    have hinner : ∀ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < k₀.1),
        (Ico (0 : ℝ) (L k)).indicator
          (fun t ↦ (Icc (0 : ℝ) y).indicator (fun _ ↦ (1 : ℝ)) (a k.castSucc + t / s)) x =
        (Ico (0 : ℝ) (L k)).indicator (fun _ ↦ (1 : ℝ)) x := fun k hk ↦ by
      have hle : a k.succ ≤ a k₀.castSucc := hF.strictMono_breakpoint.monotone
        (Fin.succ_le_castSucc_iff.mpr (Fin.lt_def.mpr (Finset.mem_filter.mp hk).2))
      by_cases hxk : x ∈ Ico (0 : ℝ) (L k)
      · have hlt1 : a k.castSucc + x / s < a k.succ := by
          have h1 : x < (a k.succ - a k.castSucc) * s := by linarith [hxk.2]
          linarith [(div_lt_iff₀ hs0).mpr h1]
        rw [indicator_of_mem hxk, indicator_of_mem hxk,
          indicator_of_mem (mem_Icc.mpr ⟨add_nonneg (hF.breakpoint_mem_Icc k.castSucc).1
            (div_nonneg hx.1.le hs0.le), (hlt1.trans_le hle).le.trans hk0.1.le⟩)]
      · rw [indicator_of_notMem hxk, indicator_of_notMem hxk]
    have hiff_lt : ∀ j : Fin (notOntoBranchSet a s).card,
        (notOntoBranch a s j).1 < k₀.1 ↔ notOntoEndpoint a s j < y := fun j ↦ by
      rw [notOntoEndpoint_apply]
      refine ⟨fun hlt ↦ (hF.strictMono_breakpoint.monotone
        (Fin.succ_le_castSucc_iff.mpr (Fin.lt_def.mpr hlt))).trans_lt hk0.1, fun hlt ↦ ?_⟩
      by_contra hge
      have hle := hF.strictMono_breakpoint.monotone
        (Fin.succ_le_succ_iff.mpr (Fin.le_iff_val_le_val.mpr (not_lt.mp hge)))
      linarith [hk0.2]
    have hsum_lt : (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ k.1 < k₀.1), L k) =
        s * a k₀.castSucc := by
      dsimp only [L]; rw [← Finset.mul_sum, sum_branch_len_range (a := a) k₀.2.le]
      change s * (a k₀.castSucc - a 0) = s * a k₀.castSucc; rw [hF.breakpoint_zero, sub_zero]
    rw [hgt_zero, Finset.sum_congr rfl hinner,
      sum_branch_indicator_filter hF (fun k : Fin M ↦ k.1 < k₀.1) hx hne_c, hsum_lt,
      gora_branch_k0_term hF hy.2 hk0 hx hne_y, ← Finset.sum_filter]
    have hfilt_eq : Finset.univ.filter (fun j : Fin (notOntoBranchSet a s).card ↦
        (notOntoBranch a s j).1 < k₀.1) =
        Finset.univ.filter (fun j : Fin (notOntoBranchSet a s).card ↦
          notOntoEndpoint a s j < y) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff_lt j
    rw [hfilt_eq]; ring
private lemma gora_PF_orbit_series (hF : IsConstSlopePartitionMap F a s) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1)
    (hne_orb : ∀ (j : Fin (notOntoBranchSet a s).card) (m : ℕ),
      x ≠ (goraMap F a s)^[m + 1] (notOntoEndpoint a s j))
    (i : Fin (notOntoBranchSet a s).card) :
    (∑ k : Fin M, (Ico (0 : ℝ) (s * (a k.succ - a k.castSucc))).indicator
      (fun t ↦ ∑' m : ℕ, ((Icc (0 : ℝ) ((goraMap F a s)^[m + 1] (notOntoEndpoint a s i))).indicator
        (fun _ ↦ (1 : ℝ)) (a k.castSucc + t / s)) / s ^ (m + 1)) x) =
      s * (∑' m : ℕ, ((Icc (0 : ℝ) ((goraMap F a s)^[m + 1] (notOntoEndpoint a s i))).indicator
        (fun _ ↦ (1 : ℝ)) x) / s ^ (m + 1)) -
      ∑ j : Fin (notOntoBranchSet a s).card, (-goraMatrix F a s + 1) i j *
        ((Icc (0 : ℝ) (goraMap F a s (notOntoEndpoint a s j))).indicator (fun _ ↦ (1 : ℝ)) x -
          goraMap F a s (notOntoEndpoint a s j)) := by
  have hs := hF.one_lt_slope; have hs0 := hF.slope_pos
  let T := goraMap F a s; let c := notOntoEndpoint a s
  let L (k : Fin M) := s * (a k.succ - a k.castSucc)
  let χ (y z : ℝ) := (Icc (0 : ℝ) y).indicator (fun _ ↦ (1 : ℝ)) z
  have hne_c : ∀ j, x ≠ T (c j) := fun j ↦ by simpa [T, c] using hne_orb j 0
  let ψ : Fin (notOntoBranchSet a s).card → ℝ := fun j ↦ χ (T (c j)) x - T (c j)
  have hind_pull : ∀ k : Fin M,
      (Ico (0 : ℝ) (L k)).indicator (fun t ↦ ∑' m : ℕ, χ (T^[m + 1] (c i))
        (a k.castSucc + t / s) / s ^ (m + 1)) x =
      ∑' m : ℕ, ((Ico (0 : ℝ) (L k)).indicator
        (fun t ↦ χ (T^[m + 1] (c i)) (a k.castSucc + t / s)) x) / s ^ (m + 1) := fun k ↦ by
    by_cases hxk : x ∈ Ico (0 : ℝ) (L k)
    · rw [indicator_of_mem hxk]; exact tsum_congr fun _ ↦ by rw [indicator_of_mem hxk]
    · simp [indicator_of_notMem hxk]
  change (∑ k : Fin M, (Ico (0 : ℝ) (L k)).indicator (fun t ↦ ∑' m : ℕ, χ (T^[m + 1] (c i))
      (a k.castSucc + t / s) / s ^ (m + 1)) x) = _
  simp_rw [hind_pull]
  have hsum_k : ∀ k : Fin M, Summable fun m : ℕ ↦ ((Ico (0 : ℝ) (L k)).indicator
      (fun t ↦ χ (T^[m + 1] (c i)) (a k.castSucc + t / s)) x) / s ^ (m + 1) := fun k ↦ by
    by_cases hxk : x ∈ Ico (0 : ℝ) (L k)
    · simp_rw [indicator_of_mem hxk]; exact summable_goraBranchTerm hs i _
    · simp_rw [indicator_of_notMem hxk, zero_div]; exact summable_zero
  rw [← Summable.tsum_finsetSum (fun k _ ↦ hsum_k k)]
  let u : ℕ → ℝ := fun m ↦ T^[m + 1] (c i) / s ^ m
  have hinner : ∀ m : ℕ, (∑ k : Fin M, ((Ico (0 : ℝ) (L k)).indicator
      (fun t ↦ χ (T^[m + 1] (c i)) (a k.castSucc + t / s)) x) / s ^ (m + 1)) =
      (u m - u (m + 1)) + χ (T^[m + 2] (c i)) x / s ^ (m + 1) +
      ∑ j, ((if c j < T^[m + 1] (c i) then (1 : ℝ) else 0) / s ^ (m + 1)) * ψ j := fun m ↦ by
    rw [← Finset.sum_div, sum_branch_indicator_Icc hF
      (goraMap_iterate_notOntoEndpoint_mem_Ico hF i (Nat.succ_pos m)) hx
      (by simpa [Function.iterate_succ_apply'] using hne_orb i (m + 1)) hne_c,
      add_div, add_div, sub_div, Finset.sum_div]
    have hpow : s * T^[m + 1] (c i) / s ^ (m + 1) = u m := by
      dsimp only [u]; rw [pow_succ', mul_div_mul_left _ _ hs0.ne']
    have hit : goraMap F a s ((goraMap F a s)^[m + 1] (notOntoEndpoint a s i)) =
        (goraMap F a s)^[m + 2] (notOntoEndpoint a s i) :=
      (Function.iterate_succ_apply' (goraMap F a s) (m + 1) _).symm
    rw [hpow, hit]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [div_eq_inv_mul, ψ, χ, T, c]
  simp_rw [hinner]
  have hu_sum : Summable u := by
    refine .of_nonneg_of_le
      (fun m ↦ div_nonneg (goraMap_iterate_notOntoEndpoint_mem_Ico hF i (Nat.succ_pos m)).1
        (pow_nonneg hs0.le _))
      (fun m ↦ ?_) (summable_geometric_of_lt_one (by positivity) ((div_lt_one hs0).mpr hs))
    rw [one_div_pow]
    exact div_le_div_of_nonneg_right
      (goraMap_iterate_notOntoEndpoint_mem_Ico hF i (Nat.succ_pos m)).2.le (pow_nonneg hs0.le _)
  have hu1_sum : Summable (fun m : ℕ ↦ u (m + 1)) := hu_sum.comp_injective (add_left_injective 1)
  have htele : (∑' m : ℕ, (u m - u (m + 1))) = T (c i) := by
    rw [hu_sum.tsum_sub hu1_sum, hu_sum.tsum_eq_zero_add]
    have hu0 : u 0 = T (c i) := by simp [u]
    linarith
  have hshift_sum : Summable fun m : ℕ ↦ χ (T^[m + 2] (c i)) x / s ^ (m + 1) :=
    (((summable_goraBranchTerm (F := F) hs i x).comp_injective
      (add_left_injective 1)).mul_left s).congr fun m ↦ by
        simp only [Function.comp_def, show m + 1 + 1 = m + 2 by omega]
        dsimp only [χ, T, c]; rw [pow_succ' s (m + 1)]; field_simp [hs0.ne']
  have hshift_eq : (∑' m : ℕ, χ (T^[m + 2] (c i)) x / s ^ (m + 1)) =
      s * (∑' m : ℕ, χ (T^[m + 1] (c i)) x / s ^ (m + 1)) - χ (T (c i)) x := by
    have hmul : s * (∑' m : ℕ, χ (T^[m + 1] (c i)) x / s ^ (m + 1)) =
        χ (T (c i)) x + ∑' m : ℕ, χ (T^[m + 2] (c i)) x / s ^ (m + 1) := by
      rw [(summable_goraBranchTerm (F := F) hs i x).tsum_eq_zero_add, mul_add, pow_one,
        mul_div_cancel₀ _ hs0.ne', ← tsum_mul_left]
      simp only [zero_add, Function.iterate_one]; congr 1
      exact tsum_congr fun m ↦ by
        dsimp only [χ, T, c]
        rw [show m + 1 + 1 = m + 2 by omega, pow_succ' s (m + 1)]; field_simp [hs0.ne']
    linarith
  have hmat_sum : ∀ j, Summable fun m : ℕ ↦
      ((if c j < T^[m + 1] (c i) then (1 : ℝ) else 0) / s ^ (m + 1)) * ψ j := fun j ↦
    (Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (by split_ifs <;> norm_num) (pow_nonneg hs0.le _))
      (fun _ ↦ div_le_div_of_nonneg_right (by split_ifs <;> norm_num) (pow_nonneg hs0.le _))
      (summable_inv_pow_succ hs)).mul_right (ψ j)
  have hmat_eq : (∑' m : ℕ, ∑ j, ((if c j < T^[m + 1] (c i) then (1 : ℝ) else 0) / s ^ (m + 1)) *
      ψ j) = ∑ j, goraMatrix F a s i j * ψ j := by
    rw [Summable.tsum_finsetSum (fun j _ ↦ hmat_sum j)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [tsum_mul_right, goraMatrix_apply]
  rw [((hu_sum.sub hu1_sum).add hshift_sum).tsum_add (summable_sum fun j _ ↦ hmat_sum j),
    (hu_sum.sub hu1_sum).tsum_add hshift_sum, htele, hshift_eq, hmat_eq]
  have hdiag : ∑ j, (-goraMatrix F a s + 1) i j * ψ j = ψ i - ∑ j, goraMatrix F a s i j * ψ j := by
    have htm : ∀ j, (-goraMatrix F a s + 1) i j * ψ j =
        (if i = j then ψ j else 0) - goraMatrix F a s i j * ψ j := fun j ↦ by
      rw [Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply]; split_ifs <;> ring
    simp_rw [htm, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hdiag]; dsimp only [ψ, χ, T, c]; ring
/-- Góra's (2009) Perron–Frobenius fixed-point theorem: if $1$ is not an eigenvalue of
`goraMatrix F a s`, then `goraUnnormDensity F a s` is a fixed point of `constSlopePF a s`
almost everywhere on $[0, 1)$. -/
theorem constSlopePF_goraUnnormDensity_ae_eq (hF : IsConstSlopePartitionMap F a s)
    (heig : ¬ Module.End.HasEigenvalue (Matrix.toLin' (goraMatrix F a s)) 1) :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      constSlopePF a s (goraUnnormDensity F a s) x = goraUnnormDensity F a s x := by
  have hs0 := hF.slope_pos
  have hu := (not_hasEigenvalue_one_iff_isUnit _).mp heig
  have hvecMul : Matrix.vecMul (goraWeights F a s) (-goraMatrix F a s + 1) = fun _ ↦ (1 : ℝ) := by
    rw [goraWeights_def, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ (hu.map Matrix.detMonoidHom), Matrix.vecMul_one]
  let E : Set ℝ := {0} ∪ ⋃ (j : Fin (notOntoBranchSet a s).card) (m : ℕ),
    {(goraMap F a s)^[m + 1] (notOntoEndpoint a s j)}
  have hE_zero : volume E = 0 :=
    ((countable_singleton 0).union (countable_iUnion fun _ ↦ countable_iUnion fun _ ↦
      countable_singleton _)).measure_zero volume
  have hae_E : ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), x ∈ Ico (0 : ℝ) 1 ∧ x ∉ E := by
    filter_upwards [ae_restrict_mem measurableSet_Ico,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hE_zero)] with x hx1 hx2 using ⟨hx1, hx2⟩
  filter_upwards [hae_E] with x ⟨hxI, hxE⟩
  have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hxI.1 (fun h ↦ hxE (Or.inl h.symm)), hxI.2⟩
  have hne_orb : ∀ (j : Fin (notOntoBranchSet a s).card) (m : ℕ),
      x ≠ (goraMap F a s)^[m + 1] (notOntoEndpoint a s j) := fun j m h ↦
    hxE (Or.inr (mem_iUnion₂.mpr ⟨j, m, h⟩))
  have hne_c : ∀ j, x ≠ goraMap F a s (notOntoEndpoint a s j) := fun j ↦ by simpa using hne_orb j 0
  let L (k : Fin M) := s * (a k.succ - a k.castSucc)
  let g (i : Fin (notOntoBranchSet a s).card) (z : ℝ) : ℝ :=
    ∑' m : ℕ, ((Icc (0 : ℝ) ((goraMap F a s)^[m + 1] (notOntoEndpoint a s i))).indicator
      (fun _ ↦ (1 : ℝ)) z) / s ^ (m + 1)
  let ψ (j : Fin (notOntoBranchSet a s).card) : ℝ :=
    (Icc (0 : ℝ) (goraMap F a s (notOntoEndpoint a s j))).indicator (fun _ ↦ (1 : ℝ)) x -
      goraMap F a s (notOntoEndpoint a s j)
  have hlin : ∀ k : Fin M,
      (Ico (0 : ℝ) (L k)).indicator (fun t ↦ goraUnnormDensity F a s (a k.castSucc + t / s)) x =
      (Ico (0 : ℝ) (L k)).indicator (fun _ ↦ (1 : ℝ)) x +
      ∑ i, goraWeights F a s i *
        (Ico (0 : ℝ) (L k)).indicator (fun t ↦ g i (a k.castSucc + t / s)) x := fun k ↦ by
    by_cases hxk : x ∈ Ico (0 : ℝ) (L k)
    · simp only [indicator_of_mem hxk, goraUnnormDensity_def, g]
    · simp [indicator_of_notMem hxk]
  have hsum_one : (∑ k : Fin M, (Ico (0 : ℝ) (L k)).indicator (fun _ ↦ (1 : ℝ)) x) =
      s + ∑ j, ψ j := by
    have h1 := sum_branch_indicator_filter hF (fun _ : Fin M ↦ True) hx_Ioo hne_c
    simp only [Finset.filter_true] at h1
    have hlen : ∑ k : Fin M, L k = s := by
      have hfilt : (Finset.univ : Finset (Fin M)) =
          Finset.univ.filter (fun k : Fin M ↦ k.1 < M) := by ext k; simp
      dsimp only [L]; rw [← Finset.mul_sum, hfilt, sum_branch_len_range (a := a) le_rfl]
      change s * (a (Fin.last M) - a 0) = s
      rw [hF.breakpoint_last, hF.breakpoint_zero, sub_zero, mul_one]
    rw [hlen] at h1; exact h1
  have hsum_h : (∑ k : Fin M, (Ico (0 : ℝ) (L k)).indicator
      (fun t ↦ goraUnnormDensity F a s (a k.castSucc + t / s)) x) =
      s * goraUnnormDensity F a s x := by
    simp_rw [hlin, Finset.sum_add_distrib]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]; dsimp only [g, L]
    simp_rw [gora_PF_orbit_series hF hx_Ioo hne_orb]; rw [hsum_one]
    have hcollapse : ∑ i, goraWeights F a s i *
        (s * g i x - ∑ j, (-goraMatrix F a s + 1) i j * ψ j) =
        s * (∑ i, goraWeights F a s i * g i x) - ∑ j, ψ j := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := congr_fun hvecMul j; rw [Matrix.vecMul_apply] at hj
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        rw [show (∑ i, goraWeights F a s i * (-goraMatrix F a s + 1) i j) =
          goraWeights F a s ⬝ᵥ (-goraMatrix F a s + 1).col j from rfl, hj, one_mul]
    rw [hcollapse, goraUnnormDensity_def]; dsimp only [g, ψ]; ring
  rw [constSlopePF_def, hsum_h, inv_mul_cancel_left₀ hs0.ne']
end GoraAnalysis
end GoraDensityFormula

section Racine13WorkedExample
open Filter MeasureTheory Set
/-- Explicit 5-branch partition of $[0, 1)$ for $T_{\beta_1} \circ T_{\beta_0}$ with
`racine13Base` $= (\frac{1 + \sqrt{13}}{2}, \frac{5 + \sqrt{13}}{6})$. -/
noncomputable def racine13CompPartition : Fin 6 → ℝ :=
  ![0, 1 / (racine13Base 1 * racine13Base 0), 1 / racine13Base 0,
    (racine13Base 1 + 1) / (racine13Base 1 * racine13Base 0), 2 / racine13Base 0, 1]
lemma racine13CompPartition_def :
    racine13CompPartition = ![0, 1 / (racine13Base 1 * racine13Base 0), 1 / racine13Base 0,
      (racine13Base 1 + 1) / (racine13Base 1 * racine13Base 0), 2 / racine13Base 0, 1] := rfl
private lemma racine13_algebra :
    let β₀ := racine13Base 0; let β₁ := racine13Base 1
    (2 < β₀ ∧ β₀ < 3) ∧ (1 < β₁ ∧ β₁ < 2) ∧
    β₀ ^ 2 = β₀ + 3 ∧ β₁ - 1 = 1 / β₀ ∧ β₁ * β₀ = β₀ + 1 := by
  have h0 : racine13Base 0 = (1 + Real.sqrt 13) / 2 := by rw [racine13Base_def]; rfl
  have h1 : racine13Base 1 = (5 + Real.sqrt 13) / 6 := by rw [racine13Base_def]; rfl
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs_lo : (3 : ℝ) < Real.sqrt 13 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 13 < (4 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  dsimp only; rw [h0, h1]
  have hb0_pos : (0 : ℝ) < (1 + Real.sqrt 13) / 2 := by linarith
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by nlinarith,
    by rw [eq_div_iff hb0_pos.ne']; nlinarith, by nlinarith⟩
private lemma baseProd_racine13_two :
    baseProd (cyclicBase racine13Base) 0 2 = racine13Base 1 * racine13Base 0 := by
  have h0 : cyclicBase racine13Base 0 = racine13Base 0 := cyclicBase_fin_val racine13Base 0
  have h1 : cyclicBase racine13Base 1 = racine13Base 1 := cyclicBase_fin_val racine13Base 1
  rw [baseProd_zero_succ, baseWeight_succ, baseWeight_zero, zero_add, h0, h1, mul_comm]
private lemma betaMap_eq_sub_nat {β x : ℝ} {d : ℕ}
    (h1 : (d : ℝ) ≤ β * x) (h2 : β * x < (d : ℝ) + 1) :
    betaMap β x = β * x - (d : ℝ) := by
  rw [betaMap_apply, Int.fract_eq_iff]
  exact ⟨by linarith, by linarith, (d : ℤ), by push_cast; ring⟩
private lemma racine13Comp_branch_imgs :
    let s := baseProd (cyclicBase racine13Base) 0 2
    s * (racine13CompPartition 1 - racine13CompPartition 0) = 1 ∧
    s * (racine13CompPartition 2 - racine13CompPartition 1) = 1 / racine13Base 0 ∧
    s * (racine13CompPartition 3 - racine13CompPartition 2) = 1 ∧
    s * (racine13CompPartition 4 - racine13CompPartition 3) = 1 / racine13Base 0 ∧
    s * (racine13CompPartition 5 - racine13CompPartition 4) = 1 / racine13Base 0 := by
  obtain ⟨⟨hb0_2, _⟩, ⟨hb1_1, _⟩, hsq0, hrel, hprod_eq⟩ := racine13_algebra
  have hb0_pos : 0 < racine13Base 0 := by linarith
  have hb1_pos : 0 < racine13Base 1 := by linarith
  have hs_pos := mul_pos hb1_pos hb0_pos
  dsimp only; rw [baseProd_racine13_two]
  change racine13Base 1 * racine13Base 0 * (1 / (racine13Base 1 * racine13Base 0) - 0) = 1 ∧
    racine13Base 1 * racine13Base 0 *
      (1 / racine13Base 0 - 1 / (racine13Base 1 * racine13Base 0)) = 1 / racine13Base 0 ∧
    racine13Base 1 * racine13Base 0 *
      ((racine13Base 1 + 1) / (racine13Base 1 * racine13Base 0) - 1 / racine13Base 0) = 1 ∧
    racine13Base 1 * racine13Base 0 *
      (2 / racine13Base 0 - (racine13Base 1 + 1) / (racine13Base 1 * racine13Base 0)) =
        1 / racine13Base 0 ∧
    racine13Base 1 * racine13Base 0 * (1 - 2 / racine13Base 0) = 1 / racine13Base 0
  refine ⟨by field_simp [hs_pos.ne']; ring,
    by calc _ = racine13Base 1 - 1 := by field_simp [hb0_pos.ne', hb1_pos.ne']
      _ = 1 / racine13Base 0 := hrel,
    by field_simp [hb0_pos.ne', hb1_pos.ne']; ring,
    by calc _ = racine13Base 1 - 1 := by field_simp [hb0_pos.ne', hb1_pos.ne']; ring
      _ = 1 / racine13Base 0 := hrel, ?_⟩
  rw [eq_div_iff hb0_pos.ne']
  have h1 : racine13Base 1 * racine13Base 0 * (1 - 2 / racine13Base 0) * racine13Base 0 =
      racine13Base 1 * racine13Base 0 * (racine13Base 0 - 2) := by field_simp [hb0_pos.ne']
  rw [h1, hprod_eq]; nlinarith
/-- `seqGreedyCompose (cyclicBase racine13Base) 2` is a constant-slope partition map with
respect to `racine13CompPartition` and slope `baseProd (cyclicBase racine13Base) 0 2`. -/
theorem isConstSlopePartitionMap_racine13Comp :
    IsConstSlopePartitionMap (seqGreedyCompose (cyclicBase racine13Base) 2)
      racine13CompPartition (baseProd (cyclicBase racine13Base) 0 2) := by
  obtain ⟨⟨hb0_2, hb0_3⟩, ⟨hb1_1, hb1_2⟩, hsq0, _, hprod_eq⟩ := racine13_algebra
  obtain ⟨hi0, hi1, hi2, hi3, hi4⟩ := racine13Comp_branch_imgs
  have hb0_pos : 0 < racine13Base 0 := by linarith
  have hb1_pos : 0 < racine13Base 1 := by linarith
  have hs_eq := baseProd_racine13_two
  have hs_pos := mul_pos hb1_pos hb0_pos
  have hinv_lt : 1 / racine13Base 0 < 1 := (div_lt_one hb0_pos).mpr (by linarith)
  have hmono : StrictMono racine13CompPartition := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    have hdp : 0 < baseProd (cyclicBase racine13Base) 0 2 *
        (racine13CompPartition i.succ - racine13CompPartition i.castSucc) := by
      fin_cases i
      · change 0 < _ * (racine13CompPartition 1 - racine13CompPartition 0); rw [hi0]; norm_num
      · change 0 < _ * (racine13CompPartition 2 - racine13CompPartition 1); rw [hi1]; positivity
      · change 0 < _ * (racine13CompPartition 3 - racine13CompPartition 2); rw [hi2]; norm_num
      · change 0 < _ * (racine13CompPartition 4 - racine13CompPartition 3); rw [hi3]; positivity
      · change 0 < _ * (racine13CompPartition 5 - racine13CompPartition 4); rw [hi4]; positivity
    rw [hs_eq] at hdp; nlinarith
  have hcb0 : cyclicBase racine13Base 0 = racine13Base 0 := cyclicBase_fin_val racine13Base 0
  have hcb1 : cyclicBase racine13Base 1 = racine13Base 1 := cyclicBase_fin_val racine13Base 1
  rw [isConstSlopePartitionMap_iff]
  refine ⟨by norm_num, by rw [hs_eq]; nlinarith, rfl, rfl, hmono, fun k ↦ ?_, fun k x hx ↦ ?_⟩
  · have himg_le : baseProd (cyclicBase racine13Base) 0 2 *
        (racine13CompPartition k.succ - racine13CompPartition k.castSucc) ≤ 1 := by
      fin_cases k
      · change _ * (racine13CompPartition 1 - racine13CompPartition 0) ≤ 1; rw [hi0]
      · change _ * (racine13CompPartition 2 - racine13CompPartition 1) ≤ 1
        rw [hi1]; exact hinv_lt.le
      · change _ * (racine13CompPartition 3 - racine13CompPartition 2) ≤ 1; rw [hi2]
      · change _ * (racine13CompPartition 4 - racine13CompPartition 3) ≤ 1
        rw [hi3]; exact hinv_lt.le
      · change _ * (racine13CompPartition 5 - racine13CompPartition 4) ≤ 1
        rw [hi4]; exact hinv_lt.le
    rw [le_div_iff₀ (hs_eq ▸ hs_pos)]; linarith
  · rw [seqGreedyCompose_succ, seqGreedyCompose_succ, seqGreedyCompose_zero, hcb0, hcb1, hs_eq]
    have hstep : ∀ {d₀ d₁ : ℕ} {a₀ : ℝ},
        (d₀ : ℝ) ≤ racine13Base 0 * x → racine13Base 0 * x < (d₀ : ℝ) + 1 →
        (d₁ : ℝ) ≤ racine13Base 1 * (racine13Base 0 * x - (d₀ : ℝ)) →
        racine13Base 1 * (racine13Base 0 * x - (d₀ : ℝ)) < (d₁ : ℝ) + 1 →
        racine13Base 1 * racine13Base 0 * a₀ = racine13Base 1 * (d₀ : ℝ) + (d₁ : ℝ) →
        betaMap (racine13Base 1) (betaMap (racine13Base 0) x) =
          racine13Base 1 * racine13Base 0 * (x - a₀) := fun h0l h0u h1l h1u ha₀ ↦ by
      rw [betaMap_eq_sub_nat (β := racine13Base 0) (x := x) h0l h0u,
        betaMap_eq_sub_nat h1l h1u]; linarith
    fin_cases k
    · change 0 ≤ x ∧ x < 1 / (racine13Base 1 * racine13Base 0) at hx
      change betaMap (racine13Base 1) (betaMap (racine13Base 0) x) = _ * (x - 0)
      have h1 : racine13Base 1 * racine13Base 0 * x < 1 := by
        have := mul_lt_mul_of_pos_left hx.2 hs_pos; rwa [mul_one_div_cancel hs_pos.ne'] at this
      exact hstep (d₀ := 0) (d₁ := 0) (by push_cast; nlinarith only [hb0_pos, hx.1])
        (by push_cast; nlinarith only [hb1_1, hb0_pos, hx.1, h1])
        (by push_cast; rw [sub_zero]; exact mul_nonneg hb1_pos.le (mul_nonneg hb0_pos.le hx.1))
        (by push_cast; linarith) (by push_cast; ring)
    · change 1 / (racine13Base 1 * racine13Base 0) ≤ x ∧ x < 1 / racine13Base 0 at hx
      change betaMap (racine13Base 1) (betaMap (racine13Base 0) x) =
        _ * (x - 1 / (racine13Base 1 * racine13Base 0))
      have h1 : 1 ≤ racine13Base 1 * racine13Base 0 * x := by
        have := mul_le_mul_of_nonneg_left hx.1 hs_pos.le
        rwa [mul_one_div_cancel hs_pos.ne'] at this
      have h2 : racine13Base 0 * x < 1 := by
        have := mul_lt_mul_of_pos_left hx.2 hb0_pos; rwa [mul_one_div_cancel hb0_pos.ne'] at this
      exact hstep (d₀ := 0) (d₁ := 1) (by push_cast; nlinarith only [hb0_pos, hb1_pos, h1])
        (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; nlinarith only [hb1_2, hb1_pos, h2])
        (by push_cast; field_simp [hs_pos.ne']; ring)
    · change 1 / racine13Base 0 ≤ x ∧
        x < (racine13Base 1 + 1) / (racine13Base 1 * racine13Base 0) at hx
      change betaMap (racine13Base 1) (betaMap (racine13Base 0) x) = _ * (x - 1 / racine13Base 0)
      have h1 : 1 ≤ racine13Base 0 * x := by
        have := mul_le_mul_of_nonneg_left hx.1 hb0_pos.le
        rwa [mul_one_div_cancel hb0_pos.ne'] at this
      have h2 : racine13Base 1 * racine13Base 0 * x < racine13Base 1 + 1 := by
        have := mul_lt_mul_of_pos_left hx.2 hs_pos; rwa [mul_div_cancel₀ _ hs_pos.ne'] at this
      exact hstep (d₀ := 1) (d₁ := 0) (by push_cast; linarith)
        (by push_cast; nlinarith only [hb1_1, h2]) (by push_cast; nlinarith only [hb1_pos, h1])
        (by push_cast; nlinarith only [h2]) (by push_cast; field_simp [hb0_pos.ne']; ring)
    · change (racine13Base 1 + 1) / (racine13Base 1 * racine13Base 0) ≤ x ∧
        x < 2 / racine13Base 0 at hx
      change betaMap (racine13Base 1) (betaMap (racine13Base 0) x) =
        _ * (x - (racine13Base 1 + 1) / (racine13Base 1 * racine13Base 0))
      have h1 : racine13Base 1 + 1 ≤ racine13Base 1 * racine13Base 0 * x := by
        have := mul_le_mul_of_nonneg_left hx.1 hs_pos.le
        rwa [mul_div_cancel₀ _ hs_pos.ne'] at this
      have h2 : racine13Base 0 * x < 2 := by
        have := mul_lt_mul_of_pos_left hx.2 hb0_pos; rwa [mul_div_cancel₀ _ hb0_pos.ne'] at this
      exact hstep (d₀ := 1) (d₁ := 1) (by push_cast; nlinarith only [hb1_pos, h1])
        (by push_cast; linarith) (by push_cast; nlinarith only [h1])
        (by push_cast; nlinarith only [hb1_pos, hb1_2, h2]) (by push_cast; field_simp [hs_pos.ne'])
    · change 2 / racine13Base 0 ≤ x ∧ x < 1 at hx
      change betaMap (racine13Base 1) (betaMap (racine13Base 0) x) = _ * (x - 2 / racine13Base 0)
      have h1 : 2 ≤ racine13Base 0 * x := by
        have := mul_le_mul_of_nonneg_left hx.1 hb0_pos.le
        rwa [mul_div_cancel₀ _ hb0_pos.ne'] at this
      exact hstep (d₀ := 2) (d₁ := 0) (by push_cast; linarith)
        (by push_cast; nlinarith only [hb0_3, hb0_pos, hx.2])
        (by push_cast; nlinarith only [hb1_pos, h1])
        (by push_cast; nlinarith only [hb0_2, hb1_1, hb1_pos, hb0_pos, hx.2, hsq0, hprod_eq])
        (by push_cast; field_simp [hb0_pos.ne']; ring)
private lemma notOntoBranchSet_racine13Comp :
    notOntoBranchSet racine13CompPartition (baseProd (cyclicBase racine13Base) 0 2) =
      ({1, 3, 4} : Finset (Fin 5)) := by
  obtain ⟨⟨hb0_2, _⟩, _⟩ := racine13_algebra
  obtain ⟨h0, h1, h2, h3, h4⟩ := racine13Comp_branch_imgs
  have hinv_lt : 1 / racine13Base 0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  ext k; simp only [mem_notOntoBranchSet_iff, Finset.mem_insert, Finset.mem_singleton]
  fin_cases k
  · change _ * (racine13CompPartition 1 - racine13CompPartition 0) < 1 ↔ _; rw [h0]; norm_num
  · change _ * (racine13CompPartition 2 - racine13CompPartition 1) < 1 ↔ _
    rw [h1]; exact iff_of_true hinv_lt (by decide)
  · change _ * (racine13CompPartition 3 - racine13CompPartition 2) < 1 ↔ _; rw [h2]; norm_num
  · change _ * (racine13CompPartition 4 - racine13CompPartition 3) < 1 ↔ _
    rw [h3]; exact iff_of_true hinv_lt (by decide)
  · change _ * (racine13CompPartition 5 - racine13CompPartition 4) < 1 ↔ _
    rw [h4]; exact iff_of_true hinv_lt (by decide)
/-- In the worked example for `racine13Base`, there are exactly $K = 3$ not-onto branches. -/
theorem card_notOntoBranchSet_racine13Comp :
    (notOntoBranchSet racine13CompPartition (baseProd (cyclicBase racine13Base) 0 2)).card = 3 := by
  rw [notOntoBranchSet_racine13Comp]; decide
private lemma racine13_notOnto_cases
    (i : Fin (notOntoBranchSet racine13CompPartition
      (baseProd (cyclicBase racine13Base) 0 2)).card) :
    let k := notOntoBranch racine13CompPartition (baseProd (cyclicBase racine13Base) 0 2) i
    k = 1 ∨ k = 3 ∨ k = 4 := by
  intro k
  have hmem : k ∈ notOntoBranchSet racine13CompPartition
      (baseProd (cyclicBase racine13Base) 0 2) := notOntoBranch_mem _ _ i
  rw [notOntoBranchSet_racine13Comp] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
private lemma goraMap_iterate_racine13Comp
    (j : Fin (notOntoBranchSet racine13CompPartition (baseProd (cyclicBase racine13Base) 0 2)).card)
    (m : ℕ) :
    (goraMap (seqGreedyCompose (cyclicBase racine13Base) 2) racine13CompPartition
      (baseProd (cyclicBase racine13Base) 0 2))^[m + 1]
      (notOntoEndpoint racine13CompPartition (baseProd (cyclicBase racine13Base) 0 2) j) =
    1 / racine13Base 0 := by
  have hF := isConstSlopePartitionMap_racine13Comp
  obtain ⟨_, h1, _, h3, h4⟩ := racine13Comp_branch_imgs
  have hstep : ∀ i, goraMap (seqGreedyCompose (cyclicBase racine13Base) 2) racine13CompPartition
        (baseProd (cyclicBase racine13Base) 0 2)
        (notOntoEndpoint racine13CompPartition (baseProd (cyclicBase racine13Base) 0 2) i) =
      1 / racine13Base 0 := fun i ↦ by
    rw [goraMap_notOntoEndpoint hF i]
    rcases racine13_notOnto_cases i with hk | hk | hk <;> rw [hk] <;> [exact h1; exact h3; exact h4]
  have h1mem : (1 : Fin 5) ∈ notOntoBranchSet racine13CompPartition
      (baseProd (cyclicBase racine13Base) 0 2) := by rw [notOntoBranchSet_racine13Comp]; simp
  obtain ⟨j₀, hj₀⟩ := exists_notOntoBranch_eq h1mem
  have hj₀_end : notOntoEndpoint racine13CompPartition (baseProd (cyclicBase racine13Base) 0 2) j₀ =
      1 / racine13Base 0 := by rw [notOntoEndpoint_apply, hj₀]; rfl
  induction m with
  | zero => simpa using hstep j
  | succ m ih => rw [Function.iterate_succ_apply', ih]; conv_lhs => rw [← hj₀_end]; exact hstep j₀
/-- In the worked example for `racine13Base`, Góra's matrix vanishes identically (`S = 0`). -/
theorem goraMatrix_racine13Comp :
    goraMatrix (seqGreedyCompose (cyclicBase racine13Base) 2) racine13CompPartition
      (baseProd (cyclicBase racine13Base) 0 2) = 0 := by
  obtain ⟨⟨hb0_2, _⟩, _⟩ := racine13_algebra
  have hb0_pos : 0 < racine13Base 0 := by linarith
  ext i j; rw [goraMatrix_apply, Matrix.zero_apply]
  have hle : 1 / racine13Base 0 ≤
      notOntoEndpoint racine13CompPartition (baseProd (cyclicBase racine13Base) 0 2) j := by
    rw [notOntoEndpoint_apply]
    rcases racine13_notOnto_cases j with hk | hk | hk <;> rw [hk]
    · exact le_rfl
    · change 1 / racine13Base 0 ≤ 2 / racine13Base 0
      exact div_le_div_of_nonneg_right (by norm_num) hb0_pos.le
    · change 1 / racine13Base 0 ≤ 1; exact (div_le_one hb0_pos).mpr (by linarith)
  simp_rw [goraMap_iterate_racine13Comp]
  simp only [not_lt_of_ge hle, ↓reduceIte, zero_div, tsum_zero]
/-- In the worked example for `racine13Base`, Góra's weights are all equal to $1$. -/
theorem goraWeights_racine13Comp :
    goraWeights (seqGreedyCompose (cyclicBase racine13Base) 2) racine13CompPartition
      (baseProd (cyclicBase racine13Base) 0 2) = fun _ ↦ 1 := by
  rw [goraWeights_def, goraMatrix_racine13Comp, neg_zero, zero_add, inv_one, Matrix.vecMul_one]
/-- Explicit closed form of Góra's unnormalized density for `racine13Base`:
$h(x) = 1 + (3 / \beta_0) \mathbf{1}_{[0, 1 / \beta_0]}(x)$ for all $x \in \mathbb{R}$. -/
theorem goraUnnormDensity_racine13Comp (x : ℝ) :
    goraUnnormDensity (seqGreedyCompose (cyclicBase racine13Base) 2) racine13CompPartition
      (baseProd (cyclicBase racine13Base) 0 2) x =
      1 + (3 / racine13Base 0) * (Icc (0 : ℝ) (1 / racine13Base 0)).indicator 1 x := by
  obtain ⟨⟨hb0_2, _⟩, _, _, _, hprod_eq⟩ := racine13_algebra
  have hs_eq : baseProd (cyclicBase racine13Base) 0 2 = racine13Base 0 + 1 := by
    rw [baseProd_racine13_two, hprod_eq]
  have hs : 1 < baseProd (cyclicBase racine13Base) 0 2 := by rw [hs_eq]; linarith
  rw [goraUnnormDensity_def, goraWeights_racine13Comp]
  simp_rw [one_mul, goraMap_iterate_racine13Comp]
  have htsum : (∑' m : ℕ, ((Icc (0 : ℝ) (1 / racine13Base 0)).indicator (fun _ ↦ (1 : ℝ)) x) /
      baseProd (cyclicBase racine13Base) 0 2 ^ (m + 1)) =
      (Icc (0 : ℝ) (1 / racine13Base 0)).indicator 1 x * (racine13Base 0)⁻¹ := by
    have hfac : (fun m : ℕ ↦ ((Icc (0 : ℝ) (1 / racine13Base 0)).indicator (fun _ ↦ (1 : ℝ)) x) /
        baseProd (cyclicBase racine13Base) 0 2 ^ (m + 1)) =
        fun m ↦ ((Icc (0 : ℝ) (1 / racine13Base 0)).indicator 1 x) *
          ((1 : ℝ) / baseProd (cyclicBase racine13Base) 0 2 ^ (m + 1)) :=
      funext fun _ ↦ by rw [mul_one_div]; rfl
    rw [hfac, tsum_mul_left, tsum_inv_pow_succ hs, hs_eq, add_sub_cancel_right]
  simp_rw [htsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    card_notOntoBranchSet_racine13Comp, nsmul_eq_mul]
  push_cast; ring
/-- Normalization constant for `racine13Base`:
$C = \int_0^1 h(x)\,dx = 1 + 3 / \beta_0^2$. -/
theorem setIntegral_goraUnnormDensity_racine13Comp_Ico :
    ∫ x in Ico (0 : ℝ) 1,
      goraUnnormDensity (seqGreedyCompose (cyclicBase racine13Base) 2) racine13CompPartition
        (baseProd (cyclicBase racine13Base) 0 2) x =
      1 + 3 / (racine13Base 0) ^ 2 := by
  obtain ⟨⟨hb0_2, _⟩, _⟩ := racine13_algebra
  have hb0_pos : 0 < racine13Base 0 := by linarith
  simp_rw [goraUnnormDensity_racine13Comp]
  have hint1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ico (0 : ℝ) 1) volume :=
    integrableOn_const (by simp)
  have hint2 : IntegrableOn
      (fun x : ℝ ↦ (3 / racine13Base 0) * (Icc (0 : ℝ) (1 / racine13Base 0)).indicator 1 x)
      (Ico (0 : ℝ) 1) volume :=
    ((integrableOn_const (C := (1 : ℝ)) (hs := by simp) (hC := by simp)).indicator
      measurableSet_Icc).const_mul _
  have hinter : Ico (0 : ℝ) 1 ∩ Icc (0 : ℝ) (1 / racine13Base 0) =
      Icc (0 : ℝ) (1 / racine13Base 0) := by
    ext x; simp only [mem_inter_iff, mem_Ico, mem_Icc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.trans_lt ((div_lt_one hb0_pos).mpr (by linarith))⟩, h⟩⟩
  rw [integral_add hint1 hint2, integral_const_mul, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ico, sub_zero, setIntegral_indicator measurableSet_Icc, hinter]
  simp_rw [Pi.one_apply]
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc, sub_zero,
    max_eq_left (by positivity : (0 : ℝ) ≤ 1 / racine13Base 0), max_eq_left zero_le_one]
  field_simp [hb0_pos.ne']
/-- Exact invariant measure of $[0, 1 / \beta_0)$ in the worked example for `racine13Base`:
$C^{-1} \int_0^{1/\beta_0} h(x)\,dx = (13 + \sqrt{13}) / 26$. -/
theorem normalized_setIntegral_goraUnnormDensity_racine13Comp :
    (∫ x in Ico (0 : ℝ) 1,
        goraUnnormDensity (seqGreedyCompose (cyclicBase racine13Base) 2) racine13CompPartition
          (baseProd (cyclicBase racine13Base) 0 2) x)⁻¹ *
      (∫ x in Ico (0 : ℝ) (1 / racine13Base 0),
        goraUnnormDensity (seqGreedyCompose (cyclicBase racine13Base) 2) racine13CompPartition
          (baseProd (cyclicBase racine13Base) 0 2) x) =
      (13 + Real.sqrt 13) / 26 := by
  obtain ⟨⟨hb0_2, _⟩, _, hsq0, _, _⟩ := racine13_algebra
  have hb0_pos : 0 < racine13Base 0 := by linarith
  have hsub_int : ∫ x in Ico (0 : ℝ) (1 / racine13Base 0),
      goraUnnormDensity (seqGreedyCompose (cyclicBase racine13Base) 2) racine13CompPartition
        (baseProd (cyclicBase racine13Base) 0 2) x =
      (1 + 3 / racine13Base 0) * (1 / racine13Base 0) := by
    have hcongr : EqOn
        (goraUnnormDensity (seqGreedyCompose (cyclicBase racine13Base) 2) racine13CompPartition
          (baseProd (cyclicBase racine13Base) 0 2))
        (fun _ ↦ 1 + 3 / racine13Base 0) (Ico (0 : ℝ) (1 / racine13Base 0)) := fun x hx ↦ by
      rw [goraUnnormDensity_racine13Comp,
        indicator_of_mem (mem_Icc.mpr ⟨hx.1, hx.2.le⟩), Pi.one_apply, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ico hcongr, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico, sub_zero, max_eq_left (by positivity : (0 : ℝ) ≤ 1 / racine13Base 0),
      mul_comm]
  rw [setIntegral_goraUnnormDensity_racine13Comp_Ico, hsub_int]
  have hden : 1 + 3 / (racine13Base 0) ^ 2 ≠ 0 := by positivity
  rw [inv_mul_eq_div, div_eq_div_iff hden (by norm_num)]
  have h0 : racine13Base 0 = (1 + Real.sqrt 13) / 2 := by rw [racine13Base_def]; rfl
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  field_simp [hb0_pos.ne']; rw [h0]; nlinarith
end Racine13WorkedExample

end Papers.arxiv_2102_08627

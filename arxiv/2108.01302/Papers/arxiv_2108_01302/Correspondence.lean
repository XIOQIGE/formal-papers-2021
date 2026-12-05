module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2108_01302.BohrNeighborhood
public import Papers.arxiv_2108_01302.InvariantMean

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Convolution Supports and Furstenberg Correspondence via Extreme Invariant Means

This module formalizes the convolution support machinery, literal distinctness counterexamples
for the unmodified shift condition, and the Furstenberg correspondence principle via extreme
invariant means from Section 2 of John T. Griesmer, *Bohr neighborhoods in generalized
difference sets* (`BohrNhoodsGeneralDiffs.tex`, lines 170–328).

## Main declarations

* **Convolution shifts, indicators, and densities**:
  `convShifts`, `convShifts_def`,
  `convShifts_castSucc`, `convShifts_last`,
  `convIndicator`, `convIndicator_def`,
  `convIndicator_pos_iff`, `convIndicator_nonneg`,
  `convIndicator_le_one`, `convIndicator_mem_Icc`,
  `convDensity`, `convDensity_def`,
  `convDensity_nonneg`, `convDensity_le_one`.
* **Literal source sets and literal distinctness counterexamples**:
  `rawConvSupportSet`, `rawConvSupportSet_def`,
  `mem_rawConvSupportSet_iff`,
  `rawConvDensitySet`, `rawConvDensitySet_def`,
  `mem_rawConvDensitySet_iff`,
  `not_zsmul_rawConvSupportSet_subset_generalizedDiffSet`,
  `not_zsmul_rawConvDensitySet_subset_generalizedDiffSet`.
* **Sharp repaired convolution sets and generalized difference set containments**:
  `convSupportSet`, `convSupportSet_def`,
  `mem_convSupportSet_iff`,
  `convDensitySet`, `convDensitySet_def`,
  `mem_convDensitySet_iff`,
  `zsmul_convSupportSet_subset_strictGeneralizedDiffSet`,
  `zsmul_convSupportSet_subset_generalizedDiffSet`,
  `infinite_setOf_convIndicator_pos`,
  `convDensitySet_subset_convSupportSet`,
  `zsmul_convDensitySet_subset_strictGeneralizedDiffSet`,
  `zsmul_convDensitySet_subset_generalizedDiffSet`.
* **Ergodic Furstenberg correspondence via extreme invariant means**:
  `exists_ergodic_correspondence`,
  `exists_ergodic_convDensity_ge`.

## Source correspondence

In `BohrNhoodsGeneralDiffs.tex`:

* `\label{lem:Convolution}` (lines 180–207, convolution indicator $J$, upper Banach density
  $\tilde{J}$, and containment inside $\vec{c} \cdot A$):
  `convShifts`, `convIndicator`, `convDensity`,
  `convSupportSet`, `convDensitySet`,
  `zsmul_convSupportSet_subset_strictGeneralizedDiffSet`,
  `zsmul_convSupportSet_subset_generalizedDiffSet`,
  `infinite_setOf_convIndicator_pos`,
  `convDensitySet_subset_convSupportSet`,
  `zsmul_convDensitySet_subset_strictGeneralizedDiffSet`,
  `zsmul_convDensitySet_subset_generalizedDiffSet`.
* `\label{prop:Correspondence}` (lines 256–261 and proof on lines 296–317, Furstenberg
  correspondence via an extreme invariant mean on $\{0, 1\}^G$):
  `exists_ergodic_correspondence`.
* `\label{cor:Correspondence2}` (lines 265–271, specialization to $\tilde{J} \ge L$):
  `exists_ergodic_convDensity_ge`.

## Formalization notes

* `\label{lem:Convolution}` (`BohrNhoodsGeneralDiffs.tex`, lines 183, 187, 192, 194):
  The literal definitions of $J_0$ (line 183) and $\tilde{J}_0$ (line 192) only require the
  $d - 1$ products $c_i g_i$ ($1 \le i \le d - 1$) to be mutually distinct, rather than requiring
  all $d$ convolution shifts $c_d g_1, \dots, c_d g_{d-1}, t - \sum_{i=1}^{d-1} c_i g_i$ to be
  mutually distinct. Consequently, the $d$ elements $a_i := h + c_d g_i$ and
  $a_d := h + t - \sum_{i=1}^{d-1} c_i g_i$ need not be mutually distinct (and $c_d t$ need not
  vanish), breaking $c_d J_0 \subset \vec{c} \cdot A$ and $c_d \tilde{J}_0 \subset \vec{c} \cdot A$
  even when all hypotheses (1)–(3) of `\label{thm:GeneralBogoliouboff}` hold:
  1. For $J_0$, take $G = \mathbb{Z}$, $m = 2$ ($d = 3$), $\vec{c} = (1, 1, -2)$, $A = \{0, 2\}$,
     $h = 2$, $\vec{g} = (1, 0)$, and $t = -1$: we have $1 \cdot 1 \neq 1 \cdot 0$ and
     $J(2, 1, 0; -1) = 1 > 0$, so $-2 \in (-2) J_0$, whereas $\vec{c} \cdot A = \{0\}$ since
     $|A| = 2 < 3$. Formalized in
     `not_zsmul_rawConvSupportSet_subset_generalizedDiffSet`.
  2. For $\tilde{J}_0$, take $G = \mathbb{Z}/5\mathbb{Z}$, $m = 2$ ($d = 3$), $\vec{c} = (1, 2, 2)$,
     and $A = \{0, 1\}$ (note $d^*(A) = 2/5 > 0$ and all finite-index and exponent-divisibility
     hypotheses hold): with $\vec{g} = (1, 1)$ and $t = 1$, we have $1 \cdot 1 \neq 2 \cdot 1$ and
     $h = 3$ witnesses $\tilde{J}(1, 1; 1) > 0$, so $2 \in 2 \tilde{J}_0$, whereas
     $\vec{c} \cdot A = \{0\}$. Formalized in
     `not_zsmul_rawConvDensitySet_subset_generalizedDiffSet`.
  Replacing the distinctness condition by injectivity of the full `(m + 1)`-tuple of
  convolution shifts (`convShifts`) repairs both inclusions unconditionally
  into `strictGeneralizedDiffSet` (and hence `generalizedDiffSet`).
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal Pointwise symmDiff

namespace Papers.arxiv_2108_01302

/-! ### 1. Convolution Shifts, Indicators, Densities, and Counterexamples -/

section ConvolutionSupports

/-- The `(m + 1)`-tuple of convolution shifts
`(c_d • g_0, ..., c_d • g_{m-1}, t - ∑ i, c_i • g_i)` indexed by `Fin (m + 1)`. -/
def convShifts {G : Type*} [AddCommGroup G] {m : ℕ} (c : Fin (m + 1) → ℤ)
    (g : Fin m → G) (t : G) : Fin (m + 1) → G :=
  Fin.snoc (fun i : Fin m ↦ c (Fin.last m) • g i) (t - ∑ i : Fin m, c i.castSucc • g i)

/-- Definitional unfolding of `convShifts`. -/
theorem convShifts_def {G : Type*} [AddCommGroup G] {m : ℕ} (c : Fin (m + 1) → ℤ)
    (g : Fin m → G) (t : G) :
    convShifts c g t =
      Fin.snoc (fun i : Fin m ↦ c (Fin.last m) • g i)
        (t - ∑ i : Fin m, c i.castSucc • g i) := rfl

@[simp, grind =]
theorem convShifts_castSucc {G : Type*} [AddCommGroup G] {m : ℕ} (c : Fin (m + 1) → ℤ)
    (g : Fin m → G) (t : G) (i : Fin m) :
    convShifts c g t i.castSucc = c (Fin.last m) • g i := by
  rw [convShifts_def, Fin.snoc_castSucc]

@[simp, grind =]
theorem convShifts_last {G : Type*} [AddCommGroup G] {m : ℕ} (c : Fin (m + 1) → ℤ)
    (g : Fin m → G) (t : G) :
    convShifts c g t (Fin.last m) = t - ∑ i : Fin m, c i.castSucc • g i := by
  rw [convShifts_def, Fin.snoc_last]

/-- The convolution indicator product
`∏ j : Fin (m + 1), 1_A (h + convShifts c g t j)` on an additive commutative group `G`. -/
noncomputable def convIndicator {G : Type*} [AddCommGroup G] {m : ℕ} (c : Fin (m + 1) → ℤ)
    (A : Set G) (h : G) (g : Fin m → G) (t : G) : ℝ :=
  ∏ j : Fin (m + 1), A.indicator (1 : G → ℝ) (h + convShifts c g t j)

/-- Definitional unfolding of `convIndicator`. -/
theorem convIndicator_def {G : Type*} [AddCommGroup G] {m : ℕ} (c : Fin (m + 1) → ℤ)
    (A : Set G) (h : G) (g : Fin m → G) (t : G) :
    convIndicator c A h g t =
      ∏ j : Fin (m + 1), A.indicator (1 : G → ℝ) (h + convShifts c g t j) := rfl

@[simp, grind =]
theorem convIndicator_pos_iff {G : Type*} [AddCommGroup G] {m : ℕ} {c : Fin (m + 1) → ℤ}
    {A : Set G} {h : G} {g : Fin m → G} {t : G} :
    0 < convIndicator c A h g t ↔ ∀ j : Fin (m + 1), h + convShifts c g t j ∈ A := by
  classical
  rw [convIndicator_def]
  constructor
  · intro hpos j
    by_contra hnot
    have hzero : A.indicator (1 : G → ℝ) (h + convShifts c g t j) = 0 :=
      Set.indicator_of_notMem hnot (1 : G → ℝ)
    have hprod0 :
        ∏ k : Fin (m + 1), A.indicator (1 : G → ℝ) (h + convShifts c g t k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hzero
    linarith
  · intro hall
    have hone :
        ∏ k : Fin (m + 1), A.indicator (1 : G → ℝ) (h + convShifts c g t k) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by
        rw [Set.indicator_of_mem (hall k), Pi.one_apply]
    linarith

/-- `convIndicator` takes nonnegative values. -/
theorem convIndicator_nonneg {G : Type*} [AddCommGroup G] {m : ℕ} (c : Fin (m + 1) → ℤ)
    (A : Set G) (h : G) (g : Fin m → G) (t : G) :
    0 ≤ convIndicator c A h g t := by
  rw [convIndicator_def]
  exact Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- `convIndicator` is bounded above by `1`. -/
theorem convIndicator_le_one {G : Type*} [AddCommGroup G] {m : ℕ} (c : Fin (m + 1) → ℤ)
    (A : Set G) (h : G) (g : Fin m → G) (t : G) :
    convIndicator c A h g t ≤ 1 := by
  rw [convIndicator_def]
  refine Finset.prod_le_one₀ (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    fun j _ ↦ ?_
  by_cases hj : h + convShifts c g t j ∈ A <;> simp [hj]

/-- `convIndicator` takes values in `[0, 1]`. -/
theorem convIndicator_mem_Icc {G : Type*} [AddCommGroup G] {m : ℕ} (c : Fin (m + 1) → ℤ)
    (A : Set G) (h : G) (g : Fin m → G) (t : G) :
    convIndicator c A h g t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨convIndicator_nonneg c A h g t, convIndicator_le_one c A h g t⟩

/-- The upper Banach density of `h : G` where `0 < convIndicator c A h g t`. -/
noncomputable def convDensity {G : Type*} [AddCommGroup G] {m : ℕ} (c : Fin (m + 1) → ℤ)
    (A : Set G) (g : Fin m → G) (t : G) : ℝ :=
  folnerUpperBanachDensity {h : G | 0 < convIndicator c A h g t}

/-- Definitional unfolding of `convDensity`. -/
theorem convDensity_def {G : Type*} [AddCommGroup G] {m : ℕ} (c : Fin (m + 1) → ℤ)
    (A : Set G) (g : Fin m → G) (t : G) :
    convDensity c A g t = folnerUpperBanachDensity {h : G | 0 < convIndicator c A h g t} := rfl

/-- `convDensity` is nonnegative. -/
theorem convDensity_nonneg {G : Type*} [AddCommGroup G] {m : ℕ} (c : Fin (m + 1) → ℤ)
    (A : Set G) (g : Fin m → G) (t : G) :
    0 ≤ convDensity c A g t := by
  rw [convDensity_def]
  exact folnerUpperBanachDensity_nonneg _

/-- `convDensity` is at most `1`. -/
theorem convDensity_le_one {G : Type*} [AddCommGroup G] {m : ℕ} (c : Fin (m + 1) → ℤ)
    (A : Set G) (g : Fin m → G) (t : G) :
    convDensity c A g t ≤ 1 := by
  rw [convDensity_def]
  exact folnerUpperBanachDensity_le_one _

/-- The literal source support set `J₀` requiring only `i ↦ c i.castSucc • g i` to be
injective. -/
noncomputable def rawConvSupportSet {G : Type*} [AddCommGroup G] {m : ℕ}
    (c : Fin (m + 1) → ℤ) (A : Set G) : Set G :=
  {t : G | ∃ (h : G) (g : Fin m → G),
    0 < convIndicator c A h g t ∧ Function.Injective (fun i : Fin m ↦ c i.castSucc • g i)}

/-- Definitional unfolding of `rawConvSupportSet`. -/
theorem rawConvSupportSet_def {G : Type*} [AddCommGroup G] {m : ℕ}
    (c : Fin (m + 1) → ℤ) (A : Set G) :
    rawConvSupportSet c A =
      {t : G | ∃ (h : G) (g : Fin m → G),
        0 < convIndicator c A h g t ∧ Function.Injective (fun i : Fin m ↦ c i.castSucc • g i)} :=
  rfl

@[simp, grind =]
theorem mem_rawConvSupportSet_iff {G : Type*} [AddCommGroup G] {m : ℕ}
    {c : Fin (m + 1) → ℤ} {A : Set G} {t : G} :
    t ∈ rawConvSupportSet c A ↔
      ∃ (h : G) (g : Fin m → G),
        0 < convIndicator c A h g t ∧ Function.Injective (fun i : Fin m ↦ c i.castSucc • g i) :=
  Iff.rfl

/-- The literal source density support set `J̃₀` requiring only `i ↦ c i.castSucc • g i` to be
injective. -/
noncomputable def rawConvDensitySet {G : Type*} [AddCommGroup G] {m : ℕ}
    (c : Fin (m + 1) → ℤ) (A : Set G) : Set G :=
  {t : G | ∃ g : Fin m → G,
    0 < convDensity c A g t ∧ Function.Injective (fun i : Fin m ↦ c i.castSucc • g i)}

/-- Definitional unfolding of `rawConvDensitySet`. -/
theorem rawConvDensitySet_def {G : Type*} [AddCommGroup G] {m : ℕ}
    (c : Fin (m + 1) → ℤ) (A : Set G) :
    rawConvDensitySet c A =
      {t : G | ∃ g : Fin m → G,
        0 < convDensity c A g t ∧ Function.Injective (fun i : Fin m ↦ c i.castSucc • g i)} :=
  rfl

@[simp, grind =]
theorem mem_rawConvDensitySet_iff {G : Type*} [AddCommGroup G] {m : ℕ}
    {c : Fin (m + 1) → ℤ} {A : Set G} {t : G} :
    t ∈ rawConvDensitySet c A ↔
      ∃ g : Fin m → G,
        0 < convDensity c A g t ∧ Function.Injective (fun i : Fin m ↦ c i.castSucc • g i) :=
  Iff.rfl

private lemma finiteIndex_zsmul_range_int {k : ℤ} (hk : k ≠ 0) :
    (zsmulAddGroupHom k : ℤ →+ ℤ).range.FiniteIndex := by
  let H : AddSubgroup ℤ := (zsmulAddGroupHom k : ℤ →+ ℤ).range
  have hkpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  let q : Fin k.natAbs → ℤ ⧸ H := fun i ↦ QuotientAddGroup.mk (i : ℤ)
  have hsurj : Function.Surjective q := by
    intro x
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    let m : ℤ := k.natAbs
    have hm_pos : 0 < m := Int.natCast_pos.mpr hkpos
    let r : ℤ := z % m
    have hr_nn : 0 ≤ r := Int.emod_nonneg z hm_pos.ne'
    have hr_lt : r < m := Int.emod_lt_of_pos z hm_pos
    have hidx : r.toNat < k.natAbs := by omega
    refine ⟨⟨r.toNat, hidx⟩, ?_⟩
    dsimp [q]
    symm
    rw [QuotientAddGroup.eq]
    have hr_eq : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr_nn
    rw [hr_eq]
    have hdiv : z - r = m * (z / m) := by
      have h := Int.mul_ediv_add_emod z m
      omega
    have hneg : -z + r = -(z - r) := by abel
    rw [hneg, hdiv]
    refine H.neg_mem ?_
    dsimp [m]
    rcases Int.natAbs_eq k with hpos | hneg_k
    · refine ⟨z / (k.natAbs : ℤ), ?_⟩
      change k • (z / (k.natAbs : ℤ)) = (k.natAbs : ℤ) * (z / (k.natAbs : ℤ))
      rw [zsmul_eq_mul, Int.cast_id, ← hpos]
    · refine ⟨-(z / (k.natAbs : ℤ)), ?_⟩
      change k • (-(z / (k.natAbs : ℤ))) = (k.natAbs : ℤ) * (z / (k.natAbs : ℤ))
      rw [zsmul_eq_mul, Int.cast_id]
      nth_rw 1 [hneg_k]
      ring
  have : Finite (ℤ ⧸ H) := Finite.of_surjective q hsurj
  exact AddSubgroup.finiteIndex_of_finite_quotient

private lemma folnerUpperBanachDensity_pos_of_finite_nonempty {G : Type*} [AddCommGroup G]
    [Finite G] {A : Set G} (hA : A.Nonempty) :
    0 < folnerUpperBanachDensity A := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let F : ℕ → Finset G := fun _ ↦ Finset.univ
  have hF : IsFolnerSeq F := by
    rw [isFolnerSeq_iff]
    refine ⟨fun _ ↦ ⟨hA.some, Finset.mem_univ _⟩, fun g ↦ ?_⟩
    have hratio :
        (fun n ↦ ((((F n : Set G) ∆ (g +ᵥ (F n : Set G))).ncard : ℝ) / ((F n).card : ℝ))) =
          fun _ ↦ (0 : ℝ) := by
      ext n
      have hcoe : (F n : Set G) = Set.univ := Finset.coe_univ
      have hset : g +ᵥ (Set.univ : Set G) = Set.univ := by
        ext x
        simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_univ, true_and, iff_true]
        exact ⟨-g + x, add_neg_cancel_left g x⟩
      rw [hcoe, hset, symmDiff_self, Set.bot_eq_empty, Set.ncard_empty, Nat.cast_zero, zero_div]
    rw [hratio]
    exact tendsto_const_nhds
  have hcard_pos : 0 < (Finset.univ : Finset G).card :=
    Finset.Nonempty.card_pos ⟨hA.some, Finset.mem_univ _⟩
  have hncard_pos : 0 < ((Set.univ : Set G) ∩ A).ncard := by
    rw [Set.univ_inter]
    exact (Set.ncard_pos (Set.toFinite A)).mpr hA
  have hpos_const :
      0 < (((Set.univ : Set G) ∩ A).ncard : ℝ) / ((Finset.univ : Finset G).card : ℝ) :=
    div_pos (Nat.cast_pos.mpr hncard_pos) (Nat.cast_pos.mpr hcard_pos)
  have hconst :
      (fun n ↦ ((((F n : Set G) ∩ A).ncard : ℝ) / ((F n).card : ℝ))) =
        fun _ ↦ (((Set.univ : Set G) ∩ A).ncard : ℝ) / ((Finset.univ : Finset G).card : ℝ) := by
    ext n
    simp [F]
  have hdens :
      folnerUpperDensity F A =
        (((Set.univ : Set G) ∩ A).ncard : ℝ) / ((Finset.univ : Finset G).card : ℝ) := by
    rw [folnerUpperDensity_def, hconst, Filter.limsup_const]
  exact hpos_const.trans_le
    (hdens.symm.trans_le (hF.folnerUpperDensity_le_folnerUpperBanachDensity A))

private lemma card_two_no_inj_fin3 {G : Type*} {x y : G} {a : Fin 3 → G}
    (ha : ∀ i : Fin 3, a i ∈ ({x, y} : Set G)) (hinj : Function.Injective a) : False := by
  have h01 : a 0 ≠ a 1 := hinj.ne (by decide)
  have h02 : a 0 ≠ a 2 := hinj.ne (by decide)
  have h12 : a 1 ≠ a 2 := hinj.ne (by decide)
  rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> rcases ha 2 with h2 | h2
  · exact h01 (h0.trans h1.symm)
  · exact h01 (h0.trans h1.symm)
  · exact h02 (h0.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h02 (h0.trans h2.symm)
  · exact h01 (h0.trans h1.symm)
  · exact h01 (h0.trans h1.symm)

/-- **Counterexample for the literal support set `J₀`**: even under exponent divisibility and
finite-index scaling hypotheses for all coefficients and consecutive sums, requiring only
`i ↦ c i.castSucc • g i` to be injective does not imply
`c (Fin.last m) • rawConvSupportSet c A ⊆ generalizedDiffSet c A`. Witnessed on `G = ℤ` by
`m = 2`, `c = ![1, 1, -2]`, `A = {0, 2}`, `h = 2`, `g = ![1, 0]`, and `t = -1`. -/
theorem not_zsmul_rawConvSupportSet_subset_generalizedDiffSet :
    ¬ ∀ {G : Type} [AddCommGroup G] [Countable G] {m : ℕ} (_hm : 2 ≤ m)
        (c : Fin (m + 1) → ℤ) (A : Set G),
        (AddMonoid.exponent G : ℤ) ∣ ∑ i, c i →
        (∀ i, (zsmulAddGroupHom (c i) : G →+ G).range.FiniteIndex) →
        (zsmulAddGroupHom (c ⟨m - 1, by omega⟩ + c (Fin.last m)) : G →+ G).range.FiniteIndex →
        ((c (Fin.last m) • ·) '' rawConvSupportSet c A) ⊆ generalizedDiffSet c A := by
  intro hall
  let c : Fin 3 → ℤ := ![1, 1, -2]
  let A : Set ℤ := {0, 2}
  have hdiv : (AddMonoid.exponent ℤ : ℤ) ∣ ∑ i : Fin 3, c i := by
    have hsum : ∑ i : Fin 3, c i = 0 := by decide
    rw [hsum]
    exact dvd_zero _
  have hfin_i : ∀ i : Fin 3, (zsmulAddGroupHom (c i) : ℤ →+ ℤ).range.FiniteIndex := by
    intro i
    fin_cases i
    · exact finiteIndex_zsmul_range_int (k := 1) (by decide)
    · exact finiteIndex_zsmul_range_int (k := 1) (by decide)
    · exact finiteIndex_zsmul_range_int (k := -2) (by decide)
  have hfin_pair :
      (zsmulAddGroupHom (c ⟨2 - 1, by omega⟩ + c (Fin.last 2)) : ℤ →+ ℤ).range.FiniteIndex :=
    finiteIndex_zsmul_range_int (k := c 1 + c 2) (by decide)
  have hsub := hall (G := ℤ) (m := 2) (by omega) c A hdiv hfin_i hfin_pair
  have ht_mem : (-1 : ℤ) ∈ rawConvSupportSet c A := by
    rw [mem_rawConvSupportSet_iff]
    refine ⟨2, ![1, 0], convIndicator_pos_iff.mpr ?_, ?_⟩
    · intro j
      fin_cases j
      · change (2 : ℤ) + convShifts c ![1, 0] (-1) (0 : Fin 2).castSucc ∈ A
        rw [convShifts_castSucc]
        simp [c, A]
      · change (2 : ℤ) + convShifts c ![1, 0] (-1) (1 : Fin 2).castSucc ∈ A
        rw [convShifts_castSucc]
        simp [c, A]
      · change (2 : ℤ) + convShifts c ![1, 0] (-1) (Fin.last 2) ∈ A
        rw [convShifts_last, Fin.sum_univ_two]
        simp [c, A]
    · intro i₁ i₂ heq
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all [c]
  have h2_mem : (2 : ℤ) ∈ ((c (Fin.last 2) • ·) '' rawConvSupportSet c A) :=
    ⟨-1, ht_mem, by simp [c]⟩
  have h2_diff := hsub h2_mem
  rw [mem_generalizedDiffSet_iff] at h2_diff
  rcases h2_diff with ⟨a, ha, hinj, -⟩ | hzero
  · exact card_two_no_inj_fin3 ha hinj
  · norm_num at hzero

/-- **Counterexample for the literal density set `J̃₀`**: even under exponent divisibility,
finite-index scaling hypotheses for all coefficients and consecutive sums, and positive upper Banach
density `0 < folnerUpperBanachDensity A`, requiring only `i ↦ c i.castSucc • g i` to be injective
does not imply `c (Fin.last m) • rawConvDensitySet c A ⊆ generalizedDiffSet c A`. Witnessed on
`G = ZMod 5` by `m = 2`, `c = ![1, 2, 2]`, `A = {0, 1}`, `g = ![1, 1]`, and `t = 1`. -/
theorem not_zsmul_rawConvDensitySet_subset_generalizedDiffSet :
    ¬ ∀ {G : Type} [AddCommGroup G] [Countable G] {m : ℕ} (_hm : 2 ≤ m)
        (c : Fin (m + 1) → ℤ) (A : Set G),
        (AddMonoid.exponent G : ℤ) ∣ ∑ i, c i →
        (∀ i, (zsmulAddGroupHom (c i) : G →+ G).range.FiniteIndex) →
        (zsmulAddGroupHom (c ⟨m - 1, by omega⟩ + c (Fin.last m)) : G →+ G).range.FiniteIndex →
        0 < folnerUpperBanachDensity A →
        ((c (Fin.last m) • ·) '' rawConvDensitySet c A) ⊆ generalizedDiffSet c A := by
  intro hall
  let c : Fin 3 → ℤ := ![1, 2, 2]
  let A : Set (ZMod 5) := {0, 1}
  have hdiv : (AddMonoid.exponent (ZMod 5) : ℤ) ∣ ∑ i : Fin 3, c i := by
    have hsum : ∑ i : Fin 3, c i = (5 : ℕ) := by decide
    rw [hsum]
    norm_cast
    exact AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr (by decide)
  have hfin_i : ∀ i : Fin 3, (zsmulAddGroupHom (c i) : ZMod 5 →+ ZMod 5).range.FiniteIndex :=
    fun _ ↦ inferInstance
  have hfin_pair :
      (zsmulAddGroupHom (c ⟨2 - 1, by omega⟩ + c (Fin.last 2)) :
        ZMod 5 →+ ZMod 5).range.FiniteIndex :=
    inferInstance
  have hA_pos : 0 < folnerUpperBanachDensity A :=
    folnerUpperBanachDensity_pos_of_finite_nonempty ⟨0, by simp [A]⟩
  have hsub := hall (G := ZMod 5) (m := 2) (by omega) c A hdiv hfin_i hfin_pair hA_pos
  have ht_mem : (1 : ZMod 5) ∈ rawConvDensitySet c A := by
    rw [mem_rawConvDensitySet_iff]
    refine ⟨![1, 1], ?_, ?_⟩
    · rw [convDensity_def]
      refine folnerUpperBanachDensity_pos_of_finite_nonempty ⟨(3 : ZMod 5), ?_⟩
      rw [Set.mem_ofPred_eq, convIndicator_pos_iff]
      intro j
      fin_cases j
      · change (3 : ZMod 5) + convShifts c ![1, 1] 1 (0 : Fin 2).castSucc ∈ A
        rw [convShifts_castSucc]
        have hval : (3 : ZMod 5) + c (Fin.last 2) • (![1, 1] : Fin 2 → ZMod 5) 0 = 0 := by
          simp only [Fin.reduceLast, Fin.isValue, Matrix.cons_val_zero, zsmul_eq_mul, mul_one]
          decide
        rw [hval]
        simp [A]
      · change (3 : ZMod 5) + convShifts c ![1, 1] 1 (1 : Fin 2).castSucc ∈ A
        rw [convShifts_castSucc]
        have hval : (3 : ZMod 5) + c (Fin.last 2) • (![1, 1] : Fin 2 → ZMod 5) 1 = 0 := by
          simp only [Fin.reduceLast, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            zsmul_eq_mul, mul_one]
          decide
        rw [hval]
        simp [A]
      · change (3 : ZMod 5) + convShifts c ![1, 1] 1 (Fin.last 2) ∈ A
        rw [convShifts_last, Fin.sum_univ_two]
        have hval :
            (3 : ZMod 5) + (1 - (c (Fin.castSucc 0) • (![1, 1] : Fin 2 → ZMod 5) 0 +
              c (Fin.castSucc 1) • (![1, 1] : Fin 2 → ZMod 5) 1)) = 1 := by
          simp only [Fin.isValue, Fin.castSucc_zero, Matrix.cons_val_zero, zsmul_eq_mul, mul_one,
            Fin.castSucc_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          decide
        rw [hval]
        simp [A]
    · intro i₁ i₂ heq
      fin_cases i₁ <;> fin_cases i₂
      · rfl
      · exfalso
        revert heq
        decide
      · exfalso
        revert heq
        decide
      · rfl
  have h2_mem : (2 : ZMod 5) ∈ ((c (Fin.last 2) • ·) '' rawConvDensitySet c A) :=
    ⟨1, ht_mem, by simp [c]⟩
  have h2_diff := hsub h2_mem
  rw [mem_generalizedDiffSet_iff] at h2_diff
  rcases h2_diff with ⟨a, ha, hinj, -⟩ | hzero
  · exact card_two_no_inj_fin3 ha hinj
  · revert hzero
    decide

/-! ### 2. Repaired Convolution Support Sets and Containment Theorems -/

/-- The repaired convolution support set `J₀` requiring all `(m + 1)` convolution shifts
`convShifts c g t` to be mutually distinct. -/
noncomputable def convSupportSet {G : Type*} [AddCommGroup G] {m : ℕ}
    (c : Fin (m + 1) → ℤ) (A : Set G) : Set G :=
  {t : G | ∃ (h : G) (g : Fin m → G),
    0 < convIndicator c A h g t ∧ Function.Injective (convShifts c g t)}

/-- Definitional unfolding of `convSupportSet`. -/
theorem convSupportSet_def {G : Type*} [AddCommGroup G] {m : ℕ}
    (c : Fin (m + 1) → ℤ) (A : Set G) :
    convSupportSet c A =
      {t : G | ∃ (h : G) (g : Fin m → G),
        0 < convIndicator c A h g t ∧ Function.Injective (convShifts c g t)} := rfl

@[simp, grind =]
theorem mem_convSupportSet_iff {G : Type*} [AddCommGroup G] {m : ℕ}
    {c : Fin (m + 1) → ℤ} {A : Set G} {t : G} :
    t ∈ convSupportSet c A ↔
      ∃ (h : G) (g : Fin m → G),
        0 < convIndicator c A h g t ∧ Function.Injective (convShifts c g t) := Iff.rfl

/-- The repaired convolution density support set `J̃₀` requiring all `(m + 1)` convolution shifts
`convShifts c g t` to be mutually distinct. -/
noncomputable def convDensitySet {G : Type*} [AddCommGroup G] {m : ℕ}
    (c : Fin (m + 1) → ℤ) (A : Set G) : Set G :=
  {t : G | ∃ g : Fin m → G,
    0 < convDensity c A g t ∧ Function.Injective (convShifts c g t)}

/-- Definitional unfolding of `convDensitySet`. -/
theorem convDensitySet_def {G : Type*} [AddCommGroup G] {m : ℕ}
    (c : Fin (m + 1) → ℤ) (A : Set G) :
    convDensitySet c A =
      {t : G | ∃ g : Fin m → G,
        0 < convDensity c A g t ∧ Function.Injective (convShifts c g t)} := rfl

@[simp, grind =]
theorem mem_convDensitySet_iff {G : Type*} [AddCommGroup G] {m : ℕ}
    {c : Fin (m + 1) → ℤ} {A : Set G} {t : G} :
    t ∈ convDensitySet c A ↔
      ∃ g : Fin m → G,
        0 < convDensity c A g t ∧ Function.Injective (convShifts c g t) := Iff.rfl

private lemma zsmul_eq_zero_of_exponent_dvd {G : Type*} [AddCommGroup G] {k : ℤ}
    (hdiv : (AddMonoid.exponent G : ℤ) ∣ k) (h : G) : k • h = 0 := by
  rcases hdiv with ⟨q, rfl⟩
  by_cases hexp : AddMonoid.exponent G = 0
  · simp [hexp]
  · rw [mul_comm, mul_smul, natCast_zsmul, AddMonoid.exponent_nsmul_eq_zero, smul_zero]

/-- If `(AddMonoid.exponent G : ℤ) ∣ ∑ i, c i`, then `c (Fin.last m) • convSupportSet c A` is
contained in `strictGeneralizedDiffSet c A`. -/
theorem zsmul_convSupportSet_subset_strictGeneralizedDiffSet {G : Type*} [AddCommGroup G]
    {m : ℕ} {c : Fin (m + 1) → ℤ} {A : Set G}
    (hdiv : (AddMonoid.exponent G : ℤ) ∣ ∑ i : Fin (m + 1), c i) :
    ((c (Fin.last m) • ·) '' convSupportSet c A) ⊆ strictGeneralizedDiffSet c A := by
  rintro x ⟨t, ht, rfl⟩
  rw [mem_convSupportSet_iff] at ht
  rcases ht with ⟨h, g, hpos, hinj⟩
  rw [convIndicator_pos_iff] at hpos
  rw [mem_strictGeneralizedDiffSet_iff]
  refine ⟨fun j ↦ h + convShifts c g t j, hpos, (add_right_injective h).comp hinj, ?_⟩
  have hsum :
      ∑ j : Fin (m + 1), c j • (h + convShifts c g t j) =
        (∑ j : Fin (m + 1), c j) • h + ∑ j : Fin (m + 1), c j • convShifts c g t j := by
    simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [hsum, zsmul_eq_zero_of_exponent_dvd hdiv h, zero_add, Fin.sum_univ_castSucc]
  simp only [convShifts_castSucc, convShifts_last, smul_sub, Finset.smul_sum]
  have hswap :
      ∑ i : Fin m, c i.castSucc • (c (Fin.last m) • g i) =
        ∑ i : Fin m, c (Fin.last m) • (c i.castSucc • g i) :=
    Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  rw [hswap, add_sub_cancel]

/-- If `(AddMonoid.exponent G : ℤ) ∣ ∑ i, c i`, then `c (Fin.last m) • convSupportSet c A` is
contained in `generalizedDiffSet c A`. -/
theorem zsmul_convSupportSet_subset_generalizedDiffSet {G : Type*} [AddCommGroup G]
    {m : ℕ} {c : Fin (m + 1) → ℤ} {A : Set G}
    (hdiv : (AddMonoid.exponent G : ℤ) ∣ ∑ i : Fin (m + 1), c i) :
    ((c (Fin.last m) • ·) '' convSupportSet c A) ⊆ generalizedDiffSet c A :=
  (zsmul_convSupportSet_subset_strictGeneralizedDiffSet hdiv).trans
    (strictGeneralizedDiffSet_subset_generalizedDiffSet c A)

/-- On an infinite additive commutative group `G`, positive `convDensity c A g t` implies that
infinitely many `h : G` satisfy `0 < convIndicator c A h g t`. -/
theorem infinite_setOf_convIndicator_pos {G : Type*} [AddCommGroup G] [Infinite G] {m : ℕ}
    {c : Fin (m + 1) → ℤ} {A : Set G} {g : Fin m → G} {t : G}
    (hdens : 0 < convDensity c A g t) :
    {h : G | 0 < convIndicator c A h g t}.Infinite := by
  rw [convDensity_def] at hdens
  exact infinite_of_folnerUpperBanachDensity_pos hdens

/-- Every element of `convDensitySet c A` lies in `convSupportSet c A`. -/
theorem convDensitySet_subset_convSupportSet {G : Type*} [AddCommGroup G] {m : ℕ}
    (c : Fin (m + 1) → ℤ) (A : Set G) :
    convDensitySet c A ⊆ convSupportSet c A := by
  intro t ht
  rw [mem_convDensitySet_iff] at ht
  rcases ht with ⟨g, hdens, hinj⟩
  rw [convDensity_def] at hdens
  obtain ⟨h, hh⟩ := nonempty_of_folnerUpperBanachDensity_pos hdens
  exact mem_convSupportSet_iff.mpr ⟨h, g, hh, hinj⟩

/-- If `(AddMonoid.exponent G : ℤ) ∣ ∑ i, c i`, then `c (Fin.last m) • convDensitySet c A` is
contained in `strictGeneralizedDiffSet c A`. -/
theorem zsmul_convDensitySet_subset_strictGeneralizedDiffSet {G : Type*} [AddCommGroup G]
    {m : ℕ} {c : Fin (m + 1) → ℤ} {A : Set G}
    (hdiv : (AddMonoid.exponent G : ℤ) ∣ ∑ i : Fin (m + 1), c i) :
    ((c (Fin.last m) • ·) '' convDensitySet c A) ⊆ strictGeneralizedDiffSet c A :=
  (Set.image_mono (convDensitySet_subset_convSupportSet c A)).trans
    (zsmul_convSupportSet_subset_strictGeneralizedDiffSet hdiv)

/-- If `(AddMonoid.exponent G : ℤ) ∣ ∑ i, c i`, then `c (Fin.last m) • convDensitySet c A` is
contained in `generalizedDiffSet c A`. -/
theorem zsmul_convDensitySet_subset_generalizedDiffSet {G : Type*} [AddCommGroup G]
    {m : ℕ} {c : Fin (m + 1) → ℤ} {A : Set G}
    (hdiv : (AddMonoid.exponent G : ℤ) ∣ ∑ i : Fin (m + 1), c i) :
    ((c (Fin.last m) • ·) '' convDensitySet c A) ⊆ generalizedDiffSet c A :=
  (zsmul_convDensitySet_subset_strictGeneralizedDiffSet hdiv).trans
    (strictGeneralizedDiffSet_subset_generalizedDiffSet c A)

end ConvolutionSupports

/-! ### 3. Furstenberg Correspondence via Extreme Invariant Means -/

section Correspondence

open CompactlySupportedContinuousMap

universe u

@[ext]
private structure BoolShift (G : Type u) : Type u where
  toFun : G → Bool

private def boolShiftEquiv (G : Type u) : BoolShift G ≃ (G → Bool) where
  toFun := BoolShift.toFun
  invFun := BoolShift.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance instTopologicalSpaceBoolShift (G : Type u) : TopologicalSpace (BoolShift G) :=
  TopologicalSpace.induced BoolShift.toFun inferInstance

private def boolShiftHomeo (G : Type u) : BoolShift G ≃ₜ (G → Bool) where
  toEquiv := boolShiftEquiv G
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private instance instCompactSpaceBoolShift (G : Type u) : CompactSpace (BoolShift G) :=
  (boolShiftHomeo G).symm.compactSpace

private instance instT2SpaceBoolShift (G : Type u) : T2Space (BoolShift G) :=
  (boolShiftHomeo G).symm.t2Space

private instance instMeasurableSpaceBoolShift (G : Type u) : MeasurableSpace (BoolShift G) :=
  borel (BoolShift G)

private instance instBorelSpaceBoolShift (G : Type u) : BorelSpace (BoolShift G) :=
  ⟨rfl⟩

private instance instAddActionBoolShift (G : Type u) [AddCommGroup G] :
    AddAction G (BoolShift G) where
  vadd g x := ⟨fun h ↦ x.toFun (h + g)⟩
  zero_vadd x := BoolShift.ext (funext fun h ↦ congrArg x.toFun (add_zero h))
  add_vadd g₁ g₂ x := BoolShift.ext (funext fun h ↦ congrArg x.toFun (add_assoc h g₁ g₂).symm)

private lemma continuous_const_vadd_boolShift {G : Type u} [AddCommGroup G] (g : G) :
    Continuous (fun x : BoolShift G ↦ g +ᵥ x) := by
  rw [(boolShiftHomeo G).isInducing.continuous_iff]
  refine continuous_pi fun h ↦ ?_
  exact (continuous_apply (h + g)).comp (boolShiftHomeo G).continuous

private instance instMeasurableConstVAddBoolShift (G : Type u) [AddCommGroup G] :
    MeasurableConstVAdd G (BoolShift G) :=
  ⟨fun g ↦ (continuous_const_vadd_boolShift g).measurable⟩

private def boolShiftVAddHomeo {G : Type u} [AddCommGroup G] (g : G) :
    BoolShift G ≃ₜ BoolShift G where
  toFun := (g +ᵥ ·)
  invFun := ((-g) +ᵥ ·)
  left_inv x := by simp [← add_vadd]
  right_inv x := by simp [← add_vadd]
  continuous_toFun := continuous_const_vadd_boolShift g
  continuous_invFun := continuous_const_vadd_boolShift (-g)

private noncomputable def boolShiftSample {G : Type u} (A : Set G) : BoolShift G :=
  ⟨fun h ↦ @decide (h ∈ A) (Classical.propDecidable _)⟩

private noncomputable def boolShiftEval {G : Type u} [AddCommGroup G] (A : Set G)
    (F : C_c(BoolShift G, ℝ)) : lp (fun _ : G ↦ ℝ) ⊤ :=
  ⟨fun g ↦ F (g +ᵥ boolShiftSample A), by
    obtain ⟨C, hC⟩ :=
      (F.hasCompactSupport.isCompact_range F.continuous).isBounded.subset_closedBall (0 : ℝ)
    refine memℓp_infty ⟨C, ?_⟩
    rintro _ ⟨g, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_range_self _)⟩

@[simp]
private lemma boolShiftEval_apply {G : Type u} [AddCommGroup G] (A : Set G)
    (F : C_c(BoolShift G, ℝ)) (g : G) :
    boolShiftEval A F g = F (g +ᵥ boolShiftSample A) := rfl

private noncomputable def toCc {G : Type u} (F : C(BoolShift G, ℝ)) : C_c(BoolShift G, ℝ) :=
  ⟨F, HasCompactSupport.of_compactSpace _⟩

private noncomputable def boolShiftRieszMap {G : Type u} [AddCommGroup G]
    (m : lp.DiscreteMean G) (A : Set G) : C_c(BoolShift G, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun F ↦ m (boolShiftEval A F)
      map_add' := fun F₁ F₂ ↦ by
        have hsum : boolShiftEval A (F₁ + F₂) = boolShiftEval A F₁ + boolShiftEval A F₂ := by
          ext g; simp
        rw [hsum, map_add]
      map_smul' := fun c F ↦ by
        have hsmul : boolShiftEval A (c • F) = c • boolShiftEval A F := by
          ext g; simp
        rw [hsmul, map_smul]; rfl }
    fun F hF ↦ m.apply_nonneg (lp.nonneg_def.2 fun g ↦ hF (g +ᵥ boolShiftSample A))

private lemma clamp01_sub_le {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    |a - max 0 (min 1 b)| ≤ |a - b| := by
  rcases ha with ⟨ha0, ha1⟩
  have h1 : |a - min 1 b| ≤ |a - b| := by
    by_cases hb : b ≤ 1
    · rw [min_eq_right hb]
    · have hb1 : 1 < b := lt_of_not_ge hb
      rw [min_eq_left hb1.le, abs_of_nonpos (sub_nonpos.mpr ha1),
        abs_of_nonpos (sub_nonpos.mpr (ha1.trans hb1.le))]
      linarith
  have h2 : |a - max 0 (min 1 b)| ≤ |a - min 1 b| := by
    by_cases hm : 0 ≤ min 1 b
    · rw [max_eq_right hm]
    · have hm0 : min 1 b < 0 := lt_of_not_ge hm
      rw [max_eq_left hm0.le, abs_of_nonneg (sub_nonneg.mpr ha0),
        abs_of_nonneg (sub_nonneg.mpr (hm0.le.trans ha0))]
      linarith
  exact h2.trans h1

private noncomputable def boolShiftMeasure {G : Type u} [AddCommGroup G]
    (m : lp.DiscreteMean G) (A : Set G) : Measure (BoolShift G) :=
  RealRMK.rieszMeasure (boolShiftRieszMap m A)

private instance instRegularBoolShiftMeasure {G : Type u} [AddCommGroup G]
    (m : lp.DiscreteMean G) (A : Set G) : (boolShiftMeasure m A).Regular :=
  RealRMK.regular_rieszMeasure (boolShiftRieszMap m A)

private lemma boolShiftMeasure_integral {G : Type u} [AddCommGroup G]
    (m : lp.DiscreteMean G) (A : Set G) (F : C_c(BoolShift G, ℝ)) :
    ∫ x, F x ∂(boolShiftMeasure m A) = m (boolShiftEval A F) :=
  RealRMK.integral_rieszMeasure (boolShiftRieszMap m A) F

private lemma boolShiftMeasure_isProbability {G : Type u} [AddCommGroup G]
    (m : lp.DiscreteMean G) (A : Set G) :
    IsProbabilityMeasure (boolShiftMeasure m A) := by
  refine ⟨?_⟩
  let oneC : C(BoolShift G, ℝ) := 1
  have h1 : ∫ _x : BoolShift G, (1 : ℝ) ∂(boolShiftMeasure m A) = 1 := by
    calc ∫ _x : BoolShift G, (1 : ℝ) ∂(boolShiftMeasure m A)
        = ∫ x, (toCc oneC) x ∂(boolShiftMeasure m A) := rfl
      _ = m (boolShiftEval A (toCc oneC)) := boolShiftMeasure_integral m A (toCc oneC)
      _ = m (1 : lp (fun _ : G ↦ ℝ) ⊤) := by congr 1
      _ = 1 := m.map_one
  have hreal : (boolShiftMeasure m A).real Set.univ = 1 := by
    simpa only [integral_const, smul_eq_mul, mul_one] using h1
  rw [measureReal_def] at hreal
  exact (ENNReal.toReal_eq_one_iff (boolShiftMeasure m A Set.univ)).mp hreal

private lemma boolShiftMeasure_vaddInvariant {G : Type u} [AddCommGroup G]
    (m : lp.DiscreteMean G) (hm_inv : Semigroup.IsLeftInvariantMean (S := Multiplicative G) m)
    (A : Set G) :
    VAddInvariantMeasure G (BoolShift G) (boolShiftMeasure m A) := by
  refine ⟨fun g s hs ↦ ?_⟩
  have hreg_map : (Measure.map (g +ᵥ ·) (boolShiftMeasure m A)).Regular :=
    Measure.Regular.map (boolShiftVAddHomeo g)
  have hmap_eq : Measure.map (g +ᵥ ·) (boolShiftMeasure m A) = boolShiftMeasure m A := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun F ↦ ?_
    have hLHS :
        ∫ x, F x ∂(Measure.map (g +ᵥ ·) (boolShiftMeasure m A)) =
          ∫ x, F (g +ᵥ x) ∂(boolShiftMeasure m A) :=
      integral_map (measurable_const_vadd g).aemeasurable F.continuous.aestronglyMeasurable
    let Fshift : C_c(BoolShift G, ℝ) :=
      ⟨F.toContinuousMap.comp ⟨(g +ᵥ ·), continuous_const_vadd_boolShift g⟩,
        HasCompactSupport.of_compactSpace _⟩
    have hshift_eq : boolShiftEval A Fshift = lInftyTranslate g (boolShiftEval A F) := by
      ext h
      simp only [boolShiftEval_apply, lInftyTranslate_apply]
      change F (g +ᵥ (h +ᵥ boolShiftSample A)) = F ((h + g) +ᵥ boolShiftSample A)
      rw [← add_vadd, add_comm g h]
    rw [hLHS]
    calc ∫ x, F (g +ᵥ x) ∂(boolShiftMeasure m A)
        = ∫ x, Fshift x ∂(boolShiftMeasure m A) := rfl
      _ = m (boolShiftEval A Fshift) := boolShiftMeasure_integral m A Fshift
      _ = m (lInftyTranslate g (boolShiftEval A F)) := by rw [hshift_eq]
      _ = m (boolShiftEval A F) := map_lInftyTranslate_of_isLeftInvariantMean hm_inv g _
      _ = ∫ x, F x ∂(boolShiftMeasure m A) := (boolShiftMeasure_integral m A F).symm
  rw [← Measure.map_apply (measurable_const_vadd g) hs, hmap_eq]

private lemma boolShiftMeasure_conv_bound {G : Type u} [AddCommGroup G]
    (m : lp.DiscreteMean G) (hm_inv : Semigroup.IsLeftInvariantMean (S := Multiplicative G) m)
    (A : Set G) (B : Set (BoolShift G)) (hB : MeasurableSet B)
    (hB_inv : ∀ g : G, (g +ᵥ ·) ⁻¹' B =ᵐ[boolShiftMeasure m A] B)
    (F : C_c(BoolShift G, ℝ)) (hF_icc : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ}
    (hL1 : ∫ x, |B.indicator (1 : BoolShift G → ℝ) x - F x| ∂(boolShiftMeasure m A) ≤ ε)
    (g : G) :
    |lInftyMeanConv m (boolShiftEval A F) (boolShiftEval A F) g -
      (boolShiftMeasure m A).real B| ≤ 2 * ε := by
  classical
  have _ : IsProbabilityMeasure (boolShiftMeasure m A) := boolShiftMeasure_isProbability m A
  have _ : VAddInvariantMeasure G (BoolShift G) (boolShiftMeasure m A) :=
    boolShiftMeasure_vaddInvariant m hm_inv A
  let indB : BoolShift G → ℝ := B.indicator (1 : BoolShift G → ℝ)
  have hindB_int : Integrable indB (boolShiftMeasure m A) :=
    (integrable_const (1 : ℝ)).indicator hB
  have hF_abs_le : ∀ x, |F x| ≤ 1 := fun x ↦
    abs_le.mpr ⟨by linarith [(hF_icc x).1], (hF_icc x).2⟩
  have hindB_abs_le : ∀ x, |indB x| ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ B <;> simp [indB, hx]
  let Fg : C_c(BoolShift G, ℝ) :=
    ⟨F.toContinuousMap *
        (F.toContinuousMap.comp ⟨(g +ᵥ ·), continuous_const_vadd_boolShift g⟩),
      HasCompactSupport.of_compactSpace _⟩
  have hFg_eval :
      boolShiftEval A Fg =
        boolShiftEval A F * lInftyTranslate g (boolShiftEval A F) := by
    ext h
    simp only [boolShiftEval_apply, lp.infty_coeFn_mul, Pi.mul_apply, lInftyTranslate_apply]
    change F (h +ᵥ boolShiftSample A) * F (g +ᵥ (h +ᵥ boolShiftSample A)) =
      F (h +ᵥ boolShiftSample A) * F ((h + g) +ᵥ boolShiftSample A)
    rw [← add_vadd, add_comm g h]
  have hLHS_int :
      lInftyMeanConv m (boolShiftEval A F) (boolShiftEval A F) g =
        ∫ x, F x * F (g +ᵥ x) ∂(boolShiftMeasure m A) := by
    rw [lInftyMeanConv_apply, ← hFg_eval, ← boolShiftMeasure_integral m A Fg]
    rfl
  have hB_ae : (fun x ↦ indB x * indB (g +ᵥ x)) =ᵐ[boolShiftMeasure m A] indB := by
    filter_upwards [hB_inv g] with x hx
    have hmem : g +ᵥ x ∈ B ↔ x ∈ B := by
      simpa only [Set.mem_preimage, eq_iff_iff] using hx
    by_cases hxB : x ∈ B
    · simp [indB, hxB, hmem.mpr hxB]
    · simp [indB, hxB]
  have hRHS_int :
      (boolShiftMeasure m A).real B =
        ∫ x, indB x * indB (g +ᵥ x) ∂(boolShiftMeasure m A) := by
    rw [integral_congr_ae hB_ae, integral_indicator_one hB]
  have hF_shift_int : Integrable (fun x ↦ F x * F (g +ᵥ x)) (boolShiftMeasure m A) :=
    Fg.integrable
  have hind_shift_int : Integrable (fun x ↦ indB x * indB (g +ᵥ x)) (boolShiftMeasure m A) :=
    Integrable.congr hindB_int hB_ae.symm
  have hint_sub :
      lInftyMeanConv m (boolShiftEval A F) (boolShiftEval A F) g -
          (boolShiftMeasure m A).real B =
        ∫ x, (F x * F (g +ᵥ x) - indB x * indB (g +ᵥ x)) ∂(boolShiftMeasure m A) := by
    rw [hLHS_int, hRHS_int, ← integral_sub hF_shift_int hind_shift_int]
  rw [hint_sub]
  have hpt : ∀ x,
      ‖F x * F (g +ᵥ x) - indB x * indB (g +ᵥ x)‖ ≤
        |indB x - F x| + |indB (g +ᵥ x) - F (g +ᵥ x)| := fun x ↦ by
    have hsplit :
        F x * F (g +ᵥ x) - indB x * indB (g +ᵥ x) =
          (F x - indB x) * F (g +ᵥ x) + indB x * (F (g +ᵥ x) - indB (g +ᵥ x)) := by ring
    rw [Real.norm_eq_abs, hsplit]
    calc |(F x - indB x) * F (g +ᵥ x) + indB x * (F (g +ᵥ x) - indB (g +ᵥ x))|
        ≤ |(F x - indB x) * F (g +ᵥ x)| + |indB x * (F (g +ᵥ x) - indB (g +ᵥ x))| :=
          abs_add_le _ _
      _ = |F x - indB x| * |F (g +ᵥ x)| + |indB x| * |F (g +ᵥ x) - indB (g +ᵥ x)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |F x - indB x| * 1 + 1 * |F (g +ᵥ x) - indB (g +ᵥ x)| := by
          gcongr
          · exact hF_abs_le (g +ᵥ x)
          · exact hindB_abs_le x
      _ = |indB x - F x| + |indB (g +ᵥ x) - F (g +ᵥ x)| := by
          rw [mul_one, one_mul, abs_sub_comm (F x), abs_sub_comm (F (g +ᵥ x))]
  have hint_a : Integrable (fun x ↦ |indB x - F x|) (boolShiftMeasure m A) :=
    (hindB_int.sub F.integrable).norm
  have hint_b : Integrable (fun x ↦ |indB (g +ᵥ x) - F (g +ᵥ x)|) (boolShiftMeasure m A) :=
    ((measurePreserving_vadd g (boolShiftMeasure m A)).integrable_comp_emb
      (boolShiftVAddHomeo g).toMeasurableEquiv.measurableEmbedding).mpr hint_a
  have hint_b_eq :
      ∫ x, |indB (g +ᵥ x) - F (g +ᵥ x)| ∂(boolShiftMeasure m A) =
        ∫ x, |indB x - F x| ∂(boolShiftMeasure m A) :=
    (measurePreserving_vadd g (boolShiftMeasure m A)).integral_comp'
      (g := fun x ↦ |indB x - F x|) (f := (boolShiftVAddHomeo g).toMeasurableEquiv)
  calc |∫ x, (F x * F (g +ᵥ x) - indB x * indB (g +ᵥ x)) ∂(boolShiftMeasure m A)|
      = ‖∫ x, (F x * F (g +ᵥ x) - indB x * indB (g +ᵥ x)) ∂(boolShiftMeasure m A)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖F x * F (g +ᵥ x) - indB x * indB (g +ᵥ x)‖ ∂(boolShiftMeasure m A) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, (|indB x - F x| + |indB (g +ᵥ x) - F (g +ᵥ x)|) ∂(boolShiftMeasure m A) :=
        integral_mono (hF_shift_int.sub hind_shift_int).norm (hint_a.add hint_b) hpt
    _ = ∫ x, |indB x - F x| ∂(boolShiftMeasure m A) +
          ∫ x, |indB (g +ᵥ x) - F (g +ᵥ x)| ∂(boolShiftMeasure m A) :=
        integral_add hint_a hint_b
    _ = 2 * ∫ x, |indB x - F x| ∂(boolShiftMeasure m A) := by rw [hint_b_eq]; ring
    _ ≤ 2 * ε := by linarith

private lemma boolShiftMeasure_ergodic {G : Type u} [AddCommGroup G]
    {m : lp.DiscreteMean G} (hm : IsExtremeInvariantMean m) (A : Set G) :
    ErgodicVAdd G (BoolShift G) (boolShiftMeasure m A) := by
  classical
  have hm_inv : Semigroup.IsLeftInvariantMean (S := Multiplicative G) m :=
    (isExtremeInvariantMean_iff.mp hm).1
  have _ : IsProbabilityMeasure (boolShiftMeasure m A) := boolShiftMeasure_isProbability m A
  have _ : VAddInvariantMeasure G (BoolShift G) (boolShiftMeasure m A) :=
    boolShiftMeasure_vaddInvariant m hm_inv A
  refine ⟨fun {B} hB hB_inv ↦ ?_⟩
  have hμ_univ_real : (boolShiftMeasure m A).real Set.univ = 1 := by simp [measureReal_def]
  have hB_idem : (boolShiftMeasure m A).real B = ((boolShiftMeasure m A).real B) ^ 2 := by
    refine eq_of_forall_dist_le fun δ hδ ↦ ?_
    let ε : ℝ := δ / 4
    have hε : 0 < ε := by positivity
    let indB : BoolShift G → ℝ := B.indicator (1 : BoolShift G → ℝ)
    have hindB_int : Integrable indB (boolShiftMeasure m A) :=
      (integrable_const (1 : ℝ)).indicator hB
    obtain ⟨F₀, hF₀_int, -⟩ := hindB_int.exists_boundedContinuous_integral_sub_le hε
    let Fc : C(BoolShift G, ℝ) :=
      ⟨fun x ↦ max 0 (min 1 (F₀ x)),
        continuous_const.max (continuous_const.min F₀.continuous)⟩
    let F : C_c(BoolShift G, ℝ) := toCc Fc
    have hF_icc : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hindB_icc : ∀ x, indB x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
      by_cases hx : x ∈ B <;> simp [indB, hx]
    have hL1_bound : ∫ x, |indB x - F x| ∂(boolShiftMeasure m A) ≤ ε := by
      have hint_lhs : Integrable (fun x ↦ |indB x - F x|) (boolShiftMeasure m A) :=
        (hindB_int.sub F.integrable).norm
      have hint_rhs : Integrable (fun x ↦ |indB x - F₀ x|) (boolShiftMeasure m A) :=
        (hindB_int.sub (toCc F₀.toContinuousMap).integrable).norm
      refine (integral_mono hint_lhs hint_rhs fun x ↦ ?_).trans ?_
      · exact clamp01_sub_le (hindB_icc x)
      · simpa only [Real.norm_eq_abs] using hF₀_int
    have hm_mean_bound : |m (boolShiftEval A F) - (boolShiftMeasure m A).real B| ≤ ε := by
      have hdiff :
          m (boolShiftEval A F) - (boolShiftMeasure m A).real B =
            ∫ x, (F x - indB x) ∂(boolShiftMeasure m A) := by
        rw [← boolShiftMeasure_integral m A F, ← integral_indicator_one hB,
          integral_sub F.integrable hindB_int]
      rw [hdiff, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      simpa only [Real.norm_eq_abs, abs_sub_comm] using hL1_bound
    have hm_icc : m (boolShiftEval A F) ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← boolShiftMeasure_integral m A F]
      refine ⟨integral_nonneg fun x ↦ (hF_icc x).1, ?_⟩
      calc ∫ x, F x ∂(boolShiftMeasure m A)
          ≤ ∫ _x : BoolShift G, (1 : ℝ) ∂(boolShiftMeasure m A) :=
            integral_mono F.integrable (integrable_const (1 : ℝ)) fun x ↦ (hF_icc x).2
        _ = 1 := by rw [integral_const, hμ_univ_real, smul_eq_mul, mul_one]
    have hconv_bound : ∀ g : G,
        |lInftyMeanConv m (boolShiftEval A F) (boolShiftEval A F) g -
          (boolShiftMeasure m A).real B| ≤ 2 * ε :=
      boolShiftMeasure_conv_bound m hm_inv A B hB hB_inv F hF_icc hL1_bound
    have hm_conv_bound :
        |m (lInftyMeanConv m (boolShiftEval A F) (boolShiftEval A F)) -
          (boolShiftMeasure m A).real B| ≤ 2 * ε := by
      rw [abs_le]
      constructor
      · have hlo :
            ((boolShiftMeasure m A).real B - 2 * ε) ≤
              m (lInftyMeanConv m (boolShiftEval A F) (boolShiftEval A F)) :=
          m.le_apply_of_forall_le fun g ↦ by linarith [(abs_le.mp (hconv_bound g)).1]
        linarith
      · have hhi :
            m (lInftyMeanConv m (boolShiftEval A F) (boolShiftEval A F)) ≤
              ((boolShiftMeasure m A).real B + 2 * ε) :=
          m.apply_le_of_forall_le fun g ↦ by linarith [(abs_le.mp (hconv_bound g)).2]
        linarith
    rw [ergodicMean_eq_mul hm hm_inv (boolShiftEval A F) (boolShiftEval A F)] at hm_conv_bound
    have hsq_bound :
        |m (boolShiftEval A F) * m (boolShiftEval A F) - ((boolShiftMeasure m A).real B) ^ 2| ≤
          2 * ε := by
      have hfac :
          m (boolShiftEval A F) * m (boolShiftEval A F) - ((boolShiftMeasure m A).real B) ^ 2 =
            (m (boolShiftEval A F) - (boolShiftMeasure m A).real B) *
              (m (boolShiftEval A F) + (boolShiftMeasure m A).real B) := by ring
      rw [hfac, abs_mul]
      have hsum_le : |m (boolShiftEval A F) + (boolShiftMeasure m A).real B| ≤ 2 := by
        have hμ_le : (boolShiftMeasure m A).real B ≤ 1 :=
          (measureReal_mono (μ := boolShiftMeasure m A) (Set.subset_univ B)).trans_eq hμ_univ_real
        rw [abs_of_nonneg (add_nonneg hm_icc.1 measureReal_nonneg)]
        linarith [hm_icc.2]
      calc |m (boolShiftEval A F) - (boolShiftMeasure m A).real B| *
              |m (boolShiftEval A F) + (boolShiftMeasure m A).real B|
          ≤ ε * 2 := mul_le_mul hm_mean_bound hsum_le (abs_nonneg _) hε.le
        _ = 2 * ε := by ring
    rw [Real.dist_eq]
    calc |(boolShiftMeasure m A).real B - ((boolShiftMeasure m A).real B) ^ 2|
        ≤ |(boolShiftMeasure m A).real B - m (boolShiftEval A F) * m (boolShiftEval A F)| +
            |m (boolShiftEval A F) * m (boolShiftEval A F) -
              ((boolShiftMeasure m A).real B) ^ 2| := by
          have := abs_add_le
            ((boolShiftMeasure m A).real B - m (boolShiftEval A F) * m (boolShiftEval A F))
            (m (boolShiftEval A F) * m (boolShiftEval A F) - ((boolShiftMeasure m A).real B) ^ 2)
          simpa only [sub_add_sub_cancel] using this
      _ ≤ 2 * ε + 2 * ε := by
          rw [abs_sub_comm ((boolShiftMeasure m A).real B)]
          exact add_le_add hm_conv_bound hsq_bound
      _ = δ := by dsimp [ε]; ring
  have h01 : (boolShiftMeasure m A).real B = 0 ∨ (boolShiftMeasure m A).real B = 1 := by
    have hfac : (boolShiftMeasure m A).real B * ((boolShiftMeasure m A).real B - 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rw [eventuallyEmptyOrUniv_iff']
  rcases h01 with h0 | h1
  · left
    rw [ae_eq_empty, ← measureReal_eq_zero_iff (measure_ne_top (boolShiftMeasure m A) B)]
    exact h0
  · right
    rw [ae_eq_univ, ← measureReal_eq_zero_iff (measure_ne_top (boolShiftMeasure m A) Bᶜ),
      measureReal_compl hB, hμ_univ_real, h1, sub_self]

/-- **Furstenberg correspondence principle via extreme invariant means**: for every subset `A` of
a countable additive commutative group `G`, there exists an ergodic probability-preserving
`G`-system `(X, μ)` and a measurable function `f : X → [0, 1]` with `∫ x, f x ∂μ = d*(A)` such
that for every finite shift tuple `g : Fin d → G`,
`∫ x, (∏ i, f (g i +ᵥ x)) ∂μ ≤ d*({h : G | 0 < ∏ i, 1_A (h + g i)})`. -/
theorem exists_ergodic_correspondence {G : Type u} [AddCommGroup G] [Countable G] (A : Set G) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (_ : AddAction G X) (_ : MeasurableConstVAdd G X) (_ : ErgodicVAdd G X μ) (f : X → ℝ),
      Measurable f ∧
      (∀ x : X, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ x, f x ∂μ = folnerUpperBanachDensity A ∧
      ∀ (d : ℕ) (g : Fin d → G),
        ∫ x, (∏ i : Fin d, f (g i +ᵥ x)) ∂μ ≤
          folnerUpperBanachDensity
            {h : G | 0 < ∏ i : Fin d, A.indicator (1 : G → ℝ) (h + g i)} := by
  classical
  obtain ⟨m, hm, hm_eq⟩ := exists_isExtremeInvariantMean_apply_indicator_eq A
  let μ := boolShiftMeasure m A
  let fC : C(BoolShift G, ℝ) :=
    ⟨fun x ↦ if x.toFun 0 then 1 else 0,
      (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        ((continuous_apply (0 : G)).comp (boolShiftHomeo G).continuous)⟩
  let f : BoolShift G → ℝ := fC
  have hf_meas : Measurable f := fC.continuous.measurable
  have hf_icc : ∀ x : BoolShift G, f x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    by_cases hx : x.toFun 0 <;> simp [f, fC, hx]
  have hf_eval : boolShiftEval A (toCc fC) = lInftyIndicator A := by
    ext h
    simp only [boolShiftEval_apply, toCc, lInftyIndicator_apply]
    change (if ((h +ᵥ boolShiftSample A).toFun 0) then (1 : ℝ) else 0) = A.indicator 1 h
    have hmem : (h +ᵥ boolShiftSample A).toFun 0 = true ↔ h ∈ A := by
      change @decide (0 + h ∈ A) (Classical.propDecidable _) = true ↔ h ∈ A
      rw [zero_add, decide_eq_true_iff]
    by_cases hh : h ∈ A
    · simp [hmem.mpr hh, hh]
    · simp [mt hmem.mp hh, hh]
  have hf_int : ∫ x, f x ∂μ = folnerUpperBanachDensity A := by
    calc ∫ x, f x ∂μ
        = ∫ x, (toCc fC) x ∂μ := rfl
      _ = m (boolShiftEval A (toCc fC)) := boolShiftMeasure_integral m A (toCc fC)
      _ = m (lInftyIndicator A) := by rw [hf_eval]
      _ = folnerUpperBanachDensity A := hm_eq
  refine ⟨BoolShift G, inferInstance, μ, boolShiftMeasure_isProbability m A, inferInstance,
    inferInstance, boolShiftMeasure_ergodic hm A, f, hf_meas, hf_icc, hf_int, fun d g ↦ ?_⟩
  let FprodC : C(BoolShift G, ℝ) :=
    ⟨fun x ↦ ∏ i : Fin d, f (g i +ᵥ x),
      continuous_finsetProd Finset.univ fun i _ ↦
        fC.continuous.comp (continuous_const_vadd_boolShift (g i))⟩
  let Fprod : C_c(BoolShift G, ℝ) := toCc FprodC
  have hFprod_eval :
      boolShiftEval A Fprod =
        lInftyIndicator {h : G | 0 < ∏ i : Fin d, A.indicator (1 : G → ℝ) (h + g i)} := by
    ext h
    simp only [boolShiftEval_apply, Fprod, toCc, FprodC, lInftyIndicator_apply]
    have hfactor : ∀ i : Fin d,
        f (g i +ᵥ (h +ᵥ boolShiftSample A)) = A.indicator (1 : G → ℝ) (h + g i) := fun i ↦ by
      have hi_mem : (g i +ᵥ (h +ᵥ boolShiftSample A)).toFun 0 = true ↔ h + g i ∈ A := by
        change @decide ((0 + g i) + h ∈ A) (Classical.propDecidable _) = true ↔ h + g i ∈ A
        rw [zero_add, add_comm (g i) h, decide_eq_true_iff]
      change (if (g i +ᵥ (h +ᵥ boolShiftSample A)).toFun 0 then (1 : ℝ) else 0) =
        A.indicator (1 : G → ℝ) (h + g i)
      by_cases hi : h + g i ∈ A
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hi_mem.mpr hi) hnot,
          Set.indicator_of_mem hi]
        rfl
      · rw [ite_eq_right_iff.mpr fun hpos ↦ absurd (hi_mem.mp hpos) hi,
          Set.indicator_of_notMem hi]
    change (∏ i : Fin d, f (g i +ᵥ (h +ᵥ boolShiftSample A))) =
      ({h : G | 0 < ∏ i : Fin d, A.indicator (1 : G → ℝ) (h + g i)}).indicator (1 : G → ℝ) h
    rw [Finset.prod_congr rfl fun i _ ↦ hfactor i]
    by_cases hpos : 0 < ∏ i : Fin d, A.indicator (1 : G → ℝ) (h + g i)
    · rw [Set.indicator_of_mem hpos, Pi.one_apply]
      have hall : ∀ i : Fin d, h + g i ∈ A := fun i ↦ by
        by_contra hnot
        have h0 : A.indicator (1 : G → ℝ) (h + g i) = 0 :=
          Set.indicator_of_notMem hnot (1 : G → ℝ)
        have hp0 : ∏ j : Fin d, A.indicator (1 : G → ℝ) (h + g j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) h0
        linarith
      exact Finset.prod_eq_one fun i _ ↦ by rw [Set.indicator_of_mem (hall i), Pi.one_apply]
    · rw [Set.indicator_of_notMem hpos]
      have hex0 : ∃ i : Fin d, h + g i ∉ A := by
        by_contra hall
        push Not at hall
        have hp1 : ∏ i : Fin d, A.indicator (1 : G → ℝ) (h + g i) = 1 :=
          Finset.prod_eq_one fun i _ ↦ by rw [Set.indicator_of_mem (hall i), Pi.one_apply]
        exact hpos (by linarith)
      rcases hex0 with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  calc ∫ x, (∏ i : Fin d, f (g i +ᵥ x)) ∂μ
      = ∫ x, Fprod x ∂μ := rfl
    _ = m (boolShiftEval A Fprod) := boolShiftMeasure_integral m A Fprod
    _ = m (lInftyIndicator {h : G | 0 < ∏ i : Fin d, A.indicator (1 : G → ℝ) (h + g i)}) := by
        rw [hFprod_eval]
    _ ≤ folnerUpperBanachDensity {h : G | 0 < ∏ i : Fin d, A.indicator (1 : G → ℝ) (h + g i)} :=
        apply_indicator_le_folnerUpperBanachDensity (isExtremeInvariantMean_iff.mp hm).1 _

/-- Specialization of `exists_ergodic_correspondence` to the convolution density
`convDensity c A g t`: for any subset `A` of a countable additive commutative group
`G` and coefficients `c : Fin (m + 1) → ℤ`, there exist an ergodic probability-preserving
`G`-system `(X, μ)` and measurable `f : X → [0, 1]` with `∫ x, f x ∂μ = d*(A)` such that
`∫ x, f ((t - ∑ j, c j.castSucc • g j) +ᵥ x) * (∏ j, f ((c (Fin.last m) • g j) +ᵥ x)) ∂μ ≤
convDensity c A g t` for all `g : Fin m → G` and `t : G`. -/
theorem exists_ergodic_convDensity_ge {G : Type u} [AddCommGroup G] [Countable G]
    (A : Set G) {m : ℕ} (c : Fin (m + 1) → ℤ) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (_ : AddAction G X) (_ : MeasurableConstVAdd G X) (_ : ErgodicVAdd G X μ) (f : X → ℝ),
      Measurable f ∧
      (∀ x : X, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ x, f x ∂μ = folnerUpperBanachDensity A ∧
      ∀ (g : Fin m → G) (t : G),
        ∫ x, f ((t - ∑ j : Fin m, c j.castSucc • g j) +ᵥ x) *
          (∏ j : Fin m, f ((c (Fin.last m) • g j) +ᵥ x)) ∂μ ≤ convDensity c A g t := by
  obtain ⟨X, mX, μ, hprob, hact, hmv, herg, f, hf_meas, hf_icc, hf_int, hcorr⟩ :=
    exists_ergodic_correspondence A
  refine ⟨X, mX, μ, hprob, hact, hmv, herg, f, hf_meas, hf_icc, hf_int, fun g t ↦ ?_⟩
  have hspec := hcorr (m + 1) (convShifts c g t)
  have hprod_eq :
      (fun x : X ↦
        f ((t - ∑ j : Fin m, c j.castSucc • g j) +ᵥ x) *
          (∏ j : Fin m, f ((c (Fin.last m) • g j) +ᵥ x))) =
        fun x : X ↦ ∏ i : Fin (m + 1), f (convShifts c g t i +ᵥ x) := by
    ext x
    rw [Fin.prod_univ_castSucc, convShifts_last, mul_comm]
    simp only [convShifts_castSucc]
  rw [hprod_eq]
  simpa only [convDensity_def, convIndicator_def] using hspec

end Correspondence

end Papers.arxiv_2108_01302

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehoan Kim, Jaeyong Lee, "Identifiability
   of Covariance Kernels in the Gaussian Process Regression Model", arXiv:2108.04715,
   https://arxiv.org/abs/2108.04715, DOI: https://doi.org/10.7465/jkdi.2021.32.6.1373. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04715.Kernels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Papers.arxiv_2108_04715.CalculusAux
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

/-!
# Identifiability of the RBF-Periodic Mixed Kernel GPR Model

This module formalizes the distance-set decomposition lemma, four-vector linear independence,
and parameter identifiability theorem for the RBF-periodic mixed kernel Gaussian process
regression model (Section 2 and Section 3.1 of Kim and Lee, `arXiv:2108.04715`).

## Main declarations

* `exists_four_distance_pattern`: the combinatorial distance-set lemma showing that under a
  positive period multiple and a non-multiple in `distanceSet x`, either `{0, mp, q, mp + q}`
  or `{0, q, mp - q, mp}` (with `q < mp`) lies in `distanceSet x`.
* `exists_add_distance_pattern_of_lt`: sharpened additive branch assuming a distance strictly
  exceeding the chosen positive period multiple.
* `rbfPeriodicVec`, `rbfPeriodicVec_def`, `rbfPeriodicVec_apply`: the four-dimensional feature
  vector `x ↦ (exp (-x^2 / l₁^2), exp (-x^2 / l₂^2), exp (cos (2π x / p) / s₁^2),
  exp (cos (2π x / p) / s₂^2))`.
* `cos_two_pi_div_ne_one`, `linearIndependent_rbfPeriodicVec`: non-unit cosine values at
  non-multiples of `p` and linear independence of `rbfPeriodicVec` along `{0, mp, q, mp + q}`.
* `identifiable_rbfPeriodic_of_add_pattern`, `identifiable_rbfPeriodic_of_lt_max`,
  `identifiable_rbfPeriodic_gaussianProcessLaw`: parameter identifiability of the RBF-periodic
  mixed kernel model from Gram matrix equality and from centered Gaussian process law equality.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2108_04715

/-! ## Combinatorial Distance-Set Lemmas -/

section DistancePattern

private def IsPosPeriodMult (p d : ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ d = (k : ℝ) * p

private lemma forall_ne_nat_mul_of_pos_of_not {p q : ℝ} (hq : 0 < q)
    (hnot : ¬ IsPosPeriodMult p q) : ∀ k : ℕ, q ≠ (k : ℝ) * p := by
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp at hk
    linarith
  · exact hnot ⟨k, hk_pos, hk⟩

private lemma card_image_ge_three_of_period_witnesses {n : ℕ} {x : Fin n → ℝ} {p : ℝ}
    (hα : ∃ α ∈ distanceSet x, 0 < α ∧ ∃ k : ℕ, 0 < k ∧ α = (k : ℝ) * p)
    (hβ : ∃ β ∈ distanceSet x, ∀ k : ℕ, β ≠ (k : ℝ) * p) :
    3 ≤ ((Finset.univ : Finset (Fin n)).image x).card := by
  let S : Finset ℝ := (Finset.univ : Finset (Fin n)).image x
  obtain ⟨α, hα_mem, hα_pos, kα, _, hα_eq⟩ := hα
  obtain ⟨β, hβ_mem, hβ_ndiv⟩ := hβ
  rw [distanceSet_real_iff] at hα_mem hβ_mem
  obtain ⟨u₁, u₂, huvα⟩ := hα_mem
  obtain ⟨v₁, v₂, huvβ⟩ := hβ_mem
  by_contra hlt
  have hle : S.card ≤ 2 := Nat.lt_succ_iff.mp (lt_of_not_ge hlt)
  rcases Nat.le_succ_iff.mp hle with hle1 | hcard2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hcard0 | hcard1
    · have hu₁ : x u₁ ∈ S := Finset.mem_image_of_mem x (Finset.mem_univ u₁)
      rw [Finset.card_eq_zero.mp hcard0] at hu₁
      exact Finset.notMem_empty _ hu₁
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
      have h1 : x u₁ ∈ S := Finset.mem_image_of_mem x (Finset.mem_univ u₁)
      have h2 : x u₂ ∈ S := Finset.mem_image_of_mem x (Finset.mem_univ u₂)
      rw [ha, Finset.mem_singleton] at h1 h2
      rw [h1, h2, sub_self, abs_zero] at huvα
      linarith
  · let z : Fin 2 ↪o ℝ := S.orderEmbOfFin hcard2
    have hrange : ∀ i : Fin n, ∃ r : Fin 2, z r = x i := by
      intro i
      have hi : x i ∈ (S : Set ℝ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ i))
      rw [← Finset.range_orderEmbOfFin S hcard2] at hi
      exact Set.mem_range.mp hi
    have hpair : ∀ i j : Fin n, |x i - x j| = 0 ∨ |x i - x j| = z 1 - z 0 := by
      intro i j
      obtain ⟨r₁, hr₁⟩ := hrange i
      obtain ⟨r₂, hr₂⟩ := hrange j
      rw [← hr₁, ← hr₂]
      fin_cases r₁ <;> fin_cases r₂ <;> dsimp
      · left; simp
      · right
        have hlt01 : z 0 < z 1 := z.strictMono (by decide)
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt01)]
      · right
        have hlt01 : z 0 < z 1 := z.strictMono (by decide)
        rw [abs_of_pos (sub_pos.mpr hlt01)]
      · left; simp
    have hα_val : α = z 1 - z 0 := by
      rcases hpair u₁ u₂ with h0 | h1 <;> linarith
    have hβ_ne0 : β ≠ 0 := by simpa using hβ_ndiv 0
    have hβ_val : β = z 1 - z 0 := by
      rcases hpair v₁ v₂ with h0 | h1
      · exact absurd (huvβ.symm.trans h0) hβ_ne0
      · linarith
    exact hβ_ndiv kα (hβ_val.trans (hα_val.symm.trans hα_eq))

private lemma zero_mem_of_card_image_pos {n N : ℕ} {x : Fin n → ℝ} (hN : 0 < N)
    (hcard : ((Finset.univ : Finset (Fin n)).image x).card = N) :
    (0 : ℝ) ∈ distanceSet x := by
  have hn : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    subst h0
    have hempty : (Finset.univ : Finset (Fin 0)).image x = ∅ := by simp
    rw [hempty, Finset.card_empty] at hcard
    omega
  exact zero_mem_distanceSet hn x

private lemma diff_mem_distanceSet_of_emb {n N : ℕ} {x : Fin n → ℝ}
    (z : Fin N ↪o ℝ) (hz : ∀ i : Fin N, z i ∈ (Finset.univ : Finset (Fin n)).image x)
    {i j : Fin N} (hij : i ≤ j) : z j - z i ∈ distanceSet x := by
  have hi := hz i
  have hj := hz j
  rw [Finset.mem_image] at hi hj
  obtain ⟨u, _, hu⟩ := hi
  obtain ⟨v, _, hv⟩ := hj
  rw [distanceSet_real_iff]
  refine ⟨v, u, ?_⟩
  rw [hu, hv, abs_of_nonneg (sub_nonneg.mpr (z.monotone hij))]

private lemma exists_pair_emb_eq_of_mem_distanceSet {n N : ℕ} {x : Fin n → ℝ}
    (hcard : ((Finset.univ : Finset (Fin n)).image x).card = N)
    {d : ℝ} (hd : d ∈ distanceSet x) :
    ∃ i j : Fin N, i ≤ j ∧
      ((Finset.univ : Finset (Fin n)).image x).orderEmbOfFin hcard j -
        ((Finset.univ : Finset (Fin n)).image x).orderEmbOfFin hcard i = d := by
  let S : Finset ℝ := (Finset.univ : Finset (Fin n)).image x
  let z : Fin N ↪o ℝ := S.orderEmbOfFin hcard
  rw [distanceSet_real_iff] at hd
  obtain ⟨u, v, huv⟩ := hd
  have hu : x u ∈ Set.range z := by
    rw [Finset.range_orderEmbOfFin S hcard]
    exact Finset.mem_image_of_mem x (Finset.mem_univ u)
  have hv : x v ∈ Set.range z := by
    rw [Finset.range_orderEmbOfFin S hcard]
    exact Finset.mem_image_of_mem x (Finset.mem_univ v)
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  dsimp [z, S] at ha hb
  rcases le_total a b with hab | hba
  · refine ⟨a, b, hab, ?_⟩
    rw [← ha, ← hb, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (z.monotone hab))] at huv
    exact huv
  · refine ⟨b, a, hba, ?_⟩
    rw [← ha, ← hb, abs_of_nonneg (sub_nonneg.mpr (z.monotone hba))] at huv
    exact huv

private lemma sub_eq_nat_mul_of_all_consec {N : ℕ} {z : Fin N ↪o ℝ} {p : ℝ}
    (hconsec : ∀ r : Fin (N - 1),
      ∃ k : ℕ, z ⟨r.1 + 1, by omega⟩ - z ⟨r.1, by omega⟩ = (k : ℝ) * p) :
    ∀ (d : ℕ) (i j : Fin N), j.1 = i.1 + d → ∃ k : ℕ, z j - z i = (k : ℝ) * p := by
  intro d
  induction d with
  | zero =>
      intro i j hij
      have heq : j = i := Fin.ext (by omega)
      subst heq
      exact ⟨0, by simp⟩
  | succ d ih =>
      intro i j hij
      let mid : Fin N := ⟨i.1 + d, by omega⟩
      obtain ⟨k₁, hk₁⟩ := ih i mid rfl
      obtain ⟨k₂, hk₂⟩ := hconsec ⟨i.1 + d, by omega⟩
      have hj : j = ⟨(i.1 + d) + 1, by omega⟩ := Fin.ext hij
      refine ⟨k₁ + k₂, ?_⟩
      rw [hj]
      push_cast
      linarith

private lemma add_pattern_of_sum {n N : ℕ} {x : Fin n → ℝ} {p : ℝ} {m : ℕ} {q : ℝ}
    (hN : 0 < N) (hcard : ((Finset.univ : Finset (Fin n)).image x).card = N)
    (hm : 0 < m) (hq_pos : 0 < q) (hq_not : ¬ IsPosPeriodMult p q)
    {a b c d u v : Fin N} (hab : a ≤ b) (hcd : c ≤ d) (huv : u ≤ v)
    (hz_mp : ((Finset.univ : Finset (Fin n)).image x).orderEmbOfFin hcard b -
      ((Finset.univ : Finset (Fin n)).image x).orderEmbOfFin hcard a = (m : ℝ) * p)
    (hz_q : ((Finset.univ : Finset (Fin n)).image x).orderEmbOfFin hcard d -
      ((Finset.univ : Finset (Fin n)).image x).orderEmbOfFin hcard c = q)
    (hz_sum : ((Finset.univ : Finset (Fin n)).image x).orderEmbOfFin hcard v -
      ((Finset.univ : Finset (Fin n)).image x).orderEmbOfFin hcard u = (m : ℝ) * p + q) :
    ∃ (m' : ℕ) (q' : ℝ), 0 < m' ∧ 0 < q' ∧ (∀ k : ℕ, q' ≠ (k : ℝ) * p) ∧
      ({0, (m' : ℝ) * p, q', (m' : ℝ) * p + q'} : Set ℝ) ⊆ distanceSet x := by
  let S : Finset ℝ := (Finset.univ : Finset (Fin n)).image x
  let z : Fin N ↪o ℝ := S.orderEmbOfFin hcard
  have hz_mem : ∀ i : Fin N, z i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S hcard i
  have h0_mem : (0 : ℝ) ∈ distanceSet x := zero_mem_of_card_image_pos hN hcard
  have hmp_mem : (m : ℝ) * p ∈ distanceSet x := by
    rw [← hz_mp]
    exact diff_mem_distanceSet_of_emb z hz_mem hab
  have hq_mem : q ∈ distanceSet x := by
    rw [← hz_q]
    exact diff_mem_distanceSet_of_emb z hz_mem hcd
  have hsum_mem : (m : ℝ) * p + q ∈ distanceSet x := by
    rw [← hz_sum]
    exact diff_mem_distanceSet_of_emb z hz_mem huv
  refine ⟨m, q, hm, hq_pos, forall_ne_nat_mul_of_pos_of_not hq_pos hq_not, ?_⟩
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨h0_mem, hmp_mem, hq_mem, hsum_mem⟩

private lemma exists_add_pattern_case_one {n N : ℕ} {x : Fin n → ℝ} {p : ℝ}
    (hN : 3 ≤ N)
    (hcard : ((Finset.univ : Finset (Fin n)).image x).card = N)
    (hβ : ∃ β ∈ distanceSet x, ∀ k : ℕ, β ≠ (k : ℝ) * p)
    (hconsec : ∃ r : Fin (N - 1), IsPosPeriodMult p
      (((Finset.univ : Finset (Fin n)).image x).orderEmbOfFin hcard ⟨r.1 + 1, by omega⟩ -
        ((Finset.univ : Finset (Fin n)).image x).orderEmbOfFin hcard ⟨r.1, by omega⟩)) :
    ∃ (m : ℕ) (q : ℝ), 0 < m ∧ 0 < q ∧ (∀ k : ℕ, q ≠ (k : ℝ) * p) ∧
      ({0, (m : ℝ) * p, q, (m : ℝ) * p + q} : Set ℝ) ⊆ distanceSet x := by
  let S : Finset ℝ := (Finset.univ : Finset (Fin n)).image x
  let z : Fin N ↪o ℝ := S.orderEmbOfFin hcard
  let P : ℕ → Prop := fun t ↦ ∃ h : t < N - 1,
    IsPosPeriodMult p (z ⟨t + 1, by omega⟩ - z ⟨t, by omega⟩)
  classical
  have hP_ex : ∃ t : ℕ, P t := by
    obtain ⟨r, hr⟩ := hconsec
    exact ⟨r.1, r.2, hr⟩
  let t : ℕ := Nat.find hP_ex
  have ht_spec : P t := Nat.find_spec hP_ex
  obtain ⟨ht_lt, ht_mult⟩ := ht_spec
  by_cases ht0 : 0 < t
  · obtain ⟨m, hm, hmt⟩ := ht_mult
    have hnot : ¬ P (t - 1) := Nat.find_min hP_ex (by omega)
    have hnot_mult : ¬ IsPosPeriodMult p
        (z ⟨(t - 1) + 1, by omega⟩ - z ⟨t - 1, by omega⟩) :=
      fun h ↦ hnot ⟨by omega, h⟩
    let i₀ : Fin N := ⟨t - 1, by omega⟩
    let i₁ : Fin N := ⟨t, by omega⟩
    let i₂ : Fin N := ⟨t + 1, by omega⟩
    let q : ℝ := z i₁ - z i₀
    have hi₀₁ : i₀ < i₁ := Fin.mk_lt_mk.mpr (by omega)
    have hi₁₂ : i₁ < i₂ := Fin.mk_lt_mk.mpr (by omega)
    have hq_pos : 0 < q := sub_pos.mpr (z.strictMono hi₀₁)
    have hq_not : ¬ IsPosPeriodMult p q := by
      have heq : (⟨(t - 1) + 1, by omega⟩ : Fin N) = i₁ := Fin.ext (by dsimp [i₁]; omega)
      simpa [q, i₀, heq] using hnot_mult
    have hmp_eq : z i₂ - z i₁ = (m : ℝ) * p := by dsimp [i₁, i₂]; exact hmt
    have hsum : z i₂ - z i₀ = (m : ℝ) * p + q := by dsimp [q]; linarith [hmp_eq]
    exact add_pattern_of_sum (by omega) hcard hm hq_pos hq_not hi₁₂.le hi₀₁.le
      (hi₀₁.trans hi₁₂).le hmp_eq rfl hsum
  · have ht_eq0 : t = 0 := by omega
    let Q : ℕ → Prop := fun s ↦ ∃ hs : s < N - 1,
      ¬ IsPosPeriodMult p (z ⟨s + 1, by omega⟩ - z ⟨s, by omega⟩)
    have hQ_ex : ∃ s : ℕ, Q s := by
      by_contra hno
      have hall : ∀ r : Fin (N - 1),
          ∃ k : ℕ, z ⟨r.1 + 1, by omega⟩ - z ⟨r.1, by omega⟩ = (k : ℝ) * p := by
        intro r
        by_contra hnot_r
        exact hno ⟨r.1, r.2, fun ⟨k, _, hk⟩ ↦ hnot_r ⟨k, hk⟩⟩
      obtain ⟨β, hβ_mem, hβ_ndiv⟩ := hβ
      obtain ⟨i, j, hij, hzij⟩ := exists_pair_emb_eq_of_mem_distanceSet hcard hβ_mem
      have hij_nat : i.1 ≤ j.1 := hij
      obtain ⟨k, hk⟩ := sub_eq_nat_mul_of_all_consec hall (j.1 - i.1) i j (by omega)
      exact hβ_ndiv k (hzij.symm.trans hk)
    let s : ℕ := Nat.find hQ_ex
    have hs_spec : Q s := Nat.find_spec hQ_ex
    obtain ⟨hs_lt, hs_not⟩ := hs_spec
    have hs_ne0 : s ≠ 0 := by
      intro hs0
      have h0mult : IsPosPeriodMult p (z ⟨0 + 1, by omega⟩ - z ⟨0, by omega⟩) := by
        simpa [ht_eq0] using ht_mult
      have h0not : ¬ IsPosPeriodMult p (z ⟨0 + 1, by omega⟩ - z ⟨0, by omega⟩) := by
        simpa [hs0] using hs_not
      exact h0not h0mult
    have hnot_Q : ¬ Q (s - 1) := Nat.find_min hQ_ex (by omega)
    have hs1_mult : IsPosPeriodMult p
        (z ⟨(s - 1) + 1, by omega⟩ - z ⟨s - 1, by omega⟩) := by
      by_contra hno
      exact hnot_Q ⟨by omega, hno⟩
    obtain ⟨m, hm, hms⟩ := hs1_mult
    let i₀ : Fin N := ⟨s - 1, by omega⟩
    let i₁ : Fin N := ⟨s, by omega⟩
    let i₂ : Fin N := ⟨s + 1, by omega⟩
    have hi₀₁ : i₀ < i₁ := Fin.mk_lt_mk.mpr (by omega)
    have hi₁₂ : i₁ < i₂ := Fin.mk_lt_mk.mpr (by omega)
    let q : ℝ := z i₂ - z i₁
    have hq_pos : 0 < q := sub_pos.mpr (z.strictMono hi₁₂)
    have hmp_eq : z i₁ - z i₀ = (m : ℝ) * p := by
      have heq : (⟨(s - 1) + 1, by omega⟩ : Fin N) = i₁ := Fin.ext (by dsimp [i₁]; omega)
      simpa [i₀, heq] using hms
    have hsum : z i₂ - z i₀ = (m : ℝ) * p + q := by dsimp [q]; linarith [hmp_eq]
    exact add_pattern_of_sum (by omega) hcard hm hq_pos hs_not hi₀₁.le hi₁₂.le
      (hi₀₁.trans hi₁₂).le hmp_eq rfl hsum

private lemma exists_add_pattern_case_two_lt {n N : ℕ} {x : Fin n → ℝ} {p : ℝ}
    (hN : 3 ≤ N)
    (hcard : ((Finset.univ : Finset (Fin n)).image x).card = N)
    (hno_consec : ∀ r : Fin (N - 1), ¬ IsPosPeriodMult p
      (((Finset.univ : Finset (Fin n)).image x).orderEmbOfFin hcard ⟨r.1 + 1, by omega⟩ -
        ((Finset.univ : Finset (Fin n)).image x).orderEmbOfFin hcard ⟨r.1, by omega⟩))
    (hlt : ∃ i j : Fin N, i < j ∧ j.1 < N - 1 ∧ IsPosPeriodMult p
      (((Finset.univ : Finset (Fin n)).image x).orderEmbOfFin hcard j -
        ((Finset.univ : Finset (Fin n)).image x).orderEmbOfFin hcard i)) :
    ∃ (m : ℕ) (q : ℝ), 0 < m ∧ 0 < q ∧ (∀ k : ℕ, q ≠ (k : ℝ) * p) ∧
      ({0, (m : ℝ) * p, q, (m : ℝ) * p + q} : Set ℝ) ⊆ distanceSet x := by
  let S : Finset ℝ := (Finset.univ : Finset (Fin n)).image x
  let z : Fin N ↪o ℝ := S.orderEmbOfFin hcard
  obtain ⟨i, j, hij, hj_lt, m, hm, hzij⟩ := hlt
  let j₁ : Fin N := ⟨j.1 + 1, by omega⟩
  let q : ℝ := z j₁ - z j
  have hj_lt1 : j < j₁ := Fin.mk_lt_mk.mpr (by omega)
  have hq_pos : 0 < q := sub_pos.mpr (z.strictMono hj_lt1)
  have hq_not : ¬ IsPosPeriodMult p q := hno_consec ⟨j.1, hj_lt⟩
  have hsum : z j₁ - z i = (m : ℝ) * p + q := by dsimp [q]; linarith [hzij]
  exact add_pattern_of_sum (by omega) hcard hm hq_pos hq_not hij.le hj_lt1.le
    (hij.trans hj_lt1).le hzij rfl hsum

/-- Repaired Lemma 3.1 (``): if `distanceSet x` contains a positive
multiple of `p` and a non-multiple of `p`, then there exist `m > 0` and `q > 0` (not an integer
multiple of `p`) such that either `{0, m * p, q, m * p + q}` or `{0, q, m * p - q, m * p}`
(with `q < m * p`) is contained in `distanceSet x`. -/
theorem exists_four_distance_pattern {n : ℕ} {x : Fin n → ℝ} {p : ℝ}
    (hα : ∃ α ∈ distanceSet x, 0 < α ∧ ∃ k : ℕ, 0 < k ∧ α = (k : ℝ) * p)
    (hβ : ∃ β ∈ distanceSet x, ∀ k : ℕ, β ≠ (k : ℝ) * p) :
    ∃ (m : ℕ) (q : ℝ), 0 < m ∧ 0 < q ∧ (∀ k : ℕ, q ≠ (k : ℝ) * p) ∧
      ((({0, (m : ℝ) * p, q, (m : ℝ) * p + q} : Set ℝ) ⊆ distanceSet x) ∨
        (q < (m : ℝ) * p ∧ ({0, q, (m : ℝ) * p - q, (m : ℝ) * p} : Set ℝ) ⊆ distanceSet x)) := by
  let S : Finset ℝ := (Finset.univ : Finset (Fin n)).image x
  have hN : 3 ≤ S.card := card_image_ge_three_of_period_witnesses hα hβ
  let N : ℕ := S.card
  have hcard : S.card = N := rfl
  let z : Fin N ↪o ℝ := S.orderEmbOfFin hcard
  have hz_mem : ∀ i : Fin N, z i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S hcard i
  by_cases hconsec : ∃ r : Fin (N - 1), IsPosPeriodMult p
      (z ⟨r.1 + 1, by omega⟩ - z ⟨r.1, by omega⟩)
  · obtain ⟨m, q, hm, hq, hq_ndiv, hsub⟩ := exists_add_pattern_case_one hN hcard hβ hconsec
    exact ⟨m, q, hm, hq, hq_ndiv, Or.inl hsub⟩
  · push Not at hconsec
    by_cases hlt : ∃ i j : Fin N, i < j ∧ j.1 < N - 1 ∧ IsPosPeriodMult p (z j - z i)
    · obtain ⟨m, q, hm, hq, hq_ndiv, hsub⟩ :=
        exists_add_pattern_case_two_lt hN hcard hconsec hlt
      exact ⟨m, q, hm, hq, hq_ndiv, Or.inl hsub⟩
    · push Not at hlt
      obtain ⟨α, hα_mem, hα_pos, m, hm, hα_eq⟩ := hα
      obtain ⟨i, j, hij, hzij⟩ := exists_pair_emb_eq_of_mem_distanceSet hcard hα_mem
      have hij_lt : i < j := by
        refine lt_of_le_of_ne hij ?_
        rintro rfl
        rw [sub_self] at hzij
        linarith
      have hj_ge : N - 1 ≤ j.1 := by
        by_contra hltj
        exact hlt i j hij_lt (by omega) ⟨m, hm, hzij.trans hα_eq⟩
      have hj_eq : j.1 = N - 1 := by omega
      have hi_ne : i.1 ≠ N - 2 := by
        intro hi_eq
        have hcon := hconsec ⟨N - 2, by omega⟩
        have heq_j : (⟨(N - 2) + 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [N]; omega)
        have heq_i : (⟨N - 2, by omega⟩ : Fin N) = i := Fin.ext hi_eq.symm
        rw [heq_j, heq_i] at hcon
        exact hcon ⟨m, hm, hzij.trans hα_eq⟩
      have hi_lt : i.1 < N - 2 := by
        have hij_nat : i.1 < j.1 := hij_lt
        omega
      let i₁ : Fin N := ⟨N - 2, by omega⟩
      have hii₁ : i < i₁ := Fin.mk_lt_mk.mpr hi_lt
      have hi₁j : i₁ < j := Fin.mk_lt_mk.mpr (by omega)
      let q : ℝ := z j - z i₁
      have hq_pos : 0 < q := sub_pos.mpr (z.strictMono hi₁j)
      have hq_not : ¬ IsPosPeriodMult p q := by
        have hcon := hconsec ⟨N - 2, by omega⟩
        have heq_j : (⟨(N - 2) + 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [N]; omega)
        rw [heq_j] at hcon
        exact hcon
      have hmp_eq : (m : ℝ) * p = z j - z i := (hzij.trans hα_eq).symm
      have hq_lt_mp : q < (m : ℝ) * p := by
        dsimp [q]
        rw [hmp_eq]
        linarith [z.strictMono hii₁]
      have h0_mem : (0 : ℝ) ∈ distanceSet x := zero_mem_of_card_image_pos (by omega) hcard
      have hq_mem : q ∈ distanceSet x := diff_mem_distanceSet_of_emb z hz_mem hi₁j.le
      have hsub_mem : (m : ℝ) * p - q ∈ distanceSet x := by
        have heq : (m : ℝ) * p - q = z i₁ - z i := by dsimp [q]; linarith [hmp_eq]
        rw [heq]
        exact diff_mem_distanceSet_of_emb z hz_mem hii₁.le
      have hmp_mem : (m : ℝ) * p ∈ distanceSet x := by
        rw [hmp_eq]
        exact diff_mem_distanceSet_of_emb z hz_mem hij_lt.le
      refine ⟨m, q, hm, hq_pos, forall_ne_nat_mul_of_pos_of_not hq_pos hq_not,
        Or.inr ⟨hq_lt_mp, ?_⟩⟩
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨h0_mem, hq_mem, hsub_mem, hmp_mem⟩

/-- Sharpened additive branch of Lemma 3.1: when `distanceSet x` additionally contains an element
`γ > α` strictly larger than the positive period multiple `α = k * p`, the additive four-distance
pattern `{0, m * p, q, m * p + q} ⊆ distanceSet x` always holds. -/
theorem exists_add_distance_pattern_of_lt {n : ℕ} {x : Fin n → ℝ} {p : ℝ}
    (hα : ∃ α ∈ distanceSet x, 0 < α ∧ (∃ k : ℕ, 0 < k ∧ α = (k : ℝ) * p) ∧
      ∃ γ ∈ distanceSet x, α < γ)
    (hβ : ∃ β ∈ distanceSet x, ∀ k : ℕ, β ≠ (k : ℝ) * p) :
    ∃ (m : ℕ) (q : ℝ), 0 < m ∧ 0 < q ∧ (∀ k : ℕ, q ≠ (k : ℝ) * p) ∧
      ({0, (m : ℝ) * p, q, (m : ℝ) * p + q} : Set ℝ) ⊆ distanceSet x := by
  let S : Finset ℝ := (Finset.univ : Finset (Fin n)).image x
  have hα' : ∃ α ∈ distanceSet x, 0 < α ∧ ∃ k : ℕ, 0 < k ∧ α = (k : ℝ) * p := by
    obtain ⟨α, h1, h2, h3, _⟩ := hα
    exact ⟨α, h1, h2, h3⟩
  have hN : 3 ≤ S.card := card_image_ge_three_of_period_witnesses hα' hβ
  let N : ℕ := S.card
  have hcard : S.card = N := rfl
  let z : Fin N ↪o ℝ := S.orderEmbOfFin hcard
  by_cases hconsec : ∃ r : Fin (N - 1), IsPosPeriodMult p
      (z ⟨r.1 + 1, by omega⟩ - z ⟨r.1, by omega⟩)
  · exact exists_add_pattern_case_one hN hcard hβ hconsec
  · push Not at hconsec
    by_cases hlt : ∃ i j : Fin N, i < j ∧ j.1 < N - 1 ∧ IsPosPeriodMult p (z j - z i)
    · exact exists_add_pattern_case_two_lt hN hcard hconsec hlt
    · push Not at hlt
      obtain ⟨α, hα_mem, hα_pos, ⟨m, hm, hα_eq⟩, γ, hγ_mem, hαγ⟩ := hα
      obtain ⟨i, j, hij, hzij⟩ := exists_pair_emb_eq_of_mem_distanceSet hcard hα_mem
      have hij_lt : i < j := by
        refine lt_of_le_of_ne hij ?_
        rintro rfl
        rw [sub_self] at hzij
        linarith
      have hj_ge : N - 1 ≤ j.1 := by
        by_contra hltj
        exact hlt i j hij_lt (by omega) ⟨m, hm, hzij.trans hα_eq⟩
      have hj_eq : j.1 = N - 1 := by omega
      obtain ⟨u, v, huv, hγ_eq⟩ := exists_pair_emb_eq_of_mem_distanceSet hcard hγ_mem
      let i₀ : Fin N := ⟨0, by omega⟩
      have hi₀_le : i₀ ≤ u := Fin.mk_le_mk.mpr (Nat.zero_le _)
      have hv_le : v ≤ j := Fin.mk_le_mk.mpr (by rw [hj_eq]; exact Nat.le_pred_of_lt v.isLt)
      have hγ_le : γ ≤ z j - z i₀ := by
        rw [← hγ_eq]
        linarith [z.monotone hi₀_le, z.monotone hv_le]
      have hzi_gt : z i₀ < z i := by
        have : z j - z i < z j - z i₀ := by linarith
        linarith
      have hi₀_lt : i₀ < i := z.strictMono.lt_iff_lt.mp hzi_gt
      have hi_lt_last : i.1 < N - 1 := by
        have hij_nat : i.1 < j.1 := hij_lt
        omega
      let q : ℝ := z i - z i₀
      have hq_pos : 0 < q := sub_pos.mpr hzi_gt
      have hq_not : ¬ IsPosPeriodMult p q := fun hq_mult ↦ hlt i₀ i hi₀_lt hi_lt_last hq_mult
      have hsum : z j - z i₀ = (m : ℝ) * p + q := by dsimp [q]; linarith [hzij, hα_eq]
      exact add_pattern_of_sum (by omega) hcard hm hq_pos hq_not hij_lt.le hi₀_lt.le
        (hi₀_lt.trans hij_lt).le (hzij.trans hα_eq) rfl hsum

end DistancePattern

/-! ## Feature Vector and Linear Independence (Lemma 3.5) -/

section FeatureLinearIndependence

/-- The four-dimensional feature vector `(exp (-x^2 / l₁^2), exp (-x^2 / l₂^2),
exp (cos (2π x / p) / s₁^2), exp (cos (2π x / p) / s₂^2))` appearing in the linear dependence
relation for the RBF-periodic mixed kernel model. -/
noncomputable def rbfPeriodicVec (l₁ l₂ s₁ s₂ p x : ℝ) : Fin 4 → ℝ :=
  ![Real.exp (-x ^ 2 / l₁ ^ 2), Real.exp (-x ^ 2 / l₂ ^ 2),
    Real.exp (Real.cos (2 * Real.pi * x / p) / s₁ ^ 2),
    Real.exp (Real.cos (2 * Real.pi * x / p) / s₂ ^ 2)]

/-- Definitional formula for `rbfPeriodicVec`. -/
theorem rbfPeriodicVec_def (l₁ l₂ s₁ s₂ p x : ℝ) :
    rbfPeriodicVec l₁ l₂ s₁ s₂ p x =
      ![Real.exp (-x ^ 2 / l₁ ^ 2), Real.exp (-x ^ 2 / l₂ ^ 2),
        Real.exp (Real.cos (2 * Real.pi * x / p) / s₁ ^ 2),
        Real.exp (Real.cos (2 * Real.pi * x / p) / s₂ ^ 2)] := rfl

/-- Evaluation formula for `rbfPeriodicVec`. -/
@[simp, grind =]
theorem rbfPeriodicVec_apply (l₁ l₂ s₁ s₂ p x : ℝ) :
    rbfPeriodicVec l₁ l₂ s₁ s₂ p x =
      ![Real.exp (-x ^ 2 / l₁ ^ 2), Real.exp (-x ^ 2 / l₂ ^ 2),
        Real.exp (Real.cos (2 * Real.pi * x / p) / s₁ ^ 2),
        Real.exp (Real.cos (2 * Real.pi * x / p) / s₂ ^ 2)] := rfl

/-- Cosine periodicity at integer multiples of `p`: `cos (2π (m * p) / p) = 1`. -/
theorem cos_two_pi_mul_nat_div (m : ℕ) {p : ℝ} (hp : p ≠ 0) :
    Real.cos (2 * Real.pi * ((m : ℝ) * p) / p) = 1 := by
  rw [show 2 * Real.pi * ((m : ℝ) * p) / p = ((m : ℤ) : ℝ) * (2 * Real.pi) by
    push_cast; field_simp [hp]]
  exact (Real.cos_eq_one_iff _).mpr ⟨m, rfl⟩

/-- Cosine periodicity under translation by `m * p`:
`cos (2π (m * p + q) / p) = cos (2π q / p)`. -/
theorem cos_two_pi_add_mul_nat_div (m : ℕ) {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    Real.cos (2 * Real.pi * ((m : ℝ) * p + q) / p) = Real.cos (2 * Real.pi * q / p) := by
  have heq : 2 * Real.pi * ((m : ℝ) * p + q) / p =
      2 * Real.pi * q / p + ((2 * (m : ℤ) : ℤ) : ℝ) * Real.pi := by
    push_cast
    field_simp [hp]
    ring
  rw [heq, Real.cos_add, Real.sin_int_mul_pi, mul_zero, sub_zero]
  have hcos1 : Real.cos (((2 * (m : ℤ) : ℤ) : ℝ) * Real.pi) = 1 := by
    rw [show (((2 * (m : ℤ) : ℤ) : ℝ) * Real.pi) = ((m : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring]
    exact (Real.cos_eq_one_iff _).mpr ⟨m, rfl⟩
  rw [hcos1, mul_one]

/-- When `q > 0` is not a natural-number multiple of `p > 0`, `cos (2π q / p) ≠ 1`. -/
theorem cos_two_pi_div_ne_one {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hq_ndiv : ∀ k : ℕ, q ≠ (k : ℝ) * p) :
    Real.cos (2 * Real.pi * q / p) ≠ 1 := by
  intro hcos
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos
  have hq_eq : q = (k : ℝ) * p := by
    have hk' : 2 * Real.pi * q / p = (k : ℝ) * (2 * Real.pi) := hk.symm
    field_simp [hp.ne'] at hk'
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    by_contra hle
    have hle' : (k : ℝ) ≤ 0 := le_of_not_gt hle
    have hmul_le : (k : ℝ) * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' hp.le
    linarith
  have hk_int : (0 : ℤ) < k := Int.cast_pos.mp hk_pos
  have hk_nat : (k : ℝ) = (k.toNat : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hk_int.le).symm
  exact hq_ndiv k.toNat (by rw [← hk_nat]; exact hq_eq)

private lemma one_div_sq_ne_of_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    1 / a ^ 2 ≠ 1 / b ^ 2 := by
  intro heq
  rw [div_eq_div_iff (pow_ne_zero 2 ha.ne') (pow_ne_zero 2 hb.ne')] at heq
  have hsq : (a - b) * (a + b) = 0 := by linarith
  rcases mul_eq_zero.mp hsq with hsub | hadd
  · exact hab (sub_eq_zero.mp hsub)
  · linarith

private lemma exp_neg_sq_lt_one {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    Real.exp (-a ^ 2 / l ^ 2) < 1 := by
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos ha)) (sq_pos_of_pos hl)

private lemma eq_zero_of_two_by_two {a₁ b₁ a₂ b₂ x y : ℝ}
    (h1 : x * a₁ + y * b₁ = 0) (h2 : x * a₂ + y * b₂ = 0)
    (hdet : a₁ * b₂ - b₁ * a₂ ≠ 0) : x = 0 ∧ y = 0 := by
  have hx : x * (a₁ * b₂ - b₁ * a₂) = 0 := by linear_combination b₂ * h1 - b₁ * h2
  have hy : y * (a₁ * b₂ - b₁ * a₂) = 0 := by linear_combination a₁ * h2 - a₂ * h1
  exact ⟨(mul_eq_zero.mp hx).resolve_right hdet, (mul_eq_zero.mp hy).resolve_right hdet⟩

/-- Lemma 3.5 (``, additive branch): for `l₁ ≠ l₂` and `s₁ ≠ s₂`,
the four feature vectors `rbfPeriodicVec l₁ l₂ s₁ s₂ p` evaluated at `{0, m * p, q, m * p + q}`
are linearly independent in `ℝ⁴`. -/
theorem linearIndependent_rbfPeriodicVec {m : ℕ} {p q l₁ l₂ s₁ s₂ : ℝ}
    (hm : 0 < m) (hp : 0 < p) (hq : 0 < q) (hq_ndiv : ∀ k : ℕ, q ≠ (k : ℝ) * p)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl : l₁ ≠ l₂)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs : s₁ ≠ s₂) :
    LinearIndependent ℝ
      (fun i : Fin 4 ↦
        rbfPeriodicVec l₁ l₂ s₁ s₂ p (![0, (m : ℝ) * p, q, (m : ℝ) * p + q] i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcos_mp : Real.cos (2 * Real.pi * ((m : ℝ) * p) / p) = 1 :=
    cos_two_pi_mul_nat_div m hp.ne'
  have hcos_add : Real.cos (2 * Real.pi * ((m : ℝ) * p + q) / p) =
      Real.cos (2 * Real.pi * q / p) :=
    cos_two_pi_add_mul_nat_div m hp.ne' q
  have hcos_ne : Real.cos (2 * Real.pi * q / p) ≠ 1 :=
    cos_two_pi_div_ne_one hp hq hq_ndiv
  have hs_inv_ne : 1 / s₁ ^ 2 ≠ 1 / s₂ ^ 2 := one_div_sq_ne_of_ne hs₁ hs₂ hs
  have hc2 : (g 0 + g 1) * Real.exp ((1 / s₁ ^ 2) * 1) +
      (g 2 + g 3) * Real.exp ((1 / s₁ ^ 2) * Real.cos (2 * Real.pi * q / p)) = 0 := by
    have h2 := congr_fun hg 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, rbfPeriodicVec_apply,
      mul_zero, zero_div, Real.cos_zero, hcos_mp, hcos_add] at h2
    rw [show (1 / s₁ ^ 2) * 1 = 1 / s₁ ^ 2 by ring,
      show (1 / s₁ ^ 2) * Real.cos (2 * Real.pi * q / p) =
        Real.cos (2 * Real.pi * q / p) / s₁ ^ 2 by ring]
    linarith
  have hc3 : (g 0 + g 1) * Real.exp ((1 / s₂ ^ 2) * 1) +
      (g 2 + g 3) * Real.exp ((1 / s₂ ^ 2) * Real.cos (2 * Real.pi * q / p)) = 0 := by
    have h3 := congr_fun hg 3
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, rbfPeriodicVec_apply,
      mul_zero, zero_div, Real.cos_zero, hcos_mp, hcos_add] at h3
    rw [show (1 / s₂ ^ 2) * 1 = 1 / s₂ ^ 2 by ring,
      show (1 / s₂ ^ 2) * Real.cos (2 * Real.pi * q / p) =
        Real.cos (2 * Real.pi * q / p) / s₂ ^ 2 by ring]
    linarith
  have hdet_s := det_two_exp_vectors_ne_zero hs_inv_ne hcos_ne.symm
  obtain ⟨hg01, hg23⟩ := eq_zero_of_two_by_two hc2 hc3 (fun h ↦ hdet_s (by linarith))
  have hg0_eq : g 0 = -g 1 := eq_neg_of_add_eq_zero_left hg01
  have hg2_eq : g 2 = -g 3 := eq_neg_of_add_eq_zero_left hg23
  have hc0 : g 1 * (Real.exp (-((m : ℝ) * p) ^ 2 / l₁ ^ 2) - 1) +
      g 3 * (Real.exp (-((m : ℝ) * p + q) ^ 2 / l₁ ^ 2) - Real.exp (-q ^ 2 / l₁ ^ 2)) = 0 := by
    have h0 := congr_fun hg 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      rbfPeriodicVec_apply, neg_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero] at h0
    rw [hg0_eq, hg2_eq] at h0
    linarith
  have hc1 : g 1 * (Real.exp (-((m : ℝ) * p) ^ 2 / l₂ ^ 2) - 1) +
      g 3 * (Real.exp (-((m : ℝ) * p + q) ^ 2 / l₂ ^ 2) - Real.exp (-q ^ 2 / l₂ ^ 2)) = 0 := by
    have h1 := congr_fun hg 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      rbfPeriodicVec_apply, neg_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero] at h1
    rw [hg0_eq, hg2_eq] at h1
    linarith
  have hmp_pos : (0 : ℝ) < (m : ℝ) * p := mul_pos (Nat.cast_pos.mpr hm) hp
  have hdet_l := det_rbfShift_ne_zero hmp_pos hq hl₁ hl₂ hl
  obtain ⟨hg1, hg3⟩ := eq_zero_of_two_by_two hc0 hc1 (fun h ↦ hdet_l (by linarith))
  have hg0 : g 0 = 0 := by rw [hg0_eq, hg1, neg_zero]
  have hg2 : g 2 = 0 := by rw [hg2_eq, hg3, neg_zero]
  intro i
  fin_cases i <;> assumption

end FeatureLinearIndependence

/-! ## Theorem 1: Identifiability of the RBF-Periodic Mixed Kernel Model -/

section Identifiability

private lemma rbfPeriodic_kernel_eq_of_mem_distanceSet {n : ℕ} {x : Fin n → ℝ}
    {σ₁ l₁ τ₁ s₁ σ₂ l₂ τ₂ s₂ p : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hgram : rbfGramMatrix σ₁ l₁ x + periodicGramMatrix τ₁ s₁ p x =
      rbfGramMatrix σ₂ l₂ x + periodicGramMatrix τ₂ s₂ p x)
    {d : ℝ} (hd : d ∈ distanceSet x) :
    σ₁ ^ 2 * Real.exp (-d ^ 2 / l₁ ^ 2) +
        τ₁ ^ 2 * Real.exp (-1 / s₁ ^ 2) * Real.exp (Real.cos (2 * Real.pi * d / p) / s₁ ^ 2) =
      σ₂ ^ 2 * Real.exp (-d ^ 2 / l₂ ^ 2) +
        τ₂ ^ 2 * Real.exp (-1 / s₂ ^ 2) * Real.exp (Real.cos (2 * Real.pi * d / p) / s₂ ^ 2) := by
  rw [distanceSet_real_iff] at hd
  obtain ⟨i, j, hij⟩ := hd
  have hentry := congr_fun (congr_fun hgram i) j
  simp only [Matrix.add_apply, rbfGramMatrix_apply, periodicGramMatrix_apply] at hentry
  rw [rbfKernel_real_apply, rbfKernel_real_apply,
    periodicKernel_eq_exp_cos hs₁.ne', periodicKernel_eq_exp_cos hs₂.ne'] at hentry
  have hsq : (x i - x j) ^ 2 = d ^ 2 := by rw [← hij, sq_abs]
  have hcos : Real.cos (2 * Real.pi * (x i - x j) / p) = Real.cos (2 * Real.pi * d / p) := by
    have hd_nonneg : 0 ≤ d := hij ▸ abs_nonneg (x i - x j)
    rcases (abs_eq hd_nonneg).mp hij with hpos | hneg
    · rw [hpos]
    · rw [hneg, show 2 * Real.pi * -d / p = -(2 * Real.pi * d / p) by ring, Real.cos_neg]
  rw [hsq, hcos] at hentry
  exact hentry

private lemma not_ne_lengthscale_and_ne_periodScale {n : ℕ} {x : Fin n → ℝ}
    {σ₁ l₁ τ₁ s₁ σ₂ l₂ τ₂ s₂ p : ℝ}
    (hσ₁ : 0 < σ₁) (hl₁ : 0 < l₁) (hs₁ : 0 < s₁)
    (hl₂ : 0 < l₂) (hs₂ : 0 < s₂) (hp : 0 < p)
    {m : ℕ} {q : ℝ} (hm : 0 < m) (hq : 0 < q) (hq_ndiv : ∀ k : ℕ, q ≠ (k : ℝ) * p)
    (hsub : ({0, (m : ℝ) * p, q, (m : ℝ) * p + q} : Set ℝ) ⊆ distanceSet x)
    (hgram : rbfGramMatrix σ₁ l₁ x + periodicGramMatrix τ₁ s₁ p x =
      rbfGramMatrix σ₂ l₂ x + periodicGramMatrix τ₂ s₂ p x)
    (hl : l₁ ≠ l₂) (hs : s₁ ≠ s₂) : False := by
  let pts : Fin 4 → ℝ := ![0, (m : ℝ) * p, q, (m : ℝ) * p + q]
  let V : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i ↦ rbfPeriodicVec l₁ l₂ s₁ s₂ p (pts i)
  let c : Fin 4 → ℝ :=
    ![σ₁ ^ 2, -σ₂ ^ 2, τ₁ ^ 2 * Real.exp (-1 / s₁ ^ 2), -τ₂ ^ 2 * Real.exp (-1 / s₂ ^ 2)]
  have hmul : V.mulVec c = 0 := by
    ext i
    have hmem : pts i ∈ distanceSet x := by
      apply hsub
      fin_cases i <;> simp [pts]
    have heq := rbfPeriodic_kernel_eq_of_mem_distanceSet hs₁ hs₂ hgram hmem
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_four, V, Matrix.of_apply,
      rbfPeriodicVec_apply, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hc0' := congr_fun hc0 0
    simp only [c, Matrix.cons_val_zero, Pi.zero_apply] at hc0'
    exact (sq_pos_of_pos hσ₁).ne' hc0'
  have hdet : V.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc_ne, hmul⟩
  have hdetT : V.transpose.det = 0 := by rw [Matrix.det_transpose, hdet]
  obtain ⟨g, hg_ne, hVg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hlin : ∑ i : Fin 4, g i • rbfPeriodicVec l₁ l₂ s₁ s₂ p (pts i) = 0 := by
    ext j
    have hj := congr_fun hVg j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_four] at hj ⊢
    linarith
  have hli := linearIndependent_rbfPeriodicVec hm hp hq hq_ndiv hl₁ hl₂ hl hs₁ hs₂ hs
  rw [Fintype.linearIndependent_iff] at hli
  exact hg_ne (funext (hli g hlin))

private lemma not_eq_lengthscale_and_ne_periodScale {n : ℕ} {x : Fin n → ℝ}
    {σ₁ l₁ τ₁ s₁ σ₂ l₂ τ₂ s₂ p : ℝ}
    (hl₁ : 0 < l₁) (hτ₁ : 0 < τ₁) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hp : 0 < p)
    {m : ℕ} {q : ℝ} (hm : 0 < m) (hq : 0 < q) (hq_ndiv : ∀ k : ℕ, q ≠ (k : ℝ) * p)
    (hsub : ({0, (m : ℝ) * p, q, (m : ℝ) * p + q} : Set ℝ) ⊆ distanceSet x)
    (hgram : rbfGramMatrix σ₁ l₁ x + periodicGramMatrix τ₁ s₁ p x =
      rbfGramMatrix σ₂ l₂ x + periodicGramMatrix τ₂ s₂ p x)
    (hl : l₁ = l₂) (hs : s₁ ≠ s₂) : False := by
  subst hl
  have h0 := rbfPeriodic_kernel_eq_of_mem_distanceSet hs₁ hs₂ hgram (hsub (by simp : (0 : ℝ) ∈ _))
  have hmp := rbfPeriodic_kernel_eq_of_mem_distanceSet hs₁ hs₂ hgram
    (hsub (by simp : (m : ℝ) * p ∈ _))
  have hq_eq := rbfPeriodic_kernel_eq_of_mem_distanceSet hs₁ hs₂ hgram (hsub (by simp : q ∈ _))
  have hcos_mp : Real.cos (2 * Real.pi * ((m : ℝ) * p) / p) = 1 :=
    cos_two_pi_mul_nat_div m hp.ne'
  simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
    mul_zero, Real.cos_zero] at h0
  rw [hcos_mp] at hmp
  have hσ_diff : (σ₁ ^ 2 - σ₂ ^ 2) * (1 - Real.exp (-((m : ℝ) * p) ^ 2 / l₁ ^ 2)) = 0 := by
    linarith
  have hmp_pos : (0 : ℝ) < (m : ℝ) * p := mul_pos (Nat.cast_pos.mpr hm) hp
  have hexp_lt : Real.exp (-((m : ℝ) * p) ^ 2 / l₁ ^ 2) < 1 := exp_neg_sq_lt_one hmp_pos hl₁
  have hσ_sq : σ₁ ^ 2 = σ₂ ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hσ_diff).resolve_right (sub_pos.mpr hexp_lt).ne')
  let A₁ : ℝ := τ₁ ^ 2 * Real.exp (-1 / s₁ ^ 2)
  let A₂ : ℝ := τ₂ ^ 2 * Real.exp (-1 / s₂ ^ 2)
  have heq0 : A₁ * Real.exp ((1 / s₁ ^ 2) * 1) + (-A₂) * Real.exp ((1 / s₂ ^ 2) * 1) = 0 := by
    dsimp [A₁, A₂]
    rw [show (1 / s₁ ^ 2) * 1 = 1 / s₁ ^ 2 by ring,
      show (1 / s₂ ^ 2) * 1 = 1 / s₂ ^ 2 by ring]
    linarith [hσ_sq, h0]
  have heqq : A₁ * Real.exp ((1 / s₁ ^ 2) * Real.cos (2 * Real.pi * q / p)) +
      (-A₂) * Real.exp ((1 / s₂ ^ 2) * Real.cos (2 * Real.pi * q / p)) = 0 := by
    dsimp [A₁, A₂]
    rw [hσ_sq] at hq_eq
    rw [show (1 / s₁ ^ 2) * Real.cos (2 * Real.pi * q / p) =
        Real.cos (2 * Real.pi * q / p) / s₁ ^ 2 by ring,
      show (1 / s₂ ^ 2) * Real.cos (2 * Real.pi * q / p) =
        Real.cos (2 * Real.pi * q / p) / s₂ ^ 2 by ring]
    linarith [hq_eq]
  have hs_inv_ne : 1 / s₁ ^ 2 ≠ 1 / s₂ ^ 2 := one_div_sq_ne_of_ne hs₁ hs₂ hs
  have hcos_ne := cos_two_pi_div_ne_one hp hq hq_ndiv
  have hdet := det_two_exp_vectors_ne_zero hs_inv_ne hcos_ne.symm
  obtain ⟨hA₁0, _⟩ := eq_zero_of_two_by_two heq0 heqq (fun h ↦ hdet (by linarith))
  have hA₁_pos : 0 < A₁ := mul_pos (sq_pos_of_pos hτ₁) (Real.exp_pos _)
  exact hA₁_pos.ne' hA₁0

private lemma not_ne_lengthscale_and_eq_periodScale {n : ℕ} {x : Fin n → ℝ}
    {σ₁ l₁ τ₁ s₁ σ₂ l₂ τ₂ s₂ p : ℝ}
    (hσ₁ : 0 < σ₁) (hl₁ : 0 < l₁) (hs₁ : 0 < s₁)
    (hl₂ : 0 < l₂) (hp : 0 < p)
    {m : ℕ} {q : ℝ} (hm : 0 < m) (hq : 0 < q)
    (hsub : ({0, (m : ℝ) * p, q, (m : ℝ) * p + q} : Set ℝ) ⊆ distanceSet x)
    (hgram : rbfGramMatrix σ₁ l₁ x + periodicGramMatrix τ₁ s₁ p x =
      rbfGramMatrix σ₂ l₂ x + periodicGramMatrix τ₂ s₂ p x)
    (hl : l₁ ≠ l₂) (hs : s₁ = s₂) : False := by
  subst hs
  have h0 := rbfPeriodic_kernel_eq_of_mem_distanceSet hs₁ hs₁ hgram (hsub (by simp : (0 : ℝ) ∈ _))
  have hmp := rbfPeriodic_kernel_eq_of_mem_distanceSet hs₁ hs₁ hgram
    (hsub (by simp : (m : ℝ) * p ∈ _))
  have hq_eq := rbfPeriodic_kernel_eq_of_mem_distanceSet hs₁ hs₁ hgram (hsub (by simp : q ∈ _))
  have hadd := rbfPeriodic_kernel_eq_of_mem_distanceSet hs₁ hs₁ hgram
    (hsub (by simp : (m : ℝ) * p + q ∈ _))
  have hcos_mp : Real.cos (2 * Real.pi * ((m : ℝ) * p) / p) = 1 :=
    cos_two_pi_mul_nat_div m hp.ne'
  have hcos_add : Real.cos (2 * Real.pi * ((m : ℝ) * p + q) / p) =
      Real.cos (2 * Real.pi * q / p) :=
    cos_two_pi_add_mul_nat_div m hp.ne' q
  simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
    mul_zero, Real.cos_zero] at h0
  rw [hcos_mp] at hmp
  rw [hcos_add] at hadd
  have hsys1 : σ₁ ^ 2 * (Real.exp (-((m : ℝ) * p) ^ 2 / l₁ ^ 2) - 1) -
      σ₂ ^ 2 * (Real.exp (-((m : ℝ) * p) ^ 2 / l₂ ^ 2) - 1) = 0 := by linarith
  have hsys2 : σ₁ ^ 2 * (Real.exp (-((m : ℝ) * p + q) ^ 2 / l₁ ^ 2) - Real.exp (-q ^ 2 / l₁ ^ 2)) -
      σ₂ ^ 2 * (Real.exp (-((m : ℝ) * p + q) ^ 2 / l₂ ^ 2) - Real.exp (-q ^ 2 / l₂ ^ 2)) = 0 := by
    linarith
  have hmp_pos : (0 : ℝ) < (m : ℝ) * p := mul_pos (Nat.cast_pos.mpr hm) hp
  have hdet := det_rbfShift_ne_zero hmp_pos hq hl₁ hl₂ hl
  have hσ_sq0 : σ₁ ^ 2 = 0 := by
    have hprod : σ₁ ^ 2 * ((Real.exp (-((m : ℝ) * p) ^ 2 / l₁ ^ 2) - 1) *
        (Real.exp (-((m : ℝ) * p + q) ^ 2 / l₂ ^ 2) - Real.exp (-q ^ 2 / l₂ ^ 2)) -
        (Real.exp (-((m : ℝ) * p) ^ 2 / l₂ ^ 2) - 1) *
        (Real.exp (-((m : ℝ) * p + q) ^ 2 / l₁ ^ 2) - Real.exp (-q ^ 2 / l₁ ^ 2))) = 0 := by
      linear_combination
        (Real.exp (-((m : ℝ) * p + q) ^ 2 / l₂ ^ 2) - Real.exp (-q ^ 2 / l₂ ^ 2)) * hsys1 -
        (Real.exp (-((m : ℝ) * p) ^ 2 / l₂ ^ 2) - 1) * hsys2
    exact (mul_eq_zero.mp hprod).resolve_right hdet
  exact (sq_pos_of_pos hσ₁).ne' hσ_sq0

private lemma eq_scales_of_eq_lengthscale_and_eq_periodScale {n : ℕ} {x : Fin n → ℝ}
    {σ₁ l₁ τ₁ s₁ σ₂ τ₂ p : ℝ}
    (hσ₁ : 0 < σ₁) (hl₁ : 0 < l₁) (hτ₁ : 0 < τ₁) (hs₁ : 0 < s₁)
    (hσ₂ : 0 < σ₂) (hτ₂ : 0 < τ₂) (hp : 0 < p)
    {m : ℕ} {q : ℝ} (hm : 0 < m)
    (hsub : ({0, (m : ℝ) * p, q, (m : ℝ) * p + q} : Set ℝ) ⊆ distanceSet x)
    (hgram : rbfGramMatrix σ₁ l₁ x + periodicGramMatrix τ₁ s₁ p x =
      rbfGramMatrix σ₂ l₁ x + periodicGramMatrix τ₂ s₁ p x) :
    σ₁ = σ₂ ∧ τ₁ = τ₂ := by
  have h0 := rbfPeriodic_kernel_eq_of_mem_distanceSet hs₁ hs₁ hgram (hsub (by simp : (0 : ℝ) ∈ _))
  have hmp := rbfPeriodic_kernel_eq_of_mem_distanceSet hs₁ hs₁ hgram
    (hsub (by simp : (m : ℝ) * p ∈ _))
  have hcos_mp : Real.cos (2 * Real.pi * ((m : ℝ) * p) / p) = 1 :=
    cos_two_pi_mul_nat_div m hp.ne'
  simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
    mul_zero, Real.cos_zero] at h0
  rw [hcos_mp] at hmp
  have hσ_diff : (σ₁ ^ 2 - σ₂ ^ 2) * (1 - Real.exp (-((m : ℝ) * p) ^ 2 / l₁ ^ 2)) = 0 := by
    linarith
  have hmp_pos : (0 : ℝ) < (m : ℝ) * p := mul_pos (Nat.cast_pos.mpr hm) hp
  have hexp_lt : Real.exp (-((m : ℝ) * p) ^ 2 / l₁ ^ 2) < 1 := exp_neg_sq_lt_one hmp_pos hl₁
  have hσ_sq : σ₁ ^ 2 = σ₂ ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hσ_diff).resolve_right (sub_pos.mpr hexp_lt).ne')
  have hτ_diff : (τ₂ ^ 2 - τ₁ ^ 2) * (Real.exp (-1 / s₁ ^ 2) * Real.exp (1 / s₁ ^ 2)) = 0 := by
    linarith [hσ_sq]
  have hexp_prod_pos : 0 < Real.exp (-1 / s₁ ^ 2) * Real.exp (1 / s₁ ^ 2) :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hτ_sq : τ₁ ^ 2 = τ₂ ^ 2 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hτ_diff).resolve_right hexp_prod_pos.ne')).symm
  have hσ : σ₁ = σ₂ := by
    have hmul : (σ₁ - σ₂) * (σ₁ + σ₂) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (by linarith))
  have hτ : τ₁ = τ₂ := by
    have hmul : (τ₁ - τ₂) * (τ₁ + τ₂) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (by linarith))
  exact ⟨hσ, hτ⟩

/-- Theorem 1 (``, additive pattern form): if `distanceSet x` contains
`{0, m * p, q, m * p + q}` with `m > 0`, `q > 0`, and `q` not an integer multiple of `p`, then
equality of the RBF-periodic summed Gram matrices forces equality of all four positive kernel
parameters `(σ₁, l₁, τ₁, s₁) = (σ₂, l₂, τ₂, s₂)`. -/
theorem identifiable_rbfPeriodic_of_add_pattern {n : ℕ} {x : Fin n → ℝ}
    {σ₁ l₁ τ₁ s₁ σ₂ l₂ τ₂ s₂ p : ℝ}
    (hσ₁ : 0 < σ₁) (hl₁ : 0 < l₁) (hτ₁ : 0 < τ₁) (hs₁ : 0 < s₁)
    (hσ₂ : 0 < σ₂) (hl₂ : 0 < l₂) (hτ₂ : 0 < τ₂) (hs₂ : 0 < s₂)
    (hp : 0 < p) {m : ℕ} {q : ℝ} (hm : 0 < m) (hq : 0 < q)
    (hq_ndiv : ∀ k : ℕ, q ≠ (k : ℝ) * p)
    (hsub : ({0, (m : ℝ) * p, q, (m : ℝ) * p + q} : Set ℝ) ⊆ distanceSet x)
    (hgram : rbfGramMatrix σ₁ l₁ x + periodicGramMatrix τ₁ s₁ p x =
      rbfGramMatrix σ₂ l₂ x + periodicGramMatrix τ₂ s₂ p x) :
    σ₁ = σ₂ ∧ l₁ = l₂ ∧ τ₁ = τ₂ ∧ s₁ = s₂ := by
  by_cases hl : l₁ = l₂
  · by_cases hs : s₁ = s₂
    · subst hl hs
      obtain ⟨hσ, hτ⟩ := eq_scales_of_eq_lengthscale_and_eq_periodScale
        hσ₁ hl₁ hτ₁ hs₁ hσ₂ hτ₂ hp hm hsub hgram
      exact ⟨hσ, rfl, hτ, rfl⟩
    · exact absurd hgram (fun hg ↦
        not_eq_lengthscale_and_ne_periodScale hl₁ hτ₁ hs₁ hs₂ hp hm hq hq_ndiv hsub hg hl hs)
  · by_cases hs : s₁ = s₂
    · exact absurd hgram (fun hg ↦
        not_ne_lengthscale_and_eq_periodScale hσ₁ hl₁ hs₁ hl₂ hp hm hq hsub hg hl hs)
    · exact absurd hgram (fun hg ↦
        not_ne_lengthscale_and_ne_periodScale hσ₁ hl₁ hs₁ hl₂ hs₂ hp hm hq hq_ndiv hsub hg hl hs)

/-- Repaired Theorem 1 (``): if `distanceSet x` contains a positive
multiple `α` of `p`, a distance `γ > α`, and a non-multiple `β` of `p`, then equality of the
RBF-periodic Gram matrices uniquely determines `(σ, l, τ, s)`. -/
theorem identifiable_rbfPeriodic_of_lt_max {n : ℕ} {x : Fin n → ℝ}
    {σ₁ l₁ τ₁ s₁ σ₂ l₂ τ₂ s₂ p : ℝ}
    (hσ₁ : 0 < σ₁) (hl₁ : 0 < l₁) (hτ₁ : 0 < τ₁) (hs₁ : 0 < s₁)
    (hσ₂ : 0 < σ₂) (hl₂ : 0 < l₂) (hτ₂ : 0 < τ₂) (hs₂ : 0 < s₂)
    (hp : 0 < p)
    (hα : ∃ α ∈ distanceSet x, 0 < α ∧ (∃ k : ℕ, 0 < k ∧ α = (k : ℝ) * p) ∧
      ∃ γ ∈ distanceSet x, α < γ)
    (hβ : ∃ β ∈ distanceSet x, ∀ k : ℕ, β ≠ (k : ℝ) * p)
    (hgram : rbfGramMatrix σ₁ l₁ x + periodicGramMatrix τ₁ s₁ p x =
      rbfGramMatrix σ₂ l₂ x + periodicGramMatrix τ₂ s₂ p x) :
    σ₁ = σ₂ ∧ l₁ = l₂ ∧ τ₁ = τ₂ ∧ s₁ = s₂ := by
  obtain ⟨m, q, hm, hq, hq_ndiv, hsub⟩ := exists_add_distance_pattern_of_lt hα hβ
  exact identifiable_rbfPeriodic_of_add_pattern hσ₁ hl₁ hτ₁ hs₁ hσ₂ hl₂ hτ₂ hs₂ hp hm hq
    hq_ndiv hsub hgram

/-- Path-space Gaussian process law identifiability corollary for Theorem 1: equality of two
centered RBF-periodic Gaussian process laws yields identifiability of `(σ, l, τ, s)` whenever
a finite configuration `x : Fin n → ℝ` satisfies the distance-set hypotheses of
`identifiable_rbfPeriodic_of_lt_max`. -/
theorem identifiable_rbfPeriodic_gaussianProcessLaw {n : ℕ} {x : Fin n → ℝ}
    {σ₁ l₁ τ₁ s₁ σ₂ l₂ τ₂ s₂ p : ℝ}
    (hσ₁ : 0 < σ₁) (hl₁ : 0 < l₁) (hτ₁ : 0 < τ₁) (hs₁ : 0 < s₁)
    (hσ₂ : 0 < σ₂) (hl₂ : 0 < l₂) (hτ₂ : 0 < τ₂) (hs₂ : 0 < s₂)
    (hp : 0 < p)
    (hα : ∃ α ∈ distanceSet x, 0 < α ∧ (∃ k : ℕ, 0 < k ∧ α = (k : ℝ) * p) ∧
      ∃ γ ∈ distanceSet x, α < γ)
    (hβ : ∃ β ∈ distanceSet x, ∀ k : ℕ, β ≠ (k : ℝ) * p)
    {hK₁ : ProbabilityTheory.IsCovarianceKernel
      (fun u v ↦ rbfKernel σ₁ l₁ u v + periodicKernel τ₁ s₁ p u v)}
    {hK₂ : ProbabilityTheory.IsCovarianceKernel
      (fun u v ↦ rbfKernel σ₂ l₂ u v + periodicKernel τ₂ s₂ p u v)}
    (hlaw : ProbabilityTheory.gaussianProcessLaw 0
        (fun u v ↦ rbfKernel σ₁ l₁ u v + periodicKernel τ₁ s₁ p u v) hK₁ =
      ProbabilityTheory.gaussianProcessLaw 0
        (fun u v ↦ rbfKernel σ₂ l₂ u v + periodicKernel τ₂ s₂ p u v) hK₂) :
    σ₁ = σ₂ ∧ l₁ = l₂ ∧ τ₁ = τ₂ ∧ s₁ = s₂ :=
  identifiable_rbfPeriodic_of_lt_max hσ₁ hl₁ hτ₁ hs₁ hσ₂ hl₂ hτ₂ hs₂ hp hα hβ
    (gramMatrix_eq_of_gaussianProcessLaw_eq_rbfPeriodic hlaw x)

end Identifiability

end Papers.arxiv_2108_04715

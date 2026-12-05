module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alba Cervera-Lierta, Mario Krenn, Alán
   Aspuru-Guzik, "Design of quantum optical experiments with logic artificial intelligence",
   arXiv:2109.13273, https://arxiv.org/abs/2109.13273, DOI:
   https://doi.org/10.22331/q-2022-10-13-836. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_13273.GraphOptics

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import PaperLib.Combinatorics.SimpleGraph.Ghz.Basic
import PaperLib.Combinatorics.SimpleGraph.Ghz.Bogdanov
import TauCeti.Combinatorics.Graph.Matching.Basic

/-!
# Appendix Benchmark States, Constructive GHZ Graphs, and Bogdanov's Theorem

Formalizes the Appendix benchmark states (`main.tex:324-367`), constructive monochromatic graph
realizations for `|GHZ_{4,3}⟩` and `|GHZ_{2m,2}⟩`, and the positive-weight impossibility theorem
attributed to Bogdanov (2017) (`main.tex:99`) via `PaperLib.Combinatorics.SimpleGraph.Ghz.Bogdanov`.

## Main definitions

* `heraldZero`, `uniformSupportState`: heralded 4-party state construction and equal-superposition
  states (`main.tex:221, 335`).
* `psi544`, `psi644`, `psi654`, `psi955`, `psi544Star`, `psi644Star`: explicit benchmark states
  from the Appendix (`main.tex:336-363`).

## Main results

* `uniformSupportState_norm_sq_eq_one`: unit normalization of all nonempty uniform benchmark states.
* `exists_monoGeneratesState_ghz_four_three`: constructive monochromatic `K₄` realization of
  `|GHZ_{4,3}⟩` (`main.tex:198, 330`).
* `exists_monoGeneratesState_ghz_two`, `exists_monoGeneratesState_ghz_six_two_and_eight_two`:
  constructive alternating `2m`-cycle realizations of `|GHZ_{2m,2}⟩` (`m ≥ 1`), including
  `|GHZ_{6,2}⟩` and `|GHZ_{8,2}⟩` (`main.tex:331-332`).
* `not_exists_nonneg_bichromatic_ghz`: Bogdanov's (2017) impossibility for nonnegative real
  bi-chromatic edge weights (`n = 2m ≥ 6`, `d ≥ 3`, `main.tex:99`), bridged directly to
  `PaperLib.Combinatorics.SimpleGraph.Ghz.Bogdanov`.
-/

public section

open scoped BigOperators
open TauCeti

namespace Papers.arxiv_2109_13273

/-! ### 1. Heralded and SRV Benchmark States (Appendix, `main.tex:335-363`) -/

/-- Heralding a 3-party state `|ψ⟩` with a fourth photon in mode `|0⟩`, yielding `|ψ⟩|0⟩`
(`main.tex:221, 335`). -/
def heraldZero {d : ℕ} (hd : 0 < d) (ψ : VertexColoring 3 d → ℂ) : VertexColoring 4 d → ℂ :=
  fun c ↦ if c 3 = ⟨0, hd⟩ then ψ (fun i : Fin 3 ↦ c ⟨i.val, by omega⟩) else 0

/-- Equal-superposition state over a `Finset` of basis colorings. -/
noncomputable def uniformSupportState {n d : ℕ} (S : Finset (VertexColoring n d)) :
    VertexColoring n d → ℂ :=
  fun c ↦ if c ∈ S then ((Real.sqrt (S.card : ℝ) : ℂ)⁻¹) else 0

/-- Every nonempty uniform superposition state has unit `ℓ²`-norm. -/
theorem uniformSupportState_norm_sq_eq_one {n d : ℕ} {S : Finset (VertexColoring n d)}
    (hS : S.Nonempty) :
    ∑ c : VertexColoring n d, ‖uniformSupportState S c‖ ^ 2 = 1 := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun c _ hc ↦ by simp [uniformSupportState, hc])]
  have hterm : ∀ c ∈ S, ‖uniformSupportState S c‖ ^ 2 = (S.card : ℝ)⁻¹ := fun c hc ↦ by
    have hval : uniformSupportState S c = (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) := by
      simp [uniformSupportState, hc]
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
      inv_pow, Real.sq_sqrt hpos.le]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']

/-- Benchmark state `|Ψ_{544}⟩` (representable; `main.tex:336-339`). -/
noncomputable def psi544 : VertexColoring 3 5 → ℂ :=
  uniformSupportState {![0, 0, 0], ![1, 1, 1], ![2, 2, 2], ![3, 3, 0], ![4, 1, 3]}

/-- Benchmark state `|Ψ_{644}⟩` (representable; `main.tex:340-343`). -/
noncomputable def psi644 : VertexColoring 3 6 → ℂ :=
  uniformSupportState {![0, 0, 0], ![1, 1, 1], ![2, 2, 2], ![3, 3, 0], ![4, 1, 3], ![5, 1, 2]}

/-- Benchmark state `|Ψ_{654}⟩` (representable; `main.tex:344-347`). -/
noncomputable def psi654 : VertexColoring 3 6 → ℂ :=
  uniformSupportState {![0, 0, 0], ![1, 1, 1], ![2, 2, 2], ![3, 3, 0], ![4, 4, 0], ![5, 1, 3]}

/-- Benchmark state `|Ψ_{955}⟩` (representable; `main.tex:348-352`). -/
noncomputable def psi955 : VertexColoring 3 9 → ℂ :=
  uniformSupportState
    {![0, 0, 0], ![1, 1, 1], ![2, 2, 2], ![3, 0, 3], ![4, 0, 4], ![5, 0, 5],
     ![6, 3, 1], ![7, 4, 1], ![8, 4, 1]}

/-- Benchmark state `|Ψ_{544}^*⟩` (no exact graph; `main.tex:356-359`). -/
noncomputable def psi544Star : VertexColoring 3 5 → ℂ :=
  uniformSupportState {![0, 0, 0], ![1, 1, 1], ![2, 2, 2], ![3, 3, 3], ![4, 0, 1]}

/-- Benchmark state `|Ψ_{644}^*⟩` (no exact graph; `main.tex:360-363`). -/
noncomputable def psi644Star : VertexColoring 3 6 → ℂ :=
  uniformSupportState {![0, 0, 0], ![1, 1, 1], ![2, 2, 2], ![3, 1, 0], ![4, 2, 0], ![5, 3, 3]}

/-! ### 2. Constructive Monochromatic GHZ Realizations (`main.tex:198, 330-332`) -/

/-- Constructive realization of `|GHZ_{4,3}⟩` (`main.tex:198, 330`): partitioning `K₄` into its
three edge-disjoint monochromatic perfect matchings generates `ghzState 4 3` exactly. -/
theorem exists_monoGeneratesState_ghz_four_three :
    ∃ w : MonochromaticWeight 4 3, MonoGeneratesState w (ghzState 4 3) := by
  let a : ℂ := ((Real.sqrt (Real.sqrt 3) : ℂ)⁻¹)
  have ha2 : a * a = ((Real.sqrt 3 : ℂ)⁻¹) := by
    have hsq : Real.sqrt (Real.sqrt 3) * Real.sqrt (Real.sqrt 3) = Real.sqrt 3 :=
      Real.mul_self_sqrt (Real.sqrt_nonneg 3)
    change ((Real.sqrt (Real.sqrt 3) : ℂ)⁻¹) * ((Real.sqrt (Real.sqrt 3) : ℂ)⁻¹) =
      ((Real.sqrt 3 : ℂ)⁻¹)
    rw [← mul_inv, ← Complex.ofReal_mul, hsq]
  let pm0 : PerfectMatching (Fin 4) :=
    PerfectMatching.ofInvolutive (f := ![1, 0, 3, 2])
      (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)
  let pm1 : PerfectMatching (Fin 4) :=
    PerfectMatching.ofInvolutive (f := ![2, 3, 0, 1])
      (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)
  let pm2 : PerfectMatching (Fin 4) :=
    PerfectMatching.ofInvolutive (f := ![3, 2, 1, 0])
      (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)
  have hpm0 : ∀ i : Fin 4, pm0.val i = ![1, 0, 3, 2] i :=
    fun i ↦ PerfectMatching.ofInvolutive_apply _ _ i
  have hpm1 : ∀ i : Fin 4, pm1.val i = ![2, 3, 0, 1] i :=
    fun i ↦ PerfectMatching.ofInvolutive_apply _ _ i
  have hpm2 : ∀ i : Fin 4, pm2.val i = ![3, 2, 1, 0] i :=
    fun i ↦ PerfectMatching.ofInvolutive_apply _ _ i
  let w : MonochromaticWeight 4 3 := fun e ↦
    if (e.color = 0 ∧ pm0.val e.src = e.dst) ∨
       (e.color = 1 ∧ pm1.val e.src = e.dst) ∨
       (e.color = 2 ∧ pm2.val e.src = e.dst) then a else 0
  refine ⟨w, (monoGeneratesState_iff w (ghzState 4 3)).2 fun c ↦ ?_⟩
  have h01 : pm0 ≠ pm1 := by
    intro h; have := congrArg (fun P : PerfectMatching (Fin 4) ↦ P.val 0) h
    simp [hpm0, hpm1] at this
  have h02 : pm0 ≠ pm2 := by
    intro h; have := congrArg (fun P : PerfectMatching (Fin 4) ↦ P.val 0) h
    simp [hpm0, hpm2] at this
  have h12 : pm1 ≠ pm2 := by
    intro h; have := congrArg (fun P : PerfectMatching (Fin 4) ↦ P.val 0) h
    simp [hpm1, hpm2] at this
  have hAllPM : (Finset.univ : Finset (PerfectMatching (Fin 4))) = {pm0, pm1, pm2} := by
    have hsub : ({pm0, pm1, pm2} : Finset (PerfectMatching (Fin 4))) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hc3 : ({pm0, pm1, pm2} : Finset (PerfectMatching (Fin 4))).card = 3 := by
      simp [Finset.card_insert_of_notMem, h01, h02, h12]
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_univ, card_perfectMatching_four, hc3])).symm
  have hwt (P : PerfectMatching (Fin 4)) (hP : IsMonoCompatible P c) :
      monoMatchingWeight w P c =
        if (P = pm0 ∧ c = fun _ ↦ 0) ∨ (P = pm1 ∧ c = fun _ ↦ 1) ∨
           (P = pm2 ∧ c = fun _ ↦ 2) then a * a else 0 := by
    have hmem : P ∈ ({pm0, pm1, pm2} : Finset (PerfectMatching (Fin 4))) := by
      rw [← hAllPM]; exact Finset.mem_univ P
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · have h01c : c 0 = c 1 := by simpa [hpm0] using ((isMonoCompatible_iff pm0 c).1 hP 0).symm
      have h23c : c 2 = c 3 := by simpa [hpm0] using ((isMonoCompatible_iff pm0 c).1 hP 2).symm
      have hedges : monoMatchingEdges pm0 c =
          {⟨0, 1, by decide, c 0⟩, ⟨2, 3, by decide, c 2⟩} := by
        ext ⟨i, j, hij, col⟩
        rw [mem_monoMatchingEdges_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton, MonochromaticEdge.mk.injEq, hpm0]
        fin_cases i <;> fin_cases j <;> simp_all
      have hne : (⟨0, 1, by decide, c 0⟩ : MonochromaticEdge 4 3) ≠ ⟨2, 3, by decide, c 2⟩ := by
        intro h
        have h0 := congrArg MonochromaticEdge.src h
        dsimp at h0
        exact absurd h0 (by decide)
      rw [monoMatchingWeight_eq_prod, hedges, Finset.prod_pair hne]
      by_cases h0 : c 0 = 0 ∧ c 2 = 0
      · have hc : c = fun _ ↦ 0 := by funext i; fin_cases i <;> simp_all
        simp [w, hpm0, hc]
      · have hnotc : ¬ c = fun _ ↦ 0 := fun hc ↦ h0 ⟨congrFun hc 0, congrFun hc 2⟩
        simp only [h01, h02, false_and, or_false, true_and, hnotc, ↓reduceIte]
        by_cases hc0 : c 0 = 0
        · have hc2 : c 2 ≠ 0 := fun h2 ↦ h0 ⟨hc0, h2⟩
          have hw2 : w ⟨2, 3, by decide, c 2⟩ = 0 := by simp [w, hpm0, hpm1, hpm2, hc2]
          rw [hw2, mul_zero]
        · have hw0 : w ⟨0, 1, by decide, c 0⟩ = 0 := by simp [w, hpm0, hpm1, hpm2, hc0]
          rw [hw0, zero_mul]
    · have h02c : c 0 = c 2 := by simpa [hpm1] using ((isMonoCompatible_iff pm1 c).1 hP 0).symm
      have h13c : c 1 = c 3 := by simpa [hpm1] using ((isMonoCompatible_iff pm1 c).1 hP 1).symm
      have hedges : monoMatchingEdges pm1 c =
          {⟨0, 2, by decide, c 0⟩, ⟨1, 3, by decide, c 1⟩} := by
        ext ⟨i, j, hij, col⟩
        rw [mem_monoMatchingEdges_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton, MonochromaticEdge.mk.injEq, hpm1]
        fin_cases i <;> fin_cases j <;> simp_all
      have hne : (⟨0, 2, by decide, c 0⟩ : MonochromaticEdge 4 3) ≠ ⟨1, 3, by decide, c 1⟩ := by
        intro h
        have h0 := congrArg MonochromaticEdge.src h
        dsimp at h0
        exact absurd h0 (by decide)
      rw [monoMatchingWeight_eq_prod, hedges, Finset.prod_pair hne]
      by_cases h1 : c 0 = 1 ∧ c 1 = 1
      · have hc : c = fun _ ↦ 1 := by funext i; fin_cases i <;> simp_all
        simp [w, hpm1, hc]
      · have hnotc : ¬ c = fun _ ↦ 1 := fun hc ↦ h1 ⟨congrFun hc 0, congrFun hc 1⟩
        simp only [h01.symm, h12, false_and, or_false, true_and, hnotc, ↓reduceIte]
        by_cases hc0 : c 0 = 1
        · have hc1 : c 1 ≠ 1 := fun h2 ↦ h1 ⟨hc0, h2⟩
          have hw1 : w ⟨1, 3, by decide, c 1⟩ = 0 := by simp [w, hpm0, hpm1, hpm2, hc1]
          rw [hw1, mul_zero]
        · have hw0 : w ⟨0, 2, by decide, c 0⟩ = 0 := by simp [w, hpm0, hpm1, hpm2, hc0]
          rw [hw0, zero_mul]
    · have h03c : c 0 = c 3 := by simpa [hpm2] using ((isMonoCompatible_iff pm2 c).1 hP 0).symm
      have h12c : c 1 = c 2 := by simpa [hpm2] using ((isMonoCompatible_iff pm2 c).1 hP 1).symm
      have hedges : monoMatchingEdges pm2 c =
          {⟨0, 3, by decide, c 0⟩, ⟨1, 2, by decide, c 1⟩} := by
        ext ⟨i, j, hij, col⟩
        rw [mem_monoMatchingEdges_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton, MonochromaticEdge.mk.injEq, hpm2]
        fin_cases i <;> fin_cases j <;> simp_all
      have hne : (⟨0, 3, by decide, c 0⟩ : MonochromaticEdge 4 3) ≠ ⟨1, 2, by decide, c 1⟩ := by
        intro h
        have h0 := congrArg MonochromaticEdge.src h
        dsimp at h0
        exact absurd h0 (by decide)
      rw [monoMatchingWeight_eq_prod, hedges, Finset.prod_pair hne]
      by_cases h2 : c 0 = 2 ∧ c 1 = 2
      · have hc : c = fun _ ↦ 2 := by funext i; fin_cases i <;> simp_all
        simp [w, hpm2, hc]
      · have hnotc : ¬ c = fun _ ↦ 2 := fun hc ↦ h2 ⟨congrFun hc 0, congrFun hc 1⟩
        simp only [h02.symm, h12.symm, false_and, false_or, true_and, hnotc, ↓reduceIte]
        by_cases hc0 : c 0 = 2
        · have hc1 : c 1 ≠ 2 := fun h3 ↦ h2 ⟨hc0, h3⟩
          have hw1 : w ⟨1, 2, by decide, c 1⟩ = 0 := by simp [w, hpm0, hpm1, hpm2, hc1]
          rw [hw1, mul_zero]
        · have hw0 : w ⟨0, 3, by decide, c 0⟩ = 0 := by simp [w, hpm0, hpm1, hpm2, hc0]
          rw [hw0, zero_mul]
  rw [monoColoringWeight_eq_sum]
  have hsum : ∑ P ∈ monoMatchings c, monoMatchingWeight w P c =
      ∑ P ∈ monoMatchings c,
        if (P = pm0 ∧ c = fun _ ↦ 0) ∨ (P = pm1 ∧ c = fun _ ↦ 1) ∨
           (P = pm2 ∧ c = fun _ ↦ 2) then a * a else 0 :=
    Finset.sum_congr rfl fun P hP ↦ hwt P (mem_monoMatchings_iff c P |>.1 hP)
  rw [hsum]
  by_cases hconst : ∃ k : Fin 3, c = fun _ ↦ k
  · obtain ⟨k, rfl⟩ := hconst
    have hmc : monoMatchings (fun _ : Fin 4 ↦ k) = {pm0, pm1, pm2} := by
      rw [← hAllPM]
      ext P; simp [mem_monoMatchings_iff, isMonoCompatible_iff]
    rw [hmc, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton, ghzState_const]
    fin_cases k <;> dsimp only
    · have h01f : (fun _ : Fin 4 ↦ (0 : Fin 3)) ≠ (fun _ ↦ 1) := by
        intro h; exact absurd (congrFun h 0) (by decide)
      have h02f : (fun _ : Fin 4 ↦ (0 : Fin 3)) ≠ (fun _ ↦ 2) := by
        intro h; exact absurd (congrFun h 0) (by decide)
      simp [ha2, h01, h02, h12, h01.symm, h02.symm, h12.symm, h01f, h02f]
    · have h10f : (fun _ : Fin 4 ↦ (1 : Fin 3)) ≠ (fun _ ↦ 0) := by
        intro h; exact absurd (congrFun h 0) (by decide)
      have h12f : (fun _ : Fin 4 ↦ (1 : Fin 3)) ≠ (fun _ ↦ 2) := by
        intro h; exact absurd (congrFun h 0) (by decide)
      simp [ha2, h01, h02, h12, h01.symm, h02.symm, h12.symm, h10f, h12f]
    · have h20f : (fun _ : Fin 4 ↦ (2 : Fin 3)) ≠ (fun _ ↦ 0) := by
        intro h; exact absurd (congrFun h 0) (by decide)
      have h21f : (fun _ : Fin 4 ↦ (2 : Fin 3)) ≠ (fun _ ↦ 1) := by
        intro h; exact absurd (congrFun h 0) (by decide)
      simp [ha2, h01, h02, h12, h01.symm, h02.symm, h12.symm, h20f, h21f]
  · rw [ghzState_of_not_const hconst]
    refine Finset.sum_eq_zero fun P _ ↦ ?_
    have hc0 : c ≠ fun _ ↦ 0 := fun h ↦ hconst ⟨0, h⟩
    have hc1 : c ≠ fun _ ↦ 1 := fun h ↦ hconst ⟨1, h⟩
    have hc2 : c ≠ fun _ ↦ 2 := fun h ↦ hconst ⟨2, h⟩
    simp [hc0, hc1, hc2]

private def altEvenPartner (m : ℕ) (i : Fin (2 * m)) : Fin (2 * m) :=
  if h : i.val % 2 = 0 then ⟨i.val + 1, by have := i.isLt; omega⟩
  else ⟨i.val - 1, by have := i.isLt; omega⟩

private def altOddPartner (m : ℕ) (i : Fin (2 * m)) : Fin (2 * m) :=
  if h0 : i.val = 0 then ⟨2 * m - 1, by have := i.isLt; omega⟩
  else if hL : i.val = 2 * m - 1 then ⟨0, by have := i.isLt; omega⟩
  else if h1 : i.val % 2 = 1 then ⟨i.val + 1, by have := i.isLt; omega⟩
  else ⟨i.val - 1, by have := i.isLt; omega⟩

private def altEvenPM (m : ℕ) : PerfectMatching (Fin (2 * m)) :=
  PerfectMatching.ofInvolutive (f := altEvenPartner m)
    (fun i ↦ by
      have hi := i.isLt
      by_cases h : i.val % 2 = 0
      · have h1 : altEvenPartner m i = ⟨i.val + 1, by omega⟩ := by simp [altEvenPartner, h]
        rw [h1]
        have h2 : (i.val + 1) % 2 ≠ 0 := by omega
        apply Fin.ext; simp [altEvenPartner, h2]
      · have h1 : altEvenPartner m i = ⟨i.val - 1, by omega⟩ := by simp [altEvenPartner, h]
        rw [h1]
        have h2 : (i.val - 1) % 2 = 0 := by omega
        apply Fin.ext; simp [altEvenPartner, h2]; omega)
    (fun i h ↦ by
      have hi := i.isLt
      simp only [altEvenPartner] at h
      split_ifs at h <;> have := congrArg Fin.val h <;> dsimp only at * <;> omega)

private def altOddPM (m : ℕ) : PerfectMatching (Fin (2 * m)) :=
  PerfectMatching.ofInvolutive (f := altOddPartner m)
    (fun i ↦ by
      have hi := i.isLt
      by_cases hm : m = 0
      · subst hm; exact Fin.elim0 i
      · by_cases h0 : i.val = 0
        · have h1 : altOddPartner m i = ⟨2 * m - 1, by omega⟩ := by simp [altOddPartner, h0]
          rw [h1]
          have hne0 : 2 * m - 1 ≠ 0 := by omega
          apply Fin.ext; simp [altOddPartner, hne0, h0]
        · by_cases hL : i.val = 2 * m - 1
          · have h1 : altOddPartner m i = ⟨0, by omega⟩ := by simp [altOddPartner, hL]
            rw [h1]
            apply Fin.ext; simp [altOddPartner, hL]
          · by_cases h1p : i.val % 2 = 1
            · have h1 : altOddPartner m i = ⟨i.val + 1, by omega⟩ := by
                simp [altOddPartner, h0, hL, h1p]
              rw [h1]
              have hneL : i.val + 1 ≠ 2 * m - 1 := by omega
              have hpar : (i.val + 1) % 2 ≠ 1 := by omega
              apply Fin.ext; simp [altOddPartner, hneL, hpar]
            · have h1 : altOddPartner m i = ⟨i.val - 1, by omega⟩ := by
                simp [altOddPartner, h0, hL, h1p]
              rw [h1]
              have hne0 : i.val - 1 ≠ 0 := by omega
              have hneL : i.val - 1 ≠ 2 * m - 1 := by omega
              have hpar : (i.val - 1) % 2 = 1 := by omega
              apply Fin.ext; simp [altOddPartner, hne0, hneL, hpar]; omega)
    (fun i h ↦ by
      have hi := i.isLt
      simp only [altOddPartner] at h
      by_cases hm : m = 0
      · subst hm; exact Fin.elim0 i
      · split_ifs at h <;> have := congrArg Fin.val h <;> dsimp only at * <;> omega)

private theorem altEvenPM_apply (m : ℕ) (i : Fin (2 * m)) :
    (altEvenPM m).val i = altEvenPartner m i :=
  PerfectMatching.ofInvolutive_apply _ _ i

private theorem altOddPM_apply (m : ℕ) (i : Fin (2 * m)) :
    (altOddPM m).val i = altOddPartner m i :=
  PerfectMatching.ofInvolutive_apply _ _ i

/-- Constructive realization of `|GHZ_{2m, 2}⟩` for every `m ≥ 1` (covering `GHZ(4,2)`,
`GHZ(6,2)`, `GHZ(8,2)` from `main.tex:331-332`): an alternating two-colored `2m`-cycle has
precisely two perfect matchings (one of each color) and zero non-monochromatic perfect matchings. -/
theorem exists_monoGeneratesState_ghz_two {m : ℕ} (hm : 1 ≤ m) :
    ∃ w : MonochromaticWeight (2 * m) 2, MonoGeneratesState w (ghzState (2 * m) 2) := by
  let invS2 : ℂ := ((Real.sqrt 2 : ℂ)⁻¹)
  let w : MonochromaticWeight (2 * m) 2 := fun e ↦
    if e.color = 0 ∧ (altEvenPM m).val e.src = e.dst then
      if e.src.val = 0 then invS2 else 1
    else if e.color = 1 ∧ (altOddPM m).val e.src = e.dst then
      if e.src.val = 0 then invS2 else 1
    else 0
  have h01_ne : ∀ e : MonochromaticEdge (2 * m) 2,
      e.color = 0 → w e ≠ 0 → (altEvenPM m).val e.src = e.dst := by
    intro e hc hne
    by_contra h
    exact hne (by simp [w, hc, h])
  have h10_ne : ∀ e : MonochromaticEdge (2 * m) 2,
      e.color = 1 → w e ≠ 0 → (altOddPM m).val e.src = e.dst := by
    intro e hc hne
    by_contra h
    exact hne (by simp [w, hc, h])
  have hclass : ∀ (c : VertexColoring (2 * m) 2) (P : PerfectMatching (Fin (2 * m))),
      IsMonoCompatible P c → monoMatchingWeight w P c ≠ 0 →
        (P = altEvenPM m ∧ c = fun _ ↦ 0) ∨ (P = altOddPM m ∧ c = fun _ ↦ 1) := by
    intro c P hcomp hnz
    rw [isMonoCompatible_iff] at hcomp
    rw [monoMatchingWeight_ne_zero_iff] at hnz
    have hedge : ∀ i : Fin (2 * m),
        (c i = 0 → P.val i = (altEvenPM m).val i) ∧
        (c i = 1 → P.val i = (altOddPM m).val i) := by
      intro i
      have hne : P.val i ≠ i := P.apply_ne i
      have hci : c (P.val i) = c i := hcomp i
      constructor
      · intro hc0
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let e : MonochromaticEdge (2 * m) 2 := ⟨P.val i, i, hlt, 0⟩
          have he : e ∈ monoMatchingEdges P c := by
            rw [mem_monoMatchingEdges_iff]; exact ⟨P.apply_apply i, hci.symm ▸ hc0.symm, hc0.symm⟩
          have heq := h01_ne e rfl (hnz e he)
          exact ((altEvenPM m).apply_eq_of_apply_eq heq).symm
        · let e : MonochromaticEdge (2 * m) 2 := ⟨i, P.val i, hgt, 0⟩
          have he : e ∈ monoMatchingEdges P c := by
            rw [mem_monoMatchingEdges_iff]; exact ⟨rfl, hc0.symm, hci.symm ▸ hc0.symm⟩
          exact (h01_ne e rfl (hnz e he)).symm
      · intro hc1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let e : MonochromaticEdge (2 * m) 2 := ⟨P.val i, i, hlt, 1⟩
          have he : e ∈ monoMatchingEdges P c := by
            rw [mem_monoMatchingEdges_iff]; exact ⟨P.apply_apply i, hci.symm ▸ hc1.symm, hc1.symm⟩
          have heq := h10_ne e rfl (hnz e he)
          exact ((altOddPM m).apply_eq_of_apply_eq heq).symm
        · let e : MonochromaticEdge (2 * m) 2 := ⟨i, P.val i, hgt, 1⟩
          have he : e ∈ monoMatchingEdges P c := by
            rw [mem_monoMatchingEdges_iff]; exact ⟨rfl, hc1.symm, hci.symm ▸ hc1.symm⟩
          exact (h10_ne e rfl (hnz e he)).symm
    have hconst_step : ∀ k : ℕ, (hk : k < 2 * m) → c ⟨k, hk⟩ = c ⟨0, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hk' : k < 2 * m := by omega
        have hprev := ih hk'
        by_cases h0 : c ⟨0, by omega⟩ = 0
        · rw [h0] at hprev ⊢
          by_cases hpar : k % 2 = 0
          · have hpair : P.val ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
              rw [(hedge ⟨k, hk'⟩).1 hprev, altEvenPM_apply]
              simp [altEvenPartner, hpar]
            rw [← hpair, hcomp ⟨k, hk'⟩, hprev]
          · by_contra hne1
            have hc1 : c ⟨k + 1, hk⟩ = 1 := by
              have := (c ⟨k + 1, hk⟩).isLt; omega
            have hpair : P.val ⟨k + 1, hk⟩ = ⟨k, hk'⟩ := by
              rw [(hedge ⟨k + 1, hk⟩).2 hc1, altOddPM_apply]
              have hneLast : k + 1 ≠ 2 * m - 1 := by omega
              have hodd : (k + 1) % 2 ≠ 1 := by omega
              simp [altOddPartner, hneLast, hodd]
            have := hcomp ⟨k + 1, hk⟩
            rw [hpair, hprev, hc1] at this
            exact absurd this (by decide)
        · have h1 : c ⟨0, by omega⟩ = 1 := by
            have := (c ⟨0, by omega⟩).isLt; omega
          rw [h1] at hprev ⊢
          by_cases hpar : k % 2 = 1
          · have hpair : P.val ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
              rw [(hedge ⟨k, hk'⟩).2 hprev, altOddPM_apply]
              have hne0 : k ≠ 0 := by omega
              have hneLast : k ≠ 2 * m - 1 := by omega
              simp [altOddPartner, hne0, hneLast, hpar]
            rw [← hpair, hcomp ⟨k, hk'⟩, hprev]
          · by_contra hne0
            have hc0 : c ⟨k + 1, hk⟩ = 0 := by
              have := (c ⟨k + 1, hk⟩).isLt; omega
            have hpair : P.val ⟨k + 1, hk⟩ = ⟨k, hk'⟩ := by
              rw [(hedge ⟨k + 1, hk⟩).1 hc0, altEvenPM_apply]
              have hk1 : (k + 1) % 2 ≠ 0 := by omega
              simp [altEvenPartner, hk1]
            have := hcomp ⟨k + 1, hk⟩
            rw [hpair, hprev, hc0] at this
            exact absurd this (by decide)
    by_cases h0 : c ⟨0, by omega⟩ = 0
    · left
      have hc : c = fun _ ↦ 0 := funext fun i ↦ (hconst_step i.val i.isLt).trans h0
      exact ⟨PerfectMatching.ext fun i ↦ (hedge i).1 (by rw [hc]), hc⟩
    · right
      have h1 : c ⟨0, by omega⟩ = 1 := by
        have := (c ⟨0, by omega⟩).isLt; omega
      have hc : c = fun _ ↦ 1 := funext fun i ↦ (hconst_step i.val i.isLt).trans h1
      exact ⟨PerfectMatching.ext fun i ↦ (hedge i).2 (by rw [hc]), hc⟩
  refine ⟨w, (monoGeneratesState_iff w (ghzState (2 * m) 2)).2 fun c ↦ ?_⟩
  by_cases hconst : ∃ k : Fin 2, c = fun _ ↦ k
  · obtain ⟨k, rfl⟩ := hconst
    fin_cases k
    · change monoColoringWeight w (fun _ ↦ 0) = ghzState (2 * m) 2 (fun _ ↦ 0)
      rw [monoColoringWeight_eq_sum, Finset.sum_eq_single (altEvenPM m)]
      · have he0 : (⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, 0⟩ : MonochromaticEdge (2 * m) 2) ∈
            monoMatchingEdges (altEvenPM m) (fun _ ↦ 0) := by
          rw [mem_monoMatchingEdges_iff]
          exact ⟨by rw [altEvenPM_apply]; simp [altEvenPartner], rfl, rfl⟩
        rw [monoMatchingWeight_eq_prod, ← Finset.mul_prod_erase _ _ he0]
        have hrest : ∏ e ∈ (monoMatchingEdges (altEvenPM m) (fun _ ↦ 0)).erase
            ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, 0⟩, w e = 1 := by
          refine Finset.prod_eq_one fun e he ↦ ?_
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 he
          rw [mem_monoMatchingEdges_iff] at hmem
          have hsrc0 : e.src.val ≠ 0 := by
            intro hs0
            apply hne
            apply MonochromaticEdge.ext
            · exact Fin.ext hs0
            · have hd := hmem.1
              have hsrc : e.src = ⟨0, by omega⟩ := Fin.ext hs0
              rw [hsrc, altEvenPM_apply] at hd
              exact Fin.ext (by simpa [altEvenPartner] using congrArg Fin.val hd.symm)
            · exact hmem.2.1
          simp [w, hmem.1, hmem.2.1, hsrc0]
        rw [hrest, mul_one, ghzState_const]
        simp [w, altEvenPM_apply, altEvenPartner, invS2]
      · intro P hP hne
        by_contra hnz
        rcases hclass _ P (mem_monoMatchings_iff _ P |>.1 hP) hnz with ⟨rfl, -⟩ | ⟨-, hc⟩
        · exact hne rfl
        · exact absurd (congrFun hc ⟨0, by omega⟩) (by decide)
      · intro hnot
        exact absurd ((mem_monoMatchings_iff _ _).2 ((isMonoCompatible_iff _ _).2 fun _ ↦ rfl)) hnot
    · change monoColoringWeight w (fun _ ↦ 1) = ghzState (2 * m) 2 (fun _ ↦ 1)
      rw [monoColoringWeight_eq_sum, Finset.sum_eq_single (altOddPM m)]
      · have he0 : (⟨⟨0, by omega⟩, ⟨2 * m - 1, by omega⟩, by simp; omega, 1⟩ :
            MonochromaticEdge (2 * m) 2) ∈
            monoMatchingEdges (altOddPM m) (fun _ ↦ 1) := by
          rw [mem_monoMatchingEdges_iff]
          exact ⟨by rw [altOddPM_apply]; simp [altOddPartner], rfl, rfl⟩
        rw [monoMatchingWeight_eq_prod, ← Finset.mul_prod_erase _ _ he0]
        have hrest : ∏ e ∈ (monoMatchingEdges (altOddPM m) (fun _ ↦ 1)).erase
            ⟨⟨0, by omega⟩, ⟨2 * m - 1, by omega⟩, by simp; omega, 1⟩, w e = 1 := by
          refine Finset.prod_eq_one fun e he ↦ ?_
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 he
          rw [mem_monoMatchingEdges_iff] at hmem
          have hsrc0 : e.src.val ≠ 0 := by
            intro hs0
            apply hne
            apply MonochromaticEdge.ext
            · exact Fin.ext hs0
            · have hd := hmem.1
              have hsrc : e.src = ⟨0, by omega⟩ := Fin.ext hs0
              rw [hsrc, altOddPM_apply] at hd
              exact Fin.ext (by simpa [altOddPartner] using congrArg Fin.val hd.symm)
            · exact hmem.2.1
          simp [w, hmem.1, hmem.2.1, hsrc0]
        rw [hrest, mul_one, ghzState_const]
        simp [w, altOddPM_apply, altOddPartner, invS2]
      · intro P hP hne
        by_contra hnz
        rcases hclass _ P (mem_monoMatchings_iff _ P |>.1 hP) hnz with ⟨-, hc⟩ | ⟨rfl, -⟩
        · exact absurd (congrFun hc ⟨0, by omega⟩) (by decide)
        · exact hne rfl
      · intro hnot
        exact absurd ((mem_monoMatchings_iff _ _).2 ((isMonoCompatible_iff _ _).2 fun _ ↦ rfl)) hnot
  · rw [ghzState_of_not_const hconst, monoColoringWeight_eq_sum]
    refine Finset.sum_eq_zero fun P hP ↦ ?_
    by_contra hnz
    rcases hclass c P (mem_monoMatchings_iff c P |>.1 hP) hnz with ⟨_, hc⟩ | ⟨_, hc⟩
    · exact hconst ⟨0, hc⟩
    · exact hconst ⟨1, hc⟩

/-- Concrete Appendix benchmark realizations: `|GHZ_{6,2}⟩` and `|GHZ_{8,2}⟩`
(`main.tex:331-332`). -/
theorem exists_monoGeneratesState_ghz_six_two_and_eight_two :
    (∃ w : MonochromaticWeight 6 2, MonoGeneratesState w (ghzState 6 2)) ∧
      (∃ w : MonochromaticWeight 8 2, MonoGeneratesState w (ghzState 8 2)) :=
  ⟨exists_monoGeneratesState_ghz_two (m := 3) (by omega),
   exists_monoGeneratesState_ghz_two (m := 4) (by omega)⟩

/-! ### 3. Positive-Weight Impossibility via Bogdanov's Theorem (`main.tex:99`) -/

private theorem prod_real_nonneg_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hre : ∀ i ∈ s, 0 ≤ (f i).re) (him : ∀ i ∈ s, (f i).im = 0) :
    0 ≤ (∏ i ∈ s, f i).re ∧ (∏ i ∈ s, f i).im = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_re := hre a (Finset.mem_insert_self a s)
    have ha_im := him a (Finset.mem_insert_self a s)
    obtain ⟨hs_re, hs_im⟩ := ih (fun i hi ↦ hre i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ him i (Finset.mem_insert_of_mem hi))
    simp [Complex.mul_re, Complex.mul_im, ha_im, hs_im, mul_nonneg ha_re hs_re]

private theorem prod_real_pos_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hre : ∀ i ∈ s, 0 < (f i).re) (him : ∀ i ∈ s, (f i).im = 0) :
    0 < (∏ i ∈ s, f i).re ∧ (∏ i ∈ s, f i).im = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_re := hre a (Finset.mem_insert_self a s)
    have ha_im := him a (Finset.mem_insert_self a s)
    obtain ⟨hs_re, hs_im⟩ := ih (fun i hi ↦ hre i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ him i (Finset.mem_insert_of_mem hi))
    simp [Complex.mul_re, Complex.mul_im, ha_im, hs_im, mul_pos ha_re hs_re]

/-- Bogdanov's (2017) theorem for bi-chromatic quantum-optics graphs (`main.tex:99`): for every
even number of photons `n = 2 * m ≥ 6` (`3 ≤ m`) and local dimension `d ≥ 3`, no bi-chromatic
graph with nonnegative real weights can generate `|GHZ_{2m, d}⟩`. Proved directly by bridging to
`PaperLib.Combinatorics.SimpleGraph.Ghz.Bogdanov`
(`Graph.ghzDimension_le_two_of_no_nonmonochromatic_matching`). -/
theorem not_exists_nonneg_bichromatic_ghz {m d : ℕ} (hm : 3 ≤ m) (hd : 3 ≤ d)
    (w : BichromaticWeight (2 * m) d)
    (hnonneg : ∀ e, 0 ≤ (w e).re ∧ (w e).im = 0) :
    ¬ GeneratesState w (ghzState (2 * m) d) := by
  intro hgen
  rw [generatesState_iff] at hgen
  let G : Graph (Fin (2 * m)) (MonochromaticEdge (2 * m) d) :=
    { vertexSet := Set.univ
      edgeSet := { e | w e.toBichromatic ≠ 0 }
      IsLink := fun e x y ↦
        w e.toBichromatic ≠ 0 ∧ ((e.src = x ∧ e.dst = y) ∨ (e.src = y ∧ e.dst = x))
      isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨hw, h⟩ ↦ ⟨hw, h.elim Or.inr Or.inl⟩⟩
      eq_or_eq_of_isLink_of_isLink := fun e x y z w' ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      edge_mem_iff_exists_isLink := fun e ↦
        ⟨fun hw ↦ ⟨e.src, e.dst, hw, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, hw, _⟩ ↦ hw⟩ }
  have hloop : G.Loopless := ⟨fun e x ⟨_, h⟩ ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact e.lt.ne (h1.trans h2.symm)
    · exact e.lt.ne (h1.trans h2.symm)⟩
  have hVcard : 4 < G.vertexSet.ncard := by
    change 4 < (Set.univ : Set (Fin (2 * m))).ncard
    rw [Set.ncard_univ, Nat.card_fin]
    omega
  let col : MonochromaticEdge (2 * m) d → ℕ := fun e ↦ e.color.val
  have hno : ∀ M : Set G.edgeSet, (hM : G.IsPerfectMatching M) →
      Graph.IsMonochromaticColoring (G.inheritedColoring col hM) := by
    intro M hM
    have huniq : ∀ v : Fin (2 * m), ∃! e : G.edgeSet, e ∈ M ∧ G.Inc e.1 v :=
      fun v ↦ hM.existsUnique_inc ⟨v, trivial⟩
    let edgeOf (v : Fin (2 * m)) : G.edgeSet := Classical.choose (huniq v)
    have hedgeOf_mem (v : Fin (2 * m)) : edgeOf v ∈ M :=
      (Classical.choose_spec (huniq v)).1.1
    have hedgeOf_inc (v : Fin (2 * m)) : G.Inc (edgeOf v).1 v :=
      (Classical.choose_spec (huniq v)).1.2
    have hedgeOf_uniq (v : Fin (2 * m)) {e : G.edgeSet} (heM : e ∈ M) (hev : G.Inc e.1 v) :
        e = edgeOf v :=
      (huniq v).unique ⟨heM, hev⟩ (Classical.choose_spec (huniq v)).1
    let partner (v : Fin (2 * m)) : Fin (2 * m) :=
      if (edgeOf v).1.src = v then (edgeOf v).1.dst else (edgeOf v).1.src
    have hlink_edgeOf (v : Fin (2 * m)) : G.IsLink (edgeOf v).1 v (partner v) := by
      obtain ⟨u, hu⟩ := hedgeOf_inc v
      obtain ⟨hw, hxy⟩ := hu
      rcases hxy with ⟨hs, hd'⟩ | ⟨hs, hd'⟩
      · simp only [partner, hs, ↓reduceIte]; exact ⟨hw, Or.inl ⟨hs, rfl⟩⟩
      · have hne : (edgeOf v).1.src ≠ v := fun h ↦ (edgeOf v).1.lt.ne (h.trans hd'.symm)
        simp only [partner, hne, ↓reduceIte]; exact ⟨hw, Or.inr ⟨rfl, hd'⟩⟩
    have hedgeOf_partner (v : Fin (2 * m)) : edgeOf (partner v) = edgeOf v :=
      (hedgeOf_uniq (partner v) (hedgeOf_mem v) (hlink_edgeOf v).inc_right).symm
    have hinv : Function.Involutive partner := fun v ↦ by
      have hl1 := hlink_edgeOf v
      have hl2 := hlink_edgeOf (partner v)
      rw [hedgeOf_partner v] at hl2
      exact hl2.symm.left_unique hl1
    have hne : ∀ v, partner v ≠ v := fun v h ↦ by
      have hl := hlink_edgeOf v
      rw [h] at hl
      exact hloop.not_isLoopAt _ _ hl
    let P : PerfectMatching (Fin (2 * m)) := PerfectMatching.ofInvolutive hinv hne
    have hP_apply : ∀ v, P.val v = partner v := fun v ↦ PerfectMatching.ofInvolutive_apply _ _ v
    let vc : VertexColoring (2 * m) d := fun v ↦ (edgeOf v).1.color
    have hP_pos : 0 < (matchingWeight w P vc).re := by
      rw [matchingWeight_eq_prod]
      refine (prod_real_pos_of_forall _ _ (fun e he ↦ ?_) (fun e _ ↦ (hnonneg e).2)).1
      rw [mem_bichromaticMatchingEdges_iff] at he
      obtain ⟨hPd, hcs, hcd⟩ := he
      have hhl := hlink_edgeOf e.src
      have hpart : partner e.src = e.dst := by rw [← hP_apply e.src]; exact hPd
      rw [hpart] at hhl
      have heeq : (edgeOf e.src).1.toBichromatic = e := by
        obtain ⟨_, hxy⟩ := hhl
        rcases hxy with ⟨hs, hd'⟩ | ⟨hs, hd'⟩
        · apply BichromaticEdge.ext
          · simpa using hs
          · simpa using hd'
          · simpa using hcs.symm
          · rw [MonochromaticEdge.toBichromatic_dstColor, hcd, ← hpart]
            exact congrArg (fun x : G.edgeSet ↦ x.1.color) (hedgeOf_partner e.src).symm
        · exact absurd (hs.symm ▸ hd'.symm ▸ e.lt) (lt_asymm (edgeOf e.src).1.lt)
      have hnz : w e ≠ 0 := by rw [← heeq]; exact hhl.1
      have hre0 := (hnonneg e).1
      have him0 := (hnonneg e).2
      exact lt_of_le_of_ne hre0 fun h0 ↦ hnz (Complex.ext h0.symm him0)
    have hsum_pos : 0 < (coloringWeight w vc).re := by
      rw [coloringWeight_eq_sum]
      change 0 < Complex.reAddGroupHom (∑ Q : PerfectMatching (Fin (2 * m)), matchingWeight w Q vc)
      rw [map_sum]
      refine lt_of_lt_of_le hP_pos ?_
      exact Finset.single_le_sum (f := fun Q : PerfectMatching (Fin (2 * m)) ↦
          Complex.reAddGroupHom (matchingWeight w Q vc))
        (fun Q _ ↦ by
          change 0 ≤ (matchingWeight w Q vc).re
          rw [matchingWeight_eq_prod]
          exact (prod_real_nonneg_of_forall _ _ (fun e _ ↦ (hnonneg e).1)
            (fun e _ ↦ (hnonneg e).2)).1)
        (Finset.mem_univ P)
    have hvc_nz : ghzState (2 * m) d vc ≠ 0 := by
      rw [← hgen vc]
      intro h0
      rw [h0, Complex.zero_re] at hsum_pos
      exact lt_irrefl _ hsum_pos
    obtain ⟨k, hk⟩ := (ghzState_ne_zero_iff (by omega) vc).1 hvc_nz
    rw [Graph.isMonochromaticColoring_def]
    intro u v
    have hu_eq : G.inheritedColoring col hM u = (vc u.1).val := by
      rw [Graph.inheritedColoring_eq_iff]
      exact ⟨edgeOf u.1, hedgeOf_mem u.1, hedgeOf_inc u.1, rfl⟩
    have hv_eq : G.inheritedColoring col hM v = (vc v.1).val := by
      rw [Graph.inheritedColoring_eq_iff]
      exact ⟨edgeOf v.1, hedgeOf_mem v.1, hedgeOf_inc v.1, rfl⟩
    rw [hu_eq, hv_eq, hk]
  have hdim_le : G.ghzDimension col ≤ 2 :=
    Graph.ghzDimension_le_two_of_no_nonmonochromatic_matching hVcard hno
  have hfeas : ∀ k : Fin d, (G.matchingsOfColoring col (fun _ ↦ k.val)).Nonempty := by
    intro k
    have hnz : coloringWeight w (fun _ ↦ k) ≠ 0 := by
      rw [hgen, ghzState_ne_zero_iff (by omega)]
      exact ⟨k, rfl⟩
    rw [coloringWeight_eq_sum] at hnz
    obtain ⟨P, _, hPnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [matchingWeight_ne_zero_iff] at hPnz
    let M : Set G.edgeSet := { e | P.val e.1.src = e.1.dst ∧ e.1.color = k }
    refine ⟨M, (G.mem_matchingsOfColoring_iff col (fun _ ↦ k.val) M).2 ⟨?_, ?_⟩⟩
    · rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
      refine ⟨⟨fun e _ x hx ↦ hloop.not_isLoopAt e.1 x hx, ?_⟩, ?_⟩
      · rintro e ⟨heP, hec⟩ f ⟨hfP, hfc⟩ hef x ⟨⟨u, _, hux⟩, ⟨v, _, hvx⟩⟩
        apply hef
        have hs1 : P.val e.1.src = e.1.dst := heP
        have hs2 : P.val f.1.src = f.1.dst := hfP
        have heq_pair : e.1.src = f.1.src ∧ e.1.dst = f.1.dst := by
          rcases hux with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hvx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1.symm, by rw [← hs1, ← hs2, h1]⟩
          · have hfx : P.val f.1.dst = f.1.src := P.apply_eq_of_apply_eq hs2
            have : f.1.src = e.1.dst := by rw [← hfx, h2, hs1]
            exact absurd (lt_trans f.1.lt (this.symm ▸ (h2 ▸ e.1.lt))) (lt_irrefl _)
          · have hex : P.val e.1.dst = e.1.src := P.apply_eq_of_apply_eq hs1
            have : e.1.src = f.1.dst := by rw [← hex, ← h1, hs2]
            exact absurd (lt_trans e.1.lt (this.symm ▸ (h1.symm ▸ f.1.lt))) (lt_irrefl _)
          · have hd_eq : e.1.dst = f.1.dst := h2.symm
            have : e.1.src = f.1.src := by
              rw [← P.apply_eq_of_apply_eq hs1, hd_eq, P.apply_eq_of_apply_eq hs2]
            exact ⟨this, hd_eq⟩
        exact Subtype.ext (MonochromaticEdge.ext heq_pair.1 heq_pair.2 (hec.trans hfc.symm))
      · rintro ⟨x, _⟩
        have hne := P.apply_ne x
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let e0 : MonochromaticEdge (2 * m) d := ⟨P.val x, x, hlt, k⟩
          have he0_mem : e0.toBichromatic ∈ bichromaticMatchingEdges P (fun _ ↦ k) := by
            rw [mem_bichromaticMatchingEdges_iff]
            simp [e0]
          refine ⟨⟨e0, hPnz _ he0_mem⟩, ⟨P.apply_apply x, rfl⟩,
            ⟨P.val x, hPnz _ he0_mem, Or.inr ⟨rfl, rfl⟩⟩⟩
        · let e0 : MonochromaticEdge (2 * m) d := ⟨x, P.val x, hgt, k⟩
          have he0_mem : e0.toBichromatic ∈ bichromaticMatchingEdges P (fun _ ↦ k) := by
            rw [mem_bichromaticMatchingEdges_iff]
            simp [e0]
          refine ⟨⟨e0, hPnz _ he0_mem⟩, ⟨rfl, rfl⟩,
            ⟨P.val x, hPnz _ he0_mem, Or.inl ⟨rfl, rfl⟩⟩⟩
    · rintro ⟨x, _⟩
      have hne := P.apply_ne x
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let e0 : MonochromaticEdge (2 * m) d := ⟨P.val x, x, hlt, k⟩
        have he0_mem : e0.toBichromatic ∈ bichromaticMatchingEdges P (fun _ ↦ k) := by
          rw [mem_bichromaticMatchingEdges_iff]
          simp [e0]
        exact ⟨⟨e0, hPnz _ he0_mem⟩, ⟨P.apply_apply x, rfl⟩,
          ⟨P.val x, hPnz _ he0_mem, Or.inr ⟨rfl, rfl⟩⟩, rfl⟩
      · let e0 : MonochromaticEdge (2 * m) d := ⟨x, P.val x, hgt, k⟩
        have he0_mem : e0.toBichromatic ∈ bichromaticMatchingEdges P (fun _ ↦ k) := by
          rw [mem_bichromaticMatchingEdges_iff]
          simp [e0]
        exact ⟨⟨e0, hPnz _ he0_mem⟩, ⟨rfl, rfl⟩,
          ⟨P.val x, hPnz _ he0_mem, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩
  have hle : d ≤ G.ghzDimension col := by
    rw [G.ghzDimension_eq_ncard_colors col ⟨⟨0, by omega⟩, trivial⟩]
    have hsub : Set.range (Fin.val : Fin d → ℕ) ⊆
        { k : ℕ | (G.matchingsOfColoring col (fun _ ↦ k)).Nonempty } := by
      rintro _ ⟨k, rfl⟩
      exact hfeas k
    have hfin : { k : ℕ | (G.matchingsOfColoring col (fun _ ↦ k)).Nonempty }.Finite := by
      refine ((G.finite_feasibleMonochromaticColorings col).image
        (fun vc ↦ vc ⟨⟨0, by omega⟩, trivial⟩)).subset fun k hk ↦ ?_
      exact ⟨fun _ ↦ k, (G.mem_feasibleMonochromaticColorings_iff col _).2
        ⟨hk, Graph.isMonochromaticColoring_const _ k⟩, rfl⟩
    calc d = (Set.range (Fin.val : Fin d → ℕ)).ncard := by
          rw [Set.ncard_range_of_injective Fin.val_injective, Nat.card_fin]
      _ ≤ { k : ℕ | (G.matchingsOfColoring col (fun _ ↦ k)).Nonempty }.ncard :=
          Set.ncard_le_ncard hsub hfin
  omega

end Papers.arxiv_2109_13273

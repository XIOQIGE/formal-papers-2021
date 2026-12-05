module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15063.LieOperatorDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2112_15063.RadialPeriodInverse

/-!
# Symmetrization of `Φ̂_k`, Prepartitions, and Resonance Operator Expansion `Ψ̂_k`

Formalization of Step 4 (symmetrization of `WComponent` via `ψ̂_k = psiHatMu`) and Step 5
(resonance characterization, bijection between `prepartitionSet` and unordered prepartitions, the
prepartition expansion of `psiHatMu`, and the Step-5 errata counterexample) from §2.5–§2.6 of
D. Treschev, *Isochronicity in 1 DOF* (`arXiv:2112.15063v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_15063.hProd_comp_perm`,
  `Papers.arxiv_2112_15063.sum_hProd_smul_phiHatMu_eq_symm`,
  `Papers.arxiv_2112_15063.WComponent_eq_symm_psiHatMu`
- `Papers.arxiv_2112_15063.sum_eigenvalue_eq_zero_iff`,
  `Papers.arxiv_2112_15063.existsUnique_shiftedSum_eq_diag`,
  `Papers.arxiv_2112_15063.unorderedPrepartitionSet`,
  `Papers.arxiv_2112_15063.prepartitionEquivUnordered`
- `Papers.arxiv_2112_15063.psiHatMu_eq_sum_prepartition`
- `Papers.arxiv_2112_15063.psiHatMu_pair_five_zero_eq`,
  `Papers.arxiv_2112_15063.psiHatMu_pair_five_zero_ne_printed`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- §2.5 (lines 541–574): `hProd_comp_perm`, `sum_hProd_smul_phiHatMu_eq_symm`,
  `WComponent_eq_symm_psiHatMu`.
- §2.6 (lines 576–645): `sum_eigenvalue_eq_zero_iff`, `existsUnique_shiftedSum_eq_diag`,
  `unorderedPrepartitionSet`, `prepartitionEquivUnordered`, `psiHatMu_eq_sum_prepartition`.

## Formalization Notes

See `README.md#formalization-notes` for Step 5: `psiHatMu_pair_five_zero_ne_printed`
exhibits `b = ![(5, 0), (0, 5)]` where the printed unshifted parameter `d = 1` gives `-1 / (2π)`
instead of the true coefficient `-5 / (2π)`.
-/

public section

namespace Papers.arxiv_2112_15063

open Finset intervalIntegral

/-! ### 1. Step 4: Symmetrization of `W^b` via `Ψ̂_k` -/

/-- Permutation invariance of the Taylor-coefficient product `H^b = ∏ j, H_{b j}`. -/
theorem hProd_comp_perm (H : ℕ × ℕ → ℂ) {k : ℕ} (b : Fin k → ℕ × ℕ)
    (σ : Equiv.Perm (Fin k)) :
    hProd H (fun j ↦ b (σ j)) = hProd H b := by
  simp only [hProd_apply]
  exact Fintype.prod_equiv σ _ (fun j ↦ H (b j)) fun _ ↦ rfl

/-- Symmetrization identity over any `S_k`-invariant finite set `S` of `k`-tuples. -/
theorem sum_hProd_smul_phiHatMu_eq_symm (H : ℕ × ℕ → ℂ) {k : ℕ}
    (S : Finset (Fin k → ℕ × ℕ))
    (hS : ∀ b ∈ S, ∀ σ : Equiv.Perm (Fin k), (fun j ↦ b (σ j)) ∈ S) :
    ∑ b ∈ S, hProd H b • phiHatMu b =
      ∑ b ∈ S, (((Nat.factorial k : ℂ)⁻¹ * hProd H b)) • psiHatMu b := by
  have hfact : ((Nat.factorial k : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc
    ∑ b ∈ S, hProd H b • phiHatMu b
      = ((Nat.factorial k : ℂ)⁻¹ * (Nat.factorial k : ℂ)) •
          ∑ b ∈ S, hProd H b • phiHatMu b := by
        rw [inv_mul_cancel₀ hfact, one_smul]
    _ = (Nat.factorial k : ℂ)⁻¹ •
          ∑ _σ : Equiv.Perm (Fin k), ∑ b ∈ S, hProd H b • phiHatMu b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    _ = (Nat.factorial k : ℂ)⁻¹ •
          ∑ σ : Equiv.Perm (Fin k), ∑ b ∈ S,
            hProd H b • phiHatMu (fun j ↦ b (σ j)) := by
        congr 1
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        refine Finset.sum_bij (fun b _ ↦ fun j ↦ b (σ⁻¹ j)) (fun b hb ↦ hS b hb σ⁻¹) ?_ ?_ ?_
        · intro b₁ _ b₂ _ h
          funext j
          have hj := congrFun h (σ j)
          simpa using hj
        · intro b hb
          refine ⟨fun j ↦ b (σ j), hS b hb σ, ?_⟩
          funext j
          simp
        · intro b _
          have hperm : (fun j ↦ (fun i ↦ b (σ⁻¹ i)) (σ j)) = b := by
            funext j; simp
          rw [hperm, ← hProd_comp_perm H b σ⁻¹]
    _ = (Nat.factorial k : ℂ)⁻¹ •
          ∑ b ∈ S, ∑ σ : Equiv.Perm (Fin k),
            hProd H b • phiHatMu (fun j ↦ b (σ j)) := by
        rw [Finset.sum_comm]
    _ = ∑ b ∈ S, (((Nat.factorial k : ℂ)⁻¹ * hProd H b)) • psiHatMu b := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.smul_sum, smul_smul, psiHatMu_def]

/-- `shiftedTupleSet u k` is invariant under permutations in `Equiv.Perm (Fin k)`. -/
theorem shiftedTupleSet_perm_mem {u : ℤ × ℤ} {k : ℕ} {b : Fin k → ℕ × ℕ}
    (hb : b ∈ shiftedTupleSet u k) (σ : Equiv.Perm (Fin k)) :
    (fun j ↦ b (σ j)) ∈ shiftedTupleSet u k := by
  rw [mem_shiftedTupleSet_iff] at hb ⊢
  refine ⟨isHigherOrderTuple_iff.mpr fun j ↦ (isHigherOrderTuple_iff.mp hb.1) (σ j), ?_⟩
  rw [← hb.2, shiftedTotal_apply, shiftedTotal_apply]
  congr 1
  · exact Fintype.sum_equiv σ _ (fun j ↦ ((b j).1 : ℤ) - 1) fun _ ↦ rfl
  · exact Fintype.sum_equiv σ _ (fun j ↦ ((b j).2 : ℤ) - 1) fun _ ↦ rfl

/-- Symmetrization of the `k`-homogeneous component on `shiftedTupleSet u k`. -/
theorem sum_shiftedTupleSet_hProd_smul_phiHatMu (H : ℕ × ℕ → ℂ) (u : ℤ × ℤ) (k : ℕ) :
    ∑ b ∈ shiftedTupleSet u k, hProd H b • phiHatMu b =
      ∑ b ∈ shiftedTupleSet u k,
        (((Nat.factorial k : ℂ)⁻¹ * hProd H b)) • psiHatMu b :=
  sum_hProd_smul_phiHatMu_eq_symm H (shiftedTupleSet u k)
    fun _ hb σ ↦ shiftedTupleSet_perm_mem hb σ

/-- Step 4 symmetrization identity for `WComponent H u`. -/
theorem WComponent_eq_symm_psiHatMu (H : ℕ × ℕ → ℂ) (u : ℤ × ℤ) :
    WComponent H u =
      ∑ k ∈ Finset.Icc 1 (u.1 + u.2).toNat,
        ∑ b ∈ shiftedTupleSet u k,
          (((Nat.factorial k : ℂ)⁻¹ * hProd H b)) • psiHatMu b := by
  by_cases hu : u.1 + u.2 ≤ 0
  · rw [WComponent_of_nonpos H hu]
    have hto : (u.1 + u.2).toNat = 0 := Int.toNat_of_nonpos hu
    rw [hto, Finset.Icc_eq_empty_of_lt (by decide), Finset.sum_empty]
  · rw [WComponent_of_pos H (by lia)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact sum_shiftedTupleSet_hProd_smul_phiHatMu H u k

/-! ### 2. Step 5: Resonance Conditions and Unordered Prepartition Bijection -/

/-- Resonance condition `∑ j ∈ K, λ_{b j} = 0` is equivalent to `(1, 1) ∧ ⟨b⟩_K = 0`. -/
theorem sum_eigenvalue_eq_zero_iff {k : ℕ} (b : Fin k → ℕ × ℕ) (K : Finset (Fin k)) :
    (∑ j ∈ K, eigenvalue (b j) = 0) ↔ wedgeInt (1, 1) (shiftedSum b K) = 0 := by
  have hpi : Complex.I * ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast Real.two_pi_pos.ne')
  have hsum : ∑ j ∈ K, eigenvalue (b j) =
      Complex.I * ((2 * Real.pi : ℝ) : ℂ) *
        (-((wedgeInt (1, 1) (shiftedSum b K) : ℤ) : ℂ)) := by
    simp only [eigenvalue_apply, wedgeInt_apply, shiftedSum_apply]
    rw [← Finset.mul_sum]
    congr 1
    push_cast
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul]
    ring
  rw [hsum, mul_eq_zero, or_iff_right hpi, neg_eq_zero, Int.cast_eq_zero]

/-- For `b ∈ (ℤ_+^2)^k_*` and nonempty `K`, resonance `(1, 1) ∧ ⟨b⟩_K = 0` holds iff there is a
unique integer `d ≥ 1` with `shiftedSum b K = (d, d)`. -/
theorem existsUnique_shiftedSum_eq_diag {k : ℕ} {b : Fin k → ℕ × ℕ}
    (hb : IsHigherOrderTuple b) {K : Finset (Fin k)} (hK : K.Nonempty) :
    wedgeInt (1, 1) (shiftedSum b K) = 0 ↔
      ∃! d : ℕ, 1 ≤ d ∧ shiftedSum b K = ((d : ℤ), (d : ℤ)) := by
  rw [isHigherOrderTuple_iff] at hb
  constructor
  · intro hw
    have heq : (shiftedSum b K).1 = (shiftedSum b K).2 := by
      simp only [wedgeInt_apply, one_mul] at hw
      lia
    have hpos : (1 : ℤ) ≤ (shiftedSum b K).1 + (shiftedSum b K).2 := by
      have hsum : (K.card : ℤ) ≤ ∑ j ∈ K, ((((b j).1 : ℤ) - 1) + (((b j).2 : ℤ) - 1)) := by
        calc
          (K.card : ℤ) = ∑ _j ∈ K, (1 : ℤ) := by simp
          _ ≤ ∑ j ∈ K, ((((b j).1 : ℤ) - 1) + (((b j).2 : ℤ) - 1)) :=
            Finset.sum_le_sum fun j _ ↦ by have := hb j; lia
      rw [Finset.sum_add_distrib] at hsum
      simp only [shiftedSum_apply]
      have hc : (1 : ℤ) ≤ (K.card : ℤ) := by exact_mod_cast hK.card_pos
      lia
    have hd1 : 1 ≤ (shiftedSum b K).1.toNat := by lia
    refine ⟨(shiftedSum b K).1.toNat, ⟨hd1, Prod.ext (by lia) (by lia)⟩, ?_⟩
    rintro d' ⟨_, hd'⟩
    have := congrArg Prod.fst hd'
    lia
  · rintro ⟨d, ⟨_, hd⟩, _⟩
    rw [hd, wedgeInt_apply]
    ring

/-- Unordered set `Par_n^{k, κ}` of `n`-element collections of pairwise disjoint blocks `(A', A'')`
covering `κ` elements of `Fin k` with `A'.Nonempty`. -/
noncomputable def unorderedPrepartitionSet (k n κ : ℕ) :
    Finset (Finset (Finset (Fin k) × Finset (Fin k))) := by
  classical
  exact Finset.univ.filter fun P ↦
    P.card = n ∧
    (∀ p ∈ P, p.1.Nonempty) ∧
    (∀ p ∈ P, Disjoint p.1 p.2) ∧
    (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → Disjoint (p₁.1 ∪ p₁.2) (p₂.1 ∪ p₂.2)) ∧
    (P.biUnion fun p ↦ p.1 ∪ p.2).card = κ

/-- Membership characterization for `unorderedPrepartitionSet`. -/
@[simp, grind =]
theorem mem_unorderedPrepartitionSet_iff {k n κ : ℕ}
    {P : Finset (Finset (Fin k) × Finset (Fin k))} :
    P ∈ unorderedPrepartitionSet k n κ ↔
      P.card = n ∧
      (∀ p ∈ P, p.1.Nonempty) ∧
      (∀ p ∈ P, Disjoint p.1 p.2) ∧
      (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → Disjoint (p₁.1 ∪ p₁.2) (p₂.1 ∪ p₂.2)) ∧
      (P.biUnion fun p ↦ p.1 ∪ p.2).card = κ := by
  simp [unorderedPrepartitionSet]

private lemma biUnion_image_eq {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : β → Finset γ) :
    (s.image f).biUnion g = s.biUnion (fun x ↦ g (f x)) := by
  ext c; simp

private def blockMin {k : ℕ} (p : Finset (Fin k) × Finset (Fin k)) : WithTop (Fin k) :=
  (p.1 ∪ p.2).min

private lemma blockMin_mem {k : ℕ} {p : Finset (Fin k) × Finset (Fin k)} (hp : p.1.Nonempty) :
    ∃ a ∈ p.1 ∪ p.2, blockMin p = (a : WithTop (Fin k)) := by
  obtain ⟨a, ha⟩ := Finset.min_of_nonempty (hp.mono Finset.subset_union_left)
  exact ⟨a, Finset.mem_of_min ha, ha⟩

private lemma blockMin_injOn {k : ℕ} {P : Finset (Finset (Fin k) × Finset (Fin k))}
    (hne : ∀ p ∈ P, p.1.Nonempty)
    (hdisj : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → Disjoint (p₁.1 ∪ p₁.2) (p₂.1 ∪ p₂.2)) :
    Set.InjOn blockMin (P : Set (Finset (Fin k) × Finset (Fin k))) := by
  intro p₁ hp₁ p₂ hp₂ heq
  by_contra hne_p
  obtain ⟨a₁, ha₁, hm₁⟩ := blockMin_mem (hne p₁ hp₁)
  obtain ⟨a₂, ha₂, hm₂⟩ := blockMin_mem (hne p₂ hp₂)
  have ha : a₁ = a₂ := WithTop.coe_injective (hm₁.symm.trans (heq.trans hm₂))
  exact Finset.disjoint_left.mp (hdisj p₁ hp₁ p₂ hp₂ hne_p) ha₁ (ha ▸ ha₂)

/-- Canonical bijection between `Finset.min`-sorted `n`-tuples in `prepartitionSet k n κ` and
unordered `n`-block prepartitions in `unorderedPrepartitionSet k n κ`. -/
noncomputable def prepartitionEquivUnordered (k n κ : ℕ) :
    {T // T ∈ prepartitionSet k n κ} ≃ {P // P ∈ unorderedPrepartitionSet k n κ} where
  toFun T :=
    ⟨Finset.univ.image T.1, by
      have hT := mem_prepartitionSet_iff.mp T.2
      have hinj : Function.Injective T.1 := by
        intro s₁ s₂ heq
        by_contra hne
        have hdis := hT.2.2.1 s₁ s₂ hne
        rw [heq] at hdis
        obtain ⟨a, ha⟩ := hT.1 s₂
        exact Finset.disjoint_left.mp hdis (Finset.mem_union_left _ ha)
          (Finset.mem_union_left _ ha)
      rw [mem_unorderedPrepartitionSet_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      · intro p hp
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
        exact hT.1 s
      · intro p hp
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
        exact hT.2.1 s
      · intro p₁ hp₁ p₂ hp₂ hne
        obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp hp₂
        exact hT.2.2.1 s₁ s₂ fun hs ↦ hne (hs ▸ rfl)
      · rw [biUnion_image_eq]
        exact hT.2.2.2.1⟩
  invFun P :=
    let hP := mem_unorderedPrepartitionSet_iff.mp P.2
    let S := P.1.image blockMin
    have hinj : Set.InjOn blockMin (P.1 : Set (Finset (Fin k) × Finset (Fin k))) :=
      blockMin_injOn hP.2.1 hP.2.2.2.1
    have hcard : S.card = n := by
      rw [Finset.card_image_of_injOn hinj, hP.1]
    let emb := S.orderEmbOfFin hcard
    let invBlock : Fin n → Finset (Fin k) × Finset (Fin k) := fun s ↦
      Classical.choose (Finset.mem_image.mp (S.orderEmbOfFin_mem hcard s))
    have hinvBlock : ∀ s, invBlock s ∈ P.1 ∧ blockMin (invBlock s) = emb s := fun s ↦
      Classical.choose_spec (Finset.mem_image.mp (S.orderEmbOfFin_mem hcard s))
    ⟨invBlock, by
      rw [mem_prepartitionSet_iff]
      have hinj_inv : Function.Injective invBlock := fun s₁ s₂ h ↦ by
        have hm : emb s₁ = emb s₂ :=
          (hinvBlock s₁).2.symm.trans (congrArg blockMin h |>.trans (hinvBlock s₂).2)
        exact emb.injective hm
      have himg : Finset.univ.image invBlock = P.1 := by
        apply Finset.eq_of_subset_of_card_le
        · intro p hp
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
          exact (hinvBlock s).1
        · rw [Finset.card_image_of_injective _ hinj_inv, Finset.card_univ, Fintype.card_fin, hP.1]
      refine ⟨fun s ↦ hP.2.1 _ (hinvBlock s).1, fun s ↦ hP.2.2.1 _ (hinvBlock s).1,
        fun s₁ s₂ hne ↦ hP.2.2.2.1 _ (hinvBlock s₁).1 _ (hinvBlock s₂).1
          fun h ↦ hne (hinj_inv h), ?_, fun s₁ s₂ hlt ↦ ?_⟩
      · have hbi := biUnion_image_eq Finset.univ invBlock (fun p ↦ p.1 ∪ p.2)
        rw [himg] at hbi
        rw [← hbi]
        exact hP.2.2.2.2
      · change blockMin (invBlock s₁) < blockMin (invBlock s₂)
        rw [(hinvBlock s₁).2, (hinvBlock s₂).2]
        exact emb.strictMono hlt⟩
  left_inv T := by
    ext s : 2
    have hT := mem_prepartitionSet_iff.mp T.2
    let P := Finset.univ.image T.1
    have hP : P ∈ unorderedPrepartitionSet k n κ := by
      rw [mem_unorderedPrepartitionSet_iff]
      have hinj : Function.Injective T.1 := fun s₁ s₂ h ↦ by
        by_contra hne
        obtain ⟨a, ha⟩ := hT.1 s₂
        exact Finset.disjoint_left.mp (hT.2.2.1 s₁ s₂ hne)
          (Finset.mem_union_left _ (h ▸ ha)) (Finset.mem_union_left _ ha)
      exact ⟨by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin],
        fun p hp ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hT.1 i,
        fun p hp ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hT.2.1 i,
        fun p₁ hp₁ p₂ hp₂ hne ↦ by
          obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hp₁
          obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hp₂
          exact hT.2.2.1 i₁ i₂ fun h ↦ hne (h ▸ rfl),
        by rw [biUnion_image_eq]; exact hT.2.2.2.1⟩
    have hP' := mem_unorderedPrepartitionSet_iff.mp hP
    let S := P.image blockMin
    have hinj_m : Set.InjOn blockMin (P : Set (Finset (Fin k) × Finset (Fin k))) :=
      blockMin_injOn hP'.2.1 hP'.2.2.2.1
    have hcard : S.card = n := by rw [Finset.card_image_of_injOn hinj_m, hP'.1]
    let f : Fin n ↪o WithTop (Fin k) := OrderEmbedding.ofStrictMono (fun i ↦ blockMin (T.1 i))
      fun s₁ s₂ hlt ↦ hT.2.2.2.2 s₁ s₂ hlt
    have hf_range : Set.range f = (S : Set (WithTop (Fin k))) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe, S, P, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨T.1 i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨p, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    have hemb : S.orderEmbOfFin hcard = f :=
      (Finset.orderEmbOfFin_unique' hcard fun i ↦ by
        rw [← Finset.mem_coe, ← hf_range]; exact Set.mem_range_self i).symm
    have hspec := Classical.choose_spec
      (Finset.mem_image.mp (S.orderEmbOfFin_mem hcard s))
    have hmem_T : T.1 s ∈ P := Finset.mem_image_of_mem T.1 (Finset.mem_univ s)
    have hmin_eq : blockMin (Classical.choose
        (Finset.mem_image.mp (S.orderEmbOfFin_mem hcard s))) = blockMin (T.1 s) := by
      rw [hspec.2, hemb]; rfl
    exact hinj_m hspec.1 hmem_T hmin_eq
  right_inv P := by
    ext1
    have hP := mem_unorderedPrepartitionSet_iff.mp P.2
    let S := P.1.image blockMin
    have hinj_m : Set.InjOn blockMin (P.1 : Set (Finset (Fin k) × Finset (Fin k))) :=
      blockMin_injOn hP.2.1 hP.2.2.2.1
    have hcard : S.card = n := by rw [Finset.card_image_of_injOn hinj_m, hP.1]
    let invBlock : Fin n → Finset (Fin k) × Finset (Fin k) := fun s ↦
      Classical.choose (Finset.mem_image.mp (S.orderEmbOfFin_mem hcard s))
    have hinvBlock : ∀ s, invBlock s ∈ P.1 ∧ blockMin (invBlock s) = S.orderEmbOfFin hcard s :=
      fun s ↦ Classical.choose_spec (Finset.mem_image.mp (S.orderEmbOfFin_mem hcard s))
    have hinj_inv : Function.Injective invBlock := fun s₁ s₂ h ↦
      (S.orderEmbOfFin hcard).injective
        ((hinvBlock s₁).2.symm.trans (congrArg blockMin h |>.trans (hinvBlock s₂).2))
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
      exact (hinvBlock s).1
    · rw [Finset.card_image_of_injective _ hinj_inv, Finset.card_univ, Fintype.card_fin, hP.1]

/-! ### 3. Step 5 `(2.12)` ERRATA Counterexample -/

private lemma phiIterAux_two_opposite (ξ₀ : ℂ) (hξ : ξ₀ ≠ 0) :
    phiIterAux 2 ![ξ₀, -ξ₀] 1 = 1 / ξ₀ - (1 - Complex.exp (-ξ₀)) / ξ₀ ^ 2 := by
  have hinner : ∀ t : ℝ,
      phiIterAux 1 (Fin.init ![ξ₀, -ξ₀]) t = (Complex.exp ((t : ℂ) * ξ₀) - 1) / ξ₀ := by
    intro t
    rw [phiIterAux_succ]
    simp only [phiIterAux_zero, mul_one, Fin.init_def, Fin.last_zero, Fin.castSucc_zero,
      Matrix.cons_val_zero]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * ξ₀) / ξ₀)
          (Complex.exp ((s : ℂ) * ξ₀)) s := fun s _ ↦ by
      have hd : HasDerivAt (fun x : ℂ ↦ Complex.exp (x * ξ₀) / ξ₀)
          (Complex.exp ((s : ℂ) * ξ₀) * ξ₀ / ξ₀) (s : ℂ) := by
        simpa [Function.comp_def] using ((Complex.hasDerivAt_exp _).comp (s : ℂ)
          ((hasDerivAt_id (s : ℂ)).mul_const ξ₀)).div_const ξ₀
      rw [mul_div_cancel_right₀ _ hξ] at hd
      exact hd.comp_ofReal
    have hint : IntervalIntegrable (fun s : ℝ ↦ Complex.exp ((s : ℂ) * ξ₀))
        MeasureTheory.volume 0 t :=
      (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    ring
  rw [phiIterAux_succ]
  simp only [show (Fin.last 1 : Fin 2) = 1 from rfl, Matrix.cons_val_one, Matrix.cons_val_zero,
    show ∀ t : ℝ, Complex.exp ((t : ℂ) * -ξ₀) * phiIterAux 1 (Fin.init ![ξ₀, -ξ₀]) t =
      (1 - Complex.exp ((t : ℂ) * -ξ₀)) / ξ₀ from fun t ↦ by
      rw [hinner t, mul_div_assoc', mul_sub, ← Complex.exp_add]
      have hz : (t : ℂ) * -ξ₀ + (t : ℂ) * ξ₀ = 0 := by ring
      rw [hz, Complex.exp_zero, mul_one]]
  have hderiv2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ ((x : ℂ) + Complex.exp ((x : ℂ) * -ξ₀) / ξ₀) / ξ₀)
        ((1 - Complex.exp ((t : ℂ) * -ξ₀)) / ξ₀) t := fun t _ ↦ by
    have hdexp : HasDerivAt (fun x : ℂ ↦ Complex.exp (x * -ξ₀) / ξ₀)
        (Complex.exp ((t : ℂ) * -ξ₀) * -ξ₀ / ξ₀) (t : ℂ) := by
      simpa [Function.comp_def] using ((Complex.hasDerivAt_exp _).comp (t : ℂ)
        ((hasDerivAt_id (t : ℂ)).mul_const (-ξ₀))).div_const ξ₀
    have hdexp' : HasDerivAt (fun x : ℂ ↦ Complex.exp (x * -ξ₀) / ξ₀)
        (-Complex.exp ((t : ℂ) * -ξ₀)) (t : ℂ) := by
      refine hdexp.congr_deriv ?_
      field_simp [hξ]
    have hd := (((hasDerivAt_id (t : ℂ)).add hdexp').div_const ξ₀).congr_deriv
      (by rw [← sub_eq_add_neg])
    exact hd.comp_ofReal
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 - Complex.exp ((t : ℂ) * -ξ₀)) / ξ₀)
      MeasureTheory.volume 0 1 :=
    ((continuous_const.sub (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).div_const ξ₀).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2 hint2]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, zero_add]
  field_simp [hξ]
  ring

private lemma phiFunc_two_opposite_five (s : ℂ) (hs : s = 1 ∨ s = -1) :
    PhiFunc ![s * (Complex.I * ((10 * Real.pi : ℝ) : ℂ)),
      -(s * (Complex.I * ((10 * Real.pi : ℝ) : ℂ)))] =
      (1 : ℂ) / (s * (Complex.I * ((10 * Real.pi : ℝ) : ℂ))) := by
  let ξ₀ : ℂ := s * (Complex.I * ((10 * Real.pi : ℝ) : ℂ))
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hξ : ξ₀ ≠ 0 := mul_ne_zero hs0
    (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (show 0 < 10 * Real.pi by positivity).ne'))
  have hexp : Complex.exp (-ξ₀) = 1 := by
    rcases hs with rfl | rfl
    · have h : -ξ₀ = (-5 : ℤ) * (2 * Real.pi * Complex.I) := by
        simp only [ξ₀]; push_cast; ring
      rw [h, Complex.exp_int_mul_two_pi_mul_I]
    · have h : -ξ₀ = (5 : ℤ) * (2 * Real.pi * Complex.I) := by
        simp only [ξ₀]; push_cast; ring
      rw [h, Complex.exp_int_mul_two_pi_mul_I]
  rw [PhiFunc_def, phiIterAux_two_opposite ξ₀ hξ, hexp, sub_self, zero_div, sub_zero]

/-- Explicit shifted sum `⟨b⟩_{univ} = (3, 3)` for `b = ![(5, 0), (0, 5)]`. -/
theorem shiftedSum_pair_five_zero :
    shiftedSum ![(5, 0), (0, 5)] Finset.univ = (3, 3) := by
  simp [shiftedSum_apply, Fin.sum_univ_two]

/-- Exact evaluation `ψ̂_2(μ^{(5,0)}, μ^{(0,5)}) = (-5 / (2π)) adHam (μ^{(4,4)})`. -/
theorem psiHatMu_pair_five_zero_eq :
    psiHatMu ![(5, 0), (0, 5)] =
      ((-5 : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) • adHam (mu (4, 4)) := by
  let b : Fin 2 → ℕ × ℕ := ![(5, 0), (0, 5)]
  let ξ₀ : ℂ := Complex.I * ((10 * Real.pi : ℝ) : ℂ)
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hS2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {1, Equiv.swap (0 : Fin 2) 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : σ 0 = 0
    · left
      ext j; fin_cases j
      · exact congrArg Fin.val h0
      · have hne1 : σ 1 ≠ 0 := fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (σ.injective (h.trans h0.symm))
        have h1 : σ 1 = 1 := by omega
        exact congrArg Fin.val h1
    · right
      have h01 : σ 0 = 1 := by omega
      have hne1 : σ 1 ≠ 1 := fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (σ.injective (h.trans h01.symm))
      have h10 : σ 1 = 0 := by omega
      ext j; fin_cases j
      · simpa using congrArg Fin.val h01
      · simpa using congrArg Fin.val h10
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have := DFunLike.congr_fun h 0
    simp at this
  have h1 : (fun j : Fin 2 ↦ eigenvalue (b ((1 : Equiv.Perm (Fin 2)) j))) =
      ![1 * ξ₀, -(1 * ξ₀)] := by
    ext j; fin_cases j
    · simp only [Equiv.Perm.coe_one, id_eq, b, eigenvalue_apply, ξ₀]
      push_cast; ring
    · simp only [Equiv.Perm.coe_one, id_eq, b, eigenvalue_apply, ξ₀]
      push_cast; ring
  have h2 : (fun j : Fin 2 ↦ eigenvalue (b (Equiv.swap (0 : Fin 2) 1 j))) =
      ![(-1) * ξ₀, -((-1) * ξ₀)] := by
    ext j; fin_cases j
    · change eigenvalue (b (Equiv.swap (0 : Fin 2) 1 0)) = (-1) * ξ₀
      rw [Equiv.swap_apply_left]
      simp only [b, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, eigenvalue_apply, ξ₀]
      push_cast; ring
    · change eigenvalue (b (Equiv.swap (0 : Fin 2) 1 1)) = -((-1) * ξ₀)
      rw [Equiv.swap_apply_right]
      simp only [b, Fin.isValue, Matrix.cons_val_zero, eigenvalue_apply, ξ₀]
      push_cast; ring
  have hprod1 : adHamMuProd (fun j : Fin 2 ↦ b ((1 : Equiv.Perm (Fin 2)) j)) =
      adHam (mu (5, 0)) * adHam (mu (0, 5)) := by
    rw [adHamMuProd_succ]
    congr 1
    exact adHamMuProd_one _
  have hprod2 : adHamMuProd (fun j : Fin 2 ↦ b (Equiv.swap (0 : Fin 2) 1 j)) =
      adHam (mu (0, 5)) * adHam (mu (5, 0)) := by
    rw [adHamMuProd_succ]
    congr 1
    exact adHamMuProd_one _
  have hcomm : adHam (mu (5, 0)) * adHam (mu (0, 5)) -
      adHam (mu (0, 5)) * adHam (mu (5, 0)) =
      ((-25 : ℂ) * Complex.I) • adHam (mu (4, 4)) := by
    rw [comm_adHam_eq_adHam_poissonBracket, poissonBracket_mu]
    simp only [Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceSub, adHam_smul]
    congr 1
    push_cast; ring
  rw [psiHatMu_def, hS2, Finset.sum_pair hne, phiHatMu_def, phiHatMu_def, h1, h2,
    phiFunc_two_opposite_five 1 (Or.inl rfl), phiFunc_two_opposite_five (-1) (Or.inr rfl),
    hprod1, hprod2]
  have hpos : (1 : ℂ) / (1 * (Complex.I * ((10 * Real.pi : ℝ) : ℂ))) = 1 / ξ₀ := by
    simp only [ξ₀, one_mul]
  have hneg : (1 : ℂ) / ((-1 : ℂ) * (Complex.I * ((10 * Real.pi : ℝ) : ℂ))) = -(1 / ξ₀) := by
    simp only [ξ₀]; ring
  rw [hpos, hneg, neg_smul, ← sub_eq_add_neg, ← smul_sub, hcomm, smul_smul]
  congr 1
  simp only [ξ₀]
  field_simp [hpi, Complex.I_ne_zero]
  push_cast
  ring

/-- Counterexample witnessing the Step 5 erratum on `b = ![(5, 0), (0, 5)]`: `shiftedSum` equals
`(3, 3)` (`d = 3`, whereas the printed unshifted convention would take `d = 1` and yield
`-1 / (2π)` instead of `-5 / (2π)`). -/
theorem psiHatMu_pair_five_zero_ne_printed :
    psiHatMu ![(5, 0), (0, 5)] (mu (2, 1)) ≠
      ((-1 : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) • adHam (mu (4, 4)) (mu (2, 1)) := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [psiHatMu_pair_five_zero_eq, LinearMap.smul_apply]
  have hval : adHam (mu (4, 4)) (mu (2, 1)) = (4 * Complex.I) • mu (5, 4) := by
    rw [adHam_apply, poissonBracket_mu]
    congr 1
    · push_cast; ring
  rw [hval, smul_smul, smul_smul]
  intro h
  have hc := congrArg (MvPowerSeries.coeff (toFinsupp (5, 4))) h
  simp only [MvPowerSeries.coeff_smul, coeff_mu, ↓reduceIte, mul_one] at hc
  have hc' : (-5 : ℂ) / ((2 * Real.pi : ℝ) : ℂ) * (4 * Complex.I) -
      (-1 : ℂ) / ((2 * Real.pi : ℝ) : ℂ) * (4 * Complex.I) = 0 := sub_eq_zero.mpr hc
  have hnz : (-5 : ℂ) / ((2 * Real.pi : ℝ) : ℂ) * (4 * Complex.I) -
      (-1 : ℂ) / ((2 * Real.pi : ℝ) : ℂ) * (4 * Complex.I) ≠ 0 := by
    have heq : (-5 : ℂ) / ((2 * Real.pi : ℝ) : ℂ) * (4 * Complex.I) -
        (-1 : ℂ) / ((2 * Real.pi : ℝ) : ℂ) * (4 * Complex.I) =
        (-16 * Complex.I) / ((2 * Real.pi : ℝ) : ℂ) := by ring
    rw [heq]
    exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hpi
  exact hnz hc'

/-! ### 4. Proposition 2.4: Prepartition Expansion of `Ψ̂_k` -/

private lemma hasOrder_pderiv_local {p : ℕ} {F : MvPowerSeries (Fin 2) ℂ}
    (hF : HasOrder p F) (i : Fin 2) : HasOrder (p - 1) (MvPowerSeries.pderiv i F) := by
  rw [hasOrder_iff]; intro γ hγ; fin_cases i
  · change MvPowerSeries.coeff (toFinsupp γ) (MvPowerSeries.pderiv 0 F) = 0
    have heq : toFinsupp γ + Finsupp.single 0 1 = toFinsupp (γ.1 + 1, γ.2) := by
      ext j; fin_cases j <;> simp [toFinsupp_apply_zero, toFinsupp_apply_one]
    rw [MvPowerSeries.coeff_pderiv, heq, hasOrder_iff.mp hF (γ.1 + 1, γ.2) (by lia), zero_mul]
  · change MvPowerSeries.coeff (toFinsupp γ) (MvPowerSeries.pderiv 1 F) = 0
    have heq : toFinsupp γ + Finsupp.single 1 1 = toFinsupp (γ.1, γ.2 + 1) := by
      ext j; fin_cases j <;> simp [toFinsupp_apply_zero, toFinsupp_apply_one]
    rw [MvPowerSeries.coeff_pderiv, heq, hasOrder_iff.mp hF (γ.1, γ.2 + 1) (by lia), zero_mul]

private lemma hasOrder_adHam_pred {p : ℕ} {F φ : MvPowerSeries (Fin 2) ℂ}
    (hφ : HasOrder (p + 1) φ) : HasOrder p (adHam F φ) := by
  rw [adHam_apply, poissonBracket_def]; refine hasOrder_smul _ (hasOrder_sub ?_ ?_)
  · simpa using hasOrder_mul (hasOrder_pderiv_local (hasOrder_zero F) 1)
      (hasOrder_pderiv_local hφ 0)
  · simpa using hasOrder_mul (hasOrder_pderiv_local (hasOrder_zero F) 0)
      (hasOrder_pderiv_local hφ 1)

private lemma hasOrder_adHamProd_local {m : ℕ} (F : Fin m → MvPowerSeries (Fin 2) ℂ) :
    ∀ {p : ℕ} {φ : MvPowerSeries (Fin 2) ℂ}, HasOrder (p + m) φ → HasOrder p (adHamProd F φ) := by
  induction m with
  | zero => intro p φ hφ; rw [adHamProd_zero]; simpa using hφ
  | succ m ih =>
    intro p φ hφ; rw [adHamProd_succ, mul_apply_eq_comp]
    exact hasOrder_adHam_pred (ih _ (by rwa [add_right_comm p 1 m, add_assoc]))

private lemma hasOrder_listProd_of_pred {n : ℕ}
    (G : Fin n → Module.End ℂ (MvPowerSeries (Fin 2) ℂ))
    (hG : ∀ i : Fin n, ∀ (q : ℕ) (ψ : MvPowerSeries (Fin 2) ℂ),
      HasOrder (q + 1) ψ → HasOrder q (G i ψ)) :
    ∀ {p : ℕ} {φ : MvPowerSeries (Fin 2) ℂ},
      HasOrder (p + n) φ → HasOrder p ((List.ofFn G).prod φ) := by
  induction n with
  | zero => intro p φ hφ; simpa using hφ
  | succ n ih =>
    intro p φ hφ; rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp]
    exact hG 0 p _ (ih (fun i ↦ G i.succ) (fun i ↦ hG i.succ)
      (by rwa [add_right_comm p 1 n, add_assoc]))

private lemma hasOrder_PTuple {k n : ℕ} (T : Fin n → Finset (Fin k) × Finset (Fin k))
    (b : Fin k → ℕ × ℕ) {p : ℕ} {φ : MvPowerSeries (Fin 2) ℂ} (hφ : HasOrder (p + n) φ) :
    HasOrder p (PTuple T b φ) := by
  rw [PTuple_def, symmOp_apply]
  exact hasOrder_smul _ (hasOrder_sum _ _ fun σ _ ↦ hasOrder_listProd_of_pred
    (fun i ↦ PBlock (T (σ i)).1 (T (σ i)).2 b)
    (fun _ _ _ hψ ↦ by rw [PBlock_apply]; exact hasOrder_smul _ (hasOrder_adHam_pred hψ)) hφ)

private lemma hasOrder_psiHatMu {k : ℕ} (b : Fin k → ℕ × ℕ)
    {p : ℕ} {φ : MvPowerSeries (Fin 2) ℂ} (hφ : HasOrder (p + k) φ) :
    HasOrder p (psiHatMu b φ) := by
  rw [psiHatMu_apply]; exact hasOrder_sum _ _ fun _ _ ↦ by
    rw [phiHatMu_apply, adHamMuProd_def]; exact hasOrder_smul _ (hasOrder_adHamProd_local _ hφ)

private lemma eq_of_coeff_mu_eq {k : ℕ} (L₁ L₂ : Module.End ℂ (MvPowerSeries (Fin 2) ℂ))
    (hL₁ : ∀ p φ, HasOrder (p + k) φ → HasOrder p (L₁ φ))
    (hL₂ : ∀ p φ, HasOrder (p + k) φ → HasOrder p (L₂ φ))
    (hmu : ∀ γ δ : ℕ × ℕ, MvPowerSeries.coeff (toFinsupp γ) (L₁ (mu δ)) =
      MvPowerSeries.coeff (toFinsupp γ) (L₂ (mu δ))) : L₁ = L₂ := by
  refine LinearMap.ext fun φ ↦ MvPowerSeries.ext fun d ↦ ?_; rw [← toFinsupp_of_apply d]
  let γ : ℕ × ℕ := (d 0, d 1)
  let φt := ∑ δ ∈ jetFinset (γ.1 + γ.2 + k), MvPowerSeries.coeff (toFinsupp δ) φ • mu δ
  have htr : HasOrder ((γ.1 + γ.2 + 1) + k) (φ - φt) := hasOrder_iff.mpr fun α hα ↦ by
    rw [map_sub, sub_eq_zero]
    simp only [φt, map_sum, MvPowerSeries.coeff_smul, coeff_mu, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single α (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
        (fun hm ↦ absurd (mem_jetFinset_iff.mpr (by lia)) hm),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hL (L : Module.End ℂ (MvPowerSeries (Fin 2) ℂ))
      (hLo : ∀ p ψ, HasOrder (p + k) ψ → HasOrder p (L ψ)) :
      MvPowerSeries.coeff (toFinsupp γ) (L φ) = MvPowerSeries.coeff (toFinsupp γ) (L φt) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub L]
    exact hasOrder_iff.mp (hLo (γ.1 + γ.2 + 1) (φ - φt) htr) γ (by lia)
  rw [hL L₁ hL₁, hL L₂ hL₂]; simp only [φt, map_sum, map_smul]
  exact Finset.sum_congr rfl fun δ _ ↦ by rw [hmu γ δ]

private lemma mu_one_one_pow_local : ∀ m : ℕ, mu (1, 1) ^ m = mu (m, m)
  | 0 => by simp
  | m + 1 => by rw [pow_succ, mu_one_one_pow_local m, mu_mul_mu]

private lemma prod_mu_eq : ∀ (r : ℕ) (η : Fin r → ℕ × ℕ),
    (∏ j : Fin r, mu (η j)) = mu (∑ j : Fin r, (η j).1, ∑ j : Fin r, (η j).2)
  | 0, _ => by simp
  | r + 1, η => by rw [Fin.prod_univ_succ, prod_mu_eq r (fun j ↦ η j.succ), mu_mul_mu,
      Fin.sum_univ_succ, Fin.sum_univ_succ]

private def shiftMonomial (d r : ℕ) (η : Fin r → ℕ × ℕ) : ℕ × ℕ :=
  (d + 1 - r + ∑ j : Fin r, (η j).1, d + 1 - r + ∑ j : Fin r, (η j).2)

private noncomputable def gTermCoeff (d s r : ℕ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) * isochronicityCoeff d s *
    (((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ s) * ((d + 1).choose r : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ r)

private lemma gTermCoeff_eq {d s r : ℕ} (hs : 1 ≤ s) (hr : r ≤ d + 1) :
    gTermCoeff d s r = ((-1 : ℂ) ^ (s - 1) * (Nat.descFactorial (d + s) (s + r - 1) : ℂ) /
        (((2 * Real.pi : ℝ) : ℂ) ^ (s + r - 1))) *
      ((s.factorial : ℂ)⁻¹ * (r.factorial : ℂ)⁻¹) := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hfac (m : ℕ) : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hch : ((d + 1).choose r : ℂ) =
      ((d + 1).factorial : ℂ) / ((r.factorial : ℂ) * ((d + 1 - r).factorial : ℂ)) := by
    rw [Nat.choose_eq_factorial_div_factorial hr,
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hr), Nat.cast_mul]
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (d + 1 - r))).ne'
  have hdesc : (Nat.descFactorial (d + s) (s + r - 1) : ℂ) * ((d + 1 - r).factorial : ℂ) =
      ((d + s).factorial : ℂ) := by
    exact_mod_cast (by
      rw [Nat.descFactorial_eq_div (by lia), show (d + s) - (s + r - 1) = d + 1 - r by lia]
      exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by lia)) :
      Nat.descFactorial (d + s) (s + r - 1) * (d + 1 - r).factorial = (d + s).factorial)
  rw [gTermCoeff, isochronicityCoeff_def, hch, Nat.cast_mul, inv_pow, inv_pow, ← hdesc]
  field_simp [hpi, hfac s, hfac r, hfac (d + 1), hfac (d + 1 - r),
    pow_ne_zero (s + r - 1) hpi, pow_ne_zero s hpi, pow_ne_zero r hpi]
  rw [mul_assoc _ (((2 * Real.pi : ℝ) : ℂ) ^ s), show ((2 * Real.pi : ℝ) : ℂ) ^ s *
      ((2 * Real.pi : ℝ) : ℂ) ^ r = ((2 * Real.pi : ℝ) : ℂ) ^ (s + r - 1) *
      ((2 * Real.pi : ℝ) : ℂ) by rw [← pow_add, ← pow_succ, show s + r - 1 + 1 = s + r by lia]]
  ring

private lemma hasOrder_pow_sub_pow_local {N : ℕ} {A B : MvPowerSeries (Fin 2) ℂ}
    (hA : HasOrder 2 A) (hB : HasOrder 2 B) (hAB : HasOrder (N + 3) (A - B)) :
    ∀ m : ℕ, HasOrder (N + 3) (A ^ m - B ^ m)
  | 0 => hasOrder_iff.mpr fun _ _ ↦ by simp
  | m + 1 => by
    rw [show A ^ (m + 1) - B ^ (m + 1) = (A ^ m - B ^ m) * A + B ^ m * (A - B) by ring]
    exact hasOrder_add
      (hasOrder_mono (by lia) (hasOrder_mul (hasOrder_pow_sub_pow_local hA hB hAB m) hA))
      (hasOrder_mono (by lia) (hasOrder_mul (hasOrder_pow hB m) hAB))

private lemma adJet_GPolySeries_eq (N : ℕ) (H : ℕ × ℕ → ℂ) :
    adJet N (GPolySeries N H) =
      ∑ d ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 (2 * d), ∑ r ∈ Finset.range (d + 2),
        ∑ β ∈ sigmaIndexSet d s, ∑ η ∈ jetTupleFinset N r,
          (gTermCoeff d s r * hProd H β * hProd H η) • adJet N (mu (shiftMonomial d r η)) := by
  let c : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹
  let HStarTrunc : MvPowerSeries (Fin 2) ℂ := ∑ α ∈ jetPerturbFinset N, H α • mu α
  have hAB : HasOrder (N + 3) ((mu (1, 1) + c • HStar H) - (mu (1, 1) + c • HStarTrunc)) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub]
    refine hasOrder_smul _ (hasOrder_iff.mpr fun α hα ↦ ?_)
    simp only [map_sub, coeff_HStar, HStarTrunc, map_sum, MvPowerSeries.coeff_smul, coeff_mu,
      mul_ite, mul_one, mul_zero, sub_eq_zero]
    split_ifs with h3
    · rw [Finset.sum_eq_single α (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
        (fun hm ↦ absurd (mem_jetPerturbFinset_iff.mpr ⟨by lia, h3⟩) hm),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · exact (Finset.sum_eq_zero fun β hβ ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (heq ▸ (mem_jetPerturbFinset_iff.mp hβ).2) h3).symm
  rw [GPolySeries_def, adJet_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [adJet_smul]
  have had_pow : adJet N ((c • (H2 + HStar H)) ^ (d + 1)) =
      adJet N ((c • HStarTrunc + mu (1, 1)) ^ (d + 1)) := by
    rw [show c • (H2 + HStar H) = mu (1, 1) + c • HStar H by
      rw [smul_add, H2_def, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Real.two_pi_pos.ne'),
        one_smul], add_comm (c • HStarTrunc)]
    refine adJet_congr N fun α hα ↦ sub_eq_zero.mp (by
      rw [← map_sub]; exact hasOrder_iff.mp (hasOrder_pow_sub_pow_local
        (hasOrder_add (hasOrder_mu (α := (1, 1)))
          (hasOrder_smul _ (hasOrder_mono (by lia) (hasOrder_HStar H))))
        (hasOrder_add (hasOrder_mu (α := (1, 1))) (hasOrder_smul _ (hasOrder_sum _ _ fun β hβ ↦
          hasOrder_smul _ (hasOrder_mono (by have := (mem_jetPerturbFinset_iff.mp hβ).2; lia)
            hasOrder_mu)))) hAB (d + 1)) α (by lia))
  rw [had_pow, add_pow, adJet_sum, pCoeff_eq_sum_sigmaSum, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sigmaSum_def, Finset.smul_sum]; simp_rw [hProd_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hterm : adJet N ((c • HStarTrunc) ^ r * mu (1, 1) ^ (d + 1 - r) *
        (((d + 1).choose r : ℕ) : MvPowerSeries (Fin 2) ℂ)) =
      ∑ η ∈ jetTupleFinset N r, (c ^ r * ((d + 1).choose r : ℂ) * hProd H η) •
        adJet N (mu (shiftMonomial d r η)) := by
    rw [smul_pow, Finset.sum_pow', show Fintype.piFinset (fun _ : Fin r ↦ jetPerturbFinset N) =
        jetTupleFinset N r by ext; simp, Finset.smul_sum,
      show (((d + 1).choose r : ℕ) : MvPowerSeries (Fin 2) ℂ) =
        ((d + 1).choose r : ℂ) • 1 by simp [Algebra.smul_def],
      Finset.sum_mul, Finset.sum_mul, adJet_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.prod_smul, smul_smul, hProd_apply, mu_one_one_pow_local, prod_mu_eq,
      smul_mul_assoc, mu_mul_mu, mul_smul_comm, mul_one, smul_smul, adJet_smul]
    exact congrArg₂ (· • ·) (by ring) (by congr 2; exact Prod.ext (add_comm _ _) (add_comm _ _))
  rw [hterm]; simp_rw [Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun η _ ↦ by
    rw [smul_smul]; congr 1; dsimp only [gTermCoeff, c]; rw [hProd_apply]; ring

private noncomputable def HPoly {k : ℕ} (b : Fin k → ℕ × ℕ) (α : ℕ × ℕ) :
    MvPolynomial (Fin k) ℂ := ∑ j : Fin k, if b j = α then MvPolynomial.X j else 0

private noncomputable def hProdPoly {k m : ℕ} (b : Fin k → ℕ × ℕ) (β : Fin m → ℕ × ℕ) :
    MvPolynomial (Fin k) ℂ := ∏ i : Fin m, HPoly b (β i)

private def HVal {k : ℕ} (b : Fin k → ℕ × ℕ) (t : Fin k → ℂ) (α : ℕ × ℕ) : ℂ :=
  ∑ j : Fin k, if b j = α then t j else 0

private lemma eval_hProdPoly {k m : ℕ} (b : Fin k → ℕ × ℕ) (t : Fin k → ℂ) (β : Fin m → ℕ × ℕ) :
    MvPolynomial.eval t (hProdPoly b β) = hProd (HVal b t) β := by
  simp only [hProdPoly, HPoly, HVal, hProd_apply, map_prod, map_sum,
    apply_ite (MvPolynomial.eval t), MvPolynomial.eval_X, map_zero]

private lemma hProdPoly_eq_sum {k m : ℕ} (b : Fin k → ℕ × ℕ) (β : Fin m → ℕ × ℕ) :
    hProdPoly b β = ∑ f : Fin m → Fin k,
      if (fun i ↦ b (f i)) = β then ∏ i : Fin m, MvPolynomial.X (f i) else 0 := by
  rw [hProdPoly]; simp_rw [HPoly]; rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_; split_ifs with h
  · exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun hne ↦ absurd (congrFun h i) hne
  · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, b (f i) ≠ β i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun heq ↦ absurd heq hi₀)

private noncomputable def muOne (k : ℕ) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)

private lemma coeff_muOne_C {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    (MvPolynomial.C z : MvPolynomial (Fin k) ℂ).coeff (muOne k) = 0 := by
  rw [MvPolynomial.coeff_C, ite_eq_right_iff]; exact fun h ↦ by
    have := DFunLike.congr_fun h.symm ⟨0, hk⟩; simp [muOne] at this

private lemma coeff_muOne_prod_X {k : ℕ} {α : Type*} [Fintype α] (g : α → Fin k) :
    (∏ a : α, (MvPolynomial.X (g a) : MvPolynomial (Fin k) ℂ)).coeff (muOne k) =
      if Function.Bijective g then 1 else 0 := by
  classical
  have hmono : (∏ a : α, (MvPolynomial.X (g a) : MvPolynomial (Fin k) ℂ)) =
      MvPolynomial.monomial (∑ a : α, Finsupp.single (g a) 1) 1 := by
    simp_rw [show ∀ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 from fun _ ↦ rfl]
    induction (Finset.univ : Finset α) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul_monomial,
        one_mul]
  rw [hmono, MvPolynomial.coeff_monomial]; congr 1
  rw [eq_iff_iff, Finsupp.ext_iff, Function.bijective_iff_existsUnique]
  refine forall_congr' fun j ↦ ?_
  rw [show (muOne k) j = 1 from by simp [muOne], show (∑ a : α, Finsupp.single (g a) 1) j =
      (Finset.univ.filter fun a : α ↦ g a = j).card from by
    rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.card_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [Finsupp.single_apply], Finset.card_eq_one]
  simp_rw [Finset.eq_singleton_iff_unique_mem, Finset.mem_filter, Finset.mem_univ, true_and]; rfl

private lemma matrix_map_sum {m n α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    {F : Type*} [FunLike F α β] [AddMonoidHomClass F α β] (f : F) {ι : Type*}
    (s : Finset ι) (A : ι → Matrix m n α) : (∑ i ∈ s, A i).map f = ∑ i ∈ s, (A i).map f := by
  ext i j; simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]

private lemma list_prod_ofFn_matrix_map {m R S : Type*} [Fintype m] [DecidableEq m]
    [Semiring R] [Semiring S] (f : R →+* S) :
    ∀ {n : ℕ} (A : Fin n → Matrix m m R),
      (List.ofFn fun i ↦ (A i).map f).prod = (List.ofFn A).prod.map f
  | 0, _ => by simp [Matrix.map_one]
  | n + 1, A => by rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      list_prod_ofFn_matrix_map f (fun i ↦ A i.succ), Matrix.map_mul]

private lemma list_prod_ofFn_sum {M : Type*} [Semiring M] :
    ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] (f : ∀ i : Fin n, α i → M),
      (List.ofFn fun i ↦ ∑ x : α i, f i x).prod =
        ∑ g : (∀ i : Fin n, α i), (List.ofFn fun i ↦ f i (g i)).prod
  | 0, _, _, _ => by simp
  | n + 1, α, _, f => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_ofFn_sum (fun i ↦ f i.succ), Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    exact Finset.sum_bij (fun q _ ↦ Fin.cons q.1 q.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Prod.ext (by simpa using congrFun h 0)
        (funext fun i ↦ by simpa using congrFun h i.succ))
      (fun g _ ↦ ⟨(g 0, fun i ↦ g i.succ), Finset.mem_univ _,
        funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i⟩)
      fun _ _ ↦ by simp [List.ofFn_succ, List.prod_cons]

private lemma sum_pow_eq_sum_list_prod {M ι : Type*} [Semiring M] (s : Finset ι) (f : ι → M)
    (n : ℕ) : (∑ a ∈ s, f a) ^ n =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin n ↦ s), (List.ofFn fun i ↦ f (p i)).prod := by
  have hpow (m : ℕ) (a : M) : a ^ m = (List.ofFn fun _ : Fin m ↦ a).prod := by
    induction m with
    | zero => simp | succ m ih => rw [pow_succ', List.ofFn_succ, List.prod_cons, ih]
  rw [hpow, ← Finset.sum_coe_sort s f, list_prod_ofFn_sum]
  exact Finset.sum_bij (fun p _ u ↦ (p u).1) (fun p _ ↦ Fintype.mem_piFinset.mpr fun u ↦ (p u).2)
    (fun _ _ _ _ h ↦ funext fun u ↦ Subtype.ext (congrFun h u))
    (fun p hp ↦ ⟨fun u ↦ ⟨p u, Fintype.mem_piFinset.mp hp u⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

private lemma list_prod_ofFn_smul {n : ℕ} {R M : Type*} [CommSemiring R] [Semiring M]
    [Module R M] [IsScalarTower R M M] [SMulCommClass R M M] (c : Fin n → R) (A : Fin n → M) :
    (List.ofFn fun i ↦ c i • A i).prod = (∏ i : Fin n, c i) • (List.ofFn A).prod := by
  induction n with | zero => simp | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ c i.succ) (fun i ↦ A i.succ),
      smul_mul_smul_comm, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]

private lemma list_prod_ofFn_eq_zero {n : ℕ} {M : Type*} [Semiring M] (A : Fin n → M)
    {i₀ : Fin n} (h0 : A i₀ = 0) : (List.ofFn A).prod = 0 :=
  List.prod_eq_zero (List.mem_ofFn.mpr ⟨i₀, h0⟩)

private lemma list_prod_adJet_mu_eq (N : ℕ) : ∀ {n : ℕ} (u : Fin n → ℕ × ℕ),
    (List.ofFn fun i : Fin n ↦ adJet N (mu (u i))).prod = adJetMuProd N u
  | 0, _ => by simp [adJetMuProd_zero]
  | n + 1, u => by rw [List.ofFn_succ, List.prod_cons, list_prod_adJet_mu_eq N (fun i ↦ u i.succ),
      adJetMuProd_succ]

private lemma adJetMuProd_entry_eq_coeff {N n : ℕ} {u : Fin n → ℕ × ℕ}
    (hu : ∀ i : Fin n, 2 ≤ (u i).1 + (u i).2) (γIdx δIdx : JetIdx N) :
    adJetMuProd N u γIdx δIdx =
      MvPowerSeries.coeff (toFinsupp γIdx.1) (adHamMuProd u (mu δIdx.1)) := by
  have hvec := congrFun (adJetMuProd_mulVec_projJet N hu (mu δIdx.1)) γIdx
  rw [projJet_apply] at hvec; rw [← hvec, Matrix.mulVec, dotProduct, Finset.sum_eq_single δIdx]
  · simp [projJet_apply]
  · intro η _ hne; simp [projJet_apply, show η.1 ≠ δIdx.1 from fun h ↦ hne (Subtype.ext h)]
  · intro hm; exact absurd (Finset.mem_univ δIdx) hm

private lemma card_filter_image_eq_factorial {k : ℕ} (s : Finset (Fin k)) :
    (Finset.univ.filter fun f : Fin s.card → Fin k ↦ Finset.univ.image f = s).card =
      s.card.factorial := by
  classical
  let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  rw [show s.card.factorial = (Finset.univ : Finset (Equiv.Perm (Fin s.card))).card by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]]
  refine Finset.card_bij (fun f hf ↦ Equiv.ofBijective (fun i ↦ e ⟨f i, (Finset.mem_filter.mp
      hf).2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)⟩) (e.bijective.comp
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun ⟨x, hx⟩ ↦ by
      rw [← (Finset.mem_filter.mp hf).2, Finset.mem_image] at hx
      obtain ⟨i, _, hi⟩ := hx; exact ⟨i, Subtype.ext hi⟩, by simp⟩)))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ funext fun i ↦
      congrArg Subtype.val (e.injective (DFunLike.congr_fun heq i)))
    fun σ _ ↦ ⟨fun i ↦ (e.symm (σ i)).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm (σ i)).2, fun hx ↦ ⟨σ⁻¹ (e ⟨x, hx⟩), by simp⟩⟩⟩,
      by ext i; simp⟩

private noncomputable def orderedPrepartitionSet (k n : ℕ) :
    Finset (Fin n → Finset (Fin k) × Finset (Fin k)) := by
  classical
  exact Finset.univ.filter fun Q ↦ (∀ s, (Q s).1.Nonempty) ∧ (∀ s, Disjoint (Q s).1 (Q s).2) ∧
    (∀ s₁ s₂, s₁ ≠ s₂ → Disjoint ((Q s₁).1 ∪ (Q s₁).2) ((Q s₂).1 ∪ (Q s₂).2)) ∧
    (Finset.univ.biUnion fun s ↦ (Q s).1 ∪ (Q s).2).card = k

private lemma mem_orderedPrepartitionSet_iff {k n : ℕ}
    {Q : Fin n → Finset (Fin k) × Finset (Fin k)} :
    Q ∈ orderedPrepartitionSet k n ↔ (∀ s, (Q s).1.Nonempty) ∧ (∀ s, Disjoint (Q s).1 (Q s).2) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → Disjoint ((Q s₁).1 ∪ (Q s₁).2) ((Q s₂).1 ∪ (Q s₂).2)) ∧
      (Finset.univ.biUnion fun s ↦ (Q s).1 ∪ (Q s).2).card = k := by
  simp [orderedPrepartitionSet]

private def paramSet (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ (Finset.Icc 1 (2 * N) ×ˢ Finset.range (N + 2))).filter
    fun p ↦ p.2.1 ≤ 2 * p.1 ∧ p.2.2 < p.1 + 2

private lemma mem_paramSet_iff {N : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ paramSet N ↔ 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ 2 * p.1 ∧ p.2.2 < p.1 + 2 := by
  simp only [paramSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  lia

private lemma PBlock_eq_zero_of_lt {k : ℕ} {b : Fin k → ℕ × ℕ} {K L : Finset (Fin k)}
    (hlt : (shiftedSum b K).1.toNat + 1 < L.card) : PBlock K L b = 0 := by
  rw [PBlock_def, alphaBlock_def]; split_ifs with h
  · have := h.1.card_pos; dsimp only; rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by lia),
      Nat.cast_zero, mul_zero, zero_div, zero_smul]
  · rw [zero_smul]

private lemma PBlock_eq_alpha_smul_adHam_mu {k : ℕ} {b : Fin k → ℕ × ℕ}
    {K L : Finset (Fin k)} (hK : K.Nonempty) (hdisj : Disjoint K L)
    {d : ℕ} (hd : 1 ≤ d) (hdiag : shiftedSum b K = ((d : ℤ), (d : ℤ))) (hr : L.card ≤ d + 1) :
    PBlock K L b = ((-1 : ℂ) ^ (K.card - 1) *
        (Nat.descFactorial (d + K.card) (K.card + L.card - 1) : ℂ) /
        (((2 * Real.pi : ℝ) : ℂ) ^ (K.card + L.card - 1))) •
      adHam (mu (d + 1 - L.card + ∑ x ∈ L, (b x).1, d + 1 - L.card + ∑ x ∈ L, (b x).2)) := by
  rw [PBlock_def, alphaBlock_def]
  have h1 := congrArg Prod.fst hdiag; have h2 := congrArg Prod.snd hdiag
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hK, h1.trans h2.symm, by lia⟩ h]
  dsimp only; rw [show (shiftedSum b K).1.toNat = d by lia]; congr 2
  have hsu (f : Fin k → ℕ) (hK_eq : ∑ j ∈ K, ((f j : ℤ) - 1) = (d : ℤ)) :
      (∑ j ∈ K ∪ L, ((f j : ℤ) - 1)) + 1 = ((d + 1 - L.card + ∑ x ∈ L, f x : ℕ) : ℤ) := by
    rw [Finset.sum_union hdisj, hK_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one]; push_cast; lia
  have hs1 := hsu (fun j ↦ (b j).1) (by simpa [shiftedSum_apply] using h1)
  have hs2 := hsu (fun j ↦ (b j).2) (by simpa [shiftedSum_apply] using h2)
  rw [muShifted_of_nonneg (by simp only [shiftedSum_apply]; lia)
    (by simp only [shiftedSum_apply]; lia)]
  simp only [shiftedSum_apply] at hs1 hs2 ⊢; rw [hs1, hs2, Int.toNat_natCast, Int.toNat_natCast]

private noncomputable def lhsMat (N : ℕ) {k : ℕ} (b : Fin k → ℕ × ℕ) :
    Matrix (JetIdx N) (JetIdx N) (MvPolynomial (Fin k) ℂ) :=
  1 + ∑ m ∈ Finset.Icc 1 N, ∑ β ∈ jetTupleFinset N m,
    (MvPolynomial.C (phiIterAux m (fun j ↦ eigenvalue (β j)) 1) * hProdPoly b β) •
      ((adJetMuProd N β).map MvPolynomial.C)

private noncomputable def gMat (N : ℕ) {k : ℕ} (b : Fin k → ℕ × ℕ) :
    Matrix (JetIdx N) (JetIdx N) (MvPolynomial (Fin k) ℂ) :=
  ∑ d ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 1 (2 * d), ∑ r ∈ Finset.range (d + 2),
    ∑ β ∈ sigmaIndexSet d s, ∑ η ∈ jetTupleFinset N r,
      (MvPolynomial.C (gTermCoeff d s r) * hProdPoly b β * hProdPoly b η) •
        ((adJet N (mu (shiftMonomial d r η))).map MvPolynomial.C)

private noncomputable def rhsMat (N : ℕ) {k : ℕ} (b : Fin k → ℕ × ℕ) :
    Matrix (JetIdx N) (JetIdx N) (MvPolynomial (Fin k) ℂ) :=
  ∑ n ∈ Finset.range (N + 1),
    (MvPolynomial.C ((n.factorial : ℂ)⁻¹) : MvPolynomial (Fin k) ℂ) • (gMat N b ^ n)

private lemma lhsMat_map_eval {N k : ℕ} (b : Fin k → ℕ × ℕ) (t : Fin k → ℂ) :
    (lhsMat N b).map (MvPolynomial.eval t) = jetDysonSum N (HVal b t) 1 := by
  rw [lhsMat, jetDysonSum_def, Matrix.map_add _ (map_add (MvPolynomial.eval t)),
    Matrix.map_one (MvPolynomial.eval t) (map_zero _) (map_one _), matrix_map_sum]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [matrix_map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Matrix.map_smul' (MvPolynomial.eval t) _ _ (MvPolynomial.eval t).map_mul]
  exact congrArg₂ (· • ·) (by rw [map_mul, MvPolynomial.eval_C, eval_hProdPoly, mul_comm])
    (by ext; simp)

private lemma rhsMat_map_eval {N k : ℕ} (b : Fin k → ℕ × ℕ) (t : Fin k → ℂ) :
    (rhsMat N b).map (MvPolynomial.eval t) =
      NormedSpace.exp (adJet N (GPolySeries N (HVal b t))) := by
  let A := adJet N (GPolySeries N (HVal b t))
  have hg_eval : (gMat N b).map (MvPolynomial.eval t) = A := by
    dsimp only [A]; rw [gMat, adJet_GPolySeries_eq N (HVal b t)]; simp_rw [matrix_map_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
      fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Matrix.map_smul' (MvPolynomial.eval t) _ _ (MvPolynomial.eval t).map_mul]
    exact congrArg₂ (· • ·) (by simp only [map_mul, MvPolynomial.eval_C, eval_hProdPoly])
      (by ext; simp)
  have hpow : A ^ (N + 1) = 0 := pow_succ_eq_zero_of_isDegreeShifting
    (isDegreeShifting_adJet_of_order_three N fun α hα ↦ hasOrder_iff.mp
      (show HasOrder 3 (GPolySeries N (HVal b t)) from by
        rw [GPolySeries_def]; exact hasOrder_sum _ _ fun d hd ↦
          have := (Finset.mem_Icc.mp hd).1
          hasOrder_smul _ (hasOrder_mono (by lia) (hasOrder_pow (hasOrder_smul _
            (hasOrder_add hasOrder_H2 (hasOrder_mono (by lia) (hasOrder_HStar _)))) (d + 1))))
      α (by lia))
  rw [rhsMat, matrix_map_sum, show NormedSpace.exp A = ∑ n ∈ Finset.range (N + 1),
      ((n.factorial : ℂ)⁻¹) • A ^ n by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]; refine tsum_eq_sum fun n hn ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = N + 1 + m := ⟨n - (N + 1), by rw [Finset.mem_range] at hn; lia⟩
    rw [pow_add, hpow, zero_mul, smul_zero]]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [Matrix.map_smul' (MvPolynomial.eval t) _ _ (MvPolynomial.eval t).map_mul,
      MvPolynomial.eval_C, Matrix.map_pow _ (MvPolynomial.eval t), hg_eval]

private lemma coeff_muOne_lhsMat {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    {b : Fin k → ℕ × ℕ} (hb : IsHigherOrderTuple b)
    (hbN : ∀ j : Fin k, b j ∈ jetPerturbFinset N) (γIdx δIdx : JetIdx N) :
    ((lhsMat N b γIdx δIdx).coeff (muOne k)) =
      MvPowerSeries.coeff (toFinsupp γIdx.1) (psiHatMu b (mu δIdx.1)) := by
  rw [lhsMat]; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.map_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_sum]
  rw [show ((if γIdx = δIdx then (1 : MvPolynomial (Fin k) ℂ) else 0).coeff (muOne k)) = 0 by
    split_ifs <;> [simpa using coeff_muOne_C hk 1; simp [AddMonoidAlgebra.coeff_zero]], zero_add]
  have hinner (m : ℕ) (f : Fin m → Fin k) : (∑ β ∈ jetTupleFinset N m,
      ((MvPolynomial.C (phiIterAux m (fun j ↦ eigenvalue (β j)) 1) *
        if (fun i ↦ b (f i)) = β then ∏ i : Fin m, MvPolynomial.X (f i) else 0) *
          MvPolynomial.C (adJetMuProd N β γIdx δIdx)).coeff (muOne k)) =
      if Function.Bijective f then phiIterAux m (fun i ↦ eigenvalue (b (f i))) 1 *
        adJetMuProd N (fun i ↦ b (f i)) γIdx δIdx else 0 := by
    rw [Finset.sum_eq_single (fun i ↦ b (f i)) (fun _ _ hne ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, mul_zero, zero_mul,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
        (fun hm ↦ absurd (mem_jetTupleFinset_iff.mpr fun i ↦ hbN (f i)) hm),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_right_comm _ _ (MvPolynomial.C _),
      ← map_mul MvPolynomial.C, MvPolynomial.coeff_C_mul, coeff_muOne_prod_X,
      mul_ite, mul_one, mul_zero]
  simp_rw [hProdPoly_eq_sum, Finset.mul_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
  conv_lhs =>
    arg 2; ext m
    rw [Finset.sum_comm]; simp only [hinner]
  rw [Finset.sum_eq_single k (fun m _ hmk ↦ Finset.sum_eq_zero fun f _ ↦
      ite_eq_right_iff.mpr fun hbij ↦ absurd
        (by simpa using Fintype.card_congr (Equiv.ofBijective f hbij)) hmk)
      (fun hm ↦ absurd (Finset.mem_Icc.mpr ⟨hk, hkN⟩) hm)]
  rw [← Finset.sum_filter, psiHatMu_apply, map_sum]; symm
  refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin k)) _ ↦ (σ : Fin k → Fin k))
    (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
    (fun _ _ _ _ h ↦ Equiv.ext (congrFun h))
    (fun f hf ↦ ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩)
    fun σ _ ↦ by
      simp only [phiHatMu_apply, MvPowerSeries.coeff_smul, PhiFunc_def]
      rw [adJetMuProd_entry_eq_coeff fun i ↦ by have := isHigherOrderTuple_iff.mp hb (σ i); lia]

private noncomputable def gBlockMat (N : ℕ) {k : ℕ} (b : Fin k → ℕ × ℕ)
    (p : ℕ × ℕ × ℕ) (f' : Fin p.2.1 → Fin k) (f'' : Fin p.2.2 → Fin k) :
    Matrix (JetIdx N) (JetIdx N) (MvPolynomial (Fin k) ℂ) :=
  if (fun i ↦ b (f' i)) ∈ sigmaIndexSet p.1 p.2.1 then
    (MvPolynomial.C (gTermCoeff p.1 p.2.1 p.2.2) * (∏ i : Fin p.2.1, MvPolynomial.X (f' i)) *
      (∏ j : Fin p.2.2, MvPolynomial.X (f'' j))) •
      ((adJet N (mu (shiftMonomial p.1 p.2.2 (fun j ↦ b (f'' j))))).map MvPolynomial.C)
  else 0

private lemma gMat_eq_sum_paramSet {N k : ℕ} (b : Fin k → ℕ × ℕ)
    (hbN : ∀ j : Fin k, b j ∈ jetPerturbFinset N) :
    gMat N b = ∑ p ∈ paramSet N,
      ∑ fp : (Fin p.2.1 → Fin k) × (Fin p.2.2 → Fin k), gBlockMat N b p fp.1 fp.2 := by
  have hinner (d s r : ℕ) : (∑ β ∈ sigmaIndexSet d s, ∑ η ∈ jetTupleFinset N r,
        (MvPolynomial.C (gTermCoeff d s r) * hProdPoly b β * hProdPoly b η) •
          ((adJet N (mu (shiftMonomial d r η))).map MvPolynomial.C)) =
      ∑ fp : (Fin s → Fin k) × (Fin r → Fin k), gBlockMat N b (d, s, r) fp.1 fp.2 := by
    let M (η : Fin r → ℕ × ℕ) : Matrix (JetIdx N) (JetIdx N) (MvPolynomial (Fin k) ℂ) :=
      (adJet N (mu (shiftMonomial d r η))).map MvPolynomial.C
    have hβ : (∑ β ∈ sigmaIndexSet d s, hProdPoly b β) = ∑ f' : Fin s → Fin k,
        if (fun i ↦ b (f' i)) ∈ sigmaIndexSet d s then
          ∏ i : Fin s, MvPolynomial.X (f' i) else 0 := by
      simp_rw [hProdPoly_eq_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f' _ ↦ ?_
      split_ifs with hm
      · rw [Finset.sum_eq_single (fun i ↦ b (f' i)) (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦
            absurd h.symm hne) (fun h ↦ absurd hm h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · exact Finset.sum_eq_zero fun β hβ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ hβ) hm
    have hη : (∑ η ∈ jetTupleFinset N r, hProdPoly b η • M η) = ∑ f'' : Fin r → Fin k,
        (∏ j : Fin r, (MvPolynomial.X (f'' j) : MvPolynomial (Fin k) ℂ)) •
          M (fun j ↦ b (f'' j)) := by
      simp_rw [hProdPoly_eq_sum, Finset.sum_smul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f'' _ ↦ ?_
      rw [Finset.sum_eq_single (fun j ↦ b (f'' j))
        (fun _ _ hne ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, zero_smul])
        (fun h ↦ absurd (mem_jetTupleFinset_iff.mpr fun j ↦ hbN (f'' j)) h),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [show (∑ β ∈ sigmaIndexSet d s, ∑ η ∈ jetTupleFinset N r,
          (MvPolynomial.C (gTermCoeff d s r) * hProdPoly b β * hProdPoly b η) • M η) =
        (MvPolynomial.C (gTermCoeff d s r) * ∑ β ∈ sigmaIndexSet d s, hProdPoly b β) •
          ∑ η ∈ jetTupleFinset N r, hProdPoly b η • M η by
        simp_rw [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul],
      hβ, hη, Finset.mul_sum, Finset.sum_smul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f' _ ↦ ?_; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun f'' _ ↦ by
      dsimp only [gBlockMat, M]; split_ifs <;> simp [smul_smul, mul_assoc]
  rw [gMat]; simp_rw [hinner]; rw [paramSet, Finset.sum_filter, Finset.sum_product]
  simp_rw [Finset.sum_product]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_le := (Finset.mem_Icc.mp hd).2; symm
  have hs_sub : Finset.Icc 1 (2 * d) ⊆ Finset.Icc 1 (2 * N) := fun s hs ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, by have := (Finset.mem_Icc.mp hs).2; lia⟩
  rw [← Finset.sum_subset hs_sub fun s hs hnot ↦ Finset.sum_eq_zero fun _ _ ↦
    ite_eq_right_iff.mpr fun _ ↦ by
      have := (Finset.mem_Icc.mp hs).1; simp only [Finset.mem_Icc, not_and, not_le] at hnot; lia]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [← Finset.sum_subset (Finset.range_mono (show d + 2 ≤ N + 2 by lia))
    fun _ _ hnot' ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h.2 (by simp only [Finset.mem_range, not_lt] at hnot'; lia)]
  exact Finset.sum_congr rfl fun r hr ↦
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨(Finset.mem_Icc.mp hs).2, Finset.mem_range.mp hr⟩ h

private lemma gBlockMat_prod_coeff_muOne {N k n : ℕ} (b : Fin k → ℕ × ℕ) (p : Fin n → ℕ × ℕ × ℕ)
    (fp : ∀ u : Fin n, (Fin (p u).2.1 → Fin k) × (Fin (p u).2.2 → Fin k)) (γIdx δIdx : JetIdx N) :
    (((List.ofFn fun u ↦ gBlockMat N b (p u) (fp u).1 (fp u).2).prod γIdx δIdx).coeff
      (muOne k)) =
      if (∀ u : Fin n, (fun i ↦ b ((fp u).1 i)) ∈ sigmaIndexSet (p u).1 (p u).2.1) ∧
          Function.Bijective (fun q : (Σ u : Fin n, Fin (p u).2.1 ⊕ Fin (p u).2.2) ↦
            Sum.elim (fp q.1).1 (fp q.1).2 q.2) then
        (∏ u : Fin n, gTermCoeff (p u).1 (p u).2.1 (p u).2.2) *
          ((List.ofFn fun u ↦ adJet N (mu (shiftMonomial (p u).1 (p u).2.2
            (fun j ↦ b ((fp u).2 j))))).prod γIdx δIdx)
      else 0 := by
  by_cases hsig : ∀ u : Fin n, (fun i ↦ b ((fp u).1 i)) ∈ sigmaIndexSet (p u).1 (p u).2.1
  · let A (u : Fin n) := adJet N (mu (shiftMonomial (p u).1 (p u).2.2 (fun j ↦ b ((fp u).2 j))))
    let X (u : Fin n) : MvPolynomial (Fin k) ℂ :=
      ∏ x : Fin (p u).2.1 ⊕ Fin (p u).2.2, MvPolynomial.X (Sum.elim (fp u).1 (fp u).2 x)
    have hblock : (fun u : Fin n ↦ gBlockMat N b (p u) (fp u).1 (fp u).2) = fun u ↦
        (MvPolynomial.C (gTermCoeff (p u).1 (p u).2.1 (p u).2.2) * X u) •
          (A u).map MvPolynomial.C := funext fun u ↦ by
      dsimp only [gBlockMat, X, A]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hsig u) h, Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc]
    rw [hblock, list_prod_ofFn_smul, list_prod_ofFn_matrix_map MvPolynomial.C]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    rw [Finset.prod_mul_distrib, ← map_prod MvPolynomial.C, mul_right_comm _ _ (MvPolynomial.C _),
      ← map_mul MvPolynomial.C, MvPolynomial.coeff_C_mul, ← Fintype.prod_sigma (fun q :
        (Σ u : Fin n, Fin (p u).2.1 ⊕ Fin (p u).2.2) ↦
          (MvPolynomial.X (Sum.elim (fp q.1).1 (fp q.1).2 q.2) : MvPolynomial (Fin k) ℂ)),
      coeff_muOne_prod_X]
    by_cases hbij : Function.Bijective (fun q : (Σ u : Fin n, Fin (p u).2.1 ⊕ Fin (p u).2.2) ↦
        Sum.elim (fp q.1).1 (fp q.1).2 q.2) <;>
      [rw [ite_eq_left_iff.mpr fun h ↦ absurd hbij h, ite_eq_left_iff.mpr fun h ↦
          absurd ⟨hsig, hbij⟩ h, mul_one];
       rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbij, ite_eq_right_iff.mpr fun h ↦
          absurd h.2 hbij, mul_zero]]
  · push Not at hsig; obtain ⟨u₀, hu₀⟩ := hsig
    rw [list_prod_ofFn_eq_zero (fun u ↦ gBlockMat N b (p u) (fp u).1 (fp u).2) (i₀ := u₀) (by
        dsimp only [gBlockMat]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hu₀),
      Matrix.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd (h.1 u₀) hu₀]

private lemma orderedPrepartition_of_valid {N k n : ℕ} {b : Fin k → ℕ × ℕ}
    (hb : IsHigherOrderTuple b) {p : Fin n → ℕ × ℕ × ℕ}
    (hp : p ∈ Fintype.piFinset (fun _ : Fin n ↦ paramSet N))
    (fp : ∀ u : Fin n, (Fin (p u).2.1 → Fin k) × (Fin (p u).2.2 → Fin k))
    (hsig : ∀ u : Fin n, (fun i ↦ b ((fp u).1 i)) ∈ sigmaIndexSet (p u).1 (p u).2.1)
    (hbij : Function.Bijective (fun q : (Σ u : Fin n, Fin (p u).2.1 ⊕ Fin (p u).2.2) ↦
      Sum.elim (fp q.1).1 (fp q.1).2 q.2)) (γIdx δIdx : JetIdx N) :
    let Q : Fin n → Finset (Fin k) × Finset (Fin k) :=
      fun u ↦ (Finset.univ.image (fp u).1, Finset.univ.image (fp u).2)
    Q ∈ orderedPrepartitionSet k n ∧ IsCompatible b Q ∧
      (∀ u : Fin n, (Q u).2.card ≤ (shiftedSum b (Q u).1).1.toNat + 1) ∧
      p = (fun u ↦ ((shiftedSum b (Q u).1).1.toNat, (Q u).1.card, (Q u).2.card)) ∧
      (∏ u : Fin n, gTermCoeff (p u).1 (p u).2.1 (p u).2.2) *
          ((List.ofFn fun u ↦ adJet N (mu (shiftMonomial (p u).1 (p u).2.2
            (fun j ↦ b ((fp u).2 j))))).prod γIdx δIdx) =
        (∏ u : Fin n, ((Q u).1.card.factorial : ℂ)⁻¹ * ((Q u).2.card.factorial : ℂ)⁻¹) *
          MvPowerSeries.coeff (toFinsupp γIdx.1)
            ((List.ofFn fun u ↦ PBlock (Q u).1 (Q u).2 b).prod (mu δIdx.1)) := by
  intro Q; have hinj := hbij.injective; have hp_m := Fintype.mem_piFinset.mp hp
  have hinj1 (u) : Function.Injective (fp u).1 := fun _ _ h ↦ by
    simpa using hinj (a₁ := ⟨u, Sum.inl _⟩) (a₂ := ⟨u, Sum.inl _⟩) h
  have hinj2 (u) : Function.Injective (fp u).2 := fun _ _ h ↦ by
    simpa using hinj (a₁ := ⟨u, Sum.inr _⟩) (a₂ := ⟨u, Sum.inr _⟩) h
  have hcard1 (u) : (Q u).1.card = (p u).2.1 :=
    (Finset.card_image_of_injective _ (hinj1 u)).trans (Fintype.card_fin _)
  have hcard2 (u) : (Q u).2.card = (p u).2.2 :=
    (Finset.card_image_of_injective _ (hinj2 u)).trans (Fintype.card_fin _)
  have hQ_ne (u) : (Q u).1.Nonempty :=
    Finset.Nonempty.image ⟨⟨0, (mem_paramSet_iff.mp (hp_m u)).2.2.1⟩, Finset.mem_univ _⟩ _
  have hQ_disj (u) : Disjoint (Q u).1 (Q u).2 := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
    exact absurd (hinj (a₁ := ⟨u, Sum.inl i⟩) (a₂ := ⟨u, Sum.inr j⟩) hj.symm) (by simp)
  have hQ_diag (u) : shiftedSum b (Q u).1 = (((p u).1 : ℤ), ((p u).1 : ℤ)) := by
    have hsu := mem_sigmaIndexSet_iff.mp (hsig u); rw [shiftedSum_apply]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard1 u]
    rw [← Nat.cast_sum, ← Nat.cast_sum, Finset.sum_image (fun _ _ _ _ h ↦ hinj1 u h),
      Finset.sum_image (fun _ _ _ _ h ↦ hinj1 u h), hsu.2.1, hsu.2.2]
    exact Prod.ext (by push_cast; ring) (by push_cast; ring)
  have hQ_d (u) : (shiftedSum b (Q u).1).1.toNat = (p u).1 :=
    (congrArg (Int.toNat ∘ Prod.fst) (hQ_diag u)).trans (Int.toNat_natCast _)
  have hQ_r (u) : (Q u).2.card ≤ (shiftedSum b (Q u).1).1.toNat + 1 := by
    rw [hcard2 u, hQ_d u]; have := (mem_paramSet_iff.mp (hp_m u)).2.2.2.2; lia
  have hmem {u x} (h : x ∈ (Q u).1 ∪ (Q u).2) : ∃ s, Sum.elim (fp u).1 (fp u).2 s = x := by
    rcases Finset.mem_union.mp h with h | h <;> obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exacts [⟨Sum.inl i, rfl⟩, ⟨Sum.inr i, rfl⟩]
  refine ⟨mem_orderedPrepartitionSet_iff.mpr ⟨hQ_ne, hQ_disj,
      fun u₁ u₂ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨s₁, rfl⟩ := hmem h1; obtain ⟨s₂, hs₂⟩ := hmem h2
        exact hne (congrArg Sigma.fst (hinj (a₁ := ⟨u₁, s₁⟩) (a₂ := ⟨u₂, s₂⟩) hs₂.symm)),
      by rw [show (Finset.univ.biUnion fun u : Fin n ↦ (Q u).1 ∪ (Q u).2) = Finset.univ from
          Finset.eq_univ_iff_forall.mpr fun x ↦ by
            obtain ⟨⟨u, s⟩, hs⟩ := hbij.surjective x
            refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, ?_⟩
            rcases s with i | j <;>
              [exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hs⟩);
               exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hs⟩)],
        Finset.card_univ, Fintype.card_fin]⟩,
    isCompatible_iff.mpr fun u ↦ by rw [hQ_diag u, wedgeInt_apply]; ring, hQ_r,
    funext fun u ↦ Prod.ext (hQ_d u).symm (Prod.ext (hcard1 u).symm (hcard2 u).symm), ?_⟩
  have hu_deg (u) : 2 ≤ (shiftMonomial (p u).1 (p u).2.2 (fun j ↦ b ((fp u).2 j))).1 +
      (shiftMonomial (p u).1 (p u).2.2 (fun j ↦ b ((fp u).2 j))).2 := by
    have := (mem_paramSet_iff.mp (hp_m u)).1; have := (mem_paramSet_iff.mp (hp_m u)).2.2.2.2
    have hb_ge := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      isHigherOrderTuple_iff.mp hb ((fp u).2 j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_add_distrib] at hb_ge; dsimp only [shiftMonomial]; lia
  let α (u : Fin n) : ℂ := (-1 : ℂ) ^ ((Q u).1.card - 1) *
    (Nat.descFactorial ((p u).1 + (Q u).1.card) ((Q u).1.card + (Q u).2.card - 1) : ℂ) /
    (((2 * Real.pi : ℝ) : ℂ) ^ ((Q u).1.card + (Q u).2.card - 1))
  have hP (u) : PBlock (Q u).1 (Q u).2 b =
      α u • adHam (mu (shiftMonomial (p u).1 (p u).2.2 (fun j ↦ b ((fp u).2 j)))) := by
    rw [PBlock_eq_alpha_smul_adHam_mu (hQ_ne u) (hQ_disj u) (mem_paramSet_iff.mp (hp_m u)).1
      (hQ_diag u) (by rw [← hQ_d u]; exact hQ_r u)]
    congr 3; rw [hcard2 u, Finset.sum_image (fun _ _ _ _ h ↦ hinj2 u h),
      Finset.sum_image (fun _ _ _ _ h ↦ hinj2 u h)]; rfl
  have hg (u) : gTermCoeff (p u).1 (p u).2.1 (p u).2.2 =
      α u * (((Q u).1.card.factorial : ℂ)⁻¹ * ((Q u).2.card.factorial : ℂ)⁻¹) := by
    dsimp only [α]; rw [gTermCoeff_eq (mem_paramSet_iff.mp (hp_m u)).2.2.1
      (by have := (mem_paramSet_iff.mp (hp_m u)).2.2.2.2; lia), hcard1 u, hcard2 u]
  rw [list_prod_adJet_mu_eq, adJetMuProd_entry_eq_coeff hu_deg]
  simp_rw [hP, list_prod_ofFn_smul, LinearMap.smul_apply, MvPowerSeries.coeff_smul, hg,
    Finset.prod_mul_distrib]
  rw [show (List.ofFn fun u ↦ adHam (mu (shiftMonomial (p u).1 (p u).2.2
    (fun j ↦ b ((fp u).2 j))))).prod = adHamMuProd _ by rw [adHamMuProd_def, adHamProd_def]]; ring

private lemma valid_of_image_eq_orderedPrepartition {N k n : ℕ} {b : Fin k → ℕ × ℕ}
    (hb : IsHigherOrderTuple b) (hbSumN : (∑ j : Fin k, ((b j).1 + (b j).2)) ≤ N)
    {Q : Fin n → Finset (Fin k) × Finset (Fin k)}
    (hQo_mem : Q ∈ orderedPrepartitionSet k n) (hQcomp : IsCompatible b Q)
    (hQr : ∀ u : Fin n, (Q u).2.card ≤ (shiftedSum b (Q u).1).1.toNat + 1) :
    let p : Fin n → ℕ × ℕ × ℕ :=
      fun u ↦ ((shiftedSum b (Q u).1).1.toNat, (Q u).1.card, (Q u).2.card)
    p ∈ Fintype.piFinset (fun _ : Fin n ↦ paramSet N) ∧
      ∀ fp : (∀ u : Fin n, (Fin (p u).2.1 → Fin k) × (Fin (p u).2.2 → Fin k)),
        (∀ u : Fin n, Finset.univ.image (fp u).1 = (Q u).1 ∧
          Finset.univ.image (fp u).2 = (Q u).2) →
        (∀ u : Fin n, (fun i ↦ b ((fp u).1 i)) ∈ sigmaIndexSet (p u).1 (p u).2.1) ∧
          Function.Bijective (fun q : (Σ u : Fin n, Fin (p u).2.1 ⊕ Fin (p u).2.2) ↦
            Sum.elim (fp q.1).1 (fp q.1).2 q.2) := by
  intro p; have hQo := mem_orderedPrepartitionSet_iff.mp hQo_mem
  have hdiag (u) : shiftedSum b (Q u).1 = (((p u).1 : ℤ), ((p u).1 : ℤ)) ∧ 1 ≤ (p u).1 := by
    obtain ⟨d, ⟨hd1, hd⟩, _⟩ :=
      (existsUnique_shiftedSum_eq_diag hb (hQo.1 u)).mp (isCompatible_iff.mp hQcomp u)
    have hd_eq : (p u).1 = d := by have := congrArg Prod.fst hd; dsimp only [p]; lia
    exact ⟨hd_eq ▸ hd, hd_eq ▸ hd1⟩
  have hpf (u) : ((p u).1 : ℤ) + (Q u).1.card = ∑ x ∈ (Q u).1, ((b x).1 : ℤ) ∧
      ((p u).1 : ℤ) + (Q u).1.card = ∑ x ∈ (Q u).1, ((b x).2 : ℤ) := by
    have h1 := (hdiag u).1
    simp only [shiftedSum_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Prod.ext_iff] at h1; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  refine ⟨Fintype.mem_piFinset.mpr fun u ↦ mem_paramSet_iff.mpr (by
    have hsum_b : 2 * (p u).1 + 2 * (Q u).1.card = ∑ x ∈ (Q u).1, ((b x).1 + (b x).2) := by
      zify; rw [Finset.sum_add_distrib]; linarith [(hpf u).1, (hpf u).2]
    have hle_N := le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ (Q u).1)) hbSumN
    have h3 : 3 * (Q u).1.card ≤ ∑ x ∈ (Q u).1, ((b x).1 + (b x).2) := by
      simpa [mul_comm] using Finset.sum_le_sum fun x _ ↦ isHigherOrderTuple_iff.mp hb x
    have := (hdiag u).2; have := (hQo.1 u).card_pos; have := hQr u; dsimp only [p] at *; lia),
    fun fp himg ↦ ?_⟩
  have hinj1 (u) : Function.Injective (fp u).1 := fun _ _ h ↦ Finset.card_image_iff.mp
    (by rw [(himg u).1]; simp [p]) (Finset.mem_univ _) (Finset.mem_univ _) h
  have hinj2 (u) : Function.Injective (fp u).2 := fun _ _ h ↦ Finset.card_image_iff.mp
    (by rw [(himg u).2]; simp [p]) (Finset.mem_univ _) (Finset.mem_univ _) h
  refine ⟨fun u ↦ mem_sigmaIndexSet_iff.mpr ⟨fun i ↦ isHigherOrderTuple_iff.mp hb ((fp u).1 i),
      by rw [← Finset.sum_image (f := fun x ↦ (b x).1) fun _ _ _ _ h ↦ hinj1 u h, (himg u).1]
         exact_mod_cast (hpf u).1.symm,
      by rw [← Finset.sum_image (f := fun x ↦ (b x).2) fun _ _ _ _ h ↦ hinj1 u h, (himg u).1]
         exact_mod_cast (hpf u).2.symm⟩,
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
      simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]
      rw [← hQo.2.2.2, Finset.card_biUnion fun u₁ _ u₂ _ hne ↦ hQo.2.2.1 u₁ u₂ hne]
      exact Finset.sum_congr rfl fun u _ ↦ (Finset.card_union_of_disjoint (hQo.2.1 u)).symm⟩⟩
  rintro ⟨u₁, s₁⟩ ⟨u₂, s₂⟩ heq; dsimp only at heq
  have hmem1 {u i} := (himg u).1 ▸ Finset.mem_image_of_mem (fp u).1 (Finset.mem_univ i)
  have hmem2 {u j} := (himg u).2 ▸ Finset.mem_image_of_mem (fp u).2 (Finset.mem_univ j)
  have hmem {u} (s : Fin (p u).2.1 ⊕ Fin (p u).2.2) :
      Sum.elim (fp u).1 (fp u).2 s ∈ (Q u).1 ∪ (Q u).2 := by
    rcases s with i | j <;>
      [exact Finset.mem_union_left _ hmem1; exact Finset.mem_union_right _ hmem2]
  have hu : u₁ = u₂ := by_contra fun hne ↦
    Finset.disjoint_left.mp (hQo.2.2.1 u₁ u₂ hne) (hmem s₁) (heq ▸ hmem s₂)
  subst hu; rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂ <;> dsimp only [Sum.elim] at heq
  exacts [congrArg (Sigma.mk u₁) (congrArg Sum.inl (hinj1 u₁ heq)),
    absurd (heq ▸ hmem2) (Finset.disjoint_left.mp (hQo.2.1 u₁) hmem1),
    absurd (heq.symm ▸ hmem2) (Finset.disjoint_left.mp (hQo.2.1 u₁) hmem1),
    congrArg (Sigma.mk u₁) (congrArg Sum.inr (hinj2 u₁ heq))]

/-- Constructive decidability of prepartition compatibility `IsCompatible b T`. -/
instance instDecidableIsCompatible {k n : ℕ} (b : Fin k → ℕ × ℕ)
    (T : Fin n → Finset (Fin k) × Finset (Fin k)) : Decidable (IsCompatible b T) :=
  decidable_of_iff (∀ s : Fin n, wedgeInt (1, 1) (shiftedSum b (T s).1) = 0)
    isCompatible_iff.symm

private lemma sum_orderedPrepartition_eq {k n : ℕ} (b : Fin k → ℕ × ℕ) (γIdx δIdx : ℕ × ℕ) :
    ((n.factorial : ℂ)⁻¹) *
        ∑ Q ∈ (orderedPrepartitionSet k n).filter (fun Q ↦ IsCompatible b Q),
          MvPowerSeries.coeff (toFinsupp γIdx)
            ((List.ofFn fun u : Fin n ↦ PBlock (Q u).1 (Q u).2 b).prod (mu δIdx)) =
      ∑ T ∈ (prepartitionSet k n k).filter (fun T ↦ IsCompatible b T),
        MvPowerSeries.coeff (toFinsupp γIdx) (PTuple T b (mu δIdx)) := by
  classical
  simp_rw [PTuple_def, symmOp_apply, MvPowerSeries.coeff_smul, map_sum]
  rw [← Finset.mul_sum]; congr 1; rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ u ↦ p.1 (p.2 u))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun Q hQ ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_product, Finset.mem_filter] at hp
    have hT := mem_prepartitionSet_iff.mp hp.1.1
    refine Finset.mem_filter.mpr ⟨mem_orderedPrepartitionSet_iff.mpr ⟨fun _ ↦ hT.1 _,
      fun _ ↦ hT.2.1 _, fun _ _ hne ↦ hT.2.2.1 _ _ (p.2.injective.ne hne), by
        rw [show (Finset.univ.biUnion fun u : Fin n ↦ (p.1 (p.2 u)).1 ∪ (p.1 (p.2 u)).2) =
            Finset.univ.biUnion fun s : Fin n ↦ (p.1 s).1 ∪ (p.1 s).2 by
          ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun ⟨u, h⟩ ↦ ⟨p.2 u, h⟩, fun ⟨s, h⟩ ↦ ⟨p.2.symm s, by simpa using h⟩⟩,
          hT.2.2.2.1]⟩, isCompatible_iff.mpr fun _ ↦ (isCompatible_iff.mp hp.1.2) _⟩
  · rw [Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
    have him : Finset.univ.image p₁.1 = Finset.univ.image p₂.1 := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨s, hs⟩ ↦ ⟨p₂.2 (p₁.2.symm s),
          by simpa [hs] using (congrFun heq (p₁.2.symm s)).symm⟩,
        fun ⟨s, hs⟩ ↦ ⟨p₁.2 (p₂.2.symm s), by simpa [hs] using congrFun heq (p₂.2.symm s)⟩⟩
    have hT12 : p₁.1 = p₂.1 := by simpa using congrArg Subtype.val (congrArg
      (prepartitionEquivUnordered k n k).symm (Subtype.ext him :
        prepartitionEquivUnordered k n k ⟨p₁.1, hp₁.1.1⟩ =
        prepartitionEquivUnordered k n k ⟨p₂.1, hp₂.1.1⟩))
    have hinj : Function.Injective p₁.1 := fun s₁ s₂ h ↦ by_contra fun hne ↦ by
      obtain ⟨a, ha⟩ := (mem_prepartitionSet_iff.mp hp₁.1.1).1 s₂
      exact Finset.disjoint_left.mp ((mem_prepartitionSet_iff.mp hp₁.1.1).2.2.1 s₁ s₂ hne)
        (Finset.mem_union_left _ (h ▸ ha)) (Finset.mem_union_left _ ha)
    exact Prod.ext hT12
      (Equiv.ext fun u ↦ hinj (by have := congrFun heq u; rwa [← hT12] at this))
  · obtain ⟨hQo, hQcomp⟩ := Finset.mem_filter.mp hQ; rw [mem_orderedPrepartitionSet_iff] at hQo
    have hinjQ : Function.Injective Q := fun u₁ u₂ h ↦ by_contra fun hne ↦ by
      obtain ⟨a, ha⟩ := hQo.1 u₂; exact Finset.disjoint_left.mp (hQo.2.2.1 u₁ u₂ hne)
        (Finset.mem_union_left _ (h ▸ ha)) (Finset.mem_union_left _ ha)
    let P := Finset.univ.image Q
    have hP : P ∈ unorderedPrepartitionSet k n k := mem_unorderedPrepartitionSet_iff.mpr
      ⟨by rw [Finset.card_image_of_injective _ hinjQ, Finset.card_univ, Fintype.card_fin],
        fun _ hp ↦ (Finset.mem_image.mp hp).elim fun _ ⟨_, he⟩ ↦ he ▸ hQo.1 _,
        fun _ hp ↦ (Finset.mem_image.mp hp).elim fun _ ⟨_, he⟩ ↦ he ▸ hQo.2.1 _,
        fun _ hp₁ _ hp₂ hne ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₂
          exact hQo.2.2.1 _ _ fun h ↦ hne (h ▸ rfl),
        by rw [show (P.biUnion fun p ↦ p.1 ∪ p.2) = Finset.univ.biUnion fun u ↦
          (Q u).1 ∪ (Q u).2 by ext x; simp [P]]; exact hQo.2.2.2⟩
    let T := ((prepartitionEquivUnordered k n k).symm ⟨P, hP⟩).1
    have him : Finset.univ.image T = P :=
      congrArg Subtype.val ((prepartitionEquivUnordered k n k).apply_symm_apply ⟨P, hP⟩)
    have hex (u : Fin n) : ∃ s : Fin n, T s = Q u := by
      have hQu : Q u ∈ P := Finset.mem_image_of_mem Q (Finset.mem_univ u)
      rw [← him] at hQu; obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hQu; exact ⟨s, hs⟩
    have hTc : IsCompatible b T := isCompatible_iff.mpr fun s ↦ by
      obtain ⟨u, _, hu⟩ :=
        Finset.mem_image.mp (him ▸ Finset.mem_image_of_mem T (Finset.mem_univ s))
      rw [← hu]; exact (isCompatible_iff.mp hQcomp) u
    exact ⟨(T, Equiv.ofBijective (fun u ↦ Classical.choose (hex u))
        (Finite.injective_iff_bijective.mp fun u₁ u₂ h ↦ hinjQ (by
          rw [← Classical.choose_spec (hex u₁), ← Classical.choose_spec (hex u₂), h]))),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨((prepartitionEquivUnordered k n k).symm ⟨P, hP⟩).2, hTc⟩, Finset.mem_univ _⟩,
      funext fun u ↦ Classical.choose_spec (hex u)⟩

private lemma coeff_muOne_rhsMat {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    {b : Fin k → ℕ × ℕ} (hb : IsHigherOrderTuple b)
    (hbN : ∀ j : Fin k, b j ∈ jetPerturbFinset N)
    (hbSumN : (∑ j : Fin k, ((b j).1 + (b j).2)) ≤ N) (γIdx δIdx : JetIdx N) :
    ((rhsMat N b γIdx δIdx).coeff (muOne k)) =
      ∑ n ∈ Finset.Icc 1 k,
        ∑ T ∈ (prepartitionSet k n k).filter (fun T ↦ IsCompatible b T),
          MvPowerSeries.coeff (toFinsupp γIdx.1) (PTuple T b (mu δIdx.1)) := by
  classical
  rw [rhsMat]; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by
      ext n; simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_Icc]; lia,
    Finset.sum_insert (by simp), show ((0 : ℕ).factorial : ℂ)⁻¹ *
      ((gMat N b ^ 0) γIdx δIdx).coeff (muOne k) = 0 by
      rw [pow_zero, Matrix.one_apply]; split_ifs <;>
        [exact mul_eq_zero_of_right _ (by simpa using coeff_muOne_C hk 1);
         simp [AddMonoidAlgebra.coeff_zero]], zero_add]
  have hg_eq := gMat_eq_sum_paramSet b hbN; symm
  rw [← Finset.sum_subset (fun _ hn ↦ Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hn).1, le_trans (Finset.mem_Icc.mp hn).2 hkN⟩)]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hg_eq, sum_pow_eq_sum_list_prod]; simp_rw [list_prod_ofFn_sum, Matrix.sum_apply,
      MvPolynomial.coeff_sum, gBlockMat_prod_coeff_muOne]
    let validQSet := (orderedPrepartitionSet k n).filter fun Q ↦
      IsCompatible b Q ∧ ∀ u : Fin n, (Q u).2.card ≤ (shiftedSum b (Q u).1).1.toNat + 1
    let pOfQ (Q : Fin n → Finset (Fin k) × Finset (Fin k)) (u : Fin n) : ℕ × ℕ × ℕ :=
      ((shiftedSum b (Q u).1).1.toNat, (Q u).1.card, (Q u).2.card)
    let qTerm (Q : Fin n → Finset (Fin k) × Finset (Fin k)) : ℂ :=
      (∏ u : Fin n, ((Q u).1.card.factorial : ℂ)⁻¹ * ((Q u).2.card.factorial : ℂ)⁻¹) *
        MvPowerSeries.coeff (toFinsupp γIdx.1)
          ((List.ofFn fun u : Fin n ↦ PBlock (Q u).1 (Q u).2 b).prod (mu δIdx.1))
    rw [← sum_orderedPrepartition_eq]; congr 1; symm
    calc
      _ = ∑ Q ∈ validQSet, ∑ p ∈ Fintype.piFinset (fun _ : Fin n ↦ paramSet N),
            ∑ fp : (∀ u : Fin n, (Fin (p u).2.1 → Fin k) × (Fin (p u).2.2 → Fin k)),
              if p = pOfQ Q ∧ (∀ u : Fin n, Finset.univ.image (fp u).1 = (Q u).1 ∧
                  Finset.univ.image (fp u).2 = (Q u).2) then qTerm Q else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun fp _ ↦ ?_; split_ifs with h
          · obtain ⟨hQo, hQc, hQr, hp_eq, hval⟩ :=
              orderedPrepartition_of_valid hb hp fp h.1 h.2 γIdx δIdx
            rw [Finset.sum_eq_single _ (fun _ _ hne ↦ ite_eq_right_iff.mpr fun hc ↦ absurd
                (funext fun u ↦ Prod.ext (hc.2 u).1.symm (hc.2 u).2.symm) hne)
              (fun hm ↦ absurd (Finset.mem_filter.mpr ⟨hQo, hQc, hQr⟩) hm),
              ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hp_eq, fun _ ↦ ⟨rfl, rfl⟩⟩ hc]; exact hval
          · exact (Finset.sum_eq_zero fun Q hQ ↦ ite_eq_right_iff.mpr fun ⟨hp_eq, himg⟩ ↦ by
              have hQf := Finset.mem_filter.mp hQ
              have hval :=
                (valid_of_image_eq_orderedPrepartition hb hbSumN hQf.1 hQf.2.1 hQf.2.2).2
              exact False.elim (h (by subst hp_eq; exact hval fp himg))).symm
      _ = ∑ Q ∈ validQSet, MvPowerSeries.coeff (toFinsupp γIdx.1)
            ((List.ofFn fun u : Fin n ↦ PBlock (Q u).1 (Q u).2 b).prod (mu δIdx.1)) := by
          refine Finset.sum_congr rfl fun Q hQ ↦ ?_; have hQf := Finset.mem_filter.mp hQ
          rw [Finset.sum_eq_single (pOfQ Q) (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦
              ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 hne) (fun hm ↦ absurd
              (valid_of_image_eq_orderedPrepartition hb hbSumN hQf.1 hQf.2.1 hQf.2.2).1 hm)]
          simp_rw [true_and]
          let S_fp := Fintype.piFinset fun u : Fin n ↦
            (Finset.univ.filter fun f : Fin (pOfQ Q u).2.1 → Fin k ↦ Finset.univ.image f =
              (Q u).1) ×ˢ (Finset.univ.filter fun g : Fin (pOfQ Q u).2.2 → Fin k ↦
              Finset.univ.image g = (Q u).2)
          have hS : (S_fp.card : ℂ) = ∏ u : Fin n,
              ((Q u).1.card.factorial : ℂ) * ((Q u).2.card.factorial : ℂ) := by
            dsimp only [S_fp, pOfQ]; rw [Fintype.card_piFinset, Nat.cast_prod]
            exact Finset.prod_congr rfl fun u _ ↦ by rw [Finset.card_product, Nat.cast_mul,
              card_filter_image_eq_factorial, card_filter_image_eq_factorial]
          rw [← Finset.sum_filter, show Finset.univ.filter (fun fp : (∀ u,
              (Fin (pOfQ Q u).2.1 → Fin k) × (Fin (pOfQ Q u).2.2 → Fin k)) ↦ ∀ u,
              Finset.univ.image (fp u).1 = (Q u).1 ∧ Finset.univ.image (fp u).2 = (Q u).2) =
              S_fp by ext fp; simp [S_fp], Finset.sum_const, nsmul_eq_mul, hS]
          dsimp only [qTerm]; rw [← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one
            (fun u _ ↦ by field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (Q u).1.card),
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (Q u).2.card)]), one_mul]
      _ = ∑ Q ∈ (orderedPrepartitionSet k n).filter (fun Q ↦ IsCompatible b Q),
            MvPowerSeries.coeff (toFinsupp γIdx.1)
              ((List.ofFn fun u : Fin n ↦ PBlock (Q u).1 (Q u).2 b).prod (mu δIdx.1)) := by
          refine Finset.sum_subset (fun Q hQ ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hQ).1, (Finset.mem_filter.mp hQ).2.1⟩) fun Q hQ hnot ↦ ?_
          simp only [validQSet, Finset.mem_filter, not_and, not_forall, not_le] at hnot
          obtain ⟨u₀, hu₀⟩ := hnot (Finset.mem_filter.mp hQ).1 (Finset.mem_filter.mp hQ).2
          rw [list_prod_ofFn_eq_zero _ (i₀ := u₀) (PBlock_eq_zero_of_lt hu₀),
            LinearMap.zero_apply, map_zero]
  · intro n hn hnot
    have : k < n := by simp only [Finset.mem_Icc, not_and, not_le] at hn hnot; exact hnot hn.1
    rw [hg_eq, sum_pow_eq_sum_list_prod]; simp_rw [list_prod_ofFn_sum, Matrix.sum_apply,
      MvPolynomial.coeff_sum, gBlockMat_prod_coeff_muOne]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun fp _ ↦
      ite_eq_right_iff.mpr fun ⟨_, hbij⟩ ↦ False.elim ?_)
    have hcard := Fintype.card_congr (Equiv.ofBijective _ hbij)
    simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin] at hcard
    have : n ≤ ∑ u : Fin n, ((p u).2.1 + (p u).2.2) := by
      simpa using Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
        show 1 ≤ (p u).2.1 + (p u).2.2 by
          have := (mem_paramSet_iff.mp ((Fintype.mem_piFinset.mp hp) u)).2.2.1; lia
    lia

/-- **Proposition 2.4 (`prop:Psi(mu)`).** Prepartition expansion of the symmetrized Lie operator
`ψ̂_k(μ_b) = ∑_{n=1}^k ∑_{T ∈ Par_n^{k,k}, b ⊢ T} P_{T, b}`. -/
theorem psiHatMu_eq_sum_prepartition {k : ℕ} (hk : 1 ≤ k) {b : Fin k → ℕ × ℕ}
    (hb : IsHigherOrderTuple b) :
    psiHatMu b =
      ∑ n ∈ Finset.Icc 1 k,
        ∑ T ∈ (prepartitionSet k n k).filter (fun T ↦ IsCompatible b T), PTuple T b := by
  refine eq_of_coeff_mu_eq (k := k) _ _ (fun _ _ hφ ↦ hasOrder_psiHatMu b hφ) (fun _ _ hφ ↦ by
      simp only [LinearMap.sum_apply]
      exact hasOrder_sum _ _ fun n hn ↦ hasOrder_sum _ _ fun T _ ↦
        hasOrder_PTuple T b (hasOrder_mono (by have := (Finset.mem_Icc.mp hn).2; lia) hφ)) ?_
  intro γ δ
  let N : ℕ := k + (∑ j : Fin k, ((b j).1 + (b j).2)) + γ.1 + γ.2 + δ.1 + δ.2 + 2
  have hbN : ∀ j : Fin k, b j ∈ jetPerturbFinset N := fun j ↦ mem_jetPerturbFinset_iff.mpr
    ⟨by have := Finset.single_le_sum (f := fun i ↦ (b i).1 + (b i).2) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j); lia, isHigherOrderTuple_iff.mp hb j⟩
  let γIdx : JetIdx N := ⟨γ, mem_jetFinset_iff.mpr (by lia)⟩
  let δIdx : JetIdx N := ⟨δ, mem_jetFinset_iff.mpr (by lia)⟩
  have hpoly : lhsMat N b γIdx δIdx = rhsMat N b γIdx δIdx := MvPolynomial.funext fun t ↦ by
    have hL := congrFun (congrFun (lhsMat_map_eval b t) γIdx) δIdx
    have hR := congrFun (congrFun (rhsMat_map_eval b t) γIdx) δIdx
    rw [Matrix.map_apply] at hL hR; rw [hL, hR, jetDysonSum_one_eq_exp_G]
  have hcoeff := congrArg (fun p : MvPolynomial (Fin k) ℂ ↦ p.coeff (muOne k)) hpoly
  rw [coeff_muOne_lhsMat hk (by lia) hb hbN γIdx δIdx,
    coeff_muOne_rhsMat hk (by lia) hb hbN (by lia) γIdx δIdx] at hcoeff
  simpa only [LinearMap.sum_apply, map_sum] using hcoeff

end Papers.arxiv_2112_15063

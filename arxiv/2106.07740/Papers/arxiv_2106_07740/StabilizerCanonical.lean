module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammam Qassim, Hakop Pashayan, David
   Gosset, "Improved upper bounds on the stabilizer rank of magic states", arXiv:2106.07740,
   https://arxiv.org/abs/2106.07740, DOI: https://doi.org/10.22331/q-2021-12-20-606. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07740.StabilizerStates

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Two-Stabilizer Form (`lem:gen`) and General Stabilizer Contractions

This module establishes:

* Affine-support and quadratic-phase structure of stabilizer states, transitivity of the Clifford
  group on stabilizer states (`exists_clifford_to_ketZero`), and **Appendix Lemma 1** (`lem:gen`,
  `main.tex:332-340`, `lemma_two_stabilizer_canonical_form`).
* Closure of stabilizer states under general multi-qubit partial contractions (`contractLeft`).
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding Matrix Submodule
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2106_07740

private lemma zmod2_cases_c (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod4_cases_c (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
private lemma zmod2_add_self_c (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma fun_zmod2_add_self_c {α : Type*} (x : α → ZMod 2) : x + x = 0 :=
  funext fun q ↦ zmod2_add_self_c (x q)

private lemma neg_one_pow_zmod2_add_c (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_cases_c a with rfl | rfl <;> rcases zmod2_cases_c b with rfl | rfl <;>
    simp [zmod2_add_self_c, ZMod.val_one]

private lemma prod_neg_one_pow_val_c {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (∏ a ∈ s, (-1 : ℂ) ^ (f a).val) = (-1 : ℂ) ^ (∑ a ∈ s, f a).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, neg_one_pow_zmod2_add_c, ih]

private lemma I_pow_mod_four_c (n : ℕ) : (Complex.I : ℂ) ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma I_pow_zmod4_add_c (a b : ZMod 4) :
    (Complex.I : ℂ) ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [← pow_add, I_pow_mod_four_c (a + b).val, I_pow_mod_four_c (a.val + b.val)]
  congr 1; revert a b; decide

private lemma I_pow_two_mul_zmod2_c (a : ZMod 2) :
    (Complex.I : ℂ) ^ (2 * (a.val : ZMod 4)).val = (-1 : ℂ) ^ a.val := by
  rcases zmod2_cases_c a with rfl | rfl
  · simp
  · have h2 : (2 * ((1 : ZMod 2).val : ZMod 4)).val = 2 := by decide
    rw [h2, ZMod.val_one, pow_one, Complex.I_sq]

/-! ### 1. Canonical form of stabilizer states and Appendix Lemma 1 (`lem:gen`) -/

section CanonicalForm

/-- Helper: build `T ∈ GL_n(ZMod 2)` aligning the affine subspace `s₀ + V` with
`{u | (∀ i < a, u i = 1) ∧ (∀ a ≤ i < a + b, u i = 0)}`. -/
private lemma exists_linearEquiv_affine_support {n : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (s₀ : Fin n → ZMod 2) :
    ∃ (a b : ℕ) (T : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)),
      (a = 0 ∨ a = 1) ∧ a + b ≤ n ∧ n - a - b = Module.finrank (ZMod 2) V ∧
      (∀ u : Fin n → ZMod 2, (T u + s₀ ∈ V) ↔
        (∀ i : Fin n, i.val < a → u i = 1) ∧
        (∀ i : Fin n, a ≤ i.val → i.val < a + b → u i = 0)) ∧
      (∀ j : Fin n, a + b ≤ j.val → T (Pi.single j 1) ∈ V) := by
  classical
  let k : ℕ := Module.finrank (ZMod 2) V
  have hk_le : k ≤ n := by
    have := Submodule.finrank_le V; rw [Module.finrank_pi, Fintype.card_fin] at this; exact this
  by_cases hs0V : s₀ ∈ V
  · obtain ⟨U, hUV⟩ := Submodule.exists_isCompl V
    have hfrU : Module.finrank (ZMod 2) U = n - k := by
      have h := Submodule.finrank_add_eq_of_isCompl hUV
      rw [Module.finrank_pi, Fintype.card_fin] at h; omega
    let bU := Module.finBasisOfFinrankEq (ZMod 2) U hfrU
    let bV := Module.finBasis (ZMod 2) V
    let fLin : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun u :=
          (∑ j : Fin (n - k), u ⟨j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) +
          (∑ j : Fin k, u ⟨(n - k) + j.val, by omega⟩ • (bV j : Fin n → ZMod 2))
        map_add' u v := by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
        map_smul' c u := by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add,
            Finset.smul_sum] }
    have hf_inj : Function.Injective fLin := by
      rw [injective_iff_map_eq_zero]; intro u hu
      have hUpart : (∑ j : Fin (n - k), u ⟨j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) ∈ U :=
        Submodule.sum_mem _ fun j _ ↦ U.smul_mem _ (bU j).2
      have hVpart : (∑ j : Fin k, u ⟨(n - k) + j.val, by omega⟩ • (bV j : Fin n → ZMod 2)) ∈ V :=
        Submodule.sum_mem _ fun j _ ↦ V.smul_mem _ (bV j).2
      have heq_neg : (∑ j : Fin (n - k), u ⟨j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) =
          (∑ j : Fin k, u ⟨(n - k) + j.val, by omega⟩ • (bV j : Fin n → ZMod 2)) := by
        have h := congrArg
          (· + ∑ j : Fin k, u ⟨(n - k) + j.val, by omega⟩ • (bV j : Fin n → ZMod 2)) hu
        simpa [fLin, add_assoc, fun_zmod2_add_self_c] using h
      have hU0 : (∑ j : Fin (n - k), u ⟨j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) = 0 := by
        have hmem : (∑ j : Fin (n - k), u ⟨j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) ∈ U ⊓ V :=
          ⟨hUpart, heq_neg ▸ hVpart⟩
        rw [hUV.disjoint.symm.eq_bot] at hmem; exact hmem
      have hV0 : (∑ j : Fin k, u ⟨(n - k) + j.val, by omega⟩ • (bV j : Fin n → ZMod 2)) = 0 :=
        heq_neg.symm.trans hU0
      have huU : ∀ j : Fin (n - k), u ⟨j.val, by omega⟩ = 0 := fun j ↦
        Fintype.linearIndependent_iff.mp bU.linearIndependent _
          (Subtype.ext (by simpa [Submodule.coe_sum] using hU0)) j
      have huV : ∀ j : Fin k, u ⟨(n - k) + j.val, by omega⟩ = 0 := fun j ↦
        Fintype.linearIndependent_iff.mp bV.linearIndependent _
          (Subtype.ext (by simpa [Submodule.coe_sum] using hV0)) j
      ext i
      by_cases hi : i.val < n - k
      · exact huU ⟨i.val, hi⟩
      · have heq : i = ⟨(n - k) + (i.val - (n - k)), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact huV ⟨i.val - (n - k), by omega⟩
    let T := LinearEquiv.ofBijective fLin (Finite.injective_iff_bijective.mp hf_inj)
    have hTapply : ∀ x, T x = fLin x := fun _ ↦ rfl
    refine ⟨0, n - k, T, .inl rfl, by omega, by omega, ?_, ?_⟩
    · intro u
      have hmem_iff : T u + s₀ ∈ V ↔ T u ∈ V :=
        ⟨fun h ↦ by simpa [add_assoc, fun_zmod2_add_self_c] using V.add_mem h hs0V,
          fun h ↦ V.add_mem h hs0V⟩
      rw [hmem_iff]
      have hVpart : (∑ j : Fin k, u ⟨(n - k) + j.val, by omega⟩ • (bV j : Fin n → ZMod 2)) ∈ V :=
        Submodule.sum_mem _ fun j _ ↦ V.smul_mem _ (bV j).2
      have hUpart : (∑ j : Fin (n - k), u ⟨j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) ∈ U :=
        Submodule.sum_mem _ fun j _ ↦ U.smul_mem _ (bU j).2
      have hiff1 : T u ∈ V ↔
          (∑ j : Fin (n - k), u ⟨j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) = 0 := by
        rw [hTapply]
        dsimp only [fLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Submodule.add_mem_iff_left V hVpart]
        refine ⟨fun h ↦ ?_, fun h ↦ h ▸ V.zero_mem⟩
        have hmem : (∑ j : Fin (n - k), u ⟨j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) ∈ U ⊓ V :=
          ⟨hUpart, h⟩
        rw [hUV.disjoint.symm.eq_bot] at hmem; exact hmem
      rw [hiff1]
      simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, zero_le, zero_add,
        forall_true_left, true_and]
      constructor
      · intro h0 i hi
        exact Fintype.linearIndependent_iff.mp bU.linearIndependent _
          (Subtype.ext (by simpa [Submodule.coe_sum] using h0)) ⟨i.val, hi⟩
      · intro hall
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hall ⟨j.val, by omega⟩ j.isLt, zero_smul]
    · intro j hj
      rw [hTapply]
      dsimp only [fLin, LinearMap.coe_mk, AddHom.coe_mk]
      have h0 : (∑ l : Fin (n - k), (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) ⟨l.val, by omega⟩ •
          (bU l : Fin n → ZMod 2)) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          have hne : (⟨l.val, by omega⟩ : Fin n) ≠ j := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [Pi.single_eq_of_ne hne, zero_smul]
      rw [h0, zero_add]
      exact Submodule.sum_mem _ fun l _ ↦ V.smul_mem _ (bV l).2
  · let V' : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) {s₀} ⊔ V
    have hdisj_s0 : Disjoint (Submodule.span (ZMod 2) {s₀}) V := by
      rw [Submodule.disjoint_def]; intro x hx1 hx2
      rcases Submodule.mem_span_singleton.mp hx1 with ⟨c, rfl⟩
      rcases zmod2_cases_c c with rfl | rfl
      · simp
      · exact (hs0V (by simpa using hx2)).elim
    have hs0_ne : s₀ ≠ 0 := fun h ↦ hs0V (h ▸ V.zero_mem)
    have hfrV' : Module.finrank (ZMod 2) V' = k + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span (ZMod 2) {s₀}) V
      rw [hdisj_s0.eq_bot, finrank_bot, add_zero, finrank_span_singleton hs0_ne] at h
      change Module.finrank (ZMod 2) V' = 1 + k at h; omega
    have hk_lt : k < n := by
      have := Submodule.finrank_le V'
      rw [Module.finrank_pi, Fintype.card_fin, hfrV'] at this; omega
    obtain ⟨U, hUV'⟩ := Submodule.exists_isCompl V'
    have hfrU : Module.finrank (ZMod 2) U = n - 1 - k := by
      have h := Submodule.finrank_add_eq_of_isCompl hUV'
      rw [Module.finrank_pi, Fintype.card_fin, hfrV'] at h; omega
    let b : ℕ := n - 1 - k
    let bU := Module.finBasisOfFinrankEq (ZMod 2) U hfrU
    let bV := Module.finBasis (ZMod 2) V
    let fLin : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun u :=
          u ⟨0, by omega⟩ • s₀ +
          (∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) +
          (∑ j : Fin k, u ⟨1 + b + j.val, by omega⟩ • (bV j : Fin n → ZMod 2))
        map_add' u v := by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
        map_smul' c u := by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add,
            Finset.smul_sum] }
    have hf_inj : Function.Injective fLin := by
      rw [injective_iff_map_eq_zero]; intro u hu
      have hUpart : (∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) ∈ U :=
        Submodule.sum_mem _ fun j _ ↦ U.smul_mem _ (bU j).2
      have hVpart : (∑ j : Fin k, u ⟨1 + b + j.val, by omega⟩ • (bV j : Fin n → ZMod 2)) ∈ V :=
        Submodule.sum_mem _ fun j _ ↦ V.smul_mem _ (bV j).2
      have hs0part : u ⟨0, by omega⟩ • s₀ ∈ Submodule.span (ZMod 2) {s₀} :=
        Submodule.mem_span_singleton.mpr ⟨u ⟨0, by omega⟩, rfl⟩
      have hV'part : u ⟨0, by omega⟩ • s₀ +
          (∑ j : Fin k, u ⟨1 + b + j.val, by omega⟩ • (bV j : Fin n → ZMod 2)) ∈ V' :=
        Submodule.add_mem_sup hs0part hVpart
      have hUeq : (∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) =
          u ⟨0, by omega⟩ • s₀ +
            (∑ j : Fin k, u ⟨1 + b + j.val, by omega⟩ • (bV j : Fin n → ZMod 2)) := by
        have h := congrArg
          (· + (∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2))) hu
        have hrearr : fLin u +
            (∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) =
            u ⟨0, by omega⟩ • s₀ +
              (∑ j : Fin k, u ⟨1 + b + j.val, by omega⟩ • (bV j : Fin n → ZMod 2)) := by
          dsimp only [fLin, LinearMap.coe_mk, AddHom.coe_mk]
          have : u ⟨0, by omega⟩ • s₀ +
              (∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) +
              (∑ j : Fin k, u ⟨1 + b + j.val, by omega⟩ • (bV j : Fin n → ZMod 2)) +
              (∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) =
            (u ⟨0, by omega⟩ • s₀ +
              ∑ j : Fin k, u ⟨1 + b + j.val, by omega⟩ • (bV j : Fin n → ZMod 2)) +
            ((∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) +
              (∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2))) := by abel
          rw [this, fun_zmod2_add_self_c, add_zero]
        rw [hrearr, zero_add] at h; exact h.symm
      have hU0 : (∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) = 0 := by
        have hmem : (∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) ∈ U ⊓ V' :=
          ⟨hUpart, hUeq ▸ hV'part⟩
        rw [hUV'.disjoint.symm.eq_bot] at hmem; exact hmem
      have hV'0 : u ⟨0, by omega⟩ • s₀ +
          (∑ j : Fin k, u ⟨1 + b + j.val, by omega⟩ • (bV j : Fin n → ZMod 2)) = 0 :=
        hUeq.symm.trans hU0
      have hs0eq : u ⟨0, by omega⟩ • s₀ =
          ∑ j : Fin k, u ⟨1 + b + j.val, by omega⟩ • (bV j : Fin n → ZMod 2) := by
        have h := congrArg
          (· + ∑ j : Fin k, u ⟨1 + b + j.val, by omega⟩ • (bV j : Fin n → ZMod 2)) hV'0
        simpa [add_assoc, fun_zmod2_add_self_c] using h
      have hs0_zero : u ⟨0, by omega⟩ • s₀ = 0 := by
        have hmem : u ⟨0, by omega⟩ • s₀ ∈ Submodule.span (ZMod 2) {s₀} ⊓ V :=
          ⟨hs0part, hs0eq ▸ hVpart⟩
        rw [hdisj_s0.eq_bot] at hmem; exact hmem
      have hu0 : u ⟨0, by omega⟩ = 0 := by
        rcases zmod2_cases_c (u ⟨0, by omega⟩) with h0 | h1
        · exact h0
        · rw [h1, one_smul] at hs0_zero; exact (hs0_ne hs0_zero).elim
      have hV0 : (∑ j : Fin k, u ⟨1 + b + j.val, by omega⟩ • (bV j : Fin n → ZMod 2)) = 0 :=
        hs0eq.symm.trans hs0_zero
      have huU : ∀ j : Fin b, u ⟨1 + j.val, by omega⟩ = 0 := fun j ↦
        Fintype.linearIndependent_iff.mp bU.linearIndependent _
          (Subtype.ext (by simpa [Submodule.coe_sum] using hU0)) j
      have huV : ∀ j : Fin k, u ⟨1 + b + j.val, by omega⟩ = 0 := fun j ↦
        Fintype.linearIndependent_iff.mp bV.linearIndependent _
          (Subtype.ext (by simpa [Submodule.coe_sum] using hV0)) j
      ext i
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]; exact hu0
      · by_cases hiU : i.val < 1 + b
        · have : i = ⟨1 + (i.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; exact huU ⟨i.val - 1, by omega⟩
        · have : i = ⟨1 + b + (i.val - 1 - b), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; exact huV ⟨i.val - 1 - b, by omega⟩
    let T := LinearEquiv.ofBijective fLin (Finite.injective_iff_bijective.mp hf_inj)
    have hTapply : ∀ x, T x = fLin x := fun _ ↦ rfl
    refine ⟨1, b, T, .inr rfl, by omega, by omega, ?_, ?_⟩
    · intro u
      have hVpart : (∑ j : Fin k, u ⟨1 + b + j.val, by omega⟩ • (bV j : Fin n → ZMod 2)) ∈ V :=
        Submodule.sum_mem _ fun j _ ↦ V.smul_mem _ (bV j).2
      have hUpart : (∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) ∈ U :=
        Submodule.sum_mem _ fun j _ ↦ U.smul_mem _ (bU j).2
      have hTu : T u + s₀ = (u ⟨0, by omega⟩ + 1) • s₀ +
          (∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) +
          (∑ j : Fin k, u ⟨1 + b + j.val, by omega⟩ • (bV j : Fin n → ZMod 2)) := by
        rw [hTapply]
        dsimp only [fLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [add_smul, one_smul]; abel
      rw [hTu, Submodule.add_mem_iff_left V hVpart]
      constructor
      · intro hmem
        have hmemV' : (u ⟨0, by omega⟩ + 1) • s₀ +
            (∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) ∈ V' :=
          Submodule.mem_sup_right hmem
        have hs0V' : (u ⟨0, by omega⟩ + 1) • s₀ ∈ V' :=
          Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
        have hUinV' : (∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) ∈ V' := by
          have := V'.add_mem hs0V' hmemV'
          rwa [← add_assoc, fun_zmod2_add_self_c, zero_add] at this
        have hU0 : (∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) = 0 := by
          have h := Submodule.mem_inf.mpr ⟨hUpart, hUinV'⟩
          rw [hUV'.disjoint.symm.eq_bot] at h; exact h
        rw [hU0, add_zero] at hmem
        have hu0_1 : u ⟨0, by omega⟩ = 1 := by
          rcases zmod2_cases_c (u ⟨0, by omega⟩) with h0 | h1
          · rw [h0, zero_add, one_smul] at hmem; exact (hs0V hmem).elim
          · exact h1
        refine ⟨fun i hi ↦ ?_, fun i h1 hlt ↦ ?_⟩
        · have : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this]; exact hu0_1
        · have : i = ⟨1 + (i.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]
          exact Fintype.linearIndependent_iff.mp bU.linearIndependent _
            (Subtype.ext (by simpa [Submodule.coe_sum] using hU0)) ⟨i.val - 1, by omega⟩
      · rintro ⟨h1, h0⟩
        have hu0 : u ⟨0, by omega⟩ = 1 := h1 ⟨0, by omega⟩ (by simp)
        have hU0 : (∑ j : Fin b, u ⟨1 + j.val, by omega⟩ • (bU j : Fin n → ZMod 2)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            rw [h0 ⟨1 + j.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega), zero_smul]
        rw [hu0, zmod2_add_self_c, zero_smul, hU0, add_zero]; exact V.zero_mem
    · intro j hj
      rw [hTapply]
      dsimp only [fLin, LinearMap.coe_mk, AddHom.coe_mk]
      have h0 : (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) ⟨0, by omega⟩ = 0 :=
        Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) _
      have hU0 : (∑ l : Fin b, (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) ⟨1 + l.val, by omega⟩ •
          (bU l : Fin n → ZMod 2)) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          have hne : (⟨1 + l.val, by omega⟩ : Fin n) ≠ j := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [Pi.single_eq_of_ne hne, zero_smul]
      rw [h0, zero_smul, hU0, add_zero, zero_add]
      exact Submodule.sum_mem _ fun l _ ↦ V.smul_mem _ (bV l).2

/-- For any `n`-qubit stabilizer state `ψ`, there is a Clifford unitary `C` fixing `|0^n⟩` such
that `C ψ = ω • |1^a 0^b +^{n-a-b}⟩` for some `a ∈ {0, 1}`, `a + b ≤ n`, and unit phase `ω`. -/
theorem exists_clifford_fixing_ketZero_canonical {n : ℕ} {ψ : QubitHilbert (Fin n)}
    (hψ : IsStabilizerState ψ) :
    ∃ (C : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) (a b : ℕ) (ω : ℂ),
      IsCliffordUnitary C ∧ Matrix.toEuclideanLin C (ket 0) = ket 0 ∧
      (a = 0 ∨ a = 1) ∧ a + b ≤ n ∧ ‖ω‖ = 1 ∧
      Matrix.toEuclideanLin C ψ = ω • canonicalTwoStabState n a b := by
  classical
  rcases isStabilizerState_iff.mp hψ with ⟨hnorm, S, hS0, hψS⟩
  have hψ_ne : ψ ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hex_s0 : ∃ s₀ : Fin n → ZMod 2, ψ.ofLp s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hψ_ne (by ext x; exact hall x)
  obtain ⟨s₀, hs₀⟩ := hex_s0
  -- Step 1: X-projection subspace `V` and pure-Z subspace `W`, with `V = W^⊥`.
  let xProj : (Fin n → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun v q := (v q).1, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let V : Submodule (ZMod 2) (Fin n → ZMod 2) := S.symplecticSubspace.map xProj
  have hmemV : ∀ v : Fin n → ZMod 2, v ∈ V ↔ ∃ P ∈ S.stabilizer, P.xVec = v := fun v ↦ by
    simp only [V, Submodule.mem_map, StabilizerCode.mem_symplecticSubspace_iff]
    constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
      exact ⟨P, hP, funext fun q ↦ by simp [xProj, PauliOp.symplecticVec_apply]⟩
    · rintro ⟨P, hP, rfl⟩
      exact ⟨P.symplecticVec, ⟨P, hP, rfl⟩,
        funext fun q ↦ by simp [xProj, PauliOp.symplecticVec_apply]⟩
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    { carrier := {z | ∃ P ∈ S.stabilizer, P.xVec = 0 ∧ P.zVec = z}
      add_mem' := by
        rintro _ _ ⟨P, hP, hPx, rfl⟩ ⟨Q, hQ, hQx, rfl⟩
        exact ⟨P * Q, S.stabilizer.mul_mem hP hQ, by simp [hPx, hQx], rfl⟩
      zero_mem' := ⟨1, S.stabilizer.one_mem, by simp [PauliOp.xVec_one],
        by simp [PauliOp.zVec_one]⟩
      smul_mem' c := by
        rintro _ ⟨P, hP, hPx, rfl⟩
        rcases zmod2_cases_c c with rfl | rfl
        · simpa using ⟨1, S.stabilizer.one_mem, PauliOp.xVec_one, PauliOp.zVec_one⟩
        · simpa using ⟨P, hP, hPx, rfl⟩ }
  let xDom := xProj.domRestrict S.symplecticSubspace
  have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker xDom) = Module.finrank (ZMod 2) W := by
    let e : W ≃ₗ[ZMod 2] LinearMap.ker xDom :=
      { toFun z := ⟨⟨fun q ↦ (0, z.1 q), by
            rcases z.2 with ⟨P, hP, hPx, hPz⟩
            refine S.mem_symplecticSubspace_iff.mpr ⟨P, hP, ?_⟩
            ext q <;> simp [PauliOp.symplecticVec_apply, hPx, hPz]⟩, by rw [LinearMap.mem_ker]; rfl⟩
        invFun u := ⟨fun q ↦ (u.1.1 q).2, by
            rcases S.mem_symplecticSubspace_iff.mp u.1.2 with ⟨P, hP, hPv⟩
            have hker := LinearMap.mem_ker.mp u.2
            refine ⟨P, hP, ?_, ?_⟩
            · ext q
              have hq : (u.1.1 q).1 = 0 := congrFun hker q
              have hp1 := congrArg Prod.fst (congrFun hPv q)
              simp only [PauliOp.symplecticVec_apply] at hp1
              exact hp1.trans hq
            · ext q
              have hp2 := congrArg Prod.snd (congrFun hPv q)
              simpa [PauliOp.symplecticVec_apply] using hp2⟩
        map_add' _ _ := by ext q <;> rfl
        map_smul' _ _ := by ext q <;> rfl
        left_inv z := by ext q; rfl
        right_inv u := by
          ext q
          · exact (congrFun (LinearMap.mem_ker.mp u.2) q).symm
          · rfl }
    exact e.finrank_eq.symm
  have hfr_S : Module.finrank (ZMod 2) S.symplecticSubspace = n := by
    have hle := S.finrank_symplecticSubspace_le_card
    rw [Fintype.card_fin] at hle
    rw [StabilizerCode.numLogicalQubits_def, Fintype.card_fin] at hS0; omega
  have hfr_VW : Module.finrank (ZMod 2) V + Module.finrank (ZMod 2) W = n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker xDom
    have hrange : LinearMap.range xDom = V := by ext v; simp [xDom, V]
    rw [hrange, hker_eq, hfr_S] at hrn; exact hrn
  have hV_le_Wdual : V ≤ W.euclideanDual := by
    intro v hv; rw [Submodule.mem_euclideanDual']; intro z hz
    rcases (hmemV v).mp hv with ⟨P, hP, rfl⟩
    rcases hz with ⟨Q, hQ, hQx, rfl⟩
    have hc := (PauliOp.commute_iff_symplecticInner_eq_zero P Q).mp (S.comm_stabilizer hP hQ)
    rw [PauliOp.symplecticInner_def] at hc
    simp only [PauliOp.symplecticVec_apply, hQx, Pi.zero_apply, mul_zero, add_zero] at hc
    simpa [dotProduct] using hc
  have hV_eq_Wdual : V = W.euclideanDual := by
    refine Submodule.eq_of_le_of_finrank_eq hV_le_Wdual ?_
    have hd := Submodule.finrank_add_finrank_euclideanDual W
    rw [Fintype.card_fin] at hd; omega
  -- Step 2: Support of `ψ` is `s₀ + V`.
  have hsupp_sub : ∀ x : Fin n → ZMod 2, ψ.ofLp x ≠ 0 → x + s₀ ∈ V := fun x hx ↦ by
    rw [hV_eq_Wdual, Submodule.mem_euclideanDual']
    rintro z ⟨Q, hQ, hQx, rfl⟩
    have hact_s0 := congrArg (fun v : QubitHilbert (Fin n) ↦ v.ofLp s₀)
      ((StabilizerCode.mem_codeSubspace_iff.mp hψS) Q hQ)
    have hact_x := congrArg (fun v : QubitHilbert (Fin n) ↦ v.ofLp x)
      ((StabilizerCode.mem_codeSubspace_iff.mp hψS) Q hQ)
    rw [pauliOp_toLin_apply, hQx, add_zero, prod_neg_one_pow_val_c] at hact_s0 hact_x
    have h1 : Complex.I ^ Q.phase.val * (-1 : ℂ) ^ (∑ q : Fin n, Q.zVec q * s₀ q).val = 1 :=
      mul_right_cancel₀ hs₀ (by simpa using hact_s0)
    have h2 : Complex.I ^ Q.phase.val * (-1 : ℂ) ^ (∑ q : Fin n, Q.zVec q * x q).val = 1 :=
      mul_right_cancel₀ hx (by simpa using hact_x)
    have heq : (-1 : ℂ) ^ (∑ q : Fin n, Q.zVec q * x q).val =
        (-1 : ℂ) ^ (∑ q : Fin n, Q.zVec q * s₀ q).val :=
      mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) (h2.trans h1.symm)
    have hsum_eq : (∑ q : Fin n, Q.zVec q * x q) = ∑ q : Fin n, Q.zVec q * s₀ q := by
      rcases zmod2_cases_c (∑ q : Fin n, Q.zVec q * x q) with ha | ha <;>
        rcases zmod2_cases_c (∑ q : Fin n, Q.zVec q * s₀ q) with hb | hb
      · rw [ha, hb]
      · simp only [ha, hb, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one] at heq; norm_num at heq
      · simp only [ha, hb, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one] at heq; norm_num at heq
      · rw [ha, hb]
    calc
      (x + s₀) ⬝ᵥ Q.zVec = (∑ q : Fin n, Q.zVec q * x q) + ∑ q : Fin n, Q.zVec q * s₀ q := by
        simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = 0 := by rw [hsum_eq, zmod2_add_self_c]
  have hsupp_sup : ∀ v ∈ V, ψ.ofLp (s₀ + v) ≠ 0 := fun v hv ↦ by
    rcases (hmemV v).mp hv with ⟨P, hP, rfl⟩
    have hact := congrArg (fun w : QubitHilbert (Fin n) ↦ w.ofLp (s₀ + P.xVec))
      ((StabilizerCode.mem_codeSubspace_iff.mp hψS) P hP)
    rw [pauliOp_toLin_apply, add_assoc, fun_zmod2_add_self_c, add_zero] at hact
    rw [← hact]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) ?_) hs₀
    rw [prod_neg_one_pow_val_c]; exact pow_ne_zero _ (by norm_num)
  -- Step 3: Apply `U₁ = linearBasisGate T.symm`, pull back stabilizers, and flatten phases!
  obtain ⟨a, b, T, ha, hab, _, hTsupp, hTV⟩ := exists_linearEquiv_affine_support V s₀
  let U₁ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ := linearBasisGate T.symm
  have hU₁ : IsCliffordUnitary U₁ := isCliffordUnitary_linearBasisGate T.symm
  let ψ₁ : QubitHilbert (Fin n) := Matrix.toEuclideanLin U₁ ψ
  have hψ₁_apply : ∀ u : Fin n → ZMod 2, ψ₁.ofLp u = ψ.ofLp (T u) := fun u ↦ by
    simp [ψ₁, U₁, linearBasisGate_mulVec]
  have hsupp₁ : ∀ u : Fin n → ZMod 2, ψ₁.ofLp u ≠ 0 ↔
      (∀ i : Fin n, i.val < a → u i = 1) ∧
      (∀ i : Fin n, a ≤ i.val → i.val < a + b → u i = 0) := fun u ↦ by
    rw [hψ₁_apply, ← hTsupp u]
    refine ⟨hsupp_sub (T u), fun hmem ↦ ?_⟩
    have heq : T u = s₀ + (T u + s₀) := by
      rw [add_comm (T u) s₀, ← add_assoc, fun_zmod2_add_self_c, zero_add]
    rw [heq]; exact hsupp_sup _ hmem
  have hex_Q : ∀ j : Fin n, a + b ≤ j.val → ∃ Q ∈ S.stabilizer, Q.xVec = T (Pi.single j 1) :=
    fun j hj ↦ (hmemV _).mp (hTV j hj)
  choose Qfun hQmem hQx using hex_Q
  let Pfun : ∀ (j : Fin n), a + b ≤ j.val → PauliOp (Fin n) := fun j hj ↦
    ⟨(Qfun j hj).phase, Pi.single j 1,
      fun q ↦ ∑ r : Fin n, (Qfun j hj).zVec r * (T (Pi.single q 1)) r⟩
  have hPmat : ∀ (j : Fin n) (hj : a + b ≤ j.val),
      U₁ * (Qfun j hj).toMatrix * U₁ᴴ = (Pfun j hj).toMatrix := fun j hj ↦ by
    have h := linearBasisGate_conj_pauli T.symm (Qfun j hj)
    have hx : T.symm (Qfun j hj).xVec = Pi.single j 1 := by rw [hQx j hj]; simp
    simpa [U₁, Pfun, hx] using h
  have hPfix : ∀ (j : Fin n) (hj : a + b ≤ j.val), (Pfun j hj).toLin ψ₁ = ψ₁ := fun j hj ↦ by
    rw [PauliOp.toLin_def, ← hPmat j hj, show ψ₁ = Matrix.toEuclideanLin U₁ ψ from rfl,
      ← toEuclideanLin_mul_apply, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU₁.mem_unitaryGroup,
      Matrix.mul_one, toEuclideanLin_mul_apply]
    have hQfix : Matrix.toEuclideanLin (Qfun j hj).toMatrix ψ = ψ := by
      rw [← PauliOp.toLin_def]
      exact (StabilizerCode.mem_codeSubspace_iff.mp hψS) _ (hQmem j hj)
    rw [hQfix]
  have hPcomm : ∀ (j : Fin n) (hj : a + b ≤ j.val) (m : Fin n) (hm : a + b ≤ m.val),
      Commute (Pfun j hj) (Pfun m hm) := fun j hj m hm ↦ by
    rw [commute_iff_eq]; apply PauliOp.toMatrix_injective
    rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul, ← hPmat j hj, ← hPmat m hm]
    have hUU : U₁ᴴ * U₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp hU₁.mem_unitaryGroup
    have hQc := (S.comm_stabilizer (hQmem j hj) (hQmem m hm)).eq
    calc
      U₁ * (Qfun j hj).toMatrix * U₁ᴴ * (U₁ * (Qfun m hm).toMatrix * U₁ᴴ)
        = U₁ * ((Qfun j hj).toMatrix * ((U₁ᴴ * U₁) * (Qfun m hm).toMatrix)) * U₁ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U₁ * (Qfun j hj * Qfun m hm).toMatrix * U₁ᴴ := by
          rw [hUU, Matrix.one_mul, PauliOp.toMatrix_mul]
      _ = U₁ * (Qfun m hm * Qfun j hj).toMatrix * U₁ᴴ := by rw [hQc]
      _ = U₁ * ((Qfun m hm).toMatrix * ((U₁ᴴ * U₁) * (Qfun j hj).toMatrix)) * U₁ᴴ := by
          rw [hUU, Matrix.one_mul, PauliOp.toMatrix_mul]
      _ = U₁ * (Qfun m hm).toMatrix * U₁ᴴ * (U₁ * (Qfun j hj).toMatrix * U₁ᴴ) := by
          simp only [Matrix.mul_assoc]
  have hPz_symm : ∀ (j : Fin n) (hj : a + b ≤ j.val) (m : Fin n) (hm : a + b ≤ m.val),
      (Pfun j hj).zVec m = (Pfun m hm).zVec j := fun j hj m hm ↦ by
    have hc := (PauliOp.commute_iff_symplecticInner_eq_zero _ _).mp (hPcomm j hj m hm)
    rw [PauliOp.symplecticInner_def] at hc
    simp only [PauliOp.symplecticVec_apply] at hc
    have hsum : (∑ q : Fin n, ((Pfun j hj).xVec q * (Pfun m hm).zVec q +
        (Pfun j hj).zVec q * (Pfun m hm).xVec q)) =
        (Pfun m hm).zVec j + (Pfun j hj).zVec m := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single j]
        · simp [Pfun]
        · intro r _ hr; simp [Pfun, Pi.single_eq_of_ne hr]
        · intro h; exact (h (mem_univ _)).elim
      · rw [Finset.sum_eq_single m]
        · simp [Pfun]
        · intro r _ hr; simp [Pfun, Pi.single_eq_of_ne hr]
        · intro h; exact (h (mem_univ _)).elim
    rw [hsum] at hc
    rcases zmod2_cases_c ((Pfun j hj).zVec m) with h1 | h1 <;>
      rcases zmod2_cases_c ((Pfun m hm).zVec j) with h2 | h2 <;> simp [h1, h2] at hc ⊢
  -- Construct diagonal phase gate `D = diagPhaseGate l q`.
  let l : Fin n → ZMod 4 := fun j ↦
    if hj : a + b ≤ j.val then
      -((Pfun j hj).phase) +
        if ha1 : a = 1 then 2 * (((Pfun j hj).zVec ⟨0, by omega⟩).val : ZMod 4) else 0
    else 0
  let q : Fin n → Fin n → ZMod 2 := fun j m ↦
    if hj : a + b ≤ j.val then (Pfun j hj).zVec m else 0
  let D : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ := diagPhaseGate l q
  have hD : IsCliffordUnitary D := isCliffordUnitary_diagPhaseGate l q
  let C : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ := D * U₁
  have hC : IsCliffordUnitary C := isCliffordUnitary_mul hD hU₁
  have hC0 : Matrix.toEuclideanLin C (ket 0) = ket 0 := by
    rw [show C = D * U₁ from rfl, toEuclideanLin_mul_apply, linearBasisGate_ketZero,
      diagPhaseGate_ketZero]
  let ψ₂ : QubitHilbert (Fin n) := Matrix.toEuclideanLin D ψ₁
  have hψ₂_eq : Matrix.toEuclideanLin C ψ = ψ₂ := by
    rw [show C = D * U₁ from rfl, toEuclideanLin_mul_apply]
  have hstep : ∀ (u : Fin n → ZMod 2),
      ((∀ i : Fin n, i.val < a → u i = 1) ∧ (∀ i : Fin n, a ≤ i.val → i.val < a + b → u i = 0)) →
      ∀ (j : Fin n) (hj : a + b ≤ j.val), u j = 0 →
        ψ₂.ofLp (u + Pi.single j 1) = ψ₂.ofLp u := by
    intro u ⟨hu1, hu0⟩ j hj huj
    let u' : Fin n → ZMod 2 := u + Pi.single j 1
    have hu'j : u' j = 1 := by simp [u', huj]
    have hu'ne : ∀ r : Fin n, r ≠ j → u' r = u r := fun r hr ↦ by simp [u', Pi.single_eq_of_ne hr]
    have hPact := congrArg (fun v : QubitHilbert (Fin n) ↦ v.ofLp u') (hPfix j hj)
    rw [pauliOp_toLin_apply] at hPact
    have hu'add : u' + (Pfun j hj).xVec = u := by
      ext r; simp only [u', Pfun, Pi.add_apply, add_assoc, zmod2_add_self_c, add_zero]
    have hu'add_pt : ∀ r : Fin n, u' r + (Pfun j hj).xVec r = u r := fun r ↦ congrFun hu'add r
    rw [hu'add] at hPact
    simp_rw [hu'add_pt] at hPact
    rw [prod_neg_one_pow_val_c] at hPact
    rw [show ψ₂ = Matrix.toEuclideanLin D ψ₁ from rfl, diagPhaseGate_apply_ofLp,
      diagPhaseGate_apply_ofLp, ← hPact]
    have hlin_ratio : (∏ r : Fin n, Complex.I ^ (l r * ((u' r).val : ZMod 4)).val) =
        Complex.I ^ (l j).val * ∏ r : Fin n, Complex.I ^ (l r * ((u r).val : ZMod 4)).val := by
      rw [← Finset.mul_prod_erase _ _ (mem_univ j), ← Finset.mul_prod_erase _ _ (mem_univ j)]
      have her : (∏ r ∈ Finset.univ.erase j, Complex.I ^ (l r * ((u' r).val : ZMod 4)).val) =
          ∏ r ∈ Finset.univ.erase j, Complex.I ^ (l r * ((u r).val : ZMod 4)).val :=
        Finset.prod_congr rfl fun r hr ↦ by rw [hu'ne r (Finset.ne_of_mem_erase hr)]
      rw [her, hu'j, huj]; simp [ZMod.val_one]
    have hquad_ratio :
        (∏ r : Fin n, ∏ m ∈ Finset.Ioi r, (-1 : ℂ) ^ (q r m * u' r * u' m).val) =
        ((∏ m ∈ Finset.Ioi j, (-1 : ℂ) ^ (q j m * u m).val) *
          (∏ r ∈ Finset.Iio j, (-1 : ℂ) ^ (q r j * u r).val)) *
          (∏ r : Fin n, ∏ m ∈ Finset.Ioi r, (-1 : ℂ) ^ (q r m * u r * u m).val) := by
      rw [← Finset.mul_prod_erase _ _ (mem_univ j), ← Finset.mul_prod_erase _ _ (mem_univ j)]
      have hj_u : (∏ m ∈ Finset.Ioi j, (-1 : ℂ) ^ (q j m * u j * u m).val) = 1 :=
        Finset.prod_eq_one fun m _ ↦ by simp [huj]
      have hj_u' : (∏ m ∈ Finset.Ioi j, (-1 : ℂ) ^ (q j m * u' j * u' m).val) =
          ∏ m ∈ Finset.Ioi j, (-1 : ℂ) ^ (q j m * u m).val :=
        Finset.prod_congr rfl fun m hm ↦ by
          rw [hu'j, hu'ne m (ne_of_gt (Finset.mem_Ioi.mp hm)), mul_one]
      rw [hj_u, hj_u', one_mul]
      have her : (∏ r ∈ Finset.univ.erase j,
            ∏ m ∈ Finset.Ioi r, (-1 : ℂ) ^ (q r m * u' r * u' m).val) =
          (∏ r ∈ Finset.Iio j, (-1 : ℂ) ^ (q r j * u r).val) *
            (∏ r ∈ Finset.univ.erase j,
              ∏ m ∈ Finset.Ioi r, (-1 : ℂ) ^ (q r m * u r * u m).val) := by
        have hfact : ∀ r ∈ Finset.univ.erase j,
            (∏ m ∈ Finset.Ioi r, (-1 : ℂ) ^ (q r m * u' r * u' m).val) =
            (if r < j then (-1 : ℂ) ^ (q r j * u r).val else 1) *
              (∏ m ∈ Finset.Ioi r, (-1 : ℂ) ^ (q r m * u r * u m).val) := fun r hr ↦ by
          have hrj : r ≠ j := Finset.ne_of_mem_erase hr
          by_cases hlt : r < j
          · have hjmem : j ∈ Finset.Ioi r := Finset.mem_Ioi.mpr hlt
            simp only [hlt, ↓reduceIte]
            rw [← Finset.mul_prod_erase _ _ hjmem, ← Finset.mul_prod_erase _ _ hjmem]
            have hrest : (∏ m ∈ (Finset.Ioi r).erase j, (-1 : ℂ) ^ (q r m * u' r * u' m).val) =
                ∏ m ∈ (Finset.Ioi r).erase j, (-1 : ℂ) ^ (q r m * u r * u m).val :=
              Finset.prod_congr rfl fun m hm ↦ by
                rw [hu'ne r hrj, hu'ne m (Finset.ne_of_mem_erase hm)]
            rw [hrest, hu'ne r hrj, hu'j, huj]; simp
          · simp only [hlt, ↓reduceIte, one_mul]
            refine Finset.prod_congr rfl fun m hm ↦ ?_
            have hmj : m ≠ j := fun h ↦ hlt (h ▸ Finset.mem_Ioi.mp hm)
            rw [hu'ne r hrj, hu'ne m hmj]
        rw [Finset.prod_congr rfl hfact, Finset.prod_mul_distrib]
        congr 1
        rw [← Finset.prod_filter]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext r; simp only [Finset.mem_filter, Finset.mem_erase, mem_univ, and_true, Finset.mem_Iio]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩
      rw [her]; ring
    have hI_cancel : Complex.I ^ (l j).val * Complex.I ^ (Pfun j hj).phase.val =
        (-1 : ℂ) ^ (if ha1 : a = 1 then (Pfun j hj).zVec ⟨0, by omega⟩ else 0).val := by
      have hlj : l j = -((Pfun j hj).phase) +
          if ha1 : a = 1 then 2 * (((Pfun j hj).zVec ⟨0, by omega⟩).val : ZMod 4) else 0 := by
        simp [l, hj]
      rw [hlj, ← I_pow_zmod4_add_c]
      have hadd : -((Pfun j hj).phase) +
          (if ha1 : a = 1 then 2 * (((Pfun j hj).zVec ⟨0, by omega⟩).val : ZMod 4) else 0) +
          (Pfun j hj).phase =
          if ha1 : a = 1 then 2 * (((Pfun j hj).zVec ⟨0, by omega⟩).val : ZMod 4) else 0 := by
        ring
      rw [hadd]
      split_ifs with ha1
      · exact I_pow_two_mul_zmod2_c _
      · simp
    have hneg1_eq :
        (-1 : ℂ) ^ (if ha1 : a = 1 then (Pfun j hj).zVec ⟨0, by omega⟩ else 0).val *
          ((∏ m ∈ Finset.Ioi j, (-1 : ℂ) ^ (q j m * u m).val) *
            (∏ r ∈ Finset.Iio j, (-1 : ℂ) ^ (q r j * u r).val)) =
        (-1 : ℂ) ^ (∑ r : Fin n, (Pfun j hj).zVec r * u r).val := by
      rw [prod_neg_one_pow_val_c, prod_neg_one_pow_val_c, ← neg_one_pow_zmod2_add_c,
        ← neg_one_pow_zmod2_add_c]
      congr 2
      have hIio : (∑ r ∈ Finset.Iio j, q r j * u r) =
          ∑ r ∈ Finset.Iio j, if a + b ≤ r.val then (Pfun j hj).zVec r * u r else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : a + b ≤ r.val
        · simp only [q, hr, ↓reduceDIte, ↓reduceIte, hPz_symm r hr j hj]
        · simp [q, hr]
      have hIoi : (∑ m ∈ Finset.Ioi j, q j m * u m) =
          ∑ m ∈ Finset.Ioi j, (Pfun j hj).zVec m * u m :=
        Finset.sum_congr rfl fun m _ ↦ by simp [q, hj]
      rw [hIio, hIoi]
      have hfull : (∑ r : Fin n, (Pfun j hj).zVec r * u r) =
          (∑ r ∈ Finset.Iio j, (Pfun j hj).zVec r * u r) +
            (Pfun j hj).zVec j * u j +
            (∑ m ∈ Finset.Ioi j, (Pfun j hj).zVec m * u m) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ j)]
        have hpart : Finset.univ.erase j = Finset.Iio j ∪ Finset.Ioi j := by
          ext r
          simp only [Finset.mem_erase, mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
            Finset.mem_Ioi]
          exact ne_iff_lt_or_gt
        have hdisj : Disjoint (Finset.Iio j) (Finset.Ioi j) :=
          Finset.disjoint_left.mpr fun r h1 h2 ↦
            not_lt_of_gt (Finset.mem_Ioi.mp h2) (Finset.mem_Iio.mp h1)
        rw [hpart, Finset.sum_union hdisj]; ring
      rw [hfull, huj, mul_zero, add_zero]
      have hIio_split : (∑ r ∈ Finset.Iio j, (Pfun j hj).zVec r * u r) =
          (if ha1 : a = 1 then (Pfun j hj).zVec ⟨0, by omega⟩ else 0) +
            (∑ r ∈ Finset.Iio j, if a + b ≤ r.val then (Pfun j hj).zVec r * u r else 0) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Iio j) (fun r : Fin n ↦ a + b ≤ r.val)]
        have hite_eq : (∑ r ∈ Finset.Iio j, if a + b ≤ r.val then (Pfun j hj).zVec r * u r else 0) =
            ∑ r ∈ (Finset.Iio j).filter (fun r : Fin n ↦ a + b ≤ r.val),
              (Pfun j hj).zVec r * u r := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        rw [hite_eq, add_comm]; congr 1
        rcases ha with rfl | rfl
        · simp only [zero_ne_one, ↓reduceDIte]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hlt : r.val < 0 + b := not_le.mp (Finset.mem_filter.mp hr).2
          rw [hu0 r (Nat.zero_le _) hlt, mul_zero]
        · simp only [↓reduceDIte]
          have h0mem : (⟨0, by omega⟩ : Fin n) ∈
              (Finset.Iio j).filter fun r : Fin n ↦ ¬ 1 + b ≤ r.val := by
            simp only [Finset.mem_filter, Finset.mem_Iio, Fin.lt_def]; omega
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · rw [hu1 ⟨0, by omega⟩ (by simp), mul_one]
          · intro r hr hr0
            have hlt : r.val < 1 + b := not_le.mp (Finset.mem_filter.mp hr).2
            have hpos : 1 ≤ r.val := by
              have : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
              omega
            rw [hu0 r hpos hlt, mul_zero]
          · intro h; exact (h h0mem).elim
      rw [hIio_split]; ring
    have hneg1_sq : ∀ x : ZMod 2, (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ x.val = 1 := fun x ↦ by
      rcases zmod2_cases_c x with rfl | rfl <;> simp [ZMod.val_one]
    rw [hlin_ratio, hquad_ratio]
    calc
      (Complex.I ^ (l j).val * ∏ r : Fin n, Complex.I ^ (l r * ((u r).val : ZMod 4)).val) *
          ((∏ m ∈ Finset.Ioi j, (-1 : ℂ) ^ (q j m * u m).val) *
            (∏ r ∈ Finset.Iio j, (-1 : ℂ) ^ (q r j * u r).val) *
            ∏ r : Fin n, ∏ m ∈ Finset.Ioi r, (-1 : ℂ) ^ (q r m * u r * u m).val) *
          (Complex.I ^ (Pfun j hj).phase.val *
            (-1 : ℂ) ^ (∑ r : Fin n, (Pfun j hj).zVec r * u r).val * ψ₁.ofLp u)
        = (Complex.I ^ (l j).val * Complex.I ^ (Pfun j hj).phase.val *
            ((∏ m ∈ Finset.Ioi j, (-1 : ℂ) ^ (q j m * u m).val) *
              (∏ r ∈ Finset.Iio j, (-1 : ℂ) ^ (q r j * u r).val)) *
            (-1 : ℂ) ^ (∑ r : Fin n, (Pfun j hj).zVec r * u r).val) *
          ((∏ r : Fin n, Complex.I ^ (l r * ((u r).val : ZMod 4)).val) *
            (∏ r : Fin n, ∏ m ∈ Finset.Ioi r, (-1 : ℂ) ^ (q r m * u r * u m).val) * ψ₁.ofLp u) := by
          ring
      _ = (1 : ℂ) * ((∏ r : Fin n, Complex.I ^ (l r * ((u r).val : ZMod 4)).val) *
            (∏ r : Fin n, ∏ m ∈ Finset.Ioi r, (-1 : ℂ) ^ (q r m * u r * u m).val) * ψ₁.ofLp u) := by
          rw [hI_cancel, hneg1_eq, hneg1_sq]
      _ = _ := by ring
  let u₀ : Fin n → ZMod 2 := fun i ↦ if i.val < a then 1 else 0
  have hconst : ∀ (w : ℕ) (u : Fin n → ZMod 2),
      ((∀ i : Fin n, i.val < a → u i = 1) ∧ (∀ i : Fin n, a ≤ i.val → i.val < a + b → u i = 0)) →
      (Finset.univ.filter fun j : Fin n ↦ a + b ≤ j.val ∧ u j ≠ 0).card = w →
      ψ₂.ofLp u = ψ₂.ofLp u₀ := by
    intro w
    induction w with
    | zero =>
      intro u ⟨hu1, hu0⟩ hw
      have heq : u = u₀ := by
        ext i
        by_cases hi1 : i.val < a
        · simp [u₀, hi1, hu1 i hi1]
        · by_cases hi2 : i.val < a + b
          · simp [u₀, hi1, hu0 i (by omega) hi2]
          · have hnot : i ∉ Finset.univ.filter fun j : Fin n ↦ a + b ≤ j.val ∧ u j ≠ 0 := by
              rw [Finset.card_eq_zero.mp hw]; simp
            simp only [Finset.mem_filter, mem_univ, true_and, not_and, not_not] at hnot
            simp [u₀, hi1, hnot (by omega)]
      rw [heq]
    | succ w ih =>
      intro u hu hw
      have hne : (Finset.univ.filter fun j : Fin n ↦ a + b ≤ j.val ∧ u j ≠ 0).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨j, hjmem⟩ := hne
      rcases Finset.mem_filter.mp hjmem with ⟨_, hjge, hjne⟩
      let v : Fin n → ZMod 2 := u + Pi.single j 1
      have hvj : v j = 0 := by
        have huj1 : u j = 1 := (zmod2_cases_c (u j)).resolve_left hjne
        simp [v, huj1, zmod2_add_self_c]
      have hv_supp : (∀ i : Fin n, i.val < a → v i = 1) ∧
          (∀ i : Fin n, a ≤ i.val → i.val < a + b → v i = 0) := by
        refine ⟨fun i hi ↦ ?_, fun i h1 h2 ↦ ?_⟩
        · have hij : i ≠ j := fun h ↦ by subst h; omega
          simp [v, Pi.single_eq_of_ne hij, hu.1 i hi]
        · have hij : i ≠ j := fun h ↦ by subst h; omega
          simp [v, Pi.single_eq_of_ne hij, hu.2 i h1 h2]
      have hv_card : (Finset.univ.filter fun r : Fin n ↦ a + b ≤ r.val ∧ v r ≠ 0).card = w := by
        have hfil : (Finset.univ.filter fun r : Fin n ↦ a + b ≤ r.val ∧ v r ≠ 0) =
            (Finset.univ.filter fun r : Fin n ↦ a + b ≤ r.val ∧ u r ≠ 0).erase j := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_erase, mem_univ, true_and]
          by_cases hrj : r = j
          · subst hrj; simp [hvj]
          · simp [hrj, v]
        rw [hfil, Finset.card_erase_of_mem hjmem, hw]; omega
      have hu_eq : u = v + Pi.single j 1 := by
        ext r; simp only [v, Pi.add_apply, add_assoc, zmod2_add_self_c, add_zero]
      rw [hu_eq, hstep v hv_supp j hjge hvj, ih v hv_supp hv_card]
  let ω : ℂ := ψ₂.ofLp u₀ * (Real.sqrt ((2 : ℝ) ^ (n - a - b)) : ℂ)
  have hψ₂_smul : ψ₂ = ω • canonicalTwoStabState n a b := by
    ext u
    rw [PiLp.smul_apply, smul_eq_mul, canonicalTwoStabState_apply]
    by_cases hcond : (∀ i : Fin n, i.val < a → u i = 1) ∧
        (∀ i : Fin n, a ≤ i.val → i.val < a + b → u i = 0)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hconst _ u hcond rfl]
      dsimp only [ω]
      have hsq_ne : (Real.sqrt ((2 : ℝ) ^ (n - a - b)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
      rw [mul_assoc, mul_inv_cancel₀ hsq_ne, mul_one]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), mul_zero]
      have hψ1_0 : ψ₁.ofLp u = 0 := by
        by_contra hne; exact hcond ((hsupp₁ u).mp hne)
      rw [show ψ₂ = Matrix.toEuclideanLin D ψ₁ from rfl, diagPhaseGate_apply_ofLp, hψ1_0, mul_zero]
  have hω_norm : ‖ω‖ = 1 := by
    have hn2 : ‖ψ₂‖ = 1 := by
      rw [← hψ₂_eq, norm_toEuclideanLin_of_mem_unitary hC.mem_unitaryGroup, hnorm]
    have hncan : ‖canonicalTwoStabState n a b‖ = 1 :=
      (isStabilizerState_canonicalTwoStabState hab).norm_eq_one
    rw [hψ₂_smul, norm_smul, hncan, mul_one] at hn2
    exact hn2
  exact ⟨C, a, b, ω, hC, hC0, ha, hab, hω_norm, hψ₂_eq.trans hψ₂_smul⟩

/-- Transitivity of the Clifford group on stabilizer states: every `n`-qubit stabilizer state can
be mapped to `|0^n⟩` by a Clifford unitary. -/
theorem exists_clifford_to_ketZero {n : ℕ} {φ : QubitHilbert (Fin n)}
    (hφ : IsStabilizerState φ) :
    ∃ D : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
      IsCliffordUnitary D ∧ Matrix.toEuclideanLin D φ = ket 0 := by
  obtain ⟨C, a, b, ω, hC, _, _, hab, hω, hCφ⟩ := exists_clifford_fixing_ketZero_canonical hφ
  let xVec : Fin n → ZMod 2 := fun i ↦ if i.val < a then 1 else 0
  have hH_back : ∀ (S : Finset (Fin n)) (x : Fin n → ZMod 2),
      (∀ i ∈ S, x i = 0) →
      ∃ U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ, IsCliffordUnitary U ∧
        ∀ ψ : QubitHilbert (Fin n),
          (∀ u : Fin n → ZMod 2, ψ.ofLp u =
            if ∀ i ∉ S, u i = x i then ((Real.sqrt ((2 : ℝ) ^ S.card) : ℂ)⁻¹) else 0) →
          Matrix.toEuclideanLin U ψ = ket x := by
    intro S x hx
    induction S using Finset.induction with
    | empty =>
      refine ⟨1, isCliffordUnitary_one, fun ψ hψ ↦ ?_⟩
      rw [toEuclideanLin_one_apply]
      ext u; rw [hψ u, ket_apply]
      simp only [Finset.notMem_empty, not_false_eq_true, forall_true_left, Finset.card_empty,
        pow_zero, Real.sqrt_one, Complex.ofReal_one, inv_one]
      have hiff : (∀ i, u i = x i) ↔ u = x := ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
      simp [hiff]
    | @insert q S hq ih =>
      obtain ⟨U, hU, hUact⟩ := ih (fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))
      refine ⟨U * singleH q, isCliffordUnitary_mul hU (isCliffordUnitary_singleH q), fun ψ hψ ↦ ?_⟩
      rw [toEuclideanLin_mul_apply]
      apply hUact
      intro u
      rw [singleH_apply_ofLp, hψ, hψ]
      have hxq : x q = 0 := hx q (Finset.mem_insert_self q S)
      have hiff : ∀ b0 : ZMod 2, (∀ i ∉ insert q S, Function.update u q b0 i = x i) ↔
          (∀ i ∉ insert q S, u i = x i) := fun b0 ↦ by
        constructor <;> intro h i hi <;>
          have hiq : i ≠ q := fun he ↦ hi (he ▸ Finset.mem_insert_self q S)
        · simpa [hiq] using h i hi
        · simpa [hiq] using h i hi
      simp only [hiff 0, hiff 1, Finset.card_insert_of_notMem hq, pow_succ,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S.card)]
      by_cases hc : ∀ i ∉ insert q S, u i = x i
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        have hc' : (∀ i ∉ S, u i = x i) ↔ u q = 0 := by
          constructor
          · intro h; simpa [hxq] using h q hq
          · intro huq i hiS
            by_cases hiq : i = q
            · subst hiq; rw [huq, hxq]
            · exact hc i (by simp [hiq, hiS])
        simp only [hc']
        rcases zmod2_cases_c (u q) with hu0 | hu1
        · simp only [hu0, ↓reduceIte]
          have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            simp
          push_cast; rw [mul_inv]
          calc
            ((Real.sqrt 2 : ℂ)⁻¹) *
                (((Real.sqrt (2 ^ S.card) : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) +
                  (-1 : ℂ) ^ (0 : ZMod 2).val *
                    ((Real.sqrt (2 ^ S.card) : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹))
              = (2 : ℂ) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
                  (Real.sqrt (2 ^ S.card) : ℂ)⁻¹ := by simp; ring
            _ = (Real.sqrt (2 ^ S.card) : ℂ)⁻¹ := by rw [hsq2]; simp
        · have hne : u q ≠ 0 := by rw [hu1]; decide
          simp only [hne, ↓reduceIte]
          simp only [hu1, ZMod.val_one, pow_one]; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        have hnot : ¬ ∀ i ∉ S, u i = x i := fun h ↦
          hc fun i hi ↦ h i (fun hs ↦ hi (Finset.mem_insert_of_mem hs))
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]; simp
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a + b ≤ i.val
  have hcardS : S.card = n - a - b := by
    have hcompl : S = (Finset.univ : Finset (Fin n)) \
        Finset.univ.filter (fun i : Fin n ↦ i.val < a + b) := by
      ext i; simp [S, not_lt]
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hlt_card : (Finset.univ.filter fun i : Fin n ↦ i.val < a + b).card = a + b := by
      conv_rhs => rw [← Fintype.card_fin (a + b), ← Finset.card_univ]
      refine Finset.card_bij
        (fun (i : Fin n) hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (a + b))) ?_ ?_ ?_
      · intro i _; exact mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := a + b)) h)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hab⟩,
          Finset.mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩
    rw [hlt_card]; omega
  obtain ⟨U_H, hU_H, hU_Hact⟩ := hH_back S xVec (fun i hi ↦ by
    have hge : a + b ≤ i.val := (Finset.mem_filter.mp hi).2
    have hnot : ¬ i.val < a := by omega
    simp [xVec, hnot])
  have hcan_match : ∀ u : Fin n → ZMod 2, (canonicalTwoStabState n a b).ofLp u =
      if ∀ i ∉ S, u i = xVec i then ((Real.sqrt ((2 : ℝ) ^ S.card) : ℂ)⁻¹) else 0 := fun u ↦ by
    rw [canonicalTwoStabState_apply, hcardS]
    have hiff : ((∀ i : Fin n, i.val < a → u i = 1) ∧
        (∀ i : Fin n, a ≤ i.val → i.val < a + b → u i = 0)) ↔ (∀ i ∉ S, u i = xVec i) := by
      constructor
      · rintro ⟨h1, h0⟩ i hi
        have hlt : i.val < a + b := by
          simp only [S, Finset.mem_filter, mem_univ, true_and, not_le] at hi; exact hi
        by_cases ha' : i.val < a
        · simp [xVec, ha', h1 i ha']
        · simp [xVec, ha', h0 i (by omega) hlt]
      · intro h
        refine ⟨fun i hi ↦ ?_, fun i h1 hlt ↦ ?_⟩
        · have hiS : i ∉ S := by simp [S]; omega
          simpa [xVec, hi] using h i hiS
        · have hiS : i ∉ S := by simp [S]; omega
          have hnot : ¬ i.val < a := by omega
          simpa [xVec, hnot] using h i hiS
    simp [hiff]
  have hU_H_can : Matrix.toEuclideanLin U_H (canonicalTwoStabState n a b) = ket xVec :=
    hU_Hact _ hcan_match
  let D : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
    star ω • ((PauliOp.pauliX xVec).toMatrix * U_H * C)
  have hstar_norm : ‖star ω‖ = 1 := by rw [norm_star, hω]
  have hD : IsCliffordUnitary D :=
    isCliffordUnitary_smul
      (isCliffordUnitary_mul (isCliffordUnitary_mul (isCliffordUnitary_pauli _) hU_H) hC)
      hstar_norm
  refine ⟨D, hD, ?_⟩
  have hstar_mul : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hω]; simp
  calc
    Matrix.toEuclideanLin D φ
      = star ω • Matrix.toEuclideanLin ((PauliOp.pauliX xVec).toMatrix * U_H * C) φ := by
        simp [D]
    _ = star ω • Matrix.toEuclideanLin (PauliOp.pauliX xVec).toMatrix
          (Matrix.toEuclideanLin U_H (Matrix.toEuclideanLin C φ)) := by
        rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    _ = (star ω * ω) • Matrix.toEuclideanLin (PauliOp.pauliX xVec).toMatrix (ket xVec) := by
        rw [hCφ, map_smul, map_smul, hU_H_can, smul_smul]
    _ = ket 0 := by
        rw [hstar_mul, one_smul]
        ext u
        rw [← PauliOp.toLin_def, pauliOp_toLin_apply, ket_apply, ket_apply]
        simp only [PauliOp.phase_pauliX, PauliOp.zVec_pauliX, PauliOp.xVec_pauliX, ZMod.val_zero,
          pow_zero, Pi.zero_apply, zero_mul, Finset.prod_const_one, mul_one, one_mul]
        have hiff : u + xVec = xVec ↔ u = 0 :=
          ⟨fun h ↦ by
            have := congrArg (· + xVec) h
            simpa [add_assoc, fun_zmod2_add_self_c] using this,
           fun h ↦ by simp [h]⟩
        simp [hiff]

/-- **Appendix Lemma 1** (`lem:gen`, `main.tex:332-340`): for any two `n`-qubit stabilizer states
`φ₁, φ₂`, there exists a Clifford unitary `C` such that `C |φ₁⟩ = |0^n⟩` and
`C |φ₂⟩ ∝ |1^a 0^b +^{n-a-b}⟩` for some `a ∈ {0, 1}` and `a + b ≤ n`. -/
theorem lemma_two_stabilizer_canonical_form {n : ℕ} {φ₁ φ₂ : QubitHilbert (Fin n)}
    (hφ₁ : IsStabilizerState φ₁) (hφ₂ : IsStabilizerState φ₂) :
    ∃ (C : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) (a b : ℕ) (ω : ℂ),
      IsCliffordUnitary C ∧ (a = 0 ∨ a = 1) ∧ a + b ≤ n ∧ ‖ω‖ = 1 ∧
      Matrix.toEuclideanLin C φ₁ = ket 0 ∧
      Matrix.toEuclideanLin C φ₂ = ω • canonicalTwoStabState n a b := by
  obtain ⟨D, hD, hDφ₁⟩ := exists_clifford_to_ketZero hφ₁
  have hDφ₂ : IsStabilizerState (Matrix.toEuclideanLin D φ₂) :=
    isStabilizerState_toEuclideanLin_of_clifford hD hφ₂
  obtain ⟨C', a, b, ω, hC', hC'0, ha, hab, hω, hC'φ₂⟩ :=
    exists_clifford_fixing_ketZero_canonical hDφ₂
  refine ⟨C' * D, a, b, ω, isCliffordUnitary_mul hC' hD, ha, hab, hω, ?_, ?_⟩
  · rw [toEuclideanLin_mul_apply, hDφ₁, hC'0]
  · rw [toEuclideanLin_mul_apply, hC'φ₂]

end CanonicalForm

/-! ### 2. General multi-qubit partial contraction closure -/

section GeneralContraction

private lemma exists_smul_isStabilizerState_contractLeft_ketZero_fin :
    ∀ (k : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ] {ψ : QubitHilbert (Fin k ⊕ κ)},
      IsStabilizerState ψ →
      ∃ (c : ℂ) (φ : QubitHilbert κ), IsStabilizerState φ ∧ contractLeft (ket 0) ψ = c • φ
  | 0, κ, _, _, ψ, hψ => by
    let e : Fin 0 ⊕ κ ≃ κ := Equiv.emptySum (Fin 0) κ
    refine ⟨1, reindexState e ψ, isStabilizerState_reindex e hψ, ?_⟩
    rw [one_smul]
    ext y
    rw [contractLeft_apply, reindexState_apply]
    rw [Finset.sum_eq_single (0 : Fin 0 → ZMod 2)]
    · rw [ket_apply]; simp only [↓reduceIte, star_one, one_mul]
      have harg : Sum.elim (0 : Fin 0 → ZMod 2) y = y ∘ e := funext fun s ↦ by
        cases s with
        | inl i => exact i.elim0
        | inr k => rfl
      rw [harg]
    · intro x _ hx; exact (hx (Subsingleton.elim x 0)).elim
    · intro h; exact (h (mem_univ _)).elim
  | k + 1, κ, _, _, ψ, hψ => by
    let eSplit : Fin (k + 1) ≃ Fin 1 ⊕ Fin k :=
      (finCongr (by omega : k + 1 = 1 + k)).trans finSumFinEquiv.symm
    let eTotal : Fin (k + 1) ⊕ κ ≃ Fin 1 ⊕ (Fin k ⊕ κ) :=
      (Equiv.sumCongr eSplit (Equiv.refl κ)).trans (Equiv.sumAssoc (Fin 1) (Fin k) κ)
    have hψ' : IsStabilizerState (reindexState eTotal ψ) := isStabilizerState_reindex eTotal hψ
    obtain ⟨c₁, ψ₁, hψ₁, hctr₁⟩ := exists_smul_isStabilizerState_contractLeft_ket0 hψ'
    obtain ⟨c₂, φ, hφ, hctr₂⟩ := exists_smul_isStabilizerState_contractLeft_ketZero_fin k hψ₁
    refine ⟨c₁ * c₂, φ, hφ, ?_⟩
    have hstep : contractLeft (ket (0 : Fin (k + 1) → ZMod 2)) ψ =
        contractLeft (ket (0 : Fin k → ZMod 2)) (contractLeft ket0 (reindexState eTotal ψ)) := by
      ext y
      rw [contractLeft_apply, contractLeft_apply]
      simp_rw [contractLeft_apply]
      rw [Finset.sum_eq_single (0 : Fin (k + 1) → ZMod 2),
        Finset.sum_eq_single (0 : Fin k → ZMod 2),
        Finset.sum_eq_single (0 : Fin 1 → ZMod 2)]
      · rw [ket_apply, ket_apply, ket0_eq_ket, ket_apply]
        simp only [↓reduceIte, star_one, one_mul, reindexState_apply]
        have harg : Sum.elim (0 : Fin (k + 1) → ZMod 2) y =
            Sum.elim (0 : Fin 1 → ZMod 2) (Sum.elim (0 : Fin k → ZMod 2) y) ∘ eTotal :=
          funext fun s ↦ by
            cases s with
            | inl i =>
              change (0 : Fin (k + 1) → ZMod 2) i =
                (Sum.elim (0 : Fin 1 → ZMod 2) (Sum.elim (0 : Fin k → ZMod 2) y))
                  (eTotal (Sum.inl i))
              cases h : eSplit i with
              | inl a => simp [eTotal, h]
              | inr b => simp [eTotal, h]
            | inr m => rfl
        rw [harg]
      · intro x _ hx; rw [ket0_eq_ket, ket_apply]; simp [hx]
      · intro h; exact (h (mem_univ _)).elim
      · intro x _ hx; rw [ket_apply]; simp [hx]
      · intro h; exact (h (mem_univ _)).elim
      · intro x _ hx; rw [ket_apply]; simp [hx]
      · intro h; exact (h (mem_univ _)).elim
    rw [hstep, hctr₁, contractLeft_smul_right, hctr₂, smul_smul]

/-- Partial contraction of a stabilizer state against a stabilizer bra yields a scalar multiple of
a stabilizer state. -/
theorem exists_smul_isStabilizerState_contractLeft
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {φ : QubitHilbert ι} {ψ : QubitHilbert (ι ⊕ κ)}
    (hφ : IsStabilizerState φ) (hψ : IsStabilizerState ψ) :
    ∃ (c : ℂ) (φ' : QubitHilbert κ), IsStabilizerState φ' ∧ contractLeft φ ψ = c • φ' := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let φ₁ : QubitHilbert (Fin (Fintype.card ι)) := reindexState e φ
  let ψ₁ : QubitHilbert (Fin (Fintype.card ι) ⊕ κ) :=
    reindexState (Equiv.sumCongr e (Equiv.refl κ)) ψ
  have hctr_eq : contractLeft φ ψ = contractLeft φ₁ ψ₁ := by
    ext y
    rw [contractLeft_apply, contractLeft_apply]
    refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (ZMod 2))) _ _ fun x ↦ ?_
    have hcomp1 : (Equiv.arrowCongr e (Equiv.refl (ZMod 2)) x) ∘ e = x := funext fun i ↦ by simp
    have hcomp2 : Sum.elim (Equiv.arrowCongr e (Equiv.refl (ZMod 2)) x) y ∘
        Equiv.sumCongr e (Equiv.refl κ) = Sum.elim x y := funext fun s ↦ by
      cases s with
      | inl i => simp
      | inr k => rfl
    simp only [φ₁, ψ₁, reindexState_apply, hcomp1, hcomp2]
  have hφ₁ : IsStabilizerState φ₁ := isStabilizerState_reindex e hφ
  have hψ₁ : IsStabilizerState ψ₁ := isStabilizerState_reindex _ hψ
  obtain ⟨D, hD, hDφ₁⟩ := exists_clifford_to_ketZero hφ₁
  have hctr_D : contractLeft φ₁ ψ₁ =
      contractLeft (ket 0) (Matrix.toEuclideanLin (tensorLeftGate D) ψ₁) := by
    rw [← hDφ₁, contractLeft_toEuclideanLin_unitary hD.mem_unitaryGroup]
  have hDψ₁ : IsStabilizerState (Matrix.toEuclideanLin (tensorLeftGate D) ψ₁) :=
    isStabilizerState_toEuclideanLin_of_clifford (isCliffordUnitary_tensorLeftGate hD) hψ₁
  rw [hctr_eq, hctr_D]
  exact exists_smul_isStabilizerState_contractLeft_ketZero_fin (Fintype.card ι) hDψ₁

end GeneralContraction

end Papers.arxiv_2106_07740

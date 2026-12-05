module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Jingquan Luo, Lvzhou Li,
   "Quantum Speedup and Limitations on Matroid Property Problems", arXiv:2111.12900,
   https://arxiv.org/abs/2111.12900. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12900.PavingAndSimpleMatroids
public import Papers.arxiv_2111_12900.QuantumTools

import Mathlib.Data.Finset.Powerset

/-!
# Quantum Query Lower Bounds for Matroid Property Problems (Section 3)

This module proves all quantum query lower bounds in Xiaowei Huang, Jingquan Luo, and Lvzhou Li,
*"Quantum Speedup and Limitations on Matroid Property Problems"* (`arXiv:2111.12900`), directly
in the `2^n`-bit independence-oracle model (`Cslib.Quantum.run` + `indepOracle`):

- **Theorem 3 (``)**:
  `girth_quantum_lower_bound` (`n ≥ 2`), `circuitCount_quantum_lower_bound` (`n ≥ 3`),
  `baseCount_quantum_lower_bound` (`n ≥ 2`), `flatCount_quantum_lower_bound` (`n ≥ 4`),
  `hyperplaneCount_quantum_lower_bound` (`n ≥ 4`), and the unified
  `calculation_problems_quantum_lower_bound` (`n ≥ 4`), proving
  `(1 - 2√(ε(1-ε))) √(choose n (n / 2)) ≤ 2 T`.
- **Theorem 4 (``)**:
  `uniform_quantum_lower_bound` (`n ≥ 2`) and `eulerian_quantum_lower_bound` (`n ≥ 3`), proving
  `Ω(√(choose n (n / 2)))` lower bounds for uniform and Eulerian matroid decision.
- **Theorem 8 (``)**:
  `paving_quantum_lower_bound` (`n ≥ 3`), proving
  `(1 - 2√(ε(1-ε))) √(choose n (n / 2) / n) ≤ 2 T`.
- **Theorem 9 lower bounds (``)**:
  `trivial_quantum_lower_bound` and `loopless_quantum_lower_bound` (`n ≥ 1`), proving
  `(1 - 2√(ε(1-ε))) √n ≤ 2 T`.
-/

public section

namespace Papers.arxiv_2111_12900

open Finset Cslib.Quantum

/-! ### Generic Adversary Reduction for `U_{r,n}` vs. `{A¹_{r,n}}` -/

section MinusOneReduction

private theorem computesMatroidFunc_to_withError {n : ℕ} {W β : Type*} [Fintype W] [DecidableEq β]
    {U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W} {ψ₀ : State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → β} {f : Matroid (Fin n) → β} {ε : ℝ}
    (h : ComputesMatroidFunc U ψ₀ T out f ε) :
    ComputesWithError U ψ₀ T out (fun M : Matroid (Fin n) => M.E = Set.univ) indepOracle f ε :=
  computesWithError_iff.mpr (computesMatroidFunc_iff.mp h)

private theorem decidesMatroidProp_to_func {n : ℕ} {W : Type*} [Fintype W]
    {U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W} {ψ₀ : State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → Bool} {P : Matroid (Fin n) → Prop} {ε : ℝ}
    (h : DecidesMatroidProp U ψ₀ T out P ε) :
    ComputesMatroidFunc U ψ₀ T out (propBool P) ε := by
  obtain ⟨hψ, hM⟩ := decidesMatroidProp_iff.mp h
  refine computesMatroidFunc_iff.mpr ⟨hψ, fun M hE => ?_⟩
  by_cases hP : P M
  · simpa only [(propBool_eq_true P M).mpr hP] using (hM M hE).1 hP
  · simpa only [(propBool_eq_false P M).mpr hP] using (hM M hE).2 hP

private theorem decidesMatroidProp_to_withError {n : ℕ} {W : Type*} [Fintype W]
    {U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W} {ψ₀ : State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → Bool} {P : Matroid (Fin n) → Prop} {ε : ℝ}
    (h : DecidesMatroidProp U ψ₀ T out P ε) :
    ComputesWithError U ψ₀ T out (fun M : Matroid (Fin n) => M.E = Set.univ) indepOracle
      (propBool P) ε :=
  computesMatroidFunc_to_withError (decidesMatroidProp_to_func h)

/-- If `indepOracle ∘ mkM` is injective, then `indepOracle` is injective on `s.image mkM`. -/
private theorem indepOracle_injOn_image {n : ℕ} {α : Type*} [DecidableEq (Matroid (Fin n))]
    {s : Finset α} {mkM : α → Matroid (Fin n)}
    (hinj : Function.Injective (fun x => indepOracle (mkM x))) :
    Set.InjOn indepOracle ((s.image mkM : Finset (Matroid (Fin n))) : Set (Matroid (Fin n))) := by
  intro M₁ hM₁ M₂ hM₂ heq
  obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hM₁)
  obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hM₂)
  exact congrArg mkM (hinj heq)

/-- Generic Ambainis adversary lower bound for any matroid function `f` that distinguishes
`U_{r,n}` from every `A¹_{r,n}` (`1 ≤ r < n`): any `T`-query quantum algorithm computing `f` with
error at most `ε ≤ 1/2` satisfies `(1 - 2√(ε(1-ε))) √(choose n r) ≤ 2 T`. -/
theorem minusOneBase_quantum_lower_bound {n r : ℕ} {W β : Type*} [Fintype W] [DecidableEq β]
    (hr1 : 1 ≤ r) (hrn : r < n)
    {U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W} {ψ₀ : State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → β} {f : Matroid (Fin n) → β} {ε : ℝ}
    (hcomp : ComputesMatroidFunc U ψ₀ T out f ε) (hε : 2 * ε ≤ 1)
    (hsep : ∀ (A : Finset (Fin n)) (hA : A.card = r),
      f (uniformMatroid n r) ≠ f (minusOneBaseMatroid n r A hA hr1 hrn)) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt (Nat.choose n r) ≤ 2 * T := by
  classical
  set P := Finset.powersetCard r (Finset.univ : Finset (Fin n))
  let mkM : {A // A ∈ P} → Matroid (Fin n) := fun x =>
    minusOneBaseMatroid n r x.1 (Finset.mem_powersetCard.mp x.2).2 hr1 hrn
  have hmkM_inj : Function.Injective (fun x : {A // A ∈ P} => indepOracle (mkM x)) := by
    intro ⟨A, hA⟩ ⟨B, hB⟩ heq
    have hAc : A.card = r := (Finset.mem_powersetCard.mp hA).2
    have hBc : B.card = r := (Finset.mem_powersetCard.mp hB).2
    have hne : indepOracle (uniformMatroid n r) (finsetEquivFin n A) ≠
        indepOracle (mkM ⟨A, hA⟩) (finsetEquivFin n A) := by
      rw [indepOracle_minusOneBaseMatroid_ne_iff hAc hr1 hrn, Equiv.symm_apply_apply]
    dsimp only at heq
    rw [heq] at hne
    have hAB := (indepOracle_minusOneBaseMatroid_ne_iff hBc hr1 hrn (finsetEquivFin n A)).mp hne
    rw [Equiv.symm_apply_apply] at hAB
    exact Subtype.ext hAB
  have hmkM_val_inj : Function.Injective mkM := fun x y h => hmkM_inj (congrArg indepOracle h)
  set Y : Finset (Matroid (Fin n)) := P.attach.image mkM
  have hY_card : Y.card = Nat.choose n r := by
    rw [Finset.card_image_of_injective _ hmkM_val_inj, Finset.card_attach,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (by rw [hY_card]; exact Nat.choose_pos hrn.le)
  have hY_dom : ∀ M ∈ Y, M.E = Set.univ := by
    intro M hM
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hM
    exact minusOneBaseMatroid_ground _ _ _
  have hY_sep : ∀ M ∈ Y, f (uniformMatroid n r) ≠ f M := by
    intro M hM
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hM
    exact hsep x.1 (Finset.mem_powersetCard.mp x.2).2
  have hY_inj : Set.InjOn indepOracle (Y : Set (Matroid (Fin n))) :=
    indepOracle_injOn_image hmkM_inj
  have hl : ∀ i : Fin (2 ^ n), #{M ∈ Y | indepOracle (uniformMatroid n r) i ≠ indepOracle M i} ≤
      1 := by
    intro i
    refine Finset.card_le_one.mpr fun M₁ hM₁ M₂ hM₂ => ?_
    obtain ⟨hM₁Y, hne₁⟩ := Finset.mem_filter.mp hM₁
    obtain ⟨hM₂Y, hne₂⟩ := Finset.mem_filter.mp hM₂
    obtain ⟨⟨A₁, hA₁⟩, _, rfl⟩ := Finset.mem_image.mp hM₁Y
    obtain ⟨⟨A₂, hA₂⟩, _, rfl⟩ := Finset.mem_image.mp hM₂Y
    have h1 := (indepOracle_minusOneBaseMatroid_ne_iff
      (Finset.mem_powersetCard.mp hA₁).2 hr1 hrn i).mp hne₁
    have h2 := (indepOracle_minusOneBaseMatroid_ne_iff
      (Finset.mem_powersetCard.mp hA₂).2 hr1 hrn i).mp hne₂
    have heqA : (⟨A₁, hA₁⟩ : {A // A ∈ P}) = ⟨A₂, hA₂⟩ := Subtype.ext (h1.symm.trans h2)
    exact congrArg mkM heqA
  have hres := ambainis_one_vs_many (computesMatroidFunc_to_withError hcomp) hε
    (uniformMatroid n r) (uniformMatroid_ground n r) Y hY_ne hY_dom hY_sep hY_inj hl
  rw [hY_card] at hres
  simpa only [Nat.cast_one, Real.sqrt_one, mul_one] using hres

end MinusOneReduction

/-! ### Section 3.1: Theorem 3 (Calculation Problems Lower Bounds) -/

section Theorem3

/-- **Theorem 3 (Girth)** (`main.tex`, Section 3.1, ``):
computing `matroidGirth` on `Fin n` (`n ≥ 2`) with error `ε ≤ 1/2` requires
`(1 - 2√(ε(1-ε))) √(choose n (n / 2)) ≤ 2 T` independence-oracle queries. -/
theorem girth_quantum_lower_bound {n : ℕ} {W : Type*} [Fintype W] (hn : 2 ≤ n)
    {U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W} {ψ₀ : State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → ℕ∞} {ε : ℝ}
    (hcomp : ComputesMatroidFunc U ψ₀ T out matroidGirth ε) (hε : 2 * ε ≤ 1) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt (Nat.choose n (n / 2)) ≤ 2 * T := by
  refine minusOneBase_quantum_lower_bound (r := n / 2) (by omega) (by omega) hcomp hε ?_
  intro A hA heq
  rw [uniformMatroid_girth (by omega), minusOneBaseMatroid_girth hA (by omega) (by omega)] at heq
  have hnat : n / 2 + 1 = n / 2 := Nat.cast_injective heq
  omega

/-- **Theorem 3 (Number of circuits)**
(`main.tex`, Section 3.1, ``):
computing `circuitCount` on `Fin n` (`n ≥ 3`) with error `ε ≤ 1/2` requires
`(1 - 2√(ε(1-ε))) √(choose n (n / 2)) ≤ 2 T` independence-oracle queries. -/
theorem circuitCount_quantum_lower_bound {n : ℕ} {W : Type*} [Fintype W] (hn : 3 ≤ n)
    {U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W} {ψ₀ : State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → ℕ} {ε : ℝ}
    (hcomp : ComputesMatroidFunc U ψ₀ T out circuitCount ε) (hε : 2 * ε ≤ 1) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt (Nat.choose n (n / 2)) ≤ 2 * T := by
  refine minusOneBase_quantum_lower_bound (r := n / 2) (by omega) (by omega) hcomp hε ?_
  intro A hA
  exact (minusOneBaseMatroid_circuitCount_lt hA (by omega) (by omega)).ne'

/-- **Theorem 3 (Number of bases)**
(`main.tex`, Section 3.1, ``):
computing `baseCount` on `Fin n` (`n ≥ 2`) with error `ε ≤ 1/2` requires
`(1 - 2√(ε(1-ε))) √(choose n (n / 2)) ≤ 2 T` independence-oracle queries. -/
theorem baseCount_quantum_lower_bound {n : ℕ} {W : Type*} [Fintype W] (hn : 2 ≤ n)
    {U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W} {ψ₀ : State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → ℕ} {ε : ℝ}
    (hcomp : ComputesMatroidFunc U ψ₀ T out baseCount ε) (hε : 2 * ε ≤ 1) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt (Nat.choose n (n / 2)) ≤ 2 * T := by
  refine minusOneBase_quantum_lower_bound (r := n / 2) (by omega) (by omega) hcomp hε ?_
  intro A hA heq
  rw [uniformMatroid_baseCount (by omega), minusOneBaseMatroid_baseCount hA (by omega) (by omega)]
    at heq
  have hpos : 0 < Nat.choose n (n / 2) := Nat.choose_pos (by omega)
  omega

/-- **Theorem 3 (Number of flats)**
(`main.tex`, Section 3.1, ``):
computing `flatCount` on `Fin n` (`n ≥ 4`) with error `ε ≤ 1/2` requires
`(1 - 2√(ε(1-ε))) √(choose n (n / 2)) ≤ 2 T` independence-oracle queries. -/
theorem flatCount_quantum_lower_bound {n : ℕ} {W : Type*} [Fintype W] (hn : 4 ≤ n)
    {U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W} {ψ₀ : State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → ℕ} {ε : ℝ}
    (hcomp : ComputesMatroidFunc U ψ₀ T out flatCount ε) (hε : 2 * ε ≤ 1) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt (Nat.choose n (n / 2)) ≤ 2 * T := by
  refine minusOneBase_quantum_lower_bound (r := n / 2) (by omega) (by omega) hcomp hε ?_
  intro A hA
  exact (minusOneBaseMatroid_flatCount_lt hA (by omega) (by omega)).ne'

/-- **Theorem 3 (Number of hyperplanes)**
(`main.tex`, Section 3.1, ``):
computing `hyperplaneCount` on `Fin n` (`n ≥ 4`) with error `ε ≤ 1/2` requires
`(1 - 2√(ε(1-ε))) √(choose n (n / 2)) ≤ 2 T` independence-oracle queries. -/
theorem hyperplaneCount_quantum_lower_bound {n : ℕ} {W : Type*} [Fintype W] (hn : 4 ≤ n)
    {U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W} {ψ₀ : State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → ℕ} {ε : ℝ}
    (hcomp : ComputesMatroidFunc U ψ₀ T out hyperplaneCount ε) (hε : 2 * ε ≤ 1) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt (Nat.choose n (n / 2)) ≤ 2 * T := by
  refine minusOneBase_quantum_lower_bound (r := n / 2) (by omega) (by omega) hcomp hε ?_
  intro A hA
  exact (minusOneBaseMatroid_hyperplaneCount_lt hA (by omega) (by omega)).ne'

/-- **Theorem 3 (Size of the largest hyperplane)**
(`main.tex`, Section 3.1, proof of ``):
computing `maxHyperplaneSize` on `Fin n` (`n ≥ 2`) with error `ε ≤ 1/2` requires
`(1 - 2√(ε(1-ε))) √(choose n (n / 2)) ≤ 2 T` independence-oracle queries. -/
theorem maxHyperplaneSize_quantum_lower_bound {n : ℕ} {W : Type*} [Fintype W] (hn : 2 ≤ n)
    {U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W} {ψ₀ : State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → ℕ} {ε : ℝ}
    (hcomp : ComputesMatroidFunc U ψ₀ T out maxHyperplaneSize ε) (hε : 2 * ε ≤ 1) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt (Nat.choose n (n / 2)) ≤ 2 * T := by
  refine minusOneBase_quantum_lower_bound (r := n / 2) (by omega) (by omega) hcomp hε ?_
  intro A hA heq
  rw [uniformMatroid_maxHyperplaneSize (by omega) (by omega),
    minusOneBaseMatroid_maxHyperplaneSize hA (by omega) (by omega)] at heq
  omega

end Theorem3

/-! ### Section 3.1: Theorem 4 (Uniform and Eulerian Decision Lower Bounds) -/

section Theorem4

/-- **Theorem 4 (Uniform matroid decision lower bound)**
(`main.tex`, Section 3.1, ``):
deciding `IsUniformMatroid` on `Fin n` (`n ≥ 2`) with error `ε ≤ 1/2` requires
`(1 - 2√(ε(1-ε))) √(choose n (n / 2)) ≤ 2 T` independence-oracle queries. -/
theorem uniform_quantum_lower_bound {n : ℕ} {W : Type*} [Fintype W] (hn : 2 ≤ n)
    {U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W} {ψ₀ : State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → Bool} {ε : ℝ}
    (hcomp : DecidesMatroidProp U ψ₀ T out IsUniformMatroid ε) (hε : 2 * ε ≤ 1) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt (Nat.choose n (n / 2)) ≤ 2 * T := by
  refine minusOneBase_quantum_lower_bound (r := n / 2) (by omega) (by omega)
    (decidesMatroidProp_to_func hcomp) hε ?_
  intro A hA heq
  have ht : propBool IsUniformMatroid (uniformMatroid n (n / 2)) = true :=
    (propBool_eq_true _ _).mpr (uniformMatroid_isUniform n (n / 2))
  have hf : propBool IsUniformMatroid (minusOneBaseMatroid n (n / 2) A hA (by omega) (by omega)) =
      false :=
    (propBool_eq_false _ _).mpr (minusOneBaseMatroid_not_uniform hA (by omega) (by omega))
  rw [ht, hf] at heq
  exact Bool.noConfusion heq

/-- **Theorem 4 (Eulerian matroid decision lower bound)**
(`main.tex`, Section 3.1, ``):
deciding `IsEulerianMatroid` on `Fin n` (`n ≥ 3`) with error `ε ≤ 1/2` requires
`(1 - 2√(ε(1-ε))) √((choose n (n / 2) : ℝ) / 2) ≤ 2 T` independence-oracle queries. -/
theorem eulerian_quantum_lower_bound {n : ℕ} {W : Type*} [Fintype W] (hn : 3 ≤ n)
    {U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W} {ψ₀ : State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → Bool} {ε : ℝ}
    (hcomp : DecidesMatroidProp U ψ₀ T out IsEulerianMatroid ε) (hε : 2 * ε ≤ 1) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt ((Nat.choose n (n / 2) : ℝ) / 2) ≤ 2 * T := by
  classical
  by_cases hodd : n % 2 = 1
  · have hstep : (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt (Nat.choose n (n / 2)) ≤ 2 * T := by
      refine minusOneBase_quantum_lower_bound (r := n / 2) (by omega) (by omega)
        (decidesMatroidProp_to_func hcomp) hε ?_
      intro A hA heq
      have hf : propBool IsEulerianMatroid (uniformMatroid n (n / 2)) = false :=
        (propBool_eq_false _ _).mpr (uniformMatroid_not_eulerian hn)
      have ht : propBool IsEulerianMatroid
          (minusOneBaseMatroid n (n / 2) A hA (by omega) (by omega)) = true :=
        (propBool_eq_true _ _).mpr (minusOneBaseMatroid_isEulerian_of_odd hA (by omega) (by omega))
      rw [hf, ht] at heq
      exact Bool.noConfusion heq
    have hnonneg : 0 ≤ 1 - 2 * Real.sqrt (ε * (1 - ε)) := by
      have hhalf : Real.sqrt (ε * (1 - ε)) ≤ 1 / 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (2 * ε - 1)]⟩
      linarith
    have hle : Real.sqrt ((Nat.choose n (n / 2) : ℝ) / 2) ≤ Real.sqrt (Nat.choose n (n / 2)) :=
      Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.choose n (n / 2))])
    exact (mul_le_mul_of_nonneg_left hle hnonneg).trans hstep
  · have heven : n = 2 * (n / 2) := by omega
    have hr2 : 2 ≤ n / 2 := by omega
    set e0 : Fin n := ⟨0, by omega⟩
    set P := Finset.powersetCard (n / 2) (Finset.univ : Finset (Fin n))
    set Phalf := P.filter fun A => e0 ∈ A
    have h2card : 2 * Phalf.card = Nat.choose n (n / 2) := by
      have hpart : Phalf.card + (P \ Phalf).card = P.card := by
        rw [add_comm]
        exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      have hbij : Phalf.card = (P \ Phalf).card := by
        refine Finset.card_bij (fun A _ => Finset.univ \ A) ?_ ?_ ?_
        · intro A hA
          obtain ⟨hAP, h0A⟩ := Finset.mem_filter.mp hA
          have hAc : A.card = n / 2 := (Finset.mem_powersetCard.mp hAP).2
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, hAc]
            omega
          · simp [Phalf, h0A]
        · intro A₁ _ A₂ _ heq
          have h1 : Finset.univ \ (Finset.univ \ A₁) = A₁ := by
            ext x; simp
          have h2 : Finset.univ \ (Finset.univ \ A₂) = A₂ := by
            ext x; simp
          rw [← h1, ← h2, heq]
        · intro B hB
          obtain ⟨hBP, hBnot⟩ := Finset.mem_sdiff.mp hB
          have h0B : e0 ∉ B := fun h => hBnot (Finset.mem_filter.mpr ⟨hBP, h⟩)
          have hBc : B.card = n / 2 := (Finset.mem_powersetCard.mp hBP).2
          refine ⟨Finset.univ \ B, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
          · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, hBc]
            omega
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0B⟩
          · ext x; simp
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hpart
      omega
    let mkM : {A // A ∈ Phalf} → Matroid (Fin n) := fun x =>
      minusTwoBaseMatroid n (n / 2) x.1
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp x.2).1).2 heven hr2
    have hmkM_inj : Function.Injective (fun x : {A // A ∈ Phalf} => indepOracle (mkM x)) := by
      intro ⟨A, hA⟩ ⟨B, hB⟩ heq
      have hAc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
      have hBc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
      have h0A : e0 ∈ A := (Finset.mem_filter.mp hA).2
      have h0B : e0 ∈ B := (Finset.mem_filter.mp hB).2
      have hne : indepOracle (uniformMatroid n (n / 2)) (finsetEquivFin n A) ≠
          indepOracle (mkM ⟨A, hA⟩) (finsetEquivFin n A) := by
        rw [indepOracle_minusTwoBaseMatroid_ne_iff hAc heven hr2, Equiv.symm_apply_apply]
        exact Or.inl rfl
      dsimp only at heq
      rw [heq] at hne
      have hor := (indepOracle_minusTwoBaseMatroid_ne_iff hBc heven hr2 (finsetEquivFin n A)).mp hne
      rw [Equiv.symm_apply_apply] at hor
      rcases hor with hAB | hABc
      · exact Subtype.ext hAB
      · exfalso
        have : e0 ∈ Finset.univ \ B := hABc ▸ h0A
        exact (Finset.mem_sdiff.mp this).2 h0B
    have hmkM_val_inj : Function.Injective mkM := fun x y h => hmkM_inj (congrArg indepOracle h)
    set Y : Finset (Matroid (Fin n)) := Phalf.attach.image mkM
    have hY_card : Y.card = Phalf.card := by
      rw [Finset.card_image_of_injective _ hmkM_val_inj, Finset.card_attach]
    have hY_ne : Y.Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [hY_card]
      have hpos : 0 < Nat.choose n (n / 2) := Nat.choose_pos (by omega)
      omega
    have hY_dom : ∀ M ∈ Y, M.E = Set.univ := by
      intro M hM
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hM
      exact minusTwoBaseMatroid_ground _ _ _
    have hY_sep : ∀ M ∈ Y,
        propBool IsEulerianMatroid (uniformMatroid n (n / 2)) ≠ propBool IsEulerianMatroid M := by
      intro M hM heq
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hM
      have hf : propBool IsEulerianMatroid (uniformMatroid n (n / 2)) = false :=
        (propBool_eq_false _ _).mpr (uniformMatroid_not_eulerian hn)
      have ht : propBool IsEulerianMatroid (mkM x) = true :=
        (propBool_eq_true _ _).mpr (minusTwoBaseMatroid_isEulerian _ _ _)
      rw [hf, ht] at heq
      exact Bool.noConfusion heq
    have hY_inj : Set.InjOn indepOracle (Y : Set (Matroid (Fin n))) :=
      indepOracle_injOn_image hmkM_inj
    have hl : ∀ i : Fin (2 ^ n),
        #{M ∈ Y | indepOracle (uniformMatroid n (n / 2)) i ≠ indepOracle M i} ≤ 1 := by
      intro i
      refine Finset.card_le_one.mpr fun M₁ hM₁ M₂ hM₂ => ?_
      obtain ⟨hM₁Y, hne₁⟩ := Finset.mem_filter.mp hM₁
      obtain ⟨hM₂Y, hne₂⟩ := Finset.mem_filter.mp hM₂
      obtain ⟨⟨A₁, hA₁⟩, _, rfl⟩ := Finset.mem_image.mp hM₁Y
      obtain ⟨⟨A₂, hA₂⟩, _, rfl⟩ := Finset.mem_image.mp hM₂Y
      have h0₁ : e0 ∈ A₁ := (Finset.mem_filter.mp hA₁).2
      have h0₂ : e0 ∈ A₂ := (Finset.mem_filter.mp hA₂).2
      have h1 := (indepOracle_minusTwoBaseMatroid_ne_iff
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA₁).1).2 heven hr2 i).mp hne₁
      have h2 := (indepOracle_minusTwoBaseMatroid_ne_iff
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA₂).1).2 heven hr2 i).mp hne₂
      set S := (finsetEquivFin n).symm i
      have hAeq : A₁ = A₂ := by
        rcases h1 with hS1 | hS1 <;> rcases h2 with hS2 | hS2
        · exact hS1.symm.trans hS2
        · exfalso; have : e0 ∈ Finset.univ \ A₂ := hS2 ▸ hS1 ▸ h0₁
          exact (Finset.mem_sdiff.mp this).2 h0₂
        · exfalso; have : e0 ∈ Finset.univ \ A₁ := hS1 ▸ hS2 ▸ h0₂
          exact (Finset.mem_sdiff.mp this).2 h0₁
        · have hcompl : Finset.univ \ A₁ = Finset.univ \ A₂ := hS1.symm.trans hS2
          have hu1 : Finset.univ \ (Finset.univ \ A₁) = A₁ := by ext x; simp
          have hu2 : Finset.univ \ (Finset.univ \ A₂) = A₂ := by ext x; simp
          rw [← hu1, ← hu2, hcompl]
      exact congrArg mkM (Subtype.ext hAeq)
    have hres := ambainis_one_vs_many (decidesMatroidProp_to_withError hcomp) hε
      (uniformMatroid n (n / 2)) (uniformMatroid_ground n (n / 2)) Y hY_ne hY_dom hY_sep hY_inj hl
    have hcard_real : (Y.card : ℝ) = (Nat.choose n (n / 2) : ℝ) / 2 := by
      rw [hY_card]
      have h2r : (2 : ℝ) * (Phalf.card : ℝ) = (Nat.choose n (n / 2) : ℝ) := by
        exact_mod_cast h2card
      linarith
    rw [hcard_real] at hres
    simpa only [Nat.cast_one, Real.sqrt_one, mul_one] using hres

end Theorem4

/-! ### Section 3.4: Theorem 8 (Paving Matroid Decision Lower Bound) -/

section Theorem8

/-- **Theorem 8 (Paving matroid decision lower bound)**
(`main.tex`, Section 3.4, ``):
deciding `Matroid.IsPaving` on `Fin n` (`n ≥ 3`) with error `ε ≤ 1/2` requires
`(1 - 2√(ε(1-ε))) √((choose n (n / 2) : ℝ) / n) ≤ 2 T` independence-oracle queries. -/
theorem paving_quantum_lower_bound {n : ℕ} {W : Type*} [Fintype W] (hn : 3 ≤ n)
    {U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W} {ψ₀ : State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → Bool} {ε : ℝ}
    (hcomp : DecidesMatroidProp U ψ₀ T out Matroid.IsPaving ε) (hε : 2 * ε ≤ 1) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt ((Nat.choose n (n / 2) : ℝ) / n) ≤ 2 * T := by
  classical
  set r := n / 2 + 1
  have hr2 : 2 ≤ r := by omega
  have hrn : r < n := by omega
  have hr1eq : r - 1 = n / 2 := by omega
  set P := Finset.powersetCard (r - 1) (Finset.univ : Finset (Fin n))
  let mkM : {A // A ∈ P} → Matroid (Fin n) := fun x =>
    nonPavingMatroid n r x.1 (Finset.mem_powersetCard.mp x.2).2 hr2 hrn
  have hmkM_inj : Function.Injective (fun x : {A // A ∈ P} => indepOracle (mkM x)) := by
    intro ⟨A, hA⟩ ⟨B, hB⟩ heq
    have hAc : A.card = r - 1 := (Finset.mem_powersetCard.mp hA).2
    have hBc : B.card = r - 1 := (Finset.mem_powersetCard.mp hB).2
    have hne : indepOracle (uniformMatroid n r) (finsetEquivFin n A) ≠
        indepOracle (mkM ⟨A, hA⟩) (finsetEquivFin n A) := by
      rw [indepOracle_nonPavingMatroid_ne_iff hAc hr2 hrn, Equiv.symm_apply_apply]
      exact ⟨Finset.Subset.refl A, by omega⟩
    dsimp only at heq
    rw [heq] at hne
    have hBA := ((indepOracle_nonPavingMatroid_ne_iff hBc hr2 hrn (finsetEquivFin n A)).mp hne).1
    rw [Equiv.symm_apply_apply] at hBA
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hBA (by omega)).symm
  have hmkM_val_inj : Function.Injective mkM := fun x y h => hmkM_inj (congrArg indepOracle h)
  set Y : Finset (Matroid (Fin n)) := P.attach.image mkM
  have hY_card : Y.card = Nat.choose n (n / 2) := by
    rw [Finset.card_image_of_injective _ hmkM_val_inj, Finset.card_attach,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hr1eq]
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (by rw [hY_card]; exact Nat.choose_pos (by omega))
  have hY_dom : ∀ M ∈ Y, M.E = Set.univ := by
    intro M hM
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hM
    exact nonPavingMatroid_ground _ _ _
  have hY_sep : ∀ M ∈ Y,
      propBool Matroid.IsPaving (uniformMatroid n r) ≠ propBool Matroid.IsPaving M := by
    intro M hM heq
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hM
    have ht : propBool Matroid.IsPaving (uniformMatroid n r) = true :=
      (propBool_eq_true _ _).mpr (uniformMatroid_isPaving n r)
    have hf : propBool Matroid.IsPaving (mkM x) = false :=
      (propBool_eq_false _ _).mpr (nonPavingMatroid_not_isPaving _ _ _)
    rw [ht, hf] at heq
    exact Bool.noConfusion heq
  have hY_inj : Set.InjOn indepOracle (Y : Set (Matroid (Fin n))) :=
    indepOracle_injOn_image hmkM_inj
  have hl : ∀ i : Fin (2 ^ n), #{M ∈ Y | indepOracle (uniformMatroid n r) i ≠ indepOracle M i} ≤
      r := by
    intro i
    set S := (finsetEquivFin n).symm i
    by_cases hSr : S.card ≤ r
    · refine le_trans (Finset.card_le_card_of_injOn (f := fun M =>
          if h : ∃ x : {A // A ∈ P}, mkM x = M then h.choose.1 else ∅)
        (t := Finset.powersetCard (r - 1) S) ?_ ?_) ?_
      · intro M hM
        obtain ⟨hMY, hne⟩ := Finset.mem_filter.mp hM
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hMY
        have hex : ∃ x' : {A // A ∈ P}, mkM x' = mkM x := ⟨x, rfl⟩
        have hch : hex.choose = x := hmkM_val_inj hex.choose_spec
        simp only [Finset.mem_coe, hex, ↓reduceDIte, hch, Finset.mem_powersetCard]
        have hAS := ((indepOracle_nonPavingMatroid_ne_iff
          (Finset.mem_powersetCard.mp x.2).2 hr2 hrn i).mp hne).1
        exact ⟨hAS, (Finset.mem_powersetCard.mp x.2).2⟩
      · intro M₁ hM₁ M₂ hM₂ heq
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hM₁)).1
        obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hM₂)).1
        have hex₁ : ∃ x' : {A // A ∈ P}, mkM x' = mkM x₁ := ⟨x₁, rfl⟩
        have hex₂ : ∃ x' : {A // A ∈ P}, mkM x' = mkM x₂ := ⟨x₂, rfl⟩
        have hc₁ : hex₁.choose = x₁ := hmkM_val_inj hex₁.choose_spec
        have hc₂ : hex₂.choose = x₂ := hmkM_val_inj hex₂.choose_spec
        simp only [hex₁, hex₂, ↓reduceDIte, hc₁, hc₂] at heq
        exact congrArg mkM (Subtype.ext heq)
      · rw [Finset.card_powersetCard]
        by_cases hSeq : S.card = r
        · rw [hSeq]
          have hch : Nat.choose r (r - 1) = r := by
            have := Nat.choose_symm (by omega : r - 1 ≤ r)
            rw [show r - (r - 1) = 1 by omega] at this
            simpa using this.symm
          exact hch.le
        · by_cases hSeq1 : S.card = r - 1
          · rw [hSeq1, Nat.choose_self]; omega
          · rw [Nat.choose_eq_zero_of_lt (by omega : S.card < r - 1)]; omega
    · have hemp : (Y.filter fun M => indepOracle (uniformMatroid n r) i ≠ indepOracle M i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro M hM
        obtain ⟨hMY, hne⟩ := Finset.mem_filter.mp hM
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hMY
        exact hSr ((indepOracle_nonPavingMatroid_ne_iff
          (Finset.mem_powersetCard.mp x.2).2 hr2 hrn i).mp hne).2
      rw [hemp, Finset.card_empty]
      omega
  have hres := ambainis_one_vs_many (decidesMatroidProp_to_withError hcomp) hε
    (uniformMatroid n r) (uniformMatroid_ground n r) Y hY_ne hY_dom hY_sep hY_inj hl
  rw [hY_card] at hres
  have hr_le_n : (r : ℝ) ≤ n := by exact_mod_cast hrn.le
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hstep : (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt (Nat.choose n (n / 2)) ≤
      2 * T * Real.sqrt n := by
    calc
      (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt (Nat.choose n (n / 2))
          ≤ 2 * T * Real.sqrt r := hres
      _ ≤ 2 * T * Real.sqrt n := by
          gcongr
  rw [Real.sqrt_div (Nat.cast_nonneg _), mul_div_assoc', div_le_iff₀ hsqrt_n_pos]
  exact hstep

end Theorem8

/-! ### Section 3.5: Theorem 9 Lower Bounds (Trivial and Loopless Decision) -/

section Theorem9LowerBounds

/-- **Theorem 9 (Trivial matroid decision lower bound)**
(`main.tex`, Section 3.5, ``):
deciding `IsTrivialMatroid` on `Fin n` (`n ≥ 1`) with error `ε ≤ 1/2` requires
`(1 - 2√(ε(1-ε))) √n ≤ 2 T` independence-oracle queries. -/
theorem trivial_quantum_lower_bound {n : ℕ} {W : Type*} [Fintype W] (hn : 1 ≤ n)
    {U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W} {ψ₀ : State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → Bool} {ε : ℝ}
    (hcomp : DecidesMatroidProp U ψ₀ T out IsTrivialMatroid ε) (hε : 2 * ε ≤ 1) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt n ≤ 2 * T := by
  classical
  have hinj_ora : Function.Injective (fun e : Fin n => indepOracle (singletonBaseMatroid e)) := by
    intro e₁ e₂ heq
    have hne : indepOracle (Matroid.loopyOn (Set.univ : Set (Fin n))) (finsetEquivFin n {e₁}) ≠
        indepOracle (singletonBaseMatroid e₁) (finsetEquivFin n {e₁}) := by
      rw [indepOracle_singletonBaseMatroid_ne_iff, Equiv.symm_apply_apply]
    dsimp only at heq
    rw [heq, indepOracle_singletonBaseMatroid_ne_iff, Equiv.symm_apply_apply] at hne
    exact Finset.singleton_injective hne
  have hinj_mat : Function.Injective (singletonBaseMatroid (n := n)) :=
    fun e₁ e₂ h => hinj_ora (congrArg indepOracle h)
  set Y : Finset (Matroid (Fin n)) := Finset.univ.image singletonBaseMatroid
  have hY_card : Y.card = n := by
    rw [Finset.card_image_of_injective _ hinj_mat, Finset.card_univ, Fintype.card_fin]
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (by rw [hY_card]; omega)
  have hY_dom : ∀ M ∈ Y, M.E = Set.univ := by
    intro M hM
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hM
    exact singletonBaseMatroid_ground e
  have hY_sep : ∀ M ∈ Y,
      propBool IsTrivialMatroid (Matroid.loopyOn (Set.univ : Set (Fin n))) ≠
        propBool IsTrivialMatroid M := by
    intro M hM heq
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hM
    have ht : propBool IsTrivialMatroid (Matroid.loopyOn (Set.univ : Set (Fin n))) = true :=
      (propBool_eq_true _ _).mpr (isTrivialMatroid_iff_eq_loopyOn.mpr (by simp))
    have hf : propBool IsTrivialMatroid (singletonBaseMatroid e) = false :=
      (propBool_eq_false _ _).mpr (singletonBaseMatroid_not_trivial e)
    rw [ht, hf] at heq
    exact Bool.noConfusion heq
  have hY_inj : Set.InjOn indepOracle (Y : Set (Matroid (Fin n))) := by
    intro M₁ hM₁ M₂ hM₂ heq
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hM₁)
    obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hM₂)
    exact congrArg singletonBaseMatroid (hinj_ora heq)
  have hl : ∀ i : Fin (2 ^ n),
      #{M ∈ Y | indepOracle (Matroid.loopyOn (Set.univ : Set (Fin n))) i ≠ indepOracle M i} ≤
        1 := by
    intro i
    refine Finset.card_le_one.mpr fun M₁ hM₁ M₂ hM₂ => ?_
    obtain ⟨hM₁Y, hne₁⟩ := Finset.mem_filter.mp hM₁
    obtain ⟨hM₂Y, hne₂⟩ := Finset.mem_filter.mp hM₂
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hM₁Y
    obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp hM₂Y
    have h1 := (indepOracle_singletonBaseMatroid_ne_iff e₁ i).mp hne₁
    have h2 := (indepOracle_singletonBaseMatroid_ne_iff e₂ i).mp hne₂
    exact congrArg singletonBaseMatroid (Finset.singleton_injective (h1.symm.trans h2))
  have hres := ambainis_one_vs_many (decidesMatroidProp_to_withError hcomp) hε
    (Matroid.loopyOn (Set.univ : Set (Fin n))) (Matroid.loopyOn_ground Set.univ)
    Y hY_ne hY_dom hY_sep hY_inj hl
  rw [hY_card] at hres
  simpa only [Nat.cast_one, Real.sqrt_one, mul_one] using hres

/-- **Theorem 9 (Loopless matroid decision lower bound)**
(`main.tex`, Section 3.5, ``):
deciding `Matroid.Loopless` on `Fin n` (`n ≥ 1`) with error `ε ≤ 1/2` requires
`(1 - 2√(ε(1-ε))) √n ≤ 2 T` independence-oracle queries. -/
theorem loopless_quantum_lower_bound {n : ℕ} {W : Type*} [Fintype W] (hn : 1 ≤ n)
    {U : ℕ → State (2 ^ n) W →ₗᵢ[ℂ] State (2 ^ n) W} {ψ₀ : State (2 ^ n) W} {T : ℕ}
    {out : Fin (2 ^ n) × Bool × W → Bool} {ε : ℝ}
    (hcomp : DecidesMatroidProp U ψ₀ T out Matroid.Loopless ε) (hε : 2 * ε ≤ 1) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt n ≤ 2 * T := by
  classical
  have hinj_ora :
      Function.Injective (fun e : Fin n => indepOracle (singleLoopRankOneMatroid e)) := by
    intro e₁ e₂ heq
    have hne : indepOracle (uniformMatroid n 1) (finsetEquivFin n {e₁}) ≠
        indepOracle (singleLoopRankOneMatroid e₁) (finsetEquivFin n {e₁}) := by
      rw [indepOracle_singleLoopRankOneMatroid_ne_iff, Equiv.symm_apply_apply]
    dsimp only at heq
    rw [heq, indepOracle_singleLoopRankOneMatroid_ne_iff, Equiv.symm_apply_apply] at hne
    exact Finset.singleton_injective hne
  have hinj_mat : Function.Injective (singleLoopRankOneMatroid (n := n)) :=
    fun e₁ e₂ h => hinj_ora (congrArg indepOracle h)
  set Y : Finset (Matroid (Fin n)) := Finset.univ.image singleLoopRankOneMatroid
  have hY_card : Y.card = n := by
    rw [Finset.card_image_of_injective _ hinj_mat, Finset.card_univ, Fintype.card_fin]
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (by rw [hY_card]; omega)
  have hY_dom : ∀ M ∈ Y, M.E = Set.univ := by
    intro M hM
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hM
    exact singleLoopRankOneMatroid_ground e
  have hY_sep : ∀ M ∈ Y,
      propBool Matroid.Loopless (uniformMatroid n 1) ≠ propBool Matroid.Loopless M := by
    intro M hM heq
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hM
    have ht : propBool Matroid.Loopless (uniformMatroid n 1) = true :=
      (propBool_eq_true _ _).mpr (uniformMatroid_one_loopless n)
    have hf : propBool Matroid.Loopless (singleLoopRankOneMatroid e) = false :=
      (propBool_eq_false _ _).mpr (singleLoopRankOneMatroid_not_loopless e)
    rw [ht, hf] at heq
    exact Bool.noConfusion heq
  have hY_inj : Set.InjOn indepOracle (Y : Set (Matroid (Fin n))) := by
    intro M₁ hM₁ M₂ hM₂ heq
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hM₁)
    obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hM₂)
    exact congrArg singleLoopRankOneMatroid (hinj_ora heq)
  have hl : ∀ i : Fin (2 ^ n),
      #{M ∈ Y | indepOracle (uniformMatroid n 1) i ≠ indepOracle M i} ≤ 1 := by
    intro i
    refine Finset.card_le_one.mpr fun M₁ hM₁ M₂ hM₂ => ?_
    obtain ⟨hM₁Y, hne₁⟩ := Finset.mem_filter.mp hM₁
    obtain ⟨hM₂Y, hne₂⟩ := Finset.mem_filter.mp hM₂
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hM₁Y
    obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp hM₂Y
    have h1 := (indepOracle_singleLoopRankOneMatroid_ne_iff e₁ i).mp hne₁
    have h2 := (indepOracle_singleLoopRankOneMatroid_ne_iff e₂ i).mp hne₂
    exact congrArg singleLoopRankOneMatroid (Finset.singleton_injective (h1.symm.trans h2))
  have hres := ambainis_one_vs_many (decidesMatroidProp_to_withError hcomp) hε
    (uniformMatroid n 1) (uniformMatroid_ground n 1) Y hY_ne hY_dom hY_sep hY_inj hl
  rw [hY_card] at hres
  simpa only [Nat.cast_one, Real.sqrt_one, mul_one] using hres

end Theorem9LowerBounds

end Papers.arxiv_2111_12900

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, Neil Thapen, Iddo Tzameret,
   "First-Order Reasoning and Efficient Semi-Algebraic Proofs", arXiv:2105.07531,
   https://arxiv.org/abs/2105.07531, DOI: https://doi.org/10.1016/j.apal.2024.103496. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07531.LagrangeInterpolation

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Translation of $\mathsf{LKR}$, $\mathsf{TPC}_{\mathcal{R}}$, and $\mathsf{TSoS}$ into Proofs

This module formalizes Section 6.2 (`BA-SoS-full-version.tex:2169-2620`) and the forward direction
of Section 8 (`3058-3118`) of *First-Order Reasoning and Efficient Semi-Algebraic Proofs*
(`arXiv:2105.07531`) by Fedor Part, Neil Thapen, and Iddo Tzameret:
* the antecedent and succedent equation-set translations `transAntecedent` ($\langle \Gamma
  \rangle_\alpha^L$) and `transSuccedent` ($\langle \Delta \rangle_\alpha^R$);
* **Theorem `thm:transLKR`** and **Theorem `thm:transTPC`** in both sharp regimes:
  (a) for ring-quantifier-free derivations (`LKRNoRingQDerivable R` / `TPCNoRingQProvable R`) over
  **any** field `R` (`[Field R]`, finite or infinite); and
  (b) for arbitrary $\Phi_=^{\mathcal{R}}$ formulas and derivations (`LKRDerivable R` /
  `TPCProvable R`) over **any infinite field** `R` (`[Field R] [Infinite R]`);
* the **Section 8 forward translation** (`transLKSos`, `transTSoS_pcPlus`, `transTSoS_sosBool`)
  translating $\mathsf{TSoS}$ refutations into constant-degree $\mathsf{PC}^{+}$ and
  $\mathsf{SoS + Bool}$ refutations via Theorem `thm:pcPSoSsim` (`sosBool_retrieve_refutation`).

All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.transAntecedent`, `Papers.arxiv_2105_07531.transSuccedent`:
  sequent translations $\langle \Gamma \rangle_\alpha^L$ and $\langle \Delta \rangle_\alpha^R$.

## Main results

* `Papers.arxiv_2105_07531.transLKR_noRingQ`,
  `Papers.arxiv_2105_07531.transLKR_field_infinite`: Theorem `thm:transLKR`.
* `Papers.arxiv_2105_07531.transTPC_noRingQ`,
  `Papers.arxiv_2105_07531.transTPC_field_infinite`: Theorem `thm:transTPC`.
* `Papers.arxiv_2105_07531.transLKSos`, `Papers.arxiv_2105_07531.transTSoS_pcPlus`,
  `Papers.arxiv_2105_07531.transTSoS_sosBool`: Section 8 forward translation.
-/

public section

namespace Papers.arxiv_2105_07531

open MvPolynomial

/-! ### 1. Antecedent and Succedent Equation-Set Translations (`2174-2185`) -/

/-- Left (antecedent) translation $\langle \Gamma \rangle_\alpha^L := \bigcup_{\varphi \in \Gamma}
\langle \varphi \rangle_\alpha$ (`BA-SoS-full-version.tex:2176`). -/
@[expose] noncomputable def transAntecedent {R : Type*} [CommRing R] (α : Assignment R) :
    List (Formula R) → Set (MvPolynomial ℕ R)
  | [] => ∅
  | φ :: Γ => transFormula α φ ∪ transAntecedent α Γ

/-- Right (succedent) translation $\langle \Delta \rangle_\alpha^R := \prod_{\psi \in \Delta}
\langle \psi \rangle_\alpha$, with $\langle \emptyset \rangle_\alpha^R = \{1\}$
(`BA-SoS-full-version.tex:2178`). -/
@[expose] noncomputable def transSuccedent {R : Type*} [CommRing R] (α : Assignment R) :
    List (Formula R) → Set (MvPolynomial ℕ R)
  | [] => {1}
  | ψ :: Δ => eqSetMul (transFormula α ψ) (transSuccedent α Δ)

/-- Assignment-independent syntactic degree upper bound for `transAntecedent α Γ`. -/
@[expose] def anteDeg {R : Type*} (Γ : List (Formula R)) : ℕ :=
  Γ.foldr (fun φ acc ↦ max φ.eqDeg acc) 0

/-- Assignment-independent syntactic degree upper bound for `transSuccedent α Δ`. -/
@[expose] def succDeg {R : Type*} (Δ : List (Formula R)) : ℕ :=
  Δ.foldr (fun ψ acc ↦ ψ.eqDeg + acc) 0

theorem mem_transAntecedent_iff {R : Type*} [CommRing R] {α : Assignment R}
    {Γ : List (Formula R)} {p : MvPolynomial ℕ R} :
    p ∈ transAntecedent α Γ ↔ ∃ φ ∈ Γ, p ∈ transFormula α φ := by
  induction Γ with
  | nil => simp [transAntecedent]
  | cons φ Γ ih =>
    simp only [transAntecedent, Set.mem_union, List.mem_cons, ih]
    exact ⟨fun h ↦ h.elim (fun hφ ↦ ⟨φ, Or.inl rfl, hφ⟩)
        (fun ⟨χ, hχ, hp⟩ ↦ ⟨χ, Or.inr hχ, hp⟩),
      fun ⟨χ, hχ, hp⟩ ↦ hχ.elim (fun h ↦ Or.inl (h ▸ hp)) (fun h ↦ Or.inr ⟨χ, h, hp⟩)⟩

theorem eqSetMul_singleton_one {σ R : Type*} [CommSemiring R] (P : Set (MvPolynomial σ R)) :
    eqSetMul P {1} = P := by
  ext p
  simp [eqSetMul_eq_setOf]

theorem eqSetMul_comm {σ R : Type*} [CommSemiring R] (P Q : Set (MvPolynomial σ R)) :
    eqSetMul P Q = eqSetMul Q P := by
  ext r
  refine ⟨fun ⟨p, hp, q, hq, heq⟩ ↦ ⟨q, hq, p, hp, heq.trans (mul_comm p q)⟩,
    fun ⟨q, hq, p, hp, heq⟩ ↦ ⟨p, hp, q, hq, heq.trans (mul_comm q p)⟩⟩

theorem eqSetMul_assoc {σ R : Type*} [CommSemiring R]
    (P Q T : Set (MvPolynomial σ R)) :
    eqSetMul (eqSetMul P Q) T = eqSetMul P (eqSetMul Q T) := by
  ext r
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, t, ht, rfl⟩
    exact ⟨p, hp, q * t, ⟨q, hq, t, ht, rfl⟩, mul_assoc p q t⟩
  · rintro ⟨p, hp, _, ⟨q, hq, t, ht, rfl⟩, rfl⟩
    exact ⟨p * q, ⟨p, hp, q, hq, rfl⟩, t, ht, (mul_assoc p q t).symm⟩

@[simp]
theorem transSuccedent_singleton {R : Type*} [CommRing R] (α : Assignment R) (ψ : Formula R) :
    transSuccedent α [ψ] = transFormula α ψ :=
  eqSetMul_singleton_one _

@[simp]
theorem transAntecedent_singleton {R : Type*} [CommRing R] (α : Assignment R) (φ : Formula R) :
    transAntecedent α [φ] = transFormula α φ :=
  Set.union_empty _

theorem totalDegree_le_anteDeg {R : Type*} [CommRing R] {Γ : List (Formula R)}
    (hΓ : ∀ φ ∈ Γ, φ.IsIndPC) (α : Assignment R) {p : MvPolynomial ℕ R}
    (hp : p ∈ transAntecedent α Γ) : p.totalDegree ≤ anteDeg Γ := by
  induction Γ with
  | nil => simp [transAntecedent] at hp
  | cons φ Γ ih =>
    rcases hp with hφ | hΓ'
    · exact (totalDegree_le_eqDeg_of_mem_transFormula (hΓ φ List.mem_cons_self) α hφ).trans
        (le_max_left _ _)
    · exact (ih (fun χ hχ ↦ hΓ χ (List.mem_cons_of_mem _ hχ)) hΓ').trans (le_max_right _ _)

theorem totalDegree_le_succDeg {R : Type*} [CommRing R] {Δ : List (Formula R)}
    (hΔ : ∀ ψ ∈ Δ, ψ.IsIndPC) (α : Assignment R) {q : MvPolynomial ℕ R}
    (hq : q ∈ transSuccedent α Δ) : q.totalDegree ≤ succDeg Δ := by
  induction Δ generalizing q with
  | nil =>
    rcases Set.mem_singleton_iff.mp hq with rfl
    simp [succDeg]
  | cons ψ Δ ih =>
    obtain ⟨p, hp, r, hr, rfl⟩ := hq
    refine (totalDegree_mul p r).trans (Nat.add_le_add ?_ ?_)
    · exact totalDegree_le_eqDeg_of_mem_transFormula (hΔ ψ List.mem_cons_self) α hp
    · exact ih (fun χ hχ ↦ hΔ χ (List.mem_cons_of_mem _ hχ)) hr

theorem transAntecedent_updateInd_of_not_free {R : Type*} [CommRing R] (α : Assignment R)
    {Γ : List (Formula R)} {i : ℕ} (hi : ∀ χ ∈ Γ, i ∉ χ.freeIndVars) (n : ℕ) :
    transAntecedent (α.updateInd i n) Γ = transAntecedent α Γ := by
  induction Γ with
  | nil => rfl
  | cons φ Γ ih =>
    simp [transAntecedent, transFormula_updateInd_of_not_free α (hi φ List.mem_cons_self) n,
      ih fun χ hχ ↦ hi χ (List.mem_cons_of_mem _ hχ)]

theorem transSuccedent_updateInd_of_not_free {R : Type*} [CommRing R] (α : Assignment R)
    {Δ : List (Formula R)} {i : ℕ} (hi : ∀ χ ∈ Δ, i ∉ χ.freeIndVars) (n : ℕ) :
    transSuccedent (α.updateInd i n) Δ = transSuccedent α Δ := by
  induction Δ with
  | nil => rfl
  | cons ψ Δ ih =>
    simp [transSuccedent, transFormula_updateInd_of_not_free α (hi ψ List.mem_cons_self) n,
      ih fun χ hχ ↦ hi χ (List.mem_cons_of_mem _ hχ)]

theorem transAntecedent_updateRing_of_not_free {R : Type*} [CommRing R] (α : Assignment R)
    {Γ : List (Formula R)} {y : ℕ} (hy : ∀ χ ∈ Γ, y ∉ χ.freeRingVars) (a : R) :
    transAntecedent (α.updateRing y a) Γ = transAntecedent α Γ := by
  induction Γ with
  | nil => rfl
  | cons φ Γ ih =>
    simp [transAntecedent, transFormula_updateRing_of_not_free α (hy φ List.mem_cons_self) a,
      ih fun χ hχ ↦ hy χ (List.mem_cons_of_mem _ hχ)]

theorem transSuccedent_updateRing_of_not_free {R : Type*} [CommRing R] (α : Assignment R)
    {Δ : List (Formula R)} {y : ℕ} (hy : ∀ χ ∈ Δ, y ∉ χ.freeRingVars) (a : R) :
    transSuccedent (α.updateRing y a) Δ = transSuccedent α Δ := by
  induction Δ with
  | nil => rfl
  | cons ψ Δ ih =>
    simp [transSuccedent, transFormula_updateRing_of_not_free α (hy ψ List.mem_cons_self) a,
      ih fun χ hχ ↦ hy χ (List.mem_cons_of_mem _ hχ)]

/-! ### 2. Core Algebraic Combinators on `IsAlgProofSys` -/

private theorem derivable_of_one_mem {σ R : Type*} [CommRing R]
    {Der : Set (MvPolynomial σ R) → MvPolynomial σ R → ℕ → Prop} (Sys : IsAlgProofSys Der)
    {S : Set (MvPolynomial σ R)} (h1 : (1 : MvPolynomial σ R) ∈ S)
    {q : MvPolynomial σ R} {dq : ℕ} (hq : q.totalDegree ≤ dq) :
    Der S q dq := by
  have h1_der : Der S 1 dq := Sys.ax h1 (by simp)
  simpa using Sys.mul_left h1_der (dp := 0) (by simp) q hq (by omega)

private theorem derivable_drop_zero {σ R : Type*} [CommRing R]
    {Der : Set (MvPolynomial σ R) → MvPolynomial σ R → ℕ → Prop} (Sys : IsAlgProofSys Der)
    {S : Set (MvPolynomial σ R)} {q : MvPolynomial σ R} {d : ℕ}
    (h : Der (S ∪ {0}) q d) : Der S q d := by
  have htr := Sys.trans_set (d₂ := d) h fun t ht ↦ by
    rw [Set.mem_singleton_iff.mp ht]
    exact Sys.zero S d
  rwa [Nat.max_self] at htr

private theorem eq_zero_of_pow_zero {α : Type*} [MonoidWithZero α] [Nontrivial α]
    [NoZeroDivisors α] {q : α} : ∀ {n : ℕ}, q ^ n = 0 → q = 0
  | 0, h => False.elim (one_ne_zero (pow_zero q ▸ h))
  | n + 1, h => by
    rw [pow_succ] at h
    rcases mul_eq_zero.mp h with h₁ | h₂
    · exact eq_zero_of_pow_zero h₁
    · exact h₂

private theorem transRingTerm_eq_C_of_pure {R : Type*} [CommRing R] (α : Assignment R)
    {t : RingTerm R} (hpure : t.isPureIndex = true) :
    transRingTerm α t = C (evalStdRing (fun _ ↦ 0) α t) := by
  have hgen : ∀ (bi : List ℕ) (w : RingTerm R), w.isPureIndex = true →
      transRingTermAt α bi [] w = C (evalAlgRingAt (fun _ ↦ 0) α bi [] w) := by
    intro bi w hw
    induction w generalizing bi with
    | fvar _ | bvar _ | oracle _ => simp [RingTerm.isPureIndex_fvar,
      RingTerm.isPureIndex_bvar, RingTerm.isPureIndex_oracle] at hw
    | app _ _ _ => rfl
    | add _ _ ih₁ ih₂ =>
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hw
      simp only [evalAlgRingAt_add, map_add]
      exact congrArg₂ (· + ·) (ih₁ bi h₁) (ih₂ bi h₂)
    | neg _ ih =>
      simp only [evalAlgRingAt_neg, map_neg]
      exact congrArg Neg.neg (ih bi hw)
    | mul _ _ ih₁ ih₂ =>
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hw
      simp only [evalAlgRingAt_mul, map_mul]
      exact congrArg₂ (· * ·) (ih₁ bi h₁) (ih₂ bi h₂)
    | bigSum _ _ _ ih =>
      simp only [transRingTermAt_eq_evalAlgRingAt, evalAlgRingAt_bigSum,
        Assignment.toMvPoly_eq_mk, map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ ih (m :: bi) hw
  exact hgen [] t hpure

private theorem derivable_rawDiff_of_eqRing {R : Type*} [CommRing R]
    {Der : Set (MvPolynomial ℕ R) → MvPolynomial ℕ R → ℕ → Prop} (Sys : IsAlgProofSys Der)
    {S : Set (MvPolynomial ℕ R)} (α : Assignment R) {t₁ t₂ : RingTerm R}
    (hsub : transFormula α (.eqRing t₁ t₂) ⊆ S) :
    Der S (transRingTerm α t₁ - transRingTerm α t₂) (max t₁.mulDeg t₂.mulDeg) := by
  let diff := transRingTerm α t₁ - transRingTerm α t₂
  have hdeg : diff.totalDegree ≤ max t₁.mulDeg t₂.mulDeg :=
    (totalDegree_sub _ _).trans
      (max_le_max (totalDegree_transRingTerm_le α t₁) (totalDegree_transRingTerm_le α t₂))
  by_cases hp : (Formula.eqRing t₁ t₂).isPureIndex = true
  · have hp' : t₁.isPureIndex = true ∧ t₂.isPureIndex = true := Bool.and_eq_true_iff.mp hp
    by_cases hs : SatisfiesStd (fun _ ↦ 0) α (.eqRing t₁ t₂)
    · have hev : evalStdRing (fun _ ↦ 0) α t₁ = evalStdRing (fun _ ↦ 0) α t₂ := hs
      have hdiff0 : diff = 0 := by
        simp [diff, transRingTerm_eq_C_of_pure α hp'.1, transRingTerm_eq_C_of_pure α hp'.2, hev]
      change Der S diff _
      rw [hdiff0]
      exact Sys.zero S _
    · have h1_mem : (1 : MvPolynomial ℕ R) ∈ S := by
        apply hsub
        rw [transFormula_of_isPureIndex_unsat α hp hs]
        exact Set.mem_singleton 1
      exact derivable_of_one_mem Sys h1_mem hdeg
  · have hmem : diff ∈ S := by
      apply hsub
      rw [transFormula_eqRing_of_not_isPureIndex α hp]
      exact Set.mem_singleton diff
    exact Sys.ax hmem hdeg

private theorem eq_C_mul_rawDiff_of_mem_transFormula_eqRing {R : Type*} [Field R]
    (α : Assignment R) {t₁ t₂ : RingTerm R} {q : MvPolynomial ℕ R}
    (hq : q ∈ transFormula α (.eqRing t₁ t₂)) :
    ∃ a : R, q = C a * (transRingTerm α t₁ - transRingTerm α t₂) := by
  by_cases hp : (Formula.eqRing t₁ t₂).isPureIndex = true
  · have hp' : t₁.isPureIndex = true ∧ t₂.isPureIndex = true := Bool.and_eq_true_iff.mp hp
    by_cases hs : SatisfiesStd (fun _ ↦ 0) α (.eqRing t₁ t₂)
    · rw [transFormula_of_isPureIndex_sat α hp hs, Set.mem_singleton_iff] at hq
      exact ⟨0, by simp [hq]⟩
    · rw [transFormula_of_isPureIndex_unsat α hp hs, Set.mem_singleton_iff] at hq
      let c : R := evalStdRing (fun _ ↦ 0) α t₁ - evalStdRing (fun _ ↦ 0) α t₂
      have hc : c ≠ 0 := sub_ne_zero.mpr hs
      refine ⟨c⁻¹, ?_⟩
      rw [hq, transRingTerm_eq_C_of_pure α hp'.1, transRingTerm_eq_C_of_pure α hp'.2, ← map_sub,
        ← map_mul, inv_mul_cancel₀ hc, map_one]
  · rw [transFormula_eqRing_of_not_isPureIndex α hp, Set.mem_singleton_iff] at hq
    exact ⟨1, by simp [hq]⟩

private theorem derivable_transFormula_eqRing_of_rawDiff {R : Type*} [Field R]
    {Der : Set (MvPolynomial ℕ R) → MvPolynomial ℕ R → ℕ → Prop} (Sys : IsAlgProofSys Der)
    {S : Set (MvPolynomial ℕ R)} (α : Assignment R) {t₁ t₂ : RingTerm R} {d : ℕ}
    (hd : max t₁.mulDeg t₂.mulDeg ≤ d)
    (hder : Der S (transRingTerm α t₁ - transRingTerm α t₂) d)
    {q : MvPolynomial ℕ R} (hq : q ∈ transFormula α (.eqRing t₁ t₂)) :
    Der S q d := by
  obtain ⟨a, rfl⟩ := eq_C_mul_rawDiff_of_mem_transFormula_eqRing α hq
  have hraw_deg : (transRingTerm α t₁ - transRingTerm α t₂).totalDegree ≤
      max t₁.mulDeg t₂.mulDeg :=
    (totalDegree_sub _ _).trans
      (max_le_max (totalDegree_transRingTerm_le α t₁) (totalDegree_transRingTerm_le α t₂))
  have hdeg : (C a * (transRingTerm α t₁ - transRingTerm α t₂) +
      C 0 * (transRingTerm α t₁ - transRingTerm α t₂)).totalDegree ≤ d := by
    rw [C_0, zero_mul, add_zero]
    exact (totalDegree_mul _ _).trans (by simpa using hraw_deg.trans hd)
  have h1 := Sys.add a 0 hder hder hdeg
  rwa [C_0, zero_mul, add_zero] at h1

private theorem exists_factor_dvd_of_mem_transSuccedent {R : Type*} [CommRing R]
    {α : Assignment R} {Δ : List (Formula R)} {q : MvPolynomial ℕ R}
    (hq : q ∈ transSuccedent α Δ) {ψ : Formula R} (hψ : ψ ∈ Δ) :
    ∃ p ∈ transFormula α ψ, p ∣ q := by
  induction Δ generalizing q with
  | nil => simp at hψ
  | cons χ Δ ih =>
    obtain ⟨p₀, hp₀, r₀, hr₀, rfl⟩ := hq
    rcases List.mem_cons.mp hψ with rfl | hψ'
    · exact ⟨p₀, hp₀, dvd_mul_right p₀ r₀⟩
    · obtain ⟨p, hp, hdvd⟩ := ih hr₀ hψ'
      exact ⟨p, hp, dvd_mul_of_dvd_right hdvd p₀⟩

private theorem exists_mem_transSuccedent_dvd_pow {R : Type*} [CommRing R]
    {α : Assignment R} (Δ₀ : List (Formula R)) {q : MvPolynomial ℕ R}
    (hfac : ∀ ψ ∈ Δ₀, ∃ p ∈ transFormula α ψ, p ∣ q) :
    ∃ q₀ ∈ transSuccedent α Δ₀, q₀ ∣ q ^ Δ₀.length := by
  induction Δ₀ with
  | nil => exact ⟨1, Set.mem_singleton 1, one_dvd _⟩
  | cons ψ Δ₀ ih =>
    obtain ⟨p, hp, hd₁⟩ := hfac ψ List.mem_cons_self
    obtain ⟨r₀, hr₀, hd₂⟩ := ih fun χ hχ ↦ hfac χ (List.mem_cons_of_mem _ hχ)
    refine ⟨p * r₀, ⟨p, hp, r₀, hr₀, rfl⟩, ?_⟩
    rw [List.length_cons, pow_succ']
    exact mul_dvd_mul hd₁ hd₂

/-! ### 3. General `LKIndPC` Translation Theorem (`lkIndPC_translate_gen`) -/

/-- General parametric translation of `LKIndPC` derivations over any field `R` into any
`IsAlgProofSys`. -/
theorem lkIndPC_translate_gen {R : Type*} [Field R]
    {ExtraAx : List (Formula R) → List (Formula R) → Prop} {allowRingQ : Prop}
    {Der : Set (MvPolynomial ℕ R) → MvPolynomial ℕ R → ℕ → Prop}
    (Sys : IsAlgProofSys Der) (hValid : IsValidSeqAx ExtraAx)
    (hExtra : ∀ {Γ Δ}, ExtraAx Γ Δ →
      ∃ d, ∀ (α : Assignment R) {q}, q ∈ transSuccedent α Δ → Der (transAntecedent α Γ) q d)
    (hForallRingLeft : allowRingQ → ∀ (y : ℕ) {t : RingTerm R} {body : Formula R},
      t.IsLC → body.IsLCAt 0 1 → body.IsIndPC →
      ∃ d, ∀ (α : Assignment R) {q}, q ∈ transFormula α (body.openRing 0 t) →
        Der (transFormula α (.forallRing y body)) q d)
    {Γ Δ : List (Formula R)} (d_seq : LKIndPC R ExtraAx allowRingQ Γ Δ) :
    ∃ d : ℕ, ∀ (α : Assignment R) {q : MvPolynomial ℕ R},
      q ∈ transSuccedent α Δ → Der (transAntecedent α Γ) q d := by
  classical
  induction d_seq with
  | @id φ _ hInd =>
    refine ⟨φ.eqDeg, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton] at hq
    rw [transAntecedent_singleton]
    exact Sys.ax hq (totalDegree_le_eqDeg_of_mem_transFormula hInd α hq)
  | @basic φ hb =>
    refine ⟨φ.eqDeg, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton] at hq
    have hsound : SatisfiesAlg MvPolynomial.X α.toMvPoly φ :=
      tpcProvable_sound_alg (S := MvPolynomial ℕ R) (C_injective ℕ R) MvPolynomial.X
        (.ax (.basic hb)) α.toMvPoly
    cases hb with
    | background hbg =>
      have hs0 : SatisfiesStd (fun _ ↦ 0) α φ := by
        let α₀ : Assignment R := ⟨α.ind, fun _ ↦ 0⟩
        have h1 := hbg.2.2.2.2 (fun _ ↦ 0) α₀
        exact (satisfiesAlg_congr (fun _ ↦ 0) (α₁ := α₀) (α₂ := α) (φ := φ)
          (fun _ _ ↦ rfl) (fun y hy ↦ by
            rw [hbg.2.2.2.1] at hy
            exact False.elim (Finset.notMem_empty y hy))).mp h1
      rw [transFormula_of_isPureIndex_sat α hbg.2.1 hs0, Set.mem_singleton_iff] at hq
      rw [hq]
      exact Sys.zero _ _
    | _ =>
      have hzero : ∀ {a b : RingTerm R},
          SatisfiesAlg MvPolynomial.X α.toMvPoly (.eqRing a b) →
          transRingTerm α a - transRingTerm α b = 0 := fun h ↦ sub_eq_zero.mpr h
      exact derivable_transFormula_eqRing_of_rawDiff Sys α le_rfl
        (by rw [hzero hsound]; exact Sys.zero _ _) hq
  | @domain t₁ t₂ _ _ =>
    refine ⟨t₁.mulDeg + t₂.mulDeg, fun α {q} hq ↦ ?_⟩
    let S := transAntecedent α [.eqRing (.mul t₁ t₂) (.zero R)]
    have hraw := derivable_rawDiff_of_eqRing Sys (S := S) α
      (t₁ := .mul t₁ t₂) (t₂ := .zero R) (by simp [S])
    have hz : transRingTerm α (.zero R) = 0 := by
      simp [transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil, evalAlgRingAt_app,
        RingTerm.zero_eq_const, RingTerm.const_eq_app]
    have hmul_eq : transRingTerm α (.mul t₁ t₂) - transRingTerm α (.zero R) =
        transRingTerm α t₁ * transRingTerm α t₂ := by
      change transRingTerm α t₁ * transRingTerm α t₂ - transRingTerm α (.zero R) = _
      rw [hz, sub_zero]
    have hd_eq : max (t₁.mul t₂).mulDeg (RingTerm.zero R).mulDeg = t₁.mulDeg + t₂.mulDeg := by
      simp [RingTerm.mulDeg_app, RingTerm.mulDeg_mul, RingTerm.zero_eq_const,
        RingTerm.const_eq_app]
    rw [hmul_eq, hd_eq] at hraw
    obtain ⟨q₁, hq₁, r, ⟨q₂, hq₂, _, h1, rfl⟩, rfl⟩ := hq
    rw [Set.mem_singleton_iff.mp h1, mul_one]
    obtain ⟨a₁, rfl⟩ := eq_C_mul_rawDiff_of_mem_transFormula_eqRing α hq₁
    obtain ⟨a₂, rfl⟩ := eq_C_mul_rawDiff_of_mem_transFormula_eqRing α hq₂
    simp only [hz, sub_zero]
    have hrew : C a₁ * transRingTerm α t₁ * (C a₂ * transRingTerm α t₂) =
        C (a₁ * a₂) * (transRingTerm α t₁ * transRingTerm α t₂) +
          C 0 * (transRingTerm α t₁ * transRingTerm α t₂) := by
      rw [C_0, zero_mul, add_zero, map_mul]
      ring
    rw [hrew]
    refine Sys.add (a₁ * a₂) 0 hraw hraw ?_
    rw [C_0, zero_mul, add_zero]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_transRingTerm_le α t₁) (totalDegree_transRingTerm_le α t₂))
  | @eqInd_refl s _ =>
    refine ⟨0, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton, transFormula_of_isPureIndex_sat α (φ := .eqInd s s) rfl rfl,
      Set.mem_singleton_iff] at hq
    rw [hq]
    exact Sys.zero _ 0
  | @eqRing_refl t _ =>
    refine ⟨t.mulDeg, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton] at hq
    exact derivable_transFormula_eqRing_of_rawDiff Sys α (by simp)
      (by rw [sub_self]; exact Sys.zero _ _) hq
  | @eqInd_symm s₁ s₂ _ _ =>
    refine ⟨0, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton] at hq
    by_cases hs : evalIndTerm α.ind s₁ = evalIndTerm α.ind s₂
    · have hs' : SatisfiesStd (fun _ ↦ 0) α (.eqInd s₂ s₁) := hs.symm
      rw [transFormula_of_isPureIndex_sat α rfl hs', Set.mem_singleton_iff] at hq
      rw [hq]
      exact Sys.zero _ 0
    · have h1 : (1 : MvPolynomial ℕ R) ∈ transAntecedent α [.eqInd s₁ s₂] := by
        rw [transAntecedent_singleton,
          transFormula_of_isPureIndex_unsat α (φ := .eqInd s₁ s₂) rfl hs]
        exact Set.mem_singleton 1
      exact derivable_of_one_mem Sys h1 (totalDegree_le_eqDeg_of_mem_transFormula
        (.eqInd _ _) α hq)
  | @eqRing_symm t₁ t₂ _ _ =>
    refine ⟨max t₁.mulDeg t₂.mulDeg, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton] at hq
    have hraw := derivable_rawDiff_of_eqRing Sys (S := transAntecedent α [.eqRing t₁ t₂]) α
      (t₁ := t₁) (t₂ := t₂) (by simp)
    have hneg : transRingTerm α t₂ - transRingTerm α t₁ =
        C (-1 : R) * (transRingTerm α t₁ - transRingTerm α t₂) +
          C 0 * (transRingTerm α t₁ - transRingTerm α t₂) := by
      rw [C_0, map_neg, map_one]; ring
    have hdeg : (transRingTerm α t₂ - transRingTerm α t₁).totalDegree ≤
        max t₁.mulDeg t₂.mulDeg :=
      (totalDegree_sub _ _).trans
        ((max_le_max (totalDegree_transRingTerm_le α t₂) (totalDegree_transRingTerm_le α t₁)).trans
          (by rw [Nat.max_comm]))
    have hder2 : Der (transAntecedent α [.eqRing t₁ t₂])
        (transRingTerm α t₂ - transRingTerm α t₁) (max t₁.mulDeg t₂.mulDeg) :=
      hneg ▸ Sys.add (-1) 0 hraw hraw (hneg ▸ hdeg)
    exact derivable_transFormula_eqRing_of_rawDiff Sys α (by rw [Nat.max_comm]) hder2 hq
  | @eqInd_trans s₁ s₂ s₃ _ _ _ =>
    refine ⟨0, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton] at hq
    by_cases h₁₂ : evalIndTerm α.ind s₁ = evalIndTerm α.ind s₂
    · by_cases h₂₃ : evalIndTerm α.ind s₂ = evalIndTerm α.ind s₃
      · have h₁₃ : SatisfiesStd (fun _ ↦ 0) α (.eqInd s₁ s₃) := h₁₂.trans h₂₃
        rw [transFormula_of_isPureIndex_sat α rfl h₁₃, Set.mem_singleton_iff] at hq
        rw [hq]
        exact Sys.zero _ 0
      · have h1 : (1 : MvPolynomial ℕ R) ∈ transAntecedent α [.eqInd s₁ s₂, .eqInd s₂ s₃] := by
          refine Or.inr (Or.inl ?_)
          rw [transFormula_of_isPureIndex_unsat α (φ := .eqInd s₂ s₃) rfl h₂₃]
          exact Set.mem_singleton 1
        exact derivable_of_one_mem Sys h1
          (totalDegree_le_eqDeg_of_mem_transFormula (.eqInd _ _) α hq)
    · have h1 : (1 : MvPolynomial ℕ R) ∈ transAntecedent α [.eqInd s₁ s₂, .eqInd s₂ s₃] := by
        refine Or.inl ?_
        rw [transFormula_of_isPureIndex_unsat α (φ := .eqInd s₁ s₂) rfl h₁₂]
        exact Set.mem_singleton 1
      exact derivable_of_one_mem Sys h1
        (totalDegree_le_eqDeg_of_mem_transFormula (.eqInd _ _) α hq)
  | @eqRing_trans t₁ t₂ t₃ _ _ _ =>
    let D := max t₁.mulDeg (max t₂.mulDeg t₃.mulDeg)
    refine ⟨D, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton] at hq
    let S := transAntecedent α [.eqRing t₁ t₂, .eqRing t₂ t₃]
    have h₁₂ := Sys.mono (fun _ h ↦ h) (show max t₁.mulDeg t₂.mulDeg ≤ D by omega)
      (derivable_rawDiff_of_eqRing Sys (S := S) α (fun _ h ↦ Or.inl h))
    have h₂₃ := Sys.mono (fun _ h ↦ h) (show max t₂.mulDeg t₃.mulDeg ≤ D by omega)
      (derivable_rawDiff_of_eqRing Sys (S := S) α (fun _ h ↦ Or.inr (Or.inl h)))
    have hsum : transRingTerm α t₁ - transRingTerm α t₃ =
        C 1 * (transRingTerm α t₁ - transRingTerm α t₂) +
          C 1 * (transRingTerm α t₂ - transRingTerm α t₃) := by
      rw [map_one]; ring
    have hdeg : (transRingTerm α t₁ - transRingTerm α t₃).totalDegree ≤ D :=
      (totalDegree_sub _ _).trans
        ((max_le_max (totalDegree_transRingTerm_le α t₁) (totalDegree_transRingTerm_le α t₃)).trans
          (by omega))
    have h₁₃ : Der S (transRingTerm α t₁ - transRingTerm α t₃) D :=
      hsum ▸ Sys.add 1 1 h₁₂ h₂₃ (hsum ▸ hdeg)
    exact derivable_transFormula_eqRing_of_rawDiff Sys α (by omega) h₁₃ hq
  | @congr_indApp k f args₁ args₂ _ _ =>
    refine ⟨0, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton] at hq
    by_cases hall : ∀ j : Fin k, evalIndTerm α.ind (args₁ j) = evalIndTerm α.ind (args₂ j)
    · have hs : SatisfiesStd (fun _ ↦ 0) α (.eqInd (.app k f args₁) (.app k f args₂)) := by
        dsimp only [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
          satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
          satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing,
          satisfiesAlgAt_existsRing, evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app]
        congr 1; funext j; exact hall j
      rw [transFormula_of_isPureIndex_sat α rfl hs, Set.mem_singleton_iff] at hq
      rw [hq]
      exact Sys.zero _ 0
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have h1 : (1 : MvPolynomial ℕ R) ∈
          transAntecedent α ((List.finRange k).map fun j ↦ Formula.eqInd (args₁ j) (args₂ j)) := by
        rw [mem_transAntecedent_iff]
        refine ⟨.eqInd (args₁ j) (args₂ j), List.mem_map_of_mem (List.mem_finRange j), ?_⟩
        rw [transFormula_of_isPureIndex_unsat α (φ := .eqInd (args₁ j) (args₂ j)) rfl hj]
        exact Set.mem_singleton 1
      exact derivable_of_one_mem Sys h1
        (totalDegree_le_eqDeg_of_mem_transFormula (.eqInd _ _) α hq)
  | @congr_ringApp k f args₁ args₂ _ _ =>
    refine ⟨0, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton] at hq
    by_cases hall : ∀ j : Fin k, evalIndTerm α.ind (args₁ j) = evalIndTerm α.ind (args₂ j)
    · have hraw0 : transRingTerm α (.app k f args₁) - transRingTerm α (.app k f args₂) = 0 := by
        have heq : (fun j ↦ evalIndTermAt α.ind [] (args₁ j)) =
            fun j ↦ evalIndTermAt α.ind [] (args₂ j) := funext hall
        dsimp only [transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil, evalAlgRingAt_fvar,
          evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add,
          evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum, Assignment.toMvPoly_eq_mk]
        rw [heq, sub_self]
      exact derivable_transFormula_eqRing_of_rawDiff Sys α (by simp [RingTerm.mulDeg_app])
        (hraw0 ▸ Sys.zero _ 0) hq
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have h1 : (1 : MvPolynomial ℕ R) ∈
          transAntecedent α ((List.finRange k).map fun j ↦ Formula.eqInd (args₁ j) (args₂ j)) := by
        rw [mem_transAntecedent_iff]
        refine ⟨.eqInd (args₁ j) (args₂ j), List.mem_map_of_mem (List.mem_finRange j), ?_⟩
        rw [transFormula_of_isPureIndex_unsat α (φ := .eqInd (args₁ j) (args₂ j)) rfl hj]
        exact Set.mem_singleton 1
      exact derivable_of_one_mem Sys h1
        (totalDegree_le_eqDeg_of_mem_transFormula (.eqRing _ _) α hq)
  | @congr_oracle s₁ s₂ _ _ =>
    refine ⟨1, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton] at hq
    by_cases hs : evalIndTerm α.ind s₁ = evalIndTerm α.ind s₂
    · have hraw0 : transRingTerm α (.oracle s₁) - transRingTerm α (.oracle s₂) = 0 := by
        change X (evalIndTerm α.ind s₁) - X (evalIndTerm α.ind s₂) = 0
        rw [hs, sub_self]
      exact derivable_transFormula_eqRing_of_rawDiff Sys α (by simp [RingTerm.mulDeg_oracle])
        (hraw0 ▸ Sys.zero _ 1) hq
    · have h1 : (1 : MvPolynomial ℕ R) ∈ transAntecedent α [.eqInd s₁ s₂] := by
        rw [transAntecedent_singleton,
          transFormula_of_isPureIndex_unsat α (φ := .eqInd s₁ s₂) rfl hs]
        exact Set.mem_singleton 1
      exact derivable_of_one_mem Sys h1
        (totalDegree_le_eqDeg_of_mem_transFormula (.eqRing _ _) α hq)
  | @congr_add t₁ t₁' t₂ t₂' _ _ _ _ =>
    let D := max (max t₁.mulDeg t₁'.mulDeg) (max t₂.mulDeg t₂'.mulDeg)
    refine ⟨D, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton] at hq
    let S := transAntecedent α [.eqRing t₁ t₁', .eqRing t₂ t₂']
    have h₁ := Sys.mono (d₂ := D) (fun _ h ↦ h) (le_max_left _ _)
      (derivable_rawDiff_of_eqRing Sys (S := S) α (fun _ h ↦ Or.inl h))
    have h₂ := Sys.mono (d₂ := D) (fun _ h ↦ h) (le_max_right _ _)
      (derivable_rawDiff_of_eqRing Sys (S := S) α (fun _ h ↦ Or.inr (Or.inl h)))
    have hrew : transRingTerm α (.add t₁ t₂) - transRingTerm α (.add t₁' t₂') =
        C 1 * (transRingTerm α t₁ - transRingTerm α t₁') +
          C 1 * (transRingTerm α t₂ - transRingTerm α t₂') := by
      change (transRingTerm α t₁ + transRingTerm α t₂) -
        (transRingTerm α t₁' + transRingTerm α t₂') = _
      rw [map_one]; ring
    have hdeg : (transRingTerm α (.add t₁ t₂) - transRingTerm α (.add t₁' t₂')).totalDegree ≤
        D := by
      refine (totalDegree_sub _ _).trans ?_
      have a₁ := totalDegree_transRingTerm_le α (.add t₁ t₂)
      have a₂ := totalDegree_transRingTerm_le α (.add t₁' t₂')
      dsimp only [RingTerm.mulDeg_fvar, RingTerm.mulDeg_bvar, RingTerm.mulDeg_oracle,
        RingTerm.mulDeg_app, RingTerm.mulDeg_add, RingTerm.mulDeg_neg, RingTerm.mulDeg_mul,
        RingTerm.mulDeg_bigSum] at a₁ a₂
      omega
    have hder : Der S (transRingTerm α (.add t₁ t₂) - transRingTerm α (.add t₁' t₂')) D :=
      hrew ▸ Sys.add 1 1 h₁ h₂ (hrew ▸ hdeg)
    exact derivable_transFormula_eqRing_of_rawDiff Sys α
      (by dsimp only [RingTerm.mulDeg_fvar, RingTerm.mulDeg_bvar, RingTerm.mulDeg_oracle,
        RingTerm.mulDeg_app, RingTerm.mulDeg_add, RingTerm.mulDeg_neg, RingTerm.mulDeg_mul,
        RingTerm.mulDeg_bigSum]; omega) hder hq
  | @congr_neg t₁ t₂ _ _ =>
    let D := max t₁.mulDeg t₂.mulDeg
    refine ⟨D, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton] at hq
    let S := transAntecedent α [.eqRing t₁ t₂]
    have h₁ := derivable_rawDiff_of_eqRing Sys (S := S) α (t₁ := t₁) (t₂ := t₂) (by simp [S])
    have hrew : transRingTerm α (.neg t₁) - transRingTerm α (.neg t₂) =
        C (-1 : R) * (transRingTerm α t₁ - transRingTerm α t₂) +
          C 0 * (transRingTerm α t₁ - transRingTerm α t₂) := by
      change -transRingTerm α t₁ - -transRingTerm α t₂ = _
      rw [C_0, map_neg, map_one]; ring
    have hdeg : (transRingTerm α (.neg t₁) - transRingTerm α (.neg t₂)).totalDegree ≤ D :=
      (totalDegree_sub _ _).trans
        (max_le_max (totalDegree_transRingTerm_le α (.neg t₁))
          (totalDegree_transRingTerm_le α (.neg t₂)))
    have hder : Der S (transRingTerm α (.neg t₁) - transRingTerm α (.neg t₂)) D :=
      hrew ▸ Sys.add (-1) 0 h₁ h₁ (hrew ▸ hdeg)
    exact derivable_transFormula_eqRing_of_rawDiff Sys α le_rfl hder hq
  | @congr_mul t₁ t₁' t₂ t₂' _ _ _ _ =>
    let D := max (t₁.mulDeg + t₂.mulDeg)
      (max (t₁'.mulDeg + t₂.mulDeg) (t₁'.mulDeg + t₂'.mulDeg))
    refine ⟨D, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton] at hq
    let S := transAntecedent α [.eqRing t₁ t₁', .eqRing t₂ t₂']
    have hd₁ : max t₁.mulDeg t₁'.mulDeg ≤ D := by omega
    have hd₂ : max t₂.mulDeg t₂'.mulDeg ≤ D := by omega
    have h₁ := Sys.mono (fun _ h ↦ h) hd₁
      (derivable_rawDiff_of_eqRing Sys (S := S) α (fun _ h ↦ Or.inl h))
    have h₂ := Sys.mono (fun _ h ↦ h) hd₂
      (derivable_rawDiff_of_eqRing Sys (S := S) α (fun _ h ↦ Or.inr (Or.inl h)))
    have hdeg₁ : (transRingTerm α t₁ - transRingTerm α t₁').totalDegree ≤
        max t₁.mulDeg t₁'.mulDeg :=
      (totalDegree_sub _ _).trans
        (max_le_max (totalDegree_transRingTerm_le α t₁) (totalDegree_transRingTerm_le α t₁'))
    have hdeg₂ : (transRingTerm α t₂ - transRingTerm α t₂').totalDegree ≤
        max t₂.mulDeg t₂'.mulDeg :=
      (totalDegree_sub _ _).trans
        (max_le_max (totalDegree_transRingTerm_le α t₂) (totalDegree_transRingTerm_le α t₂'))
    have hm₁ := Sys.mul_left h₁ hdeg₁ (transRingTerm α t₂)
      (totalDegree_transRingTerm_le α t₂) (by omega)
    have hm₂ := Sys.mul_left h₂ hdeg₂ (transRingTerm α t₁')
      (totalDegree_transRingTerm_le α t₁') (by omega)
    have hrew : transRingTerm α (.mul t₁ t₂) - transRingTerm α (.mul t₁' t₂') =
        C 1 * (transRingTerm α t₂ * (transRingTerm α t₁ - transRingTerm α t₁')) +
          C 1 * (transRingTerm α t₁' * (transRingTerm α t₂ - transRingTerm α t₂')) := by
      change transRingTerm α t₁ * transRingTerm α t₂ -
        transRingTerm α t₁' * transRingTerm α t₂' = _
      rw [map_one]; ring
    have hdeg : (transRingTerm α (.mul t₁ t₂) - transRingTerm α (.mul t₁' t₂')).totalDegree ≤
        D := by
      refine (totalDegree_sub _ _).trans ?_
      have a₁ := totalDegree_transRingTerm_le α (.mul t₁ t₂)
      have a₂ := totalDegree_transRingTerm_le α (.mul t₁' t₂')
      dsimp only [RingTerm.mulDeg_fvar, RingTerm.mulDeg_bvar, RingTerm.mulDeg_oracle,
        RingTerm.mulDeg_app, RingTerm.mulDeg_add, RingTerm.mulDeg_neg, RingTerm.mulDeg_mul,
        RingTerm.mulDeg_bigSum] at a₁ a₂
      omega
    have hder : Der S (transRingTerm α (.mul t₁ t₂) - transRingTerm α (.mul t₁' t₂')) D :=
      hrew ▸ Sys.add 1 1 hm₁ hm₂ (hrew ▸ hdeg)
    exact derivable_transFormula_eqRing_of_rawDiff Sys α
      (by dsimp only [RingTerm.mulDeg_fvar, RingTerm.mulDeg_bvar, RingTerm.mulDeg_oracle,
        RingTerm.mulDeg_app, RingTerm.mulDeg_add, RingTerm.mulDeg_neg, RingTerm.mulDeg_mul,
        RingTerm.mulDeg_bigSum]; omega) hder hq
  | @congr_bigSum_bound v s₁ s₂ body _ _ _ =>
    refine ⟨body.mulDeg, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton] at hq
    by_cases hs : evalIndTerm α.ind s₁ = evalIndTerm α.ind s₂
    · have hraw0 :
          transRingTerm α (.bigSum v s₁ body) - transRingTerm α (.bigSum v s₂ body) = 0 := by
        dsimp only [transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil, evalAlgRingAt_fvar,
          evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add,
          evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum, Assignment.toMvPoly_eq_mk]
        have hs' : evalIndTermAt α.ind [] s₁ = evalIndTermAt α.ind [] s₂ := hs
        rw [hs', sub_self]
      exact derivable_transFormula_eqRing_of_rawDiff Sys α (by simp [RingTerm.mulDeg_bigSum])
        (hraw0 ▸ Sys.zero _ _) hq
    · have h1 : (1 : MvPolynomial ℕ R) ∈ transAntecedent α [.eqInd s₁ s₂] := by
        rw [transAntecedent_singleton,
          transFormula_of_isPureIndex_unsat α (φ := .eqInd s₁ s₂) rfl hs]
        exact Set.mem_singleton 1
      exact derivable_of_one_mem Sys h1
        ((totalDegree_le_eqDeg_of_mem_transFormula (.eqRing _ _) α hq).trans
          (by simp [Formula.eqDeg_eqRing, RingTerm.mulDeg_bigSum]))
  | extra hex => exact hExtra hex
  | @struct Γ₀ Δ₀ Γ' Δ' hΓ hΔ _ _ _ hΔ_ind _ ih =>
    obtain ⟨d₀_deg, hd₀⟩ := ih
    let D := max d₀_deg (max (succDeg Δ₀) (2 ^ Δ₀.length * succDeg Δ'))
    refine ⟨D, fun α {q} hq ↦ ?_⟩
    have hante_sub : transAntecedent α Γ₀ ⊆ transAntecedent α Γ' := by
      intro p hp
      obtain ⟨φ, hφ, hpφ⟩ := mem_transAntecedent_iff.mp hp
      exact mem_transAntecedent_iff.mpr ⟨φ, hΓ φ hφ, hpφ⟩
    obtain ⟨q₀, hq₀, hdvd₀⟩ := exists_mem_transSuccedent_dvd_pow Δ₀ fun ψ hψ ↦
      exists_factor_dvd_of_mem_transSuccedent hq (hΔ ψ hψ)
    have hdvd_pow : q₀ ∣ q ^ (2 ^ Δ₀.length) :=
      hdvd₀.trans (pow_dvd_pow q Nat.lt_two_pow_self.le)
    obtain ⟨w, hw_eq⟩ := hdvd_pow
    have hq_deg : q.totalDegree ≤ succDeg Δ' := totalDegree_le_succDeg hΔ_ind α hq
    by_cases hpow0 : q ^ (2 ^ Δ₀.length) = 0
    · rw [eq_zero_of_pow_zero hpow0]
      exact Sys.zero _ D
    · have hq₀_ne : q₀ ≠ 0 := fun h ↦ hpow0 (by rw [hw_eq, h, zero_mul])
      have hw_ne : w ≠ 0 := fun h ↦ hpow0 (by rw [hw_eq, h, mul_zero])
      have htot_eq : w.totalDegree + q₀.totalDegree = (q ^ (2 ^ Δ₀.length)).totalDegree := by
        rw [hw_eq, mul_comm q₀ w, totalDegree_mul_of_isDomain hw_ne hq₀_ne]
      have hpow_deg : (q ^ (2 ^ Δ₀.length)).totalDegree ≤ 2 ^ Δ₀.length * succDeg Δ' :=
        (totalDegree_pow q _).trans (Nat.mul_le_mul_left _ hq_deg)
      have hq₀_der : Der (transAntecedent α Γ') q₀ D :=
        Sys.mono hante_sub (le_max_left _ _) (hd₀ α hq₀)
      have hmul_der : Der (transAntecedent α Γ') (w * q₀) D :=
        Sys.mul_left hq₀_der (le_refl q₀.totalDegree) w (le_refl w.totalDegree) (by omega)
      have hpow_der : Der (transAntecedent α Γ') (q ^ (2 ^ Δ₀.length)) D := by
        rwa [mul_comm w q₀, ← hw_eq] at hmul_der
      exact Sys.rad_two_pow hq_deg Δ₀.length (le_max_of_le_right (le_max_right _ _)) hpow_der
  | @not_left φ Γ' Δ' hpure d₀ ih =>
    obtain ⟨d₀_deg, hd₀⟩ := ih
    have hΔ_ind : ∀ ψ ∈ Δ', ψ.IsIndPC := fun ψ hψ ↦
      ((d₀.isLC_and_isIndPC hValid).2 ψ (List.mem_cons_of_mem _ hψ)).2
    let D := max d₀_deg (succDeg Δ')
    refine ⟨D, fun α {q} hq ↦ ?_⟩
    by_cases hs : SatisfiesStd (fun _ ↦ 0) α φ
    · have hns : ¬ SatisfiesStd (fun _ ↦ 0) α φ.not := not_not.mpr hs
      have h1 : (1 : MvPolynomial ℕ R) ∈ transAntecedent α (φ.not :: Γ') := by
        refine Or.inl ?_
        rw [transFormula_of_isPureIndex_unsat α (φ := φ.not) hpure hns]
        exact Set.mem_singleton 1
      exact derivable_of_one_mem Sys h1 ((totalDegree_le_succDeg hΔ_ind α hq).trans
        (le_max_right _ _))
    · have h1_mem : (1 : MvPolynomial ℕ R) ∈ transFormula α φ := by
        rw [transFormula_of_isPureIndex_unsat α hpure hs]
        exact Set.mem_singleton 1
      have hq' : q ∈ transSuccedent α (φ :: Δ') := ⟨1, h1_mem, q, hq, (one_mul q).symm⟩
      exact Sys.mono Set.subset_union_right (le_max_left _ _) (hd₀ α hq')
  | @not_right φ Γ' Δ' hpure _ ih =>
    obtain ⟨d₀_deg, hd₀⟩ := ih
    refine ⟨d₀_deg, fun α {q} hq ↦ ?_⟩
    obtain ⟨p, hp, r, hr, rfl⟩ := hq
    by_cases hs : SatisfiesStd (fun _ ↦ 0) α φ
    · have hns : ¬ SatisfiesStd (fun _ ↦ 0) α φ.not := not_not.mpr hs
      rw [transFormula_of_isPureIndex_unsat α (φ := φ.not) hpure hns, Set.mem_singleton_iff] at hp
      rw [hp, one_mul]
      have hφ0 : transFormula α φ = {0} := transFormula_of_isPureIndex_sat α hpure hs
      have hder0 : Der (transAntecedent α Γ' ∪ {0}) r d₀_deg := by
        have h := hd₀ α hr
        rwa [transAntecedent, hφ0, Set.union_comm] at h
      exact derivable_drop_zero Sys hder0
    · have hs_not : SatisfiesStd (fun _ ↦ 0) α φ.not := hs
      rw [transFormula_of_isPureIndex_sat α (φ := φ.not) hpure hs_not,
        Set.mem_singleton_iff] at hp
      rw [hp, zero_mul]
      exact Sys.zero _ d₀_deg
  | @or_right φ ψ Γ' Δ' _ ih =>
    obtain ⟨d₀_deg, hd₀⟩ := ih
    refine ⟨d₀_deg, fun α {q} hq ↦ ?_⟩
    have heq : transSuccedent α ((φ.or ψ) :: Δ') = transSuccedent α (φ :: ψ :: Δ') := by
      simp [transSuccedent, transFormula_or, eqSetMul_assoc]
    exact hd₀ α (heq ▸ hq)
  | @and_left φ ψ Γ' Δ' d₀ ih =>
    obtain ⟨d₀_deg, hd₀⟩ := ih
    have hΔ_ind : ∀ χ ∈ Δ', χ.IsIndPC := fun χ hχ ↦ ((d₀.isLC_and_isIndPC hValid).2 χ hχ).2
    let D := max d₀_deg (succDeg Δ')
    refine ⟨D, fun α {q} hq ↦ ?_⟩
    by_cases hp : (φ.and ψ).isPureIndex = true
    · obtain ⟨hp₁, hp₂⟩ := Bool.and_eq_true_iff.mp hp
      by_cases hs : SatisfiesStd (fun _ ↦ 0) α (φ.and ψ)
      · obtain ⟨hs₁, hs₂⟩ := hs
        have hf₁ : transFormula α φ = {0} := transFormula_of_isPureIndex_sat α hp₁ hs₁
        have hf₂ : transFormula α ψ = {0} := transFormula_of_isPureIndex_sat α hp₂ hs₂
        have hder0 : Der (transAntecedent α ((φ.and ψ) :: Γ') ∪ {0}) q d₀_deg := by
          have h := hd₀ α hq
          rw [transAntecedent, transAntecedent, hf₁, hf₂, ← Set.union_assoc,
            Set.union_self] at h
          exact Sys.mono (fun x hx ↦ Or.elim hx Or.inr (fun hΓ ↦ Or.inl (Or.inr hΓ))) le_rfl h
        exact Sys.mono (fun _ h ↦ h) (le_max_left _ _) (derivable_drop_zero Sys hder0)
      · have h1 : (1 : MvPolynomial ℕ R) ∈ transAntecedent α ((φ.and ψ) :: Γ') := by
          refine Or.inl ?_
          rw [transFormula_of_isPureIndex_unsat α hp hs]
          exact Set.mem_singleton 1
        exact derivable_of_one_mem Sys h1 ((totalDegree_le_succDeg hΔ_ind α hq).trans
          (le_max_right _ _))
    · have heq : transAntecedent α ((φ.and ψ) :: Γ') = transAntecedent α (φ :: ψ :: Γ') := by
        simp only [transAntecedent]
        rw [transFormula_and_of_not_isPureIndex α hp]
        exact Set.union_assoc _ _ _
      rw [heq]
      exact Sys.mono (fun _ h ↦ h) (le_max_left _ _) (hd₀ α hq)
  | @and_right φ ψ Γ' Δ' _ _ ih₁ ih₂ =>
    obtain ⟨d₁_deg, hd₁⟩ := ih₁
    obtain ⟨d₂_deg, hd₂⟩ := ih₂
    let D := max d₁_deg d₂_deg
    refine ⟨D, fun α {q} hq ↦ ?_⟩
    obtain ⟨p, hp, r, hr, rfl⟩ := hq
    by_cases hpure : (φ.and ψ).isPureIndex = true
    · obtain ⟨hp₁, hp₂⟩ := Bool.and_eq_true_iff.mp hpure
      by_cases hs₁ : SatisfiesStd (fun _ ↦ 0) α φ
      · by_cases hs₂ : SatisfiesStd (fun _ ↦ 0) α ψ
        · have hs : SatisfiesStd (fun _ ↦ 0) α (φ.and ψ) := ⟨hs₁, hs₂⟩
          rw [transFormula_of_isPureIndex_sat α hpure hs, Set.mem_singleton_iff] at hp
          rw [hp, zero_mul]
          exact Sys.zero _ D
        · have hns : ¬ SatisfiesStd (fun _ ↦ 0) α (φ.and ψ) := fun h ↦ hs₂ h.2
          rw [transFormula_of_isPureIndex_unsat α hpure hns, Set.mem_singleton_iff] at hp
          have hp₂_mem : (1 : MvPolynomial ℕ R) ∈ transFormula α ψ := by
            rw [transFormula_of_isPureIndex_unsat α hp₂ hs₂]
            exact Set.mem_singleton 1
          rw [hp]
          exact Sys.mono (fun _ h ↦ h) (le_max_right _ _)
            (hd₂ α ⟨1, hp₂_mem, r, hr, rfl⟩)
      · have hns : ¬ SatisfiesStd (fun _ ↦ 0) α (φ.and ψ) := fun h ↦ hs₁ h.1
        rw [transFormula_of_isPureIndex_unsat α hpure hns, Set.mem_singleton_iff] at hp
        have hp₁_mem : (1 : MvPolynomial ℕ R) ∈ transFormula α φ := by
          rw [transFormula_of_isPureIndex_unsat α hp₁ hs₁]
          exact Set.mem_singleton 1
        rw [hp]
        exact Sys.mono (fun _ h ↦ h) (le_max_left _ _)
          (hd₁ α ⟨1, hp₁_mem, r, hr, rfl⟩)
    · rw [transFormula_and_of_not_isPureIndex α hpure] at hp
      rcases hp with hp₁ | hp₂
      · exact Sys.mono (fun _ h ↦ h) (le_max_left _ _) (hd₁ α ⟨p, hp₁, r, hr, rfl⟩)
      · exact Sys.mono (fun _ h ↦ h) (le_max_right _ _) (hd₂ α ⟨p, hp₂, r, hr, rfl⟩)
  | @or_left φ ψ Γ' Δ' d₁ d₂ ih₁ ih₂ =>
    obtain ⟨d₁_deg, hd₁⟩ := ih₁
    obtain ⟨d₂_deg, hd₂⟩ := ih₂
    have hw₁ := d₁.isLC_and_isIndPC hValid
    have hw₂ := d₂.isLC_and_isIndPC hValid
    have hφ_ind : φ.IsIndPC := (hw₁.1 φ List.mem_cons_self).2
    have hψ_ind : ψ.IsIndPC := (hw₂.1 ψ List.mem_cons_self).2
    have hΓ_ind : ∀ χ ∈ Γ', χ.IsIndPC := fun χ hχ ↦ (hw₁.1 χ (List.mem_cons_of_mem _ hχ)).2
    have hΔ_ind : ∀ χ ∈ Δ', χ.IsIndPC := fun χ hχ ↦ (hw₁.2 χ hχ).2
    let D_mid := max (2 * φ.eqDeg + 2 * d₂_deg) (max (φ.eqDeg + ψ.eqDeg) (φ.eqDeg + anteDeg Γ'))
    let D_all := max (2 * succDeg Δ' + 2 * d₁_deg) (max D_mid (succDeg Δ' + anteDeg Γ'))
    refine ⟨D_all, fun α {q} hq ↦ ?_⟩
    let S_or := transAntecedent α ((φ.or ψ) :: Γ')
    have hq_deg : q.totalDegree ≤ succDeg Δ' := totalDegree_le_succDeg hΔ_ind α hq
    -- Step 1: for every `p₁ ∈ transFormula α φ`, derive `p₁ * q` from `S_or` in degree `D_mid`.
    have hp₁q : ∀ p₁ ∈ transFormula α φ, Der S_or (p₁ * q) D_mid := by
      intro p₁ hp₁
      have hp₁_deg : p₁.totalDegree ≤ φ.eqDeg :=
        totalDegree_le_eqDeg_of_mem_transFormula hφ_ind α hp₁
      have hsc := Sys.scale_set (hd₂ α hq) hp₁_deg
      have hsc' : Der (S_or ∪ eqSetMul {p₁} (transAntecedent α (ψ :: Γ'))) (p₁ * q)
          (2 * φ.eqDeg + 2 * d₂_deg) :=
        Sys.mono Set.subset_union_right le_rfl hsc
      refine Sys.trans_set hsc' fun t ht ↦ ?_
      rcases ht with ⟨x, hx, r, hr, rfl⟩
      rw [Set.mem_singleton_iff.mp hx]
      rcases hr with hrψ | hrS
      · have hor_mem : p₁ * r ∈ S_or := by
          refine Or.inl ?_
          rw [transFormula_or]
          exact ⟨p₁, hp₁, r, hrψ, rfl⟩
        have hdeg_pr : (p₁ * r).totalDegree ≤ φ.eqDeg + ψ.eqDeg :=
          (totalDegree_mul _ _).trans (Nat.add_le_add hp₁_deg
            (totalDegree_le_eqDeg_of_mem_transFormula hψ_ind α hrψ))
        exact Sys.ax hor_mem (hdeg_pr.trans (le_max_left _ _))
      · have hr_deg : r.totalDegree ≤ anteDeg Γ' := totalDegree_le_anteDeg hΓ_ind α hrS
        have hr_der : Der S_or r (max (φ.eqDeg + ψ.eqDeg) (φ.eqDeg + anteDeg Γ')) :=
          Sys.ax (Or.inr hrS) (hr_deg.trans (by omega))
        exact Sys.mul_left hr_der hr_deg p₁ hp₁_deg (le_max_right _ _)
    -- Step 2: scale `hd₁ α hq` by `q`, splice using `hp₁q`, and extract `q` by `.rad`.
    have hsc_q := Sys.scale_set (hd₁ α hq) hq_deg
    have hsc_q' : Der (S_or ∪ eqSetMul {q} (transAntecedent α (φ :: Γ'))) (q * q)
        (2 * succDeg Δ' + 2 * d₁_deg) :=
      Sys.mono Set.subset_union_right le_rfl hsc_q
    have hsq_der : Der S_or (q ^ 2) D_all := by
      rw [sq]
      refine Sys.trans_set hsc_q' fun t ht ↦ ?_
      rcases ht with ⟨x, hx, r, hr, rfl⟩
      rw [Set.mem_singleton_iff.mp hx]
      rcases hr with hrφ | hrS
      · rw [mul_comm q r]
        exact Sys.mono (fun _ h ↦ h) (le_max_left _ _) (hp₁q r hrφ)
      · have hr_deg : r.totalDegree ≤ anteDeg Γ' := totalDegree_le_anteDeg hΓ_ind α hrS
        have hr_der : Der S_or r (max D_mid (succDeg Δ' + anteDeg Γ')) :=
          Sys.ax (Or.inr hrS) (hr_deg.trans (by omega))
        exact Sys.mul_left hr_der hr_deg q hq_deg (le_max_right _ _)
    exact Sys.rad hsq_der (hq_deg.trans (by omega))
  | @forallInd_left v s body Γ' Δ' hs hb _ d₀ ih =>
    obtain ⟨d₀_deg, hd₀⟩ := ih
    have hΔ_ind : ∀ χ ∈ Δ', χ.IsIndPC := fun χ hχ ↦ ((d₀.isLC_and_isIndPC hValid).2 χ hχ).2
    let D := max d₀_deg (succDeg Δ')
    refine ⟨D, fun α {q} hq ↦ ?_⟩
    by_cases hp : (Formula.forallInd v body).isPureIndex = true
    · have hp_s : (body.openInd 0 s).isPureIndex = true := by
        simpa [Formula.isPureIndex_eqInd, Formula.isPureIndex_eqRing, Formula.isPureIndex_not,
          Formula.isPureIndex_or, Formula.isPureIndex_and, Formula.isPureIndex_forallInd,
          Formula.isPureIndex_existsInd, Formula.isPureIndex_forallRing,
          Formula.isPureIndex_existsRing] using Formula.isPureIndex_openInd body 0 s ▸ hp
      by_cases hs_all : SatisfiesStd (fun _ ↦ 0) α (.forallInd v body)
      · have hs_open : SatisfiesStd (fun _ ↦ 0) α (body.openInd 0 s) :=
          (satisfiesAlgAt_openInd (fun _ ↦ (0 : R)) α [] [] hs hb).mpr
            (hs_all (evalIndTerm α.ind s))
        have hf0 : transFormula α (body.openInd 0 s) = {0} :=
          transFormula_of_isPureIndex_sat α hp_s hs_open
        have hder0 : Der (transAntecedent α ((.forallInd v body) :: Γ') ∪ {0}) q d₀_deg := by
          have h := hd₀ α hq
          rw [transAntecedent, hf0, Set.union_comm] at h
          exact Sys.mono (fun x hx ↦ Or.elim hx (fun hΓ ↦ Or.inl (Or.inr hΓ)) Or.inr) le_rfl h
        exact Sys.mono (fun _ h ↦ h) (le_max_left _ _) (derivable_drop_zero Sys hder0)
      · have h1 : (1 : MvPolynomial ℕ R) ∈ transAntecedent α ((.forallInd v body) :: Γ') := by
          refine Or.inl ?_
          rw [transFormula_of_isPureIndex_unsat α hp hs_all]
          exact Set.mem_singleton 1
        exact derivable_of_one_mem Sys h1 ((totalDegree_le_succDeg hΔ_ind α hq).trans
          (le_max_right _ _))
    · have hsub : transAntecedent α ((body.openInd 0 s) :: Γ') ⊆
          transAntecedent α ((.forallInd v body) :: Γ') := by
        refine Set.union_subset_union_left _ ?_
        rw [transFormula_openInd_eq_updateInd α body.freshIndVar_notMem hs,
          transFormula_forallInd α v body.freshIndVar_notMem hp]
        intro p hp'
        exact Set.mem_iUnion.mpr ⟨_, hp'⟩
      exact Sys.mono hsub (le_max_left _ _) (hd₀ α hq)
  | @forallInd_right v i' body Γ' Δ' hb _ hi'_b hi'_Γ hi'_Δ _ ih =>
    obtain ⟨d₀_deg, hd₀⟩ := ih
    refine ⟨d₀_deg, fun α {q} hq ↦ ?_⟩
    obtain ⟨p, hp, r, hr, rfl⟩ := hq
    by_cases hpure : (Formula.forallInd v body).isPureIndex = true
    · have hp_i' : (body.openInd 0 (.fvar i')).isPureIndex = true := by
        simpa [Formula.isPureIndex_eqInd, Formula.isPureIndex_eqRing, Formula.isPureIndex_not,
          Formula.isPureIndex_or, Formula.isPureIndex_and, Formula.isPureIndex_forallInd,
          Formula.isPureIndex_existsInd, Formula.isPureIndex_forallRing,
          Formula.isPureIndex_existsRing] using
            Formula.isPureIndex_openInd body 0 (.fvar i') ▸ hpure
      by_cases hs_all : SatisfiesStd (fun _ ↦ 0) α (.forallInd v body)
      · rw [transFormula_of_isPureIndex_sat α hpure hs_all, Set.mem_singleton_iff] at hp
        rw [hp, zero_mul]
        exact Sys.zero _ d₀_deg
      · rw [transFormula_of_isPureIndex_unsat α hpure hs_all, Set.mem_singleton_iff] at hp
        have hex_m : ∃ m : ℕ, ¬ SatisfiesStd (fun _ ↦ 0) (α.updateInd i' m)
            (body.openInd 0 (.fvar i')) := by
          by_contra hall_m
          push Not at hall_m
          apply hs_all
          intro m
          have h1 := (satisfiesAlgAt_openInd (fun _ ↦ (0 : R)) (α.updateInd i' m) [] []
            (u := .fvar i') trivial hb).mp (hall_m m)
          simp only [List.nil_append, evalIndTerm_eq_at_nil, evalIndTermAt_fvar,
            Assignment.updateInd_ind_self] at h1
          exact (satisfiesAlgAt_congr (fun _ ↦ (0 : R)) [m] []
            (α₁ := α.updateInd i' m) (α₂ := α) (φ := body)
            (fun w hw ↦ by
              have hne : w ≠ i' := fun h ↦ hi'_b (h ▸ hw)
              simp [Assignment.updateInd_eq_mk, hne]) (fun _ _ ↦ rfl)).mp h1
        obtain ⟨m, hm_not⟩ := hex_m
        have h1_mem : (1 : MvPolynomial ℕ R) ∈
            transFormula (α.updateInd i' m) (body.openInd 0 (.fvar i')) := by
          rw [transFormula_of_isPureIndex_unsat _ hp_i' hm_not]
          exact Set.mem_singleton 1
        have hr' : r ∈ transSuccedent (α.updateInd i' m) Δ' := by
          rwa [transSuccedent_updateInd_of_not_free α hi'_Δ m]
        have hder := hd₀ (α.updateInd i' m) ⟨1, h1_mem, r, hr', rfl⟩
        rw [transAntecedent_updateInd_of_not_free α hi'_Γ m] at hder
        rwa [hp]
    · rw [transFormula_forallInd α v hi'_b hpure] at hp
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hp
      have hr' : r ∈ transSuccedent (α.updateInd i' m) Δ' := by
        rwa [transSuccedent_updateInd_of_not_free α hi'_Δ m]
      have hder := hd₀ (α.updateInd i' m) ⟨p, hm, r, hr', rfl⟩
      rwa [transAntecedent_updateInd_of_not_free α hi'_Γ m] at hder
  | @existsInd_left v i' body Γ' Δ' hb hpure hi'_b hi'_Γ hi'_Δ d₀ ih =>
    obtain ⟨d₀_deg, hd₀⟩ := ih
    have hΔ_ind : ∀ χ ∈ Δ', χ.IsIndPC := fun χ hχ ↦ ((d₀.isLC_and_isIndPC hValid).2 χ hχ).2
    let D := max d₀_deg (succDeg Δ')
    refine ⟨D, fun α {q} hq ↦ ?_⟩
    have hp_ex : (Formula.existsInd v body).isPureIndex = true := hpure
    have hp_i' : (body.openInd 0 (.fvar i')).isPureIndex = true := by
      simpa using Formula.isPureIndex_openInd body 0 (.fvar i') ▸ hpure
    by_cases hex : SatisfiesStd (fun _ ↦ 0) α (.existsInd v body)
    · obtain ⟨m, hm⟩ := hex
      have hm_open : SatisfiesStd (fun _ ↦ 0) (α.updateInd i' m) (body.openInd 0 (.fvar i')) := by
        refine (satisfiesAlgAt_openInd (fun _ ↦ (0 : R)) (α.updateInd i' m) [] []
          (u := .fvar i') trivial hb).mpr ?_
        simp only [List.nil_append, evalIndTerm_eq_at_nil, evalIndTermAt_fvar,
          Assignment.updateInd_ind_self]
        exact (satisfiesAlgAt_congr (fun _ ↦ (0 : R)) [m] []
          (α₁ := α) (α₂ := α.updateInd i' m) (φ := body)
          (fun w hw ↦ by
            have hne : w ≠ i' := fun h ↦ hi'_b (h ▸ hw)
            simp [Assignment.updateInd_eq_mk, hne]) (fun _ _ ↦ rfl)).mp hm
      have hf0 : transFormula (α.updateInd i' m) (body.openInd 0 (.fvar i')) = {0} :=
        transFormula_of_isPureIndex_sat _ hp_i' hm_open
      have hq' : q ∈ transSuccedent (α.updateInd i' m) Δ' := by
        rwa [transSuccedent_updateInd_of_not_free α hi'_Δ m]
      have hder := hd₀ (α.updateInd i' m) hq'
      rw [transAntecedent, hf0, transAntecedent_updateInd_of_not_free α hi'_Γ m,
        Set.union_comm] at hder
      exact Sys.mono Set.subset_union_right (le_max_left _ _) (derivable_drop_zero Sys hder)
    · have h1 : (1 : MvPolynomial ℕ R) ∈ transAntecedent α ((.existsInd v body) :: Γ') := by
        refine Or.inl ?_
        rw [transFormula_of_isPureIndex_unsat α hp_ex hex]
        exact Set.mem_singleton 1
      exact derivable_of_one_mem Sys h1 ((totalDegree_le_succDeg hΔ_ind α hq).trans
        (le_max_right _ _))
  | @existsInd_right v s body Γ' Δ' hs hb hpure _ ih =>
    obtain ⟨d₀_deg, hd₀⟩ := ih
    refine ⟨d₀_deg, fun α {q} hq ↦ ?_⟩
    obtain ⟨p, hp, r, hr, rfl⟩ := hq
    have hp_ex : (Formula.existsInd v body).isPureIndex = true := hpure
    have hp_s : (body.openInd 0 s).isPureIndex = true := by
      simpa using Formula.isPureIndex_openInd body 0 s ▸ hpure
    by_cases hex : SatisfiesStd (fun _ ↦ 0) α (.existsInd v body)
    · rw [transFormula_of_isPureIndex_sat α hp_ex hex, Set.mem_singleton_iff] at hp
      rw [hp, zero_mul]
      exact Sys.zero _ d₀_deg
    · rw [transFormula_of_isPureIndex_unsat α hp_ex hex, Set.mem_singleton_iff] at hp
      have hns : ¬ SatisfiesStd (fun _ ↦ 0) α (body.openInd 0 s) := fun hso ↦
        hex ⟨evalIndTerm α.ind s,
          (satisfiesAlgAt_openInd (fun _ ↦ (0 : R)) α [] [] hs hb).mp hso⟩
      have h1_mem : (1 : MvPolynomial ℕ R) ∈ transFormula α (body.openInd 0 s) := by
        rw [transFormula_of_isPureIndex_unsat α hp_s hns]
        exact Set.mem_singleton 1
      rw [hp]
      exact hd₀ α ⟨1, h1_mem, r, hr, rfl⟩
  | @forallRing_left y t body Γ' Δ' hrq ht hb hb_ind _ ih =>
    obtain ⟨d₀_deg, hd₀⟩ := ih
    obtain ⟨d_fr, hfr⟩ := hForallRingLeft hrq y ht hb hb_ind
    refine ⟨max d₀_deg d_fr, fun α {q} hq ↦ ?_⟩
    have hder0 : Der (transAntecedent α ((.forallRing y body) :: Γ') ∪
        transFormula α (body.openRing 0 t)) q d₀_deg :=
      Sys.mono (fun x hx ↦ Or.elim hx Or.inr (fun hΓ ↦ Or.inl (Or.inr hΓ))) le_rfl (hd₀ α hq)
    exact Sys.trans_set hder0 fun r hr ↦
      Sys.mono Set.subset_union_left le_rfl (hfr α hr)
  | @forallRing_right y y' body Γ' Δ' _ _ _ hy'_b hy'_Γ hy'_Δ _ ih =>
    obtain ⟨d₀_deg, hd₀⟩ := ih
    refine ⟨d₀_deg, fun α {q} hq ↦ ?_⟩
    obtain ⟨p, hp, r, hr, rfl⟩ := hq
    rw [transFormula_forallRing α y hy'_b] at hp
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hp
    have hr' : r ∈ transSuccedent (α.updateRing y' a) Δ' := by
      rwa [transSuccedent_updateRing_of_not_free α hy'_Δ a]
    have hder := hd₀ (α.updateRing y' a) ⟨p, ha, r, hr', rfl⟩
    rwa [transAntecedent_updateRing_of_not_free α hy'_Γ a] at hder
  | @ind i' s body Γ' Δ' hs _ hInd hi'_b hi'_Γ hi'_Δ d₀ ih =>
    obtain ⟨d₀_deg, hd₀⟩ := ih
    have hw₀ := d₀.isLC_and_isIndPC hValid
    have hΓ_ind : ∀ χ ∈ Γ', χ.IsIndPC := fun χ hχ ↦ (hw₀.1 χ (List.mem_cons_of_mem _ hχ)).2
    have hΔ_ind : ∀ χ ∈ Δ', χ.IsIndPC := fun χ hχ ↦ (hw₀.2 χ (List.mem_cons_of_mem _ hχ)).2
    let D_ind := max (2 * (body.eqDeg + succDeg Δ') + 2 * d₀_deg)
      (max (2 * body.eqDeg + succDeg Δ') (body.eqDeg + succDeg Δ' + anteDeg Γ'))
    refine ⟨D_ind, fun α {q} hq ↦ ?_⟩
    obtain ⟨p_s, hp_s, r, hr, rfl⟩ := hq
    let φ_m : ℕ → Set (MvPolynomial ℕ R) := fun m ↦
      transFormula (α.updateInd i' m) (body.openInd 0 (.fvar i'))
    let S := transAntecedent α Γ'
    have hφ0_eq : transFormula α (body.openInd 0 .zero) = φ_m 0 :=
      transFormula_openInd_eq_updateInd α hi'_b IndTerm.zero_isLC
    have hφs_eq : transFormula α (body.openInd 0 s) = φ_m (transIndTerm α.ind s) :=
      transFormula_openInd_eq_updateInd α hi'_b hs
    have hr_deg : r.totalDegree ≤ succDeg Δ' := totalDegree_le_succDeg hΔ_ind α hr
    have hφ_deg : ∀ m {p}, p ∈ φ_m m → p.totalDegree ≤ body.eqDeg := by
      intro m p hp
      exact (totalDegree_le_eqDeg_of_mem_transFormula (hInd.openInd 0 (.fvar i')) _ hp).trans
        (by simp)
    -- Uniform constant-degree induction along `m : ℕ`:
    have hind_m : ∀ (m : ℕ) {p_m : MvPolynomial ℕ R}, p_m ∈ φ_m m →
        Der (φ_m 0 ∪ S) (p_m * r) D_ind := by
      intro m
      induction m with
      | zero =>
        intro p₀ hp₀
        have hp₀_deg := hφ_deg 0 hp₀
        have hp₀_der : Der (φ_m 0 ∪ S) p₀ D_ind :=
          Sys.ax (Or.inl hp₀) (hp₀_deg.trans (by omega))
        simpa [mul_comm] using Sys.mul_left hp₀_der hp₀_deg r hr_deg (by omega)
      | succ k ihk =>
        intro p_next hp_next
        let β := α.updateInd i' k
        have hp_next_deg := hφ_deg (k + 1) hp_next
        have hsucc_eq : transFormula β (body.openInd 0 (.succ (.fvar i'))) = φ_m (k + 1) := by
          have h1 := transFormula_openInd_eq_updateInd β hi'_b
            (IndTerm.succ_isLC (s := .fvar i') trivial)
          have h_ev : transIndTerm β.ind (.succ (.fvar i')) = k + 1 := by
            simp [transIndTerm_eq_evalIndTerm, evalIndTerm_eq_at_nil, evalIndTermAt_fvar,
              evalIndTermAt_app, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
              IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app, one_ne_zero,
              β, Assignment.updateInd_eq_mk]
          have h_idem : β.updateInd i' (k + 1) = α.updateInd i' (k + 1) := by
            cases α
            simp [β, Assignment.updateInd_eq_mk]
          rw [h_ev, h_idem] at h1
          exact h1
        have hr_β : r ∈ transSuccedent β Δ' := by
          rwa [transSuccedent_updateInd_of_not_free α hi'_Δ k]
        have hstep_β : Der (φ_m k ∪ S) (p_next * r) d₀_deg := by
          have h := hd₀ β ⟨p_next, hsucc_eq.symm ▸ hp_next, r, hr_β, rfl⟩
          rwa [transAntecedent, transAntecedent_updateInd_of_not_free α hi'_Γ k] at h
        have hpr_deg : (p_next * r).totalDegree ≤ body.eqDeg + succDeg Δ' :=
          (totalDegree_mul _ _).trans (Nat.add_le_add hp_next_deg hr_deg)
        have hsc := Sys.scale_set hstep_β hpr_deg
        have hsc' : Der ((φ_m 0 ∪ S) ∪ eqSetMul {p_next * r} (φ_m k ∪ S))
            ((p_next * r) * (p_next * r)) D_ind :=
          Sys.mono Set.subset_union_right (le_max_left _ _) hsc
        have hsq_der : Der (φ_m 0 ∪ S) ((p_next * r) ^ 2) D_ind := by
          rw [sq, ← max_self D_ind]
          refine Sys.trans_set hsc' fun t ht ↦ ?_
          obtain ⟨_, rfl, u, hu, rfl⟩ := ht
          rcases hu with huk | huS
          · have huk_r := ihk huk
            have huk_deg : (u * r).totalDegree ≤ body.eqDeg + succDeg Δ' :=
              (totalDegree_mul _ _).trans (Nat.add_le_add (hφ_deg k huk) hr_deg)
            have hrew : p_next * r * u = p_next * (u * r) := by ring
            rw [hrew]
            exact Sys.mul_left huk_r huk_deg p_next hp_next_deg (by omega)
          · have hu_deg : u.totalDegree ≤ anteDeg Γ' := totalDegree_le_anteDeg hΓ_ind α huS
            have hu_der : Der (φ_m 0 ∪ S) u D_ind :=
              Sys.ax (Or.inr huS) (hu_deg.trans (by omega))
            exact Sys.mul_left hu_der hu_deg (p_next * r) hpr_deg (by omega)
        exact Sys.rad hsq_der (hpr_deg.trans (by omega))
    have hfin := hind_m (transIndTerm α.ind s) (hφs_eq ▸ hp_s)
    rwa [transAntecedent, hφ0_eq]
  | @cut ψ Γ' Δ' _ _ d₁ _ ih₁ ih₂ =>
    obtain ⟨d₁_deg, hd₁⟩ := ih₁
    obtain ⟨d₂_deg, hd₂⟩ := ih₂
    have hw₁ := d₁.isLC_and_isIndPC hValid
    have hΓ_ind : ∀ χ ∈ Γ', χ.IsIndPC := fun χ hχ ↦ (hw₁.1 χ hχ).2
    have hΔ_ind : ∀ χ ∈ Δ', χ.IsIndPC := fun χ hχ ↦ (hw₁.2 χ (List.mem_cons_of_mem _ hχ)).2
    let D := max (2 * succDeg Δ' + 2 * d₂_deg) (max d₁_deg (succDeg Δ' + anteDeg Γ'))
    refine ⟨D, fun α {q} hq ↦ ?_⟩
    let S := transAntecedent α Γ'
    have hq_deg : q.totalDegree ≤ succDeg Δ' := totalDegree_le_succDeg hΔ_ind α hq
    have hsc := Sys.scale_set (hd₂ α hq) hq_deg
    have hsc' : Der (S ∪ eqSetMul {q} (transAntecedent α (ψ :: Γ'))) (q * q)
        (2 * succDeg Δ' + 2 * d₂_deg) :=
      Sys.mono Set.subset_union_right le_rfl hsc
    have hsq_der : Der S (q ^ 2) D := by
      rw [sq]
      refine Sys.trans_set hsc' fun t ht ↦ ?_
      rcases ht with ⟨x, hx, u, hu, rfl⟩
      rw [Set.mem_singleton_iff.mp hx]
      rcases hu with huψ | huS
      · rw [mul_comm q u]
        exact Sys.mono (fun _ h ↦ h) (le_max_left _ _) (hd₁ α ⟨u, huψ, q, hq, rfl⟩)
      · have hu_deg : u.totalDegree ≤ anteDeg Γ' := totalDegree_le_anteDeg hΓ_ind α huS
        have hu_der : Der S u (max d₁_deg (succDeg Δ' + anteDeg Γ')) :=
          Sys.ax huS (hu_deg.trans (by omega))
        exact Sys.mul_left hu_der hu_deg q hq_deg (le_max_right _ _)
    exact Sys.rad hsq_der (hq_deg.trans (by omega))

/-! ### 4. Headline Translation Theorems (`thm:transLKR`, `thm:transTPC`, and §8 `TSoS`) -/

/-- **Theorem `thm:transLKR` (Ring-Quantifier-Free Regime, Arbitrary Field `R`)**
(`BA-SoS-full-version.tex:2189-2196`): for any field `R` and any ring-quantifier-free derivation
`LKRNoRingQDerivable R Γ Δ` with `Γ, Δ ⊆ Φ_=^R`, there exists a uniform constant degree `d` such
that `PCRad` derives every polynomial in $\langle \Delta \rangle_\alpha^R$ from $\langle \Gamma
\rangle_\alpha^L$ in degree `≤ d` uniformly across all assignments `α`. -/
theorem transLKR_noRingQ {R : Type*} [Field R] {Γ Δ : List (Formula R)}
    (hΓ : ∀ φ ∈ Γ, φ.IsIndPC) (hΔ : ∀ ψ ∈ Δ, ψ.IsIndPC)
    (hder : LKRNoRingQDerivable R Γ Δ) :
    ∃ d : ℕ, ∀ (α : Assignment R) {q : MvPolynomial ℕ R},
      q ∈ transSuccedent α Δ → PCRadDerivable (transAntecedent α Γ) q d := by
  obtain ⟨c, h, d₀⟩ := hder
  obtain ⟨h', d_cf⟩ := d₀.eliminate_free_cuts (isValidSeqAx_empty R)
  have d_sub := d_cf.toLKIndPC (isValidSeqAx_empty R) hΓ hΔ
  exact lkIndPC_translate_gen isAlgProofSys_pcrad (isValidSeqAx_empty R)
    (fun hex ↦ False.elim hex) (fun hrq ↦ False.elim hrq) d_sub

/-- **Theorem `thm:transTPC` (Ring-Quantifier-Free Regime, Arbitrary Field `R`)**
(`BA-SoS-full-version.tex:2199-2204`): if `TPCNoRingQProvable R φ.not` for `φ ∈ Φ_=^R` over any
field `R`, then `transFormula α φ` is refutable in `PCRad` within a uniform constant degree `d` for
every assignment `α`. -/
theorem transTPC_noRingQ {R : Type*} [Field R] {φ : Formula R}
    (hφ : φ.IsIndPC) (hprov : TPCNoRingQProvable R φ.not) :
    ∃ d : ℕ, ∀ α : Assignment R, PCRadRefutable (transFormula α φ) d := by
  have hseq := tpcNoRingQProvable_not_to_lkrNoRingQ hprov
  obtain ⟨d, hd⟩ := transLKR_noRingQ (List.forall_mem_singleton.mpr hφ) (by simp) hseq
  refine ⟨d, fun α ↦ ?_⟩
  have h1 := hd α (Set.mem_singleton (1 : MvPolynomial ℕ R))
  rwa [transAntecedent_singleton] at h1

/-- **Theorem `thm:transLKR` (Full $\Phi_=^{\mathcal{R}}$ Regime, Infinite Field `R`)**
(`BA-SoS-full-version.tex:2189-2196`): over any infinite field `R`, every `LKRDerivable R Γ Δ`
with `Γ, Δ ⊆ Φ_=^R` translates into uniform constant-degree `PCRad` derivations. -/
theorem transLKR_field_infinite {R : Type*} [Field R] [Infinite R] {Γ Δ : List (Formula R)}
    (hΓ : ∀ φ ∈ Γ, φ.IsIndPC) (hΔ : ∀ ψ ∈ Δ, ψ.IsIndPC)
    (hder : LKRDerivable R Γ Δ) :
    ∃ d : ℕ, ∀ (α : Assignment R) {q : MvPolynomial ℕ R},
      q ∈ transSuccedent α Δ → PCRadDerivable (transAntecedent α Γ) q d := by
  obtain ⟨c, h, d₀⟩ := hder
  obtain ⟨h', d_cf⟩ := d₀.eliminate_free_cuts (isValidSeqAx_empty R)
  have d_sub := d_cf.toLKIndPC (isValidSeqAx_empty R) hΓ hΔ
  exact lkIndPC_translate_gen isAlgProofSys_pcrad (isValidSeqAx_empty R)
    (fun hex ↦ False.elim hex)
    (fun _ y {t} {body} ht hb hb_ind ↦
      ⟨body.bvarDeg 0 * t.mulDeg + body.eqDeg,
        fun α {q} hq ↦ pcradDerivable_openRing_of_forallRing y ht hb hb_ind α q hq⟩)
    d_sub

/-- **Theorem `thm:transTPC` (Full $\Phi_=^{\mathcal{R}}$ Regime, Infinite Field `R`)**
(`BA-SoS-full-version.tex:2199-2204`): if $\mathsf{TPC}_{\mathcal{R}} \vdash \neg \varphi$ for
`φ ∈ Φ_=^R` over an infinite field `R`, then $\langle \varphi \rangle_\alpha$ has uniform
constant-degree `PCRad` refutations across all assignments `α`. -/
theorem transTPC_field_infinite {R : Type*} [Field R] [Infinite R] {φ : Formula R}
    (hφ : φ.IsIndPC) (hprov : TPCProvable R φ.not) :
    ∃ d : ℕ, ∀ α : Assignment R, PCRadRefutable (transFormula α φ) d := by
  have hseq := tpcProvable_not_to_lkr hprov
  obtain ⟨d, hd⟩ := transLKR_field_infinite (List.forall_mem_singleton.mpr hφ) (by simp) hseq
  refine ⟨d, fun α ↦ ?_⟩
  have h1 := hd α (Set.mem_singleton (1 : MvPolynomial ℕ R))
  rwa [transAntecedent_singleton] at h1

private theorem sosSeqAx_translate {Γ Δ : List (Formula ℝ)} (hex : SoSSeqAx Γ Δ) :
    ∃ d : ℕ, ∀ (α : Assignment ℝ) {q : MvPolynomial ℕ ℝ},
      q ∈ transSuccedent α Δ →
        PCPlusDerivable (transAntecedent α Γ ∪ boolAxiomSet ℕ ℝ) q d := by
  classical
  cases hex with
  | @boolean s _ =>
    refine ⟨2, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton] at hq
    let v := evalIndTerm α.ind s
    let bv : MvPolynomial ℕ ℝ := X v ^ 2 - X v
    have hmem_bool : bv ∈ transAntecedent α [] ∪ boolAxiomSet ℕ ℝ :=
      Or.inr ⟨v, rfl⟩
    have hb_der : PCPlusDerivable (transAntecedent α [] ∪ boolAxiomSet ℕ ℝ) bv 2 :=
      ⟨[bv], .ax .nil hmem_bool, List.mem_cons_self, by
        simp only [proofDegree_cons, proofDegree_nil, Nat.max_zero, bv]
        exact (totalDegree_sub _ _).trans (max_le
          ((totalDegree_pow (X v) 2).trans (by have := totalDegree_X_le (R := ℝ) v; omega))
          ((totalDegree_X_le v).trans (by decide)))⟩
    have hrew : transRingTerm α (.mul (.oracle s) (.sub (.one ℝ) (.oracle s))) -
        transRingTerm α (.zero ℝ) =
        C (-1 : ℝ) * bv + C 0 * bv := by
      dsimp only [transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil, evalAlgRingAt_fvar,
        evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add,
        evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum, Assignment.toMvPoly_eq_mk,
        RingTerm.sub_eq_add_neg, RingTerm.one_eq_const, RingTerm.zero_eq_const,
        RingTerm.const_eq_app, bv, v, evalIndTerm_eq_at_nil]
      simp only [map_neg, map_one, map_zero]
      ring
    have hraw_deg : (transRingTerm α (.mul (.oracle s) (.sub (.one ℝ) (.oracle s))) -
        transRingTerm α (.zero ℝ)).totalDegree ≤ 2 := by
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_transRingTerm_le α _).trans (by
          simp [RingTerm.mulDeg_oracle, RingTerm.mulDeg_app, RingTerm.mulDeg_add,
            RingTerm.mulDeg_neg, RingTerm.mulDeg_mul, RingTerm.sub_eq_add_neg,
            RingTerm.one_eq_const, RingTerm.const_eq_app])
      · exact (totalDegree_transRingTerm_le α _).trans (by
          simp [RingTerm.mulDeg_app, RingTerm.zero_eq_const, RingTerm.const_eq_app])
    have hraw_der : PCPlusDerivable (transAntecedent α [] ∪ boolAxiomSet ℕ ℝ)
        (transRingTerm α (.mul (.oracle s) (.sub (.one ℝ) (.oracle s))) -
          transRingTerm α (.zero ℝ)) 2 :=
      hrew ▸ isAlgProofSys_pcPlusBool.add (-1) 0 hb_der hb_der (hrew ▸ hraw_deg)
    exact derivable_transFormula_eqRing_of_rawDiff isAlgProofSys_pcPlusBool α
      (by simp [RingTerm.mulDeg_oracle, RingTerm.mulDeg_app, RingTerm.mulDeg_add,
        RingTerm.mulDeg_neg, RingTerm.mulDeg_mul, RingTerm.sub_eq_add_neg,
        RingTerm.one_eq_const, RingTerm.zero_eq_const, RingTerm.const_eq_app])
      hraw_der hq
  | @sos v s_j s_n body hj _ hb =>
    let D := 2 * body.mulDeg
    refine ⟨D, fun α {q} hq ↦ ?_⟩
    rw [transSuccedent_singleton] at hq
    let S := transAntecedent α [.eqRing (.bigSum v s_n (.sq body)) (.zero ℝ), .ltInd s_j s_n]
    let m := evalIndTerm α.ind s_j
    let N := evalIndTerm α.ind s_n
    by_cases hmN : m < N
    · let g : ℕ → MvPolynomial ℕ ℝ := fun i ↦
        evalAlgRingAt MvPolynomial.X α.toMvPoly [i] [] body
      have hg_deg : ∀ i, (g i).totalDegree ≤ body.mulDeg := by
        intro i
        let i₀ := freshVarOfFinset body.freeIndVars
        have hi_eq : evalAlgRingAt MvPolynomial.X α.toMvPoly [i] [] body =
            transRingTerm (α.updateInd i₀ i) (body.openInd 0 (.fvar i₀)) := by
          have hop := evalAlgRingAt_openInd MvPolynomial.X
            (α.updateInd i₀ i).toMvPoly [] [] (u := .fvar i₀) trivial hb
          simp only [List.length_nil, List.nil_append, evalIndTerm_eq_at_nil,
            evalIndTermAt_fvar, Assignment.toMvPoly_eq_mk,
            Assignment.updateInd_ind_self] at hop
          dsimp only [transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil,
            Assignment.toMvPoly_eq_mk]
          rw [hop]
          exact evalAlgRingAt_congr MvPolynomial.X [i] []
            (α₁ := α.toMvPoly) (α₂ := (α.updateInd i₀ i).toMvPoly) (t := body)
            (fun w hw ↦ by
              have hi₀ : i₀ ∉ body.freeIndVars := freshVarOfFinset_notMem body.freeIndVars
              have hne : w ≠ i₀ := fun h ↦ hi₀ (h ▸ hw)
              simp [Assignment.toMvPoly_eq_mk, Assignment.updateInd_eq_mk, hne])
            (fun _ _ ↦ rfl)
        dsimp only [g]
        rw [hi_eq]
        exact (totalDegree_transRingTerm_le _ _).trans (by
          have hopen_deg : ∀ (k : ℕ) (w : RingTerm ℝ),
              (w.openInd k (.fvar i₀)).mulDeg = w.mulDeg := by
            intro k w; induction w generalizing k with
            | fvar _ | bvar _ | oracle _ | app _ _ _ => rfl
            | add _ _ ih₁ ih₂ => simp [RingTerm.openInd_add, RingTerm.mulDeg_add, ih₁ k, ih₂ k]
            | neg _ ih => exact ih k
            | mul _ _ ih₁ ih₂ => simp [RingTerm.openInd_mul, RingTerm.mulDeg_mul, ih₁ k, ih₂ k]
            | bigSum _ _ _ ih => exact ih (k + 1)
          rw [hopen_deg 0 body])
      have hsum_raw := derivable_rawDiff_of_eqRing isAlgProofSys_pcPlusBool (S := S) α
        (t₁ := .bigSum v s_n (.sq body)) (t₂ := .zero ℝ) (fun _ h ↦ Or.inl h)
      have hsum_eq : transRingTerm α (.bigSum v s_n (.sq body)) - transRingTerm α (.zero ℝ) =
          ∑ i ∈ Finset.range N, (g i) ^ 2 := by
        dsimp only [transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil, evalAlgRingAt_fvar,
          evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add,
          evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum, RingTerm.sq_eq_mul_self,
          RingTerm.zero_eq_const, RingTerm.const_eq_app, g, N]
        rw [map_zero, sub_zero]
        exact Finset.sum_congr rfl fun i _ ↦ (sq (g i)).symm
      have hd_sum : max (RingTerm.bigSum v s_n body.sq).mulDeg (RingTerm.zero ℝ).mulDeg = D := by
        simp [RingTerm.mulDeg_app, RingTerm.mulDeg_mul, RingTerm.mulDeg_bigSum,
          RingTerm.sq_eq_mul_self, RingTerm.zero_eq_const, RingTerm.const_eq_app, D]
        omega
      rw [hsum_eq, hd_sum] at hsum_raw
      let restIdx := ((Finset.range N).erase m).toList
      have hsplit : ∑ i ∈ Finset.range N, (g i) ^ 2 =
          (g m) ^ 2 + ((restIdx.map g).map fun u ↦ u ^ 2).sum := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hmN), List.map_map]
        congr 1
        exact (((Finset.range N).erase m).sum_map_toList _).symm
      rw [hsplit] at hsum_raw
      obtain ⟨ls, hls, hm_ls, hd_ls⟩ := hsum_raw
      have hgm2_deg : ((g m) ^ 2).totalDegree ≤ D :=
        (totalDegree_pow (g m) 2).trans (Nat.mul_le_mul_left 2 (hg_deg m))
      have hgm_deg : (g m).totalDegree ≤ D := (hg_deg m).trans (by omega)
      have hgm_der : PCPlusDerivable (S ∪ boolAxiomSet ℕ ℝ) (g m) D :=
        ⟨g m :: (g m) ^ 2 :: ls,
          .rad (.sos (restIdx.map g) hls hm_ls) List.mem_cons_self,
          List.mem_cons_self,
          by simp only [proofDegree_cons]; exact max_le hgm_deg (max_le hgm2_deg hd_ls)⟩
      have hop_eq : transRingTerm α (body.openInd 0 s_j) - transRingTerm α (.zero ℝ) = g m := by
        have hop := evalAlgRingAt_openInd MvPolynomial.X α.toMvPoly [] [] hj hb
        dsimp only [List.length_nil, List.nil_append, evalIndTerm_eq_at_nil] at hop
        dsimp only [transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil, evalAlgRingAt_fvar,
          evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add,
          evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum, RingTerm.zero_eq_const,
          RingTerm.const_eq_app, g, m, evalIndTerm_eq_at_nil]
        rw [hop, map_zero, sub_zero]; rfl
      have hopen_mulDeg : (body.openInd 0 s_j).mulDeg = body.mulDeg := by
        have hgen : ∀ (k : ℕ) (w : RingTerm ℝ), (w.openInd k s_j).mulDeg = w.mulDeg := by
          intro k w; induction w generalizing k with
          | fvar _ | bvar _ | oracle _ | app _ _ _ => rfl
          | add _ _ ih₁ ih₂ => simp [RingTerm.openInd_add, RingTerm.mulDeg_add, ih₁ k, ih₂ k]
          | neg _ ih => exact ih k
          | mul _ _ ih₁ ih₂ => simp [RingTerm.openInd_mul, RingTerm.mulDeg_mul, ih₁ k, ih₂ k]
          | bigSum _ _ _ ih => exact ih (k + 1)
        exact hgen 0 body
      exact derivable_transFormula_eqRing_of_rawDiff isAlgProofSys_pcPlusBool α
        (by simp [hopen_mulDeg, RingTerm.mulDeg_app, RingTerm.zero_eq_const,
          RingTerm.const_eq_app, D]; omega)
        (hop_eq.symm ▸ hgm_der) hq
    · have hns : ¬ SatisfiesStd (fun _ ↦ 0) α (.ltInd s_j s_n) := by
        simp only [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
          IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
          satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, evalIndTermAt_app, Fin.val_zero,
          Fin.val_one, one_ne_zero, ↓reduceIte]
        have hmN' : ¬ (evalIndTermAt α.ind [] s_j < evalIndTermAt α.ind [] s_n) := hmN
        rw [ite_eq_right hmN']
        exact Nat.zero_ne_one
      have h1 : (1 : MvPolynomial ℕ ℝ) ∈ S := by
        refine Or.inr (Or.inl ?_)
        rw [transFormula_of_isPureIndex_unsat α (φ := .ltInd s_j s_n) rfl hns]
        exact Set.mem_singleton 1
      have hopen_mulDeg : (body.openInd 0 s_j).mulDeg = body.mulDeg := by
        have hgen : ∀ (k : ℕ) (w : RingTerm ℝ), (w.openInd k s_j).mulDeg = w.mulDeg := by
          intro k w; induction w generalizing k with
          | fvar _ | bvar _ | oracle _ | app _ _ _ => rfl
          | add _ _ ih₁ ih₂ => simp [RingTerm.openInd_add, RingTerm.mulDeg_add, ih₁ k, ih₂ k]
          | neg _ ih => exact ih k
          | mul _ _ ih₁ ih₂ => simp [RingTerm.openInd_mul, RingTerm.mulDeg_mul, ih₁ k, ih₂ k]
          | bigSum _ _ _ ih => exact ih (k + 1)
        exact hgen 0 body
      have hq_deg : q.totalDegree ≤ D :=
        (totalDegree_le_eqDeg_of_mem_transFormula (.eqRing _ _) α hq).trans
          (by simp [Formula.eqDeg_eqRing, hopen_mulDeg, RingTerm.mulDeg_app,
            RingTerm.zero_eq_const, RingTerm.const_eq_app, D]; omega)
      exact derivable_of_one_mem isAlgProofSys_pcPlusBool h1 hq_deg

/-- **Section 8 Sequent Translation (`LKSos`)** (`BA-SoS-full-version.tex:3083-3118`): every
`LKSosDerivable Γ Δ` with `Γ, Δ ⊆ Φ_=^ℝ` translates into uniform constant-degree
`PCPlus + Bool` derivations. -/
theorem transLKSos {Γ Δ : List (Formula ℝ)}
    (hΓ : ∀ φ ∈ Γ, φ.IsIndPC) (hΔ : ∀ ψ ∈ Δ, ψ.IsIndPC)
    (hder : LKSosDerivable Γ Δ) :
    ∃ d : ℕ, ∀ (α : Assignment ℝ) {q : MvPolynomial ℕ ℝ},
      q ∈ transSuccedent α Δ →
        PCPlusDerivable (transAntecedent α Γ ∪ boolAxiomSet ℕ ℝ) q d := by
  obtain ⟨c, h, d₀⟩ := hder
  obtain ⟨h', d_cf⟩ := d₀.eliminate_free_cuts isValidSeqAx_sos
  have d_sub := d_cf.toLKIndPC isValidSeqAx_sos hΓ hΔ
  exact lkIndPC_translate_gen isAlgProofSys_pcPlusBool isValidSeqAx_sos
    (fun hex ↦ sosSeqAx_translate hex)
    (fun _ y {t} {body} ht hb hb_ind ↦
      ⟨body.bvarDeg 0 * t.mulDeg + body.eqDeg, fun α {q} hq ↦ by
        obtain ⟨ls, hls, hm, hd⟩ := pcradDerivable_openRing_of_forallRing y ht hb hb_ind α q hq
        exact ⟨ls, hls.toPCPlus.mono Set.subset_union_left, hm, hd⟩⟩)
    d_sub

/-- **Section 8 Forward Translation into $\mathsf{PC}^{+} + \mathsf{Bool}$**: if
$\mathsf{TSoS} \vdash \neg \varphi$ for `φ ∈ Φ_=^ℝ`, then $\langle \varphi \rangle_\alpha \cup
\mathsf{Bool}$ has uniform constant-degree `PCPlus` refutations. -/
theorem transTSoS_pcPlus {φ : Formula ℝ} (hφ : φ.IsIndPC) (hprov : TSoSProvable φ.not) :
    ∃ d : ℕ, ∀ α : Assignment ℝ,
      PCPlusRefutable (transFormula α φ ∪ boolAxiomSet ℕ ℝ) d := by
  have hseq := tsosProvable_not_to_lkSos hprov
  obtain ⟨d, hd⟩ := transLKSos (List.forall_mem_singleton.mpr hφ) (by simp) hseq
  refine ⟨d, fun α ↦ ?_⟩
  have h1 := hd α (Set.mem_singleton (1 : MvPolynomial ℕ ℝ))
  rwa [transAntecedent_singleton] at h1

/-- **Section 8 Forward Translation into $\mathsf{SoS + Bool}$**
(`BA-SoS-full-version.tex:3058-3118`): if $\mathsf{TSoS} \vdash \neg \varphi$ for `φ ∈ Φ_=^ℝ`, then
$\langle \varphi \rangle_\alpha$ has uniform constant-degree static `SoSBoolRefutable` refutations
across all assignments `α`. -/
theorem transTSoS_sosBool {φ : Formula ℝ} (hφ : φ.IsIndPC) (hprov : TSoSProvable φ.not) :
    ∃ d : ℕ, ∀ α : Assignment ℝ, SoSBoolRefutable (transFormula α φ) d := by
  obtain ⟨d₀, hd₀⟩ := transTSoS_pcPlus hφ hprov
  refine ⟨2 * d₀, fun α ↦ ?_⟩
  have h2 := sosBool_retrieve_refutation (hd₀ α)
  dsimp [sosBoolRefutable_eq_sosRefutable, sosRefutable_eq_sosDeriv] at h2 ⊢
  rwa [Set.union_assoc, Set.union_self] at h2

end Papers.arxiv_2105_07531

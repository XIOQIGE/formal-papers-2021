module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09733.FullFQMHybrids
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full FQM Hybrids `h1 → h1' → h2`: Ciphertext Uniqueness and CPA Indistinguishability

This module formalizes steps `h1 → h1'` (ciphertext uniqueness across the `m_notes` minted
banknotes, `main.tex:635`) and `h1' → h2` (replacing ciphertexts whose decryption keys are not
held by the adversary with encryptions of random junk, `main.tex:641, 646`):

* `fullFirstVecPMF`, `flipBit0`, `fullCollisionCPAAdv`, `fullFQM_not_injective_prob_le`,
  `fullFQM_h1_h1'_counterfeit`, `fullFQM_h1_h1'_sabotage`.
* `fullHybridCPAAdv`, `fullFQM_h1'_h2_gen`, `fullCounterfeitCPAAdv`, `fullSabotageCPAAdv`,
  `fullFQM_h1'_h2_counterfeit`, `fullFQM_h1'_h2_sabotage`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.Game Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Reusable product-PMF marginal and coordinate-update lemmas -/

/-- Marginal of a finite product PMF `Cslib.Probability.PMF.pi p` at coordinate `i₀`. -/
theorem pmf_pi_map_eval {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)) (i₀ : ι) :
    (Cslib.Probability.PMF.pi p).map (fun f => f i₀) = p i₀ := by
  classical
  have : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite _
  ext x
  rw [PMF.map_apply, tsum_fintype]
  let e : (∀ i : ι, α i) ≃ (α i₀ × (∀ i : {i : ι // i ≠ i₀}, α i.1)) :=
    { toFun := fun f => (f i₀, fun i => f i.1)
      invFun := fun q i => if hi : i = i₀ then hi ▸ q.1 else q.2 ⟨i, hi⟩
      left_inv := fun f => funext fun i => by
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
      right_inv := fun ⟨a, rest⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi]) }
  rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [sum_eq_single x
    (fun y _ hy => sum_eq_zero fun rest _ => by
      have hne : x ≠ y := hy.symm
      simp [e, hne])
    (fun h => absurd (mem_univ _) h)]
  have hterm : ∀ rest : ∀ i : {i : ι // i ≠ i₀}, α i.1,
      (if x = e.symm (x, rest) i₀ then Cslib.Probability.PMF.pi p (e.symm (x, rest)) else 0) =
        p i₀ x * ∏ i : {i : ι // i ≠ i₀}, p i.1 (rest i) := fun rest => by
    have hev : e.symm (x, rest) i₀ = x := by simp [e]
    rw [hev]; simp only [↓reduceIte]
    rw [pi_apply, ← Finset.mul_prod_erase _ _ (mem_univ i₀), hev]
    congr 1
    refine Finset.prod_bij (fun i hi => ⟨i, (mem_erase.mp hi).1⟩)
      (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨i, hi⟩ _ => ⟨i, mem_erase.mpr ⟨hi, mem_univ _⟩, rfl⟩)
      (fun i hi => by
        have hne : i ≠ i₀ := (mem_erase.mp hi).1
        simp [e, hne])
  trans (∑ rest : ∀ i : {i : ι // i ≠ i₀}, α i.1,
      p i₀ x * ∏ i : {i : ι // i ≠ i₀}, p i.1 (rest i))
  · exact sum_congr rfl fun rest _ => hterm rest
  · rw [← mul_sum]
    have hsum1 : ∑ rest : ∀ i : {i : ι // i ≠ i₀}, α i.1,
        ∏ i : {i : ι // i ≠ i₀}, p i.1 (rest i) = 1 := by
      rw [← Fintype.prod_sum (fun (i : {i : ι // i ≠ i₀}) (y : α i.1) => p i.1 y)]
      refine Finset.prod_eq_one fun i _ => ?_
      simpa [tsum_fintype] using PMF.tsum_coe (p i.1)
    rw [hsum1, mul_one]

/-- Joint marginal of `Cslib.Probability.PMF.pi p` at two distinct coordinates `i₁ ≠ i₂`. -/
theorem pmf_pi_map_pair {ι α : Type*} [Fintype ι] [Finite α]
    (p : ι → PMF α) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) :
    (Cslib.Probability.PMF.pi p).map (fun f => (f i₁, f i₂)) =
      (p i₁).bind fun a => (p i₂).map fun b => (a, b) := by
  classical
  let : Fintype α := Fintype.ofFinite _
  ext ⟨x₁, x₂⟩
  rw [PMF.map_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
  have hrhs : (∑ a : α, p i₁ a * ((p i₂).map fun b => (a, b)) (x₁, x₂)) = p i₁ x₁ * p i₂ x₂ := by
    rw [sum_eq_single x₁
      (fun a _ ha => by
        rw [PMF.map_apply, tsum_fintype]
        refine mul_eq_zero_of_right _ (sum_eq_zero fun b _ => ?_)
        have hne' : ¬ ((x₁, x₂) = (a, b)) := fun h => ha (congrArg Prod.fst h).symm
        simp [hne'])
      (fun h => absurd (mem_univ _) h)]
    congr 1
    rw [PMF.map_apply, tsum_fintype, sum_eq_single x₂
      (fun b _ hb => by
        have : ¬ ((x₁, x₂) = (x₁, b)) := fun h => hb (congrArg Prod.snd h).symm
        simp [this])
      (fun h => absurd (mem_univ _) h)]
    simp
  rw [hrhs]
  let e : (ι → α) ≃ ((α × α) × ({i : ι // i ≠ i₁ ∧ i ≠ i₂} → α)) :=
    { toFun := fun f => ((f i₁, f i₂), fun i => f i.1)
      invFun := fun q i =>
        if h1 : i = i₁ then q.1.1 else if h2 : i = i₂ then q.1.2 else q.2 ⟨i, h1, h2⟩
      left_inv := fun f => funext fun i => by
        by_cases h1 : i = i₁
        · subst h1; simp
        · by_cases h2 : i = i₂
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨⟨a, b⟩, rest⟩ => Prod.ext (Prod.ext (by simp) (by simp [hne.symm]))
        (funext fun ⟨i, h1, h2⟩ => by simp [h1, h2]) }
  rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [sum_eq_single (x₁, x₂)
    (fun y _ hy => sum_eq_zero fun rest _ => by
      have hev : (e.symm (y, rest) i₁, e.symm (y, rest) i₂) = y := by
        rcases y with ⟨a, b⟩; simp [e, hne.symm]
      have : ¬ ((x₁, x₂) = y) := hy.symm
      rw [hev]; simp [this])
    (fun h => absurd (mem_univ _) h)]
  trans (∑ rest : {i : ι // i ≠ i₁ ∧ i ≠ i₂} → α,
      (p i₁ x₁ * p i₂ x₂) * ∏ i : {i : ι // i ≠ i₁ ∧ i ≠ i₂}, p i.1 (rest i))
  · refine sum_congr rfl fun rest _ => ?_
    have h1 : e.symm ((x₁, x₂), rest) i₁ = x₁ := by simp [e]
    have h2 : e.symm ((x₁, x₂), rest) i₂ = x₂ := by simp [e, hne.symm]
    rw [h1, h2]; simp only [↓reduceIte]
    rw [pi_apply, ← Finset.mul_prod_erase _ _ (mem_univ i₁),
      ← Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ i₂⟩), h1, h2, ← mul_assoc]
    congr 1
    refine Finset.prod_bij
      (fun i hi => ⟨i, (mem_erase.mp (mem_erase.mp hi).2).1, (mem_erase.mp hi).1⟩)
      (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨i, hi1, hi2⟩ _ => ⟨i, mem_erase.mpr ⟨hi2, mem_erase.mpr ⟨hi1, mem_univ _⟩⟩, rfl⟩)
      (fun i hi => by
        have hi2 : i ≠ i₂ := (mem_erase.mp hi).1
        have hi1 : i ≠ i₁ := (mem_erase.mp (mem_erase.mp hi).2).1
        simp [e, hi1, hi2])
  · rw [← mul_sum]
    have hsum1 : ∑ rest : {i : ι // i ≠ i₁ ∧ i ≠ i₂} → α,
        ∏ i : {i : ι // i ≠ i₁ ∧ i ≠ i₂}, p i.1 (rest i) = 1 := by
      rw [← Fintype.prod_sum (fun (i : {i : ι // i ≠ i₁ ∧ i ≠ i₂}) (y : α) => p i.1 y)]
      refine Finset.prod_eq_one fun i _ => ?_
      simpa [tsum_fintype] using PMF.tsum_coe (p i.1)
    rw [hsum1, mul_one]

/-- Resampling coordinate `i₀` independently from `q` and overwriting a draw from
`Cslib.Probability.PMF.pi p` yields `Cslib.Probability.PMF.pi (Function.update p i₀ q)`. -/
theorem pmf_pi_update {ι α : Type*} [Fintype ι] [DecidableEq ι] [Finite α]
    (p : ι → PMF α) (i₀ : ι) (q : PMF α) :
    (q.bind fun a => (Cslib.Probability.PMF.pi p).map fun f => Function.update f i₀ a) =
      Cslib.Probability.PMF.pi (Function.update p i₀ q) := by
  classical
  let : Fintype α := Fintype.ofFinite _
  ext g
  rw [PMF.bind_apply, tsum_fintype, pi_apply, ← Finset.mul_prod_erase _ _ (mem_univ i₀),
    Function.update_self]
  rw [sum_eq_single (g i₀)
    (fun a _ ha => by
      rw [PMF.map_apply, tsum_fintype]
      refine mul_eq_zero_of_right _ (sum_eq_zero fun f _ => ?_)
      have hne' : ¬ (g = Function.update f i₀ a) := fun h => by
        have := congrFun h i₀; simp at this; exact ha this.symm
      simp [hne'])
    (fun h => absurd (mem_univ _) h)]
  congr 1
  rw [PMF.map_apply, tsum_fintype]
  let e : (ι → α) ≃ (α × ({i : ι // i ≠ i₀} → α)) :=
    { toFun := fun f => (f i₀, fun i => f i.1)
      invFun := fun r i => if hi : i = i₀ then r.1 else r.2 ⟨i, hi⟩
      left_inv := fun f => funext fun i => by
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
      right_inv := fun ⟨a, rest⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi]) }
  rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  trans (∑ a : α, p i₀ a * ∏ i ∈ Finset.univ.erase i₀, Function.update p i₀ q i (g i))
  · refine sum_congr rfl fun a _ => ?_
    let rest₀ : {i : ι // i ≠ i₀} → α := fun i => g i.1
    rw [sum_eq_single rest₀
      (fun rest _ hne => by
        have hnot : ¬ (g = Function.update (e.symm (a, rest)) i₀ (g i₀)) := fun h => by
          apply hne; funext ⟨i, hi⟩
          have := congrFun h i; simpa [e, hi] using this.symm
        simp [hnot])
      (fun h => absurd (mem_univ _) h)]
    have heq : g = Function.update (e.symm (a, rest₀)) i₀ (g i₀) := by
      funext i; by_cases hi : i = i₀ <;> simp [e, rest₀, hi]
    rw [eq_true heq]; simp only [↓reduceIte]
    rw [pi_apply, ← Finset.mul_prod_erase _ _ (mem_univ i₀)]
    have ha0 : e.symm (a, rest₀) i₀ = a := by simp [e]
    rw [ha0]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ i₀ := (mem_erase.mp hi).1
    simp [e, rest₀, hne]
  · rw [← sum_mul]
    have h1 : ∑ a : α, p i₀ a = 1 := by simpa [tsum_fintype] using PMF.tsum_coe (p i₀)
    rw [h1, one_mul]

/-- Swapping two nested `Cslib.Probability.PMF.pi` product distributions. -/
theorem pmf_pi_swap {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [Finite α]
    (p : ι₁ → ι₂ → PMF α) :
    (Cslib.Probability.PMF.pi fun i => Cslib.Probability.PMF.pi fun j => p i j) =
      (Cslib.Probability.PMF.pi fun j => Cslib.Probability.PMF.pi fun i => p i j).map
        (fun f i j => f j i) := by
  classical
  let : Fintype α := Fintype.ofFinite _
  ext g
  rw [pi_apply, PMF.map_apply, tsum_fintype]
  let gT : ι₂ → ι₁ → α := fun j i => g i j
  rw [sum_eq_single gT
    (fun f _ hne => by
      have hnot : ¬ (g = fun i j => f j i) := fun h =>
        hne (funext fun j => funext fun i => (congrFun (congrFun h i) j).symm)
      simp [hnot])
    (fun h => absurd (mem_univ _) h)]
  have hgT : g = fun i j => gT j i := rfl
  simp only [hgT, ↓reduceIte, pi_apply]
  exact Finset.prod_comm

/-! ### Step 2 (`h1 → h1'`): Ciphertext Uniqueness via CPA Self-Collision (`main.tex:635`) -/

/-- Marginal distribution of a single random vector `v_0 ∈ A` from a random `m`-subspace `A`. -/
noncomputable def fullFirstVecPMF (P : SimpleParams) (lam : ℕ) : PMF (Vec (2 * P.m lam)) :=
  (uniformSubspacePMF (2 * P.m lam) (P.m lam) (by omega)).bind fun A => uniformInSubspacePMF A

/-- Bit-0 flip on `Vec (2 * m)`, guaranteed distinct from its input (`flipBit0 P lam x ≠ x`). -/
def flipBit0 (P : SimpleParams) (lam : ℕ) (x : Vec (2 * P.m lam)) : Vec (2 * P.m lam) :=
  fun j => if j = ⟨0, by have := P.m_pos lam; omega⟩ then x j + 1 else x j

theorem flipBit0_ne (P : SimpleParams) (lam : ℕ) (x : Vec (2 * P.m lam)) :
    flipBit0 P lam x ≠ x := by
  intro h
  have h0 := congrFun h ⟨0, by have := P.m_pos lam; omega⟩
  simp only [flipBit0, ↓reduceIte, add_eq_left] at h0
  exact one_ne_zero h0

/-- 1-query CPA adversary detecting ciphertext collisions among random banknote vectors. -/
noncomputable def fullCollisionCPAAdv (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))) : CPAAdversary Enc :=
  collisionCPAAdv Enc (fullFirstVecPMF P) (flipBit0 P)

/-- Probability that two distinct banknotes `r₁ ≠ r₂` share the same ciphertext tuple in `h0`/`h1`
is bounded by `cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam`. -/
theorem fullFQM_pair_collision_le {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (m_notes : ℕ → ℕ) (lam : ℕ) {r₁ r₂ : Fin (m_notes lam)} (hne : r₁ ≠ r₂) :
    (((fullExpSamplePMF P Enc Sig m_notes lam 0).map
      fun x => decide (x.c r₁ = x.c r₂)) true).toReal ≤
      (cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam : ℝ) := by
  classical
  set idx₀ : Fin (2 * P.m lam) := ⟨0, by have := P.m_pos lam; omega⟩
  set i₀ : Fin (P.m lam) := ⟨0, P.m_pos lam⟩
  -- Step 1: Bound `c r₁ = c r₂` by coordinate-0 collision `c r₁ idx₀ = c r₂ idx₀`.
  have hmono : ((fullExpSamplePMF P Enc Sig m_notes lam 0).map
        fun x => decide (x.c r₁ = x.c r₂)) true ≤
      ((fullExpSamplePMF P Enc Sig m_notes lam 0).map
        fun x => decide (x.c r₁ idx₀ = x.c r₂ idx₀)) true := by
    let : Fintype (FullExpSample P Enc Sig m_notes lam) := Fintype.ofFinite _
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    refine sum_le_sum fun x _ => ?_
    by_cases h1 : x.c r₁ = x.c r₂
    · have h2 : x.c r₁ idx₀ = x.c r₂ idx₀ := congrFun h1 idx₀
      simp [h1, h2]
    · simp [h1]
  -- Step 2: Marginalize `fullExpSamplePMF ... 0` down to `(k, x₁, x₂, c₁, c₂)`.
  have hmarg : ((fullExpSamplePMF P Enc Sig m_notes lam 0).map
        fun x => decide (x.c r₁ idx₀ = x.c r₂ idx₀)) =
      (Enc.keygen lam).bind fun k =>
        (fullFirstVecPMF P lam).bind fun x₁ =>
          (fullFirstVecPMF P lam).bind fun x₂ =>
            (Enc.enc lam k x₁).bind fun c₁ =>
              (Enc.enc lam k x₂).map fun c₂ => decide (c₁ = c₂) := by
    rw [fullExpSamplePMF_zero_eq]
    simp only [PMF.map_bind, PMF.map_comp]
    have hdrop_sig : ∀ (sk : Sig.SK lam) (c : Fin (m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam),
        ((Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) => Sig.sign lam sk (c r)).map
          (fun _ => decide (c r₁ idx₀ = c r₂ idx₀))) =
          PMF.pure (decide (c r₁ idx₀ = c r₂ idx₀)) := fun sk c => by
      ext b
      rw [PMF.map_apply, PMF.pure_apply]
      by_cases hb : b = decide (c r₁ idx₀ = c r₂ idx₀)
      · subst hb; simp only [↓reduceIte]; exact PMF.tsum_coe _
      · simp [hb]
    have hdrop_c : ∀ (encKeys : Fin (2 * P.m lam) → Enc.Key lam)
        (bv : Fin (m_notes lam) → BanknoteVectors (P.m lam)),
        ((Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
            Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
              Enc.enc lam (encKeys idx) ((bv r).realVec idx)).bind fun c =>
            PMF.pure (decide (c r₁ idx₀ = c r₂ idx₀))) =
          (Enc.enc lam (encKeys idx₀) ((bv r₁).v i₀)).bind fun c₁ =>
            (Enc.enc lam (encKeys idx₀) ((bv r₂).v i₀)).map fun c₂ => decide (c₁ = c₂) := by
      intro encKeys bv
      have h1 : ((Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
            Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
              Enc.enc lam (encKeys idx) ((bv r).realVec idx)).bind fun c =>
            PMF.pure (decide (c r₁ idx₀ = c r₂ idx₀))) =
          ((Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
            Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
              Enc.enc lam (encKeys idx) ((bv r).realVec idx)).map fun c => (c r₁, c r₂)).bind
            fun p : (Fin (2 * P.m lam) → Enc.CT lam) × (Fin (2 * P.m lam) → Enc.CT lam) =>
              PMF.pure (decide (p.1 idx₀ = p.2 idx₀)) := by
        rw [PMF.bind_map]; rfl
      rw [h1, pmf_pi_map_pair _ hne]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      have hsub1 : ((Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
            Enc.enc lam (encKeys idx) ((bv r₁).realVec idx)).bind fun a =>
          (Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
            Enc.enc lam (encKeys idx) ((bv r₂).realVec idx)).bind fun b =>
          PMF.pure (decide (a idx₀ = b idx₀))) =
          ((Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
            Enc.enc lam (encKeys idx) ((bv r₁).realVec idx)).map fun a => a idx₀).bind fun c₁ =>
          ((Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
            Enc.enc lam (encKeys idx) ((bv r₂).realVec idx)).map fun b => b idx₀).bind fun c₂ =>
          PMF.pure (decide (c₁ = c₂)) := by
        simp only [PMF.bind_map]; rfl
      rw [hsub1, pmf_pi_map_eval, pmf_pi_map_eval,
        BanknoteVectors.realVec_lt (bv r₁) idx₀ (P.m_pos lam),
        BanknoteVectors.realVec_lt (bv r₂) idx₀ (P.m_pos lam)]
      rfl
    have hstep1 : ∀ (encKeys : Fin (2 * P.m lam) → Enc.Key lam),
        ((Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) =>
            banknoteVectorsPMF (P.m lam)).bind fun bv =>
          (Enc.enc lam (encKeys idx₀) ((bv r₁).v i₀)).bind fun c₁ =>
            (Enc.enc lam (encKeys idx₀) ((bv r₂).v i₀)).map fun c₂ => decide (c₁ = c₂)) =
        (fullFirstVecPMF P lam).bind fun x₁ =>
          (fullFirstVecPMF P lam).bind fun x₂ =>
            (Enc.enc lam (encKeys idx₀) x₁).bind fun c₁ =>
              (Enc.enc lam (encKeys idx₀) x₂).map fun c₂ => decide (c₁ = c₂) := fun encKeys => by
      have hpair : ((Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) =>
            banknoteVectorsPMF (P.m lam)).bind fun bv =>
          (Enc.enc lam (encKeys idx₀) ((bv r₁).v i₀)).bind fun c₁ =>
            (Enc.enc lam (encKeys idx₀) ((bv r₂).v i₀)).map fun c₂ => decide (c₁ = c₂)) =
          ((Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) =>
            banknoteVectorsPMF (P.m lam)).map fun bv => (bv r₁, bv r₂)).bind fun p =>
          (Enc.enc lam (encKeys idx₀) (p.1.v i₀)).bind fun c₁ =>
            (Enc.enc lam (encKeys idx₀) (p.2.v i₀)).map fun c₂ => decide (c₁ = c₂) := by
        rw [PMF.bind_map]; rfl
      rw [hpair, pmf_pi_map_pair _ hne]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      have hm1 : ((banknoteVectorsPMF (P.m lam)).bind fun b₁ =>
          (banknoteVectorsPMF (P.m lam)).bind fun b₂ =>
            (Enc.enc lam (encKeys idx₀) (b₁.v i₀)).bind fun c₁ =>
              (Enc.enc lam (encKeys idx₀) (b₂.v i₀)).map fun c₂ => decide (c₁ = c₂)) =
          ((banknoteVectorsPMF (P.m lam)).map fun b => b.v i₀).bind fun x₁ =>
          ((banknoteVectorsPMF (P.m lam)).map fun b => b.v i₀).bind fun x₂ =>
            (Enc.enc lam (encKeys idx₀) x₁).bind fun c₁ =>
              (Enc.enc lam (encKeys idx₀) x₂).map fun c₂ => decide (c₁ = c₂) := by
        simp only [PMF.bind_map]; rfl
      rw [hm1, banknoteVectorsPMF_map_v i₀]; rfl
    have : Nonempty (Fin (P.m lam)) := ⟨⟨0, P.m_pos lam⟩⟩
    have hinner_ek : ∀ (pk : Sig.PK lam) (sk : Sig.SK lam)
        (encKeys : Fin (2 * P.m lam) → Enc.Key lam),
        ((uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun I_all =>
          (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun J_all =>
            (Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) =>
              banknoteVectorsPMF (P.m lam)).bind fun bv =>
                (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                  Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                    Enc.enc lam (encKeys idx) ((bv r).realVec idx)).bind fun c =>
                  (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                    Sig.sign lam sk (c r)).map
                      ((fun x : FullExpSample P Enc Sig m_notes lam =>
                          decide (x.c r₁ idx₀ = x.c r₂ idx₀)) ∘
                        fun σ => ⟨pk, sk, encKeys, I_all, J_all, bv, c, σ⟩)) =
        (fullFirstVecPMF P lam).bind fun x₁ =>
          (fullFirstVecPMF P lam).bind fun x₂ =>
            (Enc.enc lam (encKeys idx₀) x₁).bind fun c₁ =>
              (Enc.enc lam (encKeys idx₀) x₂).map fun c₂ => decide (c₁ = c₂) :=
      fun pk sk encKeys => by
      have hbody : ∀ bv : Fin (m_notes lam) → BanknoteVectors (P.m lam),
          ((Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
            Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
              Enc.enc lam (encKeys idx) ((bv r).realVec idx)).bind fun c =>
            (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
              Sig.sign lam sk (c r)).map fun _ => decide (c r₁ idx₀ = c r₂ idx₀)) =
          (Enc.enc lam (encKeys idx₀) ((bv r₁).v i₀)).bind fun c₁ =>
            (Enc.enc lam (encKeys idx₀) ((bv r₂).v i₀)).map fun c₂ => decide (c₁ = c₂) := fun bv =>
        (bind_congr_on_support _ _ _ fun c _ => hdrop_sig sk c).trans (hdrop_c encKeys bv)
      refine (bind_congr_on_support _ _ _ fun _ _ =>
        bind_congr_on_support _ _ _ fun _ _ =>
          (bind_congr_on_support _ _ _ fun bv _ => hbody bv).trans (hstep1 encKeys)).trans ?_
      simp only [PMF.bind_const]
    conv_lhs =>
      arg 2; ext p; arg 2; ext encKeys
      exact hinner_ek p.1 p.2 encKeys
    rw [PMF.bind_const]
    have hkey : ((Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).bind
        fun encKeys =>
          (fullFirstVecPMF P lam).bind fun x₁ =>
            (fullFirstVecPMF P lam).bind fun x₂ =>
              (Enc.enc lam (encKeys idx₀) x₁).bind fun c₁ =>
                (Enc.enc lam (encKeys idx₀) x₂).map fun c₂ => decide (c₁ = c₂)) =
        ((Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).map
          fun ek => ek idx₀).bind fun k =>
          (fullFirstVecPMF P lam).bind fun x₁ =>
            (fullFirstVecPMF P lam).bind fun x₂ =>
              (Enc.enc lam k x₁).bind fun c₁ =>
                (Enc.enc lam k x₂).map fun c₂ => decide (c₁ = c₂) := by
      rw [PMF.bind_map]; rfl
    rw [hkey, pmf_pi_map_eval]
  -- Step 3: Bound two independent draws `(x₁, x₂)` by self-collision `x₁ = x₂` via
  -- `enc_collision_eq_zero_of_ne` and `μ(x)^2 ≤ μ(x)`.
  have hle_self : (((Enc.keygen lam).bind fun k =>
        (fullFirstVecPMF P lam).bind fun x₁ =>
          (fullFirstVecPMF P lam).bind fun x₂ =>
            (Enc.enc lam k x₁).bind fun c₁ =>
              (Enc.enc lam k x₂).map fun c₂ => decide (c₁ = c₂)) true) ≤
      (((Enc.keygen lam).bind fun k =>
        (fullFirstVecPMF P lam).bind fun x =>
          (Enc.enc lam k x).bind fun c₁ =>
            (Enc.enc lam k x).map fun c₂ => decide (c₁ = c₂)) true) := by
    have hswap1 : ((Enc.keygen lam).bind fun k =>
          (fullFirstVecPMF P lam).bind fun x₁ =>
            (fullFirstVecPMF P lam).bind fun x₂ =>
              (Enc.enc lam k x₁).bind fun c₁ =>
                (Enc.enc lam k x₂).map fun c₂ => decide (c₁ = c₂)) =
        (fullFirstVecPMF P lam).bind fun x₁ =>
          (fullFirstVecPMF P lam).bind fun x₂ =>
            (Enc.keygen lam).bind fun k =>
              (Enc.enc lam k x₁).bind fun c₁ =>
                (Enc.enc lam k x₂).map fun c₂ => decide (c₁ = c₂) := by
      rw [PMF.bind_comm]
      refine bind_congr_on_support _ _ _ fun x₁ _ => PMF.bind_comm _ _ _
    have hswap2 : ((Enc.keygen lam).bind fun k =>
          (fullFirstVecPMF P lam).bind fun x =>
            (Enc.enc lam k x).bind fun c₁ =>
              (Enc.enc lam k x).map fun c₂ => decide (c₁ = c₂)) =
        (fullFirstVecPMF P lam).bind fun x =>
          (Enc.keygen lam).bind fun k =>
            (Enc.enc lam k x).bind fun c₁ =>
              (Enc.enc lam k x).map fun c₂ => decide (c₁ = c₂) :=
      PMF.bind_comm _ _ _
    rw [hswap1, hswap2, PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
    refine sum_le_sum fun x₁ _ => ?_
    rw [PMF.bind_apply, tsum_fintype, sum_eq_single x₁
      (fun x₂ _ hx₂ => by
        rw [enc_collision_eq_zero_of_ne Enc lam hx₂.symm, mul_zero])
      (fun h => absurd (mem_univ _) h)]
    have hle1 : fullFirstVecPMF P lam x₁ ≤ 1 := PMF.coe_le_one _ _
    calc fullFirstVecPMF P lam x₁ * (fullFirstVecPMF P lam x₁ * _)
        ≤ fullFirstVecPMF P lam x₁ * (1 * _) := by gcongr
      _ = _ := by rw [one_mul]
  have hle_tot : ((fullExpSamplePMF P Enc Sig m_notes lam 0).map
        fun x => decide (x.c r₁ = x.c r₂)) true ≤
      (((Enc.keygen lam).bind fun k =>
        (fullFirstVecPMF P lam).bind fun x =>
          (Enc.enc lam k x).bind fun c₁ =>
            (Enc.enc lam k x).map fun c₂ => decide (c₁ = c₂)) true) :=
    hmono.trans (hmarg ▸ hle_self)
  refine (ENNReal.toReal_mono (PMF.apply_ne_top _ true) hle_tot).trans (le_of_eq ?_)
  exact cpa_self_collision_eq_adv Enc (fullFirstVecPMF P) (flipBit0 P) (flipBit0_ne P) lam

/-- Union bound: probability that the `m_notes` minted ciphertext tuples are not all distinct is
at most `m_notes(λ)^2 · cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam`. -/
theorem fullFQM_not_injective_prob_le {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (m_notes : ℕ → ℕ) (lam : ℕ) :
    let : Fintype (FullExpSample P Enc Sig m_notes lam) := Fintype.ofFinite _
    (∑ x : FullExpSample P Enc Sig m_notes lam,
        if Function.Injective x.c then (0 : ℝ)
        else (fullExpSamplePMF P Enc Sig m_notes lam 0 x).toReal) ≤
      (m_notes lam : ℝ) ^ 2 * (cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam : ℝ) := by
  classical
  let : Fintype (FullExpSample P Enc Sig m_notes lam) := Fintype.ofFinite _
  set μ := fullExpSamplePMF P Enc Sig m_notes lam 0
  have hpoint : ∀ x : FullExpSample P Enc Sig m_notes lam,
      (if Function.Injective x.c then (0 : ℝ) else (μ x).toReal) ≤
        ∑ p : Fin (m_notes lam) × Fin (m_notes lam),
          if p.1 ≠ p.2 ∧ x.c p.1 = x.c p.2 then (μ x).toReal else 0 := fun x => by
    by_cases hinj : Function.Injective x.c
    · simp only [hinj, ↓reduceIte]
      exact sum_nonneg fun _ _ => by split_ifs <;> positivity
    · simp only [hinj, ↓reduceIte]
      unfold Function.Injective at hinj
      push Not at hinj
      rcases hinj with ⟨r₁, r₂, heq, hne⟩
      have hle := Finset.single_le_sum
        (f := fun p : Fin (m_notes lam) × Fin (m_notes lam) =>
          if p.1 ≠ p.2 ∧ x.c p.1 = x.c p.2 then (μ x).toReal else 0)
        (fun _ _ => by split_ifs <;> positivity) (mem_univ (r₁, r₂))
      simpa [hne, heq] using hle
  calc (∑ x : FullExpSample P Enc Sig m_notes lam,
          if Function.Injective x.c then (0 : ℝ) else (μ x).toReal)
      ≤ ∑ x : FullExpSample P Enc Sig m_notes lam,
          ∑ p : Fin (m_notes lam) × Fin (m_notes lam),
            if p.1 ≠ p.2 ∧ x.c p.1 = x.c p.2 then (μ x).toReal else 0 :=
        sum_le_sum fun x _ => hpoint x
    _ = ∑ p : Fin (m_notes lam) × Fin (m_notes lam),
          ∑ x : FullExpSample P Enc Sig m_notes lam,
            if p.1 ≠ p.2 ∧ x.c p.1 = x.c p.2 then (μ x).toReal else 0 := Finset.sum_comm
    _ ≤ ∑ _p : Fin (m_notes lam) × Fin (m_notes lam),
          (cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam : ℝ) := by
        refine sum_le_sum fun ⟨r₁, r₂⟩ _ => ?_
        by_cases hne : r₁ ≠ r₂
        · have hrew : (∑ x : FullExpSample P Enc Sig m_notes lam,
              if r₁ ≠ r₂ ∧ x.c r₁ = x.c r₂ then (μ x).toReal else 0) =
              ((μ.map fun x => decide (x.c r₁ = x.c r₂)) true).toReal := by
            rw [PMF.map_apply, tsum_fintype,
              ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [PMF.apply_ne_top])]
            refine sum_congr rfl fun x _ => ?_
            by_cases hc : x.c r₁ = x.c r₂ <;> simp [hne, hc]
          rw [hrew]
          exact fullFQM_pair_collision_le m_notes lam hne
        · simp only [hne, false_and, ↓reduceIte, sum_const_zero]
          exact NNReal.coe_nonneg _
    _ = (m_notes lam : ℝ) ^ 2 * (cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam : ℝ) := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- On any sample `x` in the support of `fullExpSamplePMF ... 0` whose ciphertext tuples are
distinct (`Function.Injective x.c`), decrypted subspaces `fullVerSubspaceV/W` coincide with the
recorded subspaces `recSubspaceV/W` for every ciphertext tuple matching a minted banknote. -/
theorem fullVerSubspace_eq_recSubspace_of_injective {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {m_notes : ℕ → ℕ} {lam : ℕ} {x : FullExpSample P Enc Sig m_notes lam}
    (hx : x ∈ (fullExpSamplePMF P Enc Sig m_notes lam 0).support)
    (hinj : Function.Injective x.c) (id : Fin (P.N lam - P.C lam))
    (c' : Fin (2 * P.m lam) → Enc.CT lam) (hs : (findNoteIdx x.c c').isSome = true) :
    fullVerSubspaceV (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all id) c' =
      recSubspaceV (P := P) (Enc := Enc) x.I_all x.J_all x.bv x.c id c' ∧
    fullVerSubspaceW (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all id) c' =
      recSubspaceW (P := P) (Enc := Enc) x.I_all x.J_all x.bv x.c id c' := by
  have hsup : (∀ idx : Fin (2 * P.m lam), x.encKeys idx ∈ (Enc.keygen lam).support) ∧
      ∀ (r : Fin (m_notes lam)) (idx : Fin (2 * P.m lam)),
        x.c r idx ∈ (Enc.enc lam (x.encKeys idx) ((x.bv r).realVec idx)).support := by
    rw [fullExpSamplePMF_zero_eq] at hx
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨⟨pk, sk⟩, _, encKeys, hek, I_all, _, J_all, _, bv, _, c, hc, σ, _, hmk⟩
    cases hmk
    refine ⟨fun idx => (mem_support_pi_iff _ _).mp hek idx, fun r idx => ?_⟩
    exact (mem_support_pi_iff _ _).mp ((mem_support_pi_iff _ _).mp hc r) idx
  rcases Option.isSome_iff_exists.mp hs with ⟨r, hr⟩
  have hc'_eq : x.c r = c' := findNoteIdx_spec hr
  subst hc'_eq
  have hidx_r : findNoteIdx x.c (x.c r) = some r := findNoteIdx_eq_some_of_injective hinj r
  constructor
  · rw [recSubspaceV_eq, hidx_r]
    dsimp only
    rw [fullVerSubspaceV_eq, userSubspaceV_eq]
    congr 1; ext y
    simp only [Set.mem_ofPred_eq, mkHonestSVKs_apply, mkFullSVK_I, mkFullSVK_vKeys,
      BanknoteVectors.toSimpleMSK_v]
    constructor
    · rintro ⟨i, k, hi, hk, rfl⟩
      simp only [hi, ↓reduceIte, Option.some.injEq] at hk
      rw [← hk, Enc.correct lam (x.encKeys ⟨i.1, by omega⟩) ((x.bv r).realVec ⟨i.1, by omega⟩)
        (x.c r ⟨i.1, by omega⟩) (hsup.1 _) (hsup.2 r _),
        BanknoteVectors.realVec_lt (x.bv r) ⟨i.1, by omega⟩ i.isLt]
      refine ⟨⟨i.1, by omega⟩, ?_, rfl⟩
      rcases Finset.mem_image.mp hi with ⟨l, _, hl⟩
      refine Finset.mem_image.mpr ⟨l, mem_univ l, Fin.ext ?_⟩
      dsimp only
      rw [BanknoteVectors.toSimpleMSK_I]
      exact congrArg Fin.val hl
    · rintro ⟨i, hi, rfl⟩
      have hi_lt : i.1 < P.m lam := by have := i.isLt; omega
      have hi' : (⟨i.1, hi_lt⟩ : Fin (P.m lam)) ∈
          Finset.univ.image (x.I_all ⟨id.1, by omega⟩) := by
        rcases Finset.mem_image.mp hi with ⟨l, _, hl⟩
        refine Finset.mem_image.mpr ⟨l, mem_univ l, Fin.ext ?_⟩
        have hval := congrArg Fin.val hl
        rw [BanknoteVectors.toSimpleMSK_I] at hval
        exact hval
      refine ⟨⟨i.1, hi_lt⟩, x.encKeys ⟨i.1, by omega⟩, hi', by simp [hi'], ?_⟩
      rw [Enc.correct lam (x.encKeys ⟨i.1, by omega⟩) ((x.bv r).realVec ⟨i.1, by omega⟩)
        (x.c r ⟨i.1, by omega⟩) (hsup.1 _) (hsup.2 r _),
        BanknoteVectors.realVec_lt (x.bv r) ⟨i.1, by omega⟩ hi_lt]
  · rw [recSubspaceW_eq, hidx_r]
    dsimp only
    rw [fullVerSubspaceW_eq, userSubspaceW_eq]
    congr 1; ext y
    simp only [Set.mem_ofPred_eq, mkHonestSVKs_apply, mkFullSVK_J, mkFullSVK_wKeys,
      BanknoteVectors.toSimpleMSK_w]
    constructor
    · rintro ⟨j, k, hj, hk, rfl⟩
      simp only [hj, ↓reduceIte, Option.some.injEq] at hk
      have hnot : ¬ (P.m lam + j.1 < P.m lam) := by omega
      rw [← hk, Enc.correct lam (x.encKeys ⟨P.m lam + j.1, by omega⟩)
        ((x.bv r).realVec ⟨P.m lam + j.1, by omega⟩)
        (x.c r ⟨P.m lam + j.1, by omega⟩) (hsup.1 _) (hsup.2 r _),
        BanknoteVectors.realVec_ge (x.bv r) ⟨P.m lam + j.1, by omega⟩ hnot]
      refine ⟨⟨j.1, by omega⟩, ?_, ?_⟩
      · rcases Finset.mem_image.mp hj with ⟨l, _, hl⟩
        refine Finset.mem_image.mpr ⟨l, mem_univ l, Fin.ext ?_⟩
        dsimp only
        rw [BanknoteVectors.toSimpleMSK_J]
        exact congrArg Fin.val hl
      · dsimp only; congr 1; exact Fin.ext (by dsimp; omega)
    · rintro ⟨j, hj, rfl⟩
      have hj_lt : j.1 < P.m lam := by have := j.isLt; omega
      have hj' : (⟨j.1, hj_lt⟩ : Fin (P.m lam)) ∈
          Finset.univ.image (x.J_all ⟨id.1, by omega⟩) := by
        rcases Finset.mem_image.mp hj with ⟨l, _, hl⟩
        refine Finset.mem_image.mpr ⟨l, mem_univ l, Fin.ext ?_⟩
        have hval := congrArg Fin.val hl
        rw [BanknoteVectors.toSimpleMSK_J] at hval
        exact hval
      refine ⟨⟨j.1, hj_lt⟩, x.encKeys ⟨P.m lam + j.1, by omega⟩, hj', by simp [hj'], ?_⟩
      have hnot : ¬ (P.m lam + j.1 < P.m lam) := by omega
      rw [Enc.correct lam (x.encKeys ⟨P.m lam + j.1, by omega⟩)
        ((x.bv r).realVec ⟨P.m lam + j.1, by omega⟩)
        (x.c r ⟨P.m lam + j.1, by omega⟩) (hsup.1 _) (hsup.2 r _),
        BanknoteVectors.realVec_ge (x.bv r) ⟨P.m lam + j.1, by omega⟩ hnot]
      congr 1; exact Fin.ext (by dsimp; omega)

/-- **Hybrid `h1 → h1'` (Counterfeiting, `main.tex:635`)**: switching from decrypted subspaces to
recorded subspaces changes the counterfeiting win probability by at most
`m_notes(λ)^2 · cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam`. -/
theorem fullFQM_h1_h1'_counterfeit {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ) :
    |fullH1CounterfeitWin A lam - fullH1'StepCounterfeitWin A lam 0| ≤
      (A.m_notes lam : ℝ) ^ 2 * (cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam : ℝ) := by
  classical
  let : Fintype (FullExpSample P Enc Sig A.m_notes lam) := Fintype.ofFinite _
  set μ := fullExpSamplePMF P Enc Sig A.m_notes lam 0
  rw [fullH1CounterfeitWin_eq, fullH1'StepCounterfeitWin_eq,
    fullExpGame_eq_bind_sample, fullExpGame_eq_bind_sample]
  refine (abs_succProb_bind_bernoulli_sub_le μ _ _
    (fun x => if Function.Injective x.c then (0 : ℝ) else 1) _ _ _ _ fun x hx => ?_).trans ?_
  · by_cases hinj : Function.Injective x.c
    · simp only [hinj, ↓reduceIte]
      have hsub := fullVerSubspace_eq_recSubspace_of_injective hx hinj
      set view : FullAdvView P Enc Sig A.m_notes lam :=
        (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r))
      set vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool :=
        fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome
      have hOeq : genFullVerOracle vp
            (fun id => fullVerSubspaceV (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all id))
            (fun id => fullVerSubspaceW (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all id)) =
          genFullVerOracle vp (recSubspaceV x.I_all x.J_all x.bv x.c)
            (recSubspaceW x.I_all x.J_all x.bv x.c) := by
        funext ⟨id, isV, v, c', σ'⟩
        rw [genFullVerOracle_apply, genFullVerOracle_apply]
        by_cases hvp : vp c' σ' = true
        · have hs : (findNoteIdx x.c c').isSome = true := (Bool.and_eq_true _ _ |>.mp hvp).2
          simp only [hvp, ↓reduceIte, (hsub id c' hs).1, (hsub id c' hs).2]
        · simp [hvp]
      have hdiff0 : |fullCounterfeitInstWin A lam view x.bv vp
            (fun id => fullVerSubspaceV (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all id))
            (fun id => fullVerSubspaceW (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all id)) -
          fullCounterfeitInstWin A lam view x.bv vp (recSubspaceV x.I_all x.J_all x.bv x.c)
            (recSubspaceW x.I_all x.J_all x.bv x.c)| ≤ 0 := by
        rw [fullCounterfeitInstWin_eq, fullCounterfeitInstWin_eq, hOeq]
        have hpd := abs_genFullCounterfeitProb_pred_diff_le (m_notes := A.m_notes lam)
          (fun _ _ => false) (fun _ => vp) (fun _ => vp)
          (fun k => fullVerSubspaceV
            (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all (A.ids lam view k)))
          (fun k => fullVerSubspaceW
            (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all (A.ids lam view k)))
          (fun k => recSubspaceV x.I_all x.J_all x.bv x.c (A.ids lam view k))
          (fun k => recSubspaceW x.I_all x.J_all x.bv x.c (A.ids lam view k))
          (fun k c' σ' _ => ⟨rfl, fun hvp =>
            hsub (A.ids lam view k) c' (Bool.and_eq_true _ _ |>.mp hvp).2⟩)
          (reassocFullCounterfeit (runValue phaseStep (A.U lam view)
            (A.E lam view (multiSubspaceState (fun r => (x.bv r).A)))
            (genFullVerOracle vp (recSubspaceV x.I_all x.J_all x.bv x.c)
              (recSubspaceW x.I_all x.J_all x.bv x.c)) (A.T lam)))
        refine hpd.trans (le_of_eq ?_)
        simp
      exact hdiff0
    · simp only [hinj, ↓reduceIte]
      have h0a := fullCounterfeitInstWin_nonneg A lam
        (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r)) x.bv
        (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
        (fun id => fullVerSubspaceV (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all id))
        (fun id => fullVerSubspaceW (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all id))
      have h1a := fullCounterfeitInstWin_le_one A lam
        (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r)) x.bv
        (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
        (fun id => fullVerSubspaceV (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all id))
        (fun id => fullVerSubspaceW (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all id))
      have h0b := fullCounterfeitInstWin_nonneg A lam
        (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r)) x.bv
        (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
        (recSubspaceV x.I_all x.J_all x.bv x.c) (recSubspaceW x.I_all x.J_all x.bv x.c)
      have h1b := fullCounterfeitInstWin_le_one A lam
        (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r)) x.bv
        (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
        (recSubspaceV x.I_all x.J_all x.bv x.c) (recSubspaceW x.I_all x.J_all x.bv x.c)
      rw [abs_le]; constructor <;> linarith
  · have hrew : (∑ x : FullExpSample P Enc Sig A.m_notes lam,
        (μ x).toReal * if Function.Injective x.c then (0 : ℝ) else 1) =
        ∑ x : FullExpSample P Enc Sig A.m_notes lam,
          if Function.Injective x.c then (0 : ℝ) else (μ x).toReal := by
      refine sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hrew]
    exact fullFQM_not_injective_prob_le A.m_notes lam

/-- **Hybrid `h1 → h1'` (Sabotage, `main.tex:635`)**: switching from decrypted subspaces to
recorded subspaces changes the sabotage win probability by at most
`m_notes(λ)^2 · cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam`. -/
theorem fullFQM_h1_h1'_sabotage {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ) :
    |fullH1SabWin A lam - fullH1'StepSabWin A lam 0| ≤
      (A.m_notes lam : ℝ) ^ 2 * (cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam : ℝ) := by
  classical
  let : Fintype (FullExpSample P Enc Sig A.m_notes lam) := Fintype.ofFinite _
  set μ := fullExpSamplePMF P Enc Sig A.m_notes lam 0
  rw [fullH1SabWin_eq, fullH1'StepSabWin_eq,
    fullExpGame_eq_bind_sample, fullExpGame_eq_bind_sample]
  refine (abs_succProb_bind_bernoulli_sub_le μ _ _
    (fun x => if Function.Injective x.c then (0 : ℝ) else 1) _ _ _ _ fun x hx => ?_).trans ?_
  · by_cases hinj : Function.Injective x.c
    · simp only [hinj, ↓reduceIte]
      have hsub := fullVerSubspace_eq_recSubspace_of_injective hx hinj
      set view : FullAdvView P Enc Sig A.m_notes lam :=
        (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r))
      set vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool :=
        fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome
      have hOeq : genFullVerOracle vp
            (fun id => fullVerSubspaceV (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all id))
            (fun id => fullVerSubspaceW (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all id)) =
          genFullVerOracle vp (recSubspaceV x.I_all x.J_all x.bv x.c)
            (recSubspaceW x.I_all x.J_all x.bv x.c) := by
        funext ⟨id, isV, v, c', σ'⟩
        rw [genFullVerOracle_apply, genFullVerOracle_apply]
        by_cases hvp : vp c' σ' = true
        · have hs : (findNoteIdx x.c c').isSome = true := (Bool.and_eq_true _ _ |>.mp hvp).2
          simp only [hvp, ↓reduceIte, (hsub id c' hs).1, (hsub id c' hs).2]
        · simp [hvp]
      rw [fullSabInstWin_eq, fullSabInstWin_eq, hOeq]
      have hpd := abs_genFullSabProb_pred_diff_le (fun _ _ => false) vp vp
        (fullVerSubspaceV (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all (A.id₁ lam view)))
        (fullVerSubspaceW (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all (A.id₁ lam view)))
        (fullVerSubspaceV (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all (A.id₂ lam view)))
        (fullVerSubspaceW (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all (A.id₂ lam view)))
        (recSubspaceV x.I_all x.J_all x.bv x.c (A.id₁ lam view))
        (recSubspaceW x.I_all x.J_all x.bv x.c (A.id₁ lam view))
        (recSubspaceV x.I_all x.J_all x.bv x.c (A.id₂ lam view))
        (recSubspaceW x.I_all x.J_all x.bv x.c (A.id₂ lam view))
        (fun c' σ' _ => ⟨rfl, fun hvp =>
          let hs := (Bool.and_eq_true _ _ |>.mp hvp).2
          ⟨(hsub (A.id₁ lam view) c' hs).1, (hsub (A.id₁ lam view) c' hs).2,
           (hsub (A.id₂ lam view) c' hs).1, (hsub (A.id₂ lam view) c' hs).2⟩⟩)
        (reassocFullSab (runValue phaseStep (A.U lam view)
          (A.E lam view (multiSubspaceState (fun r => (x.bv r).A)))
          (genFullVerOracle vp (recSubspaceV x.I_all x.J_all x.bv x.c)
            (recSubspaceW x.I_all x.J_all x.bv x.c)) (A.T lam)))
      refine hpd.trans (le_of_eq ?_)
      simp
    · simp only [hinj, ↓reduceIte]
      have h0a := fullSabInstWin_nonneg A lam
        (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r)) x.bv
        (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
        (fun id => fullVerSubspaceV (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all id))
        (fun id => fullVerSubspaceW (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all id))
      have h1a := fullSabInstWin_le_one A lam
        (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r)) x.bv
        (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
        (fun id => fullVerSubspaceV (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all id))
        (fun id => fullVerSubspaceW (mkHonestSVKs x.pk x.sk x.encKeys x.I_all x.J_all id))
      have h0b := fullSabInstWin_nonneg A lam
        (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r)) x.bv
        (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
        (recSubspaceV x.I_all x.J_all x.bv x.c) (recSubspaceW x.I_all x.J_all x.bv x.c)
      have h1b := fullSabInstWin_le_one A lam
        (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r)) x.bv
        (fun c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome)
        (recSubspaceV x.I_all x.J_all x.bv x.c) (recSubspaceW x.I_all x.J_all x.bv x.c)
      rw [abs_le]; constructor <;> linarith
  · have hrew : (∑ x : FullExpSample P Enc Sig A.m_notes lam,
        (μ x).toReal * if Function.Injective x.c then (0 : ℝ) else 1) =
        ∑ x : FullExpSample P Enc Sig A.m_notes lam,
          if Function.Injective x.c then (0 : ℝ) else (μ x).toReal := by
      refine sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hrew]
    exact fullFQM_not_injective_prob_le A.m_notes lam

/-! ### Step 3 (`h1' → h2`): CPA Left-or-Right Hybrid (`main.tex:641, 646`) -/

/-- Generic left-or-right CPA adversary interpolating `fullExpGame` from `s = 0` (`h1'`) to
`s = 2 * m * m_notes` (`h2`) by sampling a uniformly random coordinate `(idx*, r*)`. -/
noncomputable def fullHybridCPAAdv {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (m_notes : ℕ → ℕ) (m_notes_poly : Cslib.PolynomiallyBounded m_notes)
    (m_notes_pos : ∀ lam, 0 < m_notes lam)
    (winFn : ∀ lam,
      Sig.PK lam → Sig.SK lam →
      (Fin (2 * P.m lam) → Enc.Key lam) →
      (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) →
      (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) →
      (Fin (m_notes lam) → BanknoteVectors (P.m lam)) →
      (Fin (m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam) →
      (Fin (m_notes lam) → Sig.Sig lam) → ℝ)
    (hwin_nn : ∀ lam pk sk ek I J bv c σ, 0 ≤ winFn lam pk sk ek I J bv c σ)
    (hwin_le : ∀ lam pk sk ek I J bv c σ, winFn lam pk sk ek I J bv c σ ≤ 1) :
    CPAAdversary Enc where
  q := m_notes
  q_poly := m_notes_poly
  State lam :=
    Bool × Fin (2 * P.m lam) × Fin (m_notes lam) × Sig.PK lam × Sig.SK lam ×
    (Fin (2 * P.m lam) → Enc.Key lam) ×
    (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) ×
    (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) ×
    (Fin (m_notes lam) → BanknoteVectors (P.m lam)) ×
    (Fin (m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam)
  choose lam :=
    have : Nonempty (Fin (P.m lam)) := ⟨⟨0, P.m_pos lam⟩⟩
    have hKpos : 0 < 2 * P.m lam * m_notes lam :=
      Nat.mul_pos (by have := P.m_pos lam; omega) (m_notes_pos lam)
    have : Nonempty (Fin (2 * P.m lam * m_notes lam)) := ⟨⟨0, hKpos⟩⟩
    (uniformOfFintype (Fin (2 * P.m lam * m_notes lam))).bind fun s =>
      let idxStar : Fin (2 * P.m lam) :=
        ⟨s.1 / m_notes lam, Nat.div_lt_of_lt_mul (by linarith [s.isLt])⟩
      let rStar : Fin (m_notes lam) := ⟨s.1 % m_notes lam, Nat.mod_lt _ (m_notes_pos lam)⟩
      (Sig.keygen lam).bind fun ⟨pk, sk⟩ =>
        (Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).bind fun ekOther =>
          (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun I_all =>
            (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun J_all =>
              (Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) =>
                banknoteVectorsPMF (P.m lam)).bind fun bv =>
                  (uniformOfFintype
                    (Fin (m_notes lam) → Fin (2 * P.m lam) → Vec (2 * P.m lam))).bind
                    fun junk =>
                      (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                        Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                          Enc.enc lam (ekOther idx)
                            (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                              (fun r' => (bv r').realVec) junk r idx)).map fun cOther =>
                        let skip := isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all idxStar
                        let auxMsgs : Fin (m_notes lam) → Vec (2 * P.m lam) := fun r =>
                          hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                            (fun r' => (bv r').realVec) junk r idxStar
                        ((skip, idxStar, rStar, pk, sk, ekOther, I_all, J_all, bv, cOther),
                          auxMsgs, (bv rStar).realVec idxStar, junk rStar idxStar)
  dist lam st auxCTs cStar :=
    let ⟨skip, idxStar, rStar, pk, sk, ekOther, I_all, J_all, bv, cOther⟩ := st
    if skip = true then PMF.pure false
    else
      let c : Fin (m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam := fun r idx =>
        if idx = idxStar then (if r = rStar then cStar else auxCTs r) else cOther r idx
      (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) => Sig.sign lam sk (c r)).bind fun σ =>
        bernoulliOfReal (winFn lam pk sk ekOther I_all J_all bv c σ)
          (hwin_nn lam pk sk ekOther I_all J_all bv c σ)
          (hwin_le lam pk sk ekOther I_all J_all bv c σ)

/-- Exact telescoping identity for `h1' → h2`: for any `winFn` that depends on `encKeys` only on
adversarial indices (`isAdvEncIdx = true`), the difference between `s = 0` and
`s = 2 * m * m_notes` equals `(2 * m * m_notes) · cpaAdvantage Enc (fullHybridCPAAdv ...) lam`. -/
theorem fullFQM_h1'_h2_gen {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (m_notes : ℕ → ℕ) (m_notes_poly : Cslib.PolynomiallyBounded m_notes)
    (m_notes_pos : ∀ lam, 0 < m_notes lam)
    (winFn : ∀ lam,
      Sig.PK lam → Sig.SK lam →
      (Fin (2 * P.m lam) → Enc.Key lam) →
      (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) →
      (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) →
      (Fin (m_notes lam) → BanknoteVectors (P.m lam)) →
      (Fin (m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam) →
      (Fin (m_notes lam) → Sig.Sig lam) → ℝ)
    (hwin_nn : ∀ lam pk sk ek I J bv c σ, 0 ≤ winFn lam pk sk ek I J bv c σ)
    (hwin_le : ∀ lam pk sk ek I J bv c σ, winFn lam pk sk ek I J bv c σ ≤ 1)
    (hwin_keys : ∀ lam pk sk ek₁ ek₂ I J bv c σ,
      (∀ idx, isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I J idx = true → ek₁ idx = ek₂ idx) →
      winFn lam pk sk ek₁ I J bv c σ = winFn lam pk sk ek₂ I J bv c σ)
    (lam : ℕ) :
    |(succProbability (fullExpGame m_notes lam 0 (winFn lam)
        (hwin_nn lam) (hwin_le lam)) : ℝ) -
      (succProbability (fullExpGame m_notes lam (2 * P.m lam * m_notes lam) (winFn lam)
        (hwin_nn lam) (hwin_le lam)) : ℝ)| =
      ((2 * P.m lam * m_notes lam : ℕ) : ℝ) *
        (cpaAdvantage Enc
          (fullHybridCPAAdv m_notes m_notes_poly m_notes_pos winFn hwin_nn hwin_le) lam : ℝ) := by
  classical
  set K := 2 * P.m lam * m_notes lam
  have hKpos : 0 < K := Nat.mul_pos (by have := P.m_pos lam; omega) (m_notes_pos lam)
  have : Nonempty (Fin K) := ⟨⟨0, hKpos⟩⟩
  have : Nonempty (Fin (P.m lam)) := ⟨⟨0, P.m_pos lam⟩⟩
  set D := fullHybridCPAAdv m_notes m_notes_poly m_notes_pos winFn hwin_nn hwin_le
  -- Define per-step conditional game `stepGame s I J` (for `s ≤ K`) and per-step CPA game
  -- `cpaStep s b I J`.
  let stepGame (s : ℕ) (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) : Game :=
    (Sig.keygen lam).bind fun ⟨pk, sk⟩ =>
      (Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).bind fun encKeys =>
        (Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) =>
          banknoteVectorsPMF (P.m lam)).bind fun bv =>
            (uniformOfFintype (Fin (m_notes lam) → Fin (2 * P.m lam) → Vec (2 * P.m lam))).bind
              fun junk =>
                (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                  Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                    Enc.enc lam (encKeys idx)
                      (hybridPlaintext s (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                        (fun r' => (bv r').realVec) junk r idx)).bind fun c =>
                  (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                    Sig.sign lam sk (c r)).bind fun σ =>
                      bernoulliOfReal (winFn lam pk sk encKeys I_all J_all bv c σ)
                        (hwin_nn lam pk sk encKeys I_all J_all bv c σ)
                        (hwin_le lam pk sk encKeys I_all J_all bv c σ)
  have hcomm2 : ∀ {α β γ δ : Type} (p : PMF α) (q : PMF β) (r : PMF γ)
      (f : α → β → γ → PMF δ),
      (p.bind fun a => q.bind fun b => r.bind fun c => f a b c) =
        q.bind fun b => r.bind fun c => p.bind fun a => f a b c := by
    intro α β γ δ p q r f
    rw [PMF.bind_comm]
    exact bind_congr_on_support _ _ _ fun b _ => PMF.bind_comm _ _ _
  have hfull_eq' : ∀ s : ℕ, fullExpGame m_notes lam s (winFn lam) (hwin_nn lam) (hwin_le lam) =
      (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun I_all =>
        (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun J_all =>
          stepGame s I_all J_all := fun s => by
    rw [fullExpGame_eq]
    dsimp only [stepGame]
    conv_lhs =>
      arg 2; ext p
      rw [hcomm2]
    rw [hcomm2]
  -- Decompose `cpaGame Enc D b lam` over `(s, I_all, J_all)` and match each `(s, I_all, J_all)`.
  let cpaStep (s : Fin K) (b : Bool)
      (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) : Game :=
    let idxStar : Fin (2 * P.m lam) :=
      ⟨s.1 / m_notes lam, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact s.isLt)⟩
    let rStar : Fin (m_notes lam) := ⟨s.1 % m_notes lam, Nat.mod_lt _ (m_notes_pos lam)⟩
    if isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all idxStar = true then PMF.pure false
    else
      (Enc.keygen lam).bind fun k =>
        (Sig.keygen lam).bind fun ⟨pk, sk⟩ =>
          (Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).bind fun ekOther =>
            (Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) =>
              banknoteVectorsPMF (P.m lam)).bind fun bv =>
                (uniformOfFintype
                  (Fin (m_notes lam) → Fin (2 * P.m lam) → Vec (2 * P.m lam))).bind
                  fun junk =>
                    (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                      Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                        Enc.enc lam (ekOther idx)
                          (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                            (fun r' => (bv r').realVec) junk r idx)).bind fun cOther =>
                      (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                        Enc.enc lam k
                          (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                            (fun r' => (bv r').realVec) junk r idxStar)).bind fun auxCTs =>
                        (Enc.enc lam k (if b = false then (bv rStar).realVec idxStar
                            else junk rStar idxStar)).bind fun cStar =>
                          let c : Fin (m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam := fun r idx =>
                            if idx = idxStar then (if r = rStar then cStar else auxCTs r)
                            else cOther r idx
                          (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                            Sig.sign lam sk (c r)).bind fun σ =>
                              bernoulliOfReal (winFn lam pk sk ekOther I_all J_all bv c σ)
                                (hwin_nn lam pk sk ekOther I_all J_all bv c σ)
                                (hwin_le lam pk sk ekOther I_all J_all bv c σ)
  have hcpa_eq : ∀ b : Bool, cpaGame Enc D b lam =
      (uniformOfFintype (Fin K)).bind fun s =>
        (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun I_all =>
          (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun J_all =>
            cpaStep s b I_all J_all := fun b => by
    rw [cpaGame_eq]
    dsimp only [D, fullHybridCPAAdv]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
    refine bind_congr_on_support _ _ _ fun s _ => ?_
    conv_lhs =>
      arg 2; ext k; arg 2; ext p
      rw [hcomm2]
    conv_lhs =>
      arg 2; ext k
      rw [hcomm2]
    rw [hcomm2]
    refine bind_congr_on_support _ _ _ fun I_all _ => ?_
    refine bind_congr_on_support _ _ _ fun J_all _ => ?_
    dsimp only [cpaStep]
    by_cases hskip : isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all
        ⟨s.1 / m_notes lam,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq s.isLt (Nat.mul_comm _ _))⟩ = true
    · simp only [hskip, ↓reduceIte, PMF.bind_const]
    · simp only [hskip]; rfl
  -- Key step: match `cpaStep s false - cpaStep s true` with `stepGame s - stepGame (s + 1)`.
  have hmatch : ∀ (s : Fin K) (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)),
      ((cpaStep s false I_all J_all true).toReal - (cpaStep s true I_all J_all true).toReal) =
        ((stepGame s.1 I_all J_all true).toReal -
          (stepGame (s.1 + 1) I_all J_all true).toReal) := by
    intro s I_all J_all
    set idxStar : Fin (2 * P.m lam) :=
      ⟨s.1 / m_notes lam, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact s.isLt)⟩
    set rStar : Fin (m_notes lam) := ⟨s.1 % m_notes lam, Nat.mod_lt _ (m_notes_pos lam)⟩
    have hdiv_mod : idxStar.1 * m_notes lam + rStar.1 = s.1 := by
      dsimp only [idxStar, rStar]
      rw [mul_comm]; exact Nat.div_add_mod s.1 (m_notes lam)
    by_cases hskip : isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all idxStar = true
    · have h1 : cpaStep s false I_all J_all = PMF.pure false := by simp [cpaStep, idxStar, hskip]
      have h2 : cpaStep s true I_all J_all = PMF.pure false := by simp [cpaStep, idxStar, hskip]
      have hmsg_eq : ∀ (bv : Fin (m_notes lam) → BanknoteVectors (P.m lam))
          (junk : Fin (m_notes lam) → Fin (2 * P.m lam) → Vec (2 * P.m lam))
          (r : Fin (m_notes lam)) (idx : Fin (2 * P.m lam)),
          hybridPlaintext (s.1 + 1) (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
            (fun r' => (bv r').realVec) junk r idx =
          hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
            (fun r' => (bv r').realVec) junk r idx := fun bv junk r idx => by
        rw [hybridPlaintext_eq, hybridPlaintext_eq]
        by_cases ha : isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all idx = true
        · simp [ha]
        · have hne_pos : idx.1 * m_notes lam + r.1 ≠ s.1 := by
            intro heq
            have hidx : idx.1 = idxStar.1 := by
              have hq := congrArg (· / m_notes lam) heq
              rw [mul_comm idx.1, Nat.mul_add_div (m_notes_pos lam),
                Nat.div_eq_of_lt r.isLt, add_zero] at hq
              exact hq
            have : idx = idxStar := Fin.ext hidx
            rw [this] at ha; exact ha hskip
          have hiff : idx.1 * m_notes lam + r.1 < s.1 + 1 ↔ idx.1 * m_notes lam + r.1 < s.1 := by
            omega
          simp only [ha, hiff]
      have hst : stepGame (s.1 + 1) I_all J_all = stepGame s.1 I_all J_all := by
        dsimp only [stepGame]; simp_rw [hmsg_eq]
      rw [h1, h2, hst, sub_self, sub_self]
    · have hcpa_b : ∀ b : Bool,
          cpaStep s b I_all J_all = stepGame (if b = false then s.1 else s.1 + 1) I_all J_all := by
        intro b
        dsimp only [cpaStep, stepGame]
        have hskip' : isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all
            ⟨s.1 / m_notes lam, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact s.isLt)⟩ ≠ true :=
          hskip
        simp only [hskip']
        rw [PMF.bind_comm]
        refine bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
        -- Combine `k` and `ekOther` into `encKeys := update ekOther idxStar k`.
        have hek_upd :
            ((Enc.keygen lam).bind fun k =>
              (Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).bind
                fun ekOther =>
                  (Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) =>
                    banknoteVectorsPMF (P.m lam)).bind fun bv =>
                      (uniformOfFintype (Fin (m_notes lam) → Fin (2 * P.m lam) →
                          Vec (2 * P.m lam))).bind fun junk =>
                        (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                          Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                            Enc.enc lam (ekOther idx)
                              (hybridPlaintext s.1
                                (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                                (fun r' => (bv r').realVec) junk r idx)).bind fun cOther =>
                          (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                            Enc.enc lam k
                              (hybridPlaintext s.1
                                (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                                (fun r' => (bv r').realVec) junk r idxStar)).bind fun auxCTs =>
                            (Enc.enc lam k (if b = false then (bv rStar).realVec idxStar
                                else junk rStar idxStar)).bind fun cStar =>
                              let c : Fin (m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam :=
                                fun r idx =>
                                  if idx = idxStar then (if r = rStar then cStar else auxCTs r)
                                  else cOther r idx
                              (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                                Sig.sign lam sk (c r)).bind fun σ =>
                                  bernoulliOfReal (winFn lam pk sk ekOther I_all J_all bv c σ)
                                    (hwin_nn lam pk sk ekOther I_all J_all bv c σ)
                                    (hwin_le lam pk sk ekOther I_all J_all bv c σ)) =
            ((Enc.keygen lam).bind fun k =>
              (Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).map
                fun ekOther => Function.update ekOther idxStar k).bind fun encKeys =>
              (Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) =>
                banknoteVectorsPMF (P.m lam)).bind fun bv =>
                  (uniformOfFintype (Fin (m_notes lam) → Fin (2 * P.m lam) →
                      Vec (2 * P.m lam))).bind fun junk =>
                    (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                      Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                        Enc.enc lam (encKeys idx)
                          (hybridPlaintext (if b = false then s.1 else s.1 + 1)
                            (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                            (fun r' => (bv r').realVec) junk r idx)).bind fun c =>
                      (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                        Sig.sign lam sk (c r)).bind fun σ =>
                          bernoulliOfReal (winFn lam pk sk encKeys I_all J_all bv c σ)
                            (hwin_nn lam pk sk encKeys I_all J_all bv c σ)
                            (hwin_le lam pk sk encKeys I_all J_all bv c σ) := by
          simp only [PMF.bind_bind, PMF.bind_map]
          refine bind_congr_on_support _ _ _ fun k _ => ?_
          refine bind_congr_on_support _ _ _ fun ekOther _ => ?_
          refine bind_congr_on_support _ _ _ fun bv _ => ?_
          refine bind_congr_on_support _ _ _ fun junk _ => ?_
          -- Prove the ciphertext distribution matches!
          set s' := if b = false then s.1 else s.1 + 1
          have hwin_eq : ∀ c σ,
              winFn lam pk sk ekOther I_all J_all bv c σ =
                winFn lam pk sk (Function.update ekOther idxStar k) I_all J_all bv c σ :=
            fun c σ => hwin_keys lam pk sk _ _ I_all J_all bv c σ fun idx hidx => by
              have hne : idx ≠ idxStar := fun h => hskip (h ▸ hidx)
              simp [hne]
          have hct_eq :
              ((Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                  Enc.enc lam (ekOther idx)
                    (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                      (fun r' => (bv r').realVec) junk r idx)).bind fun cOther =>
                (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                  Enc.enc lam k
                    (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                      (fun r' => (bv r').realVec) junk r idxStar)).bind fun auxCTs =>
                  (Enc.enc lam k (if b = false then (bv rStar).realVec idxStar
                      else junk rStar idxStar)).map fun cStar =>
                    (fun r idx => if idx = idxStar then
                        if r = rStar then cStar else auxCTs r else cOther r idx)) =
              Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                  Enc.enc lam (Function.update ekOther idxStar k idx)
                    (hybridPlaintext s' (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                      (fun r' => (bv r').realVec) junk r idx) := by
            -- First combine `auxCTs` and `cStar` via `pmf_pi_update` at `rStar`!
            have hcol :
                ((Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                  Enc.enc lam k
                    (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                      (fun r' => (bv r').realVec) junk r idxStar)).bind fun auxCTs =>
                  (Enc.enc lam k (if b = false then (bv rStar).realVec idxStar
                      else junk rStar idxStar)).map fun cStar =>
                    Function.update auxCTs rStar cStar) =
                Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                  Enc.enc lam k
                    (hybridPlaintext s' (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                      (fun r' => (bv r').realVec) junk r idxStar) := by
              have hcomm_col :
                  ((Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                    Enc.enc lam k
                      (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                        (fun r' => (bv r').realVec) junk r idxStar)).bind fun auxCTs =>
                    (Enc.enc lam k (if b = false then (bv rStar).realVec idxStar
                        else junk rStar idxStar)).map fun cStar =>
                      Function.update auxCTs rStar cStar) =
                  ((Enc.enc lam k (if b = false then (bv rStar).realVec idxStar
                      else junk rStar idxStar)).bind fun cStar =>
                    (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                      Enc.enc lam k
                        (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                          (fun r' => (bv r').realVec) junk r idxStar)).map fun auxCTs =>
                      Function.update auxCTs rStar cStar) := by
                exact PMF.bind_comm
                  (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                    Enc.enc lam k
                      (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                        (fun r' => (bv r').realVec) junk r idxStar))
                  (Enc.enc lam k (if b = false then (bv rStar).realVec idxStar
                      else junk rStar idxStar))
                  (fun auxCTs cStar => PMF.pure (Function.update auxCTs rStar cStar))
              rw [hcomm_col, pmf_pi_update]
              congr 1; funext r
              by_cases hr : r = rStar
              · subst hr
                rw [Function.update_self]
                congr 1
                rw [hybridPlaintext_eq]
                simp only [hskip, hdiv_mod]
                cases b <;> simp [s']
              · rw [Function.update_of_ne hr]
                congr 1
                rw [hybridPlaintext_eq, hybridPlaintext_eq]
                have hne_pos : idxStar.1 * m_notes lam + r.1 ≠ s.1 := by
                  intro heq
                  have hr_eq : r.1 = rStar.1 := by
                    have hm := congrArg (· % m_notes lam) heq
                    rw [mul_comm idxStar.1, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt] at hm
                    exact hm
                  exact hr (Fin.ext hr_eq)
                have hiff : idxStar.1 * m_notes lam + r.1 < s' ↔
                    idxStar.1 * m_notes lam + r.1 < s.1 := by
                  cases b
                  · simp only [s', ↓reduceIte]
                  · simp only [s', Bool.true_eq_false, ↓reduceIte]; omega
                simp [hskip, hiff]
            -- Now combine `cOther` and the `idxStar` column via `pmf_pi_swap` + `pmf_pi_update`!
            have hcol_rew :
                ((Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                  Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                    Enc.enc lam (ekOther idx)
                      (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                        (fun r' => (bv r').realVec) junk r idx)).bind fun cOther =>
                  (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                    Enc.enc lam k
                      (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                        (fun r' => (bv r').realVec) junk r idxStar)).bind fun auxCTs =>
                    (Enc.enc lam k (if b = false then (bv rStar).realVec idxStar
                        else junk rStar idxStar)).map fun cStar =>
                      (fun r idx => if idx = idxStar then
                          if r = rStar then cStar else auxCTs r else cOther r idx)) =
                ((Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                  Enc.enc lam k
                    (hybridPlaintext s' (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                      (fun r' => (bv r').realVec) junk r idxStar)).bind fun col =>
                  (Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                    Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                      Enc.enc lam (ekOther idx)
                        (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                          (fun r' => (bv r').realVec) junk r idx)).map fun cT =>
                    Function.update cT idxStar col).map (fun f r idx => f idx r) := by
              rw [← hcol, pmf_pi_swap, PMF.bind_map]
              simp only [Function.comp_def]
              rw [PMF.bind_comm]
              simp only [PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp,
                Function.comp_def]
              refine bind_congr_on_support _ _ _ fun auxCTs _ => ?_
              change ((Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                  Enc.enc lam (ekOther idx)
                    (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                      (fun r' => (bv r').realVec) junk r idx)).bind fun cT =>
                (Enc.enc lam k (if b = false then (bv rStar).realVec idxStar
                    else junk rStar idxStar)).bind fun cStar =>
                  PMF.pure (fun r idx => if idx = idxStar then
                    if r = rStar then cStar else auxCTs r else cT idx r)) =
                ((Enc.enc lam k (if b = false then (bv rStar).realVec idxStar
                    else junk rStar idxStar)).bind fun cStar =>
                  (Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                    Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                      Enc.enc lam (ekOther idx)
                        (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                          (fun r' => (bv r').realVec) junk r idx)).bind fun cT =>
                    PMF.pure (fun r idx =>
                      Function.update cT idxStar (Function.update auxCTs rStar cStar) idx r))
              rw [PMF.bind_comm]
              refine bind_congr_on_support _ _ _ fun cStar _ => ?_
              refine bind_congr_on_support _ _ _ fun cT _ => ?_
              congr 1; funext r idx
              by_cases hidx : idx = idxStar
              · subst hidx
                by_cases hr : r = rStar <;> simp [hr]
              · simp [hidx]
            rw [hcol_rew, pmf_pi_update, pmf_pi_swap]
            congr 1; congr 1; funext idx
            by_cases hidx : idx = idxStar
            · subst hidx; simp
            · rw [Function.update_of_ne hidx]
              congr 1; funext r
              rw [Function.update_of_ne hidx]
              congr 1
              rw [hybridPlaintext_eq, hybridPlaintext_eq]
              have hne_pos : idx.1 * m_notes lam + r.1 ≠ s.1 := by
                intro heq
                have hi : idx.1 = idxStar.1 := by
                  have hq := congrArg (· / m_notes lam) heq
                  rw [mul_comm idx.1, Nat.mul_add_div (m_notes_pos lam),
                    Nat.div_eq_of_lt r.isLt, add_zero] at hq
                  exact hq
                exact hidx (Fin.ext hi)
              have hiff : idx.1 * m_notes lam + r.1 < s' ↔
                  idx.1 * m_notes lam + r.1 < s.1 := by
                cases b
                · simp only [s', ↓reduceIte]
                · simp only [s', Bool.true_eq_false, ↓reduceIte]; omega
              simp [hiff]
          have hbind_eq : ∀ (pC : PMF (Fin (m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam)),
              (pC.bind fun c =>
                (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) => Sig.sign lam sk (c r)).bind
                  fun σ => bernoulliOfReal (winFn lam pk sk ekOther I_all J_all bv c σ)
                    (hwin_nn lam pk sk ekOther I_all J_all bv c σ)
                    (hwin_le lam pk sk ekOther I_all J_all bv c σ)) =
              (pC.bind fun c =>
                (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) => Sig.sign lam sk (c r)).bind
                  fun σ => bernoulliOfReal
                    (winFn lam pk sk (Function.update ekOther idxStar k) I_all J_all bv c σ)
                    (hwin_nn lam pk sk (Function.update ekOther idxStar k) I_all J_all bv c σ)
                    (hwin_le lam pk sk
                      (Function.update ekOther idxStar k) I_all J_all bv c σ)) := by
            intro pC
            refine bind_congr_on_support _ _ _ fun c _ => ?_
            refine bind_congr_on_support _ _ _ fun σ _ => ?_
            simp_rw [hwin_eq c σ]
          have hlhs_rew :
              ((Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                  Enc.enc lam (ekOther idx)
                    (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                      (fun r' => (bv r').realVec) junk r idx)).bind fun cOther =>
                (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                  Enc.enc lam k
                    (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                      (fun r' => (bv r').realVec) junk r idxStar)).bind fun auxCTs =>
                  (Enc.enc lam k (if b = false then (bv rStar).realVec idxStar
                      else junk rStar idxStar)).bind fun cStar =>
                    let c : Fin (m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam := fun r idx =>
                      if idx = idxStar then (if r = rStar then cStar else auxCTs r)
                      else cOther r idx
                    (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                      Sig.sign lam sk (c r)).bind fun σ =>
                        bernoulliOfReal (winFn lam pk sk ekOther I_all J_all bv c σ)
                          (hwin_nn lam pk sk ekOther I_all J_all bv c σ)
                          (hwin_le lam pk sk ekOther I_all J_all bv c σ)) =
              (((Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                  Enc.enc lam (ekOther idx)
                    (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                      (fun r' => (bv r').realVec) junk r idx)).bind fun cOther =>
                (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                  Enc.enc lam k
                    (hybridPlaintext s.1 (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                      (fun r' => (bv r').realVec) junk r idxStar)).bind fun auxCTs =>
                  (Enc.enc lam k (if b = false then (bv rStar).realVec idxStar
                      else junk rStar idxStar)).map fun cStar =>
                    (fun r idx => if idx = idxStar then
                        if r = rStar then cStar else auxCTs r else cOther r idx)).bind fun c =>
                (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                  Sig.sign lam sk (c r)).bind fun σ =>
                    bernoulliOfReal (winFn lam pk sk ekOther I_all J_all bv c σ)
                      (hwin_nn lam pk sk ekOther I_all J_all bv c σ)
                      (hwin_le lam pk sk ekOther I_all J_all bv c σ)) := by
            simp only [PMF.bind_bind, PMF.bind_map]; rfl
          rw [hlhs_rew, hbind_eq, hct_eq]
        rw [hek_upd, pmf_pi_update]
        have hupd_const : Function.update (fun _ : Fin (2 * P.m lam) => Enc.keygen lam)
            idxStar (Enc.keygen lam) = fun _ => Enc.keygen lam := by
          funext idx; by_cases h : idx = idxStar <;> simp [h]
        rw [hupd_const]
      rw [hcpa_b false, hcpa_b true]; simp
  -- Telescope over `s : Fin K`!
  have htel : (succProbability (cpaGame Enc D false lam) : ℝ) -
        (succProbability (cpaGame Enc D true lam) : ℝ) =
      (K : ℝ)⁻¹ * ((succProbability (fullExpGame m_notes lam 0 (winFn lam)
          (hwin_nn lam) (hwin_le lam)) : ℝ) -
        (succProbability (fullExpGame m_notes lam K (winFn lam)
          (hwin_nn lam) (hwin_le lam)) : ℝ)) := by
    let pIJ := uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    have hstep_val : ∀ s : ℕ,
        (succProbability (fullExpGame m_notes lam s (winFn lam) (hwin_nn lam) (hwin_le lam)) : ℝ) =
        ∑ I_all, (pIJ I_all).toReal * ∑ J_all, (pIJ J_all).toReal *
          (stepGame s I_all J_all true).toReal := fun s => by
      rw [hfull_eq' s, succProb_bind_game]
      refine sum_congr rfl fun I_all _ => ?_
      congr 1
      have h2 := succProb_bind_game pIJ (stepGame s I_all)
      rw [coe_succProbability] at h2
      exact h2
    have hcpa_val : ∀ b : Bool,
        (succProbability (cpaGame Enc D b lam) : ℝ) =
        (K : ℝ)⁻¹ * ∑ s : Fin K, ∑ I_all, (pIJ I_all).toReal *
          ∑ J_all, (pIJ J_all).toReal * (cpaStep s b I_all J_all true).toReal := fun b => by
      rw [hcpa_eq b, succProb_bind_game, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      have hu : (uniformOfFintype (Fin K) s).toReal = (K : ℝ)⁻¹ := by
        rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]
      rw [hu]; congr 1
      have h1 := succProb_bind_game pIJ (fun I_all => pIJ.bind fun J_all => cpaStep s b I_all J_all)
      rw [coe_succProbability] at h1
      rw [h1]
      refine sum_congr rfl fun I_all _ => ?_
      congr 1
      have h2 := succProb_bind_game pIJ (cpaStep s b I_all)
      rw [coe_succProbability] at h2
      exact h2
    rw [hcpa_val false, hcpa_val true, ← mul_sub, ← sum_sub_distrib]
    congr 1
    have hinner : ∀ s : Fin K,
        (∑ I_all, (pIJ I_all).toReal *
          ∑ J_all, (pIJ J_all).toReal * (cpaStep s false I_all J_all true).toReal) -
        (∑ I_all, (pIJ I_all).toReal *
          ∑ J_all, (pIJ J_all).toReal * (cpaStep s true I_all J_all true).toReal) =
        (succProbability (fullExpGame m_notes lam s.1 (winFn lam)
            (hwin_nn lam) (hwin_le lam)) : ℝ) -
          (succProbability (fullExpGame m_notes lam (s.1 + 1) (winFn lam)
            (hwin_nn lam) (hwin_le lam)) : ℝ) := fun s => by
      rw [hstep_val s.1, hstep_val (s.1 + 1), ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun I_all _ => ?_
      rw [← mul_sub, ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun J_all _ => ?_
      rw [← mul_sub, ← mul_sub, hmatch s I_all J_all]
    simp_rw [hinner]
    let g : ℕ → ℝ := fun s =>
      (succProbability (fullExpGame m_notes lam s (winFn lam) (hwin_nn lam) (hwin_le lam)) : ℝ)
    change ∑ s : Fin K, (g s.1 - g (s.1 + 1)) = g 0 - g K
    rw [Fin.sum_univ_eq_sum_range (fun i => g i - g (i + 1)) K]
    exact Finset.sum_range_sub' g K
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
  rw [cpaAdvantage_eq, htel, abs_mul]
  have hinv_nn : (0 : ℝ) ≤ (K : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg K)
  rw [abs_of_nonneg hinv_nn, ← mul_assoc, mul_inv_cancel₀ hKne, one_mul]

/-- Explicit CPA adversary for Full FQM counterfeiting (`h1' → h2`, `main.tex:646`). -/
noncomputable def fullCounterfeitCPAAdv {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) : CPAAdversary Enc :=
  fullHybridCPAAdv A.m_notes A.m_notes_poly A.m_notes_pos
    (fun lam pk sk ek I J bv c σ =>
      fullCounterfeitInstWin A lam
        (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
        (fun c' σ' => Sig.verify lam pk c' σ' && (findNoteIdx c c').isSome)
        (recSubspaceV (P := P) (Enc := Enc) I J bv c)
        (recSubspaceW (P := P) (Enc := Enc) I J bv c))
    (fun lam _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_nonneg A lam _ _ _ _ _)
    (fun lam _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_le_one A lam _ _ _ _ _)

/-- **Hybrid `h1' → h2` (Counterfeiting, `main.tex:641, 646`)**. -/
theorem fullFQM_h1'_h2_counterfeit {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ) :
    |fullH1'StepCounterfeitWin A lam 0 - fullH2CounterfeitWin A lam| =
      ((2 * P.m lam * A.m_notes lam : ℕ) : ℝ) *
        (cpaAdvantage Enc (fullCounterfeitCPAAdv A) lam : ℝ) := by
  rw [fullH2CounterfeitWin_eq, fullH1'StepCounterfeitWin_eq, fullH1'StepCounterfeitWin_eq]
  unfold fullCounterfeitCPAAdv
  exact fullFQM_h1'_h2_gen A.m_notes A.m_notes_poly A.m_notes_pos
    (fun l pk sk ek I J bv c σ =>
      fullCounterfeitInstWin A l
        (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
        (fun c' σ' => Sig.verify l pk c' σ' && (findNoteIdx c c').isSome)
        (recSubspaceV (P := P) (Enc := Enc) I J bv c)
        (recSubspaceW (P := P) (Enc := Enc) I J bv c))
    (fun l _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_nonneg A l _ _ _ _ _)
    (fun l _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_le_one A l _ _ _ _ _)
    (fun l pk sk ek₁ ek₂ I J bv c σ hk => by
      have hcor := mkCorruptedSVKs_congr_keys (P := P) (Enc := Enc) (Sig := Sig)
        pk sk sk ek₁ ek₂ I J hk
      rw [hcor]) lam

/-- Explicit CPA adversary for Full FQM sabotage (`h1' → h2`, `main.tex:646`). -/
noncomputable def fullSabotageCPAAdv {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) : CPAAdversary Enc :=
  fullHybridCPAAdv A.m_notes A.m_notes_poly A.m_notes_pos
    (fun lam pk sk ek I J bv c σ =>
      fullSabInstWin A lam
        (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
        (fun c' σ' => Sig.verify lam pk c' σ' && (findNoteIdx c c').isSome)
        (recSubspaceV (P := P) (Enc := Enc) I J bv c)
        (recSubspaceW (P := P) (Enc := Enc) I J bv c))
    (fun lam _ _ _ _ _ _ _ _ => fullSabInstWin_nonneg A lam _ _ _ _ _)
    (fun lam _ _ _ _ _ _ _ _ => fullSabInstWin_le_one A lam _ _ _ _ _)

/-- **Hybrid `h1' → h2` (Sabotage, `main.tex:641, 646`)**. -/
theorem fullFQM_h1'_h2_sabotage {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ) :
    |fullH1'StepSabWin A lam 0 - fullH2SabWin A lam| =
      ((2 * P.m lam * A.m_notes lam : ℕ) : ℝ) *
        (cpaAdvantage Enc (fullSabotageCPAAdv A) lam : ℝ) := by
  rw [fullH2SabWin_eq, fullH1'StepSabWin_eq, fullH1'StepSabWin_eq]
  unfold fullSabotageCPAAdv
  exact fullFQM_h1'_h2_gen A.m_notes A.m_notes_poly A.m_notes_pos
    (fun l pk sk ek I J bv c σ =>
      fullSabInstWin A l
        (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
        (fun c' σ' => Sig.verify l pk c' σ' && (findNoteIdx c c').isSome)
        (recSubspaceV (P := P) (Enc := Enc) I J bv c)
        (recSubspaceW (P := P) (Enc := Enc) I J bv c))
    (fun l _ _ _ _ _ _ _ _ => fullSabInstWin_nonneg A l _ _ _ _ _)
    (fun l _ _ _ _ _ _ _ _ => fullSabInstWin_le_one A l _ _ _ _ _)
    (fun l pk sk ek₁ ek₂ I J bv c σ hk => by
      have hcor := mkCorruptedSVKs_congr_keys (P := P) (Enc := Enc) (Sig := Sig)
        pk sk sk ek₁ ek₂ I J hk
      rw [hcor]) lam

end Papers.arxiv_2110_09733

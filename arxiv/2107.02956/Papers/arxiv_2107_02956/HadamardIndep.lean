module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti, Victor Dalmau, "Fractional
   homomorphism, Weisfeiler-Leman invariance, and the Sherali-Adams hierarchy for the Constraint
   Satisfaction Problem", arXiv:2107.02956, https://arxiv.org/abs/2107.02956. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Hadamard-Closed Vector Families and Claim 4 (`cl:independent`)

Formalizes Claim 4 (`cl:independent`, `main.tex:781-823`) on Hadamard-closed families of
nonnegative real vectors, together with the linear-uniqueness corollary used in Lemma
`le:homtopartition` and `(4) → (3)` of Theorem `le:digraph`, and compiling counterexamples to
the literal statements of Claim 4(1) and Claim 4(2) when the omitted support hypotheses fail.

## Main definitions

* `IsHadamardClosed`: nonnegativity and closure under nonzero componentwise multiplication.
* `posSupport`: `P_X = {i | ∀ a ∈ X, a i ≠ 0}`.
* `distinguishes`: `D_X = {(i, j) | ∃ a ∈ X, a i ≠ a j}`.

## Main results

* `hadamard_exists_separating`: repaired Claim 4(1) (`cl:independent`, item 1) under
  `X.Nonempty` and `(posSupport X).Nonempty`.
* `hadamard_exists_linearIndependent`: repaired Claim 4(2) (`cl:independent`, item 2) under
  `∀ i, ∃ a ∈ X, a i ≠ 0`.
* `hadamard_eq_of_dotProduct_eq`: linear-uniqueness consequence for dot-product systems.
* `claim4_part1_literal_counterexample`, `claim4_part2_literal_counterexample`: counterexamples
  witnessing the sharpness of the added non-emptiness / non-zero-coordinate hypotheses.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2107_02956

/-! ### Core definitions for Hadamard-closed vector families -/

/-- A family `X` of vectors `ι → ℝ` is Hadamard-closed if all entries are nonnegative and every
nonzero componentwise product of two vectors in `X` belongs to `X`. -/
def IsHadamardClosed {ι : Type*} (X : Set (ι → ℝ)) : Prop :=
  (∀ a ∈ X, ∀ i, 0 ≤ a i) ∧
  ∀ a ∈ X, ∀ b ∈ X, (fun i ↦ a i * b i) ≠ 0 → (fun i ↦ a i * b i) ∈ X

/-- The always-nonzero coordinate set `P_X = {i | ∀ a ∈ X, a i ≠ 0}`. -/
def posSupport {ι : Type*} (X : Set (ι → ℝ)) : Set ι :=
  {i | ∀ a ∈ X, a i ≠ 0}

/-- The pair-distinguishing relation `D_X = {(i, j) | ∃ a ∈ X, a i ≠ a j}`. -/
def distinguishes {ι : Type*} (X : Set (ι → ℝ)) : Set (ι × ι) :=
  {p | ∃ a ∈ X, a p.1 ≠ a p.2}

/-- Characterization of `IsHadamardClosed`. -/
theorem isHadamardClosed_iff {ι : Type*} (X : Set (ι → ℝ)) :
    IsHadamardClosed X ↔
      (∀ a ∈ X, ∀ i, 0 ≤ a i) ∧
      ∀ a ∈ X, ∀ b ∈ X, (fun i ↦ a i * b i) ≠ 0 → (fun i ↦ a i * b i) ∈ X :=
  Iff.rfl

/-- Characterization of membership in `posSupport`. -/
theorem mem_posSupport_iff {ι : Type*} (X : Set (ι → ℝ)) (i : ι) :
    i ∈ posSupport X ↔ ∀ a ∈ X, a i ≠ 0 :=
  Iff.rfl

/-- Characterization of membership in `distinguishes`. -/
theorem mem_distinguishes_iff {ι : Type*} (X : Set (ι → ℝ)) (p : ι × ι) :
    p ∈ distinguishes X ↔ ∃ a ∈ X, a p.1 ≠ a p.2 :=
  Iff.rfl

/-! ### Power closure and Vandermonde independence helpers -/

private lemma hadamard_pow_mem {ι : Type*} {X : Set (ι → ℝ)} (hX : IsHadamardClosed X)
    {a : ι → ℝ} (ha : a ∈ X) (hne : a ≠ 0) :
    ∀ d : ℕ, 1 ≤ d → (fun i ↦ a i ^ d) ∈ X := by
  intro d hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction k with
  | zero =>
    simpa only [zero_add, pow_one] using ha
  | succ k ih =>
    have hpow : (fun i ↦ a i ^ (k + 1)) ∈ X := ih (Nat.succ_pos _)
    have hmul_eq : (fun i ↦ a i ^ (k + 1 + 1)) = (fun i ↦ (a i ^ (k + 1)) * a i) := by
      ext i; rw [pow_succ]
    rw [hmul_eq]
    refine hX.2 _ hpow _ ha ?_
    intro hzero
    apply hne
    ext i
    have hi := congrFun hzero i
    simp only [Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff (Nat.succ_ne_zero k)] at hi
    rcases hi with h | h <;> exact h

private lemma vandermonde_pow_linearIndependent {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (hpos : ∀ i, 0 < a i) (hinj : Function.Injective a) :
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    LinearIndependent ℝ (fun k : ι ↦ fun i : ι ↦ a i ^ ((e k).val + 1)) := by
  classical
  intro e
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let v : Fin (Fintype.card ι) → ℝ := fun r ↦ a (e.symm r)
  let V : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := Matrix.vandermonde v
  let w : Fin (Fintype.card ι) → ℝ := fun j ↦ c (e.symm j)
  have hVw : V *ᵥ w = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, w, Pi.zero_apply]
    have hci := congrFun hc (e.symm r)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
    have hsum : ∑ j : Fin (Fintype.card ι), v r ^ j.val * c (e.symm j) =
        (∑ k : ι, c k * a (e.symm r) ^ ((e k).val + 1)) * (a (e.symm r))⁻¹ := by
      have hre : ∑ j : Fin (Fintype.card ι), v r ^ j.val * c (e.symm j) =
          ∑ k : ι, a (e.symm r) ^ (e k).val * c k :=
        Fintype.sum_equiv e.symm _ _ fun j ↦ by simp [v]
      rw [hre, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hne : a (e.symm r) ≠ 0 := ne_of_gt (hpos (e.symm r))
      rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hne, mul_one, mul_comm]
    rw [hsum, hci, zero_mul]
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.2 fun i _ ↦ Finset.prod_ne_zero_iff.2 fun j hj ↦ ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.2 fun heq ↦ ne_of_gt hj (e.symm.injective (hinj heq))
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.2 hdet
  have hw0 : w = 0 := by
    have := congrArg (V⁻¹ *ᵥ ·) hVw
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using this
  intro k
  have hk := congrFun hw0 (e k)
  simpa [w] using hk

/-! ### Claim 4(1) (`cl:independent`, item 1): separating vector -/

private lemma hadamard_exists_separating_finset {ι : Type*} [Finite ι]
    {X : Set (ι → ℝ)} (hX : IsHadamardClosed X) :
    ∀ (Y : Finset (ι → ℝ)), Y.Nonempty → (↑Y : Set (ι → ℝ)) ⊆ X →
      (posSupport (Y : Set (ι → ℝ))).Nonempty →
      ∃ a ∈ X,
        (∀ i ∉ posSupport (Y : Set (ι → ℝ)), a i = 0) ∧
        (∀ i ∈ posSupport (Y : Set (ι → ℝ)), 0 < a i) ∧
        (∀ i ∈ posSupport (Y : Set (ι → ℝ)), ∀ j ∈ posSupport (Y : Set (ι → ℝ)),
          (i, j) ∈ distinguishes (Y : Set (ι → ℝ)) → a i ≠ a j) := by
  classical
  cases nonempty_fintype ι
  intro Y
  induction Y using Finset.induction_on with
  | empty => intro hne; exact (Finset.not_nonempty_empty hne).elim
  | @insert b Z hbZ ih =>
    intro _ hsub hPne
    by_cases hZ : Z = ∅
    · subst hZ
      have hb_mem : b ∈ ({b} : Finset (ι → ℝ)) := Finset.mem_singleton_self b
      refine ⟨b, hsub hb_mem, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i _ j _ hdist ↦ ?_⟩
      · rw [mem_posSupport_iff] at hi
        push Not at hi
        rcases hi with ⟨x, hx, hxz⟩
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | h
        · exact hxz
        · exact (Finset.notMem_empty _ h).elim
      · have hne : b i ≠ 0 := hi b hb_mem
        exact lt_of_le_of_ne (hX.1 b (hsub hb_mem) i) hne.symm
      · rcases hdist with ⟨x, hx, hne⟩
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | h
        · exact hne
        · exact (Finset.notMem_empty _ h).elim
    · have hZne : Z.Nonempty := Finset.nonempty_iff_ne_empty.2 hZ
      have hZsub : (↑Z : Set (ι → ℝ)) ⊆ X :=
        (Finset.coe_subset.2 (Finset.subset_insert b Z)).trans hsub
      have hPZ_sub : posSupport ((insert b Z : Finset (ι → ℝ)) : Set (ι → ℝ)) ⊆
          posSupport (Z : Set (ι → ℝ)) := fun i hi x hx ↦ hi x (by simp [hx])
      have hPZne : (posSupport (Z : Set (ι → ℝ))).Nonempty := hPne.mono hPZ_sub
      obtain ⟨a, haX, haZero, haPos, haSep⟩ := ih hZne hZsub hPZne
      have hbX : b ∈ X := hsub (by simp)
      have ha_ne0 : a ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := hPne
        intro h0
        have := haPos i₀ (hPZ_sub hi₀)
        rw [h0] at this
        exact lt_irrefl _ this
      let S : Finset (ι × ι) := Finset.univ.filter fun p ↦
        p.1 ∈ posSupport ((insert b Z : Finset (ι → ℝ)) : Set (ι → ℝ)) ∧
        p.2 ∈ posSupport ((insert b Z : Finset (ι → ℝ)) : Set (ι → ℝ)) ∧
        p ∈ distinguishes ((insert b Z : Finset (ι → ℝ)) : Set (ι → ℝ))
      have hbad_sub : ∀ p ∈ S,
          ∃ d₀ : ℕ, ∀ d : ℕ, 1 ≤ d → a p.1 ^ d * b p.1 = a p.2 ^ d * b p.2 → d = d₀ := by
        intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨hp1, hp2, hdist⟩
        have ha1 : 0 < a p.1 := haPos p.1 (hPZ_sub hp1)
        have ha2 : 0 < a p.2 := haPos p.2 (hPZ_sub hp2)
        have hb1 : 0 < b p.1 := lt_of_le_of_ne (hX.1 b hbX p.1) (hp1 b (by simp)).symm
        have hb2 : 0 < b p.2 := lt_of_le_of_ne (hX.1 b hbX p.2) (hp2 b (by simp)).symm
        by_cases hbad : ∃ d : ℕ, 1 ≤ d ∧ a p.1 ^ d * b p.1 = a p.2 ^ d * b p.2
        · obtain ⟨d₀, hd₀1, hd₀eq⟩ := hbad
          refine ⟨d₀, fun d hd1 hdeq ↦ ?_⟩
          have ha_ne : a p.1 ≠ a p.2 := by
            rcases hdist with ⟨x, hx, hne⟩
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
            rcases hx with rfl | hxZ
            · intro haeq
              rw [haeq] at hd₀eq
              have := mul_left_cancel₀ (pow_ne_zero d₀ (ne_of_gt ha2)) hd₀eq
              exact hne this
            · exact haSep p.1 (hPZ_sub hp1) p.2 (hPZ_sub hp2) ⟨x, hxZ, hne⟩
          by_contra hne_d
          have hlt_imp : ∀ d₁ d₂ : ℕ, d₁ < d₂ →
              a p.1 ^ d₁ * b p.1 = a p.2 ^ d₁ * b p.2 →
              a p.1 ^ d₂ * b p.1 = a p.2 ^ d₂ * b p.2 → False := by
            intro d₁ d₂ hlt h1 h2
            have hpow : a p.1 ^ (d₂ - d₁) = a p.2 ^ (d₂ - d₁) := by
              have hsplit : a p.1 ^ d₂ * b p.1 = a p.1 ^ (d₂ - d₁) * (a p.1 ^ d₁ * b p.1) := by
                rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
              have hsplit2 : a p.2 ^ d₂ * b p.2 = a p.2 ^ (d₂ - d₁) * (a p.2 ^ d₁ * b p.2) := by
                rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
              rw [hsplit, hsplit2, h1] at h2
              exact mul_right_cancel₀ (ne_of_gt (mul_pos (pow_pos ha2 d₁) hb2)) h2
            have heq := (pow_left_inj₀ (le_of_lt ha1) (le_of_lt ha2) (Nat.sub_ne_zero_of_lt hlt)).1
              hpow
            exact ha_ne heq
          rcases lt_or_gt_of_ne hne_d with hlt | hgt
          · exact hlt_imp d d₀ hlt hdeq hd₀eq
          · exact hlt_imp d₀ d hgt hd₀eq hdeq
        · refine ⟨0, fun d hd1 hdeq ↦ (hbad ⟨d, hd1, hdeq⟩).elim⟩
      let badSet : Finset ℕ := S.attach.image fun p ↦ (hbad_sub p.1 p.2).choose
      have hcard_lt : badSet.card < (Finset.Icc 1 (S.card + 1)).card := by
        rw [Nat.card_Icc]
        have hle : badSet.card ≤ S.attach.card := Finset.card_image_le
        rw [Finset.card_attach] at hle
        omega
      obtain ⟨d, hd_mem, hd_notbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd_mem).1
      let c : ι → ℝ := fun i ↦ a i ^ d * b i
      have hcPos : ∀ i ∈ posSupport ((insert b Z : Finset (ι → ℝ)) : Set (ι → ℝ)), 0 < c i := by
        intro i hi
        have hai : 0 < a i := haPos i (hPZ_sub hi)
        have hbi : 0 < b i := lt_of_le_of_ne (hX.1 b hbX i) (hi b (by simp)).symm
        exact mul_pos (pow_pos hai d) hbi
      have hc_ne0 : c ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := hPne
        intro h0
        have := hcPos i₀ hi₀
        rw [h0] at this
        exact lt_irrefl _ this
      have hcX : c ∈ X := hX.2 _ (hadamard_pow_mem hX haX ha_ne0 d hd1) _ hbX hc_ne0
      refine ⟨c, hcX, fun i hi ↦ ?_, hcPos, fun i hi j hj hdist ↦ ?_⟩
      · by_cases hiZ : i ∈ posSupport (Z : Set (ι → ℝ))
        · have hbi : b i = 0 := by
            by_contra hbnz
            apply hi
            intro x hx
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
            rcases hx with rfl | hxZ
            · exact hbnz
            · exact hiZ x hxZ
          simp [c, hbi]
        · have hai : a i = 0 := haZero i hiZ
          simp [c, hai, zero_pow (Nat.ne_of_gt hd1)]
      · intro heq
        have hpS : (i, j) ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hi, hj, hdist⟩
        have hdeq : d = (hbad_sub (i, j) hpS).choose :=
          (hbad_sub (i, j) hpS).choose_spec d hd1 heq
        apply hd_notbad
        rw [hdeq]
        exact Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨(i, j), hpS⟩)

/-- Repaired Claim 4(1) (`cl:independent`, `main.tex:781-789`): for any nonempty Hadamard-closed
family `X` of nonnegative vectors with nonempty always-positive support `P_X`, there exists `a ∈ X`
vanishing outside `P_X` and separating every pair in `D_X ∩ (P_X × P_X)`. -/
theorem hadamard_exists_separating {ι : Type*} [Finite ι]
    {X : Set (ι → ℝ)} (hX : IsHadamardClosed X)
    (hXne : X.Nonempty) (hPne : (posSupport X).Nonempty) :
    ∃ a ∈ X,
      (∀ i ∉ posSupport X, a i = 0) ∧
      (∀ i ∈ posSupport X, 0 < a i) ∧
      (∀ i ∈ posSupport X, ∀ j ∈ posSupport X, (i, j) ∈ distinguishes X → a i ≠ a j) := by
  classical
  cases nonempty_fintype ι
  have hzero_wit : ∀ i : {i : ι // i ∉ posSupport X}, ∃ a ∈ X, a i.1 = 0 := by
    rintro ⟨i, hi⟩
    rw [mem_posSupport_iff] at hi
    push Not at hi
    exact hi
  have hdist_wit : ∀ p : {p : ι × ι // p ∈ distinguishes X}, ∃ a ∈ X, a p.1.1 ≠ a p.1.2 :=
    fun ⟨_, hp⟩ ↦ hp
  let Y₀ : Finset (ι → ℝ) := {hXne.some}
  let Y₁ : Finset (ι → ℝ) := Finset.univ.image fun i : {i : ι // i ∉ posSupport X} ↦
    (hzero_wit i).choose
  let Y₂ : Finset (ι → ℝ) := Finset.univ.image fun p : {p : ι × ι // p ∈ distinguishes X} ↦
    (hdist_wit p).choose
  let Y : Finset (ι → ℝ) := Y₀ ∪ (Y₁ ∪ Y₂)
  have hYne : Y.Nonempty := ⟨hXne.some, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩
  have hYsub : (↑Y : Set (ι → ℝ)) ⊆ X := by
    intro a ha
    simp only [Finset.mem_coe, Y, Y₀, Y₁, Y₂, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with rfl | ⟨i, rfl⟩ | ⟨p, rfl⟩
    · exact hXne.some_mem
    · exact (hzero_wit i).choose_spec.1
    · exact (hdist_wit p).choose_spec.1
  have hPY : posSupport (Y : Set (ι → ℝ)) = posSupport X := by
    ext i
    constructor
    · intro hi
      by_contra hnot
      have hmem : (hzero_wit ⟨i, hnot⟩).choose ∈ (Y : Set (ι → ℝ)) := by
        simp only [Finset.mem_coe, Y, Y₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and]
        exact Or.inr (Or.inl ⟨⟨i, hnot⟩, rfl⟩)
      exact hi _ hmem (hzero_wit ⟨i, hnot⟩).choose_spec.2
    · intro hi a ha
      exact hi a (hYsub ha)
  have hDY : distinguishes (Y : Set (ι → ℝ)) = distinguishes X := by
    ext p
    constructor
    · rintro ⟨a, ha, hne⟩; exact ⟨a, hYsub ha, hne⟩
    · intro hp
      refine ⟨(hdist_wit ⟨p, hp⟩).choose, ?_, (hdist_wit ⟨p, hp⟩).choose_spec.2⟩
      simp only [Finset.mem_coe, Y, Y₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact Or.inr (Or.inr ⟨⟨p, hp⟩, rfl⟩)
  obtain ⟨a, haX, haZ, haP, haD⟩ :=
    hadamard_exists_separating_finset hX Y hYne hYsub (hPY.symm ▸ hPne)
  rw [hPY] at haZ haP haD
  rw [hDY] at haD
  exact ⟨a, haX, haZ, haP, haD⟩

/-! ### Claim 4(2) (`cl:independent`, item 2): `n` linearly independent vectors -/

private lemma hadamard_exists_linearIndependent_aux :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {X : Set (ι → ℝ)}, IsHadamardClosed X →
        (∀ i : ι, ∃ a ∈ X, a i ≠ 0) →
        (∀ i j : ι, i ≠ j → (i, j) ∈ distinguishes X) →
        ∃ f : ι → (ι → ℝ), (∀ k, f k ∈ X) ∧ LinearIndependent ℝ f := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    intro ι _ hcard X hX hfull hsep
    by_cases hn : n = 0
    · subst hn
      have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
      refine ⟨fun k ↦ isEmptyElim k, fun k ↦ isEmptyElim k, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro _ _ k
      exact isEmptyElim k
    · let X' : Set (ι → ℝ) := {a ∈ X | a ≠ 0}
      have hX' : IsHadamardClosed X' := by
        refine ⟨fun a ha ↦ hX.1 a ha.1, fun a ha b hb hne ↦ ⟨hX.2 a ha.1 b hb.1 hne, hne⟩⟩
      have hfull' : ∀ i : ι, ∃ a ∈ X', a i ≠ 0 := by
        intro i
        obtain ⟨a, haX, hai⟩ := hfull i
        exact ⟨a, ⟨haX, fun h0 ↦ hai (by simp [h0])⟩, hai⟩
      have hsep' : ∀ i j : ι, i ≠ j → (i, j) ∈ distinguishes X' := by
        intro i j hij
        obtain ⟨a, haX, hne⟩ := hsep i j hij
        have ha0 : a ≠ 0 := fun h0 ↦ hne (by simp [h0])
        exact ⟨a, ⟨haX, ha0⟩, hne⟩
      have hne_ι : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
      have hX'ne : X'.Nonempty := by
        obtain ⟨i₀⟩ := hne_ι
        obtain ⟨a, ha, _⟩ := hfull' i₀
        exact ⟨a, ha⟩
      by_cases hPall : posSupport X' = Set.univ
      · have hPne : (posSupport X').Nonempty := by
          obtain ⟨i₀⟩ := hne_ι
          exact ⟨i₀, hPall.symm ▸ Set.mem_univ i₀⟩
        obtain ⟨a, haX', _, haPos, haSep⟩ := hadamard_exists_separating hX' hX'ne hPne
        have hpos_all : ∀ i, 0 < a i := fun i ↦ haPos i (hPall.symm ▸ Set.mem_univ i)
        have hinj : Function.Injective a := by
          intro i j hij
          by_contra hne
          exact haSep i (hPall.symm ▸ Set.mem_univ i) j (hPall.symm ▸ Set.mem_univ j)
            (hsep' i j hne) hij
        let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
        refine ⟨fun k i ↦ a i ^ ((e k).val + 1),
          fun k ↦ (hadamard_pow_mem hX' haX' haX'.2 ((e k).val + 1) (Nat.succ_pos _)).1,
          vandermonde_pow_linearIndependent a hpos_all hinj⟩
      · have hex_proper : ∃ y ∈ X', (Finset.univ.filter fun i : ι ↦ y i ≠ 0) ≠ Finset.univ := by
          by_contra hall
          push Not at hall
          apply hPall
          ext i
          simp only [Set.mem_univ, iff_true, mem_posSupport_iff]
          intro a ha
          have hfi := hall a ha
          have hmem : i ∈ Finset.univ.filter (fun j : ι ↦ a j ≠ 0) := by rw [hfi]; simp
          exact (Finset.mem_filter.1 hmem).2
        let supp : (ι → ℝ) → Finset ι := fun y ↦ Finset.univ.filter fun i : ι ↦ y i ≠ 0
        have hsupp_nonempty : ∀ y ∈ X', (supp y).Nonempty := by
          intro y hy
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hy.2
          ext i
          by_contra hnz
          have hmem : i ∈ supp y := Finset.mem_filter.2 ⟨Finset.mem_univ i, hnz⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty _ hmem
        have hex_card : ∃ k : ℕ, ∃ y ∈ X', (supp y).card = k := by
          obtain ⟨y, hy, _⟩ := hex_proper
          exact ⟨(supp y).card, y, hy, rfl⟩
        let m := Nat.find hex_card
        obtain ⟨y, hyX', hym⟩ := Nat.find_spec hex_card
        have hm_min : ∀ w ∈ X', m ≤ (supp w).card := fun w hw ↦ Nat.find_min' hex_card ⟨w, hw, rfl⟩
        let I : Finset ι := supp y
        have hIne : I.Nonempty := hsupp_nonempty y hyX'
        have hI_lt : I.card < Fintype.card ι := by
          obtain ⟨y₀, hy₀X', hy₀ne⟩ := hex_proper
          have hlt0 : (supp y₀).card < Fintype.card ι := by
            rw [← Finset.card_univ]
            exact Finset.card_lt_card (Finset.ssubset_univ_iff.2 hy₀ne)
          exact lt_of_le_of_lt (hym.symm ▸ hm_min y₀ hy₀X') hlt0
        let Y : Set (ι → ℝ) := {a ∈ X' | ∀ i ∈ I, a i ≠ 0}
        have hY : IsHadamardClosed Y := by
          refine ⟨fun a ha ↦ hX'.1 a ha.1, fun a ha b hb hne ↦ ?_⟩
          refine ⟨hX'.2 a ha.1 b hb.1 hne, fun i hi ↦ mul_ne_zero (ha.2 i hi) (hb.2 i hi)⟩
        have hyY : y ∈ Y := ⟨hyX', fun i hi ↦ (Finset.mem_filter.1 hi).2⟩
        have hPY : posSupport Y = (I : Set ι) := by
          ext i
          constructor
          · intro hi
            exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi y hyY⟩)
          · intro hi a ha
            exact ha.2 i (Finset.mem_coe.1 hi)
        have hYsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (i, j) ∈ distinguishes Y := by
          intro i hi j hj hij
          obtain ⟨b, hbX', hbij⟩ := hsep' i j hij
          have hne_or : b i ≠ 0 ∨ b j ≠ 0 := by
            by_contra hboth
            push Not at hboth
            exact hbij (hboth.1.trans hboth.2.symm)
          have hyb_ne : (fun k ↦ y k * b k) ≠ 0 := by
            intro h0
            rcases hne_or with hbi | hbj
            · exact mul_ne_zero (Finset.mem_filter.1 hi).2 hbi (congrFun h0 i)
            · exact mul_ne_zero (Finset.mem_filter.1 hj).2 hbj (congrFun h0 j)
          have hybX' : (fun k ↦ y k * b k) ∈ X' := hX'.2 y hyX' b hbX' hyb_ne
          have hsub_supp : supp (fun k ↦ y k * b k) ⊆ I := by
            intro k hk
            have hnz := (Finset.mem_filter.1 hk).2
            exact Finset.mem_filter.2 ⟨Finset.mem_univ k, left_ne_zero_of_mul hnz⟩
          have heq_supp : supp (fun k ↦ y k * b k) = I := by
            apply Finset.eq_of_subset_of_card_le hsub_supp
            rw [hym]
            exact hm_min _ hybX'
          have hbY : b ∈ Y := by
            refine ⟨hbX', fun k hk ↦ ?_⟩
            rw [← heq_supp] at hk
            exact right_ne_zero_of_mul (Finset.mem_filter.1 hk).2
          exact ⟨b, hbY, hbij⟩
        have hPYne : (posSupport Y).Nonempty := by
          obtain ⟨i₀, hi₀⟩ := hIne
          exact ⟨i₀, hPY.symm ▸ Finset.mem_coe.2 hi₀⟩
        obtain ⟨z, hzY, hzZero, hzPos, hzSep⟩ := hadamard_exists_separating hY ⟨y, hyY⟩ hPYne
        have hzX : z ∈ X := hzY.1.1
        have hz_posI : ∀ i : {i : ι // i ∈ I}, 0 < z i.1 :=
          fun i ↦ hzPos i.1 (hPY.symm ▸ Finset.mem_coe.2 i.2)
        have hz_injI : Function.Injective (fun i : {i : ι // i ∈ I} ↦ z i.1) := by
          intro i₁ i₂ heq
          by_contra hne
          have hval_ne : i₁.1 ≠ i₂.1 := fun h ↦ hne (Subtype.ext h)
          exact hzSep i₁.1 (hPY.symm ▸ Finset.mem_coe.2 i₁.2) i₂.1
            (hPY.symm ▸ Finset.mem_coe.2 i₂.2) (hYsep i₁.1 i₁.2 i₂.1 i₂.2 hval_ne) heq
        let eI : {i : ι // i ∈ I} ≃ Fin (Fintype.card {i : ι // i ∈ I}) := Fintype.equivFin _
        let fI : {i : ι // i ∈ I} → (ι → ℝ) := fun k i ↦ z i ^ ((eI k).val + 1)
        have hfI_mem : ∀ k, fI k ∈ X :=
          fun k ↦ (hadamard_pow_mem hX' hzY.1 hzY.1.2 ((eI k).val + 1) (Nat.succ_pos _)).1
        have hfI_zero : ∀ k, ∀ i ∉ I, fI k i = 0 := by
          intro k i hi
          have hzi : z i = 0 := hzZero i (by rw [hPY]; exact hi)
          simp [fI, hzi, zero_pow (Nat.succ_ne_zero _)]
        have hfI_indep : LinearIndependent ℝ (fun k : {i : ι // i ∈ I} ↦
            fun i : {i : ι // i ∈ I} ↦ fI k i.1) :=
          vandermonde_pow_linearIndependent (fun i : {i : ι // i ∈ I} ↦ z i.1) hz_posI hz_injI
        let ι' := {i : ι // i ∉ I}
        let res : (ι → ℝ) → (ι' → ℝ) := fun a k ↦ a k.1
        let X_rest : Set (ι' → ℝ) := res '' X
        have hX_rest : IsHadamardClosed X_rest := by
          refine ⟨?_, ?_⟩
          · rintro _ ⟨a, haX, rfl⟩ k; exact hX.1 a haX k.1
          · rintro _ ⟨a, haX, rfl⟩ _ ⟨b, hbX, rfl⟩ hne
            have hab_ne : (fun i ↦ a i * b i) ≠ 0 := by
              intro h0
              apply hne
              ext k
              exact congrFun h0 k.1
            exact ⟨fun i ↦ a i * b i, hX.2 a haX b hbX hab_ne, rfl⟩
        have hfull_rest : ∀ k : ι', ∃ v ∈ X_rest, v k ≠ 0 := by
          intro k
          obtain ⟨a, haX, hak⟩ := hfull k.1
          exact ⟨res a, ⟨a, haX, rfl⟩, hak⟩
        have hsep_rest : ∀ k₁ k₂ : ι', k₁ ≠ k₂ → (k₁, k₂) ∈ distinguishes X_rest := by
          intro k₁ k₂ hne
          obtain ⟨a, haX, ha12⟩ := hsep k₁.1 k₂.1 (fun h ↦ hne (Subtype.ext h))
          exact ⟨res a, ⟨a, haX, rfl⟩, ha12⟩
        have hcard_rest_lt : Fintype.card ι' < n := by
          rw [← hcard]
          have hcompl : Fintype.card ι' = Fintype.card ι - Fintype.card {i : ι // i ∈ I} :=
            Fintype.card_subtype_compl (fun i : ι ↦ i ∈ I)
          have hposI : 0 < Fintype.card {i : ι // i ∈ I} := by
            rw [Fintype.card_subtype]
            simpa only [Finset.filter_mem_eq_inter, Finset.univ_inter] using hIne.card_pos
          have hleI : Fintype.card {i : ι // i ∈ I} ≤ Fintype.card ι := Fintype.card_subtype_le _
          omega
        obtain ⟨g, hg_mem, hg_indep⟩ :=
          ih (Fintype.card ι') hcard_rest_lt rfl hX_rest hfull_rest hsep_rest
        have hglift : ∀ k : ι', ∃ a ∈ X, res a = g k := fun k ↦ hg_mem k
        let f : ι → (ι → ℝ) := fun k ↦
          if hk : k ∈ I then fI ⟨k, hk⟩ else (hglift ⟨k, hk⟩).choose
        refine ⟨f, fun k ↦ ?_, ?_⟩
        · by_cases hk : k ∈ I
          · simp only [f, hk, ↓reduceDIte]; exact hfI_mem ⟨k, hk⟩
          · simp only [f, hk, ↓reduceDIte]; exact (hglift ⟨k, hk⟩).choose_spec.1
        · rw [Fintype.linearIndependent_iff]
          intro c hc
          have hc_rest : ∀ k : ι', c k.1 = 0 := by
            have hlin := (Fintype.linearIndependent_iff.1 hg_indep) (fun k : ι' ↦ c k.1)
            apply hlin
            ext j
            have hcj := congrFun hc j.1
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcj ⊢
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : ι ↦ k ∈ I)] at hcj
            have hI0 : ∑ k ∈ Finset.univ.filter (fun k : ι ↦ k ∈ I), c k * f k j.1 = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              have hkI : k ∈ I := (Finset.mem_filter.1 hk).2
              simp only [f, hkI, ↓reduceDIte, hfI_zero ⟨k, hkI⟩ j.1 j.2, mul_zero]
            rw [hI0, zero_add] at hcj
            have hrest_eq : ∑ k : ι', c k.1 * g k j =
                ∑ k ∈ Finset.univ.filter (fun k : ι ↦ k ∉ I), c k * f k j.1 := by
              rw [Finset.sum_subtype (Finset.univ.filter fun k : ι ↦ k ∉ I)
                (fun k ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k)))
                (fun k ↦ c k * f k j.1)]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hgk : f k.1 j.1 = g k j := by
                simp only [f, k.2, ↓reduceDIte]
                exact congrFun (hglift k).choose_spec.2 j
              rw [hgk]
            rw [hrest_eq]
            exact hcj
          have hc_I : ∀ k : {i : ι // i ∈ I}, c k.1 = 0 := by
            have hlin := (Fintype.linearIndependent_iff.1 hfI_indep)
              (fun k : {i : ι // i ∈ I} ↦ c k.1)
            apply hlin
            ext j
            have hcj := congrFun hc j.1
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcj ⊢
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : ι ↦ k ∈ I)] at hcj
            have hnotI0 : ∑ k ∈ Finset.univ.filter (fun k : ι ↦ k ∉ I), c k * f k j.1 = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              have hknI : k ∉ I := (Finset.mem_filter.1 hk).2
              rw [hc_rest ⟨k, hknI⟩, zero_mul]
            rw [hnotI0, add_zero] at hcj
            have hI_eq : ∑ k : {i : ι // i ∈ I}, c k.1 * fI k j.1 =
                ∑ k ∈ Finset.univ.filter (fun k : ι ↦ k ∈ I), c k * f k j.1 := by
              rw [Finset.sum_subtype (Finset.univ.filter fun k : ι ↦ k ∈ I)
                (fun k ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k)))
                (fun k ↦ c k * f k j.1)]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [f, k.2, ↓reduceDIte]
            rw [hI_eq]
            exact hcj
          intro k
          by_cases hk : k ∈ I
          · exact hc_I ⟨k, hk⟩
          · exact hc_rest ⟨k, hk⟩

/-- Repaired Claim 4(2) (`cl:independent`, `main.tex:790`): if `X` is Hadamard-closed, every
coordinate is nonzero for some vector in `X`, and `D_X` contains all irreflexive pairs, then `X`
contains `|ι|` linearly independent vectors. -/
theorem hadamard_exists_linearIndependent {ι : Type*} [Finite ι]
    {X : Set (ι → ℝ)} (hX : IsHadamardClosed X)
    (hfull : ∀ i : ι, ∃ a ∈ X, a i ≠ 0)
    (hsep : ∀ i j : ι, i ≠ j → (i, j) ∈ distinguishes X) :
    ∃ f : ι → (ι → ℝ), (∀ k, f k ∈ X) ∧ LinearIndependent ℝ f := by
  cases nonempty_fintype ι
  exact hadamard_exists_linearIndependent_aux (Fintype.card ι) rfl hX hfull hsep

/-- Linear-uniqueness corollary of Claim 4(2): if two vectors `p, q : ι → ℝ` have identical dot
products against every vector in a separating, full-support, Hadamard-closed family `X`, then
`p = q`. -/
theorem hadamard_eq_of_dotProduct_eq {ι : Type*} [Fintype ι]
    {X : Set (ι → ℝ)} (hX : IsHadamardClosed X)
    (hfull : ∀ i : ι, ∃ a ∈ X, a i ≠ 0)
    (hsep : ∀ i j : ι, i ≠ j → (i, j) ∈ distinguishes X)
    {p q : ι → ℝ} (hdot : ∀ a ∈ X, ∑ i : ι, a i * p i = ∑ i : ι, a i * q i) :
    p = q := by
  classical
  obtain ⟨f, hfX, hfindep⟩ := hadamard_exists_linearIndependent hX hfull hsep
  let M : Matrix ι ι ℝ := Matrix.of fun k i ↦ f k i
  let T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.mulVecLin Mᵀ
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hlin : ∑ k : ι, c k • f k = 0 := by
      ext i
      have hi := congrFun hc i
      simp only [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, M,
        Matrix.of_apply, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa only [mul_comm] using hi
    exact funext ((Fintype.linearIndependent_iff.1 hfindep) c hlin)
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.1 hinj
  ext j
  obtain ⟨c, hc⟩ := hsurj (Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ))
  have hci : ∀ i : ι, ∑ k : ι, f k i * c k = Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) i := fun i ↦ by
    have := congrFun hc i
    simpa only [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, M,
      Matrix.of_apply] using this
  have heval : ∀ r : ι → ℝ, r j = ∑ k : ι, c k * ∑ i : ι, f k i * r i := by
    intro r
    calc r j
        = ∑ i : ι, Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) i * r i := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hi; simp [Pi.single_eq_of_ne hi]
            · intro h; exact (h (Finset.mem_univ _)).elim
      _ = ∑ i : ι, (∑ k : ι, f k i * c k) * r i := by simp_rw [hci]
      _ = ∑ i : ι, ∑ k : ι, c k * (f k i * r i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : ι, ∑ i : ι, c k * (f k i * r i) := Finset.sum_comm
      _ = ∑ k : ι, c k * ∑ i : ι, f k i * r i := by simp_rw [← Finset.mul_sum]
  rw [heval p, heval q]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hdot (f k) (hfX k)]

/-! ### Counterexamples to literal Claim 4(1) and Claim 4(2) (`main.tex:781-792`) -/

/-- Counterexample to the literal statement of Claim 4(1) (`main.tex:788-789`): without
`P_X.Nonempty`, the Hadamard-closed family `X = {![1, 0], ![0, 1]}` has `P_X = ∅`, so the literal
conclusion requires `0 ∈ X`, which fails. -/
theorem claim4_part1_literal_counterexample :
    ∃ X : Set (Fin 2 → ℝ),
      IsHadamardClosed X ∧
      ¬∃ a ∈ X,
        (∀ i ∉ posSupport X, a i = 0) ∧
        (∀ i ∈ posSupport X, ∀ j ∈ posSupport X, (i, j) ∈ distinguishes X → a i ≠ a j) := by
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let e₁ : Fin 2 → ℝ := ![0, 1]
  refine ⟨{e₀, e₁}, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro a (rfl | rfl) i <;> fin_cases i <;> norm_num [e₀, e₁]
    · rintro a (rfl | rfl) b (rfl | rfl) hne
      · left; ext i; fin_cases i <;> norm_num [e₀]
      · exfalso; apply hne; ext i; fin_cases i <;> norm_num [e₀, e₁]
      · exfalso; apply hne; ext i; fin_cases i <;> norm_num [e₀, e₁]
      · right; ext i; fin_cases i <;> norm_num [e₁]
  · rintro ⟨a, ha, hzero, _⟩
    have hP0 : (0 : Fin 2) ∉ posSupport ({e₀, e₁} : Set (Fin 2 → ℝ)) := by
      intro h; exact h e₁ (by simp) (by norm_num [e₁])
    have hP1 : (1 : Fin 2) ∉ posSupport ({e₀, e₁} : Set (Fin 2 → ℝ)) := by
      intro h; exact h e₀ (by simp) (by norm_num [e₀])
    rcases ha with rfl | rfl
    · have := hzero 0 hP0; norm_num [e₀] at this
    · have := hzero 1 hP1; norm_num [e₁] at this

/-- Counterexample to the literal statement of Claim 4(2) (`main.tex:790`): without assuming every
coordinate is nonzero on some vector in `X`, the singleton family `X = {![1, 0]}` is
Hadamard-closed and separates all irreflexive pairs in `Fin 2 × Fin 2`, yet contains no `2`
linearly independent vectors. -/
theorem claim4_part2_literal_counterexample :
    ∃ X : Set (Fin 2 → ℝ),
      IsHadamardClosed X ∧
      (∀ i j : Fin 2, i ≠ j → (i, j) ∈ distinguishes X) ∧
      ¬∃ f : Fin 2 → (Fin 2 → ℝ), (∀ k, f k ∈ X) ∧ LinearIndependent ℝ f := by
  let e₀ : Fin 2 → ℝ := ![1, 0]
  refine ⟨{e₀}, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro a rfl i; fin_cases i <;> norm_num [e₀]
    · rintro a rfl b rfl _
      change (fun i ↦ e₀ i * e₀ i) = e₀
      ext i; fin_cases i <;> norm_num [e₀]
  · intro i j hij
    refine ⟨e₀, Set.mem_singleton _, ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [e₀]
  · rintro ⟨f, hf, hlin⟩
    have hf0 : f 0 = e₀ := hf 0
    have hf1 : f 1 = e₀ := hf 1
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have := hlin.injective (hf0.trans hf1.symm)
    exact h01 this

end Papers.arxiv_2107_02956

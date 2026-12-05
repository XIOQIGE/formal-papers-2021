module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jaklitsch, Thomas C. Martinez,
   Steven J. Miller, Sagnik Mukherjee, "Connections of Class Numbers to the Group Structure of
   Generalized Pythagorean Triples", arXiv:2112.03663, https://arxiv.org/abs/2112.03663.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticForm.GaussComposition
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2112_03663.SolutionsAndGroup
public import TauCeti.NumberTheory.FundamentalDiscriminant
public import TauCeti.NumberTheory.NumberField.Global.Orders.Maximal
public import TauCeti.NumberTheory.QuadraticOrder.Embedding

import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.Tactic.LinearCombination

/-!
# Class Group Isomorphism and Existence of Normalized Solutions

This module establishes the isomorphism between the ideal class group of $\mathbb{Q}[\sqrt{-D}]$
and the form class group $C(-4D)$ for squarefree $D \ge 1$ with $-D \equiv 2, 3 \pmod 4$,
characterizes elementary $2$-groups, and proves Lemma 3.3 (`lem:solexistence`):

1. **Elementary $2$-groups (`IsElemTwoGroup`)**: equivalence between `∀ g : G, g ^ 2 = 1` and
   `∃ n : ℕ, Nonempty (G ≃* (Fin n → Multiplicative (ZMod 2)))` for finite abelian groups,
   automatic elementary-$2$ property when `Nat.card G ≤ 2`, and ambiguous reduced form
   criterion for `PosDefProperClass n`.
2. **Class group bridge (`classGroupMulEquivPosDefProperClass`)**: multiplicative group
   isomorphism `ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0)) ≃* PosDefProperClass (4 * D)`
   for squarefree $D > 0$ with $-D \equiv 2, 3 \pmod 4$.
3. **Existence criterion (`exists_isNormalizedSolution_iff_posDefProperClass`,
   `exists_isNormalizedSolution_iff_classGroup`)**: for odd $c > 1$, a normalized solution
   $(a, b, c)$ to $x^2 + D y^2 = z^2$ exists if and only if $\leg{-D}{p} = 1$ for every prime
   $p \mid c$, proved via Hensel lifting, the Chinese Remainder Theorem, Dirichlet composition of
   $\langle c, 2s, (s^2 + D)/c \rangle$, and quadratic residues modulo $p$.

## Main declarations

- `Papers.arxiv_2112_03663.IsElemTwoGroup`,
  `Papers.arxiv_2112_03663.isElemTwoGroup_iff_exists_mulEquiv_fin`,
  `Papers.arxiv_2112_03663.isElemTwoGroup_of_natCard_le_two`,
  `Papers.arxiv_2112_03663.isElemTwoGroup_posDefProperClass_iff_ambiguous`
- `Papers.arxiv_2112_03663.classGroupMulEquivPosDefProperClass`,
  `Papers.arxiv_2112_03663.isElemTwoGroup_classGroup_iff_posDefProperClass`
- `Papers.arxiv_2112_03663.exists_isNormalizedSolution_of_forall_legendreSym`,
  `Papers.arxiv_2112_03663.legendreSym_eq_one_of_isNormalizedSolution`,
  `Papers.arxiv_2112_03663.exists_isNormalizedSolution_iff_posDefProperClass`,
  `Papers.arxiv_2112_03663.exists_isNormalizedSolution_iff_classGroup`

## Source correspondence

- `generalizedpellstructure10.tex`:
  - Section 1 & Section 3.1: `classGroupMulEquivPosDefProperClass`, `IsElemTwoGroup`
  - `\label{lem:solexistence}`: `exists_isNormalizedSolution_iff_posDefProperClass`,
    `exists_isNormalizedSolution_iff_classGroup`

## Formalization Notes

- In `\label{lem:solexistence}` (line 442), the source requires `c` to be an odd positive
  integer; at `c = 1` (`k = 0`), the prime-factor condition holds vacuously while `0` positive
  normalized solutions exist. Accordingly, our bidirectional theorem assumes `1 < c` (and records
  the `c = 1` boundary case explicitly in `CountingAndExamples.lean`).
-/

@[expose] public section

open scoped MatrixGroups Nat NumberField

namespace Papers.arxiv_2112_03663

private instance instFactNotIsSquareNegNat (D : ℕ) [NeZero D] :
    Fact (¬ IsSquare (((-D : ℤ) : ℚ))) :=
  ⟨by
    rintro ⟨r, hr⟩
    have hD : (0 : ℚ) < D := Nat.cast_pos.mpr (NeZero.pos D)
    have hsq : 0 ≤ r * r := mul_self_nonneg r
    simp only [Int.cast_neg, Int.cast_natCast] at hr
    linarith⟩

/-! ### Elementary $2$-Groups and Class Group Isomorphism -/

/-- A group `G` is an elementary `2`-group when every element satisfies `g ^ 2 = 1`. -/
def IsElemTwoGroup (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ^ 2 = 1

/-- Definitional formula for `IsElemTwoGroup`. -/
theorem isElemTwoGroup_def (G : Type*) [Group G] :
    IsElemTwoGroup G = (∀ g : G, g ^ 2 = 1) :=
  rfl

/-- Unfolding characterization of `IsElemTwoGroup`. -/
@[simp]
theorem isElemTwoGroup_iff {G : Type*} [Group G] :
    IsElemTwoGroup G ↔ ∀ g : G, g ^ 2 = 1 :=
  Iff.rfl

/-- `IsElemTwoGroup` is preserved across group isomorphisms. -/
theorem isElemTwoGroup_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsElemTwoGroup G ↔ IsElemTwoGroup H := by
  constructor
  · intro hG y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_pow, hG x, map_one]
  · intro hH x
    apply e.injective
    rw [map_pow, hH (e x), map_one]

/-- A finite abelian group is an elementary `2`-group if and only if it is isomorphic to
`(ℤ / 2ℤ) ^ n` for some `n : ℕ`. -/
theorem isElemTwoGroup_iff_exists_mulEquiv_fin {G : Type*} [CommGroup G] [Finite G] :
    IsElemTwoGroup G ↔ ∃ n : ℕ, Nonempty (G ≃* (Fin n → Multiplicative (ZMod 2))) := by
  constructor
  · intro hsq
    have hmod : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule fun x ↦ by
      rw [← ofMul_toMul x, ← ofMul_pow, hsq, ofMul_one]
    let b := Module.Basis.ofVectorSpace (ZMod 2) (Additive G)
    let r : ℕ := Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive G))
    let eAdd : Additive G ≃+ (Fin r → ZMod 2) :=
      b.equivFun.toAddEquiv.trans
        (AddEquiv.arrowCongr (Fintype.equivFinOfCardEq rfl) (AddEquiv.refl (ZMod 2)))
    exact ⟨r, ⟨(AddEquiv.toMultiplicativeRight eAdd).trans (MulEquiv.piMultiplicative _)⟩⟩
  · rintro ⟨n, ⟨e⟩⟩ g
    apply e.injective
    rw [map_pow, map_one]
    ext i
    simp only [Pi.pow_apply, Pi.one_apply]
    rw [toAdd_pow, two_nsmul, toAdd_one]
    exact CharTwo.add_self_eq_zero _

/-- Any finite commutative group of cardinality at most `2` is an elementary `2`-group. -/
theorem isElemTwoGroup_of_natCard_le_two {G : Type*} [CommGroup G] [Finite G]
    (hcard : Nat.card G ≤ 2) : IsElemTwoGroup G := by
  intro g
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.sub_le_sub_right hcard 1) with h1 | h2
  · have hle1 : Nat.card G ≤ 1 := by omega
    have hsub : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hle1
    exact Subsingleton.elim _ _
  · have hEq2 : Nat.card G = 2 := by omega
    let hft : Fintype G := Fintype.ofFinite G
    have hfc : Fintype.card G = 2 := by rw [← Nat.card_eq_fintype_card, hEq2]
    simpa [hfc] using pow_card_eq_one (x := g)

/-- The form class group `PosDefProperClass n` is an elementary `2`-group if and only if every
primitive reduced form of discriminant `-n` is ambiguous (`b = 0 ∨ b = a ∨ a = c`). -/
theorem isElemTwoGroup_posDefProperClass_iff_ambiguous (n : ℕ) [NeZero n]
    [Fact ((-(n : ℤ)) % 4 = 0 ∨ (-(n : ℤ)) % 4 = 1)] :
    IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass n) ↔
      ∀ f ∈ TauCeti.primitiveReducedForms n, TauCeti.IsAmbiguousBoundary f := by
  constructor
  · intro hsq f hf
    rw [← TauCeti.BinaryQuadraticForm.sq_posDefProperClass_mk_eq_one_iff_isAmbiguousBoundary
      n ⟨f, hf⟩]
    exact hsq _
  · intro hamb q
    obtain ⟨f, rfl⟩ :=
      TauCeti.BinaryQuadraticForm.posDefProperClass_mk_primitiveReducedForms_bijective.2 q
    rw [Quotient.mk''_eq_mk,
      TauCeti.BinaryQuadraticForm.sq_posDefProperClass_mk_eq_one_iff_isAmbiguousBoundary]
    exact hamb f.1 f.2

/-- **Class group to form class group isomorphism**: for squarefree `D > 0` with `-D ≡ 2` or
`3 (mod 4)`, the ideal class group of `ℚ[√(-D)]` is multiplicatively isomorphic to
`PosDefProperClass (4 * D)`. -/
noncomputable def classGroupMulEquivPosDefProperClass (D : ℕ) [NeZero D]
    (hD_sf : Squarefree D) (hD_mod : (-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3) :
    have : NeZero (4 * D) := ⟨by have := NeZero.ne D; omega⟩
    have : Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1) :=
      ⟨Or.inl (by omega)⟩
    ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0)) ≃*
      TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D) := by
  let n : ℕ := 4 * D
  have hn4 : (-(n : ℤ)) % 4 = 0 ∨ (-(n : ℤ)) % 4 = 1 := Or.inl (by omega)
  have hfund : Int.IsFundamentalDiscr (-(n : ℤ)) := by
    have hrew : (-(n : ℤ)) = 4 * (-(D : ℤ)) := by dsimp [n]; ring
    rw [hrew, Int.isFundamentalDiscr_four_mul]
    refine ⟨(Int.squarefree_natCast.mpr hD_sf).neg, ?_⟩
    rcases hD_mod with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hns : ¬ IsSquare (-(n : ℤ)) := by
    rintro ⟨r, hr⟩
    have hD_pos : (0 : ℤ) < D := Nat.cast_pos.mpr (NeZero.pos D)
    have hsq : 0 ≤ r * r := mul_self_nonneg r
    dsimp [n] at hr
    omega
  let hns_fact : Fact (¬ IsSquare (-(n : ℤ))) := ⟨hns⟩
  let hn4_fact : Fact ((-(n : ℤ)) % 4 = 0 ∨ (-(n : ℤ)) % 4 = 1) := ⟨hn4⟩
  let K := QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  let δ : K := ⟨0, 2⟩
  have hδ : δ ^ 2 = ((-(n : ℤ)) : K) := by
    rw [sq]
    dsimp [δ, n]
    ext
    · change (0 : ℚ) * 0 + ((-D : ℤ) : ℚ) * 2 * 2 = (-((4 * D : ℕ) : ℤ) : ℚ)
      push_cast
      ring
    · change (0 : ℚ) * 2 + 2 * 0 + 0 * 2 * 2 = (0 : ℚ)
      ring
  have hmax :
      TauCeti.QuadraticOrder.numberFieldOrderOfSqrt (-(n : ℤ)) hn4 δ hδ hK =
        TauCeti.GlobalNumberFields.maximalNumberFieldOrder K :=
    (TauCeti.QuadraticOrder.numberFieldOrderOfSqrt_eq_maximal_iff (-(n : ℤ)) hn4 δ hδ hK).mpr
      hfund
  let eSub0 :
      (TauCeti.QuadraticOrder.numberFieldOrder (-(n : ℤ)) hn4).toSubalgebra ≃+*
        TauCeti.QuadraticOrder.toSubalgebra (-(n : ℤ)) hn4 :=
    (Subalgebra.equivOfEq _ _
      (TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra (-(n : ℤ)) hn4)).toRingEquiv
  let eSub :
      (TauCeti.QuadraticOrder.numberFieldOrderOfSqrt (-(n : ℤ)) hn4 δ hδ hK).toSubalgebra ≃+*
        (TauCeti.GlobalNumberFields.maximalNumberFieldOrder K).toSubalgebra :=
    (Subalgebra.equivOfEq _ _ (congrArg TauCeti.GlobalNumberFields.NumberFieldOrder.toSubalgebra
      hmax)).toRingEquiv
  let eRing :
      (TauCeti.QuadraticOrder.numberFieldOrder (-(n : ℤ)) hn4).toSubalgebra ≃+* 𝓞 K :=
    ((eSub0.trans
      (TauCeti.QuadraticOrder.equivNumberFieldOrderOfSqrt (-(n : ℤ)) hn4 δ hδ hK).toRingEquiv).trans
      eSub).trans (TauCeti.GlobalNumberFields.maximalOrderRingEquiv K)
  have hpic : TauCeti.BinaryQuadraticForm.PosDefProperClass n ≃*
      TauCeti.GlobalNumberFields.Pic (TauCeti.QuadraticOrder.numberFieldOrder (-(n : ℤ)) hn4) :=
    TauCeti.BinaryQuadraticForm.posDefProperClassMulEquivPic n
  exact (hpic.trans (ClassGroup.mulEquiv eRing)).symm

/-- For squarefree `D > 0` with `-D ≡ 2, 3 (mod 4)`, `ClassGroup (𝓞 ℚ[√(-D)])` is an elementary
`2`-group if and only if `PosDefProperClass (4 * D)` is an elementary `2`-group. -/
theorem isElemTwoGroup_classGroup_iff_posDefProperClass (D : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD_sf : Squarefree D) (hD_mod : (-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3) :
    IsElemTwoGroup (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0))) ↔
      IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)) :=
  isElemTwoGroup_congr (classGroupMulEquivPosDefProperClass D hD_sf hD_mod)

/-! ### Prime-Power Hensel Lift, Chinese Remainder Theorem, and Lemma 3.3 -/

/-- Lifting a Legendre root `legendreSym p (-D) = 1` modulo `p ^ k` for `1 ≤ k`. -/
private theorem exists_sq_add_dvd_prime_pow (D p k : ℕ) [hp_fact : Fact p.Prime]
    (hp_odd : Odd p) (hleg : legendreSym p (-(D : ℤ)) = 1) (hk : 1 ≤ k) :
    ∃ s : ℤ, (p : ℤ) ^ k ∣ (s ^ 2 + (D : ℤ)) := by
  have hp : p.Prime := hp_fact.out
  have hD_nz : (((-(D : ℤ) : ℤ)) : ZMod p) ≠ 0 := by
    intro h0
    rw [(legendreSym.eq_zero_iff p (-(D : ℤ))).mpr h0] at hleg
    norm_num at hleg
  obtain ⟨rZ, hrZ⟩ := (legendreSym.eq_one_iff p hD_nz).mp hleg
  let r₀ : ℤ := rZ.val
  have hr₀_dvd : (p : ℤ) ^ 1 ∣ (Polynomial.X ^ 2 + Polynomial.C (D : ℤ)).eval r₀ := by
    rw [pow_one, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [r₀, ZMod.natCast_zmod_val, ← hrZ, sq, Int.cast_neg, Int.cast_natCast]
    ring
  have hr₀_not_dvd : ¬ (p : ℤ) ∣ r₀ := by
    intro hdvd
    have h0 : (rZ : ZMod p) = 0 := by
      rw [← ZMod.natCast_zmod_val rZ, ← Int.cast_natCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (rZ.val : ℤ) p).mpr hdvd
    rw [h0] at hrZ
    simp only [zero_mul] at hrZ
    exact hD_nz hrZ
  have h2_not_dvd : ¬ (p : ℤ) ∣ 2 := by
    intro h2
    have h2nat : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact (by decide : ¬ Odd 2) hp_odd
    · have : p ≤ 2 := Nat.le_of_dvd (by decide) h2nat
      have := hp.two_le
      omega
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hderiv₀ : ¬ (p : ℤ) ∣ (Polynomial.X ^ 2 + Polynomial.C (D : ℤ)).derivative.eval r₀ := by
    have hder : (Polynomial.X ^ 2 + Polynomial.C (D : ℤ)).derivative = 2 * Polynomial.X := by
      simp
    rw [hder, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    intro hdvd
    rcases hpZ.dvd_or_dvd hdvd with h2 | hr
    · exact h2_not_dvd h2
    · exact hr₀_not_dvd hr
  suffices h_ind : ∀ m : ℕ, 1 ≤ m →
      ∃ s : ℤ, (p : ℤ) ^ m ∣ (Polynomial.X ^ 2 + Polynomial.C (D : ℤ)).eval s ∧
        (p : ℤ) ∣ (s - r₀) by
    obtain ⟨s, hs, _⟩ := h_ind k hk
    refine ⟨s, ?_⟩
    simpa [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hs
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · exact ⟨r₀, hr₀_dvd, by simp⟩
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      obtain ⟨sm, hsm_eval, hsm_mod⟩ := ih hm1
      have hderiv_sm :
          ¬ (p : ℤ) ∣ (Polynomial.X ^ 2 + Polynomial.C (D : ℤ)).derivative.eval sm := by
        have hder : (Polynomial.X ^ 2 + Polynomial.C (D : ℤ)).derivative = 2 * Polynomial.X := by
          simp
        rw [hder, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
        intro hdvd
        apply hderiv₀
        rw [hder, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
        have hdiff : (p : ℤ) ∣ 2 * sm - 2 * r₀ := by
          have : 2 * sm - 2 * r₀ = 2 * (sm - r₀) := by ring
          rw [this]
          exact dvd_mul_of_dvd_right hsm_mod 2
        exact (dvd_sub_right hdvd).mp hdiff
      obtain ⟨s', hs'_eval, hs'_mod⟩ :=
        hensel_lift_mod_prime_pow (Polynomial.X ^ 2 + Polynomial.C (D : ℤ)) hp hm1 sm hsm_eval
          hderiv_sm
      refine ⟨s', hs'_eval, ?_⟩
      have hp_dvd_pk : (p : ℤ) ∣ (p : ℤ) ^ m := dvd_pow_self (p : ℤ) hm0
      have hdiff : s' - r₀ = (s' - sm) + (sm - r₀) := by ring
      rw [hdiff]
      exact dvd_add (dvd_trans hp_dvd_pk hs'_mod) hsm_mod

/-- Combining modular square roots `m₁ ∣ s₁^2 + D` and `m₂ ∣ s₂^2 + D` for coprime `m₁, m₂`. -/
private theorem exists_sq_add_dvd_mul_of_coprime {D m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    {s₁ s₂ : ℤ} (h₁ : (m₁ : ℤ) ∣ s₁ ^ 2 + (D : ℤ)) (h₂ : (m₂ : ℤ) ∣ s₂ ^ 2 + (D : ℤ)) :
    ∃ s : ℤ, ((m₁ * m₂ : ℕ) : ℤ) ∣ s ^ 2 + (D : ℤ) := by
  have hbez := Int.gcd_eq_gcd_ab (m₁ : ℤ) (m₂ : ℤ)
  have hgcd : Int.gcd (m₁ : ℤ) (m₂ : ℤ) = 1 := by exact_mod_cast hcop
  rw [hgcd, Nat.cast_one] at hbez
  let u : ℤ := Int.gcdA (m₁ : ℤ) (m₂ : ℤ)
  let v : ℤ := Int.gcdB (m₁ : ℤ) (m₂ : ℤ)
  let s : ℤ := s₁ * (v * (m₂ : ℤ)) + s₂ * (u * (m₁ : ℤ))
  refine ⟨s, ?_⟩
  have hs1 : (m₁ : ℤ) ∣ s - s₁ := by
    refine ⟨s₂ * u - s₁ * u, ?_⟩
    dsimp [s, u, v]
    linear_combination -s₁ * hbez
  have hs2 : (m₂ : ℤ) ∣ s - s₂ := by
    refine ⟨s₁ * v - s₂ * v, ?_⟩
    dsimp [s, u, v]
    linear_combination -s₂ * hbez
  have hdvd1 : (m₁ : ℤ) ∣ s ^ 2 + (D : ℤ) := by
    have hsq : (m₁ : ℤ) ∣ s ^ 2 - s₁ ^ 2 := by
      have : s ^ 2 - s₁ ^ 2 = (s - s₁) * (s + s₁) := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hs1 _
    have hsum : s ^ 2 + (D : ℤ) = (s ^ 2 - s₁ ^ 2) + (s₁ ^ 2 + (D : ℤ)) := by ring
    rw [hsum]
    exact dvd_add hsq h₁
  have hdvd2 : (m₂ : ℤ) ∣ s ^ 2 + (D : ℤ) := by
    have hsq : (m₂ : ℤ) ∣ s ^ 2 - s₂ ^ 2 := by
      have : s ^ 2 - s₂ ^ 2 = (s - s₂) * (s + s₂) := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hs2 _
    have hsum : s ^ 2 + (D : ℤ) = (s ^ 2 - s₂ ^ 2) + (s₂ ^ 2 + (D : ℤ)) := by ring
    rw [hsum]
    exact dvd_add hsq h₂
  have hcopZ : IsCoprime (m₁ : ℤ) (m₂ : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  push_cast
  exact hcopZ.mul_dvd hdvd1 hdvd2

/-- Chinese Remainder Theorem lifting of `-D` modulo any `c > 0` whose prime factors `p` satisfy
`legendreSym p (-D) = 1` and `Odd p`. -/
private theorem exists_sq_add_dvd_of_forall_primeFactors (D c : ℕ) (hc : 0 < c)
    (hodd : ∀ p ∈ c.primeFactors, Odd p)
    (hleg : ∀ p ∈ c.primeFactors, ∀ [Fact p.Prime], legendreSym p (-(D : ℤ)) = 1) :
    ∃ s : ℤ, (c : ℤ) ∣ s ^ 2 + (D : ℤ) := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    rcases eq_or_ne c 1 with rfl | hc1
    · exact ⟨0, by simp⟩
    · have hc_gt : 1 < c := by omega
      let p : ℕ := c.minFac
      have hp : p.Prime := Nat.minFac_prime hc1
      have hp_dvd : p ∣ c := Nat.minFac_dvd c
      have hp_mem : p ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hc.ne'⟩
      let m₁ : ℕ := p ^ c.factorization p
      let m₂ : ℕ := c / p ^ c.factorization p
      have hm_eq : m₁ * m₂ = c := Nat.ordProj_mul_ordCompl_eq_self c p
      have hcop : Nat.Coprime m₁ m₂ := (Nat.coprime_ordCompl hp hc.ne').pow_left _
      have hm₁_gt : 1 < m₁ := by
        have hk : 1 ≤ c.factorization p := (hp.dvd_iff_one_le_factorization hc.ne').mp hp_dvd
        exact one_lt_pow₀ hp.one_lt (by omega)
      have hm₂_pos : 0 < m₂ := Nat.ordCompl_pos p hc.ne'
      have hm₂_lt : m₂ < c := by
        calc
          m₂ = 1 * m₂ := (one_mul m₂).symm
          _ < m₁ * m₂ := Nat.mul_lt_mul_of_pos_right hm₁_gt hm₂_pos
          _ = c := hm_eq
      have h_fact_p : Fact p.Prime := ⟨hp⟩
      obtain ⟨s₁, hs₁⟩ := exists_sq_add_dvd_prime_pow D p (c.factorization p) (hodd p hp_mem)
        (hleg p hp_mem) ((hp.dvd_iff_one_le_factorization hc.ne').mp hp_dvd)
      have hm₂_pf : ∀ q ∈ m₂.primeFactors, q ∈ c.primeFactors := by
        intro q hq
        obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
        exact Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_trans hq_dvd (Nat.ordCompl_dvd c p), hc.ne'⟩
      obtain ⟨s₂, hs₂⟩ := ih m₂ hm₂_lt hm₂_pos (fun q hq ↦ hodd q (hm₂_pf q hq))
        (fun q hq _ ↦ hleg q (hm₂_pf q hq))
      obtain ⟨s, hs⟩ := exists_sq_add_dvd_mul_of_coprime hcop hs₁ hs₂
      exact ⟨s, hm_eq ▸ hs⟩

/-- **Forward direction of Lemma 3.3 (`lem:solexistence`)**: if `D` is squarefree,
`PosDefProperClass (4 * D)` is an elementary `2`-group, `1 < c` is odd, and `legendreSym p (-D) = 1`
for every prime `p ∣ c`, then there exists a normalized solution `(a, b, c)` to
`x ^ 2 + D * y ^ 2 = z ^ 2`. -/
theorem exists_isNormalizedSolution_of_forall_legendreSym (D : ℕ) {c : ℕ}
    [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hc : 1 < c) (hc_odd : Odd c)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    (hleg : ∀ p ∈ c.primeFactors, ∀ [Fact p.Prime], legendreSym p (-(D : ℤ)) = 1) :
    ∃ a b : ℕ, IsNormalizedSolution D a b c := by
  have hc_pos : 0 < c := by omega
  have hodd_pf : ∀ p ∈ c.primeFactors, Odd p := by
    intro p hp
    have hp_dvd : p ∣ c := Nat.dvd_of_mem_primeFactors hp
    exact hc_odd.of_dvd_nat hp_dvd
  obtain ⟨s, hs_dvd⟩ := exists_sq_add_dvd_of_forall_primeFactors D c hc_pos hodd_pf hleg
  have hcop_cD : Nat.gcd c D = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpc : p ∣ c := dvd_trans hpdvd (Nat.gcd_dvd_left c D)
    have hpD : p ∣ D := dvd_trans hpdvd (Nat.gcd_dvd_right c D)
    have hp_mem : p ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpc, hc_pos.ne'⟩
    have h_fact_p : Fact p.Prime := ⟨hp⟩
    have h1 := hleg p hp_mem
    have h0 : (((-(D : ℤ) : ℤ)) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (-(D : ℤ)) p).mpr
        (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hpD))
    rw [(legendreSym.eq_zero_iff p (-(D : ℤ))).mpr h0] at h1
    norm_num at h1
  let n : ℕ := 4 * D
  let hn_nz : NeZero n := ⟨by have := NeZero.ne D; dsimp [n]; omega⟩
  let hn4_fact : Fact ((-(n : ℤ)) % 4 = 0 ∨ (-(n : ℤ)) % 4 = 1) := ⟨Or.inl (by omega)⟩
  let C : ℤ := (s ^ 2 + (D : ℤ)) / (c : ℤ)
  have hC_mul : (c : ℤ) * C = s ^ 2 + (D : ℤ) := Int.mul_ediv_cancel' hs_dvd
  let f : TauCeti.BinaryQuadraticForm ℤ := ⟨c, 2 * s, C⟩
  have hf_disc : f.discrim = -(n : ℤ) := by
    simp only [f, n, TauCeti.BinaryQuadraticForm.discrim_def, discrim]
    push_cast
    linear_combination -4 * hC_mul
  have hf_prim : f.IsPrimitive := by
    rw [TauCeti.BinaryQuadraticForm.isPrimitive_iff]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨hpc, hp2s, hpC⟩ := (f.dvd_content_iff p).mp hpdvd
    simp only [f] at hpc hp2s hpC
    have hpc_nat : p ∣ c := Int.natCast_dvd_natCast.mp hpc
    have hp_odd : Odd p := hc_odd.of_dvd_nat hpc_nat
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Odd 2) hp_odd
    have hps : (p : ℤ) ∣ s := by
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp2s with hp2 | hps
      · exact False.elim (hp_ne2 (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two |>.mp
          (Int.natCast_dvd_natCast.mp hp2)))
      · exact hps
    have hpD : (p : ℤ) ∣ (D : ℤ) := by
      have hDeq : (D : ℤ) = (c : ℤ) * C - s * s := by linear_combination -hC_mul
      rw [hDeq]
      exact dvd_sub (dvd_mul_of_dvd_left hpc C) (dvd_mul_of_dvd_left hps s)
    have hp_gcd : p ∣ Nat.gcd c D := Nat.dvd_gcd hpc_nat (Int.natCast_dvd_natCast.mp hpD)
    rw [hcop_cD] at hp_gcd
    exact hp.not_dvd_one hp_gcd
  have hf_mem : f ∈ TauCeti.BinaryQuadraticForm.posDef n ⊓
      TauCeti.BinaryQuadraticForm.primitiveForms (-(n : ℤ)) :=
    (TauCeti.BinaryQuadraticForm.mem_posDef_inf_primitiveForms n).mpr
      ⟨hf_disc, by dsimp [f]; exact_mod_cast hc_pos, hf_prim⟩
  have hunited : TauCeti.BinaryQuadraticForm.IsDirichletUnited f f := by
    rw [TauCeti.BinaryQuadraticForm.isDirichletUnited_iff]
    refine ⟨by dsimp [f]; exact_mod_cast hc_pos.ne', by dsimp [f]; exact_mod_cast hc_pos.ne',
      rfl, ?_⟩
    dsimp [f]
    have hmid : (2 * s + 2 * s) / 2 = 2 * s := by omega
    rw [Int.gcd_self, hmid]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpc : (p : ℤ) ∣ (c : ℤ) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd) (Int.gcd_dvd_left (c : ℤ) (2 * s))
    have hp2s : (p : ℤ) ∣ 2 * s :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd) (Int.gcd_dvd_right (c : ℤ) (2 * s))
    have hpc_nat : p ∣ c := Int.natCast_dvd_natCast.mp hpc
    have hp_odd : Odd p := hc_odd.of_dvd_nat hpc_nat
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Odd 2) hp_odd
    have hps : (p : ℤ) ∣ s := by
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp2s with hp2 | hps
      · exact False.elim (hp_ne2 (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two |>.mp
          (Int.natCast_dvd_natCast.mp hp2)))
      · exact hps
    have hpD : (p : ℤ) ∣ (D : ℤ) := by
      have hDeq : (D : ℤ) = (c : ℤ) * C - s * s := by linear_combination -hC_mul
      rw [hDeq]
      exact dvd_sub (dvd_mul_of_dvd_left hpc C) (dvd_mul_of_dvd_left hps s)
    have hp_gcd : p ∣ Nat.gcd c D := Nat.dvd_gcd hpc_nat (Int.natCast_dvd_natCast.mp hpD)
    rw [hcop_cD] at hp_gcd
    exact hp.not_dvd_one hp_gcd
  let q : TauCeti.BinaryQuadraticForm.PosDefProperClass n := Quotient.mk _ ⟨f, hf_mem⟩
  have hq2 : q ^ 2 = 1 := hC q
  have hcomp := TauCeti.BinaryQuadraticForm.mul_posDefProperClass_mk_eq_unitedComp n
    ⟨f, hf_mem⟩ ⟨f, hf_mem⟩ hunited
  rw [← sq] at hcomp
  have hone := TauCeti.BinaryQuadraticForm.one_posDefProperClass_eq n
  have heq_quot :
      (Quotient.mk _ ⟨TauCeti.BinaryQuadraticForm.unitedComp f f,
        TauCeti.BinaryQuadraticForm.unitedComp_mem_posDef_inf_primitiveForms n
          (f₁ := ⟨f, hf_mem⟩) (f₂ := ⟨f, hf_mem⟩) hunited⟩ :
          TauCeti.BinaryQuadraticForm.PosDefProperClass n) =
        Quotient.mk _ ⟨TauCeti.BinaryQuadraticForm.principalForm (-(n : ℤ)),
          TauCeti.BinaryQuadraticForm.principalForm_mem_posDef_inf_primitiveForms n hn4_fact.out⟩ :=
    hcomp.symm.trans (hq2.trans hone)
  obtain ⟨γ, hγ⟩ :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact heq_quot))
  have hγ_val : γ • TauCeti.BinaryQuadraticForm.principalForm (-(n : ℤ)) =
      TauCeti.BinaryQuadraticForm.unitedComp f f :=
    congrArg Subtype.val hγ
  have ha_eq : (γ • TauCeti.BinaryQuadraticForm.principalForm (-(n : ℤ))).a =
      (TauCeti.BinaryQuadraticForm.unitedComp f f).a :=
    congrArg TauCeti.BinaryQuadraticForm.a hγ_val
  have hprin : TauCeti.BinaryQuadraticForm.principalForm (-(n : ℤ)) = ⟨1, 0, (D : ℤ)⟩ := by
    ext
    · simp [n]
    · simp only [TauCeti.BinaryQuadraticForm.principalForm_b, n]
      omega
    · simp only [TauCeti.BinaryQuadraticForm.principalForm_c, n]
      omega
  rw [hprin, TauCeti.BinaryQuadraticForm.smul_a, TauCeti.BinaryQuadraticForm.unitedComp_a] at ha_eq
  dsimp only [f] at ha_eq
  have heq_coords : (γ 1 1) ^ 2 + (D : ℤ) * (γ 1 0) ^ 2 = (c : ℤ) ^ 2 := by
    linear_combination ha_eq
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two γ.1]
    exact γ.2
  have hcop_γ : Int.gcd (γ 1 1) (γ 1 0) = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    exact ⟨γ 0 0, -γ 0 1, by linear_combination hdet⟩
  have hγ10_ne : γ 1 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero, add_zero] at heq_coords
    rw [h0, Int.gcd_zero_right] at hcop_γ
    have habs : (γ 1 1) ^ 2 = 1 := by
      have : ((γ 1 1).natAbs : ℤ) = 1 := by exact_mod_cast hcop_γ
      nlinarith [sq_abs (γ 1 1), Int.natCast_natAbs (γ 1 1)]
    have hc1 : (c : ℤ) ^ 2 = 1 := by linarith
    have hc_le : c ≤ 1 := by nlinarith
    omega
  have hγ11_ne : γ 1 1 ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_add] at heq_coords
    rw [h0, Int.gcd_zero_left] at hcop_γ
    have habs : (γ 1 0) ^ 2 = 1 := by
      have : ((γ 1 0).natAbs : ℤ) = 1 := by exact_mod_cast hcop_γ
      nlinarith [sq_abs (γ 1 0), Int.natCast_natAbs (γ 1 0)]
    have hDc : (D : ℤ) = (c : ℤ) ^ 2 := by
      rw [habs, mul_one] at heq_coords
      exact heq_coords
    have hDc_nat : D = c ^ 2 := by exact_mod_cast hDc
    have hc_dvd_D : c ∣ D := ⟨c, by rw [hDc_nat, sq]⟩
    have hc_gcd : c ∣ Nat.gcd c D := Nat.dvd_gcd dvd_rfl hc_dvd_D
    rw [hcop_cD] at hc_gcd
    have : c ≤ 1 := Nat.le_of_dvd zero_lt_one hc_gcd
    omega
  exact ⟨(γ 1 1).natAbs, (γ 1 0).natAbs,
    isNormalizedSolution_natAbs hc_pos hγ11_ne hγ10_ne heq_coords hcop_γ⟩

/-- **Converse direction of Lemma 3.3 (`lem:solexistence`)**: if `D` is squarefree and
`(a, b, c)` is a normalized solution to `x ^ 2 + D * y ^ 2 = z ^ 2`, then `legendreSym p (-D) = 1`
for every prime `p ∣ c`. -/
theorem legendreSym_eq_one_of_isNormalizedSolution {D a b c p : ℕ}
    (hD_sf : Squarefree D) (hsol : IsNormalizedSolution D a b c)
    (hp : p.Prime) (hpc : p ∣ c) :
    @legendreSym p ⟨hp⟩ (-(D : ℤ)) = 1 := by
  let h_fact_p : Fact p.Prime := ⟨hp⟩
  have hcop_cD : Nat.gcd c D = 1 := hsol.coprime_c_D hD_sf
  have hp_not_D : ¬ p ∣ D := by
    intro hpD
    have : p ∣ Nat.gcd c D := Nat.dvd_gcd hpc hpD
    rw [hcop_cD] at this
    exact hp.not_dvd_one this
  have hD_nz : (((-(D : ℤ) : ℤ)) : ZMod p) ≠ 0 := by
    intro h0
    have hpD' : (p : ℤ) ∣ -(D : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-(D : ℤ)) p).mp h0
    exact hp_not_D (Int.natCast_dvd_natCast.mp (dvd_neg.mp hpD'))
  have hpb_not : ¬ p ∣ b := by
    intro hpb
    have hpa2 : p ∣ a ^ 2 := by
      have hsum : a ^ 2 + D * b ^ 2 = c ^ 2 := hsol.2.2.2.1
      have h1 : p ∣ c ^ 2 := dvd_trans hpc (dvd_pow_self c two_ne_zero)
      have h2 : p ∣ D * b ^ 2 := dvd_mul_of_dvd_right (dvd_trans hpb (dvd_pow_self b two_ne_zero)) D
      exact (Nat.dvd_add_iff_left h2).mpr (hsum ▸ h1)
    have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpall : p ∣ Nat.gcd a (Nat.gcd b c) := Nat.dvd_gcd hpa (Nat.dvd_gcd hpb hpc)
    rw [hsol.2.2.2.2] at hpall
    exact hp.not_dvd_one hpall
  have hb_nz : ((b : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    exact hpb_not (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0))
  have hmod_eq :
      ((a : ℤ) : ZMod p) ^ 2 - (((-(D : ℤ) : ℤ)) : ZMod p) * ((b : ℤ) : ZMod p) ^ 2 = 0 := by
    have hZ : ((a ^ 2 + (D : ℤ) * b ^ 2 - (c : ℤ) ^ 2 : ℤ) : ZMod p) = 0 := by
      have heqZ : (a : ℤ) ^ 2 + (D : ℤ) * (b : ℤ) ^ 2 - (c : ℤ) ^ 2 = 0 := by
        have : a ^ 2 + D * b ^ 2 = c ^ 2 := hsol.2.2.2.1
        zify at this
        linarith
      rw [heqZ, Int.cast_zero]
    have hc0 : ((c : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr (Int.natCast_dvd_natCast.mpr hpc)
    rw [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_pow,
      hc0] at hZ
    rw [Int.cast_neg]
    linear_combination hZ
  exact legendreSym.eq_one_of_sq_sub_mul_sq_eq_zero hD_nz hb_nz hmod_eq

/-- **Lemma 3.3 (`lem:solexistence`, form class group version)**: suppose `D` is squarefree,
`-D ≡ 2` or `3 (mod 4)`, `C(-4D) ≃* (ℤ / 2ℤ) ^ n`, and `c > 1` is odd. Then there exists a
normalized solution `(a, b, c)` to `x ^ 2 + D * y ^ 2 = z ^ 2` if and only if
`legendreSym p (-D) = 1` for every prime `p ∣ c`. -/
theorem exists_isNormalizedSolution_iff_posDefProperClass (D : ℕ) {c : ℕ}
    [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD_sf : Squarefree D)
    (hC : ∃ n : ℕ, Nonempty (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D) ≃*
      (Fin n → Multiplicative (ZMod 2))))
    (hc : 1 < c) (hc_odd : Odd c) :
    (∃ a b : ℕ, IsNormalizedSolution D a b c) ↔
      ∀ p ∈ c.primeFactors, ∀ [Fact p.Prime], legendreSym p (-(D : ℤ)) = 1 := by
  have hC_elem : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)) :=
    isElemTwoGroup_iff_exists_mulEquiv_fin.mpr hC
  refine ⟨fun ⟨a, b, hsol⟩ p hp _ ↦ ?_,
    exists_isNormalizedSolution_of_forall_legendreSym D hc hc_odd hC_elem⟩
  obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
  exact legendreSym_eq_one_of_isNormalizedSolution hD_sf hsol hp_prime hp_dvd

/-- **Lemma 3.3 (`lem:solexistence`, ideal class group version)**: under the same hypotheses with
the ideal class group of `ℚ[√(-D)]` isomorphic to `(ℤ / 2ℤ) ^ n`, a normalized solution
`(a, b, c)` for `c > 1` exists if and only if `legendreSym p (-D) = 1` for every prime `p ∣ c`
(note `Odd c` follows automatically from Lemma 3.1 when a solution exists, and is required for the
converse). -/
theorem exists_isNormalizedSolution_iff_classGroup {D c : ℕ} [NeZero D]
    (hD_sf : Squarefree D) (hD_mod : (-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3)
    (hCl : ∃ n : ℕ, Nonempty (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0)) ≃*
      (Fin n → Multiplicative (ZMod 2))))
    (hc : 1 < c) (hc_odd : Odd c) :
    (∃ a b : ℕ, IsNormalizedSolution D a b c) ↔
      ∀ p ∈ c.primeFactors, ∀ [Fact p.Prime], legendreSym p (-(D : ℤ)) = 1 := by
  let : NeZero (4 * D) := ⟨by have := NeZero.ne D; omega⟩
  let : Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1) :=
    ⟨Or.inl (by omega)⟩
  have hC : ∃ n : ℕ, Nonempty (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D) ≃*
      (Fin n → Multiplicative (ZMod 2))) := by
    obtain ⟨n, ⟨e⟩⟩ := hCl
    exact ⟨n, ⟨(classGroupMulEquivPosDefProperClass D hD_sf hD_mod).symm.trans e⟩⟩
  exact exists_isNormalizedSolution_iff_posDefProperClass D hD_sf hC hc hc_odd

end Papers.arxiv_2112_03663

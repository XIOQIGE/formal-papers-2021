module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.DeterminantalIdeal
public import Papers.arxiv_2112_00792.NewtonDegeneration

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Single-Bideterminant Border Degeneration (`prop:reduction to single bideterminant`)

This module proves Proposition `prop:reduction to single bideterminant` of Andrews–Forbes
(`arXiv:2112.00792`, §3.1) over every commutative ring `R`: any nonzero polynomial
`f ∈ I^{det}_{n,m,r}` can be degenerated via invertible Laurent-polynomial row and column
matrices `L(T) ∈ GL_n(R[T; T⁻¹])` and `R_mat(T) ∈ GL_m(R[T; T⁻¹])` to
`T^q · α · (K_σ | K_σ)(X) + O(T^{q+1})` for a single canonical bideterminant of width `≥ r`.
-/

public section

namespace Papers.arxiv_2112_00792

open scoped BigOperators Matrix LaurentPolynomial MonomialOrder
open MvPolynomial

section SingleBideterminantDegeneration

/-! ### 1. Multi-Stage Lexicographic Composition -/

/-- Concatenate two `Finsupp` exponents `e₁ : Fin K₁ →₀ ℕ` and `e₂ : Fin K₂ →₀ ℕ` into
`Fin (K₁ + K₂) →₀ ℕ`. -/
noncomputable def concatExp {K₁ K₂ : ℕ} (e₁ : Fin K₁ →₀ ℕ) (e₂ : Fin K₂ →₀ ℕ) :
    Fin (K₁ + K₂) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k =>
    if h : k.1 < K₁ then e₁ ⟨k.1, h⟩ else e₂ ⟨k.1 - K₁, by omega⟩

theorem concatExp_castAdd {K₁ K₂ : ℕ} (e₁ : Fin K₁ →₀ ℕ) (e₂ : Fin K₂ →₀ ℕ) (i : Fin K₁) :
    concatExp e₁ e₂ (Fin.castAdd K₂ i) = e₁ i := by
  simp [concatExp, i.2]

theorem concatExp_natAdd {K₁ K₂ : ℕ} (e₁ : Fin K₁ →₀ ℕ) (e₂ : Fin K₂ →₀ ℕ) (j : Fin K₂) :
    concatExp e₁ e₂ (Fin.natAdd K₁ j) = e₂ j := by
  have hnot : ¬ (K₁ + j.1 < K₁) := by omega
  simp [concatExp, hnot]

theorem concatExp_eq_mapDomain_add {K₁ K₂ : ℕ} (e₁ : Fin K₁ →₀ ℕ) (e₂ : Fin K₂ →₀ ℕ) :
    concatExp e₁ e₂ = e₁.mapDomain (Fin.castAdd K₂) + e₂.mapDomain (Fin.natAdd K₁) := by
  ext k
  by_cases hk : k.1 < K₁
  · have hk_eq : k = Fin.castAdd K₂ ⟨k.1, hk⟩ := Fin.ext rfl
    rw [hk_eq, concatExp_castAdd, Finsupp.add_apply]
    have hnot : Fin.castAdd K₂ ⟨k.1, hk⟩ ∉ Set.range (Fin.natAdd K₁) := by
      rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
    rw [Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective K₁ K₂),
      Finsupp.mapDomain_of_notMem_range e₂ _ hnot, add_zero]
  · have hk2 : k.1 - K₁ < K₂ := by omega
    have hk_eq : k = Fin.natAdd K₁ ⟨k.1 - K₁, hk2⟩ := Fin.ext (by simp; omega)
    rw [hk_eq, concatExp_natAdd, Finsupp.add_apply]
    have hnot : Fin.natAdd K₁ ⟨k.1 - K₁, hk2⟩ ∉ Set.range (Fin.castAdd K₂) := by
      rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega
    rw [Finsupp.mapDomain_of_notMem_range e₁ _ hnot,
      Finsupp.mapDomain_apply_of_injective (Fin.natAdd_injective K₂ K₁), zero_add]

theorem concatExp_lex_lt_of_left {K₁ K₂ : ℕ} {e₁ e₁' : Fin K₁ →₀ ℕ}
    (h : e₁ ≺[MonomialOrder.lex] e₁') (e₂ e₂' : Fin K₂ →₀ ℕ) :
    concatExp e₁ e₂ ≺[MonomialOrder.lex] concatExp e₁' e₂' := by
  rw [MonomialOrder.lex_lt_iff] at h ⊢
  rcases h with ⟨i₀, hi₀_eq, hi₀_lt⟩
  refine ⟨Fin.castAdd K₂ i₀, fun k hk => ?_, ?_⟩
  · have hk1 : k.1 < K₁ := lt_trans hk i₀.2
    have hk_eq : k = Fin.castAdd K₂ ⟨k.1, hk1⟩ := Fin.ext rfl
    change concatExp e₁ e₂ k = concatExp e₁' e₂' k
    rw [hk_eq, concatExp_castAdd, concatExp_castAdd]
    exact hi₀_eq ⟨k.1, hk1⟩ hk
  · change concatExp e₁ e₂ (Fin.castAdd K₂ i₀) < concatExp e₁' e₂' (Fin.castAdd K₂ i₀)
    rw [concatExp_castAdd, concatExp_castAdd]
    exact hi₀_lt

theorem concatExp_lex_le_of_right {K₁ K₂ : ℕ} (e₁ : Fin K₁ →₀ ℕ) {e₂ e₂' : Fin K₂ →₀ ℕ}
    (h : e₂ ≼[MonomialOrder.lex] e₂') :
    concatExp e₁ e₂ ≼[MonomialOrder.lex] concatExp e₁ e₂' := by
  rcases eq_or_lt_of_le h with hEq | hlt
  · rw [MonomialOrder.lex.toSyn.injective hEq]
  · apply le_of_lt
    rw [MonomialOrder.lex_lt_iff] at hlt ⊢
    rcases hlt with ⟨j₀, hj₀_eq, hj₀_lt⟩
    refine ⟨Fin.natAdd K₁ j₀, fun k hk => ?_, ?_⟩
    · change concatExp e₁ e₂ k = concatExp e₁ e₂' k
      by_cases hk1 : k.1 < K₁
      · have hk_eq : k = Fin.castAdd K₂ ⟨k.1, hk1⟩ := Fin.ext rfl
        rw [hk_eq, concatExp_castAdd, concatExp_castAdd]
      · have hk2 : k.1 - K₁ < K₂ := by omega
        have hk_eq : k = Fin.natAdd K₁ ⟨k.1 - K₁, hk2⟩ := Fin.ext (by simp; omega)
        rw [hk_eq, concatExp_natAdd, concatExp_natAdd]
        have hlt_j : (⟨k.1 - K₁, hk2⟩ : Fin K₂) < j₀ := by
          change k.1 - K₁ < j₀.1
          have : k.1 < K₁ + j₀.1 := hk
          omega
        exact hj₀_eq ⟨k.1 - K₁, hk2⟩ hlt_j
    · change concatExp e₁ e₂ (Fin.natAdd K₁ j₀) < concatExp e₁ e₂' (Fin.natAdd K₁ j₀)
      rw [concatExp_natAdd, concatExp_natAdd]
      exact hj₀_lt

/-- Helper: support and coefficients of `MvPolynomial.rename f` for an injective `f`. -/
private theorem coeff_rename_mapDomain_inj {A : Type*} [CommRing A] {σ τ : Type*}
    {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ A) (e : σ →₀ ℕ) :
    (MvPolynomial.rename f p).coeff (e.mapDomain f) = p.coeff e :=
  MvPolynomial.coeff_rename_mapDomain f hf p e

private theorem support_rename_mem_of_inj {A : Type*} [CommRing A] {σ τ : Type*}
    (f : σ → τ) (p : MvPolynomial σ A) {u : τ →₀ ℕ}
    (hu : u ∈ (MvPolynomial.rename f p).support) :
    ∃ e ∈ p.support, u = e.mapDomain f := by
  classical
  rw [p.as_sum, map_sum] at hu
  rcases Finset.mem_biUnion.1 (MvPolynomial.support_sum hu) with ⟨e, he, hue⟩
  rw [MvPolynomial.rename_monomial] at hue
  have hu_eq : u = e.mapDomain f := by simpa using MvPolynomial.support_monomial_subset hue
  exact ⟨e, he, hu_eq⟩

/-- Lift a coefficient-ring transformation `φ : A →+* MvPolynomial (Fin K₂) A` to act on
`MvPolynomial (Fin K₁) A →+* MvPolynomial (Fin (K₁ + K₂)) A` with `K₁`-variables preceding
`K₂`-variables in lexicographic order. -/
@[expose] noncomputable def liftStage {A : Type*} [CommRing A] {K₁ K₂ : ℕ}
    (φ : A →+* MvPolynomial (Fin K₂) A) :
    MvPolynomial (Fin K₁) A →+* MvPolynomial (Fin (K₁ + K₂)) A :=
  MvPolynomial.eval₂Hom ((MvPolynomial.rename (Fin.natAdd K₁)).toRingHom.comp φ)
    (fun i => MvPolynomial.X (Fin.castAdd K₂ i))

theorem liftStage_C {A : Type*} [CommRing A] {K₁ K₂ : ℕ}
    (φ : A →+* MvPolynomial (Fin K₂) A) (a : A) :
    liftStage (K₁ := K₁) φ (MvPolynomial.C a) = MvPolynomial.rename (Fin.natAdd K₁) (φ a) :=
  MvPolynomial.eval₂Hom_C _ _ a

theorem liftStage_X {A : Type*} [CommRing A] {K₁ K₂ : ℕ}
    (φ : A →+* MvPolynomial (Fin K₂) A) (i : Fin K₁) :
    liftStage φ (MvPolynomial.X i) = MvPolynomial.X (Fin.castAdd K₂ i) :=
  MvPolynomial.eval₂Hom_X' _ _ i

/-- Composing top-monomial bounds across `liftStage` under lexicographic order. -/
theorem liftStage_top_coeff {A : Type*} [CommRing A] {K₁ K₂ : ℕ}
    (φ : A →+* MvPolynomial (Fin K₂) A) (P : MvPolynomial (Fin K₁) A)
    {e₁ : Fin K₁ →₀ ℕ} {e₂ : Fin K₂ →₀ ℕ} {g h : A}
    (hP_supp : ∀ e ∈ P.support, e ≼[MonomialOrder.lex] e₁)
    (hP_coeff : P.coeff e₁ = g)
    (hφ_supp : ∀ e' ∈ (φ g).support, e' ≼[MonomialOrder.lex] e₂)
    (hφ_coeff : (φ g).coeff e₂ = h) :
    (∀ e ∈ (liftStage φ P).support, e ≼[MonomialOrder.lex] concatExp e₁ e₂) ∧
    (liftStage φ P).coeff (concatExp e₁ e₂) = h := by
  classical
  have hmon : ∀ (e : Fin K₁ →₀ ℕ) (a : A),
      liftStage φ (MvPolynomial.monomial e a) =
        MvPolynomial.monomial (e.mapDomain (Fin.castAdd K₂)) 1 *
          MvPolynomial.rename (Fin.natAdd K₁) (φ a) := by
    intro e a
    have hcm : MvPolynomial.monomial e a = MvPolynomial.C a * MvPolynomial.monomial e 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hcm, map_mul, mul_comm]
    congr 1
    · rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
        MvPolynomial.monomial_eq, map_one, one_mul]
      simp only [liftStage, MvPolynomial.eval₂Hom_X', map_pow,
        Finsupp.prod_mapDomain_index_inj (Fin.castAdd_injective K₁ K₂)]
    · simp [liftStage]
  have hterm_supp : ∀ (e : Fin K₁ →₀ ℕ) (a : A) (u : Fin (K₁ + K₂) →₀ ℕ),
      u ∈ (liftStage φ (MvPolynomial.monomial e a)).support →
      ∃ e' ∈ (φ a).support, u = concatExp e e' := by
    intro e a u hu
    rw [hmon] at hu
    rcases Finset.mem_add.1 (MvPolynomial.support_mul _ _ hu) with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have hu₁' : u₁ = e.mapDomain (Fin.castAdd K₂) := by
      simpa using MvPolynomial.support_monomial_subset hu₁
    rcases support_rename_mem_of_inj (Fin.natAdd K₁) (φ a) hu₂ with ⟨e', he', rfl⟩
    exact ⟨e', he', by rw [hu₁', concatExp_eq_mapDomain_add]⟩
  let rest := P - MvPolynomial.monomial e₁ (P.coeff e₁)
  have hP_eq : P = MvPolynomial.monomial e₁ g + rest := by simp [rest, hP_coeff]
  have hrest_lt : ∀ e ∈ rest.support, e ≺[MonomialOrder.lex] e₁ := by
    intro e he
    have hne : e ≠ e₁ := fun hEq => by
      subst hEq; exact MvPolynomial.mem_support_iff.1 he (by simp [rest])
    have heP : e ∈ P.support := by
      by_contra hnot
      exact MvPolynomial.mem_support_iff.1 he
        (by simp [rest, MvPolynomial.notMem_support_iff.1 hnot, hne.symm])
    exact lt_of_le_of_ne (hP_supp e heP) fun hEq => hne (MonomialOrder.lex.toSyn.injective hEq)
  have hrest_lift_lt : ∀ u ∈ (liftStage φ rest).support,
      u ≺[MonomialOrder.lex] concatExp e₁ e₂ := by
    intro u hu
    rw [rest.as_sum, map_sum] at hu
    rcases Finset.mem_biUnion.1 (MvPolynomial.support_sum hu) with ⟨e, he, hu_e⟩
    rcases hterm_supp e (rest.coeff e) u hu_e with ⟨e', _, rfl⟩
    exact concatExp_lex_lt_of_left (hrest_lt e he) e' e₂
  rw [hP_eq, map_add]
  constructor
  · intro u hu
    rcases Finset.mem_union.1 (MvPolynomial.support_add hu) with h1 | h2
    · rcases hterm_supp e₁ g u h1 with ⟨e', he', rfl⟩
      exact concatExp_lex_le_of_right e₁ (hφ_supp e' he')
    · exact le_of_lt (hrest_lift_lt u h2)
  · change (liftStage φ (MvPolynomial.monomial e₁ g)).coeff (concatExp e₁ e₂) +
      (liftStage φ rest).coeff (concatExp e₁ e₂) = h
    have hrest0 : (liftStage φ rest).coeff (concatExp e₁ e₂) = 0 := by
      by_contra hne
      exact lt_irrefl _ (hrest_lift_lt _ (MvPolynomial.mem_support_iff.2 hne))
    rw [hrest0, add_zero, hmon, concatExp_eq_mapDomain_add, MvPolynomial.coeff_monomial_mul',
      one_mul]
    simp only [le_self_add, ↓reduceIte, add_tsub_cancel_left]
    rw [coeff_rename_mapDomain_inj (Fin.natAdd_injective K₂ K₁), hφ_coeff]

/-! ### 2. Diagonal Power Scaling and Base-`b` Uniqueness -/

/-- Diagonal scaling matrix `diag(y^{base^0}, ..., y^{base^{n-1}})` in 1 variable `Fin 1`. -/
@[expose] noncomputable def diagPowMat (R : Type*) [CommRing R] (n base : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin 1) R) :=
  Matrix.diagonal fun i : Fin n => MvPolynomial.X (0 : Fin 1) ^ (base ^ i.1)

theorem diagPowMat_def (R : Type*) [CommRing R] (n base : ℕ) :
    diagPowMat R n base =
      Matrix.diagonal fun i : Fin n => MvPolynomial.X (0 : Fin 1) ^ (base ^ i.1) := rfl

/-- Base-`base` encoding of the conjugate partition `conjVec n σ`. -/
@[expose] def baseWeight (n base : ℕ) (σ : List ℕ) : ℕ :=
  ∑ i : Fin n, (σ.filter fun x => decide (i.1 < x)).length * base ^ i.1

theorem baseWeight_def (n base : ℕ) (σ : List ℕ) :
    baseWeight n base σ =
      ∑ i : Fin n, (σ.filter fun x => decide (i.1 < x)).length * base ^ i.1 := rfl

/-- Base-`b` digit representations are unique when every digit is `< b`. -/
theorem baseWeight_injective_aux : ∀ (n b : ℕ) (f g : Fin n → ℕ),
    (∀ i, f i < b) → (∀ i, g i < b) →
    (∑ i : Fin n, f i * b ^ i.1) = (∑ i : Fin n, g i * b ^ i.1) → f = g := by
  intro n
  induction n with
  | zero => intro _ f g _ _ _; funext i; exact Fin.elim0 i
  | succ k ih =>
    intro b f g hf hg hsum
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
    have hsplit : ∀ h : Fin (k + 1) → ℕ,
        (∑ i : Fin (k + 1), h i * b ^ i.1) =
          h 0 + b * (∑ j : Fin k, h j.succ * b ^ j.1) := by
      intro h
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, pow_succ']; ring
    rw [hsplit f, hsplit g] at hsum
    have h0 : f 0 = g 0 := by
      have hmod := congrArg (· % b) hsum
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0),
        Nat.mod_eq_of_lt (hg 0)] at hmod
      exact hmod
    have htail : (∑ j : Fin k, f j.succ * b ^ j.1) = ∑ j : Fin k, g j.succ * b ^ j.1 :=
      Nat.eq_of_mul_eq_mul_left hb (by omega)
    have hsucc := ih b (fun j => f j.succ) (fun j => g j.succ)
      (fun j => hf j.succ) (fun j => hg j.succ) htail
    funext i
    refine Fin.cases h0 (fun j => congrFun hsucc j) i

/-- Action of `evalLeftPoly (diagPowMat R n base)` on a canonical bideterminant `(K_σ | K_σ)`. -/
theorem evalLeftPoly_diagPowMat_canonBidet {R : Type*} [CommRing R] {n m base : ℕ}
    {σ : List ℕ} (hσn : ∀ x ∈ σ, x ≤ n) (hσm : ∀ x ∈ σ, x ≤ m) :
    evalLeftPoly (diagPowMat R n base) (bidet R (canonTab n σ) (canonTab m σ)) =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 1) (baseWeight n base σ))
        (bidet R (canonTab n σ) (canonTab m σ)) := by
  induction σ with
  | nil =>
    simp [canonTab_def, baseWeight]
  | cons k σ' ih =>
    have hkn : k ≤ n := hσn k (List.mem_cons_self ..)
    have hkm : k ≤ m := hσm k (List.mem_cons_self ..)
    have hσ'n : ∀ x ∈ σ', x ≤ n := fun x hx => hσn x (List.mem_cons_of_mem _ hx)
    have hσ'm : ∀ x ∈ σ', x ≤ m := fun x hx => hσm x (List.mem_cons_of_mem _ hx)
    let rN : List (Fin n) := (List.finRange (min k n)).map fun i =>
      ⟨i.1, lt_of_lt_of_le i.2 (min_le_right k n)⟩
    let rM : List (Fin m) := (List.finRange (min k m)).map fun i =>
      ⟨i.1, lt_of_lt_of_le i.2 (min_le_right k m)⟩
    have hconsN : canonTab n (k :: σ') = rN :: canonTab n σ' := rfl
    have hconsM : canonTab m (k :: σ') = rM :: canonTab m σ' := rfl
    rw [hconsN, hconsM, bidet_cons, map_mul, ih hσ'n hσ'm]
    have hmin_n : min k n = k := min_eq_left hkn
    have hmin_m : min k m = k := min_eq_left hkm
    have hlen : rN.length = rM.length := by simp [rN, rM, hmin_n, hmin_m]
    let wRow : ℕ := ∑ i : Fin n, if i.1 < k then base ^ i.1 else 0
    have hminor : evalLeftPoly (diagPowMat R n base) (rowMinor R rN rM) =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 1) wRow) (rowMinor R rN rM) := by
      simp only [rowMinor_def]
      simp only [hlen, ↓reduceDIte]
      rw [RingHom.map_det]
      have hmat : (evalLeftPoly (diagPowMat R n base)).mapMatrix
          (Matrix.of fun (a b : Fin rN.length) => MvPolynomial.X (rN[a], rM[Fin.cast hlen b])) =
          Matrix.of fun (a b : Fin rN.length) =>
            (MvPolynomial.X (0 : Fin 1) ^ (base ^ (rN[a]).1) :
              MvPolynomial (Fin 1) (MvPolynomial (Fin n × Fin m) R)) *
            MvPolynomial.C (MvPolynomial.X (rN[a], rM[Fin.cast hlen b])) := by
        refine Matrix.ext fun a b => ?_
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, evalLeftPoly_def,
          MvPolynomial.eval₂Hom_X', diagPowMat, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single (rN[a])]
        · simp
        · intro l _ hl
          have hne : rN[a.1] ≠ l := Ne.symm hl
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmat]
      have hdet_mul :
          (Matrix.of fun (a b : Fin rN.length) =>
            (MvPolynomial.X (0 : Fin 1) ^ (base ^ (rN[a]).1) :
              MvPolynomial (Fin 1) (MvPolynomial (Fin n × Fin m) R)) *
            MvPolynomial.C (MvPolynomial.X (rN[a], rM[Fin.cast hlen b]))).det =
          (∏ a : Fin rN.length,
            (MvPolynomial.X (0 : Fin 1) ^ (base ^ (rN[a]).1) :
              MvPolynomial (Fin 1) (MvPolynomial (Fin n × Fin m) R))) *
          (Matrix.of fun (a b : Fin rN.length) =>
            (MvPolynomial.C (MvPolynomial.X (rN[a], rM[Fin.cast hlen b])) :
              MvPolynomial (Fin 1) (MvPolynomial (Fin n × Fin m) R))).det :=
        Matrix.det_mul_column
          (fun a : Fin rN.length =>
            (MvPolynomial.X (0 : Fin 1) ^ (base ^ (rN[a]).1) :
              MvPolynomial (Fin 1) (MvPolynomial (Fin n × Fin m) R)))
          (Matrix.of fun (a b : Fin rN.length) =>
            (MvPolynomial.C (MvPolynomial.X (rN[a], rM[Fin.cast hlen b])) :
              MvPolynomial (Fin 1) (MvPolynomial (Fin n × Fin m) R)))
      rw [hdet_mul]
      have hmap_det :
          (Matrix.of fun (a b : Fin rN.length) =>
            (MvPolynomial.C (MvPolynomial.X (rN[a], rM[Fin.cast hlen b])) :
              MvPolynomial (Fin 1) (MvPolynomial (Fin n × Fin m) R))).det =
          MvPolynomial.C
            (Matrix.of fun (a b : Fin rN.length) =>
              (MvPolynomial.X (rN[a], rM[Fin.cast hlen b]) : MvPolynomial (Fin n × Fin m) R)).det :=
        (RingHom.map_det MvPolynomial.C _).symm
      rw [hmap_det]
      have hprod : (∏ a : Fin rN.length,
          (MvPolynomial.X (0 : Fin 1) ^ (base ^ (rN[a]).1) :
            MvPolynomial (Fin 1) (MvPolynomial (Fin n × Fin m) R))) =
          MvPolynomial.monomial (Finsupp.single (0 : Fin 1) wRow) 1 := by
        rw [Finset.prod_pow_eq_pow_sum]
        have hsum_eq : (∑ a : Fin rN.length, base ^ (rN[a]).1) = wRow := by
          let e : Fin rN.length ≃ Fin k := finCongr (by simp [rN, hmin_n])
          rw [← Equiv.sum_comp e.symm]
          have h1 : (∑ a : Fin k, base ^ (rN[e.symm a]).1) = ∑ a : Fin k, base ^ a.1 :=
            Finset.sum_congr rfl fun a _ => by simp [rN, e]
          rw [h1]
          symm
          calc wRow = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), base ^ i.1 := by
                  simp [wRow, Finset.sum_filter]
            _ = ∑ a : Fin k, base ^ a.1 := by
                  refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
                    (fun _ _ => Finset.mem_univ _)
                    (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := k)) h))
                    (fun a _ => ⟨⟨a.1, lt_of_lt_of_le a.2 hkn⟩,
                      Finset.mem_filter.2 ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
                    (fun _ _ => rfl)
        rw [hsum_eq, MvPolynomial.X_pow_eq_monomial]
      rw [hprod, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
    rw [hminor, MvPolynomial.monomial_mul_monomial]
    refine congrArg (fun u => MvPolynomial.monomial u _) ?_
    rw [← Finsupp.single_add]
    congr 1
    simp only [baseWeight, wRow, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [List.filter_cons]
    by_cases hik : i.1 < k <;> simp [hik]; ring

/-! ### 3. Main Proposition (`prop:reduction to single bideterminant`) -/

/-- Evaluate `f ∈ R[X]` at `L * X * R_mat` for matrices `L, R_mat` with entries in `R[T; T⁻¹]`,
yielding a Laurent polynomial in `(R[X])[T; T⁻¹]`. -/
@[expose] noncomputable def evalMatLaurent {R : Type*} [CommRing R] {n m : ℕ}
    (L : Matrix (Fin n) (Fin n) R[T;T⁻¹])
    (R_mat : Matrix (Fin m) (Fin m) R[T;T⁻¹]) :
    MvPolynomial (Fin n × Fin m) R →+* (MvPolynomial (Fin n × Fin m) R)[T;T⁻¹] :=
  MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp MvPolynomial.C)
    (fun p => ∑ i : Fin n, ∑ j : Fin m,
      LaurentPolynomial.C (MvPolynomial.X (i, j)) *
        AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.C (R := R) (σ := Fin n × Fin m))
          (L p.1 i * R_mat j p.2))

theorem evalMatLaurent_def {R : Type*} [CommRing R] {n m : ℕ}
    (L : Matrix (Fin n) (Fin n) R[T;T⁻¹])
    (R_mat : Matrix (Fin m) (Fin m) R[T;T⁻¹]) :
    evalMatLaurent L R_mat =
      MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp MvPolynomial.C)
        (fun p => ∑ i : Fin n, ∑ j : Fin m,
          LaurentPolynomial.C (MvPolynomial.X (i, j)) *
            AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.C (R := R) (σ := Fin n × Fin m))
              (L p.1 i * R_mat j p.2)) := rfl

/-- **Proposition `prop:reduction to single bideterminant` (Andrews–Forbes, §3.1, over every
`CommRing R`)**: for any nonzero polynomial `f ∈ I^{det}_{n,m,r}`, there exist invertible
matrices `L ∈ GL_n(R[T; T⁻¹])` and `R_mat ∈ GL_m(R[T; T⁻¹])` (whose determinants are units in
`R[T; T⁻¹]`), an integer `q : ℤ`, a nonzero `α ∈ R`, and a partition `σ` of width `≥ r` (with all
parts `≤ min n m`) such that
`f(L(T) · X · R_mat(T)) = T^q · α · (K_σ | K_σ)(X) + O(T^{q+1})`. -/
theorem reduction_to_single_bideterminant {R : Type*} [CommRing R] {n m r : ℕ}
    {f : MvPolynomial (Fin n × Fin m) R}
    (hf_mem : f ∈ determinantalIdeal R n m r) (hf_ne : f ≠ 0) :
    ∃ (L : Matrix (Fin n) (Fin n) R[T;T⁻¹]) (R_mat : Matrix (Fin m) (Fin m) R[T;T⁻¹])
      (q : ℤ) (α : R) (σ : List ℕ),
      IsUnit L.det ∧ IsUnit R_mat.det ∧
      α ≠ 0 ∧ IsPartition σ ∧ (∀ x ∈ σ, x ≤ min n m) ∧ r ≤ σ.headD 0 ∧
      ∀ t : ℤ, t ≤ q →
        (evalMatLaurent L R_mat f).coeff t =
          if t = q then MvPolynomial.C α * bidet R (canonTab n σ) (canonTab m σ) else 0 := by
  classical
  let c := stdBidetCoeff f
  have hs_ne : c.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hf0 : f = 0 := by
      rw [stdBidetCoeff_spec f]
      exact Finset.sum_eq_zero fun p hp => by rw [hempty] at hp; simp at hp
    exact hf_ne hf0
  have hwidth : ∀ p ∈ c.support, r ≤ tabWidth p.1.1 :=
    (mem_determinantalIdeal_iff_width_ge f).1 hf_mem
  have hf_sum : f = ∑ p ∈ c.support, MvPolynomial.C (c p) * bidet R p.1.1 p.1.2 :=
    stdBidetCoeff_spec f
  let L₁ := (orderedPairs n).length
  let L₂ := (orderedPairs m).length
  have hrow := row_transform_top_coeff (R := R) c.support hs_ne (fun p => c p)
    (fun p => p.1.1) (fun p => p.1.2) (fun p _ => p.2)
  set eMaxL := MonomialOrder.lex.toSyn.symm
    (c.support.sup' hs_ne fun p => MonomialOrder.lex.toSyn (traceExp p.1.1))
  set A := c.support.filter fun p => traceExp p.1.1 = eMaxL
  have hA_ne : A.Nonempty := hrow.1
  have hstdA : ∀ p ∈ A, IsStandardBitableau (canonTab n (tabShape p.1.1)) p.1.2 := by
    intro p hp
    have hbd := tabShape_le_of_isConjSemistandard p.2.2.1
    exact ⟨(tabShape_canonTab hbd).trans p.2.1,
      isConjSemistandard_canonTab p.2.2.1.1 hbd, p.2.2.2⟩
  let β : StdBitableau n m → R := fun p => ((compositeSign p.1.1 : ℤ) : R) * c p
  have hcol := col_transform_top_coeff (R := R) A hA_ne β
    (fun p => canonTab n (tabShape p.1.1)) (fun p => p.1.2) hstdA
  set eMaxR := MonomialOrder.lex.toSyn.symm
    (A.sup' hA_ne fun p => MonomialOrder.lex.toSyn (traceExp p.1.2))
  set Bset := A.filter fun p => traceExp p.1.2 = eMaxR
  have hB_ne : Bset.Nonempty := hcol.1
  let γ : StdBitableau n m → R := fun p => ((compositeSign p.1.2 : ℤ) : R) * β p
  have hshape_inj : Set.InjOn (fun p : StdBitableau n m => tabShape p.1.1) (Bset : Set _) := by
    intro p₁ hp₁ p₂ hp₂ hsh
    have hp₁A := (Finset.mem_filter.1 hp₁).1
    have hp₂A := (Finset.mem_filter.1 hp₂).1
    have htrS : subCountTrace (orderedPairs n) p₁.1.1 = subCountTrace (orderedPairs n) p₂.1.1 :=
      (traceExp_eq_iff_subCountTrace_eq _ _).1
        ((Finset.mem_filter.1 hp₁A).2.trans (Finset.mem_filter.1 hp₂A).2.symm)
    have htrT : subCountTrace (orderedPairs m) p₁.1.2 = subCountTrace (orderedPairs m) p₂.1.2 :=
      (traceExp_eq_iff_subCountTrace_eq _ _).1
        ((Finset.mem_filter.1 hp₁).2.trans (Finset.mem_filter.1 hp₂).2.symm)
    have hS_eq := compositeSub_injective p₁.2.2.1 p₂.2.2.1 hsh htrS
    have hshT : tabShape p₁.1.2 = tabShape p₂.1.2 := p₁.2.1.symm.trans (hsh.trans p₂.2.1)
    have hT_eq := compositeSub_injective p₁.2.2.2 p₂.2.2.2 hshT htrT
    exact Subtype.ext (Prod.ext hS_eq hT_eq)
  have hB_le : ∀ p ∈ Bset, ∀ x ∈ tabShape p.1.1, x ≤ min n m := by
    intro p hp x hx
    exact le_min (tabShape_le_of_isConjSemistandard p.2.2.1 x hx)
      (tabShape_le_of_isConjSemistandard p.2.2.2 x (p.2.1 ▸ hx))
  let base : ℕ := 1 + Bset.sup' hB_ne fun p => (tabShape p.1.1).length
  have hweight_inj : Set.InjOn (fun p : StdBitableau n m => baseWeight n base (tabShape p.1.1))
      (Bset : Set _) := by
    intro p₁ hp₁ p₂ hp₂ hw
    have hlt₁ : ∀ i : Fin n,
        ((tabShape p₁.1.1).filter fun x => decide (i.1 < x)).length < base := by
      intro i
      have h1 := List.length_filter_le (fun x => decide (i.1 < x)) (tabShape p₁.1.1)
      have h2 := Finset.le_sup' (fun p : StdBitableau n m => (tabShape p.1.1).length) hp₁
      omega
    have hlt₂ : ∀ i : Fin n,
        ((tabShape p₂.1.1).filter fun x => decide (i.1 < x)).length < base := by
      intro i
      have h1 := List.length_filter_le (fun x => decide (i.1 < x)) (tabShape p₂.1.1)
      have h2 := Finset.le_sup' (fun p : StdBitableau n m => (tabShape p.1.1).length) hp₂
      omega
    have hfn := baseWeight_injective_aux n base _ _ hlt₁ hlt₂ hw
    have hcv : conjVec (min n m) (tabShape p₁.1.1) = conjVec (min n m) (tabShape p₂.1.1) := by
      ext j
      have h := congrFun hfn ⟨j.1, lt_of_lt_of_le j.2 (min_le_left n m)⟩
      simpa [conjVec_def] using h
    exact hshape_inj hp₁ hp₂
      (conjVec_injective p₁.2.2.1.1 p₂.2.2.1.1 (hB_le p₁ hp₁) (hB_le p₂ hp₂) hcv)
  obtain ⟨p₀, hp₀, hp₀_max⟩ :=
    Finset.exists_mem_eq_sup' hB_ne fun p : StdBitableau n m => baseWeight n base (tabShape p.1.1)
  set wMax : ℕ := baseWeight n base (tabShape p₀.1.1)
  have hw_le : ∀ p ∈ Bset, baseWeight n base (tabShape p.1.1) ≤ wMax := by
    intro p hp
    rw [← hp₀_max]
    exact Finset.le_sup' (fun q : StdBitableau n m => baseWeight n base (tabShape q.1.1)) hp
  let P₁ := evalLeftPoly (leftTransformMat R n) f
  let P₂ := liftStage (evalRightPoly (rightTransformMat R m)) P₁
  let H := liftStage (evalLeftPoly (diagPowMat R n base)) P₂
  let gA := ∑ p ∈ A, MvPolynomial.C (β p) * bidet R (canonTab n (tabShape p.1.1)) p.1.2
  let gB := ∑ p ∈ Bset, MvPolynomial.C (γ p) *
    bidet R (canonTab n (tabShape p.1.1)) (canonTab m (tabShape p.1.1))
  have hP₁_supp : ∀ e ∈ P₁.support, e ≼[MonomialOrder.lex] eMaxL := by
    change ∀ e ∈ (evalLeftPoly (leftTransformMat R n) f).support, _
    rw [hf_sum]; exact hrow.2.1
  have hP₁_coeff : P₁.coeff eMaxL = gA := by
    change (evalLeftPoly (leftTransformMat R n) f).coeff eMaxL = gA
    rw [hf_sum]; exact hrow.2.2
  have hP₂_top : (∀ e ∈ P₂.support, e ≼[MonomialOrder.lex] concatExp eMaxL eMaxR) ∧
      P₂.coeff (concatExp eMaxL eMaxR) = gB := by
    refine liftStage_top_coeff (evalRightPoly (rightTransformMat R m)) P₁
      hP₁_supp hP₁_coeff hcol.2.1 ?_
    rw [hcol.2.2]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [p.2.1]
  have hgB_diag : evalLeftPoly (diagPowMat R n base) gB =
      ∑ p ∈ Bset, MvPolynomial.monomial
        (Finsupp.single (0 : Fin 1) (baseWeight n base (tabShape p.1.1)))
        (MvPolynomial.C (γ p) *
          bidet R (canonTab n (tabShape p.1.1)) (canonTab m (tabShape p.1.1))) := by
    simp only [gB, map_sum, map_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hC : evalLeftPoly (m := m) (diagPowMat R n base) (MvPolynomial.C (γ p)) =
        MvPolynomial.C (MvPolynomial.C (γ p)) := by simp [evalLeftPoly_def]
    rw [hC, evalLeftPoly_diagPowMat_canonBidet
      (fun x hx => le_trans (hB_le p hp x hx) (min_le_left n m))
      (fun x hx => le_trans (hB_le p hp x hx) (min_le_right n m)),
      MvPolynomial.C_mul_monomial]
  let eTop := concatExp (concatExp eMaxL eMaxR) (Finsupp.single (0 : Fin 1) wMax)
  have hH_top : (∀ e ∈ H.support, e ≼[MonomialOrder.lex] eTop) ∧
      H.coeff eTop = MvPolynomial.C (γ p₀) *
        bidet R (canonTab n (tabShape p₀.1.1)) (canonTab m (tabShape p₀.1.1)) := by
    refine liftStage_top_coeff (evalLeftPoly (diagPowMat R n base)) P₂ hP₂_top.1 hP₂_top.2 ?_ ?_
    · intro e' he'
      rw [hgB_diag] at he'
      rcases Finset.mem_biUnion.1 (MvPolynomial.support_sum he') with ⟨p, hp, hep⟩
      have he'_eq : e' = Finsupp.single (0 : Fin 1) (baseWeight n base (tabShape p.1.1)) := by
        simpa using MvPolynomial.support_monomial_subset hep
      rw [he'_eq]
      rcases eq_or_lt_of_le (hw_le p hp) with hEq | hlt
      · rw [hEq]
      · apply le_of_lt
        rw [MonomialOrder.lex_lt_iff]
        exact ⟨0, fun j hj => absurd hj (by omega), by simpa using hlt⟩
    · rw [hgB_diag, MvPolynomial.coeff_sum, Finset.sum_eq_single p₀]
      · simp [wMax]
      · intro p hp hne
        rw [MvPolynomial.coeff_monomial]
        have hnw : Finsupp.single (0 : Fin 1) (baseWeight n base (tabShape p.1.1)) ≠
            Finsupp.single (0 : Fin 1) wMax := fun hEq =>
          hne (hweight_inj hp hp₀ (by simpa using congrArg (fun u : Fin 1 →₀ ℕ => u 0) hEq))
        simp [hnw]
      · intro h; exact absurd hp₀ h
  have hγ₀_ne : γ p₀ ≠ 0 := by
    intro h0
    have hu1 : IsUnit (((compositeSign p₀.1.2 : ℤ) : R)) :=
      (compositeSign p₀.1.2).isUnit.map (Int.castRingHom R)
    have hu2 : IsUnit (((compositeSign p₀.1.1 : ℤ) : R)) :=
      (compositeSign p₀.1.1).isUnit.map (Int.castRingHom R)
    have hc0 : c p₀ = 0 :=
      (hu1.mul hu2).mul_right_eq_zero.1 (by simpa [γ, β, mul_assoc] using h0)
    have hp₀_supp : p₀ ∈ c.support :=
      (Finset.mem_filter.1 (Finset.mem_filter.1 hp₀).1).1
    exact (Finsupp.mem_support_iff.1 hp₀_supp) hc0
  have htop_ne : H.coeff eTop ≠ 0 := by
    rw [hH_top.2]
    intro h0
    have hd := congrArg (diagEval R n m (min n m)) h0
    rw [map_zero, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq,
      diagEval_canonBidet (min_le_left n m) (min_le_right n m) (hB_le p₀ hp₀),
      MvPolynomial.C_mul_monomial, mul_one] at hd
    have hcoeff := congrArg
      (fun q : MvPolynomial (Fin (min n m)) R => q.coeff (conjVec (min n m) (tabShape p₀.1.1))) hd
    exact hγ₀_ne (by simpa using hcoeff)
  have hH_lc : MonomialOrder.lex.leadingCoeff H =
      MvPolynomial.C (γ p₀) *
        bidet R (canonTab n (tabShape p₀.1.1)) (canonTab m (tabShape p₀.1.1)) := by
    have hdeg : MonomialOrder.lex.degree H = eTop := by
      apply MonomialOrder.lex.toSyn.injective
      apply le_antisymm
      · exact MonomialOrder.lex.degree_le_iff.2 fun e he => hH_top.1 e he
      · exact MonomialOrder.lex.le_degree (MvPolynomial.mem_support_iff.2 htop_ne)
    rw [MonomialOrder.leadingCoeff, hdeg, hH_top.2]
  obtain ⟨q, d, _, happrox⟩ := approximate_leadingCoeff H MonomialOrder.lex _
    (lex_specifiedByNatWeights (L₁ + L₂ + 1))
  let evL : MvPolynomial (Fin L₁) R →+* R[T;T⁻¹] :=
    MvPolynomial.eval₂Hom LaurentPolynomial.C
      (fun i => LaurentPolynomial.T (d (Fin.castAdd 1 (Fin.castAdd L₂ i))))
  let evR : MvPolynomial (Fin L₂) R →+* R[T;T⁻¹] :=
    MvPolynomial.eval₂Hom LaurentPolynomial.C
      (fun j => LaurentPolynomial.T (d (Fin.castAdd 1 (Fin.natAdd L₁ j))))
  let evD : MvPolynomial (Fin 1) R →+* R[T;T⁻¹] :=
    MvPolynomial.eval₂Hom LaurentPolynomial.C
      (fun k => LaurentPolynomial.T (d (Fin.natAdd (L₁ + L₂) k)))
  let Lmat : Matrix (Fin n) (Fin n) R[T;T⁻¹] :=
    evL.mapMatrix (leftTransformMat R n) * evD.mapMatrix (diagPowMat R n base)
  let Rmat : Matrix (Fin m) (Fin m) R[T;T⁻¹] := evR.mapMatrix (rightTransformMat R m)
  have hL_unit : IsUnit Lmat.det := by
    rw [Matrix.det_mul, ← RingHom.map_det evL, ← RingHom.map_det evD]
    refine (det_leftTransformMat_isUnit R n |>.map evL).mul ?_
    have hD_det : (diagPowMat R n base).det =
        ∏ i : Fin n, (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ (base ^ i.1) := by
      simp [diagPowMat, Matrix.det_diagonal]
    rw [hD_det, map_prod]
    refine Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one fun i _ => ?_
    simp only [evD, map_pow, MvPolynomial.eval₂Hom_X']
    exact (LaurentPolynomial.isUnit_T _).pow _
  have hR_unit : IsUnit Rmat.det := by
    rw [← RingHom.map_det evR]
    exact (det_rightTransformMat_isUnit R m).map evR
  let evTot : MvPolynomial (Fin (L₁ + L₂ + 1)) (MvPolynomial (Fin n × Fin m) R) →+*
      (MvPolynomial (Fin n × Fin m) R)[T;T⁻¹] :=
    (MvPolynomial.aeval fun i : Fin (L₁ + L₂ + 1) =>
      (LaurentPolynomial.T (d i) : (MvPolynomial (Fin n × Fin m) R)[T;T⁻¹])).toRingHom
  have hTot_eq : evTot H = evalMatLaurent Lmat Rmat f := by
    let Φ_tot : MvPolynomial (Fin n × Fin m) R →+*
        (MvPolynomial (Fin n × Fin m) R)[T;T⁻¹] :=
      evTot.comp ((liftStage (evalLeftPoly (diagPowMat R n base))).comp
        ((liftStage (evalRightPoly (rightTransformMat R m))).comp
          (evalLeftPoly (leftTransformMat R n))))
    have hΦ_eq : Φ_tot = evalMatLaurent Lmat Rmat := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [Φ_tot, evTot, liftStage_C, evalLeftPoly_def, evalRightPoly_def, evalMatLaurent]
      · intro ⟨a, b⟩
        let mapC : R[T;T⁻¹] →+* (MvPolynomial (Fin n × Fin m) R)[T;T⁻¹] :=
          AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.C (R := R) (σ := Fin n × Fin m))
        have hmapC_T : ∀ z : ℤ, mapC (LaurentPolynomial.T z) = LaurentPolynomial.T z := fun z => by
          change AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single z 1) =
            AddMonoidAlgebra.single z 1
          rw [AddMonoidAlgebra.mapRingHom_single, map_one]
        have hmapC_C : ∀ r : R, mapC (LaurentPolynomial.C r) =
            LaurentPolynomial.C (MvPolynomial.C r) := fun r => by
          change AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.single 0 r) =
            AddMonoidAlgebra.single 0 (MvPolynomial.C r)
          rw [AddMonoidAlgebra.mapRingHom_single]
        have hL_lift : ∀ q : MvPolynomial (Fin L₁) R,
            evTot (liftStage (evalLeftPoly (diagPowMat R n base))
              (liftStage (evalRightPoly (rightTransformMat R m)) (q.map MvPolynomial.C))) =
            mapC (evL q) := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C r =>
            simp only [MvPolynomial.map_C, liftStage_C, evalRightPoly_def, evalLeftPoly_def,
              MvPolynomial.eval₂Hom_C, MvPolynomial.rename_C, RingHom.comp_apply, evTot,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, evL, hmapC_C]
            rfl
          | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | mul_X q i hq =>
            rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hq]
            congr 1
            simp only [MvPolynomial.map_X, liftStage_X, evTot, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, MvPolynomial.aeval_X, evL, MvPolynomial.eval₂Hom_X', hmapC_T]
            rfl
        have hR_lift : ∀ q : MvPolynomial (Fin L₂) R,
            evTot (liftStage (evalLeftPoly (diagPowMat R n base))
              (MvPolynomial.rename (Fin.natAdd L₁) (q.map MvPolynomial.C))) =
            mapC (evR q) := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C r =>
            simp only [MvPolynomial.map_C, MvPolynomial.rename_C, liftStage_C, evalLeftPoly_def,
              MvPolynomial.eval₂Hom_C, RingHom.comp_apply, evTot, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, MvPolynomial.aeval_C, evR, hmapC_C]
            rfl
          | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | mul_X q j hq =>
            rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hq]
            congr 1
            simp only [MvPolynomial.map_X, MvPolynomial.rename_X, liftStage_X, evTot,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, evR,
              MvPolynomial.eval₂Hom_X', hmapC_T]
        have hD_lift : ∀ q : MvPolynomial (Fin 1) R,
            evTot (MvPolynomial.rename (Fin.natAdd (L₁ + L₂)) (q.map MvPolynomial.C)) =
            mapC (evD q) := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C r =>
            simp only [MvPolynomial.map_C, MvPolynomial.rename_C, evTot, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, MvPolynomial.aeval_C, evD, MvPolynomial.eval₂Hom_C, hmapC_C]
            rfl
          | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | mul_X q k hq =>
            rw [map_mul, map_mul, map_mul, map_mul, map_mul, hq]
            congr 1
            simp only [MvPolynomial.map_X, MvPolynomial.rename_X, evTot,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, evD,
              MvPolynomial.eval₂Hom_X', hmapC_T]
        have hinner : ∀ k : Fin n,
            evTot (liftStage (evalLeftPoly (diagPowMat R n base))
              (liftStage (evalRightPoly (rightTransformMat R m))
                (MvPolynomial.C (MvPolynomial.X (k, b))))) =
            ∑ j : Fin m,
              mapC (evR (rightTransformMat R m j b)) *
              (mapC (evD (diagPowMat R n base k k)) *
                LaurentPolynomial.C (MvPolynomial.X (k, j))) := by
          intro k
          rw [liftStage_C]
          simp only [evalRightPoly_def, MvPolynomial.eval₂Hom_X', map_sum, map_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hR_lift]
          congr 1
          rw [MvPolynomial.rename_C, liftStage_C]
          simp only [evalLeftPoly_def, MvPolynomial.eval₂Hom_X', map_sum, map_mul]
          rw [Finset.sum_eq_single k]
          · rw [hD_lift]
            simp only [MvPolynomial.rename_C, evTot, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.aeval_C]
            rfl
          · intro l _ hl
            simp [diagPowMat, Matrix.diagonal_apply_ne _ (Ne.symm hl)]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hX : evalLeftPoly (m := m) (leftTransformMat R n) (MvPolynomial.X (a, b)) =
            ∑ k : Fin n, (leftTransformMat R n a k).map MvPolynomial.C *
              MvPolynomial.C (MvPolynomial.X (k, b)) :=
          MvPolynomial.eval₂Hom_X' _ _ (a, b)
        simp only [Φ_tot, RingHom.comp_apply]
        rw [hX]
        simp only [map_sum, map_mul]
        simp only [evalMatLaurent, MvPolynomial.eval₂Hom_X', Lmat, Rmat, Matrix.mul_apply,
          RingHom.mapMatrix_apply, Matrix.map_apply, map_mul, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hL_lift, hinner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hLmul : (∑ l : Fin n, mapC (evL (leftTransformMat R n a l)) *
            mapC (evD (diagPowMat R n base l k))) =
            mapC (evL (leftTransformMat R n a k)) * mapC (evD (diagPowMat R n base k k)) := by
          rw [Finset.sum_eq_single k]
          · intro l _ hl; simp [diagPowMat, Matrix.diagonal_apply_ne _ hl]
          · intro h; exact absurd (Finset.mem_univ _) h
        change mapC (evL (leftTransformMat R n a k)) *
            (mapC (evR (rightTransformMat R m j b)) *
              (mapC (evD (diagPowMat R n base k k)) *
                LaurentPolynomial.C (MvPolynomial.X (k, j)))) =
          LaurentPolynomial.C (MvPolynomial.X (k, j)) *
            ((∑ l : Fin n, mapC (evL (leftTransformMat R n a l)) *
              mapC (evD (diagPowMat R n base l k))) * mapC (evR (rightTransformMat R m j b)))
        rw [hLmul]
        ring
    exact congrArg (fun φ => φ f) hΦ_eq
  have hp₀_supp : p₀ ∈ c.support :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 hp₀).1).1
  refine ⟨Lmat, Rmat, q, γ p₀, tabShape p₀.1.1, hL_unit, hR_unit, hγ₀_ne,
    p₀.2.2.1.1, hB_le p₀ hp₀, tabWidth_eq_headD p₀.1.1 ▸ hwidth p₀ hp₀_supp, fun t ht => ?_⟩
  rw [← hTot_eq]
  simpa [evTot, hH_lc] using happrox t ht

end SingleBideterminantDegeneration

end Papers.arxiv_2112_00792

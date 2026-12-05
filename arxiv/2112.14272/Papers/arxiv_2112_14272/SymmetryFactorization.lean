module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park, "An
   algebraic approach for the weak coupling of multiple Lohe tensor models", arXiv:2112.14272
   (v1), https://arxiv.org/abs/2112.14272. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14272.QuotientMonoid
public import Papers.arxiv_2112_14272.LowRankReductions
public import Mathlib.Algebra.GroupWithZero.Associated

import Mathlib.Data.List.Perm.Basic

/-!
# Units, Johnson's Prime Factorization Lemma, and Non-Cancellativity

This module formalizes the first half of Section 5.6 of Seung-Yeal Ha, Dohyun Kim, and Hansol
Park, *An algebraic approach for the weak coupling of multiple Lohe tensor models*
(`arXiv:2112.14272v1`): unit characterization in `CharSymbolQuot N`, Kuramoto inverses, Johnson's
unique prime factorization lemma for cancellative commutative monoids, and the counterexample
showing `CharSymbolQuot 1` is non-cancellative (with 2x2 primal refinement, full unique
factorization without cancellativity, and entry-count reduction bounds in `FactorizationBounds`).

## Main declarations

- `Papers.arxiv_2112_14272.CharSymbolQuot.rank`,
  `Papers.arxiv_2112_14272.CharSymbolQuot.rankAddHom`,
  `Papers.arxiv_2112_14272.CharSymbolQuot.rankZeroInv`,
  `Papers.arxiv_2112_14272.CharSymbolQuot.isUnit_iff_rank_eq_zero`:
  characterization of units in `CharSymbolQuot N` as rank-`0` classes.
- `Papers.arxiv_2112_14272.kuramotoCharSymbol_mul_inv`,
  `Papers.arxiv_2112_14272.isUnit_kuramotoCharSymbol`:
  explicit inverse for the rank-`0` Kuramoto characteristic symbol.
- `Papers.arxiv_2112_14272.IsMonoidPrime`,
  `Papers.arxiv_2112_14272.perm_forall₂_associated_of_associated_prod`,
  `Papers.arxiv_2112_14272.johnson_unique_prime_factorization`:
  Johnson's unique prime factorization.
- `Papers.arxiv_2112_14272.charSymbolQuot_not_isCancelMul`:
  explicit counterexample refuting `IsCancelMul (CharSymbolQuot 1)`.

## Source correspondence

- `main.tex` Section 5.6 (`\label{L5.5}`, lines 1838–1896).

## Source discrepancy notes

- In Section 5.6 (`main.tex` lines 1898–1908), the unique-factorization corollary invokes
  Lemma 5.5 (which assumes cancellativity), whereas `CharSymbolQuot 1` is not cancellative
  (`charSymbolQuot_not_isCancelMul`). Unique factorization up to permutation and units is
  proved without `IsCancelMul` in `FactorizationBounds`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2112_14272

namespace CharSymbolQuot

/-! ### 1. Rank Homomorphism and Units in `CharSymbolQuot N` (Section 5.6) -/

/-- Well-defined tensor rank on equivalence classes `CharSymbolQuot N`. -/
def rank {N : ℕ} : CharSymbolQuot N → ℕ :=
  Quotient.lift CharSymbol.rank fun _ _ ⟨σ, hσ⟩ ↦ by rw [← hσ, CharSymbol.shuffle_rank]

@[simp] theorem rank_mk {N : ℕ} (C : CharSymbol N) : rank (mk C) = C.rank := rfl
@[simp] theorem rank_one (N : ℕ) : rank (1 : CharSymbolQuot N) = 0 := rfl
@[simp] theorem rank_mul {N : ℕ} (x y : CharSymbolQuot N) : rank (x * y) = rank x + rank y :=
  Quotient.inductionOn₂ x y fun a b ↦ CharSymbol.rank_mul a b
@[simp] theorem rank_listProd {N : ℕ} (L : List (CharSymbolQuot N)) :
    rank L.prod = (L.map rank).sum := by
  induction L with | nil => simp | cons x rest ih => simp [ih]

/-- Additive monoid homomorphism `Additive (CharSymbolQuot N) →+ ℕ` induced by `rank`. -/
def rankAddHom (N : ℕ) : Additive (CharSymbolQuot N) →+ ℕ where
  toFun x := rank (Additive.toMul x)
  map_zero' := rank_one N
  map_add' x y := rank_mul (Additive.toMul x) (Additive.toMul y)

/-- Explicit inverse of any rank-`0` characteristic symbol `C : CharSymbol N`. -/
def rankZeroInv {N : ℕ} (C : CharSymbol N) (hr : C.rank = 0) : CharSymbol N where
  size := []
  coupling := -(CouplingTensor.cast hr C.coupling)
  freq j := -(NatFreqTensor.cast (List.length_eq_zero_iff.mp hr) (C.freq j))
  init j := (TensorSpace.cast (List.length_eq_zero_iff.mp hr) (C.init j)).conj
  init_norm j := by simp [C.init_norm j]

end CharSymbolQuot

/-- Extensionality for an unshuffled characteristic-symbol product `C₁ * C₂ = D`. -/
theorem CharSymbol.ext_mul_eq {N : ℕ} {C₁ C₂ D : CharSymbol N}
    (hsize : C₁.size ++ C₂.size = D.size)
    (hc : ∀ i : Fin D.size.length → Bool,
      CouplingTensor.cast List.length_append.symm (fuseCoupling C₁.coupling C₂.coupling)
        (fun a ↦ i (Fin.cast (congrArg List.length hsize) a)) = D.coupling i)
    (hf : ∀ j (α β : TensorIdx D.size),
      (NatFreqTensor.fuseFreq (C₁.freq j) (C₂.freq j)).toMatrix
        (TensorIdx.cast hsize.symm α) (TensorIdx.cast hsize.symm β) = (D.freq j).toMatrix α β)
    (hi : ∀ j (α : TensorIdx D.size),
      (TensorSpace.tensorProd (C₁.init j) (C₂.init j)) (TensorIdx.cast hsize.symm α) =
        D.init j α) :
    C₁ * C₂ = D := by
  have hsize' : (C₁ * C₂).size = D.size := (CharSymbol.size_mul C₁ C₂).trans hsize
  have hidx : ∀ γ : TensorIdx D.size,
      TensorIdx.cast hsize'.symm γ = TensorIdx.cast hsize.symm γ := fun _ ↦ TensorIdx.ext rfl
  refine CharSymbol.ext hsize' ?_ (fun j ↦ ?_) (fun j ↦ ?_)
  · ext i
    rw [CouplingTensor.cast_apply, CharSymbol.coupling_mul C₁ C₂]
    have harg : (fun a : Fin (C₁ * C₂).size.length ↦ i (Fin.cast (congrArg List.length hsize') a)) =
        (fun a : Fin (C₁.size ++ C₂.size).length ↦ i (Fin.cast (congrArg List.length hsize) a)) :=
      funext fun a ↦ congrArg i (Fin.ext rfl)
    exact (congrArg _ harg).trans (hc i)
  · ext α β
    rw [NatFreqTensor.cast_toMatrix, CharSymbol.freq_mul C₁ C₂ j, hidx α, hidx β]
    exact hf j α β
  · ext α
    rw [TensorSpace.cast_apply, CharSymbol.init_mul C₁ C₂ j, hidx α]
    exact hi j α

namespace CharSymbolQuot

theorem mul_rankZeroInv {N : ℕ} (C : CharSymbol N) (hr : C.rank = 0) :
    C * rankZeroInv C hr = 1 := by
  have hs : C.size = [] := List.length_eq_zero_iff.mp (CharSymbol.rank_def C ▸ hr)
  have hsub : ∀ a b : TensorIdx C.size, a = b := fun a b ↦
    TensorIdx.ext ((List.length_eq_zero_iff.mp (a.length_val.trans (by simp [hs]))).trans
      (List.length_eq_zero_iff.mp (b.length_val.trans (by simp [hs]))).symm)
  have hsize : C.size ++ (rankZeroInv C hr).size = (1 : CharSymbol N).size := by
    simp [hs, rankZeroInv]
  refine CharSymbol.ext_mul_eq hsize (fun i ↦ ?_) (fun j α β ↦ ?_) (fun j α ↦ ?_)
  · have h0 : ∀ g : Fin (rankZeroInv C hr).size.length → Bool,
        g = onesVec (rankZeroInv C hr).size.length :=
      fun g ↦ funext fun b ↦ Fin.elim0 b
    have hC0 : ∀ g : Fin C.size.length → Bool, g = onesVec C.size.length :=
      fun g ↦ funext fun a ↦ Fin.elim0 (Fin.cast hr a)
    have hc1 : (1 : CharSymbol N).coupling i = 0 := rfl
    rw [CouplingTensor.cast_apply, fuseCoupling_eq_kronecker, hc1]
    simp only [h0, hC0, ↓reduceIte]
    change C.coupling (onesVec C.size.length) +
      (-(CouplingTensor.cast hr C.coupling)) (fun _ ↦ true) = 0
    have hnegK : (-(CouplingTensor.cast hr C.coupling)) (fun _ ↦ true) =
        -(C.coupling (onesVec C.size.length)) := rfl
    rw [hnegK, add_neg_cancel]
  · have hsub0 : ∀ x y : TensorIdx (rankZeroInv C hr).size, x = y := fun x y ↦
      TensorIdx.ext ((List.length_eq_zero_iff.mp x.length_val).trans
        (List.length_eq_zero_iff.mp y.length_val).symm)
    have hf1 : ((1 : CharSymbol N).freq j).toMatrix α β = 0 := rfl
    rw [NatFreqTensor.fuseFreq_def, hf1]
    have h1 : ((TensorIdx.appendEquiv C.size (rankZeroInv C hr).size).symm
        (TensorIdx.cast hsize.symm α)).2 =
        ((TensorIdx.appendEquiv C.size (rankZeroInv C hr).size).symm
          (TensorIdx.cast hsize.symm β)).2 := hsub0 _ _
    have h2 : ((TensorIdx.appendEquiv C.size (rankZeroInv C hr).size).symm
        (TensorIdx.cast hsize.symm α)).1 =
        ((TensorIdx.appendEquiv C.size (rankZeroInv C hr).size).symm
          (TensorIdx.cast hsize.symm β)).1 := hsub _ _
    simp only [h1, h2, ↓reduceIte]
    have hneg : ((rankZeroInv C hr).freq j).toMatrix
        ((TensorIdx.appendEquiv C.size (rankZeroInv C hr).size).symm
          (TensorIdx.cast hsize.symm β)).2
        ((TensorIdx.appendEquiv C.size (rankZeroInv C hr).size).symm
          (TensorIdx.cast hsize.symm β)).2 =
        -(NatFreqTensor.cast (List.length_eq_zero_iff.mp hr) (C.freq j)).toMatrix
          ((TensorIdx.appendEquiv C.size (rankZeroInv C hr).size).symm
            (TensorIdx.cast hsize.symm β)).2
          ((TensorIdx.appendEquiv C.size (rankZeroInv C hr).size).symm
            (TensorIdx.cast hsize.symm β)).2 := rfl
    have hcastA : ∀ u v : TensorIdx (rankZeroInv C hr).size,
        (NatFreqTensor.cast (List.length_eq_zero_iff.mp hr) (C.freq j)).toMatrix u v =
          (C.freq j).toMatrix (TensorIdx.cast (List.length_eq_zero_iff.mp hr).symm u)
            (TensorIdx.cast (List.length_eq_zero_iff.mp hr).symm v) := fun _ _ ↦ rfl
    rw [hneg, hcastA]
    have ha := hsub ((TensorIdx.appendEquiv C.size (rankZeroInv C hr).size).symm
        (TensorIdx.cast hsize.symm β)).1 (TensorIdx.cast (List.length_eq_zero_iff.mp hr).symm
          ((TensorIdx.appendEquiv C.size (rankZeroInv C hr).size).symm
            (TensorIdx.cast hsize.symm β)).2)
    rw [ha, add_neg_cancel]
  · have hi1 : (1 : CharSymbol N).init j α = 1 := rfl
    rw [TensorSpace.tensorProd_apply, hi1]
    let u := ((TensorIdx.appendEquiv C.size (rankZeroInv C hr).size).symm
      (TensorIdx.cast hsize.symm α)).1
    let v := ((TensorIdx.appendEquiv C.size (rankZeroInv C hr).size).symm
      (TensorIdx.cast hsize.symm α)).2
    have hconj : ((rankZeroInv C hr).init j) v =
        star (C.init j (TensorIdx.cast (List.length_eq_zero_iff.mp hr).symm v)) := rfl
    change C.init j u * ((rankZeroInv C hr).init j) v = 1
    rw [hconj, Complex.star_def]
    have huv : u = TensorIdx.cast (List.length_eq_zero_iff.mp hr).symm v := hsub _ _
    rw [huv]
    have hnorm : Complex.normSq (C.init j
        (TensorIdx.cast (List.length_eq_zero_iff.mp hr).symm v)) = 1 := by
      have hn := C.init_norm j
      have huniq : ∑ x : TensorIdx C.size, ‖C.init j x‖ ^ 2 =
          ‖C.init j (TensorIdx.cast (List.length_eq_zero_iff.mp hr).symm v)‖ ^ 2 := by
        rw [Finset.sum_eq_single (TensorIdx.cast (List.length_eq_zero_iff.mp hr).symm v)]
        · intro b _ hb; exact absurd (hsub b _) hb
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [EuclideanSpace.norm_eq, huniq, Real.sqrt_sq (norm_nonneg _)] at hn
      rw [Complex.normSq_eq_norm_sq, hn]; norm_num
    rw [Complex.mul_conj, hnorm]; norm_num

/-- Characterization of units in `CharSymbolQuot N`: `IsUnit x ↔ x.rank = 0`. -/
theorem isUnit_iff_rank_eq_zero {N : ℕ} (x : CharSymbolQuot N) : IsUnit x ↔ rank x = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h := congrArg rank u.mul_inv; simp only [rank_mul, rank_one] at h; omega
  · refine Quotient.inductionOn x fun C hC ↦ ?_
    have h1 : mk C * mk (rankZeroInv C hC) = 1 := by rw [← mk_mul, mul_rankZeroInv C hC, mk_one]
    exact ⟨⟨mk C, mk (rankZeroInv C hC), h1, mul_comm (mk (rankZeroInv C hC)) (mk C) ▸ h1⟩, rfl⟩

end CharSymbolQuot

/-- Explicit inverse identity for the Kuramoto characteristic symbol (Section 5.6 remark). -/
theorem kuramotoCharSymbol_mul_inv {N : ℕ} (κ : ℝ) (ν θ₀ : Fin N → ℝ) :
    kuramotoCharSymbol κ ν θ₀ * kuramotoCharSymbol (-κ) (-ν) (-θ₀) = 1 := by
  have hsize : (kuramotoCharSymbol κ ν θ₀).size ++ (kuramotoCharSymbol (-κ) (-ν) (-θ₀)).size =
      (1 : CharSymbol N).size := rfl
  refine CharSymbol.ext_mul_eq hsize (fun i ↦ ?_) (fun j α β ↦ ?_) (fun j α ↦ ?_)
  · have hc1 : (1 : CharSymbol N).coupling i = 0 := rfl
    rw [CouplingTensor.cast_apply, fuseCoupling_eq_kronecker, hc1]
    have h0 : ∀ g : Fin (kuramotoCharSymbol κ ν θ₀).size.length → Bool,
        g = onesVec (kuramotoCharSymbol κ ν θ₀).size.length :=
      fun g ↦ funext fun a ↦ Fin.elim0 a
    have h0' : ∀ g : Fin (kuramotoCharSymbol (-κ) (-ν) (-θ₀)).size.length → Bool,
        g = onesVec (kuramotoCharSymbol (-κ) (-ν) (-θ₀)).size.length :=
      fun g ↦ funext fun a ↦ Fin.elim0 a
    simp only [h0, h0', ↓reduceIte]
    have hk1 : ∀ g, (kuramotoCharSymbol κ ν θ₀).coupling g = κ / 2 := fun _ ↦ rfl
    have hk2 : ∀ g, (kuramotoCharSymbol (-κ) (-ν) (-θ₀)).coupling g = (-κ) / 2 := fun _ ↦ rfl
    rw [hk1, hk2]; ring
  · have hsub1 : ∀ x y : TensorIdx (kuramotoCharSymbol κ ν θ₀).size, x = y := fun x y ↦
      TensorIdx.ext ((List.length_eq_zero_iff.mp x.length_val).trans
        (List.length_eq_zero_iff.mp y.length_val).symm)
    have hsub2 : ∀ x y : TensorIdx (kuramotoCharSymbol (-κ) (-ν) (-θ₀)).size, x = y := fun x y ↦
      TensorIdx.ext ((List.length_eq_zero_iff.mp x.length_val).trans
        (List.length_eq_zero_iff.mp y.length_val).symm)
    have hf1 : ((1 : CharSymbol N).freq j).toMatrix α β = 0 := rfl
    rw [NatFreqTensor.fuseFreq_def, hf1]
    have h1 : ((TensorIdx.appendEquiv (kuramotoCharSymbol κ ν θ₀).size
        (kuramotoCharSymbol (-κ) (-ν) (-θ₀)).size).symm (TensorIdx.cast hsize.symm α)).2 =
        ((TensorIdx.appendEquiv (kuramotoCharSymbol κ ν θ₀).size
          (kuramotoCharSymbol (-κ) (-ν) (-θ₀)).size).symm (TensorIdx.cast hsize.symm β)).2 :=
      hsub2 _ _
    have h2 : ((TensorIdx.appendEquiv (kuramotoCharSymbol κ ν θ₀).size
        (kuramotoCharSymbol (-κ) (-ν) (-θ₀)).size).symm (TensorIdx.cast hsize.symm α)).1 =
        ((TensorIdx.appendEquiv (kuramotoCharSymbol κ ν θ₀).size
          (kuramotoCharSymbol (-κ) (-ν) (-θ₀)).size).symm (TensorIdx.cast hsize.symm β)).1 :=
      hsub1 _ _
    simp only [h1, h2, ↓reduceIte]
    have hk1 : ∀ u v, ((kuramotoCharSymbol κ ν θ₀).freq j).toMatrix u v =
        Complex.I * (ν j : ℂ) := fun _ _ ↦ rfl
    have hk2 : ∀ u v, ((kuramotoCharSymbol (-κ) (-ν) (-θ₀)).freq j).toMatrix u v =
        Complex.I * ((-ν j : ℝ) : ℂ) := fun _ _ ↦ rfl
    rw [hk1, hk2]; push_cast; ring
  · have hi1 : (1 : CharSymbol N).init j α = 1 := rfl
    rw [TensorSpace.tensorProd_apply, hi1]
    have hk1 : ∀ u, (kuramotoCharSymbol κ ν θ₀).init j u =
        Complex.exp (Complex.I * (θ₀ j : ℂ)) := fun _ ↦ rfl
    have hk2 : ∀ v, (kuramotoCharSymbol (-κ) (-ν) (-θ₀)).init j v =
        Complex.exp (Complex.I * ((-θ₀ j : ℝ) : ℂ)) := fun _ ↦ rfl
    have hexp : Complex.I * (θ₀ j : ℂ) + Complex.I * ((-θ₀ j : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [hk1, hk2, ← Complex.exp_add, hexp, Complex.exp_zero]

/-- Every Kuramoto characteristic symbol class is a unit in `CharSymbolQuot N`. -/
theorem isUnit_kuramotoCharSymbol {N : ℕ} (κ : ℝ) (ν θ₀ : Fin N → ℝ) :
    IsUnit (CharSymbolQuot.mk (kuramotoCharSymbol κ ν θ₀)) :=
  (CharSymbolQuot.isUnit_iff_rank_eq_zero _).mpr rfl

/-- Prime element in a commutative monoid without zero (Definition 5.1(4)). -/
def IsMonoidPrime {M : Type*} [CommMonoid M] (p : M) : Prop :=
  ¬IsUnit p ∧ ∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b

theorem IsMonoidPrime.not_isUnit {M : Type*} [CommMonoid M] {p : M} (hp : IsMonoidPrime p) :
    ¬IsUnit p := hp.1
theorem IsMonoidPrime.dvd_or_dvd {M : Type*} [CommMonoid M] {p a b : M} (hp : IsMonoidPrime p)
    (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := hp.2 a b h

theorem IsMonoidPrime.dvd_of_dvd_listProd {M : Type*} [CommMonoid M] {p : M}
    (hp : IsMonoidPrime p) {L : List M} (h : p ∣ L.prod) : ∃ q ∈ L, p ∣ q := by
  induction L with
  | nil => rw [List.prod_nil] at h; exact absurd (isUnit_of_dvd_one h) hp.not_isUnit
  | cons q rest ih =>
    rw [List.prod_cons] at h
    rcases hp.dvd_or_dvd h with hq | hrest
    · exact ⟨q, List.mem_cons_self, hq⟩
    · obtain ⟨r, hr_mem, hr_dvd⟩ := ih hrest; exact ⟨r, List.mem_cons_of_mem q hr_mem, hr_dvd⟩

private lemma forall₂_append_pair {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α}
    {r₁ r₂ : List β} (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with | nil => exact h₂ | cons hab _ ih => exact .cons hab ih

/-- General unique prime factorization up to permutation and `Associated` for any commutative
monoid satisfying cancellation up to units (`a * b = a * c → Associated b c`). -/
theorem perm_forall₂_associated_of_associated_prod {M : Type*} [CommMonoid M]
    (hcancel : ∀ a b c : M, a * b = a * c → Associated b c)
    {L₁ L₂ : List M} (h₁ : ∀ p ∈ L₁, IsMonoidPrime p) (h₂ : ∀ q ∈ L₂, IsMonoidPrime q)
    (hprod : Associated L₁.prod L₂.prod) :
    L₁.length = L₂.length ∧ ∃ L₁' : List M, L₁'.Perm L₁ ∧ List.Forall₂ Associated L₁' L₂ := by
  have hcancel_assoc : ∀ a b c : M, Associated (a * b) (a * c) → Associated b c := by
    rintro a b c ⟨u, hu⟩
    exact associated_mul_unit_left_iff.mp (hcancel a (b * u) c (by simpa [mul_assoc] using hu))
  have hprime_assoc : ∀ {p q : M}, IsMonoidPrime p → IsMonoidPrime q → p ∣ q →
      Associated p q := by
    intro p q hp hq ⟨c, hqc⟩
    rcases hq.dvd_or_dvd (a := p) (b := c) ⟨1, by rw [hqc, mul_one]⟩ with ⟨d, hpd⟩ | ⟨d, hcd⟩
    · have hc_unit : IsUnit c := by
        have hp_eq : p * 1 = p * (c * d) := by rw [mul_one, ← mul_assoc, ← hqc]; exact hpd
        exact isUnit_of_mul_isUnit_left
          (associated_one_iff_isUnit.mp (hcancel p 1 (c * d) hp_eq).symm)
      rw [hqc]; exact associated_mul_unit_right p c hc_unit
    · have hq_eq : q * 1 = q * (p * d) := by rw [mul_one, mul_left_comm, ← hcd]; exact hqc
      exact absurd (isUnit_of_mul_isUnit_left
        (associated_one_iff_isUnit.mp (hcancel q 1 (p * d) hq_eq).symm)) hp.not_isUnit
  suffices hmain : ∀ L₁ L₂ : List M, (∀ p ∈ L₁, IsMonoidPrime p) → (∀ q ∈ L₂, IsMonoidPrime q) →
      Associated L₁.prod L₂.prod → ∃ L₁' : List M, L₁'.Perm L₁ ∧ List.Forall₂ Associated L₁' L₂ by
    obtain ⟨L₁', hperm, hfa⟩ := hmain L₁ L₂ h₁ h₂ hprod
    exact ⟨hperm.length_eq.symm.trans hfa.length_eq, L₁', hperm, hfa⟩
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ _ h₂ hprod
    cases L₂ with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons q rest =>
      rw [List.prod_nil, List.prod_cons] at hprod
      exact absurd (isUnit_of_mul_isUnit_left (associated_one_iff_isUnit.mp hprod.symm))
        (h₂ q List.mem_cons_self).not_isUnit
  | cons p rest₁ ih =>
    intro L₂ h₁ h₂ hprod
    have hp : IsMonoidPrime p := h₁ p List.mem_cons_self
    have hrest₁ : ∀ r ∈ rest₁, IsMonoidPrime r := fun r hr ↦ h₁ r (List.mem_cons_of_mem p hr)
    have hdvd : p ∣ L₂.prod := by
      obtain ⟨u, hu⟩ := hprod; exact ⟨rest₁.prod * u, by rw [← hu, List.prod_cons, mul_assoc]⟩
    obtain ⟨q, hq_mem, hq_dvd⟩ := hp.dvd_of_dvd_listProd hdvd
    have hpq : Associated p q := hprime_assoc hp (h₂ q hq_mem) hq_dvd
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hq_mem
    have h₂' : ∀ r ∈ pre ++ post, IsMonoidPrime r := fun r hr ↦
      h₂ r (by simp only [List.mem_append] at hr ⊢; exact
        hr.elim Or.inl fun hpost ↦ Or.inr (List.mem_cons_of_mem q hpost))
    have hprod' : Associated (p * rest₁.prod) (q * (pre ++ post).prod) := by
      have hcomm : (pre ++ q :: post).prod = q * (pre ++ post).prod := by
        simp [List.prod_append, List.prod_cons, mul_left_comm]
      simpa [List.prod_cons, hcomm] using hprod
    obtain ⟨rest₁', hperm_rest, hfa_rest⟩ :=
      ih (pre ++ post) hrest₁ h₂' (hcancel_assoc p _ _ (hprod'.trans (hpq.symm.mul_right _)))
    have hfa_pre : List.Forall₂ Associated (rest₁'.take pre.length) pre := by
      have h1 := List.forall₂_take pre.length hfa_rest; rwa [List.take_left' rfl] at h1
    have hfa_post : List.Forall₂ Associated (rest₁'.drop pre.length) post := by
      have h1 := List.forall₂_drop pre.length hfa_rest; rwa [List.drop_left' rfl] at h1
    refine ⟨rest₁'.take pre.length ++ p :: rest₁'.drop pre.length, ?_,
      forall₂_append_pair hfa_pre (List.Forall₂.cons hpq hfa_post)⟩
    have hm : (rest₁'.take pre.length ++ p :: rest₁'.drop pre.length).Perm (p :: rest₁') := by
      have h := List.perm_middle (a := p) (l₁ := rest₁'.take pre.length)
        (l₂ := rest₁'.drop pre.length)
      rwa [List.take_append_drop] at h
    exact hm.trans (List.Perm.cons p hperm_rest)

/-- Johnson's Lemma 5.5: unique prime factorization in any commutative
cancellative monoid. -/
theorem johnson_unique_prime_factorization {M : Type*} [CommMonoid M] [IsCancelMul M]
    {L₁ L₂ : List M} (h₁ : ∀ p ∈ L₁, IsMonoidPrime p) (h₂ : ∀ q ∈ L₂, IsMonoidPrime q)
    (hprod : L₁.prod = L₂.prod) :
    L₁.length = L₂.length ∧ ∃ L₁' : List M, L₁'.Perm L₁ ∧ List.Forall₂ Associated L₁' L₂ :=
  perm_forall₂_associated_of_associated_prod
    (fun _ _ _ h ↦ Associated.of_eq (mul_left_cancel h)) h₁ h₂ (Associated.of_eq hprod)

private def bellInit : TensorSpace [2, 2] :=
  WithLp.toLp 2 fun α : TensorIdx [2, 2] ↦
    let p := TensorIdx.prodFinEquiv 2 2 α
    if p = (0, 1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    else if p = (1, 0) then (-((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

private lemma norm_bellInit : ‖bellInit‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ α : TensorIdx [2, 2], ‖bellInit α‖ ^ 2 =
      ∑ p : Fin 2 × Fin 2, ‖if p = (0, 1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else if p = (1, 0) then (-((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 :=
    Fintype.sum_equiv (TensorIdx.prodFinEquiv 2 2) _ _ fun α ↦ by simp [bellInit]
  rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [norm_neg]; norm_num

private def unitVec0 : TensorSpace [2] :=
  WithLp.toLp 2 fun α : TensorIdx [2] ↦ if TensorIdx.finEquiv 2 α = 0 then (1 : ℂ) else 0

private lemma norm_unitVec0 : ‖unitVec0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ α : TensorIdx [2], ‖unitVec0 α‖ ^ 2 =
      ∑ i : Fin 2, ‖if i = 0 then (1 : ℂ) else 0‖ ^ 2 :=
    Fintype.sum_equiv (TensorIdx.finEquiv 2) _ _ fun α ↦ by simp [unitVec0]
  rw [hsum, Fin.sum_univ_two]; simp

/-- Counterexample showing `CharSymbolQuot 1` is not cancellative (`¬ IsCancelMul`):
a rank-2 antisymmetric Bell state flips sign under swapping its two indices, absorbing `-1`
from a rank-1 factor whose permutation group is trivial. -/
theorem charSymbolQuot_not_isCancelMul : ¬ IsCancelMul (CharSymbolQuot 1) := by
  let A : CharSymbol 1 :=
    { size := [2, 2], coupling := 0, freq := 0,
      init := fun _ ↦ bellInit, init_norm := fun _ ↦ norm_bellInit }
  let B : CharSymbol 1 :=
    { size := [2], coupling := 0, freq := 0,
      init := fun _ ↦ unitVec0, init_norm := fun _ ↦ norm_unitVec0 }
  let C : CharSymbol 1 :=
    { size := [2], coupling := 0, freq := 0,
      init := fun _ ↦ -unitVec0, init_norm := fun _ ↦ by simpa using norm_unitVec0 }
  let σ : Equiv.Perm (Fin ([2, 2] ++ [2]).length) :=
    permCast (by decide) (Equiv.swap (0 : Fin 3) 1)
  have hsz : shuffleSize ([2, 2] ++ [2]) σ = [2, 2] ++ [2] := by decide
  have heq_sym : (A * B).shuffle (permCast rfl σ) = A * C := by
    refine CharSymbol.ext_shuffle_mul_prod σ
      (by ext a; simp only [permCast_apply, Fin.val_cast]; rfl)
      hsz (fun i ↦ ?_) (fun j α β ↦ ?_) (fun j γ ↦ ?_)
    · rw [CouplingTensor.cast_apply, CouplingTensor.cast_apply, fuseCoupling_eq_kronecker,
        fuseCoupling_eq_kronecker]
      have hA : ∀ g, A.coupling g = 0 := fun _ ↦ rfl
      have hB : ∀ g, B.coupling g = 0 := fun _ ↦ rfl
      have hC : ∀ g, C.coupling g = 0 := fun _ ↦ rfl
      simp only [hA, hB, hC]; split_ifs <;> ring
    · rw [NatFreqTensor.fuseFreq_def, NatFreqTensor.fuseFreq_def]
      have hA : ∀ u v, (A.freq j).toMatrix u v = 0 := fun _ _ ↦ rfl
      have hB : ∀ u v, (B.freq j).toMatrix u v = 0 := fun _ _ ↦ rfl
      have hC : ∀ u v, (C.freq j).toMatrix u v = 0 := fun _ _ ↦ rfl
      simp only [hA, hB, hC]; split_ifs <;> ring
    · obtain ⟨⟨α, β⟩, hγ⟩ := (TensorIdx.appendEquiv [2, 2] [2]).surjective
        (TensorIdx.cast hsz.symm γ)
      obtain ⟨⟨i₀, i₁⟩, rfl⟩ := (TensorIdx.prodFinEquiv 2 2).symm.surjective α
      obtain ⟨b₀, rfl⟩ := (TensorIdx.finEquiv 2).symm.surjective β
      have hγval : (TensorIdx.cast hsz.symm γ).1 = [i₀.1, i₁.1, b₀.1] := by
        rw [← hγ]; rfl
      have hrhs : (TensorIdx.appendEquiv [2, 2] [2]
          ((TensorIdx.prodFinEquiv 2 2).symm (i₁, i₀), (TensorIdx.finEquiv 2).symm b₀)).1 =
          [i₁.1, i₀.1, b₀.1] := rfl
      have hsym : (TensorIdx.shuffle σ).symm (TensorIdx.cast hsz.symm γ) =
          TensorIdx.appendEquiv [2, 2] [2]
            ((TensorIdx.prodFinEquiv 2 2).symm (i₁, i₀), (TensorIdx.finEquiv 2).symm b₀) := by
        apply TensorIdx.ext_getElem; intro r
        rw [TensorIdx.shuffle_symm_getElem (hi := r.2)]
        simp_rw [hγval, hrhs]
        fin_cases r <;> simp [σ, Equiv.swap_apply_def]
      have hγ' : γ = TensorIdx.appendEquiv [2, 2] [2]
          ((TensorIdx.prodFinEquiv 2 2).symm (i₀, i₁), (TensorIdx.finEquiv 2).symm b₀) := by
        rw [hγ]; exact TensorIdx.ext rfl
      have hAi : A.init j = bellInit := rfl
      have hBi : B.init j = unitVec0 := rfl
      have hCi : C.init j = -unitVec0 := rfl
      rw [hsym, hγ']
      change (TensorSpace.tensorProd (A.init j) (B.init j))
          (TensorIdx.appendEquiv A.size B.size ((TensorIdx.prodFinEquiv 2 2).symm (i₁, i₀),
            (TensorIdx.finEquiv 2).symm b₀)) =
        (TensorSpace.tensorProd (A.init j) (C.init j))
          (TensorIdx.appendEquiv A.size C.size ((TensorIdx.prodFinEquiv 2 2).symm (i₀, i₁),
            (TensorIdx.finEquiv 2).symm b₀))
      simp only [TensorSpace.tensorProd_apply_appendEquiv, hAi, hBi, hCi, PiLp.neg_apply,
        bellInit, Equiv.apply_symm_apply]
      fin_cases i₀ <;> fin_cases i₁ <;> simp [mul_neg, neg_mul]
  have heq : CharSymbolQuot.mk A * CharSymbolQuot.mk B =
      CharSymbolQuot.mk A * CharSymbolQuot.mk C := by
    rw [← CharSymbolQuot.mk_mul, ← CharSymbolQuot.mk_mul]; exact Quotient.sound ⟨_, heq_sym⟩
  have hne : CharSymbolQuot.mk B ≠ CharSymbolQuot.mk C := by
    intro h; obtain ⟨τ, hτ⟩ := (CharSymbolQuot.mk_eq_iff B C).mp h
    have hτ1 : τ = 1 := Equiv.ext fun x ↦ Fin.ext (by
      change (τ x).1 = x.1; have h1 : (τ x).1 < 1 := (τ x).2; have h2 : x.1 < 1 := x.2; omega)
    rw [hτ1, CharSymbol.shuffle_one] at hτ
    obtain ⟨hinit, _, _⟩ := CharSymbol.eq_cast_of_eq hτ
    have hpt := congrArg (fun X : TensorSpace C.size ↦ X ((TensorIdx.finEquiv 2).symm 0)) (hinit 0)
    simp [B, C, unitVec0] at hpt; norm_num at hpt
  intro hcancel
  exact hne (@mul_left_cancel _ _ hcancel.toIsLeftCancelMul _ _ _ heq)

end Papers.arxiv_2112_14272

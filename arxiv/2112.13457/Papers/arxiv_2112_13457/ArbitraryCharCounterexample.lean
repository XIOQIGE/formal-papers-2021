module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaisar Tulenbaev, Ualbai Umirbaev, Viktor
   Zhelyabin, "On the Lie-solvability of Novikov algebras", arXiv:2112.13457,
   https://arxiv.org/abs/2112.13457, DOI: https://doi.org/10.1142/s0219498823501177. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13457.IdentitiesAndIdeals
public import Papers.arxiv_2112_13457.CharZeroCounterexample
public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssociative.Semidirect
public import Mathlib.Algebra.Lie.Solvable

import Papers.arxiv_2112_13457.SolvableRightNilpotent
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Arbitrary-Characteristic Lie-Solvable Novikov Algebra with Non-Nilpotent Commutator Ideal

Formalization of Section 4 (lines 526–603) of Tulenbaev, Umirbaev, and Zhelyabin, *"On the
Lie-solvability of Novikov algebras"* (`arXiv:2112.13457`), under standard Lean axioms.

## Main declarations

- `WittDividedPower`, `wittDivBasis`, `wittDivBasis_mul`,
  `WittDividedPower.instLeftNovikovRing`, `WittDividedPower.instLeftNovikovAlgebra`,
  `wittDivEquivNovikovWitt`
- `divTwoSubalgebra`, `divSubBasisZero`, `divSubBasisOne`, `WittDivModule`,
  `wittDivModuleBasis`, `divLeftAct`, `divRightAct`, `DivSplitExt`
- `divCommSubalgebra`, `divCommSubalgebra_isTwoSidedIdeal`,
  `derivedSeries_one_eq_divCommSubalgebra`, `divSplitExt_derivedLength`,
  `divSplitExt_lie_isSolvable`, `divSplitExt_commSubalgebra_not_isNilpotent`,
  `divCommSubalgebra_rightPower_three`, `divSplitExt_comm_ideal_isRightNilpotent`,
  `divCommSubalgebra_eq_commSubalgebra`, `divSplitExt_comm_ideal_not_isNilpotent`

## Source correspondence

- `main.tex` (Section 4, lines 526–603):
  - `WittDividedPower`, `WittDividedPower.instLeftNovikovRing`, `wittDivEquivNovikovWitt` —
    divided-power Witt algebra `L` over an arbitrary commutative ring, unnamed lemma
    (`main.tex:545-547`), and characteristic-`0` isomorphism `L ≃ L₁` (`main.tex:541-543`).
  - `divTwoSubalgebra`, `WittDivModule`, `DivSplitExt` — split extension `N = R ⊕ M`
    (`main.tex:570-577`).
  - `divSplitExt_derivedLength`, `divSplitExt_lie_isSolvable`,
    `divSplitExt_commSubalgebra_not_isNilpotent`, `divSplitExt_comm_ideal_not_isNilpotent` —
    Proposition 2 (`main.tex:579-602`): over any field `K`, `N` is Lie-solvable of
    index `3` while its commutator ideal `[N, N]` is not nilpotent.

## Formalization Notes

- None.
-/

open scoped NonUnitalAlgEquiv

public section

namespace Papers.arxiv_2112_13457

/-! ### 1. The divided-power algebra `WittDividedPower R` -/

/-- Divided-power Witt algebra `L` over `R` on basis `E_{n - 1} = (1 / n!) x^n ∂`. -/
@[ext]
structure WittDividedPower (R : Type*) [Zero R] where
  /-- Wraps a finitely supported sequence `ℕ →₀ R`. -/
  ofFinsupp ::
  /-- Underlying coefficient sequence `ℕ →₀ R`. -/
  toFinsupp : ℕ →₀ R

namespace WittDividedPower
section RingInstances
variable {R : Type*} [CommRing R]

/-- Zero element of `WittDividedPower R`. -/
noncomputable instance instZero : Zero (WittDividedPower R) := ⟨⟨0⟩⟩
/-- Inhabited instance for `WittDividedPower R`. -/
noncomputable instance instInhabited : Inhabited (WittDividedPower R) := ⟨0⟩
/-- Addition on `WittDividedPower R`. -/
noncomputable instance instAdd : Add (WittDividedPower R) :=
  ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩
/-- Negation on `WittDividedPower R`. -/
noncomputable instance instNeg : Neg (WittDividedPower R) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩
/-- Subtraction on `WittDividedPower R`. -/
noncomputable instance instSub : Sub (WittDividedPower R) :=
  ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩
/-- Scalar multiplication on `WittDividedPower R`. -/
noncomputable instance instSMul : SMul R (WittDividedPower R) := ⟨fun s x ↦ ⟨s • x.toFinsupp⟩⟩
/-- Divided-power multiplication `E_{a-1} * E_{b-1} = binom(a+b-1, a) E_{a+b-2}`
(zero for `b = 0`). -/
noncomputable instance instMul : Mul (WittDividedPower R) where
  mul x y :=
    ⟨x.toFinsupp.sum fun a r ↦ y.toFinsupp.sum fun b s ↦
      if b = 0 then 0 else Finsupp.single (a + b - 1) (r * s * ((a + b - 1).choose a : R))⟩

@[simp, grind =] theorem zero_toFinsupp : (0 : WittDividedPower R).toFinsupp = 0 := by rfl
@[simp, grind =] theorem add_toFinsupp (x y : WittDividedPower R) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := by rfl
@[simp, grind =] theorem neg_toFinsupp (x : WittDividedPower R) :
    (-x).toFinsupp = -x.toFinsupp := by rfl
@[simp, grind =] theorem sub_toFinsupp (x y : WittDividedPower R) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := by rfl
@[simp, grind =] theorem smul_toFinsupp (s : R) (x : WittDividedPower R) :
    (s • x).toFinsupp = s • x.toFinsupp := by rfl
theorem toFinsupp_mul (x y : WittDividedPower R) :
    (x * y).toFinsupp = x.toFinsupp.sum fun a r ↦ y.toFinsupp.sum fun b s ↦
      if b = 0 then 0 else Finsupp.single (a + b - 1) (r * s * ((a + b - 1).choose a : R)) := by
  rfl

/-- Non-unital non-associative ring structure on `WittDividedPower R`. -/
noncomputable instance instNonUnitalNonAssocRing :
    NonUnitalNonAssocRing (WittDividedPower R) where
  add_assoc _ _ _ := (by ext; simp [add_assoc]); add_comm _ _ := (by ext; simp [add_comm])
  zero_add _ := (by ext; simp); add_zero _ := (by ext; simp)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := (by ext; simp); sub_eq_add_neg _ _ := (by ext; simp [sub_eq_add_neg])
  left_distrib x y z := WittDividedPower.ext <| by
    simp only [toFinsupp_mul, add_toFinsupp]; rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> simp) ?_
    exact fun _ _ _ ↦ by split_ifs <;> simp [mul_add, add_mul, Finsupp.single_add]
  right_distrib x y z := WittDividedPower.ext <| by
    simp only [toFinsupp_mul, add_toFinsupp]
    refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ ?_
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun _ _ ↦ by split_ifs <;> simp [add_mul, Finsupp.single_add]
  zero_mul x := (by ext; simp [toFinsupp_mul]); mul_zero x := (by ext; simp [toFinsupp_mul])

/-- `R`-module structure on `WittDividedPower R`. -/
noncomputable instance instModule : Module R (WittDividedPower R) where
  one_smul _ := (by ext; simp); zero_smul _ := (by ext; simp)
  mul_smul _ _ _ := (by ext; simp [mul_smul]); smul_zero _ := (by ext; simp)
  smul_add _ _ _ := (by ext; simp); add_smul _ _ _ := (by ext; simp [add_smul])

/-- `WittDividedPower R` is nontrivial whenever `R` is nontrivial. -/
noncomputable instance instNontrivial [Nontrivial R] : Nontrivial (WittDividedPower R) :=
  ⟨⟨⟨Finsupp.single 0 1⟩, 0, fun h ↦ one_ne_zero (α := R) <| by
    simpa using congrArg (fun x : WittDividedPower R ↦ x.toFinsupp 0) h⟩⟩

@[simp, grind =]
theorem toFinsupp_sum {ι : Type*} (s : Finset ι) (f : ι → WittDividedPower R) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp :=
  map_sum ({ toFun := toFinsupp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    WittDividedPower R →+ (ℕ →₀ R)) f s

/-- Left scalar associativity on `WittDividedPower R`. -/
noncomputable instance instIsScalarTower :
    IsScalarTower R (WittDividedPower R) (WittDividedPower R) where
  smul_assoc c x y := WittDividedPower.ext <| by
    change ((c • x) * y).toFinsupp = (c • (x * y)).toFinsupp
    simp only [toFinsupp_mul, smul_toFinsupp]
    rw [Finsupp.smul_sum, Finsupp.sum_smul_index' (fun _ ↦ by simp)]
    refine Finsupp.sum_congr fun _ _ ↦ ?_
    rw [Finsupp.smul_sum]; exact Finsupp.sum_congr fun _ _ ↦ by
      split_ifs <;> simp [Finsupp.smul_single, smul_eq_mul, mul_assoc]

/-- Right scalar commutativity on `WittDividedPower R`. -/
noncomputable instance instSMulCommClass :
    SMulCommClass R (WittDividedPower R) (WittDividedPower R) where
  smul_comm c x y := WittDividedPower.ext <| by
    change (c • (x * y)).toFinsupp = (x * (c • y)).toFinsupp
    simp only [toFinsupp_mul, smul_toFinsupp]; rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun _ _ ↦ ?_
    rw [Finsupp.smul_sum, Finsupp.sum_smul_index' (fun _ ↦ by split_ifs <;> simp)]
    exact Finsupp.sum_congr fun _ _ ↦ by
      split_ifs <;> simp [Finsupp.smul_single, smul_eq_mul, mul_left_comm, mul_assoc]

end RingInstances
end WittDividedPower

section WittDividedBasis

/-- Standard divided-power basis element `wittDivBasis R n` (`E_{n - 1} = (1 / n!) x^n ∂`). -/
noncomputable def wittDivBasis (R : Type*) [CommRing R] (n : ℕ) : WittDividedPower R :=
  ⟨Finsupp.single n 1⟩

theorem wittDivBasis_def (R : Type*) [CommRing R] (n : ℕ) :
    wittDivBasis R n = ⟨Finsupp.single n 1⟩ := by rfl
@[simp, grind =] theorem toFinsupp_wittDivBasis (R : Type*) [CommRing R] (n : ℕ) :
    (wittDivBasis R n).toFinsupp = Finsupp.single n 1 := by rfl

/-- Multiplication of basis elements in `WittDividedPower R`, guarded at `b = 0`. -/
@[simp, grind =]
theorem wittDivBasis_mul (R : Type*) [CommRing R] (a b : ℕ) :
    wittDivBasis R a * wittDivBasis R b =
      if b = 0 then 0 else ((a + b - 1).choose a : R) • wittDivBasis R (a + b - 1) := by
  apply WittDividedPower.ext
  rw [WittDividedPower.toFinsupp_mul, toFinsupp_wittDivBasis, toFinsupp_wittDivBasis,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by split_ifs <;> simp)]
  split_ifs <;> simp [Finsupp.smul_single]

/-- Each divided-power basis element `wittDivBasis R n` is nonzero over a nontrivial ring. -/
theorem wittDivBasis_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    wittDivBasis R n ≠ 0 := fun h ↦ one_ne_zero (α := R) <| by
  simpa using congrArg (fun x : WittDividedPower R ↦ x.toFinsupp n) h

/-- Support expansion of an element of `WittDividedPower R` in the divided-power basis. -/
theorem eq_sum_support_wittDivBasis {R : Type*} [CommRing R] (x : WittDividedPower R) :
    x = ∑ n ∈ x.toFinsupp.support, x.toFinsupp n • wittDivBasis R n :=
  WittDividedPower.ext <| by
    rw [WittDividedPower.toFinsupp_sum]
    simpa [Finsupp.sum, Finsupp.smul_single] using (Finsupp.sum_single x.toFinsupp).symm

/-- Right multiplication by `E_{-1} = wittDivBasis R 0` annihilates `WittDividedPower R`. -/
theorem mul_wittDivBasis_zero {R : Type*} [CommRing R] (x : WittDividedPower R) :
    x * wittDivBasis R 0 = 0 := by
  rw [eq_sum_support_wittDivBasis x, Finset.sum_mul]
  exact Finset.sum_eq_zero fun _ _ ↦ by simp [smul_mul_assoc]

end WittDividedBasis

/-! ### 2. Unnamed Novikov lemma (`main.tex` lines 545–566) -/

section NovikovProof

private lemma choose_div_factorial_field {K : Type*} [Field K] [CharZero K] (a k : ℕ) :
    ((a + k).choose a : K) * ((a + k).factorial : K)⁻¹ =
      (a.factorial : K)⁻¹ * ((k + 1).factorial : K)⁻¹ * (k + 1 : K) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial k a; rw [Nat.add_comm k a] at h
  have hfact : ((a + k).choose a : K) * (a.factorial : K) * (k.factorial : K) =
      ((a + k).factorial : K) := by exact_mod_cast (by linarith : _ = (a + k).factorial)
  have hne (m : ℕ) : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hksucc : (k + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have ha := hne a; have hk := hne k; have hak := hne (a + k); have hk1 := hne (k + 1)
  field_simp; rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  linear_combination (k + 1 : K) * hfact

private lemma mem_span_wittDivBasis {R : Type*} [CommRing R] (x : WittDividedPower R) :
    x ∈ Submodule.span R (Set.range (wittDivBasis R)) := by
  rw [eq_sum_support_wittDivBasis x]
  exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

private lemma map_mul_of_basis {R M A : Type*} [CommRing R] [CommRing M]
    [NonUnitalNonAssocRing A] [Module M A] [IsScalarTower M A A] [SMulCommClass M A A]
    (φ : R →+* M) (f : WittDividedPower R →+ A) (hsmul : ∀ c u, f (c • u) = φ c • f u)
    (hbasis : ∀ a b, f (wittDivBasis R a * wittDivBasis R b) =
      f (wittDivBasis R a) * f (wittDivBasis R b)) (x y : WittDividedPower R) :
    f (x * y) = f x * f y := by
  induction mem_span_wittDivBasis x using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨a, rfl⟩
    induction mem_span_wittDivBasis y using Submodule.span_induction with
    | mem _ hy => rcases hy with ⟨b, rfl⟩; exact hbasis a b
    | zero => simp | add _ _ _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | smul _ _ _ h => simp only [mul_smul_comm, hsmul, h]
  | zero => simp | add _ _ _ _ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
  | smul _ _ _ h => simp only [smul_mul_assoc, hsmul, h]

private noncomputable def scaledWittMap {R K : Type*} [CommRing R] [Field K] (φ : R →+* K) :
    WittDividedPower R →+ NovikovWitt K where
  toFun x := x.toFinsupp.sum fun n r ↦ (φ r * (n.factorial : K)⁻¹) • wittBasis K n
  map_zero' := by simp
  map_add' x y := by
    simp only [WittDividedPower.add_toFinsupp]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by simp [add_mul, add_smul]

private lemma scaledWittMap_basis {R K : Type*} [CommRing R] [Field K] (φ : R →+* K) (n : ℕ) :
    scaledWittMap φ (wittDivBasis R n) = ((n.factorial : K)⁻¹) • wittBasis K n := by
  dsimp [scaledWittMap]; rw [toFinsupp_wittDivBasis, Finsupp.sum_single_index (by simp)]; simp

private lemma scaledWittMap_smul {R K : Type*} [CommRing R] [Field K] (φ : R →+* K)
    (c : R) (x : WittDividedPower R) : scaledWittMap φ (c • x) = φ c • scaledWittMap φ x := by
  dsimp [scaledWittMap]
  rw [WittDividedPower.smul_toFinsupp, Finsupp.smul_sum,
    Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  exact Finsupp.sum_congr fun _ _ ↦ by simp [smul_eq_mul, smul_smul, mul_assoc]

private lemma scaledWittMap_coeff {R K : Type*} [CommRing R] [Field K] (φ : R →+* K)
    (x : WittDividedPower R) (n : ℕ) :
    (GelfandDorfman.toGelfandDorfman (scaledWittMap φ x)).coeff n =
      φ (x.toFinsupp n) * (n.factorial : K)⁻¹ := by
  let g : NovikovWitt K →ₗ[K] K :=
    (Polynomial.lcoeff K n).comp GelfandDorfman.toGelfandDorfman.toLinearMap
  change g (∑ m ∈ x.toFinsupp.support,
    (φ (x.toFinsupp m) * (m.factorial : K)⁻¹) • wittBasis K m) = _
  rw [map_sum]; simp only [g, map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Polynomial.lcoeff_apply, toGelfandDorfman_wittBasis, Polynomial.coeff_X_pow, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with hn <;> [rfl; simp [Finsupp.notMem_support_iff.mp hn]]

private lemma scaledWittMap_mul {R K : Type*} [CommRing R] [Field K] [CharZero K] (φ : R →+* K)
    (x y : WittDividedPower R) :
    scaledWittMap φ (x * y) = scaledWittMap φ x * scaledWittMap φ y := by
  refine map_mul_of_basis φ (scaledWittMap φ) (scaledWittMap_smul φ) (fun a b ↦ ?_) x y
  rw [wittDivBasis_mul, scaledWittMap_basis, scaledWittMap_basis]
  rcases b with _ | k
  · simp [smul_mul_assoc]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_succ_sub_one, scaledWittMap_smul,
      map_natCast, scaledWittMap_basis, smul_mul_assoc, mul_smul_comm, wittBasis_mul,
      ← Nat.cast_smul_eq_nsmul K, smul_smul, Nat.cast_add, Nat.cast_one]
    congr 1; rw [choose_div_factorial_field]; ring

/-- Canonical non-unital ring embedding `WittDividedPower ℤ →ₙ+* NovikovWitt ℚ` sending
`wittDivBasis ℤ n` (`E_{n - 1}`) to `(1 / n!) e_{n - 1}`. -/
noncomputable def wittDivEmbed : WittDividedPower ℤ →ₙ+* NovikovWitt ℚ where
  toFun := scaledWittMap (Int.castRingHom ℚ)
  map_zero' := map_zero _; map_add' := map_add _; map_mul' := scaledWittMap_mul _

@[simp, grind =]
theorem wittDivEmbed_wittDivBasis (n : ℕ) :
    wittDivEmbed (wittDivBasis ℤ n) = ((n.factorial : ℚ)⁻¹) • wittBasis ℚ n :=
  scaledWittMap_basis (Int.castRingHom ℚ) n

/-- The canonical rational scaling map `WittDividedPower ℤ →ₙ+* NovikovWitt ℚ` is injective. -/
theorem wittDivEmbed_injective : Function.Injective wittDivEmbed := fun x y hxy ↦ by
  suffices h0 : x - y = 0 from sub_eq_zero.mp h0
  apply WittDividedPower.ext; ext n
  have hc : (GelfandDorfman.toGelfandDorfman (wittDivEmbed (x - y))).coeff n = 0 := by
    rw [map_sub, hxy, sub_self, map_zero, Polynomial.coeff_zero]
  change (GelfandDorfman.toGelfandDorfman
    (scaledWittMap (Int.castRingHom ℚ) (x - y))).coeff n = _ at hc
  rw [scaledWittMap_coeff, mul_eq_zero] at hc
  exact Int.cast_eq_zero.mp (hc.resolve_right (by positivity))

private noncomputable instance WittDividedPower.instLeftNovikovRingInt :
    LeftNovikovRing (WittDividedPower ℤ) where
  assoc_symm' x y z := wittDivEmbed_injective <| by
    simp only [associator_apply, map_sub, map_mul]
    exact LeftPreLieRing.assoc_symm (wittDivEmbed x) (wittDivEmbed y) (wittDivEmbed z)
  mul_right_comm' x y z := wittDivEmbed_injective <| by
    simp only [map_mul]
    exact LeftNovikovRing.mul_right_comm (wittDivEmbed x) (wittDivEmbed y) (wittDivEmbed z)

private noncomputable def castPowerHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    WittDividedPower R →ₙ+* WittDividedPower S where
  toFun x := ⟨x.toFinsupp.mapRange φ (map_zero φ)⟩
  map_zero' := WittDividedPower.ext <| by simp
  map_add' _ _ := WittDividedPower.ext <| by simp [Finsupp.mapRange_add, map_add]
  map_mul' x y := by
    let f : WittDividedPower R →+ WittDividedPower S :=
      { toFun := fun u ↦ ⟨u.toFinsupp.mapRange φ (map_zero φ)⟩
        map_zero' := WittDividedPower.ext <| by simp
        map_add' := fun _ _ ↦ WittDividedPower.ext <| by simp [Finsupp.mapRange_add, map_add] }
    have hb (n : ℕ) : f (wittDivBasis R n) = wittDivBasis S n :=
      WittDividedPower.ext <| by simp [f, Finsupp.mapRange_single]
    have hs (c : R) (u : WittDividedPower R) : f (c • u) = φ c • f u :=
      WittDividedPower.ext <| by ext i; simp [f, map_mul]
    refine map_mul_of_basis φ f hs (fun a b ↦ ?_) x y
    rw [hb, hb, wittDivBasis_mul, wittDivBasis_mul]
    split_ifs <;> [exact map_zero f; rw [hs, hb, map_natCast]]

/-- Canonical base-change homomorphism `WittDividedPower ℤ →ₙ+* WittDividedPower R` for an
arbitrary commutative ring `R`. -/
noncomputable def wittDivCastHom (R : Type*) [CommRing R] :
    WittDividedPower ℤ →ₙ+* WittDividedPower R :=
  castPowerHom (Int.castRingHom R)

@[simp, grind =]
theorem wittDivCastHom_wittDivBasis (R : Type*) [CommRing R] (n : ℕ) :
    wittDivCastHom R (wittDivBasis ℤ n) = wittDivBasis R n := by
  apply WittDividedPower.ext
  change (wittDivBasis ℤ n).toFinsupp.mapRange (Int.castRingHom R) (map_zero _) = _
  simp [Finsupp.mapRange_single]

private lemma trilinear_eq_zero {R : Type*} [CommRing R]
    (T : WittDividedPower R → WittDividedPower R → WittDividedPower R → WittDividedPower R)
    (ha1 : ∀ x₁ x₂ y z, T (x₁ + x₂) y z = T x₁ y z + T x₂ y z)
    (ha2 : ∀ x y₁ y₂ z, T x (y₁ + y₂) z = T x y₁ z + T x y₂ z)
    (ha3 : ∀ x y z₁ z₂, T x y (z₁ + z₂) = T x y z₁ + T x y z₂)
    (hs1 : ∀ (c : R) x y z, T (c • x) y z = c • T x y z)
    (hs2 : ∀ (c : R) x y z, T x (c • y) z = c • T x y z)
    (hs3 : ∀ (c : R) x y z, T x y (c • z) = c • T x y z)
    (hb : ∀ a b c, T (wittDivBasis R a) (wittDivBasis R b) (wittDivBasis R c) = 0)
    (x y z : WittDividedPower R) : T x y z = 0 := by
  induction mem_span_wittDivBasis x using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨a, rfl⟩
    induction mem_span_wittDivBasis y using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨b, rfl⟩
      induction mem_span_wittDivBasis z using Submodule.span_induction with
      | mem _ hz => rcases hz with ⟨c, rfl⟩; exact hb a b c
      | zero => simpa using hs3 0 _ _ 0 | add _ _ _ _ h₁ h₂ => rw [ha3, h₁, h₂, add_zero]
      | smul _ _ _ h => rw [hs3, h, smul_zero]
    | zero => simpa using hs2 0 _ 0 z | add _ _ _ _ h₁ h₂ => rw [ha2, h₁, h₂, add_zero]
    | smul _ _ _ h => rw [hs2, h, smul_zero]
  | zero => simpa using hs1 0 0 y z | add _ _ _ _ h₁ h₂ => rw [ha1, h₁, h₂, add_zero]
  | smul _ _ _ h => rw [hs1, h, smul_zero]

/-- Over an arbitrary commutative ring `R`, `WittDividedPower R` is a left Novikov ring. -/
noncomputable instance WittDividedPower.instLeftNovikovRing (R : Type*) [CommRing R] :
    LeftNovikovRing (WittDividedPower R) where
  assoc_symm' x y z := by
    exact sub_eq_zero.mp <| trilinear_eq_zero (fun u v w ↦ associator u v w - associator v u w)
      (fun _ _ _ _ ↦ by simp only [associator_apply, add_mul, mul_add]; abel)
      (fun _ _ _ _ ↦ by simp only [associator_apply, add_mul, mul_add]; abel)
      (fun _ _ _ _ ↦ by simp only [associator_apply, mul_add]; abel)
      (fun _ _ _ _ ↦ by simp only [associator_apply, smul_mul_assoc, mul_smul_comm, smul_sub])
      (fun _ _ _ _ ↦ by simp only [associator_apply, smul_mul_assoc, mul_smul_comm, smul_sub])
      (fun _ _ _ _ ↦ by simp only [associator_apply, mul_smul_comm, smul_sub])
      (fun a b c ↦ sub_eq_zero.mpr <| by
        simpa only [associator_apply, map_sub, map_mul, wittDivCastHom_wittDivBasis] using
          congrArg (wittDivCastHom R)
            (LeftPreLieRing.assoc_symm (wittDivBasis ℤ a) (wittDivBasis ℤ b)
              (wittDivBasis ℤ c)))
      x y z
  mul_right_comm' x y z := by
    exact sub_eq_zero.mp <| trilinear_eq_zero (fun u v w ↦ (u * v) * w - (u * w) * v)
      (fun _ _ _ _ ↦ by simp only [add_mul]; abel)
      (fun _ _ _ _ ↦ by simp only [add_mul, mul_add]; abel)
      (fun _ _ _ _ ↦ by simp only [add_mul, mul_add]; abel)
      (fun _ _ _ _ ↦ by simp only [smul_mul_assoc, smul_sub])
      (fun _ _ _ _ ↦ by simp only [mul_smul_comm, smul_mul_assoc, smul_sub])
      (fun _ _ _ _ ↦ by simp only [mul_smul_comm, smul_mul_assoc, smul_sub])
      (fun a b c ↦ sub_eq_zero.mpr <| by
        simpa only [map_mul, wittDivCastHom_wittDivBasis] using congrArg (wittDivCastHom R)
          (LeftNovikovRing.mul_right_comm (wittDivBasis ℤ a) (wittDivBasis ℤ b)
            (wittDivBasis ℤ c)))
      x y z

/-- Over an arbitrary commutative ring `R`, `WittDividedPower R` is a left Novikov `R`-algebra. -/
noncomputable instance WittDividedPower.instLeftNovikovAlgebra (R : Type*) [CommRing R] :
    LeftNovikovAlgebra R (WittDividedPower R) where

private lemma coeff_invFun_toFinsupp {K : Type*} [Field K] (p : Polynomial K) (n : ℕ) :
    (∑ m ∈ p.support, (p.coeff m * (m.factorial : K)) • wittDivBasis K m).toFinsupp n =
      p.coeff n * (n.factorial : K) := by
  rw [WittDividedPower.toFinsupp_sum]
  change (Finsupp.applyAddHom (M := K) n) (∑ m ∈ p.support, _) = _
  rw [map_sum]; simp only [Finsupp.applyAddHom_apply, WittDividedPower.smul_toFinsupp,
    toFinsupp_wittDivBasis, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with hn <;> [rfl; simp [Polynomial.notMem_support_iff.mp hn]]

/-- Over a field `K` of characteristic zero, `WittDividedPower K` is isomorphic as a non-unital
`K`-algebra to `NovikovWitt K` (`L ≃ L₁`). -/
noncomputable def wittDivEquivNovikovWitt (K : Type*) [Field K] [CharZero K] :
    WittDividedPower K ≃ₙₐ[K] NovikovWitt K where
  toFun := scaledWittMap (RingHom.id K)
  invFun y :=
    let p : Polynomial K := GelfandDorfman.toGelfandDorfman y
    ∑ n ∈ p.support, (p.coeff n * (n.factorial : K)) • wittDivBasis K n
  left_inv x := WittDividedPower.ext <| by
    ext n; rw [coeff_invFun_toFinsupp, scaledWittMap_coeff, RingHom.id_apply, mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr <| Nat.factorial_ne_zero n), mul_one]
  right_inv y := GelfandDorfman.toGelfandDorfman.injective <| by
    ext n; rw [scaledWittMap_coeff, RingHom.id_apply, coeff_invFun_toFinsupp, mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr <| Nat.factorial_ne_zero n), mul_one]
  map_add' := map_add _
  map_smul' c x := by simpa [RingHom.id_apply] using scaledWittMap_smul (RingHom.id K) c x
  map_mul' := scaledWittMap_mul (RingHom.id K)

@[simp, grind =]
theorem wittDivEquivNovikovWitt_wittDivBasis (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    wittDivEquivNovikovWitt K (wittDivBasis K n) = ((n.factorial : K)⁻¹) • wittBasis K n :=
  scaledWittMap_basis (RingHom.id K) n

end NovikovProof

/-! ### 3. Two-dimensional subalgebra `R`, bimodule `M`, and split extension `N = R ⊕ M` -/

section DivTwoSubalgebra

private lemma mem_span_wittDivBasis_zero_one_iff (K : Type*) [CommRing K]
    (x : WittDividedPower K) :
    x ∈ Submodule.span K {wittDivBasis K 0, wittDivBasis K 1} ↔
      ∃ a b : K, x = a • wittDivBasis K 0 + b • wittDivBasis K 1 := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ⟨0, 0, by simp⟩
      (fun _ _ _ _ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ ↦
        ⟨a₁ + a₂, b₁ + b₂, by rw [h₁, h₂]; simp only [add_smul]; abel⟩)
      (fun c _ _ ⟨a, b, h⟩ ↦ ⟨c * a, c * b, by rw [h]; simp only [smul_add, smul_smul]⟩) hx
    rintro y (rfl | rfl) <;> [exact ⟨1, 0, by simp⟩; exact ⟨0, 1, by simp⟩]
  · rintro ⟨a, b, rfl⟩
    exact add_mem (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))

/-- The two-dimensional subalgebra `R = K E_{-1} ⊕ K E₀` of `WittDividedPower K`. -/
noncomputable def divTwoSubalgebra (K : Type*) [CommRing K] :
    NonUnitalSubalgebra K (WittDividedPower K) :=
  (Submodule.span K {wittDivBasis K 0, wittDivBasis K 1}).toNonUnitalSubalgebra
    fun {x y} hx hy ↦ by
      rcases (mem_span_wittDivBasis_zero_one_iff K x).mp hx with ⟨a₁, b₁, rfl⟩
      rcases (mem_span_wittDivBasis_zero_one_iff K y).mp hy with ⟨a₂, b₂, rfl⟩
      rw [mem_span_wittDivBasis_zero_one_iff]; refine ⟨a₁ * b₂, b₁ * b₂, ?_⟩
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, wittDivBasis_mul, one_ne_zero,
        ↓reduceIte, Nat.sub_self, Nat.choose_self, Nat.cast_one, one_smul, smul_zero, zero_add,
        add_zero, Nat.add_sub_cancel, smul_add, smul_smul, mul_comm b₂ a₁, mul_comm b₂ b₁]

theorem divTwoSubalgebra_toSubmodule (K : Type*) [CommRing K] :
    (divTwoSubalgebra K).toSubmodule =
      Submodule.span K {wittDivBasis K 0, wittDivBasis K 1} := by rfl

theorem mem_divTwoSubalgebra_iff (K : Type*) [CommRing K] (x : WittDividedPower K) :
    x ∈ divTwoSubalgebra K ↔ ∃ a b : K, x = a • wittDivBasis K 0 + b • wittDivBasis K 1 :=
  mem_span_wittDivBasis_zero_one_iff K x

/-- First basis element `E_{-1}` in `divTwoSubalgebra K`. -/
noncomputable def divSubBasisZero (K : Type*) [CommRing K] : divTwoSubalgebra K :=
  ⟨wittDivBasis K 0, Submodule.subset_span (by simp)⟩

/-- Second basis element `E_0` in `divTwoSubalgebra K`. -/
noncomputable def divSubBasisOne (K : Type*) [CommRing K] : divTwoSubalgebra K :=
  ⟨wittDivBasis K 1, Submodule.subset_span (by simp)⟩

@[simp, grind =] theorem coe_divSubBasisZero (K : Type*) [CommRing K] :
    (divSubBasisZero K : WittDividedPower K) = wittDivBasis K 0 := by rfl
@[simp, grind =] theorem coe_divSubBasisOne (K : Type*) [CommRing K] :
    (divSubBasisOne K : WittDividedPower K) = wittDivBasis K 1 := by rfl

theorem exists_coords_divTwoSubalgebra {K : Type*} [CommRing K] (r : divTwoSubalgebra K) :
    ∃ a b : K, r = a • divSubBasisZero K + b • divSubBasisOne K := by
  rcases (mem_divTwoSubalgebra_iff K r.1).mp r.2 with ⟨a, b, hab⟩
  exact ⟨a, b, Subtype.ext (by simpa [coe_divSubBasisZero, coe_divSubBasisOne] using hab)⟩

theorem divTwoSubalgebra_lie_eq {K : Type*} [CommRing K] (r₁ r₂ : divTwoSubalgebra K) :
    ∃ c : K, (⁅r₁, r₂⁆ : divTwoSubalgebra K).1 = c • wittDivBasis K 0 := by
  rcases exists_coords_divTwoSubalgebra r₁ with ⟨a₁, b₁, rfl⟩
  rcases exists_coords_divTwoSubalgebra r₂ with ⟨a₂, b₂, rfl⟩
  refine ⟨a₁ * b₂ - b₁ * a₂, ?_⟩
  change (a₁ • wittDivBasis K 0 + b₁ • wittDivBasis K 1) * (a₂ • wittDivBasis K 0 +
      b₂ • wittDivBasis K 1) - (a₂ • wittDivBasis K 0 + b₂ • wittDivBasis K 1) *
      (a₁ • wittDivBasis K 0 + b₁ • wittDivBasis K 1) = (a₁ * b₂ - b₁ * a₂) • wittDivBasis K 0
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, wittDivBasis_mul, one_ne_zero,
    ↓reduceIte, Nat.sub_self, Nat.choose_self, Nat.cast_one, one_smul, smul_zero, zero_add,
    add_zero, Nat.add_sub_cancel, smul_add, smul_smul, sub_smul]
  rw [mul_comm b₂ a₁, mul_comm b₁ a₂, mul_comm b₂ b₁]; abel

end DivTwoSubalgebra

section DivBimodule

/-- Abelian `R`-bimodule `M = ⨁_{i ≥ -1} K F_i` with zero multiplication. -/
@[ext]
structure WittDivModule (K : Type*) [Zero K] where
  /-- Wraps an element of `WittDividedPower K` into `WittDivModule K`. -/
  ofDiv ::
  /-- Underlying element of `WittDividedPower K`. -/
  toDiv : WittDividedPower K

namespace WittDivModule
section Instances
variable {K : Type*} [CommRing K]

/-- Zero element of `WittDivModule K`. -/
noncomputable instance instZero : Zero (WittDivModule K) := ⟨⟨0⟩⟩
/-- Inhabited instance for `WittDivModule K`. -/
noncomputable instance instInhabited : Inhabited (WittDivModule K) := ⟨0⟩
/-- Addition on `WittDivModule K`. -/
noncomputable instance instAdd : Add (WittDivModule K) := ⟨fun x y ↦ ⟨x.toDiv + y.toDiv⟩⟩
/-- Negation on `WittDivModule K`. -/
noncomputable instance instNeg : Neg (WittDivModule K) := ⟨fun x ↦ ⟨-x.toDiv⟩⟩
/-- Subtraction on `WittDivModule K`. -/
noncomputable instance instSub : Sub (WittDivModule K) := ⟨fun x y ↦ ⟨x.toDiv - y.toDiv⟩⟩
/-- Scalar multiplication on `WittDivModule K`. -/
noncomputable instance instSMul : SMul K (WittDivModule K) := ⟨fun s x ↦ ⟨s • x.toDiv⟩⟩
/-- Zero multiplication on the abelian bimodule `WittDivModule K`. -/
noncomputable instance instMul : Mul (WittDivModule K) := ⟨fun _ _ ↦ 0⟩

@[simp, grind =] theorem zero_toDiv : (0 : WittDivModule K).toDiv = 0 := by rfl
@[simp, grind =] theorem add_toDiv (x y : WittDivModule K) :
    (x + y).toDiv = x.toDiv + y.toDiv := by rfl
@[simp, grind =] theorem neg_toDiv (x : WittDivModule K) : (-x).toDiv = -x.toDiv := by rfl
@[simp, grind =] theorem sub_toDiv (x y : WittDivModule K) :
    (x - y).toDiv = x.toDiv - y.toDiv := by rfl
@[simp, grind =] theorem smul_toDiv (s : K) (x : WittDivModule K) :
    (s • x).toDiv = s • x.toDiv := by rfl
@[simp, grind =] theorem mul_eq_zero (x y : WittDivModule K) : x * y = 0 := by rfl

/-- Zero-multiplication non-unital ring structure on `WittDivModule K`. -/
noncomputable instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (WittDivModule K) where
  add_assoc _ _ _ := (by ext; simp [add_assoc]); add_comm _ _ := (by ext; simp [add_comm])
  zero_add _ := (by ext; simp); add_zero _ := (by ext; simp)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := (by ext; simp); sub_eq_add_neg _ _ := (by ext; simp [sub_eq_add_neg])
  left_distrib _ _ _ := (by ext; simp); right_distrib _ _ _ := (by ext; simp)
  zero_mul _ := rfl; mul_zero _ := rfl

/-- `K`-module structure on `WittDivModule K`. -/
noncomputable instance instModule : Module K (WittDivModule K) where
  one_smul _ := (by ext; simp); zero_smul _ := (by ext; simp)
  mul_smul _ _ _ := (by ext; simp [mul_smul]); smul_zero _ := (by ext; simp)
  smul_add _ _ _ := (by ext; simp); add_smul _ _ _ := (by ext; simp [add_smul])

/-- Left scalar associativity on `WittDivModule K`. -/
noncomputable instance instIsScalarTower :
    IsScalarTower K (WittDivModule K) (WittDivModule K) := ⟨fun _ _ _ ↦ by simp⟩
/-- Right scalar commutativity on `WittDivModule K`. -/
noncomputable instance instSMulCommClass :
    SMulCommClass K (WittDivModule K) (WittDivModule K) := ⟨fun _ _ _ ↦ by simp⟩

end Instances

/-- Canonical `K`-linear equivalence `WittDividedPower K ≃ₗ[K] WittDivModule K`. -/
noncomputable def linearEquiv (K : Type*) [CommRing K] :
    WittDividedPower K ≃ₗ[K] WittDivModule K where
  toFun x := ⟨x⟩; invFun := toDiv; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl

end WittDivModule

/-- Basis elements `wittDivModuleBasis K n` (`F_{n - 1}`) of `WittDivModule K`. -/
noncomputable def wittDivModuleBasis (K : Type*) [CommRing K] (n : ℕ) : WittDivModule K :=
  ⟨wittDivBasis K n⟩

theorem wittDivModuleBasis_def (K : Type*) [CommRing K] (n : ℕ) :
    wittDivModuleBasis K n = ⟨wittDivBasis K n⟩ := by rfl
@[simp, grind =] theorem toDiv_wittDivModuleBasis (K : Type*) [CommRing K] (n : ℕ) :
    (wittDivModuleBasis K n).toDiv = wittDivBasis K n := by rfl

/-- Each bimodule basis element `wittDivModuleBasis K n` is nonzero over a nontrivial ring. -/
theorem wittDivModuleBasis_ne_zero (K : Type*) [CommRing K] [Nontrivial K] (n : ℕ) :
    wittDivModuleBasis K n ≠ 0 := fun h ↦
  wittDivBasis_ne_zero K n (congrArg WittDivModule.toDiv h)

private lemma wittDivModule_eq_sum_support {K : Type*} [CommRing K] (m : WittDivModule K) :
    m = ∑ i ∈ m.toDiv.toFinsupp.support, m.toDiv.toFinsupp i • wittDivModuleBasis K i := by
  apply (WittDivModule.linearEquiv K).symm.injective
  rw [map_sum]; simp_rw [map_smul]; exact eq_sum_support_wittDivBasis m.toDiv

/-- Left action of `divTwoSubalgebra K` on `WittDivModule K`. -/
noncomputable def divLeftAct (K : Type*) [CommRing K] :
    divTwoSubalgebra K →ₗ[K] WittDivModule K →ₗ[K] WittDivModule K where
  toFun r :=
    { toFun := fun m ↦ ⟨r.1 * m.toDiv⟩
      map_add' := fun _ _ ↦ WittDivModule.ext <| mul_add r.1 _ _
      map_smul' := fun c m ↦ WittDivModule.ext <| mul_smul_comm c r.1 m.toDiv }
  map_add' r₁ r₂ := LinearMap.ext fun m ↦ WittDivModule.ext <| add_mul r₁.1 r₂.1 m.toDiv
  map_smul' c r := LinearMap.ext fun m ↦ WittDivModule.ext <| smul_mul_assoc c r.1 m.toDiv

/-- Right action of `divTwoSubalgebra K` on `WittDivModule K`. -/
noncomputable def divRightAct (K : Type*) [CommRing K] :
    WittDivModule K →ₗ[K] divTwoSubalgebra K →ₗ[K] WittDivModule K where
  toFun m :=
    { toFun := fun s ↦ ⟨m.toDiv * s.1⟩
      map_add' := fun _ _ ↦ WittDivModule.ext <| mul_add m.toDiv _ _
      map_smul' := fun c s ↦ WittDivModule.ext <| mul_smul_comm c m.toDiv s.1 }
  map_add' m₁ m₂ := LinearMap.ext fun s ↦ WittDivModule.ext <| add_mul m₁.toDiv m₂.toDiv s.1
  map_smul' c m := LinearMap.ext fun s ↦ WittDivModule.ext <| smul_mul_assoc c m.toDiv s.1

@[simp, grind =] theorem divLeftAct_apply_toDiv {K : Type*} [CommRing K] (r : divTwoSubalgebra K)
    (m : WittDivModule K) : (divLeftAct K r m).toDiv = r.1 * m.toDiv := by rfl
@[simp, grind =] theorem divRightAct_apply_toDiv {K : Type*} [CommRing K] (m : WittDivModule K)
    (s : divTwoSubalgebra K) : (divRightAct K m s).toDiv = m.toDiv * s.1 := by rfl

/-- Zero split extension `N = R ⊕ M` of `divTwoSubalgebra K` by `WittDivModule K`. -/
abbrev DivSplitExt (K : Type*) [CommRing K] :=
  NonAssocSemidirect (divTwoSubalgebra K) (WittDivModule K) (divLeftAct K) (divRightAct K)

private lemma divSplitExt_mul_snd_toDiv {K : Type*} [CommRing K] (u v : DivSplitExt K) :
    (u * v).snd.toDiv = u.fst.1 * v.snd.toDiv + u.snd.toDiv * v.fst.1 := by
  simp [NonAssocSemidirect.mul_snd]

private lemma divSplitExt_associator_snd_toDiv {K : Type*} [CommRing K] (u v w : DivSplitExt K) :
    (associator u v w).snd.toDiv =
      associator u.fst.1 v.fst.1 w.snd.toDiv + associator u.fst.1 v.snd.toDiv w.fst.1 +
        associator u.snd.toDiv v.fst.1 w.fst.1 := by
  simp only [associator_apply, NonAssocSemidirect.sub_snd, WittDivModule.sub_toDiv,
    divSplitExt_mul_snd_toDiv, NonAssocSemidirect.mul_fst, NonUnitalSubalgebra.coe_mul, add_mul,
    mul_add]; abel

/-- `DivSplitExt K` is a left Novikov ring over any commutative ring `K`. -/
noncomputable instance instLeftNovikovRingDivSplitExt (K : Type*) [CommRing K] :
    LeftNovikovRing (DivSplitExt K) where
  assoc_symm' u v w := NonAssocSemidirect.ext (LeftPreLieRing.assoc_symm u.fst v.fst w.fst)
    (WittDivModule.ext <| by
      rw [divSplitExt_associator_snd_toDiv, divSplitExt_associator_snd_toDiv,
        LeftPreLieRing.assoc_symm u.fst.1 v.fst.1 w.snd.toDiv,
        LeftPreLieRing.assoc_symm u.fst.1 v.snd.toDiv w.fst.1,
        LeftPreLieRing.assoc_symm u.snd.toDiv v.fst.1 w.fst.1]; abel)
  mul_right_comm' u v w :=
    NonAssocSemidirect.ext (LeftNovikovRing.mul_right_comm u.fst v.fst w.fst)
      (WittDivModule.ext <| by
        simp only [divSplitExt_mul_snd_toDiv, NonAssocSemidirect.mul_fst,
          NonUnitalSubalgebra.coe_mul, add_mul]
        rw [LeftNovikovRing.mul_right_comm u.fst.1 v.fst.1 w.snd.toDiv,
          LeftNovikovRing.mul_right_comm u.fst.1 v.snd.toDiv w.fst.1,
          LeftNovikovRing.mul_right_comm u.snd.toDiv v.fst.1 w.fst.1]; abel)

/-- `DivSplitExt K` is a left Novikov `K`-algebra over any commutative ring `K`. -/
noncomputable instance instLeftNovikovAlgebraDivSplitExt (K : Type*) [CommRing K] :
    LeftNovikovAlgebra K (DivSplitExt K) where

end DivBimodule

/-! ### 4. Proposition 2: arbitrary-characteristic counterexample -/

section Proposition2

/-- In `DivSplitExt K`, `⁅(E_{-1}, 0), (E_0, 0)⁆ = (E_{-1}, 0)`. -/
theorem divSplitExt_lie_basis_sub (K : Type*) [CommRing K] :
    ⁅NonAssocSemidirect.inl (divLeftAct K) (divRightAct K) (divSubBasisZero K),
      NonAssocSemidirect.inl (divLeftAct K) (divRightAct K) (divSubBasisOne K)⁆ =
    NonAssocSemidirect.inl (divLeftAct K) (divRightAct K) (divSubBasisZero K) :=
  NonAssocSemidirect.ext (Subtype.ext <| by
    change wittDivBasis K 0 * wittDivBasis K 1 - wittDivBasis K 1 * wittDivBasis K 0 =
      wittDivBasis K 0; simp) (by simp [Ring.lie_def])

/-- In `DivSplitExt K`, `⁅(E_{-1}, 0), (0, F_j)⁆ = (0, F_{j - 1})` with unit coefficient `1`,
holding in arbitrary characteristic (including `char K = 2`). -/
theorem divSplitExt_lie_basis_mod (K : Type*) [CommRing K] (j : ℕ) :
    ⁅NonAssocSemidirect.inl (divLeftAct K) (divRightAct K) (divSubBasisZero K),
      NonAssocSemidirect.inr (divLeftAct K) (divRightAct K) (wittDivModuleBasis K (j + 1))⁆ =
    NonAssocSemidirect.inr (divLeftAct K) (divRightAct K) (wittDivModuleBasis K j) :=
  NonAssocSemidirect.ext (by simp [Ring.lie_def]) (WittDivModule.ext <| by simp [Ring.lie_def])

/-- The commutator subalgebra `K E_{-1} ⊕ M` of `DivSplitExt K` in arbitrary characteristic. -/
noncomputable def divCommSubalgebra (K : Type*) [CommRing K] :
    NonUnitalSubalgebra K (DivSplitExt K) :=
  ((Submodule.span K {wittDivBasis K 0}).comap
    ({ toFun := fun u : DivSplitExt K ↦ u.fst.1, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : DivSplitExt K →ₗ[K] WittDividedPower K)
  ).toNonUnitalSubalgebra fun {u v} hu hv ↦ by
    simp only [Submodule.mem_comap, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.mem_span_singleton] at hu hv ⊢
    rcases hu with ⟨a, ha⟩; rcases hv with ⟨b, hb⟩; refine ⟨0, ?_⟩
    change (0 : K) • wittDivBasis K 0 = u.fst.1 * v.fst.1
    rw [← ha, ← hb, smul_mul_assoc, mul_smul_comm, wittDivBasis_mul]; simp

theorem divCommSubalgebra_toSubmodule (K : Type*) [CommRing K] :
    (divCommSubalgebra K).toSubmodule = Submodule.comap ({
      toFun := fun u : DivSplitExt K ↦ u.fst.1, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl } : DivSplitExt K →ₗ[K] WittDividedPower K)
      (Submodule.span K {wittDivBasis K 0}) := by rfl

@[simp, grind =]
theorem mem_divCommSubalgebra_iff (K : Type*) [CommRing K] (u : DivSplitExt K) :
    u ∈ divCommSubalgebra K ↔ u.fst.val ∈ Submodule.span K {wittDivBasis K 0} := by rfl

/-- `divCommSubalgebra K` is a two-sided ideal of `DivSplitExt K` in all characteristics
(including characteristic `2`). -/
theorem divCommSubalgebra_isTwoSidedIdeal (K : Type*) [CommRing K] :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule K (divCommSubalgebra K).toSubmodule := by
  refine ⟨fun x u hu ↦ ?_, fun u hu x ↦ ?_⟩
  · change (x * u).fst.val ∈ Submodule.span K {wittDivBasis K 0}
    rcases (mem_divCommSubalgebra_iff K u).mp hu |> Submodule.mem_span_singleton.mp with ⟨a, ha⟩
    rw [NonAssocSemidirect.mul_fst, NonUnitalSubalgebra.coe_mul, ← ha, mul_smul_comm,
      mul_wittDivBasis_zero, smul_zero]; exact Submodule.zero_mem _
  · change (u * x).fst.val ∈ Submodule.span K {wittDivBasis K 0}
    rcases (mem_divCommSubalgebra_iff K u).mp hu |> Submodule.mem_span_singleton.mp with ⟨a, ha⟩
    rcases exists_coords_divTwoSubalgebra x.fst with ⟨c, d, hcd⟩
    rw [NonAssocSemidirect.mul_fst, NonUnitalSubalgebra.coe_mul, ← ha, hcd,
      NonUnitalSubalgebra.coe_add, NonUnitalSubalgebra.coe_smul, NonUnitalSubalgebra.coe_smul,
      coe_divSubBasisZero, coe_divSubBasisOne]
    simp only [mul_add, smul_mul_assoc, mul_smul_comm, wittDivBasis_mul, ↓reduceIte, one_ne_zero,
      smul_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, one_smul, smul_smul]
    exact Submodule.smul_mem _ (d * a) (Submodule.subset_span (Set.mem_singleton _))

private lemma lie_mem_derivedSeries_one {K : Type*} [Field K] (x y : DivSplitExt K) :
    ⁅x, y⁆ ∈ LieAlgebra.derivedSeries K (DivSplitExt K) 1 := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie trivial trivial

private lemma inr_mem_derivedSeries {K : Type*} [Field K] (k : ℕ)
    (hb : ∀ i : ℕ, NonAssocSemidirect.inr (divLeftAct K) (divRightAct K)
      (wittDivModuleBasis K i) ∈ LieAlgebra.derivedSeries K (DivSplitExt K) k)
    (m : WittDivModule K) :
    NonAssocSemidirect.inr (divLeftAct K) (divRightAct K) m ∈
      LieAlgebra.derivedSeries K (DivSplitExt K) k := by
  rw [wittDivModule_eq_sum_support m, map_sum]
  exact Submodule.sum_mem _ fun i _ ↦ by
    rw [map_smul]; exact (LieAlgebra.derivedSeries K (DivSplitExt K) k).smul_mem _ (hb i)

/-- Over an arbitrary field `K`, `[N, N]` of `N = DivSplitExt K` consists of all elements whose
`R`-component lies in `K E_{-1}`. -/
theorem mem_div_derivedSeries_one_iff (K : Type*) [Field K] (u : DivSplitExt K) :
    u ∈ LieAlgebra.derivedSeries K (DivSplitExt K) 1 ↔
      u.fst.val ∈ Submodule.span K {wittDivBasis K 0} := by
  constructor
  · intro hu
    have hspan : u ∈ Submodule.span K {⁅x, y⁆ | (x : DivSplitExt K) (y : DivSplitExt K)} := by
      rw [← LieAlgebra.coe_derivedSeries_one_eq]; exact hu
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ ↦ Submodule.add_mem _) (fun c _ _ ↦ Submodule.smul_mem _ c) hspan
    rintro _ ⟨x, y, rfl⟩
    rcases divTwoSubalgebra_lie_eq x.fst y.fst with ⟨c, hc⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
  · intro hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, ha⟩
    rw [show u = a • NonAssocSemidirect.inl (divLeftAct K) (divRightAct K) (divSubBasisZero K) +
        NonAssocSemidirect.inr (divLeftAct K) (divRightAct K) u.snd from
      NonAssocSemidirect.ext (Subtype.ext (by simpa using ha.symm)) (by simp)]
    exact (LieAlgebra.derivedSeries K (DivSplitExt K) 1).add_mem
      ((LieAlgebra.derivedSeries K (DivSplitExt K) 1).smul_mem a
        (divSplitExt_lie_basis_sub K ▸ lie_mem_derivedSeries_one _ _))
      (inr_mem_derivedSeries 1
        (fun i ↦ divSplitExt_lie_basis_mod K i ▸ lie_mem_derivedSeries_one _ _) u.snd)

/-- Over an arbitrary field `K`, `LieAlgebra.derivedSeries K (DivSplitExt K) 1` equals
`divCommSubalgebra K`. -/
theorem derivedSeries_one_eq_divCommSubalgebra (K : Type*) [Field K] :
    (LieAlgebra.derivedSeries K (DivSplitExt K) 1 : Submodule K (DivSplitExt K)) =
      (divCommSubalgebra K).toSubmodule := by
  ext u; change u ∈ LieAlgebra.derivedSeries K (DivSplitExt K) 1 ↔ u ∈ divCommSubalgebra K
  exact (mem_div_derivedSeries_one_iff K u).trans (mem_divCommSubalgebra_iff K u).symm

/-- Over an arbitrary field `K`, `[[N, N], [N, N]]` of `N = DivSplitExt K` equals `0 ⊕ M`. -/
theorem mem_div_derivedSeries_two_iff (K : Type*) [Field K] (u : DivSplitExt K) :
    u ∈ LieAlgebra.derivedSeries K (DivSplitExt K) 2 ↔ u.fst = 0 := by
  constructor
  · intro hu
    have hspan : u ∈ Submodule.span K {⁅x, y⁆ |
        (x ∈ LieAlgebra.derivedSeries K (DivSplitExt K) 1)
        (y ∈ LieAlgebra.derivedSeries K (DivSplitExt K) 1)} := by
      rw [← LieSubmodule.lieIdeal_oper_eq_linear_span']; exact hu
    refine Submodule.span_induction ?_ rfl
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun c _ _ ha ↦ by simp [ha]) hspan
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [mem_div_derivedSeries_one_iff, Submodule.mem_span_singleton] at hx hy
    rcases hx with ⟨a, ha⟩; rcases hy with ⟨b, hb⟩
    exact Subtype.ext <| by
      change x.fst.1 * y.fst.1 - y.fst.1 * x.fst.1 = 0
      rw [← ha, ← hb]; simp [smul_mul_assoc, mul_smul_comm]
  · intro hfst
    rw [show u = NonAssocSemidirect.inr (divLeftAct K) (divRightAct K) u.snd from
        NonAssocSemidirect.ext hfst rfl]
    refine inr_mem_derivedSeries 2 (fun i ↦ ?_) u.snd
    rw [← divSplitExt_lie_basis_mod K i, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ]
    exact LieSubmodule.lie_mem_lie
      ((mem_div_derivedSeries_one_iff K _).mpr (Submodule.subset_span (by simp)))
      (divSplitExt_lie_basis_mod K (i + 1) ▸ lie_mem_derivedSeries_one _ _)

/-- Over an arbitrary field `K`, the second Lie derived ideal of `DivSplitExt K` is nontrivial. -/
theorem divSplitExt_derivedSeries_two_ne_bot (K : Type*) [Field K] :
    LieAlgebra.derivedSeries K (DivSplitExt K) 2 ≠ ⊥ := fun hbot ↦ by
  have hz : NonAssocSemidirect.inr (divLeftAct K) (divRightAct K) (wittDivModuleBasis K 0) ∈
      LieAlgebra.derivedSeries K (DivSplitExt K) 2 := (mem_div_derivedSeries_two_iff K _).mpr rfl
  rw [hbot, LieSubmodule.mem_bot] at hz
  exact wittDivModuleBasis_ne_zero K 0 (congrArg NonAssocSemidirect.snd hz)

/-- Over an arbitrary field `K`, the third Lie derived ideal of `DivSplitExt K` vanishes. -/
theorem divSplitExt_derivedSeries_three (K : Type*) [Field K] :
    LieAlgebra.derivedSeries K (DivSplitExt K) 3 = ⊥ := by
  rw [eq_bot_iff, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lie_le_iff]
  intro x hx y hy; rw [mem_div_derivedSeries_two_iff] at hx hy; rw [LieSubmodule.mem_bot]
  exact NonAssocSemidirect.ext (by change x.fst * y.fst - y.fst * x.fst = 0; simp [hx, hy])
    (WittDivModule.ext <| by change (x * y - y * x).snd.toDiv = 0; simp [hx, hy])

/-- Over an arbitrary field `K`, `DivSplitExt K` has Lie derived length `3`. -/
theorem divSplitExt_derivedLength (K : Type*) [Field K] :
    LieAlgebra.derivedLength K (DivSplitExt K) = 3 := by
  rw [LieAlgebra.derivedLength, LieAlgebra.derivedSeries_of_derivedLength_succ,
    LieAlgebra.abelian_iff_derived_succ_eq_bot]
  exact ⟨divSplitExt_derivedSeries_three K, divSplitExt_derivedSeries_two_ne_bot K⟩

/-- `DivSplitExt K` is a Lie-solvable left Novikov algebra over an arbitrary field `K`. -/
theorem divSplitExt_lie_isSolvable (K : Type*) [Field K] :
    LieAlgebra.IsSolvable (DivSplitExt K) :=
  LieAlgebra.IsSolvable.mk (R := K) (divSplitExt_derivedSeries_three K)

private noncomputable def divCommSubLeftGen (K : Type*) [CommRing K] : divCommSubalgebra K :=
  ⟨NonAssocSemidirect.inl (divLeftAct K) (divRightAct K) (divSubBasisZero K),
    by rw [mem_divCommSubalgebra_iff]; exact Submodule.subset_span (by simp)⟩

private noncomputable def divCommSubModBasis (K : Type*) [CommRing K] (m : ℕ) :
    divCommSubalgebra K :=
  ⟨NonAssocSemidirect.inr (divLeftAct K) (divRightAct K) (wittDivModuleBasis K m),
    by simp [mem_divCommSubalgebra_iff]⟩

private lemma divLeftActionPow_modBasis (K : Type*) [CommRing K] (m : ℕ) :
    (divCommSubLeftGen K * ·)^[m] (divCommSubModBasis K m) = divCommSubModBasis K 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : divCommSubLeftGen K * divCommSubModBasis K (m + 1) = divCommSubModBasis K m :=
      Subtype.ext <| NonAssocSemidirect.ext (by simp [divCommSubLeftGen, divCommSubModBasis])
        (WittDivModule.ext <| by simp [divCommSubLeftGen, divCommSubModBasis])
    rw [Function.iterate_succ_apply, hstep, ih]

private lemma divLeftActionPow_mem_lowerPower (K : Type*) [CommRing K] (j : ℕ)
    (x : divCommSubalgebra K) :
    (divCommSubLeftGen K * ·)^[j] x ∈
      NonAssocAlgebra.lowerPower K (divCommSubalgebra K) (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', show j + 1 + 1 = 1 + (j + 1) by omega]
    exact NonAssocAlgebra.mul_mem_lowerPower (by omega) (by omega) (by simp) ih

/-- Over an arbitrary field `K`, the commutator ideal `divCommSubalgebra K` of `DivSplitExt K`
is not nilpotent. -/
theorem divSplitExt_commSubalgebra_not_isNilpotent (K : Type*) [Field K] :
    ¬ NonAssocAlgebra.IsNilpotent K (divCommSubalgebra K) := by
  rintro ⟨k, hk, hbot⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hmem := divLeftActionPow_mem_lowerPower K m (divCommSubModBasis K m)
  rw [hbot, Submodule.mem_bot, divLeftActionPow_modBasis] at hmem
  exact wittDivModuleBasis_ne_zero K 0 (congrArg (fun x : divCommSubalgebra K ↦ x.1.snd) hmem)

/-- Over an arbitrary field `K`, the third right power of `divCommSubalgebra K` vanishes. -/
theorem divCommSubalgebra_rightPower_three (K : Type*) [Field K] :
    NonAssocAlgebra.rightPower K (divCommSubalgebra K) 3 = ⊥ := by
  rw [eq_bot_iff, NonAssocAlgebra.rightPower_succ K (divCommSubalgebra K) (by omega),
    NonAssocAlgebra.mulSubmodule_le_iff]
  intro u hu v _; rw [Submodule.mem_bot]
  rw [show (2 : ℕ) = 1 + 1 by rfl, NonAssocAlgebra.rightPower_succ K (divCommSubalgebra K) le_rfl,
    NonAssocAlgebra.rightPower_one] at hu
  have hufst : (u : DivSplitExt K).fst = 0 := by
    induction hu using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨a, _, b, _, rfl⟩
      have ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ((mem_divCommSubalgebra_iff K _).mp a.2)
      have ⟨s, hs⟩ := Submodule.mem_span_singleton.mp ((mem_divCommSubalgebra_iff K _).mp b.2)
      exact Subtype.ext <| by
        change a.1.fst.1 * b.1.fst.1 = 0; simp [← hr, ← hs, smul_mul_assoc, mul_smul_comm]
    | zero => simp | add _ _ _ _ hx hy => simp [hx, hy] | smul _ _ _ hx => simp [hx]
  have ⟨s, hs⟩ := Submodule.mem_span_singleton.mp ((mem_divCommSubalgebra_iff K _).mp v.2)
  exact Subtype.ext <| NonAssocSemidirect.ext (by change u.1.fst * v.1.fst = 0; simp [hufst])
    (WittDivModule.ext <| by
      change (u.1 * v.1).snd.toDiv = 0
      rw [divSplitExt_mul_snd_toDiv, hufst, NonUnitalSubalgebra.coe_zero, zero_mul, zero_add,
        ← hs, mul_smul_comm, mul_wittDivBasis_zero, smul_zero])

/-- Consistency check: over an arbitrary field `K`, `divCommSubalgebra K` is right-nilpotent. -/
theorem divSplitExt_comm_ideal_isRightNilpotent (K : Type*) [Field K] :
    NonAssocAlgebra.IsRightNilpotent K (divCommSubalgebra K) :=
  ⟨3, by omega, divCommSubalgebra_rightPower_three K⟩

/-- Consistency check via `SolvableRightNilpotent`: `divCommSubalgebra K` is solvable. -/
theorem divSplitExt_comm_ideal_isSolvable (K : Type*) [Field K] :
    NonAssocAlgebra.IsSolvable K (divCommSubalgebra K) :=
  isSolvable_of_isRightNilpotent (divSplitExt_comm_ideal_isRightNilpotent K)

/-- Over any field `K` with `(2 : K) ≠ 0`, `divCommSubalgebra K` coincides with the canonical
commutator ideal `commSubalgebra K (DivSplitExt K) h2`. -/
theorem divCommSubalgebra_eq_commSubalgebra (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    divCommSubalgebra K = commSubalgebra K (DivSplitExt K) h2 := by
  apply SetLike.coe_injective
  change ((divCommSubalgebra K).toSubmodule : Set (DivSplitExt K)) =
    (commSubalgebra K (DivSplitExt K) h2).toSubmodule
  rw [← derivedSeries_one_eq_divCommSubalgebra K, commSubalgebra_toSubmodule, commSubmodule_def,
    LieAlgebra.coe_derivedSeries_one_eq]
  congr 2; ext z; simp only [Set.mem_ofPred_eq, Submodule.mem_top, true_and]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩

/-- Over any field `K` with `(2 : K) ≠ 0`, `commSubalgebra K (DivSplitExt K) h2` is not
nilpotent. -/
theorem divSplitExt_comm_ideal_not_isNilpotent (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ NonAssocAlgebra.IsNilpotent K (commSubalgebra K (DivSplitExt K) h2) :=
  divCommSubalgebra_eq_commSubalgebra K h2 ▸ divSplitExt_commSubalgebra_not_isNilpotent K

/-- Consistency check: over any field `K` with `(2 : K) ≠ 0`,
`commSubalgebra K (DivSplitExt K) h2` is right-nilpotent. -/
theorem divSplitExt_comm_ideal_commSubalgebra_isRightNilpotent (K : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) :
    NonAssocAlgebra.IsRightNilpotent K (commSubalgebra K (DivSplitExt K) h2) :=
  divCommSubalgebra_eq_commSubalgebra K h2 ▸ divSplitExt_comm_ideal_isRightNilpotent K

end Proposition2

end Papers.arxiv_2112_13457

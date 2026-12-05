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
public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.Algebra.NonAssociative.Semidirect
public import Mathlib.Algebra.Lie.Solvable

import Mathlib.Data.Nat.Factorial.Basic

/-!
# Characteristic-Zero Lie-Solvable Novikov Algebra with Non-Nilpotent Commutator Ideal

This module formalizes the characteristic-zero counterexample of Tulenbaev, Umirbaev, and
Zhelyabin showing that a Lie-solvable Novikov algebra over a field of characteristic zero need not
have a nilpotent commutator ideal.

1. **Novikov–Witt algebra $L_1$** (`NovikovWitt`, `wittBasis`): realized as the Gel'fand–Dorfman
   differential Novikov algebra `GelfandDorfman (Polynomial.derivative' (R := K)) 0` on `K[X]`
   with basis elements `wittBasis K n` ($e_{n-1} = x^n \partial$ for $n \ge 0$), multiplication
   `e_i * e_j = (j + 1) e_{i+j}`, and sub-adjacent Witt Lie bracket.
2. **Two-dimensional subalgebra $R = K e_{-1} \oplus K e_0$** (`wittTwoSubalgebra`): the non-unital
   subalgebra spanned by `wittBasis K 0` and `wittBasis K 1`, inheriting `LeftNovikovRing` and
   `LeftNovikovAlgebra K`.
3. **Abelian bimodule $M = \bigoplus_{i \ge -1} K f_i$ and zero split extension $N = R \oplus M$**
   (`NovikovWittModule`, `wittLeftAct`, `wittRightAct`, `CharZeroSplitExt`): the semidirect
   product `NonAssocSemidirect (wittTwoSubalgebra K) (NovikovWittModule K) ...` equipped with its
   `LeftNovikovRing` and `LeftNovikovAlgebra K` structures.
4. **Solvability index $3$ and non-nilpotency of $[N, N]$** (`mem_derivedSeries_one_iff`,
   `mem_derivedSeries_two_iff`, `charZeroSplitExt_derivedSeries_two_ne_bot`,
   `charZeroSplitExt_derivedSeries_three`, `charZeroSplitExt_derivedLength`,
   `charZeroSplitExt_lie_isSolvable`, `charZeroSplitExt_commSubalgebra_not_isNilpotent`):
   over a field `K` of characteristic zero, the commutator ideal `[N, N]` equals `K e_{-1} ⊕ M`,
   `[[N, N], [N, N]] = M`, the third Lie derived ideal vanishes (so `N` is Lie-solvable of index
   `3`), while the nested left-action products of `(e_{-1}, 0)` on `(0, f_{m-1})` evaluate to
   `m! • (0, f_{-1}) ≠ 0`, proving that `[N, N]` is not nilpotent.

## Main declarations

- `NovikovWitt`, `wittBasis`, `wittBasis_def`, `toGelfandDorfman_wittBasis`, `wittBasis_mul`,
  `wittBasis_lie`, `wittBasis_ne_zero`
- `wittTwoSubalgebra`, `wittTwoSubalgebra_toSubmodule`, `mem_wittTwoSubalgebra_iff`,
  `wittSubBasisZero`, `wittSubBasisOne`, `coe_wittSubBasisZero`, `coe_wittSubBasisOne`,
  `exists_coords_wittTwoSubalgebra`, `wittTwoSubalgebra_lie_eq`
- `NovikovWittModule`, `NovikovWittModule.wittModuleBasis`, `wittLeftAct`, `wittRightAct`,
  `CharZeroSplitExt`, `instLeftNovikovRingCharZeroSplitExt`,
  `instLeftNovikovAlgebraCharZeroSplitExt`
- `charZeroSplitExt_lie_basis_sub`, `charZeroSplitExt_lie_basis_mod`, `charZeroCommSubalgebra`,
  `mem_charZeroCommSubalgebra_iff`, `mem_derivedSeries_one_iff`,
  `derivedSeries_one_eq_charZeroCommSubalgebra`, `charZeroCommSubalgebra_eq_commSubalgebra`,
  `mem_derivedSeries_two_iff`, `charZeroSplitExt_derivedSeries_two_ne_bot`,
  `charZeroSplitExt_derivedSeries_three`, `charZeroSplitExt_derivedLength`,
  `charZeroSplitExt_lie_isSolvable`, `charZeroSplitExt_commSubalgebra_not_isNilpotent`,
  `charZeroSplitExt_comm_ideal_not_isNilpotent`

## Source correspondence

- `main.tex` (Section 4, lines 450–524):
  - `NovikovWitt`, `wittBasis`, `wittBasis_mul` — Novikov–Witt algebra $L_1$ and basis $e_i$.
  - `wittTwoSubalgebra`, `NovikovWittModule`, `CharZeroSplitExt` — split extension $N = R \oplus M$.
  -  — `charZeroSplitExt_derivedSeries_two_ne_bot`,
    `charZeroSplitExt_derivedSeries_three`, `charZeroSplitExt_derivedLength`,
    `charZeroSplitExt_lie_isSolvable`, `charZeroSplitExt_commSubalgebra_not_isNilpotent`,
    `charZeroSplitExt_comm_ideal_not_isNilpotent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_13457

open Polynomial

/-! ### 1. The Novikov–Witt algebra `L₁` -/

section NovikovWitt

/-- The Novikov–Witt algebra `L₁` over a commutative ring `K`, realized via the Gel'fand–Dorfman
differential construction on `K[X]` with derivation `∂/∂x` and zero translation parameter. -/
abbrev NovikovWitt (K : Type*) [CommRing K] :=
  GelfandDorfman (Polynomial.derivative' (R := K)) 0

/-- Standard basis elements `wittBasis K n` of `NovikovWitt K` for `n : ℕ`, corresponding to
`e_{n - 1} = x^n ∂` (in particular, `wittBasis K 0 = e_{-1}` and `wittBasis K 1 = e_0`). -/
noncomputable def wittBasis (K : Type*) [CommRing K] (n : ℕ) : NovikovWitt K :=
  GelfandDorfman.ofGelfandDorfman (X ^ n)

theorem wittBasis_def (K : Type*) [CommRing K] (n : ℕ) :
    wittBasis K n = GelfandDorfman.ofGelfandDorfman (X ^ n) := rfl

/-- Evaluation of `GelfandDorfman.toGelfandDorfman` on `wittBasis K n`. -/
@[simp, grind =]
theorem toGelfandDorfman_wittBasis (K : Type*) [CommRing K] (n : ℕ) :
    GelfandDorfman.toGelfandDorfman (wittBasis K n) = (X : K[X]) ^ n := rfl

/-- Multiplication of basis elements in `NovikovWitt K`:
`wittBasis K m * wittBasis K n = n • wittBasis K (m + n - 1)`. -/
@[simp, grind =]
theorem wittBasis_mul (K : Type*) [CommRing K] (m n : ℕ) :
    wittBasis K m * wittBasis K n = n • wittBasis K (m + n - 1) := by
  apply GelfandDorfman.toGelfandDorfman.injective
  rw [GelfandDorfman.toGelfandDorfman_mul, map_nsmul, toGelfandDorfman_wittBasis,
    toGelfandDorfman_wittBasis, toGelfandDorfman_wittBasis]
  simp only [Polynomial.derivative'_apply, Polynomial.derivative_X_pow, zero_mul, add_zero,
    C_eq_natCast, nsmul_eq_mul]
  rcases n with _ | n
  · simp
  · calc
      (X : K[X]) ^ m * (((n + 1 : ℕ) : K[X]) * X ^ (n + 1 - 1)) =
          ((n + 1 : ℕ) : K[X]) * (X ^ m * X ^ n) := by simp only [Nat.add_sub_cancel]; ring
      _ = ((n + 1 : ℕ) : K[X]) * X ^ (m + (n + 1) - 1) := by
        rw [← pow_add, show m + n = m + (n + 1) - 1 by omega]

/-- Sub-adjacent Witt Lie bracket on basis elements of `NovikovWitt K`:
`⁅wittBasis K m, wittBasis K n⁆ = ((n : ℤ) - (m : ℤ)) • wittBasis K (m + n - 1)`. -/
@[simp, grind =]
theorem wittBasis_lie (K : Type*) [CommRing K] (m n : ℕ) :
    ⁅wittBasis K m, wittBasis K n⁆ = ((n : ℤ) - (m : ℤ)) • wittBasis K (m + n - 1) := by
  change wittBasis K m * wittBasis K n - wittBasis K n * wittBasis K m =
    ((n : ℤ) - (m : ℤ)) • wittBasis K (m + n - 1)
  rw [wittBasis_mul, wittBasis_mul, Nat.add_comm n m, ← natCast_zsmul, ← natCast_zsmul,
    sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]
  have hsub : ((n : ℤ) + -(m : ℤ)) = (n : ℤ) - (m : ℤ) := by omega
  rw [hsub]

/-- Basis elements `wittBasis K n` are nonzero over any nontrivial commutative ring `K`. -/
theorem wittBasis_ne_zero (K : Type*) [CommRing K] [Nontrivial K] (n : ℕ) :
    wittBasis K n ≠ 0 := by
  intro h
  have hc := congrArg (fun x : NovikovWitt K ↦ (GelfandDorfman.toGelfandDorfman x).coeff n) h
  simp only [toGelfandDorfman_wittBasis, Polynomial.coeff_X_pow_self, map_zero,
    Polynomial.coeff_zero] at hc
  exact one_ne_zero hc

end NovikovWitt

/-! ### 2. The two-dimensional subalgebra `R = K e_{-1} ⊕ K e₀` -/

section TwoDimSubalgebra

private lemma mem_span_wittBasis_zero_one_iff (K : Type*) [CommRing K] (x : NovikovWitt K) :
    x ∈ Submodule.span K {wittBasis K 0, wittBasis K 1} ↔
      ∃ a b : K, x = a • wittBasis K 0 + b • wittBasis K 1 := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ⟨0, 0, by simp⟩ ?_ ?_ hx
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · rintro u v _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      exact ⟨a₁ + a₂, b₁ + b₂, by simp only [add_smul]; abel⟩
    · rintro c u _ ⟨a, b, rfl⟩
      exact ⟨c * a, c * b, by simp only [smul_add, smul_smul]⟩
  · rintro ⟨a, b, rfl⟩
    exact add_mem (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))

/-- The two-dimensional subalgebra `R = K e_{-1} ⊕ K e₀` of `NovikovWitt K` spanned by
`wittBasis K 0` and `wittBasis K 1`. -/
noncomputable def wittTwoSubalgebra (K : Type*) [CommRing K] :
    NonUnitalSubalgebra K (NovikovWitt K) :=
  (Submodule.span K {wittBasis K 0, wittBasis K 1}).toNonUnitalSubalgebra fun {x y} hx hy ↦ by
    rcases (mem_span_wittBasis_zero_one_iff K x).mp hx with ⟨a₁, b₁, rfl⟩
    rcases (mem_span_wittBasis_zero_one_iff K y).mp hy with ⟨a₂, b₂, rfl⟩
    rw [mem_span_wittBasis_zero_one_iff]
    refine ⟨a₁ * b₂, b₁ * b₂, ?_⟩
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, wittBasis_mul, zero_smul,
      one_smul, smul_zero, zero_add, add_zero, Nat.sub_self, Nat.add_sub_cancel, smul_add,
      smul_smul, mul_comm b₂ a₁, mul_comm b₂ b₁]

/-- Underlying submodule of `wittTwoSubalgebra K`. -/
theorem wittTwoSubalgebra_toSubmodule (K : Type*) [CommRing K] :
    (wittTwoSubalgebra K).toSubmodule = Submodule.span K {wittBasis K 0, wittBasis K 1} :=
  rfl

/-- Membership characterization for `wittTwoSubalgebra K`. -/
theorem mem_wittTwoSubalgebra_iff (K : Type*) [CommRing K] (x : NovikovWitt K) :
    x ∈ wittTwoSubalgebra K ↔ ∃ a b : K, x = a • wittBasis K 0 + b • wittBasis K 1 :=
  mem_span_wittBasis_zero_one_iff K x

/-- First basis element `e_{-1}` in `wittTwoSubalgebra K`. -/
noncomputable def wittSubBasisZero (K : Type*) [CommRing K] : wittTwoSubalgebra K :=
  ⟨wittBasis K 0, Submodule.subset_span (by simp)⟩

/-- Second basis element `e_0` in `wittTwoSubalgebra K`. -/
noncomputable def wittSubBasisOne (K : Type*) [CommRing K] : wittTwoSubalgebra K :=
  ⟨wittBasis K 1, Submodule.subset_span (by simp)⟩

@[simp, grind =]
theorem coe_wittSubBasisZero (K : Type*) [CommRing K] :
    (wittSubBasisZero K : NovikovWitt K) = wittBasis K 0 := rfl

@[simp, grind =]
theorem coe_wittSubBasisOne (K : Type*) [CommRing K] :
    (wittSubBasisOne K : NovikovWitt K) = wittBasis K 1 := rfl

/-- Decomposition of an arbitrary element of `wittTwoSubalgebra K` in the basis `{e_{-1}, e_0}`. -/
theorem exists_coords_wittTwoSubalgebra {K : Type*} [CommRing K] (r : wittTwoSubalgebra K) :
    ∃ a b : K, r = a • wittSubBasisZero K + b • wittSubBasisOne K := by
  rcases (mem_wittTwoSubalgebra_iff K r.1).mp r.2 with ⟨a, b, hab⟩
  exact ⟨a, b, Subtype.ext (by simpa [coe_wittSubBasisZero, coe_wittSubBasisOne] using hab)⟩

/-- Commutator bracket of two elements in `wittTwoSubalgebra K` lies in `K e_{-1}`. -/
theorem wittTwoSubalgebra_lie_eq {K : Type*} [CommRing K] (r₁ r₂ : wittTwoSubalgebra K) :
    ∃ c : K, (⁅r₁, r₂⁆ : wittTwoSubalgebra K).1 = c • wittBasis K 0 := by
  rcases exists_coords_wittTwoSubalgebra r₁ with ⟨a₁, b₁, rfl⟩
  rcases exists_coords_wittTwoSubalgebra r₂ with ⟨a₂, b₂, rfl⟩
  refine ⟨a₁ * b₂ - b₁ * a₂, ?_⟩
  change ((a₁ • wittSubBasisZero K + b₁ • wittSubBasisOne K).1 *
      (a₂ • wittSubBasisZero K + b₂ • wittSubBasisOne K).1 -
      (a₂ • wittSubBasisZero K + b₂ • wittSubBasisOne K).1 *
      (a₁ • wittSubBasisZero K + b₁ • wittSubBasisOne K).1) =
    (a₁ * b₂ - b₁ * a₂) • wittBasis K 0
  simp only [NonUnitalSubalgebra.coe_add, NonUnitalSubalgebra.coe_smul, coe_wittSubBasisZero,
    coe_wittSubBasisOne, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, wittBasis_mul,
    zero_smul, one_smul, smul_zero, zero_add, add_zero, Nat.sub_self, Nat.add_sub_cancel,
    smul_add, smul_smul, sub_smul]
  rw [mul_comm b₂ a₁, mul_comm b₁ a₂, mul_comm b₂ b₁]
  abel

end TwoDimSubalgebra

/-! ### 3. Abelian bimodule `M` and zero split extension `N = R ⊕ M` -/

section SplitExtension

/-- The abelian `R`-bimodule `M = ⨁_{i ≥ -1} K f_i` with zero multiplication, carried by a
linear copy of `NovikovWitt K`. -/
@[ext]
structure NovikovWittModule (K : Type*) [CommRing K] where
  /-- Wraps an element of `NovikovWitt K` into `NovikovWittModule K`. -/
  ofWitt ::
  /-- Underlying element of `NovikovWitt K`. -/
  toWitt : NovikovWitt K

namespace NovikovWittModule

section Instances
variable {K : Type*} [CommRing K]

noncomputable instance instZero : Zero (NovikovWittModule K) := ⟨⟨0⟩⟩
noncomputable instance instInhabited : Inhabited (NovikovWittModule K) := ⟨0⟩
noncomputable instance instAdd : Add (NovikovWittModule K) := ⟨fun x y ↦ ⟨x.toWitt + y.toWitt⟩⟩
noncomputable instance instNeg : Neg (NovikovWittModule K) := ⟨fun x ↦ ⟨-x.toWitt⟩⟩
noncomputable instance instSub : Sub (NovikovWittModule K) := ⟨fun x y ↦ ⟨x.toWitt - y.toWitt⟩⟩
noncomputable instance instSMul {S : Type*} [SMul S (NovikovWitt K)] :
    SMul S (NovikovWittModule K) :=
  ⟨fun s x ↦ ⟨s • x.toWitt⟩⟩
noncomputable instance instMul : Mul (NovikovWittModule K) := ⟨fun _ _ ↦ 0⟩

@[simp, grind =] theorem zero_toWitt : (0 : NovikovWittModule K).toWitt = 0 := rfl
@[simp, grind =] theorem add_toWitt (x y : NovikovWittModule K) :
    (x + y).toWitt = x.toWitt + y.toWitt := rfl
@[simp, grind =] theorem neg_toWitt (x : NovikovWittModule K) : (-x).toWitt = -x.toWitt := rfl
@[simp, grind =] theorem sub_toWitt (x y : NovikovWittModule K) :
    (x - y).toWitt = x.toWitt - y.toWitt := rfl
@[simp, grind =] theorem smul_toWitt {S : Type*} [SMul S (NovikovWitt K)] (s : S)
    (x : NovikovWittModule K) : (s • x).toWitt = s • x.toWitt := rfl
@[simp, grind =] theorem mul_eq_zero (x y : NovikovWittModule K) : x * y = 0 := rfl

noncomputable instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (NovikovWittModule K) :=
  { add_assoc := fun _ _ _ ↦ NovikovWittModule.ext <| add_assoc _ _ _,
    zero_add := fun _ ↦ NovikovWittModule.ext <| zero_add _,
    add_zero := fun _ ↦ NovikovWittModule.ext <| add_zero _,
    nsmul := nsmulRec, zsmul := zsmulRec,
    sub_eq_add_neg := fun _ _ ↦ NovikovWittModule.ext <| sub_eq_add_neg _ _,
    neg_add_cancel := fun _ ↦ NovikovWittModule.ext <| neg_add_cancel _,
    add_comm := fun _ _ ↦ NovikovWittModule.ext <| add_comm _ _,
    left_distrib := fun _ _ _ ↦ NovikovWittModule.ext <| by simp,
    right_distrib := fun _ _ _ ↦ NovikovWittModule.ext <| by simp,
    zero_mul := fun _ ↦ rfl,
    mul_zero := fun _ ↦ rfl }

noncomputable instance instModule : Module K (NovikovWittModule K) :=
  { one_smul := fun _ ↦ NovikovWittModule.ext <| one_smul K _,
    mul_smul := fun _ _ _ ↦ NovikovWittModule.ext <| mul_smul _ _ _,
    smul_zero := fun _ ↦ NovikovWittModule.ext <| smul_zero _,
    smul_add := fun _ _ _ ↦ NovikovWittModule.ext <| smul_add _ _ _,
    add_smul := fun _ _ _ ↦ NovikovWittModule.ext <| add_smul _ _ _,
    zero_smul := fun _ ↦ NovikovWittModule.ext <| zero_smul K _ }

noncomputable instance instIsScalarTower :
    IsScalarTower K (NovikovWittModule K) (NovikovWittModule K) :=
  ⟨fun _ _ _ ↦ by simp⟩

noncomputable instance instSMulCommClass :
    SMulCommClass K (NovikovWittModule K) (NovikovWittModule K) :=
  ⟨fun _ _ _ ↦ by simp⟩

end Instances

/-- Canonical `K`-linear identification `NovikovWitt K ≃ₗ[K] NovikovWittModule K`. -/
noncomputable def linearEquiv (K : Type*) [CommRing K] :
    NovikovWitt K ≃ₗ[K] NovikovWittModule K where
  toFun x := ⟨x⟩
  invFun := toWitt
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Basis elements `wittModuleBasis K n` of `NovikovWittModule K`, corresponding to `f_{n - 1}`
for `n : ℕ` (so `wittModuleBasis K 0 = f_{-1}` and `wittModuleBasis K (j + 1) = f_j`). -/
noncomputable def wittModuleBasis (K : Type*) [CommRing K] (n : ℕ) : NovikovWittModule K :=
  ⟨wittBasis K n⟩

@[simp, grind =]
theorem toWitt_wittModuleBasis (K : Type*) [CommRing K] (n : ℕ) :
    (wittModuleBasis K n).toWitt = wittBasis K n := rfl

theorem wittModuleBasis_ne_zero (K : Type*) [CommRing K] [Nontrivial K] (n : ℕ) :
    wittModuleBasis K n ≠ 0 := by
  intro h
  exact wittBasis_ne_zero K n (congrArg toWitt h)

end NovikovWittModule

/-- Left action of `wittTwoSubalgebra K` on `NovikovWittModule K` induced by left multiplication in
`NovikovWitt K`. -/
noncomputable def wittLeftAct (K : Type*) [CommRing K] :
    wittTwoSubalgebra K →ₗ[K] NovikovWittModule K →ₗ[K] NovikovWittModule K where
  toFun r :=
    { toFun := fun m ↦ ⟨r.1 * m.toWitt⟩
      map_add' := fun _ _ ↦ NovikovWittModule.ext <| mul_add r.1 _ _
      map_smul' := fun c m ↦ NovikovWittModule.ext <| mul_smul_comm c r.1 m.toWitt }
  map_add' r₁ r₂ :=
    LinearMap.ext fun m ↦ NovikovWittModule.ext <| add_mul r₁.1 r₂.1 m.toWitt
  map_smul' c r :=
    LinearMap.ext fun m ↦ NovikovWittModule.ext <| smul_mul_assoc c r.1 m.toWitt

/-- Right action of `wittTwoSubalgebra K` on `NovikovWittModule K` induced by right
multiplication in `NovikovWitt K`. -/
noncomputable def wittRightAct (K : Type*) [CommRing K] :
    NovikovWittModule K →ₗ[K] wittTwoSubalgebra K →ₗ[K] NovikovWittModule K where
  toFun m :=
    { toFun := fun s ↦ ⟨m.toWitt * s.1⟩
      map_add' := fun _ _ ↦ NovikovWittModule.ext <| mul_add m.toWitt _ _
      map_smul' := fun c s ↦ NovikovWittModule.ext <| mul_smul_comm c m.toWitt s.1 }
  map_add' m₁ m₂ :=
    LinearMap.ext fun s ↦ NovikovWittModule.ext <| add_mul m₁.toWitt m₂.toWitt s.1
  map_smul' c m :=
    LinearMap.ext fun s ↦ NovikovWittModule.ext <| smul_mul_assoc c m.toWitt s.1

@[simp, grind =]
theorem wittLeftAct_apply_toWitt {K : Type*} [CommRing K] (r : wittTwoSubalgebra K)
    (m : NovikovWittModule K) :
    (wittLeftAct K r m).toWitt = r.1 * m.toWitt := rfl

@[simp, grind =]
theorem wittRightAct_apply_toWitt {K : Type*} [CommRing K] (m : NovikovWittModule K)
    (s : wittTwoSubalgebra K) :
    (wittRightAct K m s).toWitt = m.toWitt * s.1 := rfl

/-- The zero split extension `N = R ⊕ M` of `R = wittTwoSubalgebra K` by the abelian bimodule
`M = NovikovWittModule K`. -/
abbrev CharZeroSplitExt (K : Type*) [CommRing K] :=
  NonAssocSemidirect (wittTwoSubalgebra K) (NovikovWittModule K) (wittLeftAct K) (wittRightAct K)

private lemma charZeroSplitExt_mul_snd_toWitt {K : Type*} [CommRing K]
    (u v : CharZeroSplitExt K) :
    (u * v).snd.toWitt = u.fst.1 * v.snd.toWitt + u.snd.toWitt * v.fst.1 := by
  simp [NonAssocSemidirect.mul_snd]

private lemma charZeroSplitExt_associator_snd_toWitt {K : Type*} [CommRing K]
    (u v w : CharZeroSplitExt K) :
    (associator u v w).snd.toWitt =
      associator u.fst.1 v.fst.1 w.snd.toWitt +
        associator u.fst.1 v.snd.toWitt w.fst.1 +
        associator u.snd.toWitt v.fst.1 w.fst.1 := by
  simp only [associator_apply, NonAssocSemidirect.sub_snd, NovikovWittModule.sub_toWitt,
    charZeroSplitExt_mul_snd_toWitt, NonAssocSemidirect.mul_fst, NonUnitalSubalgebra.coe_mul,
    add_mul, mul_add]
  abel

/-- `CharZeroSplitExt K` is a left Novikov ring over any commutative ring `K`. -/
noncomputable instance instLeftNovikovRingCharZeroSplitExt (K : Type*) [CommRing K] :
    LeftNovikovRing (CharZeroSplitExt K) where
  assoc_symm' u v w := by
    apply NonAssocSemidirect.ext
    · exact LeftPreLieRing.assoc_symm u.fst v.fst w.fst
    · apply NovikovWittModule.ext
      rw [charZeroSplitExt_associator_snd_toWitt, charZeroSplitExt_associator_snd_toWitt,
        LeftPreLieRing.assoc_symm u.fst.1 v.fst.1 w.snd.toWitt,
        LeftPreLieRing.assoc_symm u.fst.1 v.snd.toWitt w.fst.1,
        LeftPreLieRing.assoc_symm u.snd.toWitt v.fst.1 w.fst.1]
      abel
  mul_right_comm' u v w := by
    apply NonAssocSemidirect.ext
    · exact LeftNovikovRing.mul_right_comm u.fst v.fst w.fst
    · apply NovikovWittModule.ext
      simp only [charZeroSplitExt_mul_snd_toWitt, NonAssocSemidirect.mul_fst,
        NonUnitalSubalgebra.coe_mul, add_mul]
      rw [LeftNovikovRing.mul_right_comm u.fst.1 v.fst.1 w.snd.toWitt,
        LeftNovikovRing.mul_right_comm u.fst.1 v.snd.toWitt w.fst.1,
        LeftNovikovRing.mul_right_comm u.snd.toWitt v.fst.1 w.fst.1]
      abel

/-- `CharZeroSplitExt K` is a left Novikov `K`-algebra over any commutative ring `K`. -/
noncomputable instance instLeftNovikovAlgebraCharZeroSplitExt (K : Type*) [CommRing K] :
    LeftNovikovAlgebra K (CharZeroSplitExt K) where

end SplitExtension

/-! ### 4. Lie solvability of index 3 and non-nilpotency of `[N, N]` -/

section Counterexample

/-- In `CharZeroSplitExt K`, the commutator of `(e_{-1}, 0)` and `(e_0, 0)` is `(e_{-1}, 0)`. -/
theorem charZeroSplitExt_lie_basis_sub (K : Type*) [CommRing K] :
    ⁅NonAssocSemidirect.inl (wittLeftAct K) (wittRightAct K) (wittSubBasisZero K),
      NonAssocSemidirect.inl (wittLeftAct K) (wittRightAct K) (wittSubBasisOne K)⁆ =
    NonAssocSemidirect.inl (wittLeftAct K) (wittRightAct K) (wittSubBasisZero K) := by
  apply NonAssocSemidirect.ext
  · apply Subtype.ext
    change wittBasis K 0 * wittBasis K 1 - wittBasis K 1 * wittBasis K 0 = wittBasis K 0
    simp
  · simp [Ring.lie_def]

/-- In `CharZeroSplitExt K`, `⁅(e_{-1}, 0), (0, f_j)⁆ = (j + 1) • (0, f_{j - 1})` for `j : ℕ`. -/
theorem charZeroSplitExt_lie_basis_mod (K : Type*) [CommRing K] (j : ℕ) :
    ⁅NonAssocSemidirect.inl (wittLeftAct K) (wittRightAct K) (wittSubBasisZero K),
      NonAssocSemidirect.inr (wittLeftAct K) (wittRightAct K)
        (NovikovWittModule.wittModuleBasis K (j + 1))⁆ =
    ((j + 1 : ℕ) : K) • NonAssocSemidirect.inr (wittLeftAct K) (wittRightAct K)
      (NovikovWittModule.wittModuleBasis K j) := by
  apply NonAssocSemidirect.ext
  · simp [Ring.lie_def]
  · apply NovikovWittModule.ext
    simp [Ring.lie_def, ← Nat.cast_smul_eq_nsmul K, Nat.cast_add, Nat.cast_one]

/-- The commutator subalgebra `K e_{-1} ⊕ M` of `CharZeroSplitExt K`. -/
noncomputable def charZeroCommSubalgebra (K : Type*) [CommRing K] :
    NonUnitalSubalgebra K (CharZeroSplitExt K) :=
  let fstToWitt : CharZeroSplitExt K →ₗ[K] NovikovWitt K :=
    { toFun := fun u ↦ u.fst.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ((Submodule.span K {wittBasis K 0}).comap fstToWitt).toNonUnitalSubalgebra
    fun {u v} hu hv ↦ by
      simp only [Submodule.mem_comap, Submodule.mem_span_singleton] at hu hv ⊢
      dsimp only [fstToWitt, LinearMap.coe_mk, AddHom.coe_mk] at hu hv ⊢
      rcases hu with ⟨a, ha⟩
      rcases hv with ⟨b, hb⟩
      refine ⟨0, ?_⟩
      change (0 : K) • wittBasis K 0 = u.fst.1 * v.fst.1
      rw [← ha, ← hb, smul_mul_assoc, mul_smul_comm, wittBasis_mul]
      simp

/-- Membership characterization for `charZeroCommSubalgebra K`. -/
theorem mem_charZeroCommSubalgebra_iff (K : Type*) [CommRing K] (u : CharZeroSplitExt K) :
    u ∈ charZeroCommSubalgebra K ↔ u.fst.val ∈ Submodule.span K {wittBasis K 0} :=
  Iff.rfl

private lemma wittBasis_mem_derivedSeries_one (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    NonAssocSemidirect.inr (wittLeftAct K) (wittRightAct K)
      (NovikovWittModule.wittModuleBasis K n) ∈
    LieAlgebra.derivedSeries K (CharZeroSplitExt K) 1 := by
  have hlie := charZeroSplitExt_lie_basis_mod K n
  have hmem : ⁅NonAssocSemidirect.inl (wittLeftAct K) (wittRightAct K) (wittSubBasisZero K),
      NonAssocSemidirect.inr (wittLeftAct K) (wittRightAct K)
        (NovikovWittModule.wittModuleBasis K (n + 1))⁆ ∈
      LieAlgebra.derivedSeries K (CharZeroSplitExt K) 1 := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie trivial trivial
  rw [hlie] at hmem
  have hne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hsmul := (LieAlgebra.derivedSeries K (CharZeroSplitExt K) 1).smul_mem
    (((n + 1 : ℕ) : K)⁻¹) hmem
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul

private lemma novikovWittModule_eq_sum_support {K : Type*} [CommRing K]
    (m : NovikovWittModule K) :
    let p : K[X] := GelfandDorfman.toGelfandDorfman m.toWitt
    m = ∑ i ∈ p.support, p.coeff i • NovikovWittModule.wittModuleBasis K i := by
  intro p
  let f : NovikovWittModule K →ₗ[K] K[X] :=
    GelfandDorfman.toGelfandDorfman.toLinearMap.comp
      (NovikovWittModule.linearEquiv K).symm.toLinearMap
  have hinj : Function.Injective f :=
    GelfandDorfman.toGelfandDorfman.injective.comp (NovikovWittModule.linearEquiv K).symm.injective
  apply hinj
  have hp : p = ∑ i ∈ p.support, p.coeff i • (X : K[X]) ^ i := by
    simpa only [smul_eq_C_mul, C_mul_X_pow_eq_monomial] using p.as_sum_support
  have hsym : ∀ x : NovikovWittModule K, (NovikovWittModule.linearEquiv K).symm x = x.toWitt :=
    fun _ ↦ rfl
  rw [map_sum]
  simpa [f, p, hsym, NovikovWittModule.toWitt_wittModuleBasis, toGelfandDorfman_wittBasis] using hp

private lemma inr_mem_derivedSeries_one (K : Type*) [Field K] [CharZero K]
    (m : NovikovWittModule K) :
    NonAssocSemidirect.inr (wittLeftAct K) (wittRightAct K) m ∈
      LieAlgebra.derivedSeries K (CharZeroSplitExt K) 1 := by
  rw [novikovWittModule_eq_sum_support m, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul]
  exact (LieAlgebra.derivedSeries K (CharZeroSplitExt K) 1).smul_mem _
    (wittBasis_mem_derivedSeries_one K i)

/-- Over a field `K` of characteristic zero, the first Lie derived ideal `[N, N]` of
`N = CharZeroSplitExt K` consists of all elements whose `R`-component lies in `K e_{-1}`. -/
theorem mem_derivedSeries_one_iff (K : Type*) [Field K] [CharZero K] (u : CharZeroSplitExt K) :
    u ∈ LieAlgebra.derivedSeries K (CharZeroSplitExt K) 1 ↔
      u.fst.val ∈ Submodule.span K {wittBasis K 0} := by
  constructor
  · intro hu
    have hspan : u ∈ Submodule.span K
        {⁅x, y⁆ | (x : CharZeroSplitExt K) (y : CharZeroSplitExt K)} := by
      rw [← LieAlgebra.coe_derivedSeries_one_eq]
      exact hu
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hspan
    rintro _ ⟨x, y, rfl⟩
    rcases wittTwoSubalgebra_lie_eq x.fst y.fst with ⟨c, hc⟩
    rw [Submodule.mem_span_singleton]
    exact ⟨c, hc.symm⟩
  · intro hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨a, ha⟩
    have hfst : u.fst = a • wittSubBasisZero K := Subtype.ext (by simpa using ha.symm)
    have hdecomp : u =
        a • NonAssocSemidirect.inl (wittLeftAct K) (wittRightAct K) (wittSubBasisZero K) +
          NonAssocSemidirect.inr (wittLeftAct K) (wittRightAct K) u.snd := by
      apply NonAssocSemidirect.ext
      · simp [hfst]
      · simp
    rw [hdecomp]
    have hzero : NonAssocSemidirect.inl (wittLeftAct K) (wittRightAct K) (wittSubBasisZero K) ∈
        LieAlgebra.derivedSeries K (CharZeroSplitExt K) 1 := by
      rw [← charZeroSplitExt_lie_basis_sub K, LieAlgebra.derivedSeries_def,
        LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie trivial trivial
    exact (LieAlgebra.derivedSeries K (CharZeroSplitExt K) 1).add_mem
      ((LieAlgebra.derivedSeries K (CharZeroSplitExt K) 1).smul_mem a hzero)
      (inr_mem_derivedSeries_one K u.snd)

/-- Identification of `LieAlgebra.derivedSeries K (CharZeroSplitExt K) 1` with
`charZeroCommSubalgebra K`. -/
theorem derivedSeries_one_eq_charZeroCommSubalgebra (K : Type*) [Field K] [CharZero K] :
    (LieAlgebra.derivedSeries K (CharZeroSplitExt K) 1 : Submodule K (CharZeroSplitExt K)) =
      (charZeroCommSubalgebra K).toSubmodule := by
  ext u
  change u ∈ LieAlgebra.derivedSeries K (CharZeroSplitExt K) 1 ↔ u ∈ charZeroCommSubalgebra K
  exact (mem_derivedSeries_one_iff K u).trans (mem_charZeroCommSubalgebra_iff K u).symm

/-- Over a field `K` of characteristic zero, `charZeroCommSubalgebra K` coincides with the canonical
commutator ideal `commSubalgebra K (CharZeroSplitExt K) two_ne_zero`. -/
theorem charZeroCommSubalgebra_eq_commSubalgebra (K : Type*) [Field K] [CharZero K] :
    charZeroCommSubalgebra K = commSubalgebra K (CharZeroSplitExt K) two_ne_zero := by
  apply SetLike.coe_injective
  change ((charZeroCommSubalgebra K).toSubmodule : Set (CharZeroSplitExt K)) =
    (commSubalgebra K (CharZeroSplitExt K) two_ne_zero).toSubmodule
  rw [← derivedSeries_one_eq_charZeroCommSubalgebra K, commSubalgebra_toSubmodule,
    commSubmodule_def, LieAlgebra.coe_derivedSeries_one_eq]
  congr 2
  ext z
  simp only [Set.mem_ofPred_eq, Submodule.mem_top, true_and]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩

private lemma wittBasis_mem_derivedSeries_two (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    NonAssocSemidirect.inr (wittLeftAct K) (wittRightAct K)
      (NovikovWittModule.wittModuleBasis K n) ∈
    LieAlgebra.derivedSeries K (CharZeroSplitExt K) 2 := by
  have hlie := charZeroSplitExt_lie_basis_mod K n
  have hleft : NonAssocSemidirect.inl (wittLeftAct K) (wittRightAct K) (wittSubBasisZero K) ∈
      LieAlgebra.derivedSeries K (CharZeroSplitExt K) 1 := by
    rw [mem_derivedSeries_one_iff]
    exact Submodule.subset_span (by simp)
  have hright := wittBasis_mem_derivedSeries_one K (n + 1)
  have hmem : ⁅NonAssocSemidirect.inl (wittLeftAct K) (wittRightAct K) (wittSubBasisZero K),
      NonAssocSemidirect.inr (wittLeftAct K) (wittRightAct K)
        (NovikovWittModule.wittModuleBasis K (n + 1))⁆ ∈
      LieAlgebra.derivedSeries K (CharZeroSplitExt K) 2 := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
    exact LieSubmodule.lie_mem_lie hleft hright
  rw [hlie] at hmem
  have hne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hsmul := (LieAlgebra.derivedSeries K (CharZeroSplitExt K) 2).smul_mem
    (((n + 1 : ℕ) : K)⁻¹) hmem
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul

/-- Over a field `K` of characteristic zero, the second Lie derived ideal `[[N, N], [N, N]]` of
`N = CharZeroSplitExt K` coincides with the ideal `0 ⊕ M`. -/
theorem mem_derivedSeries_two_iff (K : Type*) [Field K] [CharZero K] (u : CharZeroSplitExt K) :
    u ∈ LieAlgebra.derivedSeries K (CharZeroSplitExt K) 2 ↔ u.fst = 0 := by
  constructor
  · intro hu
    have hspan : u ∈ Submodule.span K {⁅x, y⁆ |
        (x ∈ LieAlgebra.derivedSeries K (CharZeroSplitExt K) 1)
        (y ∈ LieAlgebra.derivedSeries K (CharZeroSplitExt K) 1)} := by
      rw [← LieSubmodule.lieIdeal_oper_eq_linear_span']
      exact hu
    refine Submodule.span_induction ?_ rfl
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun c _ _ ha ↦ by simp [ha]) hspan
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [mem_derivedSeries_one_iff, Submodule.mem_span_singleton] at hx hy
    rcases hx with ⟨a, ha⟩
    rcases hy with ⟨b, hb⟩
    apply Subtype.ext
    change x.fst.1 * y.fst.1 - y.fst.1 * x.fst.1 = 0
    rw [← ha, ← hb, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_smul, mul_comm b a, sub_self]
  · intro hfst
    have hdecomp : u = NonAssocSemidirect.inr (wittLeftAct K) (wittRightAct K) u.snd := by
      apply NonAssocSemidirect.ext
      · exact hfst
      · rfl
    rw [hdecomp, novikovWittModule_eq_sum_support u.snd, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    exact (LieAlgebra.derivedSeries K (CharZeroSplitExt K) 2).smul_mem _
      (wittBasis_mem_derivedSeries_two K i)

/-- The second Lie derived ideal of `CharZeroSplitExt K` is nontrivial (`derivedSeries 2 ≠ ⊥`). -/
theorem charZeroSplitExt_derivedSeries_two_ne_bot (K : Type*) [Field K] [CharZero K] :
    LieAlgebra.derivedSeries K (CharZeroSplitExt K) 2 ≠ ⊥ := by
  intro hbot
  let z : CharZeroSplitExt K :=
    NonAssocSemidirect.inr (wittLeftAct K) (wittRightAct K)
      (NovikovWittModule.wittModuleBasis K 0)
  have hz : z ∈ LieAlgebra.derivedSeries K (CharZeroSplitExt K) 2 :=
    (mem_derivedSeries_two_iff K z).mpr rfl
  rw [hbot, LieSubmodule.mem_bot] at hz
  exact NovikovWittModule.wittModuleBasis_ne_zero K 0 (congrArg NonAssocSemidirect.snd hz)

/-- The third Lie derived ideal of `CharZeroSplitExt K` vanishes (`derivedSeries 3 = ⊥`). -/
theorem charZeroSplitExt_derivedSeries_three (K : Type*) [Field K] [CharZero K] :
    LieAlgebra.derivedSeries K (CharZeroSplitExt K) 3 = ⊥ := by
  rw [eq_bot_iff, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lie_le_iff]
  intro x hx y hy
  rw [mem_derivedSeries_two_iff] at hx hy
  rw [LieSubmodule.mem_bot]
  apply NonAssocSemidirect.ext
  · change x.fst * y.fst - y.fst * x.fst = 0
    simp [hx, hy]
  · apply NovikovWittModule.ext
    change (x * y - y * x).snd.toWitt = 0
    simp [hx, hy]

/-- Over a field `K` of characteristic zero, `CharZeroSplitExt K` has Lie derived length `3`. -/
theorem charZeroSplitExt_derivedLength (K : Type*) [Field K] [CharZero K] :
    LieAlgebra.derivedLength K (CharZeroSplitExt K) = 3 := by
  rw [LieAlgebra.derivedLength, LieAlgebra.derivedSeries_of_derivedLength_succ,
    LieAlgebra.abelian_iff_derived_succ_eq_bot]
  exact ⟨charZeroSplitExt_derivedSeries_three K, charZeroSplitExt_derivedSeries_two_ne_bot K⟩

/-- `CharZeroSplitExt K` is a Lie-solvable Novikov algebra over any field `K` of characteristic
zero. -/
theorem charZeroSplitExt_lie_isSolvable (K : Type*) [Field K] [CharZero K] :
    LieAlgebra.IsSolvable (CharZeroSplitExt K) :=
  LieAlgebra.IsSolvable.mk (R := K) (charZeroSplitExt_derivedSeries_three K)

private noncomputable def commSubLeftGen (K : Type*) [CommRing K] : charZeroCommSubalgebra K :=
  ⟨NonAssocSemidirect.inl (wittLeftAct K) (wittRightAct K) (wittSubBasisZero K),
    by rw [mem_charZeroCommSubalgebra_iff]; exact Submodule.subset_span (by simp)⟩

private noncomputable def commSubModBasis (K : Type*) [CommRing K] (m : ℕ) :
    charZeroCommSubalgebra K :=
  ⟨NonAssocSemidirect.inr (wittLeftAct K) (wittRightAct K)
      (NovikovWittModule.wittModuleBasis K m),
    by simp [mem_charZeroCommSubalgebra_iff]⟩

private noncomputable def leftActionPow {K : Type*} [CommRing K] :
    ℕ → charZeroCommSubalgebra K → charZeroCommSubalgebra K
  | 0, x => x
  | j + 1, x => commSubLeftGen K * leftActionPow j x

private lemma leftActionPow_succ_right {K : Type*} [CommRing K] (j : ℕ)
    (x : charZeroCommSubalgebra K) :
    leftActionPow (j + 1) x = leftActionPow j (commSubLeftGen K * x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change commSubLeftGen K * leftActionPow (j + 1) x =
      commSubLeftGen K * leftActionPow j (commSubLeftGen K * x)
    rw [ih]

private lemma leftActionPow_smul {K : Type*} [CommRing K] (j : ℕ) (c : K)
    (x : charZeroCommSubalgebra K) :
    leftActionPow j (c • x) = c • leftActionPow j x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [leftActionPow, ih, mul_smul_comm]

private lemma commSubLeftGen_mul_modBasis (K : Type*) [CommRing K] (m : ℕ) :
    commSubLeftGen K * commSubModBasis K (m + 1) = ((m + 1 : ℕ) : K) • commSubModBasis K m := by
  apply Subtype.ext
  apply NonAssocSemidirect.ext
  · simp [commSubLeftGen, commSubModBasis]
  · apply NovikovWittModule.ext
    simp [commSubLeftGen, commSubModBasis, ← Nat.cast_smul_eq_nsmul K, Nat.cast_add, Nat.cast_one]

private lemma leftActionPow_modBasis (K : Type*) [CommRing K] (m : ℕ) :
    leftActionPow m (commSubModBasis K m) = (Nat.factorial m : K) • commSubModBasis K 0 := by
  induction m with
  | zero => simp [leftActionPow]
  | succ m ih =>
    rw [leftActionPow_succ_right, commSubLeftGen_mul_modBasis, leftActionPow_smul, ih,
      smul_smul, Nat.factorial_succ, Nat.cast_mul]

private lemma leftActionPow_mem_lowerPower (K : Type*) [CommRing K] (j : ℕ)
    (x : charZeroCommSubalgebra K) :
    leftActionPow j x ∈ NonAssocAlgebra.lowerPower K (charZeroCommSubalgebra K) (j + 1) := by
  induction j with
  | zero => simp [leftActionPow]
  | succ j ih =>
    change commSubLeftGen K * leftActionPow j x ∈
      NonAssocAlgebra.lowerPower K (charZeroCommSubalgebra K) (j + 2)
    rw [show j + 2 = 1 + (j + 1) by omega]
    exact NonAssocAlgebra.mul_mem_lowerPower (by omega) (by omega) (by simp) ih

/-- Over a field `K` of characteristic zero, the commutator ideal `charZeroCommSubalgebra K` of
`CharZeroSplitExt K` is not nilpotent. -/
theorem charZeroSplitExt_commSubalgebra_not_isNilpotent (K : Type*) [Field K] [CharZero K] :
    ¬ NonAssocAlgebra.IsNilpotent K (charZeroCommSubalgebra K) := by
  rintro ⟨k, hk, hbot⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hmem := leftActionPow_mem_lowerPower K m (commSubModBasis K m)
  rw [hbot, Submodule.mem_bot, leftActionPow_modBasis] at hmem
  have hne : (Nat.factorial m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hb0 : commSubModBasis K 0 = 0 := (smul_eq_zero.mp hmem).resolve_left hne
  exact NovikovWittModule.wittModuleBasis_ne_zero K 0
    (congrArg (fun x : charZeroCommSubalgebra K ↦ x.1.snd) hb0)

/-- Over a field `K` of characteristic zero, the commutator ideal `commSubalgebra K
(CharZeroSplitExt K) two_ne_zero` is not nilpotent. -/
theorem charZeroSplitExt_comm_ideal_not_isNilpotent (K : Type*) [Field K] [CharZero K] :
    ¬ NonAssocAlgebra.IsNilpotent K (commSubalgebra K (CharZeroSplitExt K) two_ne_zero) := by
  rw [← charZeroCommSubalgebra_eq_commSubalgebra K]
  exact charZeroSplitExt_commSubalgebra_not_isNilpotent K

end Counterexample

end Papers.arxiv_2112_13457

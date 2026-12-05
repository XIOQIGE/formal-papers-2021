module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr A. Pypka, "Relationships between the generalized central series of Leibniz algebras",
arXiv:2105.02610 (2021-05-06), https://arxiv.org/abs/2105.02610. Original paper copyright (c)
2021 Aleksandr A. Pypka, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_02610.TheoremB
import Mathlib.Algebra.Field.ZMod

/-!
# Counterexample to the Subalgebra-Restriction Step in Section 3

Concrete 4-dimensional left Leibniz algebra over `ZMod 2` accompanying Aleksandr A. Pypka,
*Relationships between the generalized central series of Leibniz algebras*
(`main.tex`, Section 3, lines 201–205; `arXiv:2105.02610` dated
`2021-05-06`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

On `L = Papers.arxiv_2105_02610.Section3Line203Counterexample` with `D = Ad^l(L)`, all standing
assumptions and all hypotheses of `Papers.arxiv_2105_02610.theoremB_explicit` hold (`k = 0`,
`m = 2`, `t = 2`), while the `D`-invariant subalgebra `K = γ_2(L, D) ⊔ Z_1` (`r = dim(K / Z_1) = 1`,
`dim(K / A_K(D|_K)) = 1`) satisfies `0 < dim(D|_K / Ad^l(K))` and
`r(k + r) = 1 < 2 = dim([K, D])`. Meanwhile, `theoremB_explicit` holds unconditionally
(`dim γ_3(L, D) = 2 ≤ baerBound 0 2 2 = 16`).

## Main declarations

- `Papers.arxiv_2105_02610.Section3Line203Counterexample`: 4-dimensional left Leibniz algebra
  over `ZMod 2` with bracket
  `⁅(a₁, b₁, c₁, d₁), (a₂, b₂, c₂, d₂)⁆ = (0, a₁ * b₂ + b₁ * a₂, 0, b₁ * b₂ + a₁ * c₂)`.
- `Papers.arxiv_2105_02610.Section3Line203Counterexample.KSubalgebra`,
  `Papers.arxiv_2105_02610.Section3Line203Counterexample.kSubalgebra_toSubmodule_eq`,
  `Papers.arxiv_2105_02610.Section3Line203Counterexample.kSubalgebra_isDInvariant`: the
  `D`-invariant subalgebra `K = γ_2(L, D) ⊔ Z_1` of dimension `2`.
- `Papers.arxiv_2105_02610.Section3Line203Counterexample`:
  - `dCenter_restrictDerivSubalgebra_toSubmodule_eq`
  - `finrank_kSubalgebra_quot_dCenter_restrictDerivSubalgebra`
  - `finrank_restrictDerivSubalgebra_quot_adIdeal_pos`
  - `finrank_dBracket_kSubalgebra`
  codimension and restricted-derivation dimensions on `KSubalgebra`.
- `Papers.arxiv_2105_02610.Section3Line203Counterexample.section3_line203_counterexample`:
  simultaneous verification of all Theorem B hypotheses (`k = 0`, `m = 2`, `t = 2`),
  `dim(K / Z_1) = dim(K / A_K(D|_K)) = 1`, `0 < dim(D|_K / Ad^l(K))`, and
  `1 * (0 + 1) < dim([K, D]) = 2`.
- `Papers.arxiv_2105_02610.Section3Line203Counterexample.theoremB_holds`: verification that
  `Papers.arxiv_2105_02610.theoremB_explicit` holds on `Section3Line203Counterexample`
  (`finrank (ZMod 2) (lowerDCentralSeries L D 3) = 2 ≤ baerBound 0 2 2 = 16`).

## Source correspondence

- `main.tex`, Section 3 (lines 201–205):
  `Papers.arxiv_2105_02610.Section3Line203Counterexample`,
  `Papers.arxiv_2105_02610.Section3Line203Counterexample.section3_line203_counterexample`,
  `Papers.arxiv_2105_02610.Section3Line203Counterexample.theoremB_holds`.

## Formalization notes

- **Section 3, line 203 intermediate proof step (statement of Theorem B unaffected)**: In the
  inductive step of Theorem B (`main.tex`, lines 201–205; `arXiv:2105.02610v1`), the preprint sets
  `K / Z_1 = γ_m(L / Z_1, η(D))` (`r = dim_F(K / Z_1) ≤ β(k, m - 1, t)`) and applies Theorem A to
  `K` to assert `dim_F([K, D]) ≤ r(k + r)`. Because inner left-adjoint derivations `l_a` with
  `a ∈ L \ K` need not restrict to inner derivations of `K`, `dim_F(D|_K / Ad^l(K))` can exceed
  `k = dim_F(D / Ad^l(L))` and `dim_F([K, D])` can exceed `r(k + r)`.
  `Papers.arxiv_2105_02610.Section3Line203Counterexample` disproves both intermediate claims at
  `k = 0`, `m = 2`, `t = 2`, `r = 1`, `dim_F([K, D]) = 2`, while
  `Papers.arxiv_2105_02610.Section3Line203Counterexample.theoremB_holds` confirms that
  `Papers.arxiv_2105_02610.theoremB_explicit` holds on the same algebra (`2 ≤ 16`). See
  `Papers/arxiv_2105_02610/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2105_02610

open LeftLeibnizAlgebra LeftLeibnizDerivation

/-- Four-dimensional left Leibniz algebra over `ZMod 2` with bracket
`⁅(a₁, b₁, c₁, d₁), (a₂, b₂, c₂, d₂)⁆ = (0, a₁ * b₂ + b₁ * a₂, 0, b₁ * b₂ + a₁ * c₂)`. -/
@[expose] def Section3Line203Counterexample : Type :=
  ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

namespace Section3Line203Counterexample

section

/-- Local primality witness enabling the `Field (ZMod 2)` instance. -/
local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Quadruple constructor `(a, b, c, d)` on `Section3Line203Counterexample`. -/
@[expose] def mk (a b c d : ZMod 2) : Section3Line203Counterexample := (a, b, c, d)

@[simp] theorem c1_mk (a b c d : ZMod 2) : (mk a b c d).1 = a := rfl
@[simp] theorem c2_mk (a b c d : ZMod 2) : (mk a b c d).2.1 = b := rfl
@[simp] theorem c3_mk (a b c d : ZMod 2) : (mk a b c d).2.2.1 = c := rfl
@[simp] theorem c4_mk (a b c d : ZMod 2) : (mk a b c d).2.2.2 = d := rfl

@[ext] theorem ext {x y : Section3Line203Counterexample}
    (h₁ : x.1 = y.1) (h₂ : x.2.1 = y.2.1) (h₃ : x.2.2.1 = y.2.2.1) (h₄ : x.2.2.2 = y.2.2.2) :
    x = y :=
  Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ h₄))

/-- Additive commutative group structure on `Section3Line203Counterexample`. -/
instance instAddCommGroup : AddCommGroup Section3Line203Counterexample :=
  inferInstanceAs (AddCommGroup (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))

/-- `ZMod 2`-module structure on `Section3Line203Counterexample`. -/
instance instModule : Module (ZMod 2) Section3Line203Counterexample :=
  inferInstanceAs (Module (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))

/-- Bracket `⁅(a₁, b₁, c₁, d₁), (a₂, b₂, c₂, d₂)⁆ =
(0, a₁ * b₂ + b₁ * a₂, 0, b₁ * b₂ + a₁ * c₂)` on `Section3Line203Counterexample`. -/
instance instBracket :
    Bracket Section3Line203Counterexample Section3Line203Counterexample where
  bracket x y := (0, x.1 * y.2.1 + x.2.1 * y.1, 0, x.2.1 * y.2.1 + x.1 * y.2.2.1)

@[simp] theorem zero_c1 : (0 : Section3Line203Counterexample).1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : Section3Line203Counterexample).2.1 = 0 := rfl
@[simp] theorem zero_c3 : (0 : Section3Line203Counterexample).2.2.1 = 0 := rfl
@[simp] theorem zero_c4 : (0 : Section3Line203Counterexample).2.2.2 = 0 := rfl
@[simp] theorem add_c1 (x y : Section3Line203Counterexample) : (x + y).1 = x.1 + y.1 := rfl
@[simp] theorem add_c2 (x y : Section3Line203Counterexample) : (x + y).2.1 = x.2.1 + y.2.1 := rfl
@[simp] theorem add_c3 (x y : Section3Line203Counterexample) :
    (x + y).2.2.1 = x.2.2.1 + y.2.2.1 := rfl
@[simp] theorem add_c4 (x y : Section3Line203Counterexample) :
    (x + y).2.2.2 = x.2.2.2 + y.2.2.2 := rfl
@[simp] theorem smul_c1 (r : ZMod 2) (x : Section3Line203Counterexample) :
    (r • x).1 = r * x.1 := rfl
@[simp] theorem smul_c2 (r : ZMod 2) (x : Section3Line203Counterexample) :
    (r • x).2.1 = r * x.2.1 := rfl
@[simp] theorem smul_c3 (r : ZMod 2) (x : Section3Line203Counterexample) :
    (r • x).2.2.1 = r * x.2.2.1 := rfl
@[simp] theorem smul_c4 (r : ZMod 2) (x : Section3Line203Counterexample) :
    (r • x).2.2.2 = r * x.2.2.2 := rfl
@[simp] theorem lie_c1 (x y : Section3Line203Counterexample) :
    (⁅x, y⁆ : Section3Line203Counterexample).1 = 0 := rfl
@[simp] theorem lie_c2 (x y : Section3Line203Counterexample) :
    (⁅x, y⁆ : Section3Line203Counterexample).2.1 = x.1 * y.2.1 + x.2.1 * y.1 := rfl
@[simp] theorem lie_c3 (x y : Section3Line203Counterexample) :
    (⁅x, y⁆ : Section3Line203Counterexample).2.2.1 = 0 := rfl
@[simp] theorem lie_c4 (x y : Section3Line203Counterexample) :
    (⁅x, y⁆ : Section3Line203Counterexample).2.2.2 = x.2.1 * y.2.1 + x.1 * y.2.2.1 := rfl
@[simp] theorem mk_lie_mk (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ZMod 2) :
    ⁅mk a₁ b₁ c₁ d₁, mk a₂ b₂ c₂ d₂⁆ =
      mk 0 (a₁ * b₂ + b₁ * a₂) 0 (b₁ * b₂ + a₁ * c₂) := rfl

/-- `LeftLeibnizRing` instance on `Section3Line203Counterexample`. -/
instance instLeftLeibnizRing : LeftLeibnizRing Section3Line203Counterexample where
  add_lie x y z := by
    refine ext (add_zero 0).symm ?_ (add_zero 0).symm ?_
    · change (x.1 + y.1) * z.2.1 + (x.2.1 + y.2.1) * z.1 =
        (x.1 * z.2.1 + x.2.1 * z.1) + (y.1 * z.2.1 + y.2.1 * z.1); ring
    · change (x.2.1 + y.2.1) * z.2.1 + (x.1 + y.1) * z.2.2.1 =
        (x.2.1 * z.2.1 + x.1 * z.2.2.1) + (y.2.1 * z.2.1 + y.1 * z.2.2.1); ring
  lie_add x y z := by
    refine ext (add_zero 0).symm ?_ (add_zero 0).symm ?_
    · change x.1 * (y.2.1 + z.2.1) + x.2.1 * (y.1 + z.1) =
        (x.1 * y.2.1 + x.2.1 * y.1) + (x.1 * z.2.1 + x.2.1 * z.1); ring
    · change x.2.1 * (y.2.1 + z.2.1) + x.1 * (y.2.2.1 + z.2.2.1) =
        (x.2.1 * y.2.1 + x.1 * y.2.2.1) + (x.2.1 * z.2.1 + x.1 * z.2.2.1); ring
  leibniz_lie x y z := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    refine ext (add_zero 0).symm ?_ (add_zero 0).symm ?_
    · change x.1 * (y.1 * z.2.1 + y.2.1 * z.1) + x.2.1 * 0 =
        (0 * z.2.1 + (x.1 * y.2.1 + x.2.1 * y.1) * z.1) +
          (y.1 * (x.1 * z.2.1 + x.2.1 * z.1) + y.2.1 * 0)
      have hring : (x.1 * (y.1 * z.2.1 + y.2.1 * z.1) + x.2.1 * 0) -
          ((0 * z.2.1 + (x.1 * y.2.1 + x.2.1 * y.1) * z.1) +
            (y.1 * (x.1 * z.2.1 + x.2.1 * z.1) + y.2.1 * 0)) =
          -(2 : ZMod 2) * (x.2.1 * y.1 * z.1) := by ring
      exact sub_eq_zero.mp (by rw [hring, h2, neg_zero, zero_mul])
    · change x.2.1 * (y.1 * z.2.1 + y.2.1 * z.1) + x.1 * 0 =
        ((x.1 * y.2.1 + x.2.1 * y.1) * z.2.1 + 0 * z.2.2.1) +
          (y.2.1 * (x.1 * z.2.1 + x.2.1 * z.1) + y.1 * 0)
      have hring : (x.2.1 * (y.1 * z.2.1 + y.2.1 * z.1) + x.1 * 0) -
          (((x.1 * y.2.1 + x.2.1 * y.1) * z.2.1 + 0 * z.2.2.1) +
            (y.2.1 * (x.1 * z.2.1 + x.2.1 * z.1) + y.1 * 0)) =
          -(2 : ZMod 2) * (x.1 * y.2.1 * z.2.1) := by ring
      exact sub_eq_zero.mp (by rw [hring, h2, neg_zero, zero_mul])

/-- `LeftLeibnizAlgebra (ZMod 2)` instance on `Section3Line203Counterexample`. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra (ZMod 2) Section3Line203Counterexample where
  smul_lie r x y := by
    refine ext (mul_zero r).symm ?_ (mul_zero r).symm ?_
    · change (r * x.1) * y.2.1 + (r * x.2.1) * y.1 = r * (x.1 * y.2.1 + x.2.1 * y.1); ring
    · change (r * x.2.1) * y.2.1 + (r * x.1) * y.2.2.1 = r * (x.2.1 * y.2.1 + x.1 * y.2.2.1); ring
  lie_smul r x y := by
    refine ext (mul_zero r).symm ?_ (mul_zero r).symm ?_
    · change x.1 * (r * y.2.1) + x.2.1 * (r * y.1) = r * (x.1 * y.2.1 + x.2.1 * y.1); ring
    · change x.2.1 * (r * y.2.1) + x.1 * (r * y.2.2.1) = r * (x.2.1 * y.2.1 + x.1 * y.2.2.1); ring

/-- `Section3Line203Counterexample` is a finite `ZMod 2`-module. -/
instance instModuleFinite : Module.Finite (ZMod 2) Section3Line203Counterexample :=
  (LinearEquiv.refl (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)).finiteDimensional

/-- Characterization of the center (`dCenter` for `D = adSubalgebra`) of
`Section3Line203Counterexample`. -/
theorem mem_dCenter_adSubalgebra_iff {x : Section3Line203Counterexample} :
    x ∈ LeftLeibnizAlgebra.dCenter Section3Line203Counterexample
        (LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample) le_rfl ↔
      x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2.1 = 0 := by
  rw [dCenter_adSubalgebra_eq_center, mem_center_iff]
  constructor
  · rintro ⟨hL, hR⟩
    have hb : x.2.1 = 0 := by
      simpa using congrArg (fun u : Section3Line203Counterexample ↦ u.2.1) (hL (mk 1 0 0 0))
    have ha : x.1 = 0 := by
      simpa using congrArg (fun u : Section3Line203Counterexample ↦ u.2.1) (hL (mk 0 1 0 0))
    have hc : x.2.2.1 = 0 := by
      simpa [hb] using congrArg (fun u : Section3Line203Counterexample ↦ u.2.2.2) (hR (mk 1 0 0 0))
    exact ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨fun _ ↦ by refine ext rfl ?_ rfl ?_ <;> simp [ha, hb],
      fun _ ↦ by refine ext rfl ?_ rfl ?_ <;> simp [ha, hb, hc]⟩

/-- Characterization of the second upper central ideal (`x.1 = 0 ∧ x.2.1 = 0`). -/
theorem mem_upperDCentralSeries_two_iff {x : Section3Line203Counterexample} :
    x ∈ LeftLeibnizAlgebra.upperDCentralSeries Section3Line203Counterexample
        (LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample) le_rfl 2 ↔
      x.1 = 0 ∧ x.2.1 = 0 := by
  rw [← (one_add_one_eq_two : (1 : Ordinal.{0}) + 1 = 2), upperDCentralSeries_add_one,
    upperDCentralSeries_one, mem_upperDCentralStep_iff]
  constructor
  · rintro ⟨_, hL⟩
    exact ⟨by simpa using (mem_dCenter_adSubalgebra_iff.mp (hL (mk 0 1 0 0))).2.1,
      by simpa using (mem_dCenter_adSubalgebra_iff.mp (hL (mk 1 0 0 0))).2.1⟩
  · rintro ⟨ha, hb⟩
    refine ⟨fun α hα ↦ ?_, fun _ ↦ mem_dCenter_adSubalgebra_iff.mpr ⟨rfl, by simp [ha, hb], rfl⟩⟩
    obtain ⟨y, rfl⟩ := (mem_adSubalgebra_iff (ZMod 2) _).mp hα
    rw [leftMulDeriv_apply]
    exact mem_dCenter_adSubalgebra_iff.mpr ⟨rfl, by simp [ha, hb], rfl⟩

/-- Stabilization of the upper central series of `Section3Line203Counterexample` at step `2`. -/
theorem upperDCentralSeries_two_eq_three :
    LeftLeibnizAlgebra.upperDCentralSeries Section3Line203Counterexample
        (LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample) le_rfl 2 =
      LeftLeibnizAlgebra.upperDCentralSeries Section3Line203Counterexample
        (LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample) le_rfl
        (2 + 1) := by
  refine le_antisymm (upperDCentralSeries_le_add_one _ _ _ 2) fun x hx ↦ ?_
  rw [upperDCentralSeries_add_one, mem_upperDCentralStep_iff] at hx
  exact mem_upperDCentralSeries_two_iff.mpr
    ⟨by simpa using (mem_upperDCentralSeries_two_iff.mp (hx.2 (mk 0 1 0 0))).2,
     by simpa using (mem_upperDCentralSeries_two_iff.mp (hx.2 (mk 1 0 0 0))).2⟩

/-- The upper central length of `Section3Line203Counterexample` for `D = adSubalgebra` is `2`. -/
theorem upperDCentralLength_eq_two :
    LeftLeibnizAlgebra.upperDCentralLength Section3Line203Counterexample
      (LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample) le_rfl = 2 := by
  let D := adSubalgebra (ZMod 2) Section3Line203Counterexample
  refine upperDCentralLength_eq_two_of_stabilize D le_rfl
    upperDCentralSeries_two_eq_three (fun hbot ↦ ?_) (fun h21 ↦ ?_)
  · have hmem : mk 0 0 0 1 ∈ dCenter Section3Line203Counterexample D le_rfl :=
      mem_dCenter_adSubalgebra_iff.mpr ⟨rfl, rfl, rfl⟩
    rw [hbot, LeftLeibnizIdeal.mem_bot] at hmem
    exact one_ne_zero (congrArg (fun u : Section3Line203Counterexample ↦ u.2.2.2) hmem)
  · have hmem : mk 0 0 1 0 ∈ upperDCentralSeries Section3Line203Counterexample D le_rfl 2 :=
      mem_upperDCentralSeries_two_iff.mpr ⟨rfl, rfl⟩
    rw [h21, mem_dCenter_adSubalgebra_iff] at hmem
    exact one_ne_zero hmem.2.2

/-- Characterization of the upper hypercenter of `Section3Line203Counterexample`. -/
theorem mem_upperDHypercenter_iff {x : Section3Line203Counterexample} :
    x ∈ LeftLeibnizAlgebra.upperDHypercenter Section3Line203Counterexample
        (LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample) le_rfl ↔
      x.1 = 0 ∧ x.2.1 = 0 := by
  rw [upperDHypercenter_def, upperDCentralLength_eq_two, mem_upperDCentralSeries_two_iff]

/-- Linear equivalence `(L ⧸ upperDHypercenter L D le_rfl) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)`. -/
noncomputable def quotientUpperDHypercenterEquiv :
    (Section3Line203Counterexample ⧸
      LeftLeibnizAlgebra.upperDHypercenter Section3Line203Counterexample
        (LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample) le_rfl) ≃ₗ[ZMod 2]
      (Fin 2 → ZMod 2) :=
  let Z := upperDHypercenter Section3Line203Counterexample
    (adSubalgebra (ZMod 2) Section3Line203Counterexample) le_rfl
  let proj : Section3Line203Counterexample →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun x ↦ ![x.1, x.2.1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  let sect : (Fin 2 → ZMod 2) →ₗ[ZMod 2] Section3Line203Counterexample :=
    { toFun := fun v ↦ mk (v 0) (v 1) 0 0
      map_add' := fun _ _ ↦ ext rfl rfl (add_zero 0).symm (add_zero 0).symm
      map_smul' := fun r _ ↦ ext rfl rfl (mul_zero r).symm (mul_zero r).symm }
  quotEquivOfRetract Z.toSubmodule proj sect
    (fun x hx ↦ by
      obtain ⟨ha, hb⟩ := mem_upperDHypercenter_iff.mp hx
      ext i; fin_cases i
      · exact ha
      · exact hb)
    (fun v ↦ by ext i; fin_cases i <;> rfl)
    (fun x ↦ mem_upperDHypercenter_iff.mpr ⟨sub_self x.1, sub_self x.2.1⟩)

/-- `L ⧸ upperDHypercenter L D le_rfl` has dimension `2` over `ZMod 2`. -/
theorem finrank_quotient_upperDHypercenter :
    Module.finrank (ZMod 2)
      (Section3Line203Counterexample ⧸
        LeftLeibnizAlgebra.upperDHypercenter Section3Line203Counterexample
          (LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample) le_rfl) = 2 :=
  quotientUpperDHypercenterEquiv.finrank_eq.trans (Module.finrank_fin_fun (ZMod 2))

/-- The `D`-invariant subalgebra `K = {(0, b, 0, d)}` (`= γ_2(L, D) ⊔ Z_1`) of
`Section3Line203Counterexample`. -/
def KSubalgebra : LeftLeibnizSubalgebra (ZMod 2) Section3Line203Counterexample where
  carrier := {x | x.1 = 0 ∧ x.2.2.1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by rw [add_c1, ha.1, hb.1, add_zero], by rw [add_c3, ha.2, hb.2, add_zero]⟩
  smul_mem' r _ ha := ⟨by rw [smul_c1, ha.1, mul_zero], by rw [smul_c3, ha.2, mul_zero]⟩
  lie_mem' _ _ := ⟨rfl, rfl⟩

@[simp] theorem mem_kSubalgebra_iff {x : Section3Line203Counterexample} :
    x ∈ KSubalgebra ↔ x.1 = 0 ∧ x.2.2.1 = 0 := Iff.rfl

/-- `KSubalgebra` equals `lowerDCentralSeries L D 2 ⊔ dCenter L D le_rfl`. -/
theorem kSubalgebra_toSubmodule_eq :
    KSubalgebra.toSubmodule =
      LeftLeibnizAlgebra.lowerDCentralSeries Section3Line203Counterexample
          (LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample) 2 ⊔
        (LeftLeibnizAlgebra.dCenter Section3Line203Counterexample
          (LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample)
            le_rfl).toSubmodule := by
  rw [lowerDCentralSeries_two, dDerived_adSubalgebra_eq_derivedIdeal]
  refine le_antisymm (fun x hx ↦ ?_) (sup_le ?_ ?_)
  · obtain ⟨ha, hc⟩ := mem_kSubalgebra_iff.mp hx
    have hdecomp : x = x.2.1 • ⁅mk 1 0 0 0, mk 0 1 0 0⁆ + mk 0 0 0 x.2.2.2 :=
      ext ha (by rw [add_c2, smul_c2, mk_lie_mk, c2_mk, c2_mk]; ring)
        hc (by rw [add_c4, smul_c4, mk_lie_mk, c4_mk, c4_mk]; ring)
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (lie_mem_derivedIdeal _ _)))
      (Submodule.mem_sup_right (mem_dCenter_adSubalgebra_iff.mpr ⟨rfl, rfl, rfl⟩))
  · rw [derivedIdeal_toSubmodule, bracketSubmodule_le_iff]
    intro _ _ _ _; exact ⟨rfl, rfl⟩
  · intro _ hx
    obtain ⟨ha, _, hc⟩ := mem_dCenter_adSubalgebra_iff.mp hx
    exact ⟨ha, hc⟩

/-- `KSubalgebra` is invariant under `adSubalgebra (ZMod 2) Section3Line203Counterexample`. -/
theorem kSubalgebra_isDInvariant :
    LeftLeibnizDerivation.IsDInvariant KSubalgebra.toSubmodule
      (LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample) := by
  intro α hα _ _
  obtain ⟨_, rfl⟩ := (mem_adSubalgebra_iff (ZMod 2) _).mp hα
  exact ⟨rfl, rfl⟩

/-- Linear equivalence `KSubalgebra ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)` reading `(b, d)`. -/
def kSubalgebraEquiv : ↥KSubalgebra ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun x := ![x.1.2.1, x.1.2.2.2]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun v := ⟨mk 0 (v 0) 0 (v 1), ⟨rfl, rfl⟩⟩
  left_inv x := Subtype.ext (ext x.2.1.symm rfl x.2.2.symm rfl)
  right_inv v := by ext i; fin_cases i <;> rfl

/-- `KSubalgebra` modulo `Z_1` has dimension `1` (`r = 1`). -/
theorem finrank_kSubalgebra_quot_dCenter :
    Module.finrank (ZMod 2)
      (↥KSubalgebra ⧸
        (LeftLeibnizAlgebra.dCenter Section3Line203Counterexample
          (LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample)
            le_rfl).toSubmodule.comap KSubalgebra.toSubmodule.subtype) = 1 := by
  let Z₁ := dCenter Section3Line203Counterexample
    (adSubalgebra (ZMod 2) Section3Line203Counterexample) le_rfl
  let Z₁K := Z₁.toSubmodule.comap KSubalgebra.toSubmodule.subtype
  let proj : ↥KSubalgebra →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ x.1.2.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let sect : ZMod 2 →ₗ[ZMod 2] ↥KSubalgebra :=
    { toFun := fun b ↦ ⟨mk 0 b 0 0, ⟨rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (ext (add_zero 0).symm rfl (add_zero 0).symm
        (add_zero 0).symm)
      map_smul' := fun r _ ↦ Subtype.ext (ext (mul_zero r).symm rfl (mul_zero r).symm
        (mul_zero r).symm) }
  let e : (↥KSubalgebra ⧸ Z₁K) ≃ₗ[ZMod 2] ZMod 2 :=
    quotEquivOfRetract Z₁K proj sect
      (fun _ hx ↦ (mem_dCenter_adSubalgebra_iff.mp hx).2.1)
      (fun _ ↦ rfl)
      (fun x ↦ by
        change (mk 0 x.1.2.1 0 0 - x.1 : Section3Line203Counterexample) ∈ Z₁
        rw [mem_dCenter_adSubalgebra_iff]
        exact ⟨by change 0 - x.1.1 = 0; rw [x.2.1, sub_zero], sub_self x.1.2.1,
          by change 0 - x.1.2.2.1 = 0; rw [x.2.2, sub_zero]⟩)
  exact e.finrank_eq.trans (Module.finrank_self (ZMod 2))

/-- Characterization of `dCenter ↥KSubalgebra (KSubalgebra.restrictDerivSubalgebra D ...) ...`:
an element `(0, b, 0, d)` of `KSubalgebra` lies in `A_K(D|_K)` if and only if `b = 0`. -/
theorem mem_dCenter_restrictDerivSubalgebra_iff {x : ↥KSubalgebra} :
    let D := LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample
    let D' := KSubalgebra.restrictDerivSubalgebra D kSubalgebra_isDInvariant
    let hAd' :=
      KSubalgebra.adSubalgebra_le_restrictDerivSubalgebra D kSubalgebra_isDInvariant le_rfl
    x ∈ LeftLeibnizAlgebra.dCenter ↥KSubalgebra D' hAd' ↔ x.1.2.1 = 0 := by
  intro D D' hAd'
  rw [mem_dCenter_iff]
  constructor
  · rintro ⟨_, hD'⟩
    have he₁ : leftMulDeriv (ZMod 2) Section3Line203Counterexample (mk 1 0 0 0) ∈ D :=
      leftMulDeriv_mem_adIdeal (ZMod 2) _ _
    let α : D' :=
      ⟨KSubalgebra.restrictDerivHom D kSubalgebra_isDInvariant ⟨_, he₁⟩, ⟨⟨_, he₁⟩, rfl⟩⟩
    have hval := congrArg (fun z : Section3Line203Counterexample ↦ z.2.1)
      (congrArg Subtype.val (hD' α.1 α.2))
    have hL : ((α.1 x : ↥KSubalgebra) : Section3Line203Counterexample).2.1 = x.1.2.1 := by
      change (leftMulDeriv (ZMod 2) Section3Line203Counterexample (mk 1 0 0 0) x.1).2.1 = x.1.2.1
      rw [leftMulDeriv_apply, lie_c2, c1_mk, c2_mk]
      ring
    rwa [hL, ZeroMemClass.coe_zero, zero_c2] at hval
  · intro hb
    have hxZ₁ : x.1 ∈ dCenter Section3Line203Counterexample D le_rfl :=
      mem_dCenter_adSubalgebra_iff.mpr ⟨x.2.1, hb, x.2.2⟩
    rw [mem_dCenter_iff] at hxZ₁
    refine ⟨fun y ↦ Subtype.ext (hxZ₁.1 y.1), fun β hβ ↦ ?_⟩
    obtain ⟨γ, rfl⟩ :=
      (KSubalgebra.mem_restrictDerivSubalgebra_iff D kSubalgebra_isDInvariant).mp hβ
    exact Subtype.ext (hxZ₁.2 γ.1 γ.2)

/-- As a submodule of `↥KSubalgebra`, `A_K(D|_K)` equals `Z_1 ∩ K`. -/
theorem dCenter_restrictDerivSubalgebra_toSubmodule_eq :
    let D := LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample
    let D' := KSubalgebra.restrictDerivSubalgebra D kSubalgebra_isDInvariant
    let hAd' :=
      KSubalgebra.adSubalgebra_le_restrictDerivSubalgebra D kSubalgebra_isDInvariant le_rfl
    (LeftLeibnizAlgebra.dCenter ↥KSubalgebra D' hAd').toSubmodule =
      (LeftLeibnizAlgebra.dCenter Section3Line203Counterexample D le_rfl).toSubmodule.comap
        KSubalgebra.toSubmodule.subtype := by
  intro D D' hAd'
  ext x
  have hmem : x ∈ dCenter ↥KSubalgebra D' hAd' ↔ x.1.2.1 = 0 :=
    mem_dCenter_restrictDerivSubalgebra_iff
  rw [LeftLeibnizIdeal.mem_toSubmodule, hmem, Submodule.mem_comap, Submodule.coe_subtype,
    LeftLeibnizIdeal.mem_toSubmodule, mem_dCenter_adSubalgebra_iff]
  exact ⟨fun hb ↦ ⟨x.2.1, hb, x.2.2⟩, fun h ↦ h.2.1⟩

/-- `KSubalgebra` modulo `A_K(D|_K)` has dimension `1` (`dim(K / A_K(D|_K)) = 1 = r`). -/
theorem finrank_kSubalgebra_quot_dCenter_restrictDerivSubalgebra :
    let D := LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample
    let D' := KSubalgebra.restrictDerivSubalgebra D kSubalgebra_isDInvariant
    let hAd' :=
      KSubalgebra.adSubalgebra_le_restrictDerivSubalgebra D kSubalgebra_isDInvariant le_rfl
    Module.finrank (ZMod 2)
      (↥KSubalgebra ⧸ LeftLeibnizAlgebra.dCenter ↥KSubalgebra D' hAd') = 1 := by
  intro D D' hAd'
  let e :
      (↥KSubalgebra ⧸ dCenter ↥KSubalgebra D' hAd') ≃ₗ[ZMod 2]
        (↥KSubalgebra ⧸
          (dCenter Section3Line203Counterexample D le_rfl).toSubmodule.comap
            KSubalgebra.toSubmodule.subtype) :=
    Submodule.quotEquivOfEq _ _ dCenter_restrictDerivSubalgebra_toSubmodule_eq
  exact e.finrank_eq.trans finrank_kSubalgebra_quot_dCenter

/-- Strict inequality `0 < finrank (D|_K ⧸ Ad^l(K))`, refuting `dim(D|_K / Ad^l(K)) ≤ k = 0` on
`Section3Line203Counterexample`. -/
theorem finrank_restrictDerivSubalgebra_quot_adIdeal_pos :
    0 < Module.finrank (ZMod 2)
      (KSubalgebra.restrictDerivSubalgebra
          (LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample)
          kSubalgebra_isDInvariant ⧸
        LeftLeibnizAlgebra.adIdealOfLe
          (KSubalgebra.restrictDerivSubalgebra
            (LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample)
            kSubalgebra_isDInvariant)
          (KSubalgebra.adSubalgebra_le_restrictDerivSubalgebra
            (LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample)
            kSubalgebra_isDInvariant le_rfl)) := by
  let D := adSubalgebra (ZMod 2) Section3Line203Counterexample
  let D' := KSubalgebra.restrictDerivSubalgebra D kSubalgebra_isDInvariant
  let J' := adIdealOfLe D'
    (KSubalgebra.adSubalgebra_le_restrictDerivSubalgebra D kSubalgebra_isDInvariant le_rfl)
  have he₁ : leftMulDeriv (ZMod 2) Section3Line203Counterexample (mk 1 0 0 0) ∈ D :=
    leftMulDeriv_mem_adIdeal (ZMod 2) _ _
  let α : D' :=
    ⟨KSubalgebra.restrictDerivHom D kSubalgebra_isDInvariant ⟨_, he₁⟩, ⟨⟨_, he₁⟩, rfl⟩⟩
  let e₂ : ↥KSubalgebra := ⟨mk 0 1 0 0, ⟨rfl, rfl⟩⟩
  have hα_notMem : α ∉ J' := by
    intro hα
    rw [mem_adIdealOfLe_iff, mem_adIdeal_iff] at hα
    obtain ⟨u, hu⟩ := hα
    have hval := congrArg (fun z : Section3Line203Counterexample ↦ z.2.1)
      (congrArg Subtype.val (DFunLike.congr_fun hu e₂))
    have hL : ((leftMulDeriv (ZMod 2) ↥KSubalgebra u e₂ : ↥KSubalgebra) :
        Section3Line203Counterexample).2.1 = 0 := by
      rw [leftMulDeriv_apply, KSubalgebra.coe_bracket]
      change u.1.1 * 1 + u.1.2.1 * 0 = 0
      rw [u.2.1, zero_mul, mul_zero, add_zero]
    have hR : ((α.1 e₂ : ↥KSubalgebra) : Section3Line203Counterexample).2.1 = 1 := rfl
    rw [hL, hR] at hval
    exact zero_ne_one hval
  have hq_ne : (Submodule.Quotient.mk α : D' ⧸ J') ≠ 0 := by
    rw [ne_eq, Submodule.Quotient.mk_eq_zero, LieSubmodule.mem_toSubmodule]
    exact hα_notMem
  have hNontriv : Nontrivial (D' ⧸ J') := ⟨⟨Submodule.Quotient.mk α, 0, hq_ne⟩⟩
  have hFinD : FiniteDimensional (ZMod 2) D :=
    Submodule.finiteDimensional_of_le (le_top : D.toSubmodule ≤ ⊤)
  have hFinD' : FiniteDimensional (ZMod 2) D' :=
    (KSubalgebra.finiteDimensional_restrictDerivSubalgebra D kSubalgebra_isDInvariant).1
  exact Module.finrank_pos

private theorem dBracket_kSubalgebra_eq :
    dBracket Section3Line203Counterexample
        (adSubalgebra (ZMod 2) Section3Line203Counterexample) KSubalgebra.toSubmodule =
      KSubalgebra.toSubmodule := by
  let D := adSubalgebra (ZMod 2) Section3Line203Counterexample
  refine le_antisymm ((dBracket_le_iff _).mpr kSubalgebra_isDInvariant) fun x hx ↦ ?_
  obtain ⟨ha, hc⟩ := mem_kSubalgebra_iff.mp hx
  have he₂ : mk 0 1 0 0 ∈ KSubalgebra.toSubmodule := ⟨rfl, rfl⟩
  have hd₁ : leftMulDeriv (ZMod 2) Section3Line203Counterexample (mk 1 0 0 0) ∈ D :=
    leftMulDeriv_mem_adIdeal (ZMod 2) _ _
  have hd₂ : leftMulDeriv (ZMod 2) Section3Line203Counterexample (mk 0 1 0 0) ∈ D :=
    leftMulDeriv_mem_adIdeal (ZMod 2) _ _
  have h1 : mk 0 1 0 0 ∈ dBracket Section3Line203Counterexample D KSubalgebra.toSubmodule := by
    have h := apply_mem_dBracket Section3Line203Counterexample hd₁ he₂
    have heval : leftMulDeriv (ZMod 2) Section3Line203Counterexample
        (mk 1 0 0 0) (mk 0 1 0 0) = mk 0 1 0 0 :=
      ext rfl (by change 1 * 1 + 0 * 0 = 1; ring) rfl (by change 0 * 1 + 1 * 0 = 0; ring)
    rwa [heval] at h
  have h2 : mk 0 0 0 1 ∈ dBracket Section3Line203Counterexample D KSubalgebra.toSubmodule := by
    have h := apply_mem_dBracket Section3Line203Counterexample hd₂ he₂
    have heval : leftMulDeriv (ZMod 2) Section3Line203Counterexample
        (mk 0 1 0 0) (mk 0 1 0 0) = mk 0 0 0 1 :=
      ext rfl (by change 0 * 1 + 1 * 0 = 0; ring) rfl (by change 1 * 1 + 0 * 0 = 1; ring)
    rwa [heval] at h
  have hdecomp : x = x.2.1 • mk 0 1 0 0 + x.2.2.2 • mk 0 0 0 1 :=
    ext ha (by rw [add_c2, smul_c2, smul_c2, c2_mk, c2_mk]; ring)
      hc (by rw [add_c4, smul_c4, smul_c4, c4_mk, c4_mk]; ring)
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

/-- `dBracket L D KSubalgebra.toSubmodule` equals `KSubalgebra.toSubmodule` (`dim = 2`). -/
theorem finrank_dBracket_kSubalgebra :
    Module.finrank (ZMod 2)
      (LeftLeibnizAlgebra.dBracket Section3Line203Counterexample
        (LeftLeibnizAlgebra.adSubalgebra (ZMod 2) Section3Line203Counterexample)
        KSubalgebra.toSubmodule) = 2 := by
  rw [dBracket_kSubalgebra_eq]
  exact kSubalgebraEquiv.finrank_eq.trans (Module.finrank_fin_fun (ZMod 2))

/-- Counterexample on `L = Section3Line203Counterexample` with `D = adSubalgebra (ZMod 2) L`
(`k = 0`, `upperDCentralLength = 2`, `dim(L / Z) = 2`): for `K = KSubalgebra = γ_2(L, D) ⊔ Z_1`
(`dim(K / Z_1) = 1`, `dim(K / A_K(D|_K)) = 1 = r`), both `0 < dim(D|_K / Ad^l(K))` and
`1 * (0 + 1) < dim([K, D]) = 2` hold. -/
theorem section3_line203_counterexample :
    let L := Section3Line203Counterexample
    let D := LeftLeibnizAlgebra.adSubalgebra (ZMod 2) L
    let hAd : LeftLeibnizAlgebra.adSubalgebra (ZMod 2) L ≤ D := le_rfl
    let Z₁ := LeftLeibnizAlgebra.dCenter L D hAd
    let Z₁K := Z₁.toSubmodule.comap KSubalgebra.toSubmodule.subtype
    let D' := KSubalgebra.restrictDerivSubalgebra D kSubalgebra_isDInvariant
    let hAd' :=
      KSubalgebra.adSubalgebra_le_restrictDerivSubalgebra D kSubalgebra_isDInvariant hAd
    Module.finrank (ZMod 2) (D ⧸ LeftLeibnizAlgebra.adIdealOfLe D hAd) = 0 ∧
      LeftLeibnizAlgebra.upperDCentralLength L D hAd = 2 ∧
      Module.finrank (ZMod 2) (L ⧸ LeftLeibnizAlgebra.upperDHypercenter L D hAd) = 2 ∧
      KSubalgebra.toSubmodule =
        LeftLeibnizAlgebra.lowerDCentralSeries L D 2 ⊔ Z₁.toSubmodule ∧
      Module.finrank (ZMod 2) (↥KSubalgebra ⧸ Z₁K) = 1 ∧
      Module.finrank (ZMod 2) (↥KSubalgebra ⧸ LeftLeibnizAlgebra.dCenter ↥KSubalgebra D' hAd') =
        1 ∧
      0 < Module.finrank (ZMod 2) (D' ⧸ LeftLeibnizAlgebra.adIdealOfLe D' hAd') ∧
      1 * (0 + 1) < Module.finrank (ZMod 2)
        (LeftLeibnizAlgebra.dBracket L D KSubalgebra.toSubmodule) := by
  refine ⟨finrank_adSubalgebra_quot_adIdealOfLe,
    upperDCentralLength_eq_two, finrank_quotient_upperDHypercenter,
    kSubalgebra_toSubmodule_eq, finrank_kSubalgebra_quot_dCenter,
    finrank_kSubalgebra_quot_dCenter_restrictDerivSubalgebra,
    finrank_restrictDerivSubalgebra_quot_adIdeal_pos, ?_⟩
  rw [finrank_dBracket_kSubalgebra]
  omega

/-- Verification that `theoremB_explicit` holds on `Section3Line203Counterexample`
(`finrank (ZMod 2) (lowerDCentralSeries L D 3) = 2 ≤ baerBound 0 2 2 = 16`) even though the
intermediate line-203 bound `r * (k + r) = 1 < 2 = dim([K, D])` fails. -/
theorem theoremB_holds :
    let L := Section3Line203Counterexample
    let D := LeftLeibnizAlgebra.adSubalgebra (ZMod 2) L
    let hAd : LeftLeibnizAlgebra.adSubalgebra (ZMod 2) L ≤ D := le_rfl
    Module.Finite (ZMod 2) (LeftLeibnizAlgebra.lowerDCentralSeries L D 3) ∧
      Module.finrank (ZMod 2) (LeftLeibnizAlgebra.lowerDCentralSeries L D 3) = 2 ∧
      baerBound (Module.finrank (ZMod 2) (D ⧸ LeftLeibnizAlgebra.adIdealOfLe D hAd)) 2
        (Module.finrank (ZMod 2) (L ⧸ LeftLeibnizAlgebra.upperDHypercenter L D hAd)) = 16 ∧
      Module.finrank (ZMod 2) (LeftLeibnizAlgebra.lowerDCentralSeries L D 3) ≤
        baerBound (Module.finrank (ZMod 2) (D ⧸ LeftLeibnizAlgebra.adIdealOfLe D hAd)) 2
          (Module.finrank (ZMod 2) (L ⧸ LeftLeibnizAlgebra.upperDHypercenter L D hAd)) := by
  intro L D hAd
  have h2 : lowerDCentralSeries L D 2 = KSubalgebra.toSubmodule := by
    rw [lowerDCentralSeries_two, dDerived_adSubalgebra_eq_derivedIdeal]
    refine le_antisymm ?_ fun x hx ↦ ?_
    · rw [derivedIdeal_toSubmodule, bracketSubmodule_le_iff]
      intro _ _ _ _; exact ⟨rfl, rfl⟩
    · obtain ⟨ha, hc⟩ := mem_kSubalgebra_iff.mp hx
      have hdecomp :
          x = x.2.1 • ⁅mk 1 0 0 0, mk 0 1 0 0⁆ + x.2.2.2 • ⁅mk 0 1 0 0, mk 0 1 0 0⁆ :=
        ext ha (by rw [add_c2, smul_c2, smul_c2, mk_lie_mk, mk_lie_mk, c2_mk, c2_mk]; ring)
          hc (by rw [add_c4, smul_c4, smul_c4, mk_lie_mk, mk_lie_mk, c4_mk, c4_mk]; ring)
      rw [hdecomp]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (lie_mem_derivedIdeal _ _))
        (Submodule.smul_mem _ _ (lie_mem_derivedIdeal _ _))
  have h3 : lowerDCentralSeries L D 3 = KSubalgebra.toSubmodule := by
    rw [show (3 : Ordinal.{0}) = ((1 + 1 + 1 : ℕ) : Ordinal.{0}) by norm_num,
      lowerDCentralSeries_nat_succ_succ,
      show ((1 + 1 : ℕ) : Ordinal.{0}) = 2 by norm_num, h2, dBracket_kSubalgebra_eq]
  have hFinD : FiniteDimensional (ZMod 2) D :=
    Submodule.finiteDimensional_of_le (le_top : D.toSubmodule ≤ ⊤)
  have hFinOuter : FiniteDimensional (ZMod 2) (D ⧸ adIdealOfLe D hAd) :=
    Module.Finite.quotient (ZMod 2) (adIdealOfLe D hAd).toSubmodule
  have hFinZ : FiniteDimensional (ZMod 2) (L ⧸ upperDHypercenter L D hAd) :=
    quotientUpperDHypercenterEquiv.symm.finiteDimensional
  obtain ⟨hFin3, hBound3⟩ := theoremB_explicit D hAd 2 upperDCentralLength_eq_two
  refine ⟨hFin3, ?_, ?_, hBound3⟩
  · exact (LinearEquiv.ofEq _ _ h3).finrank_eq.trans
      (kSubalgebraEquiv.finrank_eq.trans (Module.finrank_fin_fun (ZMod 2)))
  · rw [finrank_adSubalgebra_quot_adIdealOfLe, finrank_quotient_upperDHypercenter]
    rfl

end

end Section3Line203Counterexample

end Papers.arxiv_2105_02610

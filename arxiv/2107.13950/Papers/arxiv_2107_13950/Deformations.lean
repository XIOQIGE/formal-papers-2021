module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Hou, Yunhe Sheng, "Twisted
   Rota-Baxter operators on 3-Lie algebras and NS-3-Lie algebras", arXiv:2107.13950,
   https://arxiv.org/abs/2107.13950, DOI: https://doi.org/10.1142/S0219887821502236. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13950.Cohomology
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Infinitesimal Deformations of `Φ`-Twisted Rota-Baxter Operators (§2.3)

This module formalizes Section 2.3 (`main.tex` L732–803) of Shuai Hou and Yunhe Sheng,
*Twisted Rota-Baxter operators on 3-Lie algebras and NS-3-Lie algebras* (`arXiv:2107.13950`),
under standard Lean axioms:

1. **One-parameter infinitesimal deformations** (`deformedTwistedRBOp`,
   `GeneratesInfinitesimalDeformation`, Definition L746–750) and the degree-by-degree
   characterization `InfinitesimalDeformationEq1`–`InfinitesimalDeformationEq4` (equations
   `(15)`–`(18)`, ``–``, L751–766): sufficiency over any
   commutative ring (`generatesInfinitesimalDeformation_of_eqs`) and full equivalence over a
   characteristic-zero field (`generatesInfinitesimalDeformation_iff`).
2. **Cohomological interpretation of `1`-parameter deformations** (Note L768):
   `infinitesimalDeformationEq1_iff_mem_cocycles` identifies the linear term with `1`-cocycles
   in `twistedRBCocycles R L V ρ Φ T 1`, yielding `infinitesimalDeformationClass` in
   `TwistedRBCohomology K L V ρ Φ T 1` (`H^2_T(V; L)`).
3. **Equivalent and trivial deformations** (`phiWedgeOp`, `deformationBaseMap`,
   `deformationModuleMap`, `AreEquivalentDeformations`, `IsTrivialDeformation`, Definition
   L770–774), the Nijenhuis-element intertwining identities (equations `(19)`,
   ``, L777–788, `nijenhuis_element_eqs_of_areEquivalentDeformations`),
   and cohomology-class invariance (`infinitesimalDeformationClass_eq_of_areEquivalent`,
   `infinitesimalDeformationClass_eq_zero_of_isTrivial`, Theorem L791–802).
4. **Non-vacuity witness** (`exists_nontrivial_equivalent_deformations`) on the non-abelian
   3-Lie algebra `ThreeLie.CanonicalThreeDim K`.

Note: Homomorphisms and isomorphisms of `Φ`-twisted Rota-Baxter operators (`IsTwistedRBHom`,
`TwistedRBHom`, `TwistedRBIso`, conditions ``–``,
Definition L734–744) are formalized in `Papers.arxiv_2107_13950.TwistedRotaBaxter` and
re-exported via `Papers.arxiv_2107_13950.Cohomology`.

## Main declarations

- `Papers.arxiv_2107_13950.deformedTwistedRBOp`,
  `Papers.arxiv_2107_13950.GeneratesInfinitesimalDeformation`
- `Papers.arxiv_2107_13950.InfinitesimalDeformationEq1`,
  `Papers.arxiv_2107_13950.InfinitesimalDeformationEq2`,
  `Papers.arxiv_2107_13950.InfinitesimalDeformationEq3`,
  `Papers.arxiv_2107_13950.InfinitesimalDeformationEq4`
- `Papers.arxiv_2107_13950.generatesInfinitesimalDeformation_of_eqs`,
  `Papers.arxiv_2107_13950.generatesInfinitesimalDeformation_iff`
- `Papers.arxiv_2107_13950.infinitesimalDeformationEq1_iff_mem_cocycles`,
  `Papers.arxiv_2107_13950.mem_twistedRBCocycles_of_generatesInfinitesimalDeformation`,
  `Papers.arxiv_2107_13950.infinitesimalDeformationClass`
- `Papers.arxiv_2107_13950.phiWedgeOp`, `Papers.arxiv_2107_13950.deformationBaseMap`,
  `Papers.arxiv_2107_13950.deformationModuleMap`
- `Papers.arxiv_2107_13950.AreEquivalentDeformations`,
  `Papers.arxiv_2107_13950.IsTrivialDeformation`
- `Papers.arxiv_2107_13950.nijenhuis_element_eqs_of_areEquivalentDeformations`,
  `Papers.arxiv_2107_13950.infinitesimalDeformationClass_eq_of_areEquivalent`,
  `Papers.arxiv_2107_13950.infinitesimalDeformationClass_eq_zero_of_isTrivial`
- `Papers.arxiv_2107_13950.exists_nontrivial_equivalent_deformations`

## Source correspondence

- `main.tex` (§2.3 L732–803):
  - Definition L734–744 (``–``) — `IsTwistedRBHom`,
    `TwistedRBHom`, `TwistedRBIso` (in `Papers.arxiv_2107_13950.TwistedRotaBaxter`)
  - Definition L746–750 — `deformedTwistedRBOp`, `GeneratesInfinitesimalDeformation`
  - Equations `(15)`–`(18)` L751–766 (``–``) —
    `InfinitesimalDeformationEq1`, `InfinitesimalDeformationEq2`, `InfinitesimalDeformationEq3`,
    `InfinitesimalDeformationEq4`, `generatesInfinitesimalDeformation_of_eqs`,
    `generatesInfinitesimalDeformation_iff`
  - Note L768 — `infinitesimalDeformationEq1_iff_mem_cocycles`,
    `mem_twistedRBCocycles_of_generatesInfinitesimalDeformation`, `infinitesimalDeformationClass`
  - Definition L770–774 — `phiWedgeOp`, `deformationBaseMap`, `deformationModuleMap`,
    `AreEquivalentDeformations`, `IsTrivialDeformation`
  - Equations `(19)` L777–788 (``) —
    `nijenhuis_element_eqs_of_areEquivalentDeformations`
  - Theorem L791–802 — `infinitesimalDeformationClass_eq_of_areEquivalent`,
    `infinitesimalDeformationClass_eq_zero_of_isTrivial`

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2107_13950

open scoped ThreeLie

/-! ### Private Multilinearity and Vandermonde Helpers -/

private lemma update_cons3_zero {M : Type*} (a b c d : M) :
    Function.update ![a, b, c] 0 d = ![d, b, c] := by ext i; fin_cases i <;> rfl

private lemma update_cons3_one {M : Type*} (a b c d : M) :
    Function.update ![a, b, c] 1 d = ![a, d, c] := by ext i; fin_cases i <;> rfl

private lemma update_cons3_two {M : Type*} (a b c d : M) :
    Function.update ![a, b, c] 2 d = ![a, b, d] := by ext i; fin_cases i <;> rfl

private lemma alt3_cycle {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (a b c : L) :
    Φ ![a, b, c] = Φ ![b, c, a] := by
  have h1 := Φ.map_swap ![a, b, c] (show (0 : Fin 3) ≠ 1 by decide)
  have hc1 : ![a, b, c] ∘ Equiv.swap 0 1 = ![b, a, c] := by
    ext i; fin_cases i <;> rfl
  have h2 := Φ.map_swap ![b, a, c] (show (1 : Fin 3) ≠ 2 by decide)
  have hc2 : ![b, a, c] ∘ Equiv.swap 1 2 = ![b, c, a] := by
    ext i; fin_cases i <;> rfl
  rw [hc1] at h1
  rw [hc2, h1, neg_neg] at h2
  exact h2.symm

private lemma alt3_add_smul {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (t : R) (a₀ a₁ b₀ b₁ c₀ c₁ : L) :
    Φ ![a₀ + t • a₁, b₀ + t • b₁, c₀ + t • c₁] =
      Φ ![a₀, b₀, c₀] +
        t • (Φ ![a₁, b₀, c₀] + Φ ![a₀, b₁, c₀] + Φ ![a₀, b₀, c₁]) +
        (t ^ 2) • (Φ ![a₀, b₁, c₁] + Φ ![a₁, b₀, c₁] + Φ ![a₁, b₁, c₀]) +
        (t ^ 3) • Φ ![a₁, b₁, c₁] := by
  have h0 (x y : L) :
      Φ ![a₀ + t • a₁, x, y] = Φ ![a₀, x, y] + t • Φ ![a₁, x, y] := by
    have ha := Φ.map_update_add ![a₀, x, y] 0 a₀ (t • a₁)
    have hs := Φ.map_update_smul ![a₀, x, y] 0 t a₁
    rw [update_cons3_zero, update_cons3_zero, update_cons3_zero] at ha
    rw [update_cons3_zero, update_cons3_zero] at hs
    rw [ha, hs]
  have h1 (x y : L) :
      Φ ![x, b₀ + t • b₁, y] = Φ ![x, b₀, y] + t • Φ ![x, b₁, y] := by
    have ha := Φ.map_update_add ![x, b₀, y] 1 b₀ (t • b₁)
    have hs := Φ.map_update_smul ![x, b₀, y] 1 t b₁
    rw [update_cons3_one, update_cons3_one, update_cons3_one] at ha
    rw [update_cons3_one, update_cons3_one] at hs
    rw [ha, hs]
  have h2 (x y : L) :
      Φ ![x, y, c₀ + t • c₁] = Φ ![x, y, c₀] + t • Φ ![x, y, c₁] := by
    have ha := Φ.map_update_add ![x, y, c₀] 2 c₀ (t • c₁)
    have hs := Φ.map_update_smul ![x, y, c₀] 2 t c₁
    rw [update_cons3_two, update_cons3_two, update_cons3_two] at ha
    rw [update_cons3_two, update_cons3_two] at hs
    rw [ha, hs]
  rw [h0, h1, h1, h2, h2, h2, h2]
  simp only [smul_add, smul_smul]
  have hp2 : t * t = t ^ 2 := by ring
  have hp3 : t * t ^ 2 = t ^ 3 := by ring
  simp only [hp2, hp3]
  abel

private lemma bracket_add_smul {R : Type u} {L : Type v}
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L]
    (t : R) (a₀ a₁ b₀ b₁ c₀ c₁ : L) :
    ⦃a₀ + t • a₁, b₀ + t • b₁, c₀ + t • c₁⦄ =
      ⦃a₀, b₀, c₀⦄ +
        t • (⦃a₁, b₀, c₀⦄ + ⦃a₀, b₁, c₀⦄ + ⦃a₀, b₀, c₁⦄) +
        (t ^ 2) • (⦃a₀, b₁, c₁⦄ + ⦃a₁, b₀, c₁⦄ + ⦃a₁, b₁, c₀⦄) +
        (t ^ 3) • ⦃a₁, b₁, c₁⦄ := by
  simp only [ThreeLie.Ring.add_bracket, ThreeLie.Ring.bracket_add_mid,
    ThreeLie.Ring.bracket_add_right, ThreeLie.Algebra.smul_bracket_apply,
    ThreeLie.Algebra.bracket_smul_mid, ThreeLie.Algebra.bracket_smul_right,
    smul_add, smul_smul]
  have hp2 : t * t = t ^ 2 := by ring
  have hp3 : t * t ^ 2 = t ^ 3 := by ring
  simp only [hp2, hp3]
  abel

private lemma vandermonde_deg4 {K : Type u} {M : Type v}
    [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    (c₁ c₂ c₃ c₄ : M)
    (h : ∀ t : K, t • c₁ + (t ^ 2) • c₂ + (t ^ 3) • c₃ + (t ^ 4) • c₄ = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
  have h1 : c₁ + c₂ + c₃ + c₄ = 0 := by
    have ht := h 1
    simpa only [one_pow, one_smul] using ht
  have hm1 : -c₁ + c₂ - c₃ + c₄ = 0 := by
    have ht := h (-1)
    have hp2 : (-1 : K) ^ 2 = 1 := by norm_num
    have hp3 : (-1 : K) ^ 3 = -1 := by norm_num
    have hp4 : (-1 : K) ^ 4 = 1 := by norm_num
    rw [hp2, hp3, hp4] at ht
    simp only [one_smul, neg_smul] at ht
    rw [← ht]
    abel
  have h2 : (2 : K) • c₁ + (4 : K) • c₂ + (8 : K) • c₃ + (16 : K) • c₄ = 0 := by
    have ht := h 2
    have hp2 : (2 : K) ^ 2 = 4 := by norm_num
    have hp3 : (2 : K) ^ 3 = 8 := by norm_num
    have hp4 : (2 : K) ^ 4 = 16 := by norm_num
    rwa [hp2, hp3, hp4] at ht
  have hm2 : (-2 : K) • c₁ + (4 : K) • c₂ + (-8 : K) • c₃ + (16 : K) • c₄ = 0 := by
    have ht := h (-2)
    have hp2 : (-2 : K) ^ 2 = 4 := by norm_num
    have hp3 : (-2 : K) ^ 3 = -8 := by norm_num
    have hp4 : (-2 : K) ^ 4 = 16 := by norm_num
    rwa [hp2, hp3, hp4] at ht
  have h13 : c₁ + c₃ = 0 := by
    have hd : (2 : K) • (c₁ + c₃) = 0 := by
      have hsub := congrArg₂ (· - ·) h1 hm1
      rw [sub_zero] at hsub
      rw [← one_add_one_eq_two, add_smul, one_smul, ← hsub]
      abel
    exact (smul_eq_zero.mp hd).resolve_left (by norm_num)
  have h24 : c₂ + c₄ = 0 := by
    have hs : (2 : K) • (c₂ + c₄) = 0 := by
      have hadd := congrArg₂ (· + ·) h1 hm1
      rw [add_zero] at hadd
      rw [← one_add_one_eq_two, add_smul, one_smul, ← hadd]
      abel
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  have hc1 : c₁ = -c₃ := eq_neg_of_add_eq_zero_left h13
  have hc2 : c₂ = -c₄ := eq_neg_of_add_eq_zero_left h24
  have hc3 : c₃ = 0 := by
    have hs : (12 : K) • c₃ = 0 := by
      have hsub := congrArg₂ (· - ·) h2 hm2
      rw [sub_zero, hc1] at hsub
      have h12 :
          (12 : K) • c₃ = ((8 : K) • c₃ + (8 : K) • c₃) - ((2 : K) • c₃ + (2 : K) • c₃) := by
        rw [← add_smul, ← add_smul, ← sub_smul, show (8 + 8 - (2 + 2) : K) = 12 by norm_num]
      rw [h12, ← hsub]
      simp only [smul_neg, neg_smul, neg_neg]
      abel
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  have hc4 : c₄ = 0 := by
    have hs : (24 : K) • c₄ = 0 := by
      have hadd := congrArg₂ (· + ·) h2 hm2
      rw [add_zero, hc2] at hadd
      have h24' :
          (24 : K) • c₄ =
            ((16 : K) • c₄ + (16 : K) • c₄) - ((4 : K) • c₄ + (4 : K) • c₄) := by
        rw [← add_smul, ← add_smul, ← sub_smul, show (16 + 16 - (4 + 4) : K) = 24 by norm_num]
      rw [h24', ← hadd]
      simp only [smul_neg, neg_smul]
      abel
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  refine ⟨?_, ?_, hc3, hc4⟩
  · rw [hc1, hc3, neg_zero]
  · rw [hc2, hc4, neg_zero]

/-! ### One-Parameter Infinitesimal Deformations and Equations (15)–(18) -/

/-- Deformed linear operator `T_t = T + t • 𝔗` associated to an infinitesimal deformation `𝔗` of
`T`. -/
def deformedTwistedRBOp {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    (T 𝔗 : V →ₗ[R] L) (t : R) : V →ₗ[R] L :=
  T + t • 𝔗

/-- Definitional characterization of `deformedTwistedRBOp`. -/
theorem deformedTwistedRBOp_def {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    (T 𝔗 : V →ₗ[R] L) (t : R) :
    deformedTwistedRBOp T 𝔗 t = T + t • 𝔗 := by rfl

/-- Pointwise evaluation formula for `deformedTwistedRBOp`. -/
@[simp, grind =] theorem deformedTwistedRBOp_apply {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    (T 𝔗 : V →ₗ[R] L) (t : R) (u : V) :
    deformedTwistedRBOp T 𝔗 t u = T u + t • 𝔗 u := by rfl

/-- Predicate stating that `𝔗 : V →ₗ[R] L` generates a one-parameter infinitesimal deformation of
a `Φ`-twisted Rota-Baxter operator `T`, i.e., `T + t • 𝔗` is a `Φ`-twisted Rota-Baxter operator
for every `t : R`. -/
def GeneratesInfinitesimalDeformation (R : Type u) (L : Type v) (V : Type w)
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]
    (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T 𝔗 : V →ₗ[R] L) : Prop :=
  ∀ t : R, IsTwistedRotaBaxterOp R L V ρ Φ (T + t • 𝔗)

/-- Linear-degree condition `(15)` (``) for a one-parameter infinitesimal
deformation `T + t • 𝔗`. -/
def InfinitesimalDeformationEq1 (R : Type u) (L : Type v) (V : Type w)
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]
    (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T 𝔗 : V →ₗ[R] L) : Prop :=
  ∀ u v w : V,
    ⦃𝔗 u, T v, T w⦄ + ⦃T u, 𝔗 v, T w⦄ + ⦃T u, T v, 𝔗 w⦄ =
      T (ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
         ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
         Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) +
        𝔗 (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u + ρ.act (T w) (T u) v +
          Φ ![T u, T v, T w])

/-- Quadratic-degree condition `(16)` (``) for a one-parameter infinitesimal
deformation `T + t • 𝔗`. -/
def InfinitesimalDeformationEq2 (R : Type u) (L : Type v) (V : Type w)
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]
    (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T 𝔗 : V →ₗ[R] L) : Prop :=
  ∀ u v w : V,
    ⦃𝔗 u, 𝔗 v, T w⦄ + ⦃𝔗 v, 𝔗 w, T u⦄ + ⦃𝔗 w, 𝔗 u, T v⦄ =
      𝔗 (ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
         ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
         Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) +
        T (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v +
          Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w])

/-- Cubic-degree condition `(17)` (``) for a one-parameter infinitesimal
deformation `T + t • 𝔗`. -/
def InfinitesimalDeformationEq3 (R : Type u) (L : Type v) (V : Type w)
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]
    (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T 𝔗 : V →ₗ[R] L) : Prop :=
  ∀ u v w : V,
    ⦃𝔗 u, 𝔗 v, 𝔗 w⦄ =
      T (Φ ![𝔗 u, 𝔗 v, 𝔗 w]) +
        𝔗 (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v) +
        𝔗 (Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w])

/-- Quartic-degree condition `(18)` (``) for a one-parameter infinitesimal
deformation `T + t • 𝔗`. -/
def InfinitesimalDeformationEq4 (R : Type u) (L : Type v) (V : Type w)
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (𝔗 : V →ₗ[R] L) : Prop :=
  ∀ u v w : V, 𝔗 (Φ ![𝔗 u, 𝔗 v, 𝔗 w]) = 0

section DeformationEquations

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]

/-- Definitional unfolding of `GeneratesInfinitesimalDeformation`. -/
theorem generatesInfinitesimalDeformation_def (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (T 𝔗 : V →ₗ[R] L) :
    GeneratesInfinitesimalDeformation R L V ρ Φ T 𝔗 =
      ∀ t : R, IsTwistedRotaBaxterOp R L V ρ Φ (T + t • 𝔗) := by rfl

/-- Pointwise characterization of `GeneratesInfinitesimalDeformation`. -/
@[simp, grind =] theorem generatesInfinitesimalDeformation_iff_forall (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (T 𝔗 : V →ₗ[R] L) :
    GeneratesInfinitesimalDeformation R L V ρ Φ T 𝔗 ↔
      ∀ t : R, IsTwistedRotaBaxterOp R L V ρ Φ (T + t • 𝔗) := by rfl

/-- A generator of a one-parameter infinitesimal deformation of `T` witnesses that `T` itself is a
`Φ`-twisted Rota-Baxter operator (obtained at `t = 0`). -/
theorem GeneratesInfinitesimalDeformation.isTwistedRotaBaxterOp {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} {T 𝔗 : V →ₗ[R] L}
    (h𝔗 : GeneratesInfinitesimalDeformation R L V ρ Φ T 𝔗) :
    IsTwistedRotaBaxterOp R L V ρ Φ T := by
  simpa only [zero_smul, add_zero] using h𝔗 0

variable (R L V) in
/-- The zero linear map generates a one-parameter infinitesimal deformation of any `Φ`-twisted
Rota-Baxter operator `T`. -/
theorem generatesInfinitesimalDeformation_zero {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L} (hT : IsTwistedRotaBaxterOp R L V ρ Φ T) :
    GeneratesInfinitesimalDeformation R L V ρ Φ T 0 := by
  intro t
  simpa only [smul_zero, add_zero] using hT

/-- Definitional unfolding of `InfinitesimalDeformationEq1`. -/
theorem infinitesimalDeformationEq1_def (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T 𝔗 : V →ₗ[R] L) :
    InfinitesimalDeformationEq1 R L V ρ Φ T 𝔗 =
      ∀ u v w : V,
        ⦃𝔗 u, T v, T w⦄ + ⦃T u, 𝔗 v, T w⦄ + ⦃T u, T v, 𝔗 w⦄ =
          T (ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
             ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
             Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) +
            𝔗 (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u + ρ.act (T w) (T u) v +
              Φ ![T u, T v, T w]) := by rfl

/-- Pointwise characterization of `InfinitesimalDeformationEq1`. -/
@[simp, grind =] theorem infinitesimalDeformationEq1_iff (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (T 𝔗 : V →ₗ[R] L) :
    InfinitesimalDeformationEq1 R L V ρ Φ T 𝔗 ↔
      ∀ u v w : V,
        ⦃𝔗 u, T v, T w⦄ + ⦃T u, 𝔗 v, T w⦄ + ⦃T u, T v, 𝔗 w⦄ =
          T (ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
             ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
             Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) +
            𝔗 (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u + ρ.act (T w) (T u) v +
              Φ ![T u, T v, T w]) := by rfl

/-- Definitional unfolding of `InfinitesimalDeformationEq2`. -/
theorem infinitesimalDeformationEq2_def (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T 𝔗 : V →ₗ[R] L) :
    InfinitesimalDeformationEq2 R L V ρ Φ T 𝔗 =
      ∀ u v w : V,
        ⦃𝔗 u, 𝔗 v, T w⦄ + ⦃𝔗 v, 𝔗 w, T u⦄ + ⦃𝔗 w, 𝔗 u, T v⦄ =
          𝔗 (ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
             ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
             Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) +
            T (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v +
              Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w]) := by rfl

/-- Pointwise characterization of `InfinitesimalDeformationEq2`. -/
@[simp, grind =] theorem infinitesimalDeformationEq2_iff (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (T 𝔗 : V →ₗ[R] L) :
    InfinitesimalDeformationEq2 R L V ρ Φ T 𝔗 ↔
      ∀ u v w : V,
        ⦃𝔗 u, 𝔗 v, T w⦄ + ⦃𝔗 v, 𝔗 w, T u⦄ + ⦃𝔗 w, 𝔗 u, T v⦄ =
          𝔗 (ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
             ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
             Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) +
            T (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v +
              Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w]) := by rfl

/-- Definitional unfolding of `InfinitesimalDeformationEq3`. -/
theorem infinitesimalDeformationEq3_def (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T 𝔗 : V →ₗ[R] L) :
    InfinitesimalDeformationEq3 R L V ρ Φ T 𝔗 =
      ∀ u v w : V,
        ⦃𝔗 u, 𝔗 v, 𝔗 w⦄ =
          T (Φ ![𝔗 u, 𝔗 v, 𝔗 w]) +
            𝔗 (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v) +
            𝔗 (Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w]) := by rfl

/-- Pointwise characterization of `InfinitesimalDeformationEq3`. -/
@[simp, grind =] theorem infinitesimalDeformationEq3_iff (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (T 𝔗 : V →ₗ[R] L) :
    InfinitesimalDeformationEq3 R L V ρ Φ T 𝔗 ↔
      ∀ u v w : V,
        ⦃𝔗 u, 𝔗 v, 𝔗 w⦄ =
          T (Φ ![𝔗 u, 𝔗 v, 𝔗 w]) +
            𝔗 (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v) +
            𝔗 (Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w]) := by rfl

/-- Definitional unfolding of `InfinitesimalDeformationEq4`. -/
theorem infinitesimalDeformationEq4_def (Φ : L [⋀^Fin 3]→ₗ[R] V) (𝔗 : V →ₗ[R] L) :
    InfinitesimalDeformationEq4 R L V Φ 𝔗 =
      ∀ u v w : V, 𝔗 (Φ ![𝔗 u, 𝔗 v, 𝔗 w]) = 0 := by rfl

/-- Pointwise characterization of `InfinitesimalDeformationEq4`. -/
@[simp, grind =] theorem infinitesimalDeformationEq4_iff (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (𝔗 : V →ₗ[R] L) :
    InfinitesimalDeformationEq4 R L V Φ 𝔗 ↔
      ∀ u v w : V, 𝔗 (Φ ![𝔗 u, 𝔗 v, 𝔗 w]) = 0 := by rfl

private noncomputable def twistedRBDiscrepancy (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (S : V →ₗ[R] L) (u v w : V) : L :=
  ⦃S u, S v, S w⦄ -
    S (ρ.act (S u) (S v) w + ρ.act (S v) (S w) u + ρ.act (S w) (S u) v + Φ ![S u, S v, S w])

private lemma rep_act_cycle_add_smul (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T 𝔗 : V →ₗ[R] L) (t : R) (u v w : V) :
    ρ.act ((T + t • 𝔗) u) ((T + t • 𝔗) v) w + ρ.act ((T + t • 𝔗) v) ((T + t • 𝔗) w) u +
        ρ.act ((T + t • 𝔗) w) ((T + t • 𝔗) u) v +
        Φ ![(T + t • 𝔗) u, (T + t • 𝔗) v, (T + t • 𝔗) w] =
      (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u + ρ.act (T w) (T u) v +
        Φ ![T u, T v, T w]) +
      t • (ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
          ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
          Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) +
      (t ^ 2) • (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v +
          Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w]) +
      (t ^ 3) • Φ ![𝔗 u, 𝔗 v, 𝔗 w] := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  rw [alt3_add_smul]
  have hact (x₀ x₁ y₀ y₁ : L) (z : V) :
      ρ.act (x₀ + t • x₁) (y₀ + t • y₁) z =
        ρ.act x₀ y₀ z + t • (ρ.act x₁ y₀ z + ρ.act x₀ y₁ z) +
          (t ^ 2) • ρ.act x₁ y₁ z := by
    simp only [ρ.act_add_left, ρ.act_add_right, ρ.act_smul_left, ρ.act_smul_right,
      LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul, show t * t = t ^ 2 by ring]
    abel
  rw [hact (T u) (𝔗 u) (T v) (𝔗 v) w, hact (T v) (𝔗 v) (T w) (𝔗 w) u,
    hact (T w) (𝔗 w) (T u) (𝔗 u) v]
  simp only [smul_add]
  abel

private lemma add_smul_apply_poly4 (T 𝔗 : V →ₗ[R] L) (t : R) (b₀ b₁ b₂ b₃ : V) :
    (T + t • 𝔗) (b₀ + t • b₁ + (t ^ 2) • b₂ + (t ^ 3) • b₃) =
      T b₀ + t • (T b₁ + 𝔗 b₀) + (t ^ 2) • (𝔗 b₁ + T b₂) +
        (t ^ 3) • (T b₃ + 𝔗 b₂) + (t ^ 4) • 𝔗 b₃ := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    smul_add, smul_smul]
  have hp2 : t * t = t ^ 2 := by ring
  have hp3 : t ^ 2 * t = t ^ 3 := by ring
  have hp4 : t ^ 3 * t = t ^ 4 := by ring
  rw [hp2, hp3, hp4]
  abel

private lemma poly4_sub_poly5 (a₀ a₁ a₂ a₃ d₀ d₁ d₂ d₃ d₄ : L) (t : R) :
    (a₀ + t • a₁ + (t ^ 2) • a₂ + (t ^ 3) • a₃) -
        (d₀ + t • d₁ + (t ^ 2) • d₂ + (t ^ 3) • d₃ + (t ^ 4) • d₄) =
      (a₀ - d₀) + t • (a₁ - d₁) + (t ^ 2) • (a₂ - d₂) +
        (t ^ 3) • (a₃ - d₃) + (t ^ 4) • (-d₄) := by
  simp only [smul_sub, smul_neg]
  abel

private lemma twistedRBDiscrepancy_add_smul (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (T 𝔗 : V →ₗ[R] L) (t : R) (u v w : V) :
    twistedRBDiscrepancy ρ Φ (T + t • 𝔗) u v w =
      (⦃T u, T v, T w⦄ -
        T (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u + ρ.act (T w) (T u) v +
          Φ ![T u, T v, T w])) +
      t • ((⦃𝔗 u, T v, T w⦄ + ⦃T u, 𝔗 v, T w⦄ + ⦃T u, T v, 𝔗 w⦄) -
        (T (ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
            ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
            Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) +
          𝔗 (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u + ρ.act (T w) (T u) v +
            Φ ![T u, T v, T w]))) +
      (t ^ 2) • ((⦃𝔗 u, 𝔗 v, T w⦄ + ⦃𝔗 v, 𝔗 w, T u⦄ + ⦃𝔗 w, 𝔗 u, T v⦄) -
        (𝔗 (ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
            ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
            Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) +
          T (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v +
            Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w]))) +
      (t ^ 3) • (⦃𝔗 u, 𝔗 v, 𝔗 w⦄ -
        (T (Φ ![𝔗 u, 𝔗 v, 𝔗 w]) +
          𝔗 (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v) +
          𝔗 (Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w]))) +
      (t ^ 4) • (-𝔗 (Φ ![𝔗 u, 𝔗 v, 𝔗 w])) := by
  dsimp only [twistedRBDiscrepancy]
  rw [rep_act_cycle_add_smul, add_smul_apply_poly4]
  conv_lhs =>
    arg 1
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    rw [bracket_add_smul, ThreeLie.Ring.bracket_cycle (T u) (𝔗 v) (𝔗 w),
      ← ThreeLie.Ring.bracket_cycle (𝔗 w) (𝔗 u) (T v)]
  rw [poly4_sub_poly5]
  have hreorder :
      (⦃𝔗 v, 𝔗 w, T u⦄ + ⦃𝔗 w, 𝔗 u, T v⦄ + ⦃𝔗 u, 𝔗 v, T w⦄) =
        (⦃𝔗 u, 𝔗 v, T w⦄ + ⦃𝔗 v, 𝔗 w, T u⦄ + ⦃𝔗 w, 𝔗 u, T v⦄) := by abel
  have hmap2 :
      𝔗 (ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
          ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
          Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) =
        𝔗 (ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
          ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
          Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) := by
    congr 1
    abel
  have hmap3 :
      𝔗 (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v +
          Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w]) =
        𝔗 (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v) +
          𝔗 (Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w]) := by
    rw [← map_add]
    congr 1
    abel
  rw [hreorder, hmap2, hmap3, ← add_assoc (T (Φ ![𝔗 u, 𝔗 v, 𝔗 w]))]

/-- Over any commutative ring `R`, if `T` is a `Φ`-twisted Rota-Baxter operator and `𝔗`
satisfies equations `(15)`–`(18)`, then `𝔗` generates a one-parameter infinitesimal deformation of
`T`. -/
theorem generatesInfinitesimalDeformation_of_eqs {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} {T 𝔗 : V →ₗ[R] L}
    (hT : IsTwistedRotaBaxterOp R L V ρ Φ T)
    (h₁ : InfinitesimalDeformationEq1 R L V ρ Φ T 𝔗)
    (h₂ : InfinitesimalDeformationEq2 R L V ρ Φ T 𝔗)
    (h₃ : InfinitesimalDeformationEq3 R L V ρ Φ T 𝔗)
    (h₄ : InfinitesimalDeformationEq4 R L V Φ 𝔗) :
    GeneratesInfinitesimalDeformation R L V ρ Φ T 𝔗 := by
  rw [generatesInfinitesimalDeformation_iff_forall]
  intro t
  rw [isTwistedRotaBaxterOp_iff]
  intro u v w
  rw [← sub_eq_zero]
  change twistedRBDiscrepancy ρ Φ (T + t • 𝔗) u v w = 0
  rw [twistedRBDiscrepancy_add_smul]
  have hc0 : ⦃T u, T v, T w⦄ -
      T (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u + ρ.act (T w) (T u) v +
        Φ ![T u, T v, T w]) = 0 :=
    sub_eq_zero.mpr ((isTwistedRotaBaxterOp_iff ρ Φ T).mp hT u v w)
  have hc1 :
      (⦃𝔗 u, T v, T w⦄ + ⦃T u, 𝔗 v, T w⦄ + ⦃T u, T v, 𝔗 w⦄) -
        (T (ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
            ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
            Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) +
          𝔗 (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u + ρ.act (T w) (T u) v +
            Φ ![T u, T v, T w])) = 0 := sub_eq_zero.mpr (h₁ u v w)
  have hc2 :
      (⦃𝔗 u, 𝔗 v, T w⦄ + ⦃𝔗 v, 𝔗 w, T u⦄ + ⦃𝔗 w, 𝔗 u, T v⦄) -
        (𝔗 (ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
            ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
            Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) +
          T (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v +
            Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w])) = 0 :=
    sub_eq_zero.mpr (h₂ u v w)
  have hc3 :
      ⦃𝔗 u, 𝔗 v, 𝔗 w⦄ -
        (T (Φ ![𝔗 u, 𝔗 v, 𝔗 w]) +
          𝔗 (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v) +
          𝔗 (Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w])) = 0 :=
    sub_eq_zero.mpr (h₃ u v w)
  have hc4 : -𝔗 (Φ ![𝔗 u, 𝔗 v, 𝔗 w]) = 0 := neg_eq_zero.mpr (h₄ u v w)
  rw [hc0, hc1, hc2, hc3, hc4]
  simp only [smul_zero, add_zero]

end DeformationEquations

section CharZeroEquivalence

variable {K : Type u} {L : Type v} {V : Type w}
variable [Field K] [CharZero K] [ThreeLie.Ring L] [ThreeLie.Algebra K L]
variable [AddCommGroup V] [Module K V]

/-- Over a field of characteristic zero, `𝔗` generates a one-parameter infinitesimal deformation
of a `Φ`-twisted Rota-Baxter operator `T` if and only if equations `(15)`–`(18)` hold. -/
theorem generatesInfinitesimalDeformation_iff {ρ : ThreeLie.Rep K L V}
    {Φ : L [⋀^Fin 3]→ₗ[K] V} {T 𝔗 : V →ₗ[K] L}
    (hT : IsTwistedRotaBaxterOp K L V ρ Φ T) :
    GeneratesInfinitesimalDeformation K L V ρ Φ T 𝔗 ↔
      InfinitesimalDeformationEq1 K L V ρ Φ T 𝔗 ∧
        InfinitesimalDeformationEq2 K L V ρ Φ T 𝔗 ∧
        InfinitesimalDeformationEq3 K L V ρ Φ T 𝔗 ∧
        InfinitesimalDeformationEq4 K L V Φ 𝔗 := by
  refine ⟨fun hgen ↦ ?_, fun ⟨h₁, h₂, h₃, h₄⟩ ↦
    generatesInfinitesimalDeformation_of_eqs hT h₁ h₂ h₃ h₄⟩
  have heq : ∀ u v w : V,
      (⦃𝔗 u, T v, T w⦄ + ⦃T u, 𝔗 v, T w⦄ + ⦃T u, T v, 𝔗 w⦄ =
        T (ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
           ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
           Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) +
          𝔗 (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u + ρ.act (T w) (T u) v +
            Φ ![T u, T v, T w])) ∧
      (⦃𝔗 u, 𝔗 v, T w⦄ + ⦃𝔗 v, 𝔗 w, T u⦄ + ⦃𝔗 w, 𝔗 u, T v⦄ =
        𝔗 (ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
           ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
           Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) +
          T (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v +
            Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w])) ∧
      (⦃𝔗 u, 𝔗 v, 𝔗 w⦄ =
        T (Φ ![𝔗 u, 𝔗 v, 𝔗 w]) +
          𝔗 (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v) +
          𝔗 (Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w])) ∧
      𝔗 (Φ ![𝔗 u, 𝔗 v, 𝔗 w]) = 0 := by
    intro u v w
    have hpoly : ∀ t : K,
        t • ((⦃𝔗 u, T v, T w⦄ + ⦃T u, 𝔗 v, T w⦄ + ⦃T u, T v, 𝔗 w⦄) -
          (T (ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
              ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
              Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) +
            𝔗 (ρ.act (T u) (T v) w + ρ.act (T v) (T w) u + ρ.act (T w) (T u) v +
              Φ ![T u, T v, T w]))) +
        (t ^ 2) • ((⦃𝔗 u, 𝔗 v, T w⦄ + ⦃𝔗 v, 𝔗 w, T u⦄ + ⦃𝔗 w, 𝔗 u, T v⦄) -
          (𝔗 (ρ.act (T w) (𝔗 u) v + ρ.act (𝔗 v) (T w) u + ρ.act (T u) (𝔗 v) w +
              ρ.act (𝔗 w) (T u) v + ρ.act (T v) (𝔗 w) u + ρ.act (𝔗 u) (T v) w +
              Φ ![𝔗 u, T v, T w] + Φ ![T u, 𝔗 v, T w] + Φ ![T u, T v, 𝔗 w]) +
            T (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v +
              Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w]))) +
        (t ^ 3) • (⦃𝔗 u, 𝔗 v, 𝔗 w⦄ -
          (T (Φ ![𝔗 u, 𝔗 v, 𝔗 w]) +
            𝔗 (ρ.act (𝔗 u) (𝔗 v) w + ρ.act (𝔗 v) (𝔗 w) u + ρ.act (𝔗 w) (𝔗 u) v) +
            𝔗 (Φ ![T u, 𝔗 v, 𝔗 w] + Φ ![𝔗 u, T v, 𝔗 w] + Φ ![𝔗 u, 𝔗 v, T w]))) +
        (t ^ 4) • (-𝔗 (Φ ![𝔗 u, 𝔗 v, 𝔗 w])) = 0 := by
      intro t
      have ht := sub_eq_zero.mpr (((isTwistedRotaBaxterOp_iff ρ Φ (T + t • 𝔗)).mp
        ((generatesInfinitesimalDeformation_iff_forall ρ Φ T 𝔗).mp hgen t)) u v w)
      change twistedRBDiscrepancy ρ Φ (T + t • 𝔗) u v w = 0 at ht
      rw [twistedRBDiscrepancy_add_smul,
        sub_eq_zero.mpr ((isTwistedRotaBaxterOp_iff ρ Φ T).mp hT u v w), zero_add] at ht
      exact ht
    obtain ⟨hc1, hc2, hc3, hc4⟩ := vandermonde_deg4 _ _ _ _ hpoly
    exact ⟨sub_eq_zero.mp hc1, sub_eq_zero.mp hc2, sub_eq_zero.mp hc3, neg_eq_zero.mp hc4⟩
  exact ⟨fun u v w ↦ (heq u v w).1, fun u v w ↦ (heq u v w).2.1,
    fun u v w ↦ (heq u v w).2.2.1, fun u v w ↦ (heq u v w).2.2.2⟩

end CharZeroEquivalence

/-! ### Cohomological Interpretation of Infinitesimal Deformations (Note L768) -/

section CohomologyBridge

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]

/-- Note L768: `InfinitesimalDeformationEq1 R L V ρ Φ T 𝔗` holds if and only if `𝔗` defines a
`1`-cocycle in `twistedRBCocycles R L V ρ Φ T 1`. -/
theorem infinitesimalDeformationEq1_iff_mem_cocycles {ρ : ThreeLie.Rep R L V}
    {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L}
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    (𝔗 : V →ₗ[R] L) :
    InfinitesimalDeformationEq1 R L V ρ Φ T 𝔗 ↔
      linearMapToTwistedRBCochain1 (ρ := ρ) (Φ := Φ) (T := T) 𝔗 ∈
        twistedRBCocycles R L V ρ Φ T 1 := by
  rw [infinitesimalDeformationEq1_iff, linearMapToTwistedRBCochain1_mem_cocycles_iff]
  refine forall₃_congr fun u v w ↦ ?_
  have hcyc1 : Φ ![T v, T w, 𝔗 u] = Φ ![𝔗 u, T v, T w] :=
    (alt3_cycle Φ (𝔗 u) (T v) (T w)).symm
  have hcyc2 : Φ ![T w, T u, 𝔗 v] = Φ ![T u, 𝔗 v, T w] :=
    alt3_cycle Φ (T w) (T u) (𝔗 v)
  rw [hcyc1, hcyc2]
  simp only [map_add]
  constructor <;> intro h
  · calc
      ⦃T u, T v, 𝔗 w⦄ + ⦃𝔗 u, T v, T w⦄ + ⦃T u, 𝔗 v, T w⦄
          = ⦃𝔗 u, T v, T w⦄ + ⦃T u, 𝔗 v, T w⦄ + ⦃T u, T v, 𝔗 w⦄ := by abel
      _ = _ := h
      _ = _ := by abel
  · calc
      ⦃𝔗 u, T v, T w⦄ + ⦃T u, 𝔗 v, T w⦄ + ⦃T u, T v, 𝔗 w⦄
          = ⦃T u, T v, 𝔗 w⦄ + ⦃𝔗 u, T v, T w⦄ + ⦃T u, 𝔗 v, T w⦄ := by abel
      _ = _ := h
      _ = _ := by abel

end CohomologyBridge

section DeformationClass

variable {K : Type u} {L : Type v} {V : Type w}
variable [Field K] [CharZero K] [ThreeLie.Ring L] [ThreeLie.Algebra K L]
variable [AddCommGroup V] [Module K V]

/-- Every generator `𝔗` of a one-parameter infinitesimal deformation of `T` defines a `1`-cocycle
in `twistedRBCocycles K L V ρ Φ T 1`. -/
theorem mem_twistedRBCocycles_of_generatesInfinitesimalDeformation
    {ρ : ThreeLie.Rep K L V} {Φ : L [⋀^Fin 3]→ₗ[K] V} {T 𝔗 : V →ₗ[K] L}
    [Fact (ThreeLie.IsCocycle2 K L V ρ Φ)] [hT : Fact (IsTwistedRotaBaxterOp K L V ρ Φ T)]
    (h𝔗 : GeneratesInfinitesimalDeformation K L V ρ Φ T 𝔗) :
    linearMapToTwistedRBCochain1 (ρ := ρ) (Φ := Φ) (T := T) 𝔗 ∈
      twistedRBCocycles K L V ρ Φ T 1 :=
  (infinitesimalDeformationEq1_iff_mem_cocycles 𝔗).mp
    ((generatesInfinitesimalDeformation_iff hT.out).mp h𝔗).1

/-- Cohomology class in `H^2_T(V; L)` (`TwistedRBCohomology K L V ρ Φ T 1`) determined by a
one-parameter infinitesimal deformation `𝔗` of `T`. -/
noncomputable def infinitesimalDeformationClass
    {ρ : ThreeLie.Rep K L V} {Φ : L [⋀^Fin 3]→ₗ[K] V} {T 𝔗 : V →ₗ[K] L}
    [Fact (ThreeLie.IsCocycle2 K L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp K L V ρ Φ T)]
    (h𝔗 : GeneratesInfinitesimalDeformation K L V ρ Φ T 𝔗) :
    TwistedRBCohomology K L V ρ Φ T 1 :=
  mkTwistedRBCohomology K L V ρ Φ T 1
    ⟨linearMapToTwistedRBCochain1 𝔗,
      mem_twistedRBCocycles_of_generatesInfinitesimalDeformation h𝔗⟩

/-- Definitional formula for `infinitesimalDeformationClass`. -/
theorem infinitesimalDeformationClass_def
    {ρ : ThreeLie.Rep K L V} {Φ : L [⋀^Fin 3]→ₗ[K] V} {T 𝔗 : V →ₗ[K] L}
    [Fact (ThreeLie.IsCocycle2 K L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp K L V ρ Φ T)]
    (h𝔗 : GeneratesInfinitesimalDeformation K L V ρ Φ T 𝔗) :
    infinitesimalDeformationClass h𝔗 =
      mkTwistedRBCohomology K L V ρ Φ T 1
        ⟨linearMapToTwistedRBCochain1 𝔗,
          mem_twistedRBCocycles_of_generatesInfinitesimalDeformation h𝔗⟩ := by rfl

/-- Two infinitesimal deformations `𝔗₁, 𝔗₂` lie in the same cohomology class in `H^2_T(V; L)` if
and only if `𝔗₁ - 𝔗₂ = δ(𝔛)` for some `𝔛 ∈ ⋀[K]^2 L`. -/
theorem infinitesimalDeformationClass_eq_iff
    {ρ : ThreeLie.Rep K L V} {Φ : L [⋀^Fin 3]→ₗ[K] V} {T 𝔗₁ 𝔗₂ : V →ₗ[K] L}
    [Fact (ThreeLie.IsCocycle2 K L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp K L V ρ Φ T)]
    (h₁ : GeneratesInfinitesimalDeformation K L V ρ Φ T 𝔗₁)
    (h₂ : GeneratesInfinitesimalDeformation K L V ρ Φ T 𝔗₂) :
    infinitesimalDeformationClass h₁ = infinitesimalDeformationClass h₂ ↔
      ∃ 𝔛 : ⋀[K]^2 L, ∀ u : V, 𝔗₁ u - 𝔗₂ u = deltaMap K L V ρ Φ T 𝔛 u := by
  rw [infinitesimalDeformationClass_def, infinitesimalDeformationClass_def]
  exact mkTwistedRBCohomology_one_eq_iff 𝔗₁ 𝔗₂ _ _

/-- The zero deformation defines the zero cohomology class in `H^2_T(V; L)`. -/
@[simp] theorem infinitesimalDeformationClass_zero
    {ρ : ThreeLie.Rep K L V} {Φ : L [⋀^Fin 3]→ₗ[K] V} {T : V →ₗ[K] L}
    [Fact (ThreeLie.IsCocycle2 K L V ρ Φ)] [hT : Fact (IsTwistedRotaBaxterOp K L V ρ Φ T)] :
    infinitesimalDeformationClass (generatesInfinitesimalDeformation_zero K L V hT.out) = 0 := by
  rw [infinitesimalDeformationClass_def, mkTwistedRBCohomology_eq_zero_iff]
  change linearMapToTwistedRBCochain1 (0 : V →ₗ[K] L) ∈ twistedRBCoboundaries K L V ρ Φ T 1
  have hz : linearMapToTwistedRBCochain1 (ρ := ρ) (Φ := Φ) (T := T) (0 : V →ₗ[K] L) = 0 := by
    rw [linearMapToTwistedRBCochain1_def, LinearMap.zero_comp, map_zero]
    rfl
  rw [hz]
  exact Submodule.zero_mem _

end DeformationClass

/-! ### Equivalent and Trivial Deformations, Equations (19), and Main Theorem -/

section EquivalenceDefinitions

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

variable (R L V) in
/-- Linear operator `Φ(𝔛, T) : V →ₗ[R] V` sending `u ↦ Φ(𝔛, T u)` for `𝔛 ∈ ⋀[R]^2 L`. -/
noncomputable def phiWedgeOp (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) (𝔛 : ⋀[R]^2 L) : V →ₗ[R] V :=
  (ThreeLie.alt3ToWedgeLM R L V Φ 𝔛).comp T

/-- Pointwise formula for `phiWedgeOp`. -/
theorem phiWedgeOp_apply (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) (𝔛 : ⋀[R]^2 L) (u : V) :
    phiWedgeOp R L V Φ T 𝔛 u = ThreeLie.alt3ToWedgeLM R L V Φ 𝔛 (T u) := by rfl

/-- Evaluation of `phiWedgeOp` on an elementary 2-wedge `x ∧ y`. -/
@[simp, grind =] theorem phiWedgeOp_ιMulti (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) (x y : L) (u : V) :
    phiWedgeOp R L V Φ T (exteriorPower.ιMulti R 2 ![x, y]) u = Φ ![x, y, T u] := by
  rw [phiWedgeOp_apply, ThreeLie.alt3ToWedgeLM_ιMulti]

end EquivalenceDefinitions

section EquivalenceMaps

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]

variable (R L) in
/-- Base algebra linear map `Id_L + t • ad_𝔛 : L →ₗ[R] L` associated to `𝔛 ∈ ⋀[R]^2 L`. -/
noncomputable def deformationBaseMap (𝔛 : ⋀[R]^2 L) (t : R) : L →ₗ[R] L :=
  LinearMap.id + t • (ThreeLie.Derivation.adWedge R L 𝔛 : L →ₗ[R] L)

/-- Definitional formula for `deformationBaseMap`. -/
theorem deformationBaseMap_def (𝔛 : ⋀[R]^2 L) (t : R) :
    deformationBaseMap R L 𝔛 t =
      LinearMap.id + t • (ThreeLie.Derivation.adWedge R L 𝔛 : L →ₗ[R] L) := by rfl

/-- Pointwise evaluation formula for `deformationBaseMap`. -/
@[simp, grind =] theorem deformationBaseMap_apply (𝔛 : ⋀[R]^2 L) (t : R) (x : L) :
    deformationBaseMap R L 𝔛 t x = x + t • ThreeLie.Derivation.adWedge R L 𝔛 x := by rfl

/-- Evaluation of `deformationBaseMap` on an elementary 2-wedge `x ∧ y`. -/
theorem deformationBaseMap_ιMulti (x y : L) (t : R) (z : L) :
    deformationBaseMap R L (exteriorPower.ιMulti R 2 ![x, y]) t z = z + t • ⦃x, y, z⦄ := by
  simp [deformationBaseMap_apply, ThreeLie.Derivation.adWedge_ιMulti]

variable (R L V) in
/-- Representation module linear map `Id_V + t • ρ(𝔛) + t • Φ(𝔛, T) : V →ₗ[R] V` associated to
`𝔛 ∈ ⋀[R]^2 L`. -/
noncomputable def deformationModuleMap (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) (𝔛 : ⋀[R]^2 L) (t : R) : V →ₗ[R] V :=
  LinearMap.id + t • ρ.wedgeAct 𝔛 + t • phiWedgeOp R L V Φ T 𝔛

/-- Definitional formula for `deformationModuleMap`. -/
theorem deformationModuleMap_def (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) (𝔛 : ⋀[R]^2 L) (t : R) :
    deformationModuleMap R L V ρ Φ T 𝔛 t =
      LinearMap.id + t • ρ.wedgeAct 𝔛 + t • phiWedgeOp R L V Φ T 𝔛 := by rfl

/-- Pointwise evaluation formula for `deformationModuleMap`. -/
@[simp, grind =] theorem deformationModuleMap_apply (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L) (𝔛 : ⋀[R]^2 L) (t : R) (u : V) :
    deformationModuleMap R L V ρ Φ T 𝔛 t u =
      u + t • ρ.wedgeAct 𝔛 u + t • phiWedgeOp R L V Φ T 𝔛 u := by rfl

/-- Evaluation of `deformationModuleMap` on an elementary 2-wedge `x ∧ y`. -/
theorem deformationModuleMap_ιMulti (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) (x y : L) (t : R) (u : V) :
    deformationModuleMap R L V ρ Φ T (exteriorPower.ιMulti R 2 ![x, y]) t u =
      u + t • ρ.act x y u + t • Φ ![x, y, T u] := by
  rw [deformationModuleMap_apply, ThreeLie.Rep.wedgeAct_ιMulti, phiWedgeOp_ιMulti]

end EquivalenceMaps

/-- Two one-parameter infinitesimal deformations `T + t • 𝔗₁` and `T + t • 𝔗₂` of `T` are
equivalent if there exists `𝔛 ∈ ⋀[R]^2 L` such that
`(Id_L + t • ad_𝔛, Id_V + t • ρ(𝔛) + t • Φ(𝔛, T))` is a homomorphism of `Φ`-twisted
Rota-Baxter operators from `T + t • 𝔗₁` to `T + t • 𝔗₂` for all `t : R`. -/
def AreEquivalentDeformations (R : Type u) (L : Type v) (V : Type w)
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]
    (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T 𝔗₁ 𝔗₂ : V →ₗ[R] L) : Prop :=
  ∃ 𝔛 : ⋀[R]^2 L, ∀ t : R,
    ∃ hφ : (∀ x y z : L,
      deformationBaseMap R L 𝔛 t ⦃x, y, z⦄ =
        ⦃deformationBaseMap R L 𝔛 t x, deformationBaseMap R L 𝔛 t y,
          deformationBaseMap R L 𝔛 t z⦄),
      IsTwistedRBHom R L V ρ Φ (T + t • 𝔗₁) (T + t • 𝔗₂)
        ⟨deformationBaseMap R L 𝔛 t, hφ⟩ (deformationModuleMap R L V ρ Φ T 𝔛 t)

/-- A one-parameter infinitesimal deformation `T + t • 𝔗₁` of `T` is trivial if it is equivalent
to the constant deformation `T = T + t • 0`. -/
def IsTrivialDeformation (R : Type u) (L : Type v) (V : Type w)
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]
    (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T 𝔗₁ : V →ₗ[R] L) : Prop :=
  AreEquivalentDeformations R L V ρ Φ T 𝔗₁ 0

section EquivalenceProperties

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]

/-- Definitional unfolding of `AreEquivalentDeformations`. -/
theorem areEquivalentDeformations_def (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T 𝔗₁ 𝔗₂ : V →ₗ[R] L) :
    AreEquivalentDeformations R L V ρ Φ T 𝔗₁ 𝔗₂ =
      ∃ 𝔛 : ⋀[R]^2 L, ∀ t : R,
        ∃ hφ : (∀ x y z : L,
          deformationBaseMap R L 𝔛 t ⦃x, y, z⦄ =
            ⦃deformationBaseMap R L 𝔛 t x, deformationBaseMap R L 𝔛 t y,
              deformationBaseMap R L 𝔛 t z⦄),
          IsTwistedRBHom R L V ρ Φ (T + t • 𝔗₁) (T + t • 𝔗₂)
            ⟨deformationBaseMap R L 𝔛 t, hφ⟩ (deformationModuleMap R L V ρ Φ T 𝔛 t) := by rfl

/-- Definitional unfolding of `IsTrivialDeformation`. -/
theorem isTrivialDeformation_def (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T 𝔗₁ : V →ₗ[R] L) :
    IsTrivialDeformation R L V ρ Φ T 𝔗₁ =
      AreEquivalentDeformations R L V ρ Φ T 𝔗₁ 0 := by rfl

/-- Equivalence characterization of `IsTrivialDeformation`. -/
@[simp, grind =] theorem isTrivialDeformation_iff (ρ : ThreeLie.Rep R L V)
    (Φ : L [⋀^Fin 3]→ₗ[R] V) (T 𝔗₁ : V →ₗ[R] L) :
    IsTrivialDeformation R L V ρ Φ T 𝔗₁ ↔
      AreEquivalentDeformations R L V ρ Φ T 𝔗₁ 0 := by rfl

/-- Every infinitesimal deformation is equivalent to itself (witnessed by `𝔛 = 0`). -/
theorem areEquivalentDeformations_refl (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T 𝔗 : V →ₗ[R] L) :
    AreEquivalentDeformations R L V ρ Φ T 𝔗 𝔗 := by
  refine ⟨0, fun t ↦ ?_⟩
  have hbase : deformationBaseMap R L (0 : ⋀[R]^2 L) t = LinearMap.id := by
    ext x
    simp
  have hmod : deformationModuleMap R L V ρ Φ T (0 : ⋀[R]^2 L) t = LinearMap.id := by
    ext u
    simp [phiWedgeOp_apply]
  refine ⟨fun x y z ↦ by simp [hbase], ?_⟩
  rw [isTwistedRBHom_iff]
  refine ⟨fun u ↦ ?_, fun x y u ↦ ?_, fun x y z ↦ ?_⟩
  · simp [hbase, hmod]
  · simp [hbase, hmod]
  · simp [hbase, hmod]

/-- The zero infinitesimal deformation is trivial. -/
theorem isTrivialDeformation_zero (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V)
    (T : V →ₗ[R] L) :
    IsTrivialDeformation R L V ρ Φ T 0 :=
  areEquivalentDeformations_refl ρ Φ T 0

end EquivalenceProperties

section MainTheorem

variable {K : Type u} {L : Type v} {V : Type w}
variable [Field K] [CharZero K] [ThreeLie.Ring L] [ThreeLie.Algebra K L]
variable [AddCommGroup V] [Module K V]

/-- Extracting equations `(19)` (``) directly from the intertwining
condition `(Id_L + t • ad_𝔛) ∘ (T + t • 𝔗₁) = (T + t • 𝔗₂) ∘ (Id_V + t • ρ(𝔛) + t • Φ(𝔛, T))`
for all `t : K`. -/
theorem nijenhuis_element_eqs_of_intertwines {ρ : ThreeLie.Rep K L V}
    {Φ : L [⋀^Fin 3]→ₗ[K] V} {T 𝔗₁ 𝔗₂ : V →ₗ[K] L} {𝔛 : ⋀[K]^2 L}
    (hinter : ∀ t : K, ∀ u : V,
      deformationBaseMap K L 𝔛 t ((T + t • 𝔗₁) u) =
        (T + t • 𝔗₂) (deformationModuleMap K L V ρ Φ T 𝔛 t u)) :
    (∀ u : V, 𝔗₁ u - 𝔗₂ u = deltaMap K L V ρ Φ T 𝔛 u) ∧
      (∀ u : V,
        ThreeLie.Derivation.adWedge K L 𝔛 (𝔗₁ u) =
          𝔗₂ (ρ.wedgeAct 𝔛 u + phiWedgeOp K L V Φ T 𝔛 u)) := by
  have heval (t : K) (u : V) :
      T u + t • 𝔗₁ u + t • ThreeLie.Derivation.adWedge K L 𝔛 (T u) +
          (t ^ 2) • ThreeLie.Derivation.adWedge K L 𝔛 (𝔗₁ u) =
        T u + t • (T (ρ.wedgeAct 𝔛 u) + T (phiWedgeOp K L V Φ T 𝔛 u)) + t • 𝔗₂ u +
          (t ^ 2) • 𝔗₂ (ρ.wedgeAct 𝔛 u + phiWedgeOp K L V Φ T 𝔛 u) := by
    have h := hinter t u
    simp only [deformationBaseMap_apply, deformationModuleMap_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_add, map_smul, smul_add, smul_smul,
      show t * t = t ^ 2 by ring] at h
    calc
      T u + t • 𝔗₁ u + t • ThreeLie.Derivation.adWedge K L 𝔛 (T u) +
          (t ^ 2) • ThreeLie.Derivation.adWedge K L 𝔛 (𝔗₁ u)
          = T u + t • ThreeLie.Derivation.adWedge K L 𝔛 (T u) +
              (t • 𝔗₁ u + (t ^ 2) • ThreeLie.Derivation.adWedge K L 𝔛 (𝔗₁ u)) := by abel
      _ = T u + t • 𝔗₂ u +
            (t • T (ρ.wedgeAct 𝔛 u) + (t ^ 2) • 𝔗₂ (ρ.wedgeAct 𝔛 u)) +
            (t • T (phiWedgeOp K L V Φ T 𝔛 u) +
              (t ^ 2) • 𝔗₂ (phiWedgeOp K L V Φ T 𝔛 u)) := h
      _ = T u + t • (T (ρ.wedgeAct 𝔛 u) + T (phiWedgeOp K L V Φ T 𝔛 u)) + t • 𝔗₂ u +
            (t ^ 2) • 𝔗₂ (ρ.wedgeAct 𝔛 u + phiWedgeOp K L V Φ T 𝔛 u) := by
          simp only [map_add, smul_add]; abel
  have h2ne : (2 : K) ≠ 0 := by norm_num
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · have h1 := heval 1 u
    have hm1 := heval (-1) u
    simp only [one_pow, one_smul] at h1
    have hp2m1 : (-1 : K) ^ 2 = 1 := by norm_num
    rw [hp2m1] at hm1
    simp only [one_smul, neg_one_smul] at hm1
    have hsub : (2 : K) • (𝔗₁ u - 𝔗₂ u - deltaMap K L V ρ Φ T 𝔛 u) = 0 := by
      have h0 := sub_eq_zero.mpr (congrArg₂ (· - ·) h1 hm1)
      rw [← one_add_one_eq_two, add_smul, one_smul, deltaMap_apply, ← h0]
      simp only [phiWedgeOp_apply]
      abel
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left h2ne)
  · have h1 := heval 1 u
    have hm1 := heval (-1) u
    simp only [one_pow, one_smul] at h1
    have hp2m1 : (-1 : K) ^ 2 = 1 := by norm_num
    rw [hp2m1] at hm1
    simp only [one_smul, neg_one_smul] at hm1
    have hadd : (2 : K) • (ThreeLie.Derivation.adWedge K L 𝔛 (𝔗₁ u) -
        𝔗₂ (ρ.wedgeAct 𝔛 u + phiWedgeOp K L V Φ T 𝔛 u)) = 0 := by
      have h0 := sub_eq_zero.mpr (congrArg₂ (· + ·) h1 hm1)
      rw [← one_add_one_eq_two, add_smul, one_smul, ← h0]
      abel
    exact sub_eq_zero.mp ((smul_eq_zero.mp hadd).resolve_left h2ne)

/-- Equations `(19)` (``) deduced from equivalence of two
one-parameter infinitesimal deformations `𝔗₁` and `𝔗₂`. -/
theorem nijenhuis_element_eqs_of_areEquivalentDeformations {ρ : ThreeLie.Rep K L V}
    {Φ : L [⋀^Fin 3]→ₗ[K] V} {T 𝔗₁ 𝔗₂ : V →ₗ[K] L}
    (heq : AreEquivalentDeformations K L V ρ Φ T 𝔗₁ 𝔗₂) :
    ∃ 𝔛 : ⋀[K]^2 L,
      (∀ u : V, 𝔗₁ u - 𝔗₂ u = deltaMap K L V ρ Φ T 𝔛 u) ∧
      (∀ u : V,
        ThreeLie.Derivation.adWedge K L 𝔛 (𝔗₁ u) =
          𝔗₂ (ρ.wedgeAct 𝔛 u + phiWedgeOp K L V Φ T 𝔛 u)) := by
  obtain ⟨𝔛, h𝔛⟩ := heq
  refine ⟨𝔛, nijenhuis_element_eqs_of_intertwines fun t u ↦ ?_⟩
  obtain ⟨hφ, hhom⟩ := h𝔛 t
  exact ((isTwistedRBHom_iff ρ Φ (T + t • 𝔗₁) (T + t • 𝔗₂)
    ⟨deformationBaseMap K L 𝔛 t, hφ⟩ (deformationModuleMap K L V ρ Φ T 𝔛 t)).mp hhom).1 u

/-- Main Theorem L791–802: equivalent one-parameter infinitesimal deformations `𝔗₁` and `𝔗₂` of
a `Φ`-twisted Rota-Baxter operator `T` define the same cohomology class in `H^2_T(V; L)`. -/
theorem infinitesimalDeformationClass_eq_of_areEquivalent
    {ρ : ThreeLie.Rep K L V} {Φ : L [⋀^Fin 3]→ₗ[K] V} {T 𝔗₁ 𝔗₂ : V →ₗ[K] L}
    [Fact (ThreeLie.IsCocycle2 K L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp K L V ρ Φ T)]
    (h₁ : GeneratesInfinitesimalDeformation K L V ρ Φ T 𝔗₁)
    (h₂ : GeneratesInfinitesimalDeformation K L V ρ Φ T 𝔗₂)
    (heq : AreEquivalentDeformations K L V ρ Φ T 𝔗₁ 𝔗₂) :
    infinitesimalDeformationClass h₁ = infinitesimalDeformationClass h₂ := by
  rw [infinitesimalDeformationClass_eq_iff]
  obtain ⟨𝔛, hdelta, _⟩ := nijenhuis_element_eqs_of_areEquivalentDeformations heq
  exact ⟨𝔛, hdelta⟩

/-- A trivial one-parameter infinitesimal deformation of `T` defines the zero cohomology class in
`H^2_T(V; L)`. -/
theorem infinitesimalDeformationClass_eq_zero_of_isTrivial
    {ρ : ThreeLie.Rep K L V} {Φ : L [⋀^Fin 3]→ₗ[K] V} {T 𝔗₁ : V →ₗ[K] L}
    [Fact (ThreeLie.IsCocycle2 K L V ρ Φ)] [hT : Fact (IsTwistedRotaBaxterOp K L V ρ Φ T)]
    (h₁ : GeneratesInfinitesimalDeformation K L V ρ Φ T 𝔗₁)
    (htriv : IsTrivialDeformation K L V ρ Φ T 𝔗₁) :
    infinitesimalDeformationClass h₁ = 0 := by
  have h0 := generatesInfinitesimalDeformation_zero K L V hT.out
  rw [infinitesimalDeformationClass_eq_of_areEquivalent h₁ h0 htriv,
    infinitesimalDeformationClass_zero]

end MainTheorem

/-! ### Non-Vacuity Witness on `ThreeLie.CanonicalThreeDim K` -/

/-- Joint satisfiability witness over any characteristic-zero field `K` on the non-abelian 3-Lie
algebra `ThreeLie.CanonicalThreeDim K` (with trivial representation and `Φ = 0`):
`T e₀ = e₂`, `𝔗₁ e₀ = -e₀ ≠ 0`, `𝔗₂ = 0`, and `𝔛 = e₀ ∧ e₁` give non-zero operators with
`T ≠ 0`, `𝔗₁ ≠ 0`, `𝔗₁ ≠ 𝔗₂`, `IsTwistedRotaBaxterOp`, `GeneratesInfinitesimalDeformation`,
`IsTrivialDeformation` (`AreEquivalentDeformations K L L ρ Φ T 𝔗₁ 0`), and vanishing cohomology
class in `H^2_T(L; L)`. -/
theorem exists_nontrivial_equivalent_deformations (K : Type u) [Field K] [CharZero K] :
    let L := ThreeLie.CanonicalThreeDim K
    let ρ := ThreeLie.Rep.trivial K L L
    let Φ : L [⋀^Fin 3]→ₗ[K] L := 0
    ∃ T 𝔗₁ 𝔗₂ : L →ₗ[K] L,
      (∃ x y z : L, ⦃x, y, z⦄ ≠ 0) ∧
      T ≠ 0 ∧ 𝔗₁ ≠ 0 ∧ 𝔗₁ ≠ 𝔗₂ ∧
      IsTwistedRotaBaxterOp K L L ρ Φ T ∧
      GeneratesInfinitesimalDeformation K L L ρ Φ T 𝔗₁ ∧
      GeneratesInfinitesimalDeformation K L L ρ Φ T 𝔗₂ ∧
      AreEquivalentDeformations K L L ρ Φ T 𝔗₁ 𝔗₂ ∧
      IsTrivialDeformation K L L ρ Φ T 𝔗₁ ∧
      (∀ (h1 : GeneratesInfinitesimalDeformation K L L ρ Φ T 𝔗₁)
         (_ : Fact (ThreeLie.IsCocycle2 K L L ρ Φ))
         (_ : Fact (IsTwistedRotaBaxterOp K L L ρ Φ T)),
         infinitesimalDeformationClass h1 = 0) := by
  dsimp only
  let T : ThreeLie.CanonicalThreeDim K →ₗ[K] ThreeLie.CanonicalThreeDim K :=
    { toFun := fun x ↦ x.toFun 0 • ThreeLie.CanonicalThreeDim.basisVec K 2
      map_add' := fun x y ↦ by
        simp only [ThreeLie.CanonicalThreeDim.add_toFun, add_smul]
      map_smul' := fun r x ↦ by
        simp only [ThreeLie.CanonicalThreeDim.smul_toFun, RingHom.id_apply, smul_smul] }
  let 𝔗₁ : ThreeLie.CanonicalThreeDim K →ₗ[K] ThreeLie.CanonicalThreeDim K :=
    { toFun := fun x ↦ -(x.toFun 0) • ThreeLie.CanonicalThreeDim.basisVec K 0
      map_add' := fun x y ↦ by
        simp only [ThreeLie.CanonicalThreeDim.add_toFun, neg_add_rev, add_smul]
        abel
      map_smul' := fun r x ↦ by
        simp only [ThreeLie.CanonicalThreeDim.smul_toFun, RingHom.id_apply]
        rw [smul_smul, ← mul_neg] }
  have hT_ne : T ≠ 0 := by
    intro h
    have h0 := congrArg (fun u : ThreeLie.CanonicalThreeDim K ↦ u.toFun 2)
      (LinearMap.congr_fun h (ThreeLie.CanonicalThreeDim.basisVec K 0))
    simp [T] at h0
  have h𝔗₁_ne : 𝔗₁ ≠ 0 := by
    intro h
    have h0 := congrArg (fun u : ThreeLie.CanonicalThreeDim K ↦ u.toFun 0)
      (LinearMap.congr_fun h (ThreeLie.CanonicalThreeDim.basisVec K 0))
    simp [𝔗₁] at h0
  have hgen₁ :
      GeneratesInfinitesimalDeformation K (ThreeLie.CanonicalThreeDim K)
        (ThreeLie.CanonicalThreeDim K)
        (ThreeLie.Rep.trivial K (ThreeLie.CanonicalThreeDim K) (ThreeLie.CanonicalThreeDim K))
        0 T 𝔗₁ := by
    rw [generatesInfinitesimalDeformation_iff_forall]
    intro t
    rw [isTwistedRotaBaxterOp_iff]
    intro u v w
    have hzero : ∀ x y z : ThreeLie.CanonicalThreeDim K,
        ⦃(T + t • 𝔗₁) x, (T + t • 𝔗₁) y, (T + t • 𝔗₁) z⦄ = 0 := by
      intro x y z
      ext i
      fin_cases i
      · simp [T, 𝔗₁]
      · simp
      · simp
    rw [hzero u v w]
    simp
  have hT_rb :
      IsTwistedRotaBaxterOp K (ThreeLie.CanonicalThreeDim K) (ThreeLie.CanonicalThreeDim K)
        (ThreeLie.Rep.trivial K (ThreeLie.CanonicalThreeDim K) (ThreeLie.CanonicalThreeDim K))
        0 T :=
    hgen₁.isTwistedRotaBaxterOp
  have hgen₂ :
      GeneratesInfinitesimalDeformation K (ThreeLie.CanonicalThreeDim K)
        (ThreeLie.CanonicalThreeDim K)
        (ThreeLie.Rep.trivial K (ThreeLie.CanonicalThreeDim K) (ThreeLie.CanonicalThreeDim K))
        0 T 0 :=
    generatesInfinitesimalDeformation_zero K (ThreeLie.CanonicalThreeDim K)
      (ThreeLie.CanonicalThreeDim K) hT_rb
  have hbr : ∀ x : ThreeLie.CanonicalThreeDim K,
      ⦃ThreeLie.CanonicalThreeDim.basisVec K 0,
        ThreeLie.CanonicalThreeDim.basisVec K 1, x⦄ =
        x.toFun 2 • ThreeLie.CanonicalThreeDim.basisVec K 0 := by
    intro x
    ext i
    fin_cases i <;> simp
  have hequiv :
      AreEquivalentDeformations K (ThreeLie.CanonicalThreeDim K) (ThreeLie.CanonicalThreeDim K)
        (ThreeLie.Rep.trivial K (ThreeLie.CanonicalThreeDim K) (ThreeLie.CanonicalThreeDim K))
        0 T 𝔗₁ 0 := by
    refine ⟨exteriorPower.ιMulti K 2
      ![ThreeLie.CanonicalThreeDim.basisVec K 0,
        ThreeLie.CanonicalThreeDim.basisVec K 1], fun t ↦ ?_⟩
    have hφ : ∀ x y z : ThreeLie.CanonicalThreeDim K,
        deformationBaseMap K (ThreeLie.CanonicalThreeDim K)
          (exteriorPower.ιMulti K 2
            ![ThreeLie.CanonicalThreeDim.basisVec K 0,
              ThreeLie.CanonicalThreeDim.basisVec K 1]) t ⦃x, y, z⦄ =
          ⦃deformationBaseMap K (ThreeLie.CanonicalThreeDim K)
              (exteriorPower.ιMulti K 2
                ![ThreeLie.CanonicalThreeDim.basisVec K 0,
                  ThreeLie.CanonicalThreeDim.basisVec K 1]) t x,
            deformationBaseMap K (ThreeLie.CanonicalThreeDim K)
              (exteriorPower.ιMulti K 2
                ![ThreeLie.CanonicalThreeDim.basisVec K 0,
                  ThreeLie.CanonicalThreeDim.basisVec K 1]) t y,
            deformationBaseMap K (ThreeLie.CanonicalThreeDim K)
              (exteriorPower.ιMulti K 2
                ![ThreeLie.CanonicalThreeDim.basisVec K 0,
                  ThreeLie.CanonicalThreeDim.basisVec K 1]) t z⦄ := by
      intro x y z
      simp only [deformationBaseMap_ιMulti, hbr]
      ext i
      fin_cases i
      · simp
        ring
      · simp
      · simp
    refine ⟨hφ, ?_⟩
    rw [isTwistedRBHom_iff]
    refine ⟨fun u ↦ ?_, fun x y u ↦ ?_, fun x y z ↦ ?_⟩
    · ext i
      fin_cases i
      · simp [T, 𝔗₁]
      · simp [T, 𝔗₁]
      · simp [T, 𝔗₁]
    · simp
    · change deformationModuleMap K (ThreeLie.CanonicalThreeDim K) (ThreeLie.CanonicalThreeDim K)
        (ThreeLie.Rep.trivial K (ThreeLie.CanonicalThreeDim K) (ThreeLie.CanonicalThreeDim K))
        0 T _ t 0 = 0
      simp
  exact ⟨T, 𝔗₁, 0, ThreeLie.CanonicalThreeDim.exists_bracket_ne_zero,
    hT_ne, h𝔗₁_ne, h𝔗₁_ne, hT_rb, hgen₁, hgen₂, hequiv, hequiv,
    fun h1 _ _ ↦ infinitesimalDeformationClass_eq_zero_of_isTrivial h1 hequiv⟩

end Papers.arxiv_2107_13950

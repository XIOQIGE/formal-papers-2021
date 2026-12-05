module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apurba Das, Shuangjian Guo, "Twisted
   relative Rota-Baxter operators on Leibniz algebras and NS-Leibniz algebras",
   arXiv:2102.09752v1, https://arxiv.org/abs/2102.09752. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2102_09752.TwistedRotaBaxter

/-!
# Power Series Extensions of Left Leibniz Algebras, Bimodules, and Cochains

This module formalizes the formal power series extensions `R[[t]]`, `L[[t]]`, `V[[t]]`, the
`R[[t]]`-bilinear extension of a `2`-cocycle `H`, and `R[[t]]`-linear extensions of sequences of
linear maps from Subsection 4.2 of Apurba Das and Shuangjian Guo, *Twisted relative Rota-Baxter
operators on Leibniz algebras and NS-Leibniz algebras* (`arXiv:2102.09752v1`), over an arbitrary
commutative ring `R`.

## Main declarations

- `Papers.«arxiv-2102.09752».FormalPowerSeries`,
  `Papers.«arxiv-2102.09752».formalPowerSeriesRingEquiv`: formal power series `M[[t]]` as a
  `PowerSeries R`-module and identification `R[[t]] ≃ₗ[R] PowerSeries R`.
- `Papers.«arxiv-2102.09752».PowerSeriesLeibniz`: left Leibniz `PowerSeries R`-algebra `L[[t]]`.
- `Papers.«arxiv-2102.09752».powerSeriesBimodule`: `PowerSeries R`-bilinear representation
  `V[[t]]` of `L[[t]]`.
- `Papers.«arxiv-2102.09752».powerSeriesCocycle`,
  `Papers.«arxiv-2102.09752».d2_powerSeriesCocycle`: `PowerSeries R`-bilinear extension of a
  `2`-cocycle `H` to `L[[t]]` with coefficients in `V[[t]]`.
- `Papers.«arxiv-2102.09752».powerSeriesLinearMap`,
  `Papers.«arxiv-2102.09752».powerSeriesLinearMap_comp`,
  `Papers.«arxiv-2102.09752».powerSeriesInvSeq`,
  `Papers.«arxiv-2102.09752».powerSeriesLinearEquiv`: `PowerSeries R`-linear extensions of
  sequences of `R`-linear maps, Cauchy composition, and Neumann-series inverses when the constant
  term is the identity.

## Source correspondence

- `main.tex`, Subsection 4.2 (lines 605–625): `FormalPowerSeries`,
  `PowerSeriesLeibniz`, `powerSeriesBimodule`, `powerSeriesCocycle`, `d2_powerSeriesCocycle`,
  `powerSeriesLinearMap`.
-/

@[expose] public section

namespace Papers.arxiv_2102_09752

universe u v w

section AntidiagonalHelpers

private theorem sum_antidiagonal_assoc {N : Type*} [AddCommMonoid N] (n : ℕ)
    (F : ℕ → ℕ → ℕ → N) :
    ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, F q.1 q.2 p.2 =
      ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2, F p.1 r.1 r.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (x : Σ p : ℕ × ℕ, ℕ × ℕ) _ ↦ (⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩ :
      Σ p : ℕ × ℕ, ℕ × ℕ)) ?_ ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    rcases hx with ⟨hx1, hx2⟩
    exact ⟨by omega, trivial⟩
  · intro x₁ hx₁ x₂ hx₂ h
    rcases x₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
    rcases x₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
    rcases hx₁ with ⟨hx1a, hx1b⟩
    rcases hx₂ with ⟨hx2a, hx2b⟩
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, _⟩, h2⟩
    have h2' := eq_of_heq h2
    simp only [Prod.mk.injEq] at h2'
    rcases h2' with ⟨rfl, rfl⟩
    have ha : a₁ = a₂ := by omega
    subst ha; rfl
  · intro y hy
    rcases y with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    rcases hy with ⟨hy1, hy2⟩
    refine ⟨⟨(a + c, d), (a, c)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, and_true, true_and]; omega
  · intro _ _; rfl

private theorem sum_antidiagonal_swap {N : Type*} [AddCommMonoid N] (n : ℕ)
    (F : ℕ → ℕ → N) :
    ∑ p ∈ Finset.antidiagonal n, F p.1 p.2 = ∑ p ∈ Finset.antidiagonal n, F p.2 p.1 := by
  refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_antidiagonal] at hp ⊢; omega
  · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro q hq; simp only [Finset.mem_antidiagonal] at hq
    refine ⟨(q.2, q.1), ?_, rfl⟩; simp only [Finset.mem_antidiagonal]; omega
  · intro _ _; rfl

private theorem sum_antidiagonal_assoc_swap_left {N : Type*} [AddCommMonoid N] (n : ℕ)
    (F : ℕ → ℕ → ℕ → N) :
    ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2, F r.1 p.1 r.2 =
      ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2, F p.1 r.1 r.2 := by
  calc
    ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2, F r.1 p.1 r.2 =
        ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, F q.2 q.1 p.2 :=
      (sum_antidiagonal_assoc n (fun a b c ↦ F b a c)).symm
    _ = ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, F q.1 q.2 p.2 :=
      Finset.sum_congr rfl fun p _ ↦ sum_antidiagonal_swap p.1 (fun a b ↦ F b a p.2)
    _ = ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2, F p.1 r.1 r.2 :=
      sum_antidiagonal_assoc n F

private theorem sum_antidiagonal_zero_left {N : Type*} [AddCommMonoid N] (n : ℕ)
    (F : ℕ → ℕ → N) (h : ∀ a b, a ≠ 0 → F a b = 0) :
    ∑ p ∈ Finset.antidiagonal n, F p.1 p.2 = F 0 n := by
  rw [Finset.sum_eq_single (0, n)]
  · intro p hp hne
    apply h; intro ha; apply hne
    have hsum := Finset.mem_antidiagonal.mp hp
    exact Prod.ext ha (by omega)
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hnot

end AntidiagonalHelpers

/-! ### Formal power series modules `M[[t]]` over `PowerSeries R` -/

section FormalPowerSeriesModule

/-- Formal power series `∑_{n=0}^∞ m_n t^n` with coefficients in `M`. -/
def FormalPowerSeries (M : Type v) : Type v := ℕ → M

namespace FormalPowerSeries

/-- Construct a formal power series from its coefficient sequence `n ↦ m_n`. -/
def ofSeq {M : Type v} (f : ℕ → M) : FormalPowerSeries M := f

/-- The `n`-th coefficient of a formal power series. -/
def coeff {M : Type v} (n : ℕ) (x : FormalPowerSeries M) : M := x n

/-- Applying `coeff n` to `ofSeq f` returns `f n`. -/
@[simp, grind =] theorem coeff_ofSeq {M : Type v} (f : ℕ → M) (n : ℕ) :
    coeff n (ofSeq f) = f n := rfl

/-- Two formal power series are equal iff all their coefficients are equal. -/
@[ext] theorem ext {M : Type v} {x y : FormalPowerSeries M}
    (h : ∀ n : ℕ, coeff n x = coeff n y) : x = y := funext h

/-- Constant formal power series embedding `m : M` in degree `0`. -/
def const {M : Type v} [Zero M] (m : M) : FormalPowerSeries M :=
  ofSeq fun n ↦ if n = 0 then m else 0

/-- Degree-`0` coefficient of `const m` is `m`. -/
@[simp] theorem coeff_const_zero {M : Type v} [Zero M] (m : M) : coeff 0 (const m) = m := rfl

/-- Positive-degree coefficients of `const m` vanish. -/
@[simp] theorem coeff_const_succ {M : Type v} [Zero M] (m : M) (n : ℕ) :
    coeff (n + 1) (const m) = 0 := rfl

instance instAddCommGroup {M : Type v} [AddCommGroup M] :
    AddCommGroup (FormalPowerSeries M) :=
  inferInstanceAs (AddCommGroup (ℕ → M))

/-- `n`-th coefficient of `0` is `0`. -/
@[simp, grind =] theorem coeff_zero {M : Type v} [AddCommGroup M] (n : ℕ) :
    coeff n (0 : FormalPowerSeries M) = 0 := rfl

/-- `n`-th coefficient of `x + y` is `coeff n x + coeff n y`. -/
@[simp, grind =] theorem coeff_add {M : Type v} [AddCommGroup M]
    (x y : FormalPowerSeries M) (n : ℕ) :
    coeff n (x + y) = coeff n x + coeff n y := rfl

/-- `n`-th coefficient of `-x` is `-coeff n x`. -/
@[simp, grind =] theorem coeff_neg {M : Type v} [AddCommGroup M]
    (x : FormalPowerSeries M) (n : ℕ) :
    coeff n (-x) = -coeff n x := rfl

/-- `n`-th coefficient of `x - y` is `coeff n x - coeff n y`. -/
@[simp, grind =] theorem coeff_sub {M : Type v} [AddCommGroup M]
    (x y : FormalPowerSeries M) (n : ℕ) :
    coeff n (x - y) = coeff n x - coeff n y := rfl

instance instModuleBase {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] : Module R (FormalPowerSeries M) :=
  inferInstanceAs (Module R (ℕ → M))

/-- `n`-th coefficient of `r • x` for `r : R` and `x : FormalPowerSeries M`. -/
@[simp, grind =] theorem coeff_base_smul {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] (r : R) (x : FormalPowerSeries M) (n : ℕ) :
    coeff n (r • x) = r • coeff n x := rfl

noncomputable instance instSMulPowerSeries {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] : SMul (PowerSeries R) (FormalPowerSeries M) where
  smul f x := ofSeq fun n ↦
    ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f • coeff p.2 x

/-- `n`-th coefficient of `f • x` for `f : PowerSeries R` and `x : FormalPowerSeries M`. -/
@[simp] theorem coeff_smul {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] (f : PowerSeries R) (x : FormalPowerSeries M) (n : ℕ) :
    coeff n (f • x) =
      ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f • coeff p.2 x := rfl

noncomputable instance instModulePowerSeries {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] : Module (PowerSeries R) (FormalPowerSeries M) where
  one_smul x := by
    ext n; rw [coeff_smul]
    rw [sum_antidiagonal_zero_left n (fun a b ↦ PowerSeries.coeff a 1 • coeff b x)
      (fun a b ha ↦ by simp [PowerSeries.coeff_one, ha])]
    simp
  mul_smul f g x := by
    ext n; simp only [coeff_smul, PowerSeries.coeff_mul, Finset.sum_smul, mul_smul]
    rw [sum_antidiagonal_assoc n (fun a b c ↦
      PowerSeries.coeff a f • PowerSeries.coeff b g • coeff c x)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.smul_sum]
  smul_zero f := by ext n; simp
  smul_add f x y := by ext n; simp [smul_add, Finset.sum_add_distrib]
  add_smul f g x := by ext n; simp [add_smul, Finset.sum_add_distrib]
  zero_smul x := by ext n; simp

end FormalPowerSeries

/-- `R`-linear equivalence identifying `FormalPowerSeries R` with `PowerSeries R` (`R⟦X⟧`). -/
noncomputable def formalPowerSeriesRingEquiv (R : Type u) [CommRing R] :
    FormalPowerSeries R ≃ₗ[R] PowerSeries R where
  toFun x := PowerSeries.mk (fun n ↦ FormalPowerSeries.coeff n x)
  invFun f := FormalPowerSeries.ofSeq (fun n ↦ PowerSeries.coeff n f)
  map_add' x y := by ext n; simp
  map_smul' r x := by ext n; simp
  left_inv x := by ext n; simp
  right_inv f := by ext n; simp

end FormalPowerSeriesModule

/-! ### Left Leibniz `PowerSeries R`-algebra `L[[t]]` -/

section PowerSeriesLeibnizSection

/-- Formal power series Leibniz algebra `L[[t]]` over `PowerSeries R`. -/
def PowerSeriesLeibniz (L : Type v) : Type v := FormalPowerSeries L

namespace PowerSeriesLeibniz

/-- Canonical equivalence `FormalPowerSeries L ≃ PowerSeriesLeibniz L`. -/
def ofSeries {L : Type v} : FormalPowerSeries L ≃ PowerSeriesLeibniz L :=
  Equiv.refl (FormalPowerSeries L)

/-- The `n`-th coefficient of an element of `PowerSeriesLeibniz L`. -/
def coeff {L : Type v} (n : ℕ) (x : PowerSeriesLeibniz L) : L :=
  FormalPowerSeries.coeff n (ofSeries.symm x)

/-- Two elements of `PowerSeriesLeibniz L` are equal iff all their coefficients agree. -/
@[ext] theorem ext {L : Type v} {x y : PowerSeriesLeibniz L}
    (h : ∀ n : ℕ, coeff n x = coeff n y) : x = y :=
  ofSeries.symm.injective (FormalPowerSeries.ext h)

/-- Constant embedding `L → PowerSeriesLeibniz L`. -/
def const {L : Type v} [Zero L] (x : L) : PowerSeriesLeibniz L :=
  ofSeries (FormalPowerSeries.const x)

/-- Degree-`0` coefficient of `const x` is `x`. -/
@[simp] theorem coeff_const_zero {L : Type v} [Zero L] (x : L) : coeff 0 (const x) = x := rfl

/-- Positive-degree coefficients of `const x` vanish. -/
@[simp] theorem coeff_const_succ {L : Type v} [Zero L] (x : L) (n : ℕ) :
    coeff (n + 1) (const x) = 0 := rfl

instance instAddCommGroup {L : Type v} [AddCommGroup L] :
    AddCommGroup (PowerSeriesLeibniz L) :=
  inferInstanceAs (AddCommGroup (FormalPowerSeries L))

/-- `n`-th coefficient of `0` is `0`. -/
@[simp, grind =] theorem coeff_zero {L : Type v} [AddCommGroup L] (n : ℕ) :
    coeff n (0 : PowerSeriesLeibniz L) = 0 := rfl

/-- `n`-th coefficient of `x + y` is `coeff n x + coeff n y`. -/
@[simp, grind =] theorem coeff_add {L : Type v} [AddCommGroup L]
    (x y : PowerSeriesLeibniz L) (n : ℕ) :
    coeff n (x + y) = coeff n x + coeff n y := rfl

/-- `n`-th coefficient of `x - y` is `coeff n x - coeff n y`. -/
@[simp, grind =] theorem coeff_sub {L : Type v} [AddCommGroup L]
    (x y : PowerSeriesLeibniz L) (n : ℕ) :
    coeff n (x - y) = coeff n x - coeff n y := rfl

noncomputable instance instModulePowerSeries {R : Type u} {L : Type v} [CommRing R]
    [AddCommGroup L] [Module R L] : Module (PowerSeries R) (PowerSeriesLeibniz L) :=
  inferInstanceAs (Module (PowerSeries R) (FormalPowerSeries L))

/-- `n`-th coefficient of `f • x` for `f : PowerSeries R`. -/
@[simp] theorem coeff_smul {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L]
    [Module R L] (f : PowerSeries R) (x : PowerSeriesLeibniz L) (n : ℕ) :
    coeff n (f • x) =
      ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f • coeff p.2 x := rfl

instance instBracket {L : Type v} [AddCommGroup L] [Bracket L L] :
    Bracket (PowerSeriesLeibniz L) (PowerSeriesLeibniz L) where
  bracket x y := ofSeries (FormalPowerSeries.ofSeq fun n ↦
    ∑ p ∈ Finset.antidiagonal n, ⁅coeff p.1 x, coeff p.2 y⁆)

/-- `n`-th coefficient of `⁅x, y⁆` in `PowerSeriesLeibniz L`. -/
@[simp] theorem coeff_lie {L : Type v} [AddCommGroup L] [Bracket L L]
    (x y : PowerSeriesLeibniz L) (n : ℕ) :
    coeff n ⁅x, y⁆ = ∑ p ∈ Finset.antidiagonal n, ⁅coeff p.1 x, coeff p.2 y⁆ := rfl

private theorem lie_finset_sum {L : Type v} [LeftLeibnizRing L] {ι : Type*} (s : Finset ι)
    (x : L) (g : ι → L) : ⁅x, ∑ i ∈ s, g i⁆ = ∑ i ∈ s, ⁅x, g i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, LeftLeibnizRing.lie_add, ih]

private theorem finset_sum_lie {L : Type v} [LeftLeibnizRing L] {ι : Type*} (s : Finset ι)
    (g : ι → L) (y : L) : ⁅∑ i ∈ s, g i, y⁆ = ∑ i ∈ s, ⁅g i, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, LeftLeibnizRing.add_lie, ih]

instance instLeftLeibnizRing {L : Type v} [LeftLeibnizRing L] :
    LeftLeibnizRing (PowerSeriesLeibniz L) where
  add_lie x y z := by ext n; simp [LeftLeibnizRing.add_lie, Finset.sum_add_distrib]
  lie_add x y z := by ext n; simp [LeftLeibnizRing.lie_add, Finset.sum_add_distrib]
  leibniz_lie x y z := by
    ext n
    calc
      coeff n ⁅x, ⁅y, z⁆⁆ =
          ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
            ⁅coeff p.1 x, ⁅coeff r.1 y, coeff r.2 z⁆⁆ := by
        simp only [coeff_lie, lie_finset_sum]
      _ = ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
            (⁅⁅coeff p.1 x, coeff r.1 y⁆, coeff r.2 z⁆ +
              ⁅coeff r.1 y, ⁅coeff p.1 x, coeff r.2 z⁆⁆) := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        exact leibniz_lie (coeff p.1 x) (coeff r.1 y) (coeff r.2 z)
      _ = (∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
            ⁅⁅coeff p.1 x, coeff r.1 y⁆, coeff r.2 z⁆) +
          (∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
            ⁅coeff r.1 y, ⁅coeff p.1 x, coeff r.2 z⁆⁆) := by
        simp only [Finset.sum_add_distrib]
      _ = (∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1,
            ⁅⁅coeff q.1 x, coeff q.2 y⁆, coeff p.2 z⁆) +
          (∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
            ⁅coeff p.1 y, ⁅coeff r.1 x, coeff r.2 z⁆⁆) := by
        rw [← sum_antidiagonal_assoc n (fun a b c ↦ ⁅⁅coeff a x, coeff b y⁆, coeff c z⁆),
          sum_antidiagonal_assoc_swap_left n (fun a b c ↦ ⁅coeff a y, ⁅coeff b x, coeff c z⁆⁆)]
      _ = coeff n (⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆) := by
        simp only [coeff_add, coeff_lie, finset_sum_lie, lie_finset_sum]

noncomputable instance instLeftLeibnizAlgebra {R : Type u} {L : Type v} [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    LeftLeibnizAlgebra (PowerSeries R) (PowerSeriesLeibniz L) where
  smul_lie f x y := by
    ext n
    simp only [coeff_lie, coeff_smul, finset_sum_lie, LeftLeibnizAlgebra.smul_lie,
      Finset.smul_sum]
    exact sum_antidiagonal_assoc n (fun a b c ↦
      PowerSeries.coeff a f • ⁅coeff b x, coeff c y⁆)
  lie_smul f x y := by
    ext n
    simp only [coeff_lie, coeff_smul, lie_finset_sum, LeftLeibnizAlgebra.lie_smul,
      Finset.smul_sum]
    exact sum_antidiagonal_assoc_swap_left n (fun a b c ↦
      PowerSeries.coeff a f • ⁅coeff b x, coeff c y⁆)

end PowerSeriesLeibniz

end PowerSeriesLeibnizSection

/-! ### Power series bimodules, `2`-cocycles, and linear map extensions -/

section PowerSeriesBimoduleAndMaps

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- `PowerSeries R`-bilinear representation `V[[t]]` of `PowerSeriesLeibniz L` induced by
`B : LeibnizBimodule R L V`. -/
noncomputable def powerSeriesBimodule (B : LeibnizBimodule R L V) :
    LeibnizBimodule (PowerSeries R) (PowerSeriesLeibniz L) (FormalPowerSeries V) where
  lact := LinearMap.mk₂ (PowerSeries R)
    (fun x v ↦ FormalPowerSeries.ofSeq fun n ↦
      ∑ p ∈ Finset.antidiagonal n,
        B.lact (PowerSeriesLeibniz.coeff p.1 x) (FormalPowerSeries.coeff p.2 v))
    (fun _ _ _ ↦ by ext n; simp [Finset.sum_add_distrib])
    (fun f x v ↦ by
      ext n
      change ∑ p ∈ Finset.antidiagonal n,
          B.lact (PowerSeriesLeibniz.coeff p.1 (f • x)) (FormalPowerSeries.coeff p.2 v) =
        ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f •
          ∑ q ∈ Finset.antidiagonal p.2,
            B.lact (PowerSeriesLeibniz.coeff q.1 x) (FormalPowerSeries.coeff q.2 v)
      simp only [PowerSeriesLeibniz.coeff_smul, map_sum B.lact, LinearMap.sum_apply,
        map_smul B.lact, LinearMap.smul_apply, Finset.smul_sum]
      exact sum_antidiagonal_assoc n (fun a b c ↦
        PowerSeries.coeff a f •
          B.lact (PowerSeriesLeibniz.coeff b x) (FormalPowerSeries.coeff c v)))
    (fun _ _ _ ↦ by ext n; simp [Finset.sum_add_distrib])
    (fun f x v ↦ by
      ext n
      change ∑ p ∈ Finset.antidiagonal n,
          B.lact (PowerSeriesLeibniz.coeff p.1 x) (FormalPowerSeries.coeff p.2 (f • v)) =
        ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f •
          ∑ q ∈ Finset.antidiagonal p.2,
            B.lact (PowerSeriesLeibniz.coeff q.1 x) (FormalPowerSeries.coeff q.2 v)
      simp only [FormalPowerSeries.coeff_smul, map_sum (B.lact _), map_smul (B.lact _),
        Finset.smul_sum]
      exact sum_antidiagonal_assoc_swap_left n (fun a b c ↦
        PowerSeries.coeff a f •
          B.lact (PowerSeriesLeibniz.coeff b x) (FormalPowerSeries.coeff c v)))
  ract := LinearMap.mk₂ (PowerSeries R)
    (fun v x ↦ FormalPowerSeries.ofSeq fun n ↦
      ∑ p ∈ Finset.antidiagonal n,
        B.ract (FormalPowerSeries.coeff p.1 v) (PowerSeriesLeibniz.coeff p.2 x))
    (fun _ _ _ ↦ by ext n; simp [Finset.sum_add_distrib])
    (fun f v x ↦ by
      ext n
      change ∑ p ∈ Finset.antidiagonal n,
          B.ract (FormalPowerSeries.coeff p.1 (f • v)) (PowerSeriesLeibniz.coeff p.2 x) =
        ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f •
          ∑ q ∈ Finset.antidiagonal p.2,
            B.ract (FormalPowerSeries.coeff q.1 v) (PowerSeriesLeibniz.coeff q.2 x)
      simp only [FormalPowerSeries.coeff_smul, map_sum B.ract, LinearMap.sum_apply,
        map_smul B.ract, LinearMap.smul_apply, Finset.smul_sum]
      exact sum_antidiagonal_assoc n (fun a b c ↦
        PowerSeries.coeff a f •
          B.ract (FormalPowerSeries.coeff b v) (PowerSeriesLeibniz.coeff c x)))
    (fun _ _ _ ↦ by ext n; simp [Finset.sum_add_distrib])
    (fun f v x ↦ by
      ext n
      change ∑ p ∈ Finset.antidiagonal n,
          B.ract (FormalPowerSeries.coeff p.1 v) (PowerSeriesLeibniz.coeff p.2 (f • x)) =
        ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f •
          ∑ q ∈ Finset.antidiagonal p.2,
            B.ract (FormalPowerSeries.coeff q.1 v) (PowerSeriesLeibniz.coeff q.2 x)
      simp only [PowerSeriesLeibniz.coeff_smul, map_sum (B.ract _), map_smul (B.ract _),
        Finset.smul_sum]
      exact sum_antidiagonal_assoc_swap_left n (fun a b c ↦
        PowerSeries.coeff a f •
          B.ract (FormalPowerSeries.coeff b v) (PowerSeriesLeibniz.coeff c x)))
  lact_lact x y v := by
    ext n
    calc
      ∑ p ∈ Finset.antidiagonal n,
          B.lact (PowerSeriesLeibniz.coeff p.1 x)
            (∑ r ∈ Finset.antidiagonal p.2,
              B.lact (PowerSeriesLeibniz.coeff r.1 y) (FormalPowerSeries.coeff r.2 v)) =
        ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
          (B.lact ⁅PowerSeriesLeibniz.coeff p.1 x, PowerSeriesLeibniz.coeff r.1 y⁆
              (FormalPowerSeries.coeff r.2 v) +
            B.lact (PowerSeriesLeibniz.coeff r.1 y)
              (B.lact (PowerSeriesLeibniz.coeff p.1 x) (FormalPowerSeries.coeff r.2 v))) := by
        simp only [map_sum (B.lact _)]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        exact B.lact_lact (PowerSeriesLeibniz.coeff p.1 x) (PowerSeriesLeibniz.coeff r.1 y)
          (FormalPowerSeries.coeff r.2 v)
      _ = (∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
            B.lact ⁅PowerSeriesLeibniz.coeff p.1 x, PowerSeriesLeibniz.coeff r.1 y⁆
              (FormalPowerSeries.coeff r.2 v)) +
          (∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
            B.lact (PowerSeriesLeibniz.coeff r.1 y)
              (B.lact (PowerSeriesLeibniz.coeff p.1 x) (FormalPowerSeries.coeff r.2 v))) := by
        simp only [Finset.sum_add_distrib]
      _ = (∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1,
            B.lact ⁅PowerSeriesLeibniz.coeff q.1 x, PowerSeriesLeibniz.coeff q.2 y⁆
              (FormalPowerSeries.coeff p.2 v)) +
          (∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
            B.lact (PowerSeriesLeibniz.coeff p.1 y)
              (B.lact (PowerSeriesLeibniz.coeff r.1 x) (FormalPowerSeries.coeff r.2 v))) := by
        rw [← sum_antidiagonal_assoc n (fun a b c ↦
              B.lact ⁅PowerSeriesLeibniz.coeff a x, PowerSeriesLeibniz.coeff b y⁆
                (FormalPowerSeries.coeff c v)),
            sum_antidiagonal_assoc_swap_left n (fun a b c ↦
              B.lact (PowerSeriesLeibniz.coeff a y)
                (B.lact (PowerSeriesLeibniz.coeff b x) (FormalPowerSeries.coeff c v)))]
      _ = (∑ p ∈ Finset.antidiagonal n,
            B.lact (PowerSeriesLeibniz.coeff p.1 ⁅x, y⁆) (FormalPowerSeries.coeff p.2 v)) +
          ∑ p ∈ Finset.antidiagonal n,
            B.lact (PowerSeriesLeibniz.coeff p.1 y)
              (∑ r ∈ Finset.antidiagonal p.2,
                B.lact (PowerSeriesLeibniz.coeff r.1 x) (FormalPowerSeries.coeff r.2 v)) := by
        simp only [PowerSeriesLeibniz.coeff_lie, map_sum B.lact, map_sum (B.lact _),
          LinearMap.sum_apply]
  lact_ract x y v := by
    ext n
    calc
      ∑ p ∈ Finset.antidiagonal n,
          B.lact (PowerSeriesLeibniz.coeff p.1 x)
            (∑ r ∈ Finset.antidiagonal p.2,
              B.ract (FormalPowerSeries.coeff r.1 v) (PowerSeriesLeibniz.coeff r.2 y)) =
        ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
          (B.ract (B.lact (PowerSeriesLeibniz.coeff p.1 x) (FormalPowerSeries.coeff r.1 v))
              (PowerSeriesLeibniz.coeff r.2 y) +
            B.ract (FormalPowerSeries.coeff r.1 v)
              ⁅PowerSeriesLeibniz.coeff p.1 x, PowerSeriesLeibniz.coeff r.2 y⁆) := by
        simp only [map_sum (B.lact _)]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        exact B.lact_ract (PowerSeriesLeibniz.coeff p.1 x) (PowerSeriesLeibniz.coeff r.2 y)
          (FormalPowerSeries.coeff r.1 v)
      _ = (∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
            B.ract (B.lact (PowerSeriesLeibniz.coeff p.1 x) (FormalPowerSeries.coeff r.1 v))
              (PowerSeriesLeibniz.coeff r.2 y)) +
          (∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
            B.ract (FormalPowerSeries.coeff r.1 v)
              ⁅PowerSeriesLeibniz.coeff p.1 x, PowerSeriesLeibniz.coeff r.2 y⁆) := by
        simp only [Finset.sum_add_distrib]
      _ = (∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1,
            B.ract (B.lact (PowerSeriesLeibniz.coeff q.1 x) (FormalPowerSeries.coeff q.2 v))
              (PowerSeriesLeibniz.coeff p.2 y)) +
          (∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
            B.ract (FormalPowerSeries.coeff p.1 v)
              ⁅PowerSeriesLeibniz.coeff r.1 x, PowerSeriesLeibniz.coeff r.2 y⁆) := by
        rw [← sum_antidiagonal_assoc n (fun a b c ↦
              B.ract (B.lact (PowerSeriesLeibniz.coeff a x) (FormalPowerSeries.coeff b v))
                (PowerSeriesLeibniz.coeff c y)),
            sum_antidiagonal_assoc_swap_left n (fun a b c ↦
              B.ract (FormalPowerSeries.coeff a v)
                ⁅PowerSeriesLeibniz.coeff b x, PowerSeriesLeibniz.coeff c y⁆)]
      _ = (∑ p ∈ Finset.antidiagonal n,
            B.ract (∑ q ∈ Finset.antidiagonal p.1,
                B.lact (PowerSeriesLeibniz.coeff q.1 x) (FormalPowerSeries.coeff q.2 v))
              (PowerSeriesLeibniz.coeff p.2 y)) +
          ∑ p ∈ Finset.antidiagonal n,
            B.ract (FormalPowerSeries.coeff p.1 v) (PowerSeriesLeibniz.coeff p.2 ⁅x, y⁆) := by
        simp only [PowerSeriesLeibniz.coeff_lie, map_sum B.ract, map_sum (B.ract _),
          LinearMap.sum_apply]
  ract_lie x y v := by
    ext n
    calc
      ∑ p ∈ Finset.antidiagonal n,
          B.ract (FormalPowerSeries.coeff p.1 v)
            (∑ r ∈ Finset.antidiagonal p.2,
              ⁅PowerSeriesLeibniz.coeff r.1 x, PowerSeriesLeibniz.coeff r.2 y⁆) =
        ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
          (B.ract (B.ract (FormalPowerSeries.coeff p.1 v) (PowerSeriesLeibniz.coeff r.1 x))
              (PowerSeriesLeibniz.coeff r.2 y) +
            B.lact (PowerSeriesLeibniz.coeff r.1 x)
              (B.ract (FormalPowerSeries.coeff p.1 v) (PowerSeriesLeibniz.coeff r.2 y))) := by
        simp only [map_sum (B.ract _)]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        exact B.ract_lie (PowerSeriesLeibniz.coeff r.1 x) (PowerSeriesLeibniz.coeff r.2 y)
          (FormalPowerSeries.coeff p.1 v)
      _ = (∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
            B.ract (B.ract (FormalPowerSeries.coeff p.1 v) (PowerSeriesLeibniz.coeff r.1 x))
              (PowerSeriesLeibniz.coeff r.2 y)) +
          (∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
            B.lact (PowerSeriesLeibniz.coeff r.1 x)
              (B.ract (FormalPowerSeries.coeff p.1 v) (PowerSeriesLeibniz.coeff r.2 y))) := by
        simp only [Finset.sum_add_distrib]
      _ = (∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1,
            B.ract (B.ract (FormalPowerSeries.coeff q.1 v) (PowerSeriesLeibniz.coeff q.2 x))
              (PowerSeriesLeibniz.coeff p.2 y)) +
          (∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
            B.lact (PowerSeriesLeibniz.coeff p.1 x)
              (B.ract (FormalPowerSeries.coeff r.1 v) (PowerSeriesLeibniz.coeff r.2 y))) := by
        rw [← sum_antidiagonal_assoc n (fun a b c ↦
              B.ract (B.ract (FormalPowerSeries.coeff a v) (PowerSeriesLeibniz.coeff b x))
                (PowerSeriesLeibniz.coeff c y)),
            sum_antidiagonal_assoc_swap_left n (fun a b c ↦
              B.lact (PowerSeriesLeibniz.coeff a x)
                (B.ract (FormalPowerSeries.coeff b v) (PowerSeriesLeibniz.coeff c y)))]
      _ = (∑ p ∈ Finset.antidiagonal n,
            B.ract (∑ q ∈ Finset.antidiagonal p.1,
                B.ract (FormalPowerSeries.coeff q.1 v) (PowerSeriesLeibniz.coeff q.2 x))
              (PowerSeriesLeibniz.coeff p.2 y)) +
          ∑ p ∈ Finset.antidiagonal n,
            B.lact (PowerSeriesLeibniz.coeff p.1 x)
              (∑ r ∈ Finset.antidiagonal p.2,
                B.ract (FormalPowerSeries.coeff r.1 v) (PowerSeriesLeibniz.coeff r.2 y)) := by
        simp only [map_sum B.ract, map_sum (B.lact _), LinearMap.sum_apply]

/-- `n`-th coefficient of `(powerSeriesBimodule B).lact x v`. -/
@[simp] theorem powerSeriesBimodule_lact_coeff (B : LeibnizBimodule R L V)
    (x : PowerSeriesLeibniz L) (v : FormalPowerSeries V) (n : ℕ) :
    FormalPowerSeries.coeff n ((powerSeriesBimodule B).lact x v) =
      ∑ p ∈ Finset.antidiagonal n,
        B.lact (PowerSeriesLeibniz.coeff p.1 x) (FormalPowerSeries.coeff p.2 v) := rfl

/-- `n`-th coefficient of `(powerSeriesBimodule B).ract v x`. -/
@[simp] theorem powerSeriesBimodule_ract_coeff (B : LeibnizBimodule R L V)
    (v : FormalPowerSeries V) (x : PowerSeriesLeibniz L) (n : ℕ) :
    FormalPowerSeries.coeff n ((powerSeriesBimodule B).ract v x) =
      ∑ p ∈ Finset.antidiagonal n,
        B.ract (FormalPowerSeries.coeff p.1 v) (PowerSeriesLeibniz.coeff p.2 x) := rfl

/-- `PowerSeries R`-bilinear extension of a bilinear map `H : L →ₗ[R] L →ₗ[R] V` to
`PowerSeriesLeibniz L →ₗ[PowerSeries R] PowerSeriesLeibniz L →ₗ[PowerSeries R] FormalPowerSeries V`.
-/
noncomputable def powerSeriesCocycle (H : L →ₗ[R] L →ₗ[R] V) :
    PowerSeriesLeibniz L →ₗ[PowerSeries R] PowerSeriesLeibniz L →ₗ[PowerSeries R]
      FormalPowerSeries V :=
  LinearMap.mk₂ (PowerSeries R)
    (fun x y ↦ FormalPowerSeries.ofSeq fun n ↦
      ∑ p ∈ Finset.antidiagonal n,
        H (PowerSeriesLeibniz.coeff p.1 x) (PowerSeriesLeibniz.coeff p.2 y))
    (fun _ _ _ ↦ by ext n; simp [Finset.sum_add_distrib])
    (fun f x y ↦ by
      ext n
      change ∑ p ∈ Finset.antidiagonal n,
          H (PowerSeriesLeibniz.coeff p.1 (f • x)) (PowerSeriesLeibniz.coeff p.2 y) =
        ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f •
          ∑ q ∈ Finset.antidiagonal p.2,
            H (PowerSeriesLeibniz.coeff q.1 x) (PowerSeriesLeibniz.coeff q.2 y)
      simp only [PowerSeriesLeibniz.coeff_smul, map_sum H, LinearMap.sum_apply,
        map_smul H, LinearMap.smul_apply, Finset.smul_sum]
      exact sum_antidiagonal_assoc n (fun a b c ↦
        PowerSeries.coeff a f • H (PowerSeriesLeibniz.coeff b x) (PowerSeriesLeibniz.coeff c y)))
    (fun _ _ _ ↦ by ext n; simp [Finset.sum_add_distrib])
    (fun f x y ↦ by
      ext n
      change ∑ p ∈ Finset.antidiagonal n,
          H (PowerSeriesLeibniz.coeff p.1 x) (PowerSeriesLeibniz.coeff p.2 (f • y)) =
        ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f •
          ∑ q ∈ Finset.antidiagonal p.2,
            H (PowerSeriesLeibniz.coeff q.1 x) (PowerSeriesLeibniz.coeff q.2 y)
      simp only [PowerSeriesLeibniz.coeff_smul, map_sum (H _), map_smul (H _), Finset.smul_sum]
      exact sum_antidiagonal_assoc_swap_left n (fun a b c ↦
        PowerSeries.coeff a f • H (PowerSeriesLeibniz.coeff b x) (PowerSeriesLeibniz.coeff c y)))

/-- `n`-th coefficient of `powerSeriesCocycle H x y`. -/
@[simp] theorem powerSeriesCocycle_coeff (H : L →ₗ[R] L →ₗ[R] V)
    (x y : PowerSeriesLeibniz L) (n : ℕ) :
    FormalPowerSeries.coeff n (powerSeriesCocycle H x y) =
      ∑ p ∈ Finset.antidiagonal n,
        H (PowerSeriesLeibniz.coeff p.1 x) (PowerSeriesLeibniz.coeff p.2 y) := rfl

/-- If `H` is a `2`-cocycle (`B.d2 H = 0`), then `powerSeriesCocycle H` is a `2`-cocycle of
`PowerSeriesLeibniz L` with coefficients in `powerSeriesBimodule B`. -/
@[simp] theorem d2_powerSeriesCocycle (B : LeibnizBimodule R L V) {H : L →ₗ[R] L →ₗ[R] V}
    (hH : B.d2 H = 0) : (powerSeriesBimodule B).d2 (powerSeriesCocycle H) = 0 := by
  ext x y z n
  simp only [LeibnizBimodule.d2_apply, LinearMap.zero_apply, FormalPowerSeries.coeff_sub,
    FormalPowerSeries.coeff_add, FormalPowerSeries.coeff_zero, powerSeriesBimodule_lact_coeff,
    powerSeriesBimodule_ract_coeff, powerSeriesCocycle_coeff, PowerSeriesLeibniz.coeff_lie,
    map_sum (B.lact _), map_sum B.ract, map_sum H, map_sum (H _), LinearMap.sum_apply]
  have h2 := sum_antidiagonal_assoc_swap_left n (fun a b c ↦
    B.lact (PowerSeriesLeibniz.coeff a y)
      (H (PowerSeriesLeibniz.coeff b x) (PowerSeriesLeibniz.coeff c z)))
  have h3 := sum_antidiagonal_assoc n (fun a b c ↦
    B.ract (H (PowerSeriesLeibniz.coeff a x) (PowerSeriesLeibniz.coeff b y))
      (PowerSeriesLeibniz.coeff c z))
  have h4 := sum_antidiagonal_assoc n (fun a b c ↦
    H ⁅PowerSeriesLeibniz.coeff a x, PowerSeriesLeibniz.coeff b y⁆
      (PowerSeriesLeibniz.coeff c z))
  have h6 := sum_antidiagonal_assoc_swap_left n (fun a b c ↦
    H (PowerSeriesLeibniz.coeff a y)
      ⁅PowerSeriesLeibniz.coeff b x, PowerSeriesLeibniz.coeff c z⁆)
  rw [h3, h4, ← h2, ← h6]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
  have hd := LinearMap.congr_fun
    (LinearMap.congr_fun (LinearMap.congr_fun hH (PowerSeriesLeibniz.coeff p.1 x))
      (PowerSeriesLeibniz.coeff r.1 y)) (PowerSeriesLeibniz.coeff r.2 z)
  simpa only [LeibnizBimodule.d2_apply, LinearMap.zero_apply] using hd

section LinearMapExtension

variable {M : Type v} {N : Type w} {P : Type*} [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- `PowerSeries R`-linear map `M[[t]] →ₗ[PowerSeries R] N[[t]]` extending a formal series of
`R`-linear maps `∑_{i=0}^∞ f_i t^i`. -/
noncomputable def powerSeriesLinearMap (f : ℕ → (M →ₗ[R] N)) :
    FormalPowerSeries M →ₗ[PowerSeries R] FormalPowerSeries N where
  toFun m := FormalPowerSeries.ofSeq fun n ↦
    ∑ p ∈ Finset.antidiagonal n, f p.1 (FormalPowerSeries.coeff p.2 m)
  map_add' m₁ m₂ := by ext n; simp [Finset.sum_add_distrib]
  map_smul' c m := by
    ext n
    change ∑ p ∈ Finset.antidiagonal n, f p.1 (FormalPowerSeries.coeff p.2 (c • m)) =
      ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 c •
        ∑ q ∈ Finset.antidiagonal p.2, f q.1 (FormalPowerSeries.coeff q.2 m)
    simp only [FormalPowerSeries.coeff_smul, map_sum (f _), map_smul (f _), Finset.smul_sum]
    exact sum_antidiagonal_assoc_swap_left n (fun a b k ↦
      PowerSeries.coeff a c • f b (FormalPowerSeries.coeff k m))

/-- `n`-th coefficient of `powerSeriesLinearMap f m`. -/
@[simp] theorem powerSeriesLinearMap_coeff (f : ℕ → (M →ₗ[R] N))
    (m : FormalPowerSeries M) (n : ℕ) :
    FormalPowerSeries.coeff n (powerSeriesLinearMap f m) =
      ∑ p ∈ Finset.antidiagonal n, f p.1 (FormalPowerSeries.coeff p.2 m) := rfl

/-- Constant-`Id` sequence extends to `LinearMap.id` on `FormalPowerSeries M`. -/
theorem powerSeriesLinearMap_id :
    powerSeriesLinearMap (fun n ↦ if n = 0 then (LinearMap.id : M →ₗ[R] M) else 0) =
      (LinearMap.id : FormalPowerSeries M →ₗ[PowerSeries R] FormalPowerSeries M) := by
  ext m n
  simp only [powerSeriesLinearMap_coeff, LinearMap.id_coe, id_eq]
  rw [sum_antidiagonal_zero_left n (fun a b ↦
      (if a = 0 then (LinearMap.id : M →ₗ[R] M) else 0) (FormalPowerSeries.coeff b m))
    (fun a b ha ↦ by simp [ha])]
  simp

/-- Composition of `powerSeriesLinearMap`s is given by the Cauchy product of their coefficient
sequences. -/
theorem powerSeriesLinearMap_comp (g : ℕ → (N →ₗ[R] P)) (f : ℕ → (M →ₗ[R] N)) :
    (powerSeriesLinearMap g).comp (powerSeriesLinearMap f) =
      powerSeriesLinearMap (fun n ↦ ∑ p ∈ Finset.antidiagonal n, (g p.1).comp (f p.2)) := by
  ext m n
  simp only [LinearMap.comp_apply, powerSeriesLinearMap_coeff, map_sum (g _), LinearMap.sum_apply]
  exact (sum_antidiagonal_assoc n (fun a b c ↦ g a (f b (FormalPowerSeries.coeff c m)))).symm

/-- Prefix list `[g_0, ..., g_n]` of Neumann-series inverse coefficients for `f`. -/
noncomputable def powerSeriesInvList (f : ℕ → (M →ₗ[R] M)) : ℕ → List (M →ₗ[R] M)
  | 0 => [LinearMap.id]
  | m + 1 =>
    let prev := powerSeriesInvList f m
    let next : M →ₗ[R] M :=
      -∑ p ∈ (Finset.antidiagonal (m + 1)).filter (fun q : ℕ × ℕ ↦ q.1 ≠ 0),
        (f p.1).comp (prev.getD p.2 0)
    prev ++ [next]

private theorem powerSeriesInvList_length (f : ℕ → (M →ₗ[R] M)) :
    ∀ n : ℕ, (powerSeriesInvList f n).length = n + 1
  | 0 => rfl
  | m + 1 => by simp [powerSeriesInvList, powerSeriesInvList_length f m]

private theorem powerSeriesInvList_getD_succ (f : ℕ → (M →ₗ[R] M)) (m k : ℕ) (hk : k ≤ m) :
    (powerSeriesInvList f (m + 1)).getD k 0 = (powerSeriesInvList f m).getD k 0 := by
  simp only [powerSeriesInvList, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rw [powerSeriesInvList_length]; omega)]

private theorem powerSeriesInvList_getD_of_le (f : ℕ → (M →ₗ[R] M)) {n k : ℕ} (hk : k ≤ n) :
    (powerSeriesInvList f n).getD k 0 = (powerSeriesInvList f k).getD k 0 := by
  induction n with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0; rfl
  | succ m ih =>
    rcases Nat.of_le_succ hk with hkm | rfl
    · rw [powerSeriesInvList_getD_succ f m k hkm, ih hkm]
    · rfl

/-- Recursive Neumann-series inverse coefficients `g_n` for a sequence `f_n` with `f_0 = Id`. -/
noncomputable def powerSeriesInvSeq (f : ℕ → (M →ₗ[R] M)) (n : ℕ) : M →ₗ[R] M :=
  (powerSeriesInvList f n).getD n 0

/-- Degree-`0` coefficient of `powerSeriesInvSeq f` is `LinearMap.id`. -/
@[simp] theorem powerSeriesInvSeq_zero (f : ℕ → (M →ₗ[R] M)) :
    powerSeriesInvSeq f 0 = LinearMap.id := rfl

/-- Positive-degree recurrence for `powerSeriesInvSeq f`. -/
theorem powerSeriesInvSeq_succ (f : ℕ → (M →ₗ[R] M)) (m : ℕ) :
    powerSeriesInvSeq f (m + 1) =
      -∑ p ∈ (Finset.antidiagonal (m + 1)).filter (fun q : ℕ × ℕ ↦ q.1 ≠ 0),
        (f p.1).comp (powerSeriesInvSeq f p.2) := by
  have hlast : powerSeriesInvSeq f (m + 1) =
      -∑ p ∈ (Finset.antidiagonal (m + 1)).filter (fun q : ℕ × ℕ ↦ q.1 ≠ 0),
        (f p.1).comp ((powerSeriesInvList f m).getD p.2 0) := by
    simp only [powerSeriesInvSeq, powerSeriesInvList, List.getD_eq_getElem?_getD]
    have hlen : (powerSeriesInvList f m).length = m + 1 := powerSeriesInvList_length f m
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl
  rw [hlast]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
  have hp2 : p.2 ≤ m := by omega
  rw [powerSeriesInvList_getD_of_le f hp2, powerSeriesInvSeq]

/-- When `f 0 = LinearMap.id`, `powerSeriesInvSeq f` is a right Cauchy inverse to `f`. -/
theorem powerSeriesInvSeq_right_cauchy {f : ℕ → (M →ₗ[R] M)} (hf0 : f 0 = LinearMap.id) :
    ∀ n : ℕ, ∑ p ∈ Finset.antidiagonal n, (f p.1).comp (powerSeriesInvSeq f p.2) =
      if n = 0 then LinearMap.id else 0
  | 0 => by simp [hf0]
  | n + 1 => by
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.antidiagonal (n + 1)) (fun q : ℕ × ℕ ↦ q.1 = 0)]
    have h0 : ∑ p ∈ (Finset.antidiagonal (n + 1)).filter (fun q ↦ q.1 = 0),
        (f p.1).comp (powerSeriesInvSeq f p.2) = powerSeriesInvSeq f (n + 1) := by
      rw [Finset.sum_eq_single (0, n + 1)]
      · simp [hf0]
      · intro p hp hne
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        exact absurd (Prod.ext hp.2 (by omega)) hne
      · intro hnot
        exfalso
        simp only [Finset.mem_filter, Finset.mem_antidiagonal, zero_add, and_self,
          not_true_eq_false] at hnot
    rw [h0, powerSeriesInvSeq_succ]
    abel

/-- Right inverse `powerSeriesLinearMap f ∘ powerSeriesLinearMap (powerSeriesInvSeq f) = Id`
when `f 0 = LinearMap.id`. -/
theorem powerSeriesLinearMap_comp_invSeq {f : ℕ → (M →ₗ[R] M)} (hf0 : f 0 = LinearMap.id) :
    (powerSeriesLinearMap f).comp (powerSeriesLinearMap (powerSeriesInvSeq f)) = LinearMap.id := by
  rw [powerSeriesLinearMap_comp]
  have hfun : (fun n ↦ ∑ p ∈ Finset.antidiagonal n, (f p.1).comp (powerSeriesInvSeq f p.2)) =
      (fun n ↦ if n = 0 then (LinearMap.id : M →ₗ[R] M) else 0) :=
    funext (powerSeriesInvSeq_right_cauchy hf0)
  rw [hfun]; exact powerSeriesLinearMap_id

/-- Left inverse `powerSeriesLinearMap (powerSeriesInvSeq f) ∘ powerSeriesLinearMap f = Id`
when `f 0 = LinearMap.id`. -/
theorem powerSeriesLinearMap_invSeq_comp {f : ℕ → (M →ₗ[R] M)} (hf0 : f 0 = LinearMap.id) :
    (powerSeriesLinearMap (powerSeriesInvSeq f)).comp (powerSeriesLinearMap f) = LinearMap.id := by
  let g := powerSeriesInvSeq f
  have hg0 : g 0 = LinearMap.id := powerSeriesInvSeq_zero f
  let h := powerSeriesInvSeq g
  have hfg : (powerSeriesLinearMap f).comp (powerSeriesLinearMap g) = LinearMap.id :=
    powerSeriesLinearMap_comp_invSeq hf0
  have hgh : (powerSeriesLinearMap g).comp (powerSeriesLinearMap h) = LinearMap.id :=
    powerSeriesLinearMap_comp_invSeq hg0
  calc
    (powerSeriesLinearMap g).comp (powerSeriesLinearMap f) =
        ((powerSeriesLinearMap g).comp (powerSeriesLinearMap f)).comp LinearMap.id := by
      rw [LinearMap.comp_id]
    _ = ((powerSeriesLinearMap g).comp (powerSeriesLinearMap f)).comp
          ((powerSeriesLinearMap g).comp (powerSeriesLinearMap h)) := by
      rw [hgh]
    _ = (powerSeriesLinearMap g).comp
          (((powerSeriesLinearMap f).comp (powerSeriesLinearMap g)).comp
            (powerSeriesLinearMap h)) := by
      simp only [LinearMap.comp_assoc]
    _ = (powerSeriesLinearMap g).comp (powerSeriesLinearMap h) := by
      rw [hfg, LinearMap.id_comp]
    _ = LinearMap.id := hgh

/-- `PowerSeries R`-linear automorphism of `FormalPowerSeries M` induced by a sequence `f` with
`f 0 = LinearMap.id`. -/
noncomputable def powerSeriesLinearEquiv {f : ℕ → (M →ₗ[R] M)} (hf0 : f 0 = LinearMap.id) :
    FormalPowerSeries M ≃ₗ[PowerSeries R] FormalPowerSeries M :=
  LinearEquiv.ofLinearMap (powerSeriesLinearMap f) (powerSeriesLinearMap (powerSeriesInvSeq f))
    (powerSeriesLinearMap_comp_invSeq hf0) (powerSeriesLinearMap_invSeq_comp hf0)

end LinearMapExtension

end PowerSeriesBimoduleAndMaps

end Papers.arxiv_2102_09752

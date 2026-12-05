module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Leonardo Solanilla, Erick S. Barreto, and
Viviana Morales, "A Brief Account of Klein's Icosahedral Extensions", arXiv:2102.01019 (v1),
https://arxiv.org/abs/2102.01019. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2102_01019.IcosahedralHypergeometric
public import Papers.arxiv_2102_01019.IcosahedralInvariants

/-!
# Klein's Icosahedral Algorithm for the Principal Quintic

This module formalizes Section 4 (*Algorithm* and *Example*, `main.tex`, lines 344–433) of
Leonardo Solanilla, Erick S. Barreto, and Viviana Morales, *"A Brief Account of Klein's Icosahedral
Extensions"*, `arXiv:2102.01019v1` (`https://arxiv.org/abs/2102.01019`).

## Main declarations

* `algorithmHeymannS`, `algorithmHeymannP`, `algorithmHeymannQ`, `algorithmIcosahedralJ`,
  `algorithmZero`, `algorithmSolvePrincipalQuintic`: the algebraic steps of Algorithm 1 over an
  arbitrary field $F$.
* `algorithmHypergeomRootY`, `algorithmSolvePrincipalQuinticComplex`: the complex hypergeometric
  specialization of Algorithm 1 using $Y(J) = 1728^{-1/5} s(J)$.
* `algorithmSolvePrincipalQuintic_correct`, `algorithmSolvePrincipalQuinticComplex_correct`:
  soundness and completeness of Algorithm 1, proving that $\mathrm{wrwf}^2 = 3 r f_1(Y)$, the five
  outputs factor `principalQuintic α β γ`, every output is a root, and the five outputs are
  pairwise distinct whenever `principalQuintic α β γ` is separable; in the complex hypergeometric
  specialization this follows directly from the convergence condition $1 < \|J\|$ via
  `icosahedralQ_icosahedralHypergeomY`.
* `exampleAlpha`, `exampleBeta`, `exampleGamma`, `example_principalQuintic_eq`,
  `example_discrCore_eq`, `example_discrCore_ne_zero`, `example_separable`,
  `example_euler_exclusion`, `example_quadratic_eq_iff`, `example_valid_root_properties`,
  `example_one_lt_norm_heymannJ`, `example_exists_valid_root_and_roots`,
  `example_exists_valid_root_complex_hypergeom`: exact verification of the Section 4 example
  $y^5 + 5 i y^2 - 12 y + (1 - i) = 0$, including $1 < \|J\|$ for every root of Heymann's central
  quadratic equation and end-to-end root recovery via `algorithmSolvePrincipalQuinticComplex`.

## Source correspondence

* Section 4, Algorithm 1 (`main.tex`, lines 347–398): `algorithmHeymannS` (line 385),
  `algorithmHeymannP`, `algorithmHeymannQ` (line 386), `algorithmIcosahedralJ` (line 387),
  `algorithmHypergeomRootY` (line 388), `algorithmZero` (line 393),
  `algorithmSolvePrincipalQuintic`, `algorithmSolvePrincipalQuinticComplex`,
  `algorithmSolvePrincipalQuintic_correct`, `algorithmSolvePrincipalQuinticComplex_correct`.
* Section 4, *Example* (`main.tex`, lines 401–433): `exampleAlpha`, `exampleBeta`, `exampleGamma`,
  `example_principalQuintic_eq` (line 404), `example_discrCore_eq`, `example_discrCore_ne_zero`,
  `example_separable`, `example_euler_exclusion`, `example_quadratic_eq_iff` (line 408),
  `example_valid_root_properties`, `example_one_lt_norm_heymannJ`,
  `example_exists_valid_root_and_roots`, `example_exists_valid_root_complex_hypergeom`.

## Formalization notes

* Inheriting the typographical discrepancy from Section 3 (`main.tex`, line 309; documented in
  `IcosahedralInvariants.lean`), the radical branch $\sqrt{3 r f(Y)}$ in Algorithm 1 (`main.tex`,
  line 393) equals $-T_1(Y) / (24 \kappa f_1(Y)^2)$ rather than $+T_1(Y) / (24 \kappa f_1(Y))$.
* In Section 4 *Example* (`main.tex`, lines 406–431), the paper displays 6-significant-digit
  floating-point approximations from Wolfram Mathematica 12.0.0.0; here we establish the exact
  rational-Gaussian identities over $\mathbb{C}$ and the exact root factorization of
  $y^5 + 5 i y^2 - 12 y + (1 - i) = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2102_01019

open Complex Polynomial

/-! ### 1. Algorithm 1: Algebraic Steps and Hypergeometric Specialization -/

section AlgorithmSteps

variable {F : Type*} [Field F]

/-- Linear-relation step of Algorithm 1 (`main.tex`, line 385): solves
$12 \alpha r + 6 \beta s - \gamma = 0$ for $s = \frac{\gamma - 12 \alpha r}{6 \beta}$. -/
def algorithmHeymannS (α β γ r : F) : F := (γ - 12 * α * r) / (6 * β)

theorem algorithmHeymannS_def (α β γ r : F) :
    algorithmHeymannS α β γ r = (γ - 12 * α * r) / (6 * β) := rfl

/-- First auxiliary parameter $p = \frac{1}{2}(\sqrt{r} + s)$ of Algorithm 1 (`main.tex`,
line 386), parameterized by a square root `wr` of $r$. -/
def algorithmHeymannP (s wr : F) : F := (wr + s) / 2

theorem algorithmHeymannP_def (s wr : F) :
    algorithmHeymannP s wr = (wr + s) / 2 := rfl

/-- Second auxiliary parameter $q = \frac{1}{2}(s - \sqrt{r})$ of Algorithm 1 (`main.tex`,
line 386), parameterized by a square root `wr` of $r$. -/
def algorithmHeymannQ (s wr : F) : F := (s - wr) / 2

theorem algorithmHeymannQ_def (s wr : F) :
    algorithmHeymannQ s wr = (s - wr) / 2 := rfl

/-- Icosahedral parameter $J = 4 h_1 h_2$ of Algorithm 1 (`main.tex`, line 387). -/
def algorithmIcosahedralJ (α β γ r s : F) : F := heymannJ α β γ r s

theorem algorithmIcosahedralJ_def (α β γ r s : F) :
    algorithmIcosahedralJ α β γ r s = heymannJ α β γ r s := rfl

/-- Zero-computation formula $y_\nu = -\frac{6 s f_1(Y) + 2 t_\nu(Y, 1) \sqrt{3 r f_1(Y)}}
{t_\nu(Y, 1)^2 - 3 f_1(Y)}$ of Algorithm 1 (`main.tex`, line 393), parameterized by a square root
`wrwf` of $3 r f_1(Y)$. -/
def algorithmZero (s wrwf ε Y : F) (ν : Fin 5) : F :=
  icosahedralRootFormula s wrwf Y ε ν

theorem algorithmZero_def (s wrwf ε Y : F) (ν : Fin 5) :
    algorithmZero s wrwf ε Y ν = icosahedralRootFormula s wrwf Y ε ν := rfl

/-- Complete algebraic output $y_\nu$ ($\nu \in \mathrm{Fin}\, 5$) of Algorithm 1 (`main.tex`,
lines 384–396) for a principal quintic $y^5 + 5 \alpha y^2 + 5 \beta y + \gamma = 0$. -/
def algorithmSolvePrincipalQuintic (α β γ r wrwf ε Y : F) (ν : Fin 5) : F :=
  algorithmZero (algorithmHeymannS α β γ r) wrwf ε Y ν

theorem algorithmSolvePrincipalQuintic_def (α β γ r wrwf ε Y : F) (ν : Fin 5) :
    algorithmSolvePrincipalQuintic α β γ r wrwf ε Y ν =
      algorithmZero (algorithmHeymannS α β γ r) wrwf ε Y ν := rfl

section CharZeroSteps

variable [CharZero F]

/-- Over a characteristic-zero field with $\beta \neq 0$, `algorithmHeymannS α β γ r` solves
Heymann's linear relation $12 \alpha r + 6 \beta s - \gamma = 0$. -/
theorem twelve_mul_alpha_add_six_mul_beta_mul_algorithmHeymannS
    {α β γ r : F} (hβ : β ≠ 0) :
    12 * α * r + 6 * β * algorithmHeymannS α β γ r - γ = 0 := by
  rw [algorithmHeymannS_def]
  have h6β : 6 * β ≠ 0 := mul_ne_zero (by norm_num) hβ
  field_simp [h6β]
  ring

/-- Characterization of `algorithmHeymannS α β γ r` as the unique solution to
$12 \alpha r + 6 \beta s - \gamma = 0$ when $\beta \neq 0$. -/
theorem eq_algorithmHeymannS_iff {α β γ r s : F} (hβ : β ≠ 0) :
    12 * α * r + 6 * β * s - γ = 0 ↔ s = algorithmHeymannS α β γ r := by
  have h6β : 6 * β ≠ 0 := mul_ne_zero (by norm_num) hβ
  rw [algorithmHeymannS_def, eq_div_iff h6β]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Sum identity $p + q = s$ for Algorithm 1 (`main.tex`, line 386). -/
@[simp] theorem algorithmHeymannP_add_algorithmHeymannQ (s wr : F) :
    algorithmHeymannP s wr + algorithmHeymannQ s wr = s := by
  rw [algorithmHeymannP_def, algorithmHeymannQ_def]; ring

/-- Difference identity $p - q = \sqrt{r}$ for Algorithm 1 (`main.tex`, line 386). -/
@[simp] theorem algorithmHeymannP_sub_algorithmHeymannQ (s wr : F) :
    algorithmHeymannP s wr - algorithmHeymannQ s wr = wr := by
  rw [algorithmHeymannP_def, algorithmHeymannQ_def]; ring

/-- Product identity $p q = (s^2 - r) / 4$ whenever $\mathrm{wr}^2 = r$. -/
theorem algorithmHeymannP_mul_algorithmHeymannQ {s wr r : F} (hwr : wr ^ 2 = r) :
    algorithmHeymannP s wr * algorithmHeymannQ s wr = (s ^ 2 - r) / 4 := by
  rw [algorithmHeymannP_def, algorithmHeymannQ_def, ← hwr]; ring

/-- Explicit $(p, q)$-formula $J = 4 \cdot \frac{432 \beta p^3 q^3}{12 (\alpha \gamma - \beta^2) r
- \gamma^2}$ from Algorithm 1 (`main.tex`, line 387) whenever $\mathrm{wr}^2 = r$. -/
theorem algorithmIcosahedralJ_eq_pq {α β γ r s wr : F} (hwr : wr ^ 2 = r) :
    algorithmIcosahedralJ α β γ r s =
      4 * (432 * β * algorithmHeymannP s wr ^ 3 * algorithmHeymannQ s wr ^ 3 /
        (12 * (α * γ - β ^ 2) * r - γ ^ 2)) := by
  rw [algorithmIcosahedralJ_def, heymannJ_def, ← algorithmHeymannP_mul_algorithmHeymannQ hwr]
  congr 2; ring

end CharZeroSteps

end AlgorithmSteps

section ComplexAlgorithm

/-- Complex hypergeometric icosahedral solution $Y(J)$ from Algorithm 1 (`main.tex`, line 388). -/
noncomputable def algorithmHypergeomRootY (J : ℂ) : ℂ := icosahedralHypergeomY J

theorem algorithmHypergeomRootY_def (J : ℂ) :
    algorithmHypergeomRootY J = icosahedralHypergeomY J := rfl

/-- Complex specialization of Algorithm 1 (`main.tex`, lines 384–396) evaluating $Y(J)$ via
`algorithmHypergeomRootY`. -/
noncomputable def algorithmSolvePrincipalQuinticComplex
    (α β γ r wrwf ε : ℂ) (ν : Fin 5) : ℂ :=
  algorithmSolvePrincipalQuintic α β γ r wrwf ε
    (algorithmHypergeomRootY (algorithmIcosahedralJ α β γ r (algorithmHeymannS α β γ r))) ν

theorem algorithmSolvePrincipalQuinticComplex_def (α β γ r wrwf ε : ℂ) (ν : Fin 5) :
    algorithmSolvePrincipalQuinticComplex α β γ r wrwf ε ν =
      algorithmSolvePrincipalQuintic α β γ r wrwf ε
        (algorithmHypergeomRootY (algorithmIcosahedralJ α β γ r (algorithmHeymannS α β γ r))) ν :=
  rfl

end ComplexAlgorithm

/-! ### 2. Soundness and Completeness of Algorithm 1 -/

section AlgorithmCorrectness

universe u

/-- Soundness and completeness of Algorithm 1 (`main.tex`, lines 384–396): over any
characteristic-zero field $F$ containing a primitive fifth root of unity $\varepsilon$, given any
root $r \in F$ of Heymann's central quadratic equation with $\beta \neq 0$, $r \neq 0$,
$D = 12 (\alpha \gamma - \beta^2) r - \gamma^2 \neq 0$, $s = \mathrm{algorithmHeymannS}\,\alpha\,
\beta\,\gamma\,r$ satisfying $s^2 \neq r$ and $J = \mathrm{heymannJ}\,\alpha\,\beta\,\gamma\,r\,s
\neq 1$, and any solution $Y \in F$ to $q(Y) = J$:
1. $\mathrm{wrwf} := -T_1(Y) / (24 \kappa f_1(Y)^2)$ satisfies $\mathrm{wrwf}^2 = 3 r f_1(Y)$;
2. the five outputs $y_\nu$ ($\nu \in \mathrm{Fin}\,5$) factor `principalQuintic α β γ`;
3. every $y_\nu$ is a root of `principalQuintic α β γ`;
4. if `principalQuintic α β γ` is separable, the five outputs $\nu \mapsto y_\nu$ are pairwise
   distinct. -/
theorem algorithmSolvePrincipalQuintic_correct {F : Type u} [Field F] [CharZero F]
    {ε α β γ r Y : F}
    (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (hqua : (α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
      (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
      (α * γ - 8 * β ^ 2) ^ 2 = 0)
    (hβ : β ≠ 0) (hr : r ≠ 0) (hD : 12 * (α * γ - β ^ 2) * r - γ ^ 2 ≠ 0)
    (hsr : algorithmHeymannS α β γ r ^ 2 ≠ r)
    (hJ1 : heymannJ α β γ r (algorithmHeymannS α β γ r) ≠ 1)
    (hY : icosahedralQ Y = heymannJ α β γ r (algorithmHeymannS α β γ r)) :
    let s := algorithmHeymannS α β γ r
    let wrwf := -icosahedralT₁ Y / (24 * heymannKappa α β r s * icosahedralF₁ Y ^ 2)
    wrwf ^ 2 = 3 * r * icosahedralF₁ Y ∧
      (∏ ν : Fin 5, (X - C (algorithmSolvePrincipalQuintic α β γ r wrwf ε Y ν)) =
        principalQuintic α β γ) ∧
      (∀ ν : Fin 5,
        (principalQuintic α β γ).eval (algorithmSolvePrincipalQuintic α β γ r wrwf ε Y ν) = 0) ∧
      ((principalQuintic α β γ).Separable →
        Function.Injective (fun ν : Fin 5 ↦
          algorithmSolvePrincipalQuintic α β γ r wrwf ε Y ν)) := by
  dsimp only
  obtain ⟨_, _, hwrwf_sq, hprod⟩ :=
    prod_X_sub_C_icosahedralRootFormula hε hqua hβ hr hD hsr hJ1 hY
  have hprod_alg :
      ∏ ν : Fin 5, (X - C (algorithmSolvePrincipalQuintic α β γ r
        (-icosahedralT₁ Y /
          (24 * heymannKappa α β r (algorithmHeymannS α β γ r) * icosahedralF₁ Y ^ 2)) ε Y ν)) =
      principalQuintic α β γ := hprod
  refine ⟨hwrwf_sq, hprod_alg, fun ν ↦ ?_, fun hsep ↦ ?_⟩
  · set y := fun μ : Fin 5 ↦ algorithmSolvePrincipalQuintic α β γ r
      (-icosahedralT₁ Y /
        (24 * heymannKappa α β r (algorithmHeymannS α β γ r) * icosahedralF₁ Y ^ 2)) ε Y μ
    have hev := congr_arg (eval (y ν)) hprod_alg
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ ν) (by dsimp only [y]; simp)] at hev
    exact hev.symm
  · exact Polynomial.separable_prod_X_sub_C_iff.mp (hprod_alg ▸ hsep)

/-- Complex hypergeometric specialization of `algorithmSolvePrincipalQuintic_correct`: whenever
$1 < \|J\|$, the hypergeometric series `algorithmHypergeomRootY J` satisfies $q(Y) = J$ via
`icosahedralQ_icosahedralHypergeomY`, and `algorithmSolvePrincipalQuinticComplex` produces all five
roots of `principalQuintic α β γ`. -/
theorem algorithmSolvePrincipalQuinticComplex_correct {ε α β γ r : ℂ}
    (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (hqua : (α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
      (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
      (α * γ - 8 * β ^ 2) ^ 2 = 0)
    (hβ : β ≠ 0) (hr : r ≠ 0) (hD : 12 * (α * γ - β ^ 2) * r - γ ^ 2 ≠ 0)
    (hsr : algorithmHeymannS α β γ r ^ 2 ≠ r)
    (hJgt : 1 < ‖algorithmIcosahedralJ α β γ r (algorithmHeymannS α β γ r)‖) :
    let s := algorithmHeymannS α β γ r
    let Y := algorithmHypergeomRootY (algorithmIcosahedralJ α β γ r s)
    let wrwf := -icosahedralT₁ Y / (24 * heymannKappa α β r s * icosahedralF₁ Y ^ 2)
    icosahedralQ Y = algorithmIcosahedralJ α β γ r s ∧
      wrwf ^ 2 = 3 * r * icosahedralF₁ Y ∧
      (∏ ν : Fin 5, (X - C (algorithmSolvePrincipalQuinticComplex α β γ r wrwf ε ν)) =
        principalQuintic α β γ) ∧
      (∀ ν : Fin 5,
        (principalQuintic α β γ).eval (algorithmSolvePrincipalQuinticComplex α β γ r wrwf ε ν) =
          0) ∧
      ((principalQuintic α β γ).Separable →
        Function.Injective (fun ν : Fin 5 ↦
          algorithmSolvePrincipalQuinticComplex α β γ r wrwf ε ν)) := by
  have hJ1 : heymannJ α β γ r (algorithmHeymannS α β γ r) ≠ 1 := by
    intro h1
    rw [algorithmIcosahedralJ_def, h1, norm_one] at hJgt
    exact lt_irrefl 1 hJgt
  have hY : icosahedralQ (algorithmHypergeomRootY
      (algorithmIcosahedralJ α β γ r (algorithmHeymannS α β γ r))) =
      algorithmIcosahedralJ α β γ r (algorithmHeymannS α β γ r) :=
    icosahedralQ_icosahedralHypergeomY hJgt
  exact ⟨hY, algorithmSolvePrincipalQuintic_correct hε hqua hβ hr hD hsr hJ1 hY⟩

end AlgorithmCorrectness

/-! ### 3. Section 4 Example: $y^5 + 5 i y^2 - 12 y + (1 - i) = 0$ -/

section Section4Example

/-- First coefficient $\alpha = i$ of the Section 4 example (`main.tex`, line 406). -/
noncomputable def exampleAlpha : ℂ := Complex.I

theorem exampleAlpha_def : exampleAlpha = Complex.I := rfl

/-- Second coefficient $\beta = -12 / 5$ of the Section 4 example (`main.tex`, line 406). -/
noncomputable def exampleBeta : ℂ := -12 / 5

theorem exampleBeta_def : exampleBeta = -12 / 5 := rfl

/-- Third coefficient $\gamma = 1 - i$ of the Section 4 example (`main.tex`, line 406). -/
noncomputable def exampleGamma : ℂ := 1 - Complex.I

theorem exampleGamma_def : exampleGamma = 1 - Complex.I := rfl

/-- Exact polynomial match (`main.tex`, line 404):
`principalQuintic exampleAlpha exampleBeta exampleGamma` equals
$X^5 + 5 i X^2 - 12 X + (1 - i)$. -/
theorem example_principalQuintic_eq :
    principalQuintic exampleAlpha exampleBeta exampleGamma =
      X ^ 5 + C (5 * Complex.I) * X ^ 2 - C 12 * X + C (1 - Complex.I) := by
  rw [principalQuintic_def, exampleAlpha_def, exampleBeta_def, exampleGamma_def]
  have h5β : (5 * (-12 / 5 : ℂ)) = -12 := by norm_num
  rw [h5β, C_neg]; ring

/-- Exact unscaled discriminant core of the Section 4 example:
$\Delta_0(i, -12/5, 1 - i) = -\frac{51981992}{3125} + \frac{102492}{25} i$. -/
theorem example_discrCore_eq :
    principalQuinticDiscrCore exampleAlpha exampleBeta exampleGamma =
      -51981992 / 3125 + (102492 / 25) * Complex.I := by
  rw [principalQuinticDiscrCore_def, exampleAlpha_def, exampleBeta_def, exampleGamma_def]
  ring_nf; apply Complex.ext <;> (simp; norm_num)

/-- Nonvanishing of the discriminant core of the Section 4 example. -/
theorem example_discrCore_ne_zero :
    principalQuinticDiscrCore exampleAlpha exampleBeta exampleGamma ≠ 0 := by
  rw [example_discrCore_eq]; intro h0
  have hre := congr_arg Complex.re h0; simp at hre

/-- Separability of $y^5 + 5 i y^2 - 12 y + (1 - i)$ over $\mathbb{C}$. -/
theorem example_separable :
    (principalQuintic exampleAlpha exampleBeta exampleGamma).Separable :=
  (separable_principalQuintic_iff _ _ _).mpr example_discrCore_ne_zero

/-- Non-Eulerian leading quadratic coefficient (`main.tex`, line 408):
$\alpha^4 + \alpha \beta \gamma - \beta^3 = \frac{1553}{125} - \frac{12}{5} i \neq 0$. -/
theorem example_euler_exclusion :
    exampleAlpha ^ 4 + exampleAlpha * exampleBeta * exampleGamma - exampleBeta ^ 3 =
      1553 / 125 - (12 / 5) * Complex.I ∧
    exampleAlpha ^ 4 + exampleAlpha * exampleBeta * exampleGamma - exampleBeta ^ 3 ≠ 0 := by
  have heq :
      exampleAlpha ^ 4 + exampleAlpha * exampleBeta * exampleGamma - exampleBeta ^ 3 =
        1553 / 125 - (12 / 5) * Complex.I := by
    rw [exampleAlpha_def, exampleBeta_def, exampleGamma_def]
    ring_nf; apply Complex.ext
    · simp; norm_num
    · simp
  refine ⟨heq, fun h0 ↦ ?_⟩
  rw [heq] at h0
  have hre := congr_arg Complex.re h0; simp at hre

/-- Exact expansion of Heymann's central quadratic equation (`main.tex`, line 408) for the
Section 4 example:
$\left(\frac{1553}{125} - \frac{12}{5} i\right)(12 r)^2 -
\left(-\frac{1634}{25} + \frac{14}{5} i\right)(12 r) +
\left(-\frac{1127}{25} + i\right)^2 = 0$. -/
theorem example_quadratic_eq_iff (r : ℂ) :
    ((exampleAlpha ^ 4 + exampleAlpha * exampleBeta * exampleGamma - exampleBeta ^ 3) *
        (12 * r) ^ 2 -
      (2 * exampleAlpha ^ 3 * exampleGamma + 11 * exampleAlpha ^ 2 * exampleBeta ^ 2 +
        exampleBeta * exampleGamma ^ 2) * (12 * r) +
      (exampleAlpha * exampleGamma - 8 * exampleBeta ^ 2) ^ 2 = 0) ↔
    ((1553 / 125 - (12 / 5) * Complex.I) * (12 * r) ^ 2 -
      (-1634 / 25 + (14 / 5) * Complex.I) * (12 * r) +
      (-1127 / 25 + Complex.I) ^ 2 = 0) := by
  have hA := example_euler_exclusion.1
  have hB :
      2 * exampleAlpha ^ 3 * exampleGamma + 11 * exampleAlpha ^ 2 * exampleBeta ^ 2 +
        exampleBeta * exampleGamma ^ 2 = -1634 / 25 + (14 / 5) * Complex.I := by
    rw [exampleAlpha_def, exampleBeta_def, exampleGamma_def]
    ring_nf; apply Complex.ext <;> (simp; norm_num)
  have hC :
      exampleAlpha * exampleGamma - 8 * exampleBeta ^ 2 = -1127 / 25 + Complex.I := by
    rw [exampleAlpha_def, exampleBeta_def, exampleGamma_def]
    ring_nf; apply Complex.ext
    · simp; norm_num
    · simp
  rw [hA, hB, hC]

private lemma complex_exp_two_pi_I_div_five_cyclotomic :
    let ε := Complex.exp (2 * Real.pi * Complex.I / 5)
    ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0 := by
  dsimp only
  set ε := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hε5 : ε ^ 5 = 1 := by
    dsimp only [ε]; rw [← Complex.exp_nat_mul]
    have harg : (5 : ℕ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hε_ne : ε ≠ 1 := by
    intro h1
    have him := congr_arg Complex.im h1
    dsimp only [ε] at him
    have harg : 2 * Real.pi * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).ne' him
  apply mul_left_cancel₀ (sub_ne_zero.mpr hε_ne)
  calc (ε - 1) * (ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1) = ε ^ 5 - 1 := by ring
    _ = 0 := by rw [hε5, sub_self]
    _ = (ε - 1) * 0 := by rw [mul_zero]

/-- Non-degeneracy and convergence bound for every root $r \in \mathbb{C}$ of Heymann's central
quadratic equation (`main.tex`, line 408) of the Section 4 example: $r \neq 0$, $D \neq 0$,
$s^2 \neq r$, $J \neq 0$, and $1 < \|J\|$. -/
theorem example_valid_root_properties {r : ℂ}
    (hqua :
      (exampleAlpha ^ 4 + exampleAlpha * exampleBeta * exampleGamma - exampleBeta ^ 3) *
          (12 * r) ^ 2 -
        (2 * exampleAlpha ^ 3 * exampleGamma + 11 * exampleAlpha ^ 2 * exampleBeta ^ 2 +
          exampleBeta * exampleGamma ^ 2) * (12 * r) +
        (exampleAlpha * exampleGamma - 8 * exampleBeta ^ 2) ^ 2 = 0) :
    let s := algorithmHeymannS exampleAlpha exampleBeta exampleGamma r
    r ≠ 0 ∧
      12 * (exampleAlpha * exampleGamma - exampleBeta ^ 2) * r - exampleGamma ^ 2 ≠ 0 ∧
      s ^ 2 ≠ r ∧
      heymannJ exampleAlpha exampleBeta exampleGamma r s ≠ 0 ∧
      1 < ‖heymannJ exampleAlpha exampleBeta exampleGamma r s‖ := by
  dsimp only
  have hβ : exampleBeta ≠ 0 := by rw [exampleBeta_def]; norm_num
  have hqua' := (example_quadratic_eq_iff r).mp hqua
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp only [mul_zero, zero_pow (by positivity : 2 ≠ 0), sub_zero, zero_add] at hqua'
    have him := congr_arg Complex.im hqua'; ring_nf at him; simp at him
  have hD0 :
      12 * (exampleAlpha * exampleGamma - exampleBeta ^ 2) * r - exampleGamma ^ 2 ≠ 0 := by
    intro hD
    have hr_val : 12 * r = (-625 + 2975 * Complex.I) / 7393 := by
      rw [exampleAlpha_def, exampleBeta_def, exampleGamma_def] at hD
      have hden : (-119 / 25 : ℂ) + Complex.I ≠ 0 := by
        intro h0; have hre := congr_arg Complex.re h0; simp at hre
      have hD' : ((-119 / 25 : ℂ) + Complex.I) * (12 * r) = -2 * Complex.I := by
        linear_combination hD + (12 * r + 1) * Complex.I_sq
      rw [eq_div_iff (by norm_num : (7393 : ℂ) ≠ 0)]
      have hmul : ((-119 / 25 : ℂ) + Complex.I) * (12 * r * 7393) =
          ((-119 / 25 : ℂ) + Complex.I) * (-625 + 2975 * Complex.I) := by
        calc ((-119 / 25 : ℂ) + Complex.I) * (12 * r * 7393)
            = (((-119 / 25 : ℂ) + Complex.I) * (12 * r)) * 7393 := by ring
          _ = (-2 * Complex.I) * 7393 := by rw [hD']
          _ = ((-119 / 25 : ℂ) + Complex.I) * (-625 + 2975 * Complex.I) := by
                linear_combination -2975 * Complex.I_sq
      exact mul_left_cancel₀ hden hmul
    rw [hr_val] at hqua'
    have hre := congr_arg Complex.re hqua'; ring_nf at hre; simp at hre; norm_num at hre
  have hsr0 : algorithmHeymannS exampleAlpha exampleBeta exampleGamma r ^ 2 ≠ r := by
    intro hsr
    set s := algorithmHeymannS exampleAlpha exampleBeta exampleGamma r
    have hlin : 12 * exampleAlpha * r + 6 * exampleBeta * s - exampleGamma = 0 :=
      twelve_mul_alpha_add_six_mul_beta_mul_algorithmHeymannS hβ
    rw [← hsr, exampleAlpha_def, exampleBeta_def, exampleGamma_def] at hlin
    have hs2 : s ^ 2 = (-6 / 5 : ℂ) * Complex.I * s + (-1 - Complex.I) / 12 := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (12 : ℂ) ≠ 0) Complex.I_ne_zero)
      calc 12 * Complex.I * s ^ 2
          = (12 * Complex.I * s ^ 2 + 6 * (-12 / 5) * s - (1 - Complex.I)) +
              (72 / 5 : ℂ) * s + (1 - Complex.I) := by ring
        _ = (72 / 5 : ℂ) * s + (1 - Complex.I) := by rw [hlin]; ring
        _ = 12 * Complex.I * ((-6 / 5 : ℂ) * Complex.I * s + (-1 - Complex.I) / 12) := by
              linear_combination ((72 / 5 : ℂ) * s + 1) * Complex.I_sq
    have hs4 : s ^ 4 = ((-1 / 5 : ℂ) + (241 / 125 : ℂ) * Complex.I) * s +
        ((3 / 25 : ℂ) + (241 / 1800 : ℂ) * Complex.I) := by
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = ((-6 / 5 : ℂ) * Complex.I * s + (-1 - Complex.I) / 12) ^ 2 := by rw [hs2]
        _ = (36 / 25 : ℂ) * Complex.I ^ 2 * s ^ 2 +
              (1 / 5 : ℂ) * (Complex.I + Complex.I ^ 2) * s +
              (1 + 2 * Complex.I + Complex.I ^ 2) / 144 := by ring
        _ = -(36 / 25 : ℂ) * ((-6 / 5 : ℂ) * Complex.I * s + (-1 - Complex.I) / 12) +
              (1 / 5 : ℂ) * (Complex.I - 1) * s + (2 * Complex.I) / 144 := by
              rw [Complex.I_sq, hs2]; ring
        _ = ((-1 / 5 : ℂ) + (241 / 125 : ℂ) * Complex.I) * s +
              ((3 / 25 : ℂ) + (241 / 1800 : ℂ) * Complex.I) := by ring
    rw [← hsr] at hqua'; ring_nf at hqua'; rw [hs4, hs2] at hqua'; ring_nf at hqua'
    set c₁ : ℂ := 167616 / 625 + (40269312 / 15625) * Complex.I
    set c₀ : ℂ := 6950016 / 3125 + (141696 / 3125) * Complex.I
    have hc1s : c₁ * s = -c₀ := by
      dsimp only [c₁, c₀]
      linear_combination hqua' + ((391248 / 625 : ℂ) * s + 5309 / 125) * Complex.I_sq
    have hpoly_s : c₀ ^ 2 - (6 / 5 : ℂ) * Complex.I * c₀ * c₁ -
        ((-1 - Complex.I) / 12) * c₁ ^ 2 = 0 := by
      calc c₀ ^ 2 - (6 / 5 : ℂ) * Complex.I * c₀ * c₁ - ((-1 - Complex.I) / 12) * c₁ ^ 2
          = (-c₀) ^ 2 - (-6 / 5 : ℂ) * Complex.I * (-c₀) * c₁ -
              ((-1 - Complex.I) / 12) * c₁ ^ 2 := by ring
        _ = (c₁ * s) ^ 2 - (-6 / 5 : ℂ) * Complex.I * (c₁ * s) * c₁ -
              ((-1 - Complex.I) / 12) * c₁ ^ 2 := by rw [hc1s]
        _ = c₁ ^ 2 * (s ^ 2 - ((-6 / 5 : ℂ) * Complex.I * s + (-1 - Complex.I) / 12)) := by ring
        _ = 0 := by rw [hs2, sub_self, mul_zero]
    dsimp only [c₁, c₀] at hpoly_s; ring_nf at hpoly_s
    have hre := congr_arg Complex.re hpoly_s; simp at hre; norm_num at hre
  have hJ0 : heymannJ exampleAlpha exampleBeta exampleGamma r
      (algorithmHeymannS exampleAlpha exampleBeta exampleGamma r) ≠ 0 := by
    rw [heymannJ_eq]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) hβ) (pow_ne_zero 3 (sub_ne_zero.mpr hsr0))) hD0
  have hJgt : 1 < ‖heymannJ exampleAlpha exampleBeta exampleGamma r
      (algorithmHeymannS exampleAlpha exampleBeta exampleGamma r)‖ := by
    set u : ℂ := 12 * r
    set s := algorithmHeymannS exampleAlpha exampleBeta exampleGamma r
    set J := heymannJ exampleAlpha exampleBeta exampleGamma r s
    set A₀ : ℂ := 1553 - 300 * Complex.I
    set B₀ : ℂ := -8170 + 350 * Complex.I
    set C₁ : ℂ := 1269504 - 56350 * Complex.I
    have hqua₁ : 5 * A₀ * u ^ 2 - 5 * B₀ * u + C₁ = 0 := by
      have hC : (625 : ℂ) * (-1127 / 25 + Complex.I) ^ 2 = C₁ := by
        dsimp only [C₁]; apply Complex.ext <;> (simp [sq]; norm_num)
      dsimp only [A₀, B₀, u]
      linear_combination 625 * hqua' - hC
    have hs_eq : (-72 / 5 : ℂ) * s = 1 - Complex.I - Complex.I * u := by
      have hlin : 12 * exampleAlpha * r + 6 * exampleBeta * s - exampleGamma = 0 :=
        twelve_mul_alpha_add_six_mul_beta_mul_algorithmHeymannS hβ
      rw [exampleAlpha_def, exampleBeta_def, exampleGamma_def] at hlin
      dsimp only [u]
      linear_combination hlin
    have hsr_poly :
        5184 * (s ^ 2 - r) = -25 * u ^ 2 - (482 + 50 * Complex.I) * u - 50 * Complex.I := by
      have hsq : ((-72 / 5 : ℂ) * s) ^ 2 = (1 - Complex.I - Complex.I * u) ^ 2 :=
        congr_arg (· ^ 2) hs_eq
      dsimp only [u] at hsq ⊢
      linear_combination 25 * hsq + 25 * (12 * r + 1) ^ 2 * Complex.I_sq
    set a₁ : ℂ := -23304 + 2425 * Complex.I
    set a₀ : ℂ := 263855 - 14975 * Complex.I
    have hstep1 : 216 * A₀ * (s ^ 2 - r) = a₁ * u + a₀ := by
      have ha₁ : -25 * B₀ - (482 + 50 * Complex.I) * A₀ = 24 * a₁ := by
        dsimp only [A₀, B₀, a₁]; apply Complex.ext <;> (simp; norm_num)
      have ha₀ : 5 * C₁ - 50 * Complex.I * A₀ = 24 * a₀ := by
        dsimp only [A₀, C₁, a₀]; apply Complex.ext <;> (simp; norm_num)
      apply mul_left_cancel₀ (by norm_num : (24 : ℂ) ≠ 0)
      linear_combination A₀ * hsr_poly - 5 * hqua₁ + u * ha₁ + ha₀
    set b₁ : ℂ := -4737844765050 + 1635470470625 * Complex.I
    set b₀ : ℂ := -6191798234861 + 345854773925 * Complex.I
    have hstep2 : 5 * A₀ * (a₁ * u + a₀) ^ 2 = 24 * (b₁ * u + b₀) := by
      have hb₁ : 5 * B₀ * a₁ ^ 2 + 10 * A₀ * a₁ * a₀ = 24 * b₁ := by
        dsimp only [A₀, B₀, a₁, a₀, b₁]; apply Complex.ext <;> (simp [sq]; norm_num)
      have hb₀ : 5 * A₀ * a₀ ^ 2 - C₁ * a₁ ^ 2 = 24 * b₀ := by
        dsimp only [A₀, C₁, a₁, a₀, b₀]; apply Complex.ext <;> (simp [sq]; norm_num)
      linear_combination a₁ ^ 2 * hqua₁ + u * hb₁ + hb₀
    set p₁ : ℂ := -398177224425470381553 + 251943993731777221925 * Complex.I
    set p₀ : ℂ := -4823556399284364644750 + 2427995761482707906300 * Complex.I
    have hstep3 : 5 * A₀ * (a₁ * u + a₀) * (b₁ * u + b₀) = 30 * (p₁ * u + p₀) := by
      have hp₁ : 5 * B₀ * a₁ * b₁ + 5 * A₀ * (a₁ * b₀ + a₀ * b₁) = 30 * p₁ := by
        dsimp only [A₀, B₀, a₁, a₀, b₁, b₀, p₁]; apply Complex.ext <;> (simp; norm_num)
      have hp₀ : 5 * A₀ * a₀ * b₀ - C₁ * a₁ * b₁ = 30 * p₀ := by
        dsimp only [A₀, C₁, a₁, a₀, b₁, b₀, p₀]; apply Complex.ext <;> (simp; norm_num)
      linear_combination a₁ * b₁ * hqua₁ + u * hp₁ + hp₀
    have hcube : 216 * A₀ ^ 5 * (1620 * (s ^ 2 - r) ^ 3) = p₁ * u + p₀ := by
      apply mul_left_cancel₀ (by norm_num : (720 : ℂ) ≠ 0)
      calc 720 * (216 * A₀ ^ 5 * (1620 * (s ^ 2 - r) ^ 3))
          = (5 * A₀) * (216 * A₀ * (s ^ 2 - r)) *
              (5 * A₀ * (216 * A₀ * (s ^ 2 - r)) ^ 2) := by ring
        _ = (5 * A₀) * (a₁ * u + a₀) * (5 * A₀ * (a₁ * u + a₀) ^ 2) := by rw [hstep1]
        _ = 24 * (5 * A₀ * (a₁ * u + a₀) * (b₁ * u + b₀)) := by rw [hstep2]; ring
        _ = 720 * (p₁ * u + p₀) := by rw [hstep3]; ring
    have hD_eq :
        25 * (12 * (exampleAlpha * exampleGamma - exampleBeta ^ 2) * r - exampleGamma ^ 2) =
          (-119 + 25 * Complex.I) * u + 50 * Complex.I := by
      rw [exampleAlpha_def, exampleBeta_def, exampleGamma_def]
      dsimp only [u]
      linear_combination -(25 * (12 * r) + 25) * Complex.I_sq
    have hJD :
        J * (25 * (12 * (exampleAlpha * exampleGamma - exampleBeta ^ 2) * r - exampleGamma ^ 2)) =
          -1620 * (s ^ 2 - r) ^ 3 := by
      dsimp only [J]
      rw [heymannJ_eq]
      calc (27 * exampleBeta * (s ^ 2 - r) ^ 3 /
              (12 * (exampleAlpha * exampleGamma - exampleBeta ^ 2) * r - exampleGamma ^ 2)) *
            (25 * (12 * (exampleAlpha * exampleGamma - exampleBeta ^ 2) * r - exampleGamma ^ 2))
          = 25 * (27 * exampleBeta * (s ^ 2 - r) ^ 3 /
              (12 * (exampleAlpha * exampleGamma - exampleBeta ^ 2) * r - exampleGamma ^ 2) *
              (12 * (exampleAlpha * exampleGamma - exampleBeta ^ 2) * r - exampleGamma ^ 2)) := by
            ring
        _ = 25 * (27 * exampleBeta * (s ^ 2 - r) ^ 3) := by rw [div_mul_cancel₀ _ hD0]
        _ = -1620 * (s ^ 2 - r) ^ 3 := by rw [exampleBeta_def]; ring
    set P_fac : ℂ := 1236694314240646488 - 1744518718523844000 * Complex.I
    have hP_fac : 216 * A₀ ^ 5 = P_fac := by
      dsimp only [A₀, P_fac]; apply Complex.ext <;> (simp [pow_succ]; norm_num)
    set x₁ : ℂ := -87225935926192200000 - 61834715712032324400 * Complex.I
    set x₀ : ℂ := -p₀
    set y₁ : ℂ := -103553655431540832072 + 238515085360353598200 * Complex.I
    set y₀ : ℂ := p₁
    have hx₁ : -P_fac * (50 * Complex.I) = x₁ := by
      dsimp only [P_fac, x₁]; apply Complex.ext <;> (simp; norm_num)
    have hy₁ : P_fac * (-119 + 25 * Complex.I) = y₁ := by
      dsimp only [P_fac, y₁]; apply Complex.ext <;> (simp; norm_num)
    have hYu : (y₁ * J + y₀) * u = x₁ * J + x₀ := by
      have hmul : P_fac * (J * ((-119 + 25 * Complex.I) * u + 50 * Complex.I)) =
          -(p₁ * u + p₀) := by
        rw [← hD_eq, hJD, ← hP_fac]
        linear_combination -hcube
      dsimp only [x₀, y₀]
      linear_combination hmul - J * u * hy₁ + J * hx₁
    have hquad_raw : 5 * A₀ * (x₁ * J + x₀) ^ 2 - 5 * B₀ * (x₁ * J + x₀) * (y₁ * J + y₀) +
        C₁ * (y₁ * J + y₀) ^ 2 = 0 := by
      rw [← hYu]
      linear_combination (y₁ * J + y₀) ^ 2 * hqua₁
    set c₂ : ℂ := 267125971875979641408 - 376816043201150304000 * Complex.I
    set c₁ : ℂ := 1259517210127427111184 - 561695978060169048000 * Complex.I
    set c₀ : ℂ := 2148662054273464869283 + 502495538440539852000 * Complex.I
    set K : ℂ := 31516380326666796231328992 - 182631927450127203660319200 * Complex.I
    have hk2 : 5 * A₀ * x₁ ^ 2 - 5 * B₀ * x₁ * y₁ + C₁ * y₁ ^ 2 = K * c₂ := by
      dsimp only [A₀, B₀, C₁, x₁, y₁, K, c₂]; apply Complex.ext <;> (simp [sq]; norm_num)
    have hk1 : 10 * A₀ * x₁ * x₀ - 5 * B₀ * (x₁ * y₀ + x₀ * y₁) + 2 * C₁ * y₁ * y₀ = K * c₁ := by
      dsimp only [A₀, B₀, C₁, x₁, x₀, y₁, y₀, p₁, p₀, K, c₁]
      apply Complex.ext <;> (simp; norm_num)
    have hk0 : 5 * A₀ * x₀ ^ 2 - 5 * B₀ * x₀ * y₀ + C₁ * y₀ ^ 2 = K * c₀ := by
      dsimp only [A₀, B₀, C₁, x₀, y₀, p₁, p₀, K, c₀]
      apply Complex.ext <;> (simp [sq]; norm_num)
    have hK_ne : K ≠ 0 := by
      intro h0; have hre := congr_arg Complex.re h0; dsimp only [K] at hre; simp at hre
    have hJquad : c₂ * J ^ 2 + c₁ * J + c₀ = 0 := by
      apply mul_left_cancel₀ hK_ne
      rw [mul_zero]
      linear_combination hquad_raw - J ^ 2 * hk2 - J * hk1 - hk0
    have hc2_lt : ‖c₂‖ < 5 * (10 : ℝ) ^ 20 := by
      rw [Complex.norm_def, Real.sqrt_lt' (by positivity)]
      dsimp only [c₂]; simp [Complex.normSq_apply]; norm_num
    have hc1_lt : ‖c₁‖ < 14 * (10 : ℝ) ^ 20 := by
      rw [Complex.norm_def, Real.sqrt_lt' (by positivity)]
      dsimp only [c₁]; simp [Complex.normSq_apply]; norm_num
    have hc0_gt : 20 * (10 : ℝ) ^ 20 < ‖c₀‖ := by
      rw [Complex.norm_def, Real.lt_sqrt (by positivity)]
      dsimp only [c₀]; simp [Complex.normSq_apply]; norm_num
    by_contra hJle
    push Not at hJle
    have hJsq_le : ‖J‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg J]
    have hc0_eq : c₀ = -(c₂ * J ^ 2 + c₁ * J) := by linear_combination hJquad
    have hle : ‖c₀‖ ≤ ‖c₂‖ + ‖c₁‖ := by
      calc ‖c₀‖ = ‖-(c₂ * J ^ 2 + c₁ * J)‖ := by rw [hc0_eq]
        _ = ‖c₂ * J ^ 2 + c₁ * J‖ := norm_neg _
        _ ≤ ‖c₂ * J ^ 2‖ + ‖c₁ * J‖ := norm_add_le _ _
        _ = ‖c₂‖ * ‖J‖ ^ 2 + ‖c₁‖ * ‖J‖ := by rw [norm_mul, norm_pow, norm_mul]
        _ ≤ ‖c₂‖ * 1 + ‖c₁‖ * 1 := by gcongr
        _ = ‖c₂‖ + ‖c₁‖ := by ring
    linarith
  exact ⟨hr0, hD0, hsr0, hJ0, hJgt⟩

/-- For every root $r \in \mathbb{C}$ of Heymann's central quadratic equation (`main.tex`, line 408)
of the Section 4 example, the icosahedral parameter satisfies $1 < \|J\|$, placing $J$ strictly
inside the convergence domain of `icosahedralHypergeomY`. -/
theorem example_one_lt_norm_heymannJ {r : ℂ}
    (hqua :
      (exampleAlpha ^ 4 + exampleAlpha * exampleBeta * exampleGamma - exampleBeta ^ 3) *
          (12 * r) ^ 2 -
        (2 * exampleAlpha ^ 3 * exampleGamma + 11 * exampleAlpha ^ 2 * exampleBeta ^ 2 +
          exampleBeta * exampleGamma ^ 2) * (12 * r) +
        (exampleAlpha * exampleGamma - 8 * exampleBeta ^ 2) ^ 2 = 0) :
    1 < ‖heymannJ exampleAlpha exampleBeta exampleGamma r
      (algorithmHeymannS exampleAlpha exampleBeta exampleGamma r)‖ :=
  (example_valid_root_properties hqua).2.2.2.2

private lemma example_exists_quadratic_root :
    ∃ r : ℂ,
      (exampleAlpha ^ 4 + exampleAlpha * exampleBeta * exampleGamma - exampleBeta ^ 3) *
          (12 * r) ^ 2 -
        (2 * exampleAlpha ^ 3 * exampleGamma + 11 * exampleAlpha ^ 2 * exampleBeta ^ 2 +
          exampleBeta * exampleGamma ^ 2) * (12 * r) +
        (exampleAlpha * exampleGamma - 8 * exampleBeta ^ 2) ^ 2 = 0 := by
  set α := exampleAlpha; set β := exampleBeta; set γ := exampleGamma
  have hA : α ^ 4 + α * β * γ - β ^ 3 ≠ 0 := example_euler_exclusion.2
  have hcore_ne : principalQuinticDiscrCore α β γ ≠ 0 := example_discrCore_ne_zero
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d ^ 2 = principalQuinticDiscrCore α β γ := by
    refine ⟨principalQuinticDiscrCore α β γ ^ ((1 : ℂ) / 2), ?_⟩
    rw [sq, ← Complex.cpow_add _ _ hcore_ne]; norm_num
  set A := α ^ 4 + α * β * γ - β ^ 3
  set B := 2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2
  set C₀ := (α * γ - 8 * β ^ 2) ^ 2
  have hqdisc : B ^ 2 - 4 * A * C₀ = (β * d) ^ 2 :=
    (heymann_quadratic_discr α β γ).trans (by rw [← hd]; ring)
  refine ⟨(B + β * d) / (24 * A), ?_⟩
  have h12 : 12 * ((B + β * d) / (24 * A)) = (B + β * d) / (2 * A) := by field_simp; ring
  have h2A : 2 * A ≠ 0 := mul_ne_zero (by norm_num) hA
  rw [h12]; apply mul_left_cancel₀ (pow_ne_zero 2 h2A)
  calc (2 * A) ^ 2 * (A * ((B + β * d) / (2 * A)) ^ 2 - B * ((B + β * d) / (2 * A)) + C₀)
      = A * (2 * A * ((B + β * d) / (2 * A))) ^ 2 - 2 * A * B * (2 * A * ((B + β * d) / (2 * A))) +
          4 * A ^ 2 * C₀ := by ring
    _ = A * (B + β * d) ^ 2 - 2 * A * B * (B + β * d) + 4 * A ^ 2 * C₀ := by
          rw [mul_div_cancel₀ _ h2A]
    _ = (2 * A) ^ 2 * 0 := by linear_combination -A * hqdisc

/-- Complete Section 4 example theorem (`main.tex`, lines 401–433): there exists a root $r \in
\mathbb{C}$ of Heymann's central quadratic equation (`main.tex`, line 408) with
$J = \mathrm{heymannJ}\,\alpha\,\beta\,\gamma\,r\,s$ satisfying $J \neq 0$, $J \neq 1$, and
$1 < \|J\|$, such that for any $Y \in \mathbb{C}$ solving $q(Y) = J$ and
$\varepsilon = \exp(2 \pi i / 5)$, the five outputs of `algorithmSolvePrincipalQuintic` multiply to
$X^5 + 5 i X^2 - 12 X + (1 - i)$ and give all five distinct roots of
$y^5 + 5 i y^2 - 12 y + (1 - i) = 0$. -/
theorem example_exists_valid_root_and_roots :
    ∃ r : ℂ,
      ((exampleAlpha ^ 4 + exampleAlpha * exampleBeta * exampleGamma - exampleBeta ^ 3) *
          (12 * r) ^ 2 -
        (2 * exampleAlpha ^ 3 * exampleGamma + 11 * exampleAlpha ^ 2 * exampleBeta ^ 2 +
          exampleBeta * exampleGamma ^ 2) * (12 * r) +
        (exampleAlpha * exampleGamma - 8 * exampleBeta ^ 2) ^ 2 = 0) ∧
      let s := algorithmHeymannS exampleAlpha exampleBeta exampleGamma r
      let J := heymannJ exampleAlpha exampleBeta exampleGamma r s
      J ≠ 0 ∧ J ≠ 1 ∧ 1 < ‖J‖ ∧
      ∀ Y : ℂ, icosahedralQ Y = J →
        let ε := Complex.exp (2 * Real.pi * Complex.I / 5)
        let wrwf := -icosahedralT₁ Y / (24 * heymannKappa exampleAlpha exampleBeta r s *
          icosahedralF₁ Y ^ 2)
        (∏ ν : Fin 5,
            (X - C (algorithmSolvePrincipalQuintic exampleAlpha exampleBeta exampleGamma
              r wrwf ε Y ν)) =
          X ^ 5 + C (5 * Complex.I) * X ^ 2 - C 12 * X + C (1 - Complex.I)) ∧
        (∀ ν : Fin 5,
          (X ^ 5 + C (5 * Complex.I) * X ^ 2 - C 12 * X + C (1 - Complex.I)).eval
            (algorithmSolvePrincipalQuintic exampleAlpha exampleBeta exampleGamma
              r wrwf ε Y ν) = 0) ∧
        Function.Injective (fun ν : Fin 5 ↦
          algorithmSolvePrincipalQuintic exampleAlpha exampleBeta exampleGamma r wrwf ε Y ν) := by
  have hβ : exampleBeta ≠ 0 := by rw [exampleBeta_def]; norm_num
  obtain ⟨r, hqua_r⟩ := example_exists_quadratic_root
  obtain ⟨hr0, hD0, hsr0, hJ0, hJgt⟩ := example_valid_root_properties hqua_r
  have hJ1 : heymannJ exampleAlpha exampleBeta exampleGamma r
      (algorithmHeymannS exampleAlpha exampleBeta exampleGamma r) ≠ 1 := by
    intro h1; rw [h1, norm_one] at hJgt; exact lt_irrefl 1 hJgt
  refine ⟨r, hqua_r, hJ0, hJ1, hJgt, fun Y hY ↦ ?_⟩
  obtain ⟨_, hprod_r, heval_r, hinj_r⟩ :=
    algorithmSolvePrincipalQuintic_correct complex_exp_two_pi_I_div_five_cyclotomic
      hqua_r hβ hr0 hD0 hsr0 hJ1 hY
  rw [example_principalQuintic_eq] at hprod_r heval_r
  exact ⟨hprod_r, heval_r, hinj_r example_separable⟩

/-- End-to-end complex hypergeometric verification of the Section 4 example (`main.tex`, lines
401–433): there exists a root $r \in \mathbb{C}$ of Heymann's central quadratic equation such that
$1 < \|J\|$, the hypergeometric series $Y = \mathrm{algorithmHypergeomRootY}\,J$ solves $q(Y) = J$,
and `algorithmSolvePrincipalQuinticComplex` directly outputs all five distinct roots of
$y^5 + 5 i y^2 - 12 y + (1 - i) = 0$. -/
theorem example_exists_valid_root_complex_hypergeom :
    ∃ r : ℂ,
      ((exampleAlpha ^ 4 + exampleAlpha * exampleBeta * exampleGamma - exampleBeta ^ 3) *
          (12 * r) ^ 2 -
        (2 * exampleAlpha ^ 3 * exampleGamma + 11 * exampleAlpha ^ 2 * exampleBeta ^ 2 +
          exampleBeta * exampleGamma ^ 2) * (12 * r) +
        (exampleAlpha * exampleGamma - 8 * exampleBeta ^ 2) ^ 2 = 0) ∧
      let s := algorithmHeymannS exampleAlpha exampleBeta exampleGamma r
      let J := algorithmIcosahedralJ exampleAlpha exampleBeta exampleGamma r s
      let Y := algorithmHypergeomRootY J
      let ε := Complex.exp (2 * Real.pi * Complex.I / 5)
      let wrwf := -icosahedralT₁ Y / (24 * heymannKappa exampleAlpha exampleBeta r s *
        icosahedralF₁ Y ^ 2)
      1 < ‖J‖ ∧ icosahedralQ Y = J ∧
      (∏ ν : Fin 5,
          (X - C (algorithmSolvePrincipalQuinticComplex exampleAlpha exampleBeta exampleGamma
            r wrwf ε ν)) =
        X ^ 5 + C (5 * Complex.I) * X ^ 2 - C 12 * X + C (1 - Complex.I)) ∧
      (∀ ν : Fin 5,
        (X ^ 5 + C (5 * Complex.I) * X ^ 2 - C 12 * X + C (1 - Complex.I)).eval
          (algorithmSolvePrincipalQuinticComplex exampleAlpha exampleBeta exampleGamma
            r wrwf ε ν) = 0) ∧
      Function.Injective (fun ν : Fin 5 ↦
        algorithmSolvePrincipalQuinticComplex exampleAlpha exampleBeta exampleGamma
          r wrwf ε ν) := by
  have hβ : exampleBeta ≠ 0 := by rw [exampleBeta_def]; norm_num
  obtain ⟨r, hqua_r⟩ := example_exists_quadratic_root
  obtain ⟨hr0, hD0, hsr0, _, hJgt⟩ := example_valid_root_properties hqua_r
  obtain ⟨hQ, _, hprod_r, heval_r, hinj_r⟩ :=
    algorithmSolvePrincipalQuinticComplex_correct complex_exp_two_pi_I_div_five_cyclotomic
      hqua_r hβ hr0 hD0 hsr0 hJgt
  rw [example_principalQuintic_eq] at hprod_r heval_r
  exact ⟨r, hqua_r, hJgt, hQ, hprod_r, heval_r, hinj_r example_separable⟩

/-- Compiling counterexample for the Section 2 (`main.tex`, line 107) Jacobian sign erratum:
at `(z, w) = (1, 1)` over `ℚ`, `∂_z f · ∂_w H - ∂_w f · ∂_z H = 20 * T(1, 1) ≠ -20 * T(1, 1)`. -/
theorem erratum_jacobian_sign_counterexample :
    icosahedralF_dz (1 : ℚ) 1 * icosahedralH_dw 1 1 -
      icosahedralF_dw (1 : ℚ) 1 * icosahedralH_dz 1 1 ≠ -20 * icosahedralT (1 : ℚ) 1 := by
  rw [jacobian_icosahedralF_icosahedralH, icosahedralT_def]
  norm_num

/-- Compiling counterexample for the Section 3 (`main.tex`, line 309) denominator exponent erratum:
when `T₁(Y)^2 = 1728 f₁(Y)^5 - H₁(Y)^3`, `H₁(Y)^3 / (1728 f₁(Y)^5) = J`, and `κ^2 r = 1 - J` with
`κ ≠ 0`, `f₁(Y) ≠ 0`, `r ≠ 0`, the printed expression `T₁(Y) / (24 * κ * f₁(Y))` squares to
`3 * r * f₁(Y)^3`, which equals `3 * r * f₁(Y)` if and only if `f₁(Y)^2 = 1`. -/
theorem erratum_sqrt_three_r_f_denominator_counterexample {F : Type*} [Field F] [CharZero F]
    {r κ J Y : F} (hr : r ≠ 0) (hκ : κ ≠ 0) (hf : icosahedralF₁ Y ≠ 0)
    (hκsq : κ ^ 2 * r = 1 - J) (hQ : icosahedralQ Y = J) :
    (icosahedralT₁ Y / (24 * κ * icosahedralF₁ Y)) ^ 2 = 3 * r * icosahedralF₁ Y ^ 3 ∧
      ((icosahedralT₁ Y / (24 * κ * icosahedralF₁ Y)) ^ 2 = 3 * r * icosahedralF₁ Y ↔
        icosahedralF₁ Y ^ 2 = 1) := by
  have hH3 : icosahedralH₁ Y ^ 3 = 1728 * J * icosahedralF₁ Y ^ 5 := by
    rw [← hQ, icosahedralQ_eq]; field_simp [hf]
  have hT2 : icosahedralT₁ Y ^ 2 = 1728 * (1 - J) * icosahedralF₁ Y ^ 5 := by
    rw [icosahedralT₁_sq, hH3]; ring
  have hsq : (icosahedralT₁ Y / (24 * κ * icosahedralF₁ Y)) ^ 2 = 3 * r * icosahedralF₁ Y ^ 3 := by
    rw [div_pow, hT2]
    have hden : (24 * κ * icosahedralF₁ Y) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hκ) hf |> (pow_ne_zero 2)
    rw [div_eq_iff hden]
    calc 1728 * (1 - J) * icosahedralF₁ Y ^ 5
        = 1728 * (κ ^ 2 * r) * icosahedralF₁ Y ^ 5 := by rw [hκsq]
      _ = 3 * r * icosahedralF₁ Y ^ 3 * (24 * κ * icosahedralF₁ Y) ^ 2 := by ring
  refine ⟨hsq, ?_⟩
  rw [hsq]
  constructor
  · intro heq
    have hfac : 3 * r * icosahedralF₁ Y * (icosahedralF₁ Y ^ 2 - 1) = 0 := by
      linear_combination heq
    have h3rf : 3 * r * icosahedralF₁ Y ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hr) hf
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h3rf)
  · intro hf2
    calc 3 * r * icosahedralF₁ Y ^ 3 = 3 * r * icosahedralF₁ Y * icosahedralF₁ Y ^ 2 := by ring
      _ = 3 * r * icosahedralF₁ Y * 1 := by rw [hf2]
      _ = 3 * r * icosahedralF₁ Y := mul_one _

/-- Concrete rational witness for `erratum_sqrt_three_r_f_denominator_counterexample`: at
`Y = 1 : ℚ`, `κ = 1`, `J = icosahedralQ 1`, and `r = 1 - J`, all hypotheses hold while
`(icosahedralT₁ Y / (24 * κ * icosahedralF₁ Y)) ^ 2 ≠ 3 * r * icosahedralF₁ Y`. -/
theorem erratum_sqrt_three_r_f_denominator_witness :
    ∃ r κ J Y : ℚ, r ≠ 0 ∧ κ ≠ 0 ∧ icosahedralF₁ Y ≠ 0 ∧
      κ ^ 2 * r = 1 - J ∧ icosahedralQ Y = J ∧
      (icosahedralT₁ Y / (24 * κ * icosahedralF₁ Y)) ^ 2 ≠ 3 * r * icosahedralF₁ Y := by
  refine ⟨1 - icosahedralQ (1 : ℚ), 1, icosahedralQ (1 : ℚ), 1, ?_, one_ne_zero, ?_, ?_, rfl, ?_⟩
  · rw [icosahedralQ_eq, icosahedralH₁_eq, icosahedralF₁_eq]; norm_num
  · rw [icosahedralF₁_eq]; norm_num
  · ring
  · have hr : 1 - icosahedralQ (1 : ℚ) ≠ 0 := by
      rw [icosahedralQ_eq, icosahedralH₁_eq, icosahedralF₁_eq]; norm_num
    have hf : icosahedralF₁ (1 : ℚ) ≠ 0 := by rw [icosahedralF₁_eq]; norm_num
    have hiff := (erratum_sqrt_three_r_f_denominator_counterexample
      (r := 1 - icosahedralQ (1 : ℚ)) (κ := 1) (J := icosahedralQ (1 : ℚ)) (Y := 1)
      hr one_ne_zero hf (by ring) rfl).2
    rw [ne_eq, hiff, icosahedralF₁_eq]; norm_num

end Section4Example

end Papers.arxiv_2102_01019

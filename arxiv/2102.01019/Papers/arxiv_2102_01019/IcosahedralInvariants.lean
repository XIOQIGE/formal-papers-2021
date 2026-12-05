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

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2102_01019.HeymannResolvent

import Mathlib.RingTheory.AdjoinRoot

/-!
# Icosahedral and Octahedral Invariants and the Heymann Solution Bridge

This module formalizes Klein's icosahedral and octahedral invariant forms, their differential
and polynomial syzygies, the binary icosahedral group action in $\mathrm{SL}_2(F)$, the
icosahedral equation, and the Section 3 algebraic solution bridge to Heymann's resolvents from
Leonardo Solanilla, Erick S. Barreto, and Viviana Morales, *"A Brief Account of Klein's
Icosahedral Extensions"*, `arXiv:2102.01019v1` (`https://arxiv.org/abs/2102.01019`).

## Main declarations

* `icosahedralF`, `icosahedralH`, `icosahedralT`, `icosahedralF₁`, `icosahedralH₁`,
  `icosahedralT₁`: Klein's homogeneous icosahedral invariant forms of degrees $12$, $20$, and
  $30$ and their inhomogeneous specializations at $w = 1$.
* `octahedralT`, `octahedralT₁`, `octahedralTConj`, `octahedralT₁Conj`: the degree-$6$
  octahedral form and its five conjugates under the cyclic fifth-root-of-unity symmetry.
* `icosahedralJ`, `icosahedralQ`: the icosahedral rational parameter $J = H^3 / (1728 f^5)$ and
  its inhomogeneous rational function $q(Y) = J(Y, 1)$.
* `hessian_icosahedralF`, `jacobian_icosahedralF_icosahedralH`, `icosahedralT_sq`,
  `octahedralTConj_syzygy`: the Hessian determinant identity $\mathrm{Hess}(f) = 121 H$,
  the Jacobian determinant identity $\partial(f, H)/\partial(z, w) = 20 T$, Klein's 60th-degree
  syzygy $T^2 = 1728 f^5 - H^3$, and the octahedral-icosahedral syzygy.
* `icosahedralGenS`, `icosahedralGenI`, `icosahedralGenU`, `icosahedralSubgroup`: the three
  generators of the binary icosahedral group in $\mathrm{SL}_2(F)$, invariance of $f, H, T, J$,
  and the cyclic permutation of the five octahedral conjugates $t_\nu$ by $S^\nu$.
* `icosahedralPoly`, `icosahedralQ_eq_iff_of_ne_zero`, `icosahedralQ_neg_root_ten_eq_one`: the
  degree-$60$ icosahedral polynomial $H_1(X)^3 - 1728 J f_1(X)^5$, its characterization of
  $q(Y) = J$, and the Table 1 boundary evaluations at $J \in \{0, 1, \infty\}$.
* `eulerian_icosahedral_linear_rel`, `eulerian_icosahedral_quadratic_rel`,
  `heymannJ_eulerian_icosahedral`: the Eulerian specialization $(\alpha, \beta, \gamma) =
  (-z w^2, z^3 w, -(z^5 - w^5))$ satisfying Heymann's linear and quadratic equations and
  matching $J_{\mathrm{Heymann}} = J(z, w)$.
* `icosahedralRootFormula`, `prod_X_sub_C_icosahedralRootFormula`: the five-root factorization of
  the principal quintic $X^5 + 5 \alpha X^2 + 5 \beta X + \gamma$ in terms of any solution $Y$
  to the icosahedral equation $q(Y) = J_{\mathrm{Heymann}}$.

## Source correspondence

* Section 2, *Invariant forms of 60th degree*, equations `\label{ico_fff}`, `\label{ico_hhh}`,
  `\label{ico_ttt}` (`main.tex`, lines 78–91): `icosahedralF`, `icosahedralH`, `icosahedralT`,
  `hessian_icosahedralF`, `jacobian_icosahedralF_icosahedralH`, `icosahedralT_sq`.
* Section 2, *The isomorphism $\mathbb{P}^1 \simeq \mathbb{P}^1/\mathcal{I}$* and Table 1
  `\label{threeps}` (`main.tex`, lines 94–98, 165–182): `icosahedralJ`, `icosahedralQ`,
  `icosahedralPoly`, `icosahedralF_zero_one`, `icosahedralH_zero_one`, `icosahedralF_one_zero`,
  `icosahedralH_one_zero`, `icosahedralQ_neg_root_ten_eq_one`.
* Section 3, *Eulerian resolvents and icosahedral invariants forms*, equations `\label{eul_rel}`,
  `\label{ico_par}`, `\label{dif_hhh}`, `\label{dif_hhi}` (`main.tex`, lines 278–310):
  `eulerian_alpha_beta_gamma_coeff_sq_eq_zero`, `eulerian_icosahedral_linear_rel`,
  `eulerian_icosahedral_quadratic_rel`, `heymannJ_eulerian_icosahedral`.
* Section 3, *The second form of the solution*, equations `\label{eta_1y2}`, `\label{mag_for}`,
  `\label{mag_for1}`, `\label{mag_for2}` (`main.tex`, lines 318–340): `octahedralT`,
  `octahedralTConj`, `octahedralTConj_syzygy`, `icosahedralRootFormula`,
  `prod_X_sub_C_icosahedralRootFormula`.

## Formalization notes

* In Section 2 (`main.tex`, line 107), the Jacobian determinant
  $(\partial_z f)(\partial_w H) - (\partial_w f)(\partial_z H)$ is printed as $-20 T$ rather than
  $+20 T$ (`jacobian_icosahedralF_icosahedralH`).
* In Section 3 (`main.tex`, line 309), $\sqrt{3 r f}$ is printed as $T / (24 \kappa f)$ with $f$
  instead of $f^2$, whereas line 306 gives $\kappa(r) \sqrt{r} = T / (24 f^2 \sqrt{3 f})$, so
  $\sqrt{3 r f} = T / (24 \kappa f^2)$ (`prod_X_sub_C_icosahedralRootFormula`).
-/

@[expose] public section

namespace Papers.arxiv_2102_01019

open Finset Matrix Polynomial

/-! ### 1. Icosahedral and Octahedral Invariant Forms -/

section InvariantForms

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Klein's degree-$12$ icosahedral vertex form $f(z, w) = z w (z^{10} + 11 z^5 w^5 - w^{10})$. -/
def icosahedralF (z w : R) : R := z * w * (z ^ 10 + 11 * z ^ 5 * w ^ 5 - w ^ 10)
theorem icosahedralF_def (z w : R) :
    icosahedralF z w = z * w * (z ^ 10 + 11 * z ^ 5 * w ^ 5 - w ^ 10) := rfl

/-- Klein's degree-$20$ icosahedral face-center form
$H(z, w) = -(z^{20} + w^{20}) + 228 (z^{15} w^5 - z^5 w^{15}) - 494 z^{10} w^{10}$. -/
def icosahedralH (z w : R) : R :=
  -(z ^ 20 + w ^ 20) + 228 * (z ^ 15 * w ^ 5 - z ^ 5 * w ^ 15) - 494 * z ^ 10 * w ^ 10
theorem icosahedralH_def (z w : R) :
    icosahedralH z w =
      -(z ^ 20 + w ^ 20) + 228 * (z ^ 15 * w ^ 5 - z ^ 5 * w ^ 15) - 494 * z ^ 10 * w ^ 10 := rfl
/-- Klein's degree-$30$ icosahedral edge-midpoint form
$T(z, w) = (z^{30} + w^{30}) + 522 (z^{25} w^5 - z^5 w^{25}) -
10005 (z^{20} w^{10} + z^{10} w^{20})$. -/
def icosahedralT (z w : R) : R :=
  (z ^ 30 + w ^ 30) + 522 * (z ^ 25 * w ^ 5 - z ^ 5 * w ^ 25) -
    10005 * (z ^ 20 * w ^ 10 + z ^ 10 * w ^ 20)
theorem icosahedralT_def (z w : R) :
    icosahedralT z w =
      (z ^ 30 + w ^ 30) + 522 * (z ^ 25 * w ^ 5 - z ^ 5 * w ^ 25) -
        10005 * (z ^ 20 * w ^ 10 + z ^ 10 * w ^ 20) := rfl
/-- Inhomogeneous icosahedral form $f_1(z) = f(z, 1) = z (z^{10} + 11 z^5 - 1)$. -/
def icosahedralF₁ (z : R) : R := icosahedralF z 1
theorem icosahedralF₁_def (z : R) : icosahedralF₁ z = icosahedralF z 1 := rfl
theorem icosahedralF₁_eq (z : R) : icosahedralF₁ z = z * (z ^ 10 + 11 * z ^ 5 - 1) := by
  rw [icosahedralF₁_def, icosahedralF_def]; ring
/-- Inhomogeneous icosahedral form $H_1(z) = H(z, 1)$. -/
def icosahedralH₁ (z : R) : R := icosahedralH z 1
theorem icosahedralH₁_def (z : R) : icosahedralH₁ z = icosahedralH z 1 := rfl
theorem icosahedralH₁_eq (z : R) :
    icosahedralH₁ z = -(z ^ 20 + 1) + 228 * (z ^ 15 - z ^ 5) - 494 * z ^ 10 := by
  rw [icosahedralH₁_def, icosahedralH_def]; ring
/-- Inhomogeneous icosahedral form $T_1(z) = T(z, 1)$. -/
def icosahedralT₁ (z : R) : R := icosahedralT z 1
theorem icosahedralT₁_def (z : R) : icosahedralT₁ z = icosahedralT z 1 := rfl
theorem icosahedralT₁_eq (z : R) :
    icosahedralT₁ z = (z ^ 30 + 1) + 522 * (z ^ 25 - z ^ 5) - 10005 * (z ^ 20 + z ^ 10) := by
  rw [icosahedralT₁_def, icosahedralT_def]; ring
/-- Klein's degree-$6$ octahedral form
$t(z, w) = z^6 + 2 z^5 w - 5 z^4 w^2 - 5 z^2 w^4 - 2 z w^5 + w^6$. -/
def octahedralT (z w : R) : R :=
  z ^ 6 + 2 * z ^ 5 * w - 5 * z ^ 4 * w ^ 2 - 5 * z ^ 2 * w ^ 4 - 2 * z * w ^ 5 + w ^ 6
theorem octahedralT_def (z w : R) :
    octahedralT z w =
      z ^ 6 + 2 * z ^ 5 * w - 5 * z ^ 4 * w ^ 2 - 5 * z ^ 2 * w ^ 4 - 2 * z * w ^ 5 + w ^ 6 := rfl
/-- Inhomogeneous octahedral form $t_1(z) = t(z, 1)$. -/
def octahedralT₁ (z : R) : R := octahedralT z 1
theorem octahedralT₁_def (z : R) : octahedralT₁ z = octahedralT z 1 := rfl
theorem octahedralT₁_eq (z : R) :
    octahedralT₁ z = z ^ 6 + 2 * z ^ 5 - 5 * z ^ 4 - 5 * z ^ 2 - 2 * z + 1 := by
  rw [octahedralT₁_def, octahedralT_def]; ring

/-- The $\nu$-th conjugate octahedral form $t_\nu(z, w)$ for $\nu \in \mathrm{Fin}\,5$ and
$\varepsilon \in R$. -/
def octahedralTConj (ε : R) (ν : Fin 5) (z w : R) : R :=
  ε ^ (3 * ν.val) * z ^ 6 + 2 * ε ^ (2 * ν.val) * z ^ 5 * w - 5 * ε ^ ν.val * z ^ 4 * w ^ 2 -
    5 * ε ^ (4 * ν.val) * z ^ 2 * w ^ 4 - 2 * ε ^ (3 * ν.val) * z * w ^ 5 +
    ε ^ (2 * ν.val) * w ^ 6
theorem octahedralTConj_def (ε : R) (ν : Fin 5) (z w : R) :
    octahedralTConj ε ν z w =
      ε ^ (3 * ν.val) * z ^ 6 + 2 * ε ^ (2 * ν.val) * z ^ 5 * w - 5 * ε ^ ν.val * z ^ 4 * w ^ 2 -
        5 * ε ^ (4 * ν.val) * z ^ 2 * w ^ 4 - 2 * ε ^ (3 * ν.val) * z * w ^ 5 +
        ε ^ (2 * ν.val) * w ^ 6 := rfl

/-- Inhomogeneous $\nu$-th conjugate octahedral form $t_\nu(z, 1)$. -/
def octahedralT₁Conj (ε : R) (ν : Fin 5) (z : R) : R := octahedralTConj ε ν z 1
theorem octahedralT₁Conj_def (ε : R) (ν : Fin 5) (z : R) :
    octahedralT₁Conj ε ν z = octahedralTConj ε ν z 1 := rfl

@[simp] theorem octahedralTConj_zero (ε z w : R) : octahedralTConj ε 0 z w = octahedralT z w := by
  rw [octahedralTConj_def, octahedralT_def]; simp

@[simp] theorem octahedralT₁Conj_zero (ε z : R) : octahedralT₁Conj ε 0 z = octahedralT₁ z := by
  rw [octahedralT₁Conj_def, octahedralTConj_zero, octahedralT₁_def]

@[simp] theorem octahedralTConj_one_left (ν : Fin 5) (z w : R) :
    octahedralTConj 1 ν z w = octahedralT z w := by rw [octahedralTConj_def, octahedralT_def]; simp

@[simp] theorem octahedralT₁Conj_one_left (ν : Fin 5) (z : R) :
    octahedralT₁Conj 1 ν z = octahedralT₁ z := by
  rw [octahedralT₁Conj_def, octahedralTConj_one_left, octahedralT₁_def]
@[simp] theorem icosahedralF_zero_left (w : R) : icosahedralF 0 w = 0 := by
  rw [icosahedralF_def]; ring
@[simp] theorem icosahedralF_zero_right (z : R) : icosahedralF z 0 = 0 := by
  rw [icosahedralF_def]; ring
@[simp] theorem icosahedralH_zero_left (w : R) : icosahedralH 0 w = -w ^ 20 := by
  rw [icosahedralH_def]; ring
@[simp] theorem icosahedralH_zero_right (z : R) : icosahedralH z 0 = -z ^ 20 := by
  rw [icosahedralH_def]; ring
@[simp] theorem icosahedralT_zero_left (w : R) : icosahedralT 0 w = w ^ 30 := by
  rw [icosahedralT_def]; ring
@[simp] theorem icosahedralT_zero_right (z : R) : icosahedralT z 0 = z ^ 30 := by
  rw [icosahedralT_def]; ring
@[simp] theorem icosahedralF₁_zero : icosahedralF₁ (0 : R) = 0 := icosahedralF_zero_left 1
@[simp] theorem icosahedralH₁_zero : icosahedralH₁ (0 : R) = -1 := by
  rw [icosahedralH₁_def, icosahedralH_zero_left, one_pow]
@[simp] theorem icosahedralT₁_zero : icosahedralT₁ (0 : R) = 1 := by
  rw [icosahedralT₁_def, icosahedralT_zero_left, one_pow]
@[simp] theorem map_icosahedralF (φ : R →+* S) (z w : R) :
    φ (icosahedralF z w) = icosahedralF (φ z) (φ w) := by simp [icosahedralF, map_ofNat]
@[simp] theorem map_icosahedralH (φ : R →+* S) (z w : R) :
    φ (icosahedralH z w) = icosahedralH (φ z) (φ w) := by simp [icosahedralH, map_ofNat]
@[simp] theorem map_icosahedralT (φ : R →+* S) (z w : R) :
    φ (icosahedralT z w) = icosahedralT (φ z) (φ w) := by simp [icosahedralT, map_ofNat]
@[simp] theorem map_icosahedralF₁ (φ : R →+* S) (z : R) :
    φ (icosahedralF₁ z) = icosahedralF₁ (φ z) := by simp [icosahedralF₁]
@[simp] theorem map_icosahedralH₁ (φ : R →+* S) (z : R) :
    φ (icosahedralH₁ z) = icosahedralH₁ (φ z) := by simp [icosahedralH₁]
@[simp] theorem map_icosahedralT₁ (φ : R →+* S) (z : R) :
    φ (icosahedralT₁ z) = icosahedralT₁ (φ z) := by simp [icosahedralT₁]
@[simp] theorem map_octahedralT (φ : R →+* S) (z w : R) :
    φ (octahedralT z w) = octahedralT (φ z) (φ w) := by simp [octahedralT, map_ofNat]
@[simp] theorem map_octahedralT₁ (φ : R →+* S) (z : R) :
    φ (octahedralT₁ z) = octahedralT₁ (φ z) := by simp [octahedralT₁]
@[simp] theorem map_octahedralTConj (φ : R →+* S) (ε : R) (ν : Fin 5) (z w : R) :
    φ (octahedralTConj ε ν z w) = octahedralTConj (φ ε) ν (φ z) (φ w) := by
  simp [octahedralTConj, map_ofNat]
@[simp] theorem map_octahedralT₁Conj (φ : R →+* S) (ε : R) (ν : Fin 5) (z : R) :
    φ (octahedralT₁Conj ε ν z) = octahedralT₁Conj (φ ε) ν (φ z) := by simp [octahedralT₁Conj]

section FieldRational

variable {F K : Type*} [Field F] [Field K]

/-- Homogeneous icosahedral rational parameter $J(z, w) = \frac{H(z, w)^3}{1728 f(z, w)^5}$. -/
def icosahedralJ (z w : F) : F := icosahedralH z w ^ 3 / (1728 * icosahedralF z w ^ 5)

theorem icosahedralJ_def (z w : F) :
    icosahedralJ z w = icosahedralH z w ^ 3 / (1728 * icosahedralF z w ^ 5) := rfl

/-- Inhomogeneous icosahedral rational function
$q(Y) = J(Y, 1) = \frac{H_1(Y)^3}{1728 f_1(Y)^5}$. -/
def icosahedralQ (Y : F) : F := icosahedralJ Y 1

theorem icosahedralQ_def (Y : F) : icosahedralQ Y = icosahedralJ Y 1 := rfl

theorem icosahedralQ_eq (Y : F) :
    icosahedralQ Y = icosahedralH₁ Y ^ 3 / (1728 * icosahedralF₁ Y ^ 5) := rfl

@[simp] theorem map_icosahedralJ (φ : F →+* K) (z w : F) :
    φ (icosahedralJ z w) = icosahedralJ (φ z) (φ w) := by simp [icosahedralJ, map_ofNat]
@[simp] theorem map_icosahedralQ (φ : F →+* K) (Y : F) :
    φ (icosahedralQ Y) = icosahedralQ (φ Y) := by simp [icosahedralQ]
end FieldRational
end InvariantForms
/-! ### 2. Homogeneity, Differential Identities, and Polynomial Syzygies -/
section Syzygies

variable {R : Type*} [CommRing R]

/-- Homogeneity of degree $12$ for `icosahedralF`. -/
theorem icosahedralF_smul (c z w : R) :
    icosahedralF (c * z) (c * w) = c ^ 12 * icosahedralF z w := by
  rw [icosahedralF_def, icosahedralF_def]; ring

/-- Homogeneity of degree $20$ for `icosahedralH`. -/
theorem icosahedralH_smul (c z w : R) :
    icosahedralH (c * z) (c * w) = c ^ 20 * icosahedralH z w := by
  rw [icosahedralH_def, icosahedralH_def]; ring

/-- Homogeneity of degree $30$ for `icosahedralT`. -/
theorem icosahedralT_smul (c z w : R) :
    icosahedralT (c * z) (c * w) = c ^ 30 * icosahedralT z w := by
  rw [icosahedralT_def, icosahedralT_def]; ring

/-- Homogeneity of degree $6$ for `octahedralT`. -/
theorem octahedralT_smul (c z w : R) :
    octahedralT (c * z) (c * w) = c ^ 6 * octahedralT z w := by
  rw [octahedralT_def, octahedralT_def]; ring

/-- Homogeneity of degree $6$ for `octahedralTConj`. -/
theorem octahedralTConj_smul (ε : R) (ν : Fin 5) (c z w : R) :
    octahedralTConj ε ν (c * z) (c * w) = c ^ 6 * octahedralTConj ε ν z w := by
  rw [octahedralTConj_def, octahedralTConj_def]; ring

/-- Projective invariance $J(c z, c w) = J(z, w)$ for nonzero $c$. -/
theorem icosahedralJ_smul {F : Type*} [Field F] {c z w : F} (hc : c ≠ 0) :
    icosahedralJ (c * z) (c * w) = icosahedralJ z w := by
  rw [icosahedralJ_def, icosahedralH_smul, icosahedralF_smul, icosahedralJ_def]
  have hc60 : c ^ 60 ≠ 0 := pow_ne_zero 60 hc
  calc (c ^ 20 * icosahedralH z w) ^ 3 / (1728 * (c ^ 12 * icosahedralF z w) ^ 5)
      = (c ^ 60 * icosahedralH z w ^ 3) / (c ^ 60 * (1728 * icosahedralF z w ^ 5)) := by ring
    _ = icosahedralH z w ^ 3 / (1728 * icosahedralF z w ^ 5) := mul_div_mul_left _ _ hc60

/-- Dehomogenization $J(z, w) = q(z / w)$ for $w \neq 0$. -/
theorem icosahedralJ_eq_icosahedralQ_div {F : Type*} [Field F] {z w : F} (hw : w ≠ 0) :
    icosahedralJ z w = icosahedralQ (z / w) := by
  rw [icosahedralQ_def, ← icosahedralJ_smul (z := z / w) (w := 1) hw, mul_div_cancel₀ _ hw, mul_one]

/-- Partial derivative $\partial_z f(z, w) = 11 z^{10} w + 66 z^5 w^6 - w^{11}$. -/
def icosahedralF_dz (z w : R) : R := 11 * z ^ 10 * w + 66 * z ^ 5 * w ^ 6 - w ^ 11

theorem icosahedralF_dz_def (z w : R) :
    icosahedralF_dz z w = 11 * z ^ 10 * w + 66 * z ^ 5 * w ^ 6 - w ^ 11 := rfl

/-- Partial derivative $\partial_w f(z, w) = z^{11} + 66 z^6 w^5 - 11 z w^{10}$. -/
def icosahedralF_dw (z w : R) : R := z ^ 11 + 66 * z ^ 6 * w ^ 5 - 11 * z * w ^ 10
theorem icosahedralF_dw_def (z w : R) :
    icosahedralF_dw z w = z ^ 11 + 66 * z ^ 6 * w ^ 5 - 11 * z * w ^ 10 := rfl

/-- Second partial derivative $\partial_{zz} f(z, w) = 110 z^9 w + 330 z^4 w^6$. -/
def icosahedralF_dzz (z w : R) : R := 110 * z ^ 9 * w + 330 * z ^ 4 * w ^ 6
theorem icosahedralF_dzz_def (z w : R) :
    icosahedralF_dzz z w = 110 * z ^ 9 * w + 330 * z ^ 4 * w ^ 6 := rfl

/-- Mixed second partial derivative
$\partial_{zw} f(z, w) = 11 z^{10} + 396 z^5 w^5 - 11 w^{10}$. -/
def icosahedralF_dzw (z w : R) : R := 11 * z ^ 10 + 396 * z ^ 5 * w ^ 5 - 11 * w ^ 10
theorem icosahedralF_dzw_def (z w : R) :
    icosahedralF_dzw z w = 11 * z ^ 10 + 396 * z ^ 5 * w ^ 5 - 11 * w ^ 10 := rfl

/-- Second partial derivative $\partial_{ww} f(z, w) = 330 z^6 w^4 - 110 z w^9$. -/
def icosahedralF_dww (z w : R) : R := 330 * z ^ 6 * w ^ 4 - 110 * z * w ^ 9
theorem icosahedralF_dww_def (z w : R) :
    icosahedralF_dww z w = 330 * z ^ 6 * w ^ 4 - 110 * z * w ^ 9 := rfl

/-- Partial derivative $\partial_z H(z, w)$. -/
def icosahedralH_dz (z w : R) : R :=
  -20 * z ^ 19 + 3420 * z ^ 14 * w ^ 5 - 4940 * z ^ 9 * w ^ 10 - 1140 * z ^ 4 * w ^ 15
theorem icosahedralH_dz_def (z w : R) :
    icosahedralH_dz z w =
      -20 * z ^ 19 + 3420 * z ^ 14 * w ^ 5 - 4940 * z ^ 9 * w ^ 10 - 1140 * z ^ 4 * w ^ 15 := rfl

/-- Partial derivative $\partial_w H(z, w)$. -/
def icosahedralH_dw (z w : R) : R :=
  1140 * z ^ 15 * w ^ 4 - 4940 * z ^ 10 * w ^ 9 - 3420 * z ^ 5 * w ^ 14 - 20 * w ^ 19
theorem icosahedralH_dw_def (z w : R) :
    icosahedralH_dw z w =
      1140 * z ^ 15 * w ^ 4 - 4940 * z ^ 10 * w ^ 9 - 3420 * z ^ 5 * w ^ 14 - 20 * w ^ 19 := rfl

/-- Euler's homogeneous function identity $z \, \partial_z f + w \, \partial_w f = 12 f$. -/
theorem euler_icosahedralF (z w : R) :
    z * icosahedralF_dz z w + w * icosahedralF_dw z w = 12 * icosahedralF z w := by
  rw [icosahedralF_dz_def, icosahedralF_dw_def, icosahedralF_def]; ring

/-- Euler's homogeneous function identity $z \, \partial_z H + w \, \partial_w H = 20 H$. -/
theorem euler_icosahedralH (z w : R) :
    z * icosahedralH_dz z w + w * icosahedralH_dw z w = 20 * icosahedralH z w := by
  rw [icosahedralH_dz_def, icosahedralH_dw_def, icosahedralH_def]; ring

/-- Hessian determinant identity
$(\partial_{zz} f)(\partial_{ww} f) - (\partial_{zw} f)^2 = 121 H$. -/
theorem hessian_icosahedralF (z w : R) :
    icosahedralF_dzz z w * icosahedralF_dww z w - icosahedralF_dzw z w ^ 2 =
      121 * icosahedralH z w := by
  rw [icosahedralF_dzz_def, icosahedralF_dww_def, icosahedralF_dzw_def, icosahedralH_def]; ring

/-- Jacobian determinant identity
$(\partial_z f)(\partial_w H) - (\partial_w f)(\partial_z H) = 20 T$. -/
theorem jacobian_icosahedralF_icosahedralH (z w : R) :
    icosahedralF_dz z w * icosahedralH_dw z w - icosahedralF_dw z w * icosahedralH_dz z w =
      20 * icosahedralT z w := by
  rw [icosahedralF_dz_def, icosahedralF_dw_def, icosahedralH_dz_def, icosahedralH_dw_def,
    icosahedralT_def]; ring

/-- Klein's 60th-degree syzygy $T(z, w)^2 = 1728 f(z, w)^5 - H(z, w)^3$. -/
theorem icosahedralT_sq (z w : R) :
    icosahedralT z w ^ 2 = 1728 * icosahedralF z w ^ 5 - icosahedralH z w ^ 3 := by
  rw [icosahedralT_def, icosahedralF_def, icosahedralH_def]; ring

/-- Inhomogeneous 60th-degree syzygy $T_1(z)^2 = 1728 f_1(z)^5 - H_1(z)^3$. -/
theorem icosahedralT₁_sq (z : R) :
    icosahedralT₁ z ^ 2 = 1728 * icosahedralF₁ z ^ 5 - icosahedralH₁ z ^ 3 := icosahedralT_sq z 1

/-- Octahedral-icosahedral syzygy $t (t^4 - 10 t^2 f + 45 f^2) = T$ for the base form $t$. -/
theorem octahedralT_syzygy (z w : R) :
    octahedralT z w * (octahedralT z w ^ 4 - 10 * octahedralT z w ^ 2 * icosahedralF z w +
      45 * icosahedralF z w ^ 2) = icosahedralT z w := by
  rw [octahedralT_def, icosahedralF_def, icosahedralT_def]; ring

private theorem icosahedral_diag_inv {a b : R} (hab : a * b = 1) (ha5 : a ^ 5 = 1)
    (hb5 : b ^ 5 = 1) (z w : R) :
    icosahedralF (a * z) (b * w) = icosahedralF z w ∧
    icosahedralH (a * z) (b * w) = icosahedralH z w ∧
    icosahedralT (a * z) (b * w) = icosahedralT z w := by
  rw [icosahedralF_def, icosahedralF_def, icosahedralH_def, icosahedralH_def,
    icosahedralT_def, icosahedralT_def]
  refine ⟨?_, ?_, ?_⟩
  · calc (a * z) * (b * w) * ((a * z) ^ 10 + 11 * (a * z) ^ 5 * (b * w) ^ 5 - (b * w) ^ 10)
        = (a * b) * z * w * ((a ^ 5) ^ 2 * z ^ 10 + 11 * a ^ 5 * b ^ 5 * z ^ 5 * w ^ 5 -
            (b ^ 5) ^ 2 * w ^ 10) := by ring
      _ = z * w * (z ^ 10 + 11 * z ^ 5 * w ^ 5 - w ^ 10) := by rw [hab, ha5, hb5]; ring
  · calc -((a * z) ^ 20 + (b * w) ^ 20) +
          228 * ((a * z) ^ 15 * (b * w) ^ 5 - (a * z) ^ 5 * (b * w) ^ 15) -
          494 * (a * z) ^ 10 * (b * w) ^ 10
        = -((a ^ 5) ^ 4 * z ^ 20 + (b ^ 5) ^ 4 * w ^ 20) +
            228 * ((a ^ 5) ^ 3 * b ^ 5 * z ^ 15 * w ^ 5 - a ^ 5 * (b ^ 5) ^ 3 * z ^ 5 * w ^ 15) -
            494 * (a ^ 5) ^ 2 * (b ^ 5) ^ 2 * z ^ 10 * w ^ 10 := by ring
      _ = -(z ^ 20 + w ^ 20) + 228 * (z ^ 15 * w ^ 5 - z ^ 5 * w ^ 15) - 494 * z ^ 10 * w ^ 10 := by
          rw [ha5, hb5]; ring
  · calc ((a * z) ^ 30 + (b * w) ^ 30) +
          522 * ((a * z) ^ 25 * (b * w) ^ 5 - (a * z) ^ 5 * (b * w) ^ 25) -
          10005 * ((a * z) ^ 20 * (b * w) ^ 10 + (a * z) ^ 10 * (b * w) ^ 20)
        = ((a ^ 5) ^ 6 * z ^ 30 + (b ^ 5) ^ 6 * w ^ 30) +
            522 * ((a ^ 5) ^ 5 * b ^ 5 * z ^ 25 * w ^ 5 - a ^ 5 * (b ^ 5) ^ 5 * z ^ 5 * w ^ 25) -
            10005 * ((a ^ 5) ^ 4 * (b ^ 5) ^ 2 * z ^ 20 * w ^ 10 +
              (a ^ 5) ^ 2 * (b ^ 5) ^ 4 * z ^ 10 * w ^ 20) := by ring
      _ = (z ^ 30 + w ^ 30) + 522 * (z ^ 25 * w ^ 5 - z ^ 5 * w ^ 25) -
            10005 * (z ^ 20 * w ^ 10 + z ^ 10 * w ^ 20) := by rw [ha5, hb5]; ring

private theorem octahedralTConj_eq_octahedralT_mul {ε : R} (hε5 : ε ^ 5 = 1) (ν : Fin 5) (z w : R) :
    octahedralTConj ε ν z w = octahedralT (ε ^ (3 * ν.val) * z) (ε ^ (2 * ν.val) * w) := by
  set a := ε ^ (3 * ν.val); set b := ε ^ (2 * ν.val)
  have h5n : ε ^ (5 * ν.val) = 1 := by rw [pow_mul, hε5, one_pow]
  have hab : a * b = 1 := by calc a * b = ε ^ (5 * ν.val) := by dsimp only [a, b]; ring
    _ = 1 := h5n
  have ha5 : a ^ 5 = 1 := by calc a ^ 5 = (ε ^ (5 * ν.val)) ^ 3 := by dsimp only [a]; ring
    _ = 1 := by rw [h5n, one_pow]
  have hb5 : b ^ 5 = 1 := by calc b ^ 5 = (ε ^ (5 * ν.val)) ^ 2 := by dsimp only [b]; ring
    _ = 1 := by rw [h5n, one_pow]
  have ha2 : a ^ 2 = ε ^ ν.val := by
    calc a ^ 2 = ε ^ (5 * ν.val) * ε ^ ν.val := by dsimp only [a]; ring
      _ = ε ^ ν.val := by rw [h5n, one_mul]
  have hb2 : b ^ 2 = ε ^ (4 * ν.val) := by dsimp only [b]; ring
  rw [octahedralTConj_def, octahedralT_def]
  calc a * z ^ 6 + 2 * b * z ^ 5 * w - 5 * ε ^ ν.val * z ^ 4 * w ^ 2 -
        5 * ε ^ (4 * ν.val) * z ^ 2 * w ^ 4 - 2 * a * z * w ^ 5 + b * w ^ 6
      = a * a ^ 5 * z ^ 6 + 2 * a ^ 5 * b * z ^ 5 * w -
          5 * a ^ 2 * (a * b) ^ 2 * z ^ 4 * w ^ 2 - 5 * (a * b) ^ 2 * b ^ 2 * z ^ 2 * w ^ 4 -
          2 * a * b ^ 5 * z * w ^ 5 + b * b ^ 5 * w ^ 6 := by
        rw [ha5, hb5, hab, ha2, hb2]; ring
    _ = (a * z) ^ 6 + 2 * (a * z) ^ 5 * (b * w) - 5 * (a * z) ^ 4 * (b * w) ^ 2 -
          5 * (a * z) ^ 2 * (b * w) ^ 4 - 2 * (a * z) * (b * w) ^ 5 + (b * w) ^ 6 := by ring

/-- Octahedral-icosahedral syzygy $t_\nu (t_\nu^4 - 10 t_\nu^2 f + 45 f^2) = T$ for every
conjugate $\nu \in \mathrm{Fin}\,5$ whenever $\varepsilon^5 = 1$. -/
theorem octahedralTConj_syzygy {ε : R} (hε5 : ε ^ 5 = 1) (ν : Fin 5) (z w : R) :
    octahedralTConj ε ν z w * (octahedralTConj ε ν z w ^ 4 -
      10 * octahedralTConj ε ν z w ^ 2 * icosahedralF z w + 45 * icosahedralF z w ^ 2) =
      icosahedralT z w := by
  set a := ε ^ (3 * ν.val); set b := ε ^ (2 * ν.val)
  have h5n : ε ^ (5 * ν.val) = 1 := by rw [pow_mul, hε5, one_pow]
  have hab : a * b = 1 := by calc a * b = ε ^ (5 * ν.val) := by dsimp only [a, b]; ring
    _ = 1 := h5n
  have ha5 : a ^ 5 = 1 := by calc a ^ 5 = (ε ^ (5 * ν.val)) ^ 3 := by dsimp only [a]; ring
    _ = 1 := by rw [h5n, one_pow]
  have hb5 : b ^ 5 = 1 := by calc b ^ 5 = (ε ^ (5 * ν.val)) ^ 2 := by dsimp only [b]; ring
    _ = 1 := by rw [h5n, one_pow]
  obtain ⟨hf_inv, _, hT_inv⟩ := icosahedral_diag_inv hab ha5 hb5 z w
  rw [octahedralTConj_eq_octahedralT_mul hε5 ν z w, ← hf_inv, ← hT_inv]
  exact octahedralT_syzygy _ _

/-- Inhomogeneous octahedral-icosahedral syzygy
$t_\nu(z, 1) (t_\nu(z, 1)^4 - 10 t_\nu(z, 1)^2 f_1(z) + 45 f_1(z)^2) = T_1(z)$. -/
theorem octahedralT₁Conj_syzygy {ε : R} (hε5 : ε ^ 5 = 1) (ν : Fin 5) (z : R) :
    octahedralT₁Conj ε ν z * (octahedralT₁Conj ε ν z ^ 4 -
      10 * octahedralT₁Conj ε ν z ^ 2 * icosahedralF₁ z + 45 * icosahedralF₁ z ^ 2) =
      icosahedralT₁ z :=
  octahedralTConj_syzygy hε5 ν z 1

end Syzygies

/-! ### 3. Binary Icosahedral Group Action in $\mathrm{SL}_2(F)$ and the Icosahedral Equation -/

section IcosahedralGroupAndEquation

variable {F : Type*} [Field F]

/-- Linear action of $g \in \mathrm{SL}_2(F)$ on homogeneous coordinates $(z, w) \in F \times F$. -/
def sl2Act (g : SpecialLinearGroup (Fin 2) F) (z w : F) : F × F :=
  (g.1 0 0 * z + g.1 0 1 * w, g.1 1 0 * z + g.1 1 1 * w)

theorem sl2Act_def (g : SpecialLinearGroup (Fin 2) F) (z w : F) :
    sl2Act g z w = (g.1 0 0 * z + g.1 0 1 * w, g.1 1 0 * z + g.1 1 1 * w) := rfl

@[simp] theorem sl2Act_one (z w : F) : sl2Act (1 : SpecialLinearGroup (Fin 2) F) z w = (z, w) := by
  simp [sl2Act]

theorem sl2Act_mul (g₁ g₂ : SpecialLinearGroup (Fin 2) F) (z w : F) :
    sl2Act (g₁ * g₂) z w = sl2Act g₁ (sl2Act g₂ z w).1 (sl2Act g₂ z w).2 := by
  simp only [sl2Act, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> dsimp only <;> ring

private theorem pow_five_eq_one_of_cyclotomic {ε : F}
    (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0) : ε ^ 5 = 1 :=
  sub_eq_zero.mp (calc ε ^ 5 - 1 = (ε - 1) * (ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1) := by ring
    _ = 0 := by rw [hε, mul_zero])

/-- First generator $S = \mathrm{diag}(\varepsilon^3, \varepsilon^2) \in \mathrm{SL}_2(F)$ of the
binary icosahedral group, acting as $(z, w) \mapsto (\varepsilon^3 z, \varepsilon^2 w)$. -/
def icosahedralGenS {ε : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0) :
    SpecialLinearGroup (Fin 2) F :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => ε ^ 3
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => ε ^ 2, by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    calc ε ^ 3 * ε ^ 2 - 0 * 0 = ε ^ 5 := by ring
      _ = 1 := pow_five_eq_one_of_cyclotomic hε⟩

/-- Second generator $I = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in \mathrm{SL}_2(F)$
of the binary icosahedral group, acting as $(z, w) \mapsto (-w, z)$. -/
def icosahedralGenI : SpecialLinearGroup (Fin 2) F :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => -1
      | 1, 0 => 1
      | 1, 1 => 0, by
    rw [Matrix.det_fin_two]; simp⟩

/-- Third generator
$U = \frac{1}{s_5} \begin{pmatrix} -(\varepsilon - \varepsilon^4) & \varepsilon^2 - \varepsilon^3 \\
\varepsilon^2 - \varepsilon^3 & \varepsilon - \varepsilon^4 \end{pmatrix} \in \mathrm{SL}_2(F)$
of the binary icosahedral group, where
$\varepsilon^4 + \varepsilon^3 + \varepsilon^2 + \varepsilon + 1 = 0$ and $s_5^2 = 5$. -/
def icosahedralGenU {ε s5 : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (hs5 : s5 ^ 2 = 5) (hs5_ne : s5 ≠ 0) : SpecialLinearGroup (Fin 2) F :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => -((ε - ε ^ 4) / s5)
      | 0, 1 => (ε ^ 2 - ε ^ 3) / s5
      | 1, 0 => (ε ^ 2 - ε ^ 3) / s5
      | 1, 1 => (ε - ε ^ 4) / s5, by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply]
    have hε5 : ε ^ 5 = 1 := pow_five_eq_one_of_cyclotomic hε
    have hε6 : ε ^ 6 = ε := by linear_combination ε * hε5
    have hε8 : ε ^ 8 = ε ^ 3 := by linear_combination ε ^ 3 * hε5
    have hnum : -((ε - ε ^ 4) ^ 2 + (ε ^ 2 - ε ^ 3) ^ 2) = 5 := by
      linear_combination -hε8 - hε6 + 4 * hε5 - hε
    field_simp; linear_combination hnum - hs5⟩

/-- The binary icosahedral subgroup $\mathcal{I} \le \mathrm{SL}_2(F)$ generated by $S, I, U$. -/
def icosahedralSubgroup {ε s5 : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (hs5 : s5 ^ 2 = 5) (hs5_ne : s5 ≠ 0) : Subgroup (SpecialLinearGroup (Fin 2) F) :=
  Subgroup.closure {icosahedralGenS hε, icosahedralGenI, icosahedralGenU hε hs5 hs5_ne}

@[simp] theorem sl2Act_icosahedralGenS {ε : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (z w : F) : sl2Act (icosahedralGenS hε) z w = (ε ^ 3 * z, ε ^ 2 * w) := by
  simp [sl2Act, icosahedralGenS]

@[simp] theorem sl2Act_icosahedralGenI (z w : F) :
    sl2Act (icosahedralGenI : SpecialLinearGroup (Fin 2) F) z w = (-w, z) := by
  simp [sl2Act, icosahedralGenI]

@[simp] theorem sl2Act_icosahedralGenU {ε s5 : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (hs5 : s5 ^ 2 = 5) (hs5_ne : s5 ≠ 0) (z w : F) :
    sl2Act (icosahedralGenU hε hs5 hs5_ne) z w =
      ((-((ε - ε ^ 4) * z) + (ε ^ 2 - ε ^ 3) * w) / s5,
        ((ε ^ 2 - ε ^ 3) * z + (ε - ε ^ 4) * w) / s5) := by
  dsimp only [sl2Act, icosahedralGenU, Matrix.of_apply]
  ext <;> dsimp only <;> ring

private theorem icosahedral_genS_inv {ε : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0) (z w : F) :
    icosahedralF (ε ^ 3 * z) (ε ^ 2 * w) = icosahedralF z w ∧
    icosahedralH (ε ^ 3 * z) (ε ^ 2 * w) = icosahedralH z w ∧
    icosahedralT (ε ^ 3 * z) (ε ^ 2 * w) = icosahedralT z w := by
  have hε5 : ε ^ 5 = 1 := pow_five_eq_one_of_cyclotomic hε
  refine icosahedral_diag_inv ?_ ?_ ?_ z w
  · calc ε ^ 3 * ε ^ 2 = ε ^ 5 := by ring
      _ = 1 := hε5
  · calc (ε ^ 3) ^ 5 = (ε ^ 5) ^ 3 := by ring
      _ = 1 := by rw [hε5, one_pow]
  · calc (ε ^ 2) ^ 5 = (ε ^ 5) ^ 2 := by ring
      _ = 1 := by rw [hε5, one_pow]

private theorem icosahedralF_genI (z w : F) : icosahedralF (-w) z = icosahedralF z w := by
  rw [icosahedralF_def, icosahedralF_def]; ring

private theorem icosahedralH_genI (z w : F) : icosahedralH (-w) z = icosahedralH z w := by
  rw [icosahedralH_def, icosahedralH_def]; ring

private theorem icosahedralT_genI (z w : F) : icosahedralT (-w) z = icosahedralT z w := by
  rw [icosahedralT_def, icosahedralT_def]; ring

private theorem icosahedral_genU_quads {ε : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (z w : F) :
    let σ₅ := -ε + ε ^ 2 + ε ^ 3 - ε ^ 4
    let u := -((ε - ε ^ 4) * z) + (ε ^ 2 - ε ^ 3) * w
    let v := (ε ^ 2 - ε ^ 3) * z + (ε - ε ^ 4) * w
    σ₅ ^ 2 = 5 ∧
    2 * u ^ 2 = -5 * (z ^ 2 + w ^ 2) + σ₅ * (z ^ 2 - 4 * z * w - w ^ 2) ∧
    2 * v ^ 2 = -5 * (z ^ 2 + w ^ 2) - σ₅ * (z ^ 2 - 4 * z * w - w ^ 2) ∧
    2 * u * v = -2 * σ₅ * (z ^ 2 + z * w - w ^ 2) := by
  have hε5 : ε ^ 5 = 1 := pow_five_eq_one_of_cyclotomic hε
  have hε6 : ε ^ 6 = ε := by linear_combination ε * hε5
  have hε7 : ε ^ 7 = ε ^ 2 := by linear_combination ε ^ 2 * hε5
  have hε8 : ε ^ 8 = ε ^ 3 := by linear_combination ε ^ 3 * hε5
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination hε8 - 2 * hε7 - hε6 + 4 * hε5 - hε
  · linear_combination (2 * z ^ 2) * hε8 + (-4 * z * w) * hε7 +
      (4 * z * w + 2 * w ^ 2) * hε6 + (-4 * z ^ 2 - 4 * w ^ 2) * hε5 + (z ^ 2 + w ^ 2) * hε
  · linear_combination (2 * w ^ 2) * hε8 + (4 * z * w) * hε7 +
      (2 * z ^ 2 - 4 * z * w) * hε6 + (-4 * z ^ 2 - 4 * w ^ 2) * hε5 + (z ^ 2 + w ^ 2) * hε
  · linear_combination (-2 * z * w) * hε8 + (-2 * z ^ 2 + 2 * w ^ 2) * hε7 +
      (2 * z ^ 2 + 2 * z * w - 2 * w ^ 2) * hε6

private theorem pow_even_of_sq_eq_five {x : F} (hx : x ^ 2 = 5) (k : ℕ) :
    x ^ (2 * k) = 5 ^ k := by
  rw [pow_mul, hx]

private theorem icosahedralF_genU [CharZero F] {ε s5 : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (hs5 : s5 ^ 2 = 5) (hs5_ne : s5 ≠ 0) (z w : F) :
    icosahedralF ((-((ε - ε ^ 4) * z) + (ε ^ 2 - ε ^ 3) * w) / s5)
      (((ε ^ 2 - ε ^ 3) * z + (ε - ε ^ 4) * w) / s5) = icosahedralF z w := by
  obtain ⟨hσ, hu2, hv2, huv⟩ := icosahedral_genU_quads hε z w
  generalize -ε + ε ^ 2 + ε ^ 3 - ε ^ 4 = σ₅ at hσ hu2 hv2 huv
  generalize hP : z ^ 2 + w ^ 2 = P at hu2 hv2
  generalize hQ : z ^ 2 - 4 * z * w - w ^ 2 = Q at hu2 hv2
  generalize hR : z ^ 2 + z * w - w ^ 2 = R at huv
  have hs12 : s5 ^ 12 = 15625 := by
    have h := pow_even_of_sq_eq_five hs5 6; norm_num at h; exact h
  have hσ4 : σ₅ ^ 4 = 25 := by
    have h := pow_even_of_sq_eq_five hσ 2; norm_num at h; exact h
  set u := -((ε - ε ^ 4) * z) + (ε ^ 2 - ε ^ 3) * w
  set v := (ε ^ 2 - ε ^ 3) * z + (ε - ε ^ 4) * w
  have hnum : (2 * u * v) * ((2 * u ^ 2) ^ 5 +
      11 * (2 * u ^ 2) ^ 2 * (2 * v ^ 2) ^ 2 * (2 * u * v) - (2 * v ^ 2) ^ 5) =
      64 * 15625 * (z * w * (z ^ 10 + 11 * z ^ 5 * w ^ 5 - w ^ 10)) := by
    rw [huv, hu2, hv2]
    calc (-2 * σ₅ * R) * ((-5 * P + σ₅ * Q) ^ 5 +
          11 * (-5 * P + σ₅ * Q) ^ 2 * (-5 * P - σ₅ * Q) ^ 2 * (-2 * σ₅ * R) -
          (-5 * P - σ₅ * Q) ^ 5)
        = -4 * σ₅ ^ 2 * Q * R * (3125 * P ^ 4 + 250 * σ₅ ^ 2 * P ^ 2 * Q ^ 2 + σ₅ ^ 4 * Q ^ 4) +
            44 * σ₅ ^ 2 * R ^ 2 * (25 * P ^ 2 - σ₅ ^ 2 * Q ^ 2) ^ 2 := by ring
      _ = 64 * 15625 * (z * w * (z ^ 10 + 11 * z ^ 5 * w ^ 5 - w ^ 10)) := by
          rw [hσ, hσ4, ← hP, ← hQ, ← hR]; ring
  have huv_alg : (u / s5) * (v / s5) *
      ((u / s5) ^ 10 + 11 * (u / s5) ^ 5 * (v / s5) ^ 5 - (v / s5) ^ 10) =
      ((2 * u * v) * ((2 * u ^ 2) ^ 5 +
        11 * (2 * u ^ 2) ^ 2 * (2 * v ^ 2) ^ 2 * (2 * u * v) - (2 * v ^ 2) ^ 5)) /
        (64 * s5 ^ 12) := by
    clear_value u v
    rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 12 hs5_ne))]; field_simp; ring
  rw [icosahedralF_def, icosahedralF_def, huv_alg, hnum, hs12]
  exact mul_div_cancel_left₀ _ (by norm_num)
private lemma icosahedralH_genU_step1 {R : Type*} [CommRing R] (P Q R₀ σ₅ : R) :
    -((-5 * P + σ₅ * Q) ^ 10 + (-5 * P - σ₅ * Q) ^ 10) +
      228 * (-2 * σ₅ * R₀) ^ 5 * ((-5 * P + σ₅ * Q) ^ 5 - (-5 * P - σ₅ * Q) ^ 5) -
      494 * (-2 * σ₅ * R₀) ^ 10 =
    -2 * (9765625 * P ^ 10 + 17578125 * σ₅ ^ 2 * P ^ 8 * Q ^ 2 +
        3281250 * σ₅ ^ 4 * P ^ 6 * Q ^ 4 + 131250 * σ₅ ^ 6 * P ^ 4 * Q ^ 6 +
        1125 * σ₅ ^ 8 * P ^ 2 * Q ^ 8 + σ₅ ^ 10 * Q ^ 10) -
      14592 * σ₅ ^ 6 * Q * R₀ ^ 5 * (3125 * P ^ 4 + 250 * σ₅ ^ 2 * P ^ 2 * Q ^ 2 +
        σ₅ ^ 4 * Q ^ 4) - 505856 * σ₅ ^ 10 * R₀ ^ 10 := by ring
private lemma icosahedralH_genU_step2 {R : Type*} [CommRing R] (z w : R) :
    let P := z ^ 2 + w ^ 2;
    let Q := z ^ 2 - 4 * z * w - w ^ 2;
    let R₀ := z ^ 2 + z * w - w ^ 2;
    -2 * (9765625 * P ^ 10 + 17578125 * 5 * P ^ 8 * Q ^ 2 +
        3281250 * 25 * P ^ 6 * Q ^ 4 + 131250 * 125 * P ^ 4 * Q ^ 6 +
        1125 * 625 * P ^ 2 * Q ^ 8 + 3125 * Q ^ 10) -
      14592 * 125 * Q * R₀ ^ 5 * (3125 * P ^ 4 + 250 * 5 * P ^ 2 * Q ^ 2 +
        25 * Q ^ 4) - 505856 * 3125 * R₀ ^ 10 =
    1024 * 9765625 * (-(z ^ 20 + w ^ 20) +
      228 * (z ^ 15 * w ^ 5 - z ^ 5 * w ^ 15) - 494 * z ^ 10 * w ^ 10) := by
  dsimp only; ring
private theorem icosahedralH_genU [CharZero F] {ε s5 : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (hs5 : s5 ^ 2 = 5) (hs5_ne : s5 ≠ 0) (z w : F) :
    icosahedralH ((-((ε - ε ^ 4) * z) + (ε ^ 2 - ε ^ 3) * w) / s5)
      (((ε ^ 2 - ε ^ 3) * z + (ε - ε ^ 4) * w) / s5) = icosahedralH z w := by
  obtain ⟨hσ, hu2, hv2, huv⟩ := icosahedral_genU_quads hε z w
  generalize -ε + ε ^ 2 + ε ^ 3 - ε ^ 4 = σ₅ at hσ hu2 hv2 huv
  have hs20 : s5 ^ 20 = 9765625 := by
    have h := pow_even_of_sq_eq_five hs5 10; norm_num at h; exact h
  have hσ_even := pow_even_of_sq_eq_five hσ
  have hσ4 : σ₅ ^ 4 = 25 := by have h := hσ_even 2; norm_num at h; exact h
  have hσ6 : σ₅ ^ 6 = 125 := by have h := hσ_even 3; norm_num at h; exact h
  have hσ8 : σ₅ ^ 8 = 625 := by have h := hσ_even 4; norm_num at h; exact h
  have hσ10 : σ₅ ^ 10 = 3125 := by have h := hσ_even 5; norm_num at h; exact h
  set u := -((ε - ε ^ 4) * z) + (ε ^ 2 - ε ^ 3) * w
  set v := (ε ^ 2 - ε ^ 3) * z + (ε - ε ^ 4) * w
  have hnum : -((2 * u ^ 2) ^ 10 + (2 * v ^ 2) ^ 10) +
      228 * (2 * u * v) ^ 5 * ((2 * u ^ 2) ^ 5 - (2 * v ^ 2) ^ 5) - 494 * (2 * u * v) ^ 10 =
      1024 * 9765625 * (-(z ^ 20 + w ^ 20) +
        228 * (z ^ 15 * w ^ 5 - z ^ 5 * w ^ 15) - 494 * z ^ 10 * w ^ 10) := by
    rw [huv, hu2, hv2, icosahedralH_genU_step1, hσ, hσ4, hσ6, hσ8, hσ10]
    exact icosahedralH_genU_step2 z w
  have huv_alg : -((u / s5) ^ 20 + (v / s5) ^ 20) +
      228 * ((u / s5) ^ 15 * (v / s5) ^ 5 - (u / s5) ^ 5 * (v / s5) ^ 15) -
      494 * (u / s5) ^ 10 * (v / s5) ^ 10 =
      (-((2 * u ^ 2) ^ 10 + (2 * v ^ 2) ^ 10) +
        228 * (2 * u * v) ^ 5 * ((2 * u ^ 2) ^ 5 - (2 * v ^ 2) ^ 5) -
        494 * (2 * u * v) ^ 10) / (1024 * s5 ^ 20) := by
    clear_value u v
    rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 20 hs5_ne))]; field_simp; ring
  rw [icosahedralH_def, icosahedralH_def, huv_alg, hnum, hs20]
  exact mul_div_cancel_left₀ _ (by norm_num)

private lemma icosahedralT_genU_step1 {R : Type*} [CommRing R] (P Q R₀ σ₅ : R) :
    ((-5 * P + σ₅ * Q) ^ 15 + (-5 * P - σ₅ * Q) ^ 15) +
      522 * (-2 * σ₅ * R₀) ^ 5 * ((-5 * P + σ₅ * Q) ^ 10 - (-5 * P - σ₅ * Q) ^ 10) -
      10005 * (-2 * σ₅ * R₀) ^ 10 * ((-5 * P + σ₅ * Q) ^ 5 + (-5 * P - σ₅ * Q) ^ 5) =
    (-61035156250 * P ^ 15 - 256347656250 * σ₅ ^ 2 * P ^ 13 * Q ^ 2 -
        133300781250 * σ₅ ^ 4 * P ^ 11 * Q ^ 4 - 19550781250 * σ₅ ^ 6 * P ^ 9 * Q ^ 6 -
        1005468750 * σ₅ ^ 8 * P ^ 7 * Q ^ 8 - 18768750 * σ₅ ^ 10 * P ^ 5 * Q ^ 10 -
        113750 * σ₅ ^ 12 * P ^ 3 * Q ^ 12 - 150 * σ₅ ^ 14 * P * Q ^ 14) +
      66816 * σ₅ ^ 6 * Q * R₀ ^ 5 * (9765625 * P ^ 9 + 4687500 * σ₅ ^ 2 * P ^ 7 * Q ^ 2 +
        393750 * σ₅ ^ 4 * P ^ 5 * Q ^ 4 + 7500 * σ₅ ^ 6 * P ^ 3 * Q ^ 6 +
        25 * σ₅ ^ 8 * P * Q ^ 8) +
      10245120 * σ₅ ^ 10 * R₀ ^ 10 * (6250 * P ^ 5 + 2500 * σ₅ ^ 2 * P ^ 3 * Q ^ 2 +
        50 * σ₅ ^ 4 * P * Q ^ 4) := by ring
private lemma icosahedralT_genU_step2 {R : Type*} [CommRing R] (z w : R) :
    let P := z ^ 2 + w ^ 2;
    let Q := z ^ 2 - 4 * z * w - w ^ 2;
    let R₀ := z ^ 2 + z * w - w ^ 2;
    (-61035156250 * P ^ 15 - 256347656250 * 5 * P ^ 13 * Q ^ 2 -
        133300781250 * 25 * P ^ 11 * Q ^ 4 - 19550781250 * 125 * P ^ 9 * Q ^ 6 -
        1005468750 * 625 * P ^ 7 * Q ^ 8 - 18768750 * 3125 * P ^ 5 * Q ^ 10 -
        113750 * 15625 * P ^ 3 * Q ^ 12 - 150 * 78125 * P * Q ^ 14) +
      66816 * 125 * Q * R₀ ^ 5 * (9765625 * P ^ 9 + 4687500 * 5 * P ^ 7 * Q ^ 2 +
        393750 * 25 * P ^ 5 * Q ^ 4 + 7500 * 125 * P ^ 3 * Q ^ 6 +
        25 * 625 * P * Q ^ 8) +
      10245120 * 3125 * R₀ ^ 10 * (6250 * P ^ 5 + 2500 * 5 * P ^ 3 * Q ^ 2 +
        50 * 25 * P * Q ^ 4) =
    32768 * 30517578125 *
      ((z ^ 30 + w ^ 30) + 522 * (z ^ 25 * w ^ 5 - z ^ 5 * w ^ 25) -
        10005 * (z ^ 20 * w ^ 10 + z ^ 10 * w ^ 20)) := by
  dsimp only; ring
private theorem icosahedralT_genU [CharZero F] {ε s5 : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (hs5 : s5 ^ 2 = 5) (hs5_ne : s5 ≠ 0) (z w : F) :
    icosahedralT ((-((ε - ε ^ 4) * z) + (ε ^ 2 - ε ^ 3) * w) / s5)
      (((ε ^ 2 - ε ^ 3) * z + (ε - ε ^ 4) * w) / s5) = icosahedralT z w := by
  obtain ⟨hσ, hu2, hv2, huv⟩ := icosahedral_genU_quads hε z w
  generalize -ε + ε ^ 2 + ε ^ 3 - ε ^ 4 = σ₅ at hσ hu2 hv2 huv
  have hs30 : s5 ^ 30 = 30517578125 := by
    have h := pow_even_of_sq_eq_five hs5 15; norm_num at h; exact h
  have hσ_even := pow_even_of_sq_eq_five hσ
  have hσ4 : σ₅ ^ 4 = 25 := by have h := hσ_even 2; norm_num at h; exact h
  have hσ6 : σ₅ ^ 6 = 125 := by have h := hσ_even 3; norm_num at h; exact h
  have hσ8 : σ₅ ^ 8 = 625 := by have h := hσ_even 4; norm_num at h; exact h
  have hσ10 : σ₅ ^ 10 = 3125 := by have h := hσ_even 5; norm_num at h; exact h
  have hσ12 : σ₅ ^ 12 = 15625 := by have h := hσ_even 6; norm_num at h; exact h
  have hσ14 : σ₅ ^ 14 = 78125 := by have h := hσ_even 7; norm_num at h; exact h
  set u := -((ε - ε ^ 4) * z) + (ε ^ 2 - ε ^ 3) * w
  set v := (ε ^ 2 - ε ^ 3) * z + (ε - ε ^ 4) * w
  have hnum : ((2 * u ^ 2) ^ 15 + (2 * v ^ 2) ^ 15) +
      522 * (2 * u * v) ^ 5 * ((2 * u ^ 2) ^ 10 - (2 * v ^ 2) ^ 10) -
      10005 * (2 * u * v) ^ 10 * ((2 * u ^ 2) ^ 5 + (2 * v ^ 2) ^ 5) =
      32768 * 30517578125 *
        ((z ^ 30 + w ^ 30) + 522 * (z ^ 25 * w ^ 5 - z ^ 5 * w ^ 25) -
          10005 * (z ^ 20 * w ^ 10 + z ^ 10 * w ^ 20)) := by
    rw [huv, hu2, hv2, icosahedralT_genU_step1, hσ, hσ4, hσ6, hσ8, hσ10, hσ12, hσ14]
    exact icosahedralT_genU_step2 z w
  have huv_alg : ((u / s5) ^ 30 + (v / s5) ^ 30) +
      522 * ((u / s5) ^ 25 * (v / s5) ^ 5 - (u / s5) ^ 5 * (v / s5) ^ 25) -
      10005 * ((u / s5) ^ 20 * (v / s5) ^ 10 + (u / s5) ^ 10 * (v / s5) ^ 20) =
      (((2 * u ^ 2) ^ 15 + (2 * v ^ 2) ^ 15) +
        522 * (2 * u * v) ^ 5 * ((2 * u ^ 2) ^ 10 - (2 * v ^ 2) ^ 10) -
        10005 * (2 * u * v) ^ 10 * ((2 * u ^ 2) ^ 5 + (2 * v ^ 2) ^ 5)) /
        (32768 * s5 ^ 30) := by
    clear_value u v
    rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 30 hs5_ne))]; field_simp; ring
  rw [icosahedralT_def, icosahedralT_def, huv_alg, hnum, hs30]
  exact mul_div_cancel_left₀ _ (by norm_num)

private theorem invariant_under_icosahedralSubgroup {ε s5 : F}
    (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0) (hs5 : s5 ^ 2 = 5) (hs5_ne : s5 ≠ 0)
    (P : F → F → F)
    (hS : ∀ z w, P (ε ^ 3 * z) (ε ^ 2 * w) = P z w)
    (hI : ∀ z w, P (-w) z = P z w)
    (hU : ∀ z w, P ((-((ε - ε ^ 4) * z) + (ε ^ 2 - ε ^ 3) * w) / s5)
      (((ε ^ 2 - ε ^ 3) * z + (ε - ε ^ 4) * w) / s5) = P z w)
    {g : SpecialLinearGroup (Fin 2) F} (hg : g ∈ icosahedralSubgroup hε hs5 hs5_ne)
    (z w : F) : P (sl2Act g z w).1 (sl2Act g z w).2 = P z w := by
  revert z w
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · intro x hx z w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · rw [sl2Act_icosahedralGenS]; exact hS z w
    · rw [sl2Act_icosahedralGenI]; exact hI z w
    · rw [sl2Act_icosahedralGenU]; exact hU z w
  · intro z w; simp
  · intro x y _ _ ihx ihy z w
    rw [sl2Act_mul, ihx, ihy]
  · intro x _ ihx z w
    have h1 := ihx (sl2Act x⁻¹ z w).1 (sl2Act x⁻¹ z w).2
    rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one] at h1
    exact h1.symm

/-- Invariance of Klein's vertex form $f(z, w)$ under the binary icosahedral subgroup
$\mathcal{I} \le \mathrm{SL}_2(F)$. -/
theorem icosahedralF_sl2Act_mem [CharZero F] {ε s5 : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (hs5 : s5 ^ 2 = 5) (hs5_ne : s5 ≠ 0) {g : SpecialLinearGroup (Fin 2) F}
    (hg : g ∈ icosahedralSubgroup hε hs5 hs5_ne) (z w : F) :
    icosahedralF (sl2Act g z w).1 (sl2Act g z w).2 = icosahedralF z w :=
  invariant_under_icosahedralSubgroup hε hs5 hs5_ne icosahedralF
    (fun z w ↦ (icosahedral_genS_inv hε z w).1) icosahedralF_genI
    (icosahedralF_genU hε hs5 hs5_ne) hg z w

/-- Invariance of Klein's face-center form $H(z, w)$ under the binary icosahedral subgroup
$\mathcal{I} \le \mathrm{SL}_2(F)$. -/
theorem icosahedralH_sl2Act_mem [CharZero F] {ε s5 : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (hs5 : s5 ^ 2 = 5) (hs5_ne : s5 ≠ 0) {g : SpecialLinearGroup (Fin 2) F}
    (hg : g ∈ icosahedralSubgroup hε hs5 hs5_ne) (z w : F) :
    icosahedralH (sl2Act g z w).1 (sl2Act g z w).2 = icosahedralH z w :=
  invariant_under_icosahedralSubgroup hε hs5 hs5_ne icosahedralH
    (fun z w ↦ (icosahedral_genS_inv hε z w).2.1) icosahedralH_genI
    (icosahedralH_genU hε hs5 hs5_ne) hg z w

/-- Invariance of Klein's edge-midpoint form $T(z, w)$ under the binary icosahedral subgroup
$\mathcal{I} \le \mathrm{SL}_2(F)$. -/
theorem icosahedralT_sl2Act_mem [CharZero F] {ε s5 : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (hs5 : s5 ^ 2 = 5) (hs5_ne : s5 ≠ 0) {g : SpecialLinearGroup (Fin 2) F}
    (hg : g ∈ icosahedralSubgroup hε hs5 hs5_ne) (z w : F) :
    icosahedralT (sl2Act g z w).1 (sl2Act g z w).2 = icosahedralT z w :=
  invariant_under_icosahedralSubgroup hε hs5 hs5_ne icosahedralT
    (fun z w ↦ (icosahedral_genS_inv hε z w).2.2) icosahedralT_genI
    (icosahedralT_genU hε hs5 hs5_ne) hg z w

/-- Invariance of the icosahedral parameter $J(z, w)$ under the binary icosahedral subgroup
$\mathcal{I} \le \mathrm{SL}_2(F)$. -/
theorem icosahedralJ_sl2Act_mem [CharZero F] {ε s5 : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (hs5 : s5 ^ 2 = 5) (hs5_ne : s5 ≠ 0) {g : SpecialLinearGroup (Fin 2) F}
    (hg : g ∈ icosahedralSubgroup hε hs5 hs5_ne) (z w : F) :
    icosahedralJ (sl2Act g z w).1 (sl2Act g z w).2 = icosahedralJ z w := by
  rw [icosahedralJ_def, icosahedralH_sl2Act_mem hε hs5 hs5_ne hg,
    icosahedralF_sl2Act_mem hε hs5 hs5_ne hg, icosahedralJ_def]

private theorem sl2Act_icosahedralGenS_pow {ε : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (n : ℕ) (z w : F) :
    sl2Act (icosahedralGenS hε ^ n) z w = (ε ^ (3 * n) * z, ε ^ (2 * n) * w) := by
  induction n generalizing z w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', sl2Act_mul, sl2Act_icosahedralGenS, ih]
    ext <;> dsimp only <;> ring

/-- Action of $S^\nu$ on the base octahedral form $t = t_0$ produces the $\nu$-th conjugate
$t_\nu(z, w)$ for all $\nu \in \mathrm{Fin}\,5$. -/
theorem octahedralT_sl2Act_genS_pow {ε : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (ν : Fin 5) (z w : F) :
    let p := sl2Act (icosahedralGenS hε ^ ν.val) z w
    octahedralT p.1 p.2 = octahedralTConj ε ν z w := by
  dsimp only; rw [sl2Act_icosahedralGenS_pow]
  exact (octahedralTConj_eq_octahedralT_mul (pow_five_eq_one_of_cyclotomic hε) ν z w).symm

/-- Table 1 boundary point $J = \infty$ at $(z, w) = (0, 1)$: $f(0, 1) = 0$. -/
theorem icosahedralF_zero_one : icosahedralF (0 : F) 1 = 0 := icosahedralF_zero_left 1

/-- Table 1 boundary point $J = \infty$ at $(z, w) = (0, 1)$: $H(0, 1) = -1$. -/
theorem icosahedralH_zero_one : icosahedralH (0 : F) 1 = -1 := by simp

/-- Table 1 boundary point $J = 0$ at $(z, w) = (1, 0)$: $f(1, 0) = 0$. -/
theorem icosahedralF_one_zero : icosahedralF (1 : F) 0 = 0 := icosahedralF_zero_right 1

/-- Table 1 boundary point $J = 0$ at $(z, w) = (1, 0)$: $H(1, 0) = -1$. -/
theorem icosahedralH_one_zero : icosahedralH (1 : F) 0 = -1 := by simp

/-- Table 1 boundary point $J = 1$ at $Y_1 = -\zeta_{20}$ where $\zeta_{20}^{10} = -1$:
$T_1(-\zeta_{20}) = 0$. -/
theorem icosahedralT₁_neg_root_ten_eq_zero {ζ₂₀ : F} (hζ : ζ₂₀ ^ 10 = -1) :
    icosahedralT₁ (-ζ₂₀) = 0 := by
  have hy10 : (-ζ₂₀) ^ 10 = -1 := by calc (-ζ₂₀) ^ 10 = ζ₂₀ ^ 10 := by ring
    _ = -1 := hζ
  rw [icosahedralT₁_eq]
  calc ((-ζ₂₀) ^ 30 + 1) + 522 * ((-ζ₂₀) ^ 25 - (-ζ₂₀) ^ 5) -
        10005 * ((-ζ₂₀) ^ 20 + (-ζ₂₀) ^ 10)
      = (((-ζ₂₀) ^ 10) ^ 3 + 1) + 522 * (((-ζ₂₀) ^ 10) ^ 2 * (-ζ₂₀) ^ 5 - (-ζ₂₀) ^ 5) -
          10005 * (((-ζ₂₀) ^ 10) ^ 2 + (-ζ₂₀) ^ 10) := by ring
    _ = 0 := by rw [hy10]; ring

/-- Table 1 boundary point $J = 1$ at $Y_1 = -\zeta_{20}$ where $\zeta_{20}^{10} = -1$:
$q(-\zeta_{20}) = 1$ in characteristic zero. -/
theorem icosahedralQ_neg_root_ten_eq_one [CharZero F] {ζ₂₀ : F} (hζ : ζ₂₀ ^ 10 = -1) :
    icosahedralQ (-ζ₂₀) = 1 := by
  have hy10 : (-ζ₂₀) ^ 10 = -1 := by calc (-ζ₂₀) ^ 10 = ζ₂₀ ^ 10 := by ring
    _ = -1 := hζ
  have hy_ne : -ζ₂₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by positivity)] at hy10; norm_num at hy10
  have hf_ne : icosahedralF₁ (-ζ₂₀) ≠ 0 := by
    rw [icosahedralF₁_eq]; refine mul_ne_zero hy_ne fun h0 ↦ ?_
    have h11 : 11 * (-ζ₂₀) ^ 5 = 2 := by linear_combination h0 - hy10
    have h121 : (11 * (-ζ₂₀) ^ 5) ^ 2 = 4 := by rw [h11]; norm_num
    have h125 : (125 : F) = 0 := by
      calc (125 : F) = 121 * (-(-ζ₂₀) ^ 10) + 4 := by rw [hy10]; ring
        _ = -(11 * (-ζ₂₀) ^ 5) ^ 2 + 4 := by ring
        _ = 0 := by rw [h121]; ring
    norm_num at h125
  have hsyz := icosahedralT₁_sq (-ζ₂₀)
  rw [icosahedralT₁_neg_root_ten_eq_zero hζ, zero_pow (by positivity)] at hsyz
  have hH3 : icosahedralH₁ (-ζ₂₀) ^ 3 = 1728 * icosahedralF₁ (-ζ₂₀) ^ 5 := by
    linear_combination hsyz
  rw [icosahedralQ_eq, hH3, div_self]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 5 hf_ne)

/-- The inhomogeneous polynomial $f_1(X) = X (X^{10} + 11 X^5 - 1)$ over any commutative ring. -/
noncomputable def icosahedralFPoly {R : Type*} [CommRing R] : R[X] :=
  X * (X ^ 10 + C 11 * X ^ 5 - 1)

/-- The inhomogeneous polynomial $H_1(X) = -(X^{20} + 1) + 228 (X^{15} - X^5) - 494 X^{10}$ over
any commutative ring. -/
noncomputable def icosahedralHPoly {R : Type*} [CommRing R] : R[X] :=
  -(X ^ 20 + 1) + C 228 * (X ^ 15 - X ^ 5) - C 494 * X ^ 10

/-- The degree-$60$ icosahedral polynomial $H_1(X)^3 - 1728 J f_1(X)^5$ over any commutative
ring. -/
noncomputable def icosahedralPoly {R : Type*} [CommRing R] (J : R) : R[X] :=
  icosahedralHPoly ^ 3 - C (1728 * J) * icosahedralFPoly ^ 5

@[simp] theorem eval_icosahedralFPoly {R : Type*} [CommRing R] (Y : R) :
    icosahedralFPoly.eval Y = icosahedralF₁ Y := by
  simp [icosahedralFPoly, icosahedralF₁_eq]

@[simp] theorem eval_icosahedralHPoly {R : Type*} [CommRing R] (Y : R) :
    icosahedralHPoly.eval Y = icosahedralH₁ Y := by
  simp [icosahedralHPoly, icosahedralH₁_eq]

@[simp] theorem eval_icosahedralPoly {R : Type*} [CommRing R] (J Y : R) :
    (icosahedralPoly J).eval Y = icosahedralH₁ Y ^ 3 - 1728 * J * icosahedralF₁ Y ^ 5 := by
  simp [icosahedralPoly]

/-- `icosahedralPoly J` has natural degree at most $60$. -/
theorem natDegree_icosahedralPoly_le {R : Type*} [CommRing R] (J : R) :
    (icosahedralPoly J).natDegree ≤ 60 := by
  rw [icosahedralPoly, icosahedralHPoly, icosahedralFPoly]; compute_degree!

/-- The $X^{60}$ coefficient of `icosahedralPoly J` equals $-1$ for every $J \in R$. -/
theorem coeff_icosahedralPoly_60 {R : Type*} [CommRing R] (J : R) :
    (icosahedralPoly J).coeff 60 = -1 := by
  by_cases hnt : Nontrivial R
  · have hH_deg : icosahedralHPoly (R := R).natDegree ≤ 20 := by
      rw [icosahedralHPoly]; compute_degree!
    have hH_c20 : icosahedralHPoly (R := R).coeff 20 = -1 := by
      rw [icosahedralHPoly]
      simp only [coeff_sub, coeff_neg, coeff_add, coeff_X_pow, coeff_one, coeff_C_mul]
      norm_num
    have hH_nat : icosahedralHPoly (R := R).natDegree = 20 :=
      le_antisymm hH_deg
        (le_natDegree_of_ne_zero (by rw [hH_c20]; exact neg_ne_zero.mpr one_ne_zero))
    have hH3 : (icosahedralHPoly (R := R) ^ 3).coeff 60 = -1 := by
      have h := coeff_pow_mul_natDegree (icosahedralHPoly (R := R)) 3
      rw [hH_nat] at h
      rw [show (60 : ℕ) = 3 * 20 by norm_num, h, Polynomial.leadingCoeff, hH_nat, hH_c20]; norm_num
    have hF5_deg : (icosahedralFPoly (R := R) ^ 5).natDegree ≤ 55 := by
      have hF_deg : icosahedralFPoly (R := R).natDegree ≤ 11 := by
        rw [icosahedralFPoly]; compute_degree!
      exact natDegree_pow_le.trans (by omega)
    have hF5_c60 : (icosahedralFPoly (R := R) ^ 5).coeff 60 = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF5_deg (by omega))
    rw [icosahedralPoly, coeff_sub, coeff_C_mul, hH3, hF5_c60, mul_zero, sub_zero]
  · rw [not_nontrivial_iff_subsingleton] at hnt; exact Subsingleton.elim _ _

/-- Over any nontrivial commutative ring, `icosahedralPoly J` has exact degree $60$ and is
nonzero for every $J \in R$. -/
theorem natDegree_icosahedralPoly {R : Type*} [CommRing R] [Nontrivial R] (J : R) :
    (icosahedralPoly J).natDegree = 60 :=
  le_antisymm (natDegree_icosahedralPoly_le J)
    (le_natDegree_of_ne_zero (by rw [coeff_icosahedralPoly_60]; exact neg_ne_zero.mpr one_ne_zero))

theorem icosahedralPoly_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (J : R) :
    icosahedralPoly J ≠ 0 := fun h0 ↦ by
  have hc := congr_arg (fun p ↦ p.coeff 60) h0
  rw [coeff_icosahedralPoly_60, coeff_zero] at hc
  exact neg_ne_zero.mpr one_ne_zero hc

/-- Characterization of $q(Y) = J$ for nonzero $J$ in characteristic zero:
$q(Y) = J \iff f_1(Y) \neq 0 \wedge (\mathrm{icosahedralPoly}\, J).\mathrm{eval}\, Y = 0$. -/
theorem icosahedralQ_eq_iff_of_ne_zero [CharZero F] {Y J : F} (hJ : J ≠ 0) :
    icosahedralQ Y = J ↔ icosahedralF₁ Y ≠ 0 ∧ (icosahedralPoly J).eval Y = 0 := by
  rw [icosahedralQ_eq, eval_icosahedralPoly]
  constructor
  · intro hq
    have hden : 1728 * icosahedralF₁ Y ^ 5 ≠ 0 := fun h0 ↦ by
      rw [h0, div_zero] at hq; exact hJ hq.symm
    have hf : icosahedralF₁ Y ≠ 0 := fun hf0 ↦
      hden (by rw [hf0, zero_pow (by positivity), mul_zero])
    rw [div_eq_iff hden] at hq
    exact ⟨hf, by linear_combination hq⟩
  · rintro ⟨hf, hev⟩
    have hden : 1728 * icosahedralF₁ Y ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hf)
    rw [div_eq_iff hden]; linear_combination hev

/-- Characterization of $q(Y) = J$ whenever $f_1(Y) \neq 0$ (valid for all $J$, including
$J = 0$). -/
theorem icosahedralQ_eq_iff_of_icosahedralF₁_ne_zero [CharZero F] {Y J : F}
    (hf : icosahedralF₁ Y ≠ 0) :
    icosahedralQ Y = J ↔ (icosahedralPoly J).eval Y = 0 := by
  have hden : 1728 * icosahedralF₁ Y ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hf)
  rw [icosahedralQ_eq, eval_icosahedralPoly, div_eq_iff hden, sub_eq_zero]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

end IcosahedralGroupAndEquation

/-! ### 4. Eulerian-Icosahedral Bridge and Second Form of the Solution -/

section EulerianBridgeAndSecondForm

/-- Under the Eulerian specialization $\alpha = -z w^2$, $\beta = z^3 w$, $\gamma = -(z^5 - w^5)$,
the quadratic coefficient $\alpha^4 + \alpha \beta \gamma - \beta^3$ of Heymann's central
quadratic equation vanishes identically over any commutative ring. -/
theorem eulerian_alpha_beta_gamma_coeff_sq_eq_zero {R : Type*} [CommRing R] (z w : R) :
    let α := -z * w ^ 2
    let β := z ^ 3 * w
    let γ := -(z ^ 5 - w ^ 5)
    α ^ 4 + α * β * γ - β ^ 3 = 0 := by
  dsimp only; ring

/-- The second form of the solution $y_\nu = -\frac{6 s f_1(Y) + 2 t_\nu(Y, 1) \sqrt{3 r f_1(Y)}}
{t_\nu(Y, 1)^2 - 3 f_1(Y)}$ (`\label{mag_for}`, `\label{mag_for2}`) expressed rationally in
`wrwf` $= -\frac{T_1(Y)}{24 \kappa f_1(Y)^2}$. -/
def icosahedralRootFormula {F : Type*} [Field F] (s wrwf Y ε : F) (ν : Fin 5) : F :=
  -(6 * s * icosahedralF₁ Y + 2 * octahedralT₁Conj ε ν Y * wrwf) /
    (octahedralT₁Conj ε ν Y ^ 2 - 3 * icosahedralF₁ Y)

theorem icosahedralRootFormula_def {F : Type*} [Field F] (s wrwf Y ε : F) (ν : Fin 5) :
    icosahedralRootFormula s wrwf Y ε ν =
      -(6 * s * icosahedralF₁ Y + 2 * octahedralT₁Conj ε ν Y * wrwf) /
        (octahedralT₁Conj ε ν Y ^ 2 - 3 * icosahedralF₁ Y) := rfl

@[simp] theorem map_icosahedralRootFormula {F K : Type*} [Field F] [Field K]
    (φ : F →+* K) (s wrwf Y ε : F) (ν : Fin 5) :
    φ (icosahedralRootFormula s wrwf Y ε ν) =
      icosahedralRootFormula (φ s) (φ wrwf) (φ Y) (φ ε) ν := by
  simp [icosahedralRootFormula, map_ofNat]

section BridgeField

universe u

variable {F : Type u} [Field F] [CharZero F]

/-- Under the Eulerian-icosahedral specialization with $f(z, w) \neq 0$,
$r = \frac{w^4 (7 z^5 + w^5)^2}{12 f(z, w)}$ and
$s = \frac{z^3 (-z^{10} + 39 z^5 w^5 + 26 w^{10})}{6 f(z, w)}$ satisfy Heymann's linear
relation $12 \alpha r + 6 \beta s - \gamma = 0$. -/
theorem eulerian_icosahedral_linear_rel {z w : F} (hf : icosahedralF z w ≠ 0) :
    let α := -z * w ^ 2
    let β := z ^ 3 * w
    let γ := -(z ^ 5 - w ^ 5)
    let r := w ^ 4 * (7 * z ^ 5 + w ^ 5) ^ 2 / (12 * icosahedralF z w)
    let s := z ^ 3 * (-z ^ 10 + 39 * z ^ 5 * w ^ 5 + 26 * w ^ 10) / (6 * icosahedralF z w)
    12 * α * r + 6 * β * s - γ = 0 := by
  dsimp only; field_simp [hf]; rw [icosahedralF_def]; ring

/-- Under the Eulerian-icosahedral specialization with $f(z, w) \neq 0$,
$r = \frac{w^4 (7 z^5 + w^5)^2}{12 f(z, w)}$ solves Heymann's central quadratic equation. -/
theorem eulerian_icosahedral_quadratic_rel {z w : F} (hf : icosahedralF z w ≠ 0) :
    let α := -z * w ^ 2
    let β := z ^ 3 * w
    let γ := -(z ^ 5 - w ^ 5)
    let r := w ^ 4 * (7 * z ^ 5 + w ^ 5) ^ 2 / (12 * icosahedralF z w)
    (α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
      (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
      (α * γ - 8 * β ^ 2) ^ 2 = 0 := by
  dsimp only; field_simp [hf]; rw [icosahedralF_def]; ring

/-- Under the Eulerian-icosahedral specialization with $f(z, w) \neq 0$ and
$z^5 + 3 w^5 \neq 0$, Heymann's icosahedral parameter `heymannJ α β γ r s` equals
`icosahedralJ z w`. -/
theorem heymannJ_eulerian_icosahedral {z w : F} (hf : icosahedralF z w ≠ 0)
    (hzw : z ^ 5 + 3 * w ^ 5 ≠ 0) :
    let α := -z * w ^ 2
    let β := z ^ 3 * w
    let γ := -(z ^ 5 - w ^ 5)
    let r := w ^ 4 * (7 * z ^ 5 + w ^ 5) ^ 2 / (12 * icosahedralF z w)
    let s := z ^ 3 * (-z ^ 10 + 39 * z ^ 5 * w ^ 5 + 26 * w ^ 10) / (6 * icosahedralF z w)
    heymannJ α β γ r s = icosahedralJ z w := by
  dsimp only
  have hzw0 : z * w ≠ 0 := fun h0 ↦ hf (by rw [icosahedralF_def, h0, zero_mul])
  have hD : 12 * ((-z * w ^ 2) * (-(z ^ 5 - w ^ 5)) - (z ^ 3 * w) ^ 2) *
      (w ^ 4 * (7 * z ^ 5 + w ^ 5) ^ 2 / (12 * icosahedralF z w)) - (-(z ^ 5 - w ^ 5)) ^ 2 =
      -z ^ 6 * w * (z ^ 5 + 3 * w ^ 5) ^ 3 / icosahedralF z w := by
    field_simp [hf]; rw [icosahedralF_def]; ring
  have hsr : (z ^ 3 * (-z ^ 10 + 39 * z ^ 5 * w ^ 5 + 26 * w ^ 10) /
      (6 * icosahedralF z w)) ^ 2 -
      w ^ 4 * (7 * z ^ 5 + w ^ 5) ^ 2 / (12 * icosahedralF z w) =
      -(z * (z ^ 5 + 3 * w ^ 5) * icosahedralH z w) / (36 * icosahedralF z w ^ 2) := by
    field_simp [hf]; rw [icosahedralF_def, icosahedralH_def]; ring
  have hD_ne : -z ^ 6 * w * (z ^ 5 + 3 * w ^ 5) ^ 3 / icosahedralF z w ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 6
      (left_ne_zero_of_mul hzw0))) (right_ne_zero_of_mul hzw0)) (pow_ne_zero 3 hzw)) hf
  have hdenJ : 1728 * icosahedralF z w ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hf)
  rw [heymannJ_eq, hD, hsr, icosahedralJ_def, div_eq_div_iff hD_ne hdenJ]
  field_simp [hf]; ring

private theorem cyclotomic_pow_of_lt_five {ε : F} (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k < 5) :
    (ε ^ k) ^ 4 + (ε ^ k) ^ 3 + (ε ^ k) ^ 2 + (ε ^ k) + 1 = 0 := by
  have hε5 : ε ^ 5 = 1 := pow_five_eq_one_of_cyclotomic hε
  have hk_ne : ε ^ k ≠ 1 := fun h1 ↦ by
    have hε1 : ε = 1 := by
      interval_cases k
      · simpa using h1
      · calc ε = ε ^ 5 * ε := by rw [hε5, one_mul]
          _ = (ε ^ 2) ^ 3 := by ring
          _ = 1 := by rw [h1, one_pow]
      · calc ε = (ε ^ 5) ^ 2 * ε := by rw [hε5, one_pow, one_mul]
          _ = (ε ^ 3) ^ 2 * ε ^ 5 := by ring
          _ = 1 := by rw [h1, hε5, one_pow, mul_one]
      · calc ε = (ε ^ 5) ^ 4 * ε := by rw [hε5, one_pow, one_mul]
          _ = (ε ^ 4) ^ 4 * ε ^ 5 := by ring
          _ = 1 := by rw [h1, hε5, one_pow, mul_one]
    rw [hε1] at hε; norm_num at hε
  apply mul_left_cancel₀ (sub_ne_zero.mpr hk_ne)
  calc (ε ^ k - 1) * ((ε ^ k) ^ 4 + (ε ^ k) ^ 3 + (ε ^ k) ^ 2 + ε ^ k + 1)
      = (ε ^ k) ^ 5 - 1 := by ring
    _ = (ε ^ 5) ^ k - 1 := by rw [← pow_mul, mul_comm k 5, pow_mul]
    _ = 0 := by rw [hε5, one_pow, sub_self]
    _ = (ε ^ k - 1) * 0 := by rw [mul_zero]

omit [CharZero F] in
private theorem icosahedralH₁_factor_cyclotomic {ζ : F}
    (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (x : F) :
    icosahedralH₁ x =
      ((1 + ζ + ζ ^ 2) * x ^ 6 + 2 * (1 + ζ) * x ^ 5 - 5 * x ^ 4 +
        5 * ζ ^ 4 * x ^ 2 - 2 * (1 + ζ + ζ ^ 2) * x + (1 + ζ)) *
      ((-1 - ζ ^ 3) * x ^ 14 + (-2 - 2 * ζ ^ 2) * x ^ 13 +
        (-1 - ζ - 6 * ζ ^ 3) * x ^ 12 + (-32 - 12 * ζ ^ 2 - 12 * ζ ^ 3) * x ^ 11 +
        (-11 * ζ - 30 * ζ ^ 2 - 11 * ζ ^ 3) * x ^ 10 +
        (24 - 10 * ζ - 10 * ζ ^ 2 + 24 * ζ ^ 3) * x ^ 9 +
        (-2 - 40 * ζ - 2 * ζ ^ 2) * x ^ 8 + (-36 - 36 * ζ - 16 * ζ ^ 3) * x ^ 7 +
        (38 - 2 * ζ ^ 2 - 2 * ζ ^ 3) * x ^ 6 + (34 * ζ + 10 * ζ ^ 2 + 34 * ζ ^ 3) * x ^ 5 +
        (-19 - 30 * ζ - 30 * ζ ^ 2 - 19 * ζ ^ 3) * x ^ 4 + (12 - 20 * ζ + 12 * ζ ^ 2) * x ^ 3 +
        (1 + ζ + 6 * ζ ^ 3) * x ^ 2 + (2 + 2 * ζ ^ 2 + 2 * ζ ^ 3) * x + (ζ + ζ ^ 3)) := by
  rw [icosahedralH₁_eq]
  linear_combination
    ((4 * x ^ 19 + 24 * x ^ 17 + 59 * x ^ 16 + 42 * x ^ 15 - 49 * x ^ 14 + 160 * x ^ 13 -
        39 * x ^ 12 - 224 * x ^ 11 - 237 * x ^ 10 - 2 * x ^ 9 - 190 * x ^ 8 + 168 * x ^ 7 -
        37 * x ^ 6 - 256 * x ^ 5 + 43 * x ^ 4 - 10 * x ^ 3 + 3 * x ^ 2 - 2 * x - 1) +
      (x ^ 20 + 6 * x ^ 18 + 12 * x ^ 17 + 11 * x ^ 16 - 36 * x ^ 15 + 5 * x ^ 14 -
        56 * x ^ 13 - 117 * x ^ 12 - 56 * x ^ 11 + 257 * x ^ 10 + 180 * x ^ 9 - 48 * x ^ 8 -
        126 * x ^ 7 + 67 * x ^ 6 + 122 * x ^ 5 - 5 * x ^ 4 + 22 * x ^ 3 - x ^ 2 + 2 * x) * ζ +
      (-5 * x ^ 16 + 10 * x ^ 15 - 30 * x ^ 14 + 95 * x ^ 12 + 170 * x ^ 11 + 10 * x ^ 10 -
        80 * x ^ 9 + 120 * x ^ 7 + 55 * x ^ 6 - 60 * x ^ 5 + 30 * x ^ 4 + 5 * x ^ 2) * ζ ^ 2 +
      (5 * x ^ 16 + 30 * x ^ 14 + 60 * x ^ 13 + 55 * x ^ 12 - 120 * x ^ 11 + 80 * x ^ 9 +
        10 * x ^ 8 - 170 * x ^ 7 + 95 * x ^ 6 - 30 * x ^ 4 - 10 * x ^ 3 - 5 * x ^ 2) * ζ ^ 3) *
      hζ

/-- Injectivity of the five octahedral conjugates $\nu \mapsto t_\nu(Y, 1)$ whenever
$\varepsilon^4 + \varepsilon^3 + \varepsilon^2 + \varepsilon + 1 = 0$ and $H_1(Y) \neq 0$. -/
theorem octahedralT₁Conj_injective {ε Y : F}
    (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0) (hH : icosahedralH₁ Y ≠ 0) :
    Function.Injective (fun ν : Fin 5 ↦ octahedralT₁Conj ε ν Y) := by
  have hε5 : ε ^ 5 = 1 := pow_five_eq_one_of_cyclotomic hε
  have hε_ne : ε ≠ 0 := by rintro rfl; simp at hε
  intro ν₁ ν₂ heq; by_contra hne
  have hval_ne : ν₁.val ≠ ν₂.val := fun h ↦ hne (Fin.ext h)
  let k : ℕ := (ν₂.val + 5 - ν₁.val) % 5
  have hk_lt : k < 5 := Nat.mod_lt _ (by norm_num)
  have hk_pos : 1 ≤ k := by
    have hk0 : k ≠ 0 := fun h0 ↦ by have := Nat.dvd_of_mod_eq_zero h0; omega
    omega
  have hζ_cyc := cyclotomic_pow_of_lt_five hε hk_pos hk_lt
  have hk_shift : ε ^ (ν₁.val + k) = ε ^ ν₂.val := by
    have hmod : (ν₁.val + k) % 5 = ν₂.val := by dsimp only [k]; omega
    calc ε ^ (ν₁.val + k) = (ε ^ 5) ^ ((ν₁.val + k) / 5) * ε ^ ((ν₁.val + k) % 5) := by
          rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      _ = ε ^ ν₂.val := by rw [hε5, one_pow, one_mul, hmod]
  set x : F := ε ^ ν₁.val * Y
  have hscale : ∀ (m : ℕ) (z : F),
      octahedralT₁Conj ε ⟨m % 5, Nat.mod_lt m (by norm_num)⟩ z =
        ε ^ (2 * m) * octahedralT₁ (ε ^ m * z) := fun m z ↦ by
    have hu5 : (ε ^ m) ^ 5 = 1 := by rw [← pow_mul, mul_comm m 5, pow_mul, hε5, one_pow]
    have hmod_pow : ∀ c : ℕ, ε ^ (c * (m % 5)) = (ε ^ m) ^ c := fun c ↦ by
      have hdiv := Nat.div_add_mod m 5
      calc ε ^ (c * (m % 5))
          = (ε ^ 5) ^ (c * (m / 5)) * ε ^ (c * (m % 5)) := by rw [hε5, one_pow, one_mul]
        _ = ε ^ (c * m) := by
          rw [← pow_mul, ← pow_add,
            show 5 * (c * (m / 5)) + c * (m % 5) = c * (5 * (m / 5) + m % 5) by ring, hdiv]
        _ = (ε ^ m) ^ c := by rw [← pow_mul, mul_comm m c]
    have hmod1 : ε ^ (m % 5) = ε ^ m := by simpa using hmod_pow 1
    rw [octahedralT₁Conj_def, octahedralTConj_def, octahedralT₁_eq, hmod_pow 3, hmod_pow 2,
      hmod1, hmod_pow 4, show ε ^ (2 * m) = (ε ^ m) ^ 2 by rw [← pow_mul, mul_comm m 2]]
    generalize ε ^ m = u at hu5
    linear_combination (-u ^ 3 * z ^ 6 - 2 * u ^ 2 * z ^ 5 + 5 * u * z ^ 4) * hu5
  have ht1 : octahedralT₁Conj ε ν₁ Y = ε ^ (2 * ν₁.val) * octahedralT₁ x := by
    have h1 := hscale ν₁.val Y
    rwa [show (⟨ν₁.val % 5, Nat.mod_lt ν₁.val (by norm_num)⟩ : Fin 5) = ν₁ from
      Fin.ext (Nat.mod_eq_of_lt ν₁.isLt)] at h1
  have ht2 : octahedralT₁Conj ε ν₂ Y =
      ε ^ (2 * ν₁.val) * ((ε ^ k) ^ 2 * octahedralT₁ (ε ^ k * x)) := by
    have h2 := hscale ν₂.val Y
    rw [show (⟨ν₂.val % 5, Nat.mod_lt ν₂.val (by norm_num)⟩ : Fin 5) = ν₂ from
      Fin.ext (Nat.mod_eq_of_lt ν₂.isLt)] at h2
    have hζx : ε ^ k * x = ε ^ ν₂.val * Y := by
      dsimp only [x]; rw [← mul_assoc, ← pow_add, add_comm k, hk_shift]
    have hζ2 : ε ^ (2 * ν₁.val) * (ε ^ k) ^ 2 = ε ^ (2 * ν₂.val) := by
      calc ε ^ (2 * ν₁.val) * (ε ^ k) ^ 2 = (ε ^ (ν₁.val + k)) ^ 2 := by ring
        _ = ε ^ (2 * ν₂.val) := by rw [hk_shift]; ring
    rw [h2, hζx, ← hζ2, mul_assoc]
  change octahedralT₁Conj ε ν₁ Y = octahedralT₁Conj ε ν₂ Y at heq
  rw [ht1, ht2] at heq
  have hdvd_eq : octahedralT₁ x - (ε ^ k) ^ 2 * octahedralT₁ (ε ^ k * x) = 0 :=
    sub_eq_zero.mpr (mul_left_cancel₀ (pow_ne_zero _ hε_ne) heq)
  generalize hζ_def : ε ^ k = ζ at hζ_cyc hdvd_eq
  have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ by rw [h1] at hζ_cyc; norm_num at hζ_cyc
  have hζ5 : ζ ^ 5 = 1 := pow_five_eq_one_of_cyclotomic hζ_cyc
  have hfac_diff : octahedralT₁ x - ζ ^ 2 * octahedralT₁ (ζ * x) =
      (1 - ζ) * ((1 + ζ + ζ ^ 2) * x ^ 6 + 2 * (1 + ζ) * x ^ 5 - 5 * x ^ 4 +
        5 * ζ ^ 4 * x ^ 2 - 2 * (1 + ζ + ζ ^ 2) * x + (1 + ζ)) := by
    rw [octahedralT₁_eq, octahedralT₁_eq]
    have hζ6 : ζ ^ 6 = ζ := by linear_combination ζ * hζ5
    have hζ7 : ζ ^ 7 = ζ ^ 2 := by linear_combination ζ ^ 2 * hζ5
    have hζ8 : ζ ^ 8 = ζ ^ 3 := by linear_combination ζ ^ 3 * hζ5
    linear_combination (-x ^ 6) * hζ8 + (-2 * x ^ 5) * hζ7 + (5 * x ^ 4) * hζ6 + (5 * x ^ 2) * hζ5
  rw [hfac_diff] at hdvd_eq
  have hg0 := (mul_eq_zero.mp hdvd_eq).resolve_left (sub_ne_zero.mpr hζ_ne1.symm)
  have hHx0 : icosahedralH₁ x = 0 := by rw [icosahedralH₁_factor_cyclotomic hζ_cyc x, hg0, zero_mul]
  have hHY_eq : icosahedralH₁ x = icosahedralH₁ Y := by
    dsimp only [x]; rw [icosahedralH₁_eq, icosahedralH₁_eq]
    have h5 : (ε ^ ν₁.val) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hε5, one_pow]
    calc -((ε ^ ν₁.val * Y) ^ 20 + 1) +
          228 * ((ε ^ ν₁.val * Y) ^ 15 - (ε ^ ν₁.val * Y) ^ 5) - 494 * (ε ^ ν₁.val * Y) ^ 10
        = -(((ε ^ ν₁.val) ^ 5) ^ 4 * Y ^ 20 + 1) +
            228 * (((ε ^ ν₁.val) ^ 5) ^ 3 * Y ^ 15 - (ε ^ ν₁.val) ^ 5 * Y ^ 5) -
            494 * ((ε ^ ν₁.val) ^ 5) ^ 2 * Y ^ 10 := by ring
      _ = -(Y ^ 20 + 1) + 228 * (Y ^ 15 - Y ^ 5) - 494 * Y ^ 10 := by rw [h5]; ring
  exact hH (hHY_eq.symm.trans hHx0)

private theorem prod_X_sub_C_eq_of_monic_of_natDegree_eq_five
    {E : Type*} [Field E] {r : Fin 5 → E} (hr : Function.Injective r)
    {P : E[X]} (hP_mon : P.Monic) (hP_deg : P.natDegree = 5)
    (hroot : ∀ ν : Fin 5, P.eval (r ν) = 0) :
    ∏ ν : Fin 5, (X - C (r ν)) = P := by
  rcases Fintype.prod_dvd_of_isRelPrime
      (fun i j hij ↦ (pairwise_coprime_X_sub_C hr hij).isRelPrime)
      (fun ν ↦ dvd_iff_isRoot.mpr (hroot ν)) with ⟨u, hu_eq⟩
  have hu_ne : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu_eq; exact hP_mon.ne_zero hu_eq
  have hu_deg : u.natDegree = 0 := by
    have h := hP_deg
    rw [hu_eq, natDegree_mul (monic_prod_X_sub_C r univ).ne_zero hu_ne] at h; simp at h; omega
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hu_deg
  have hc1 : c = 1 := by
    have hlc := congr_arg leadingCoeff hu_eq
    rwa [hP_mon.leadingCoeff, leadingCoeff_mul, (monic_prod_X_sub_C r univ).leadingCoeff,
      leadingCoeff_C, one_mul, eq_comm] at hlc
  subst hc1; rw [C_1, mul_one] at hu_eq; exact hu_eq.symm

/-- Factorization of $X^5 - 10 f_1(Y) X^3 + 45 f_1(Y)^2 X - T_1(Y)$ over the five octahedral
conjugates $t_\nu(Y, 1)$ whenever
$\varepsilon^4 + \varepsilon^3 + \varepsilon^2 + \varepsilon + 1 = 0$ and $H_1(Y) \neq 0$. -/
theorem prod_X_sub_C_octahedralTConj {ε Y : F}
    (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0) (hH : icosahedralH₁ Y ≠ 0) :
    ∏ ν : Fin 5, (X - C (octahedralT₁Conj ε ν Y)) =
      X ^ 5 - C (10 * icosahedralF₁ Y) * X ^ 3 +
        C (45 * icosahedralF₁ Y ^ 2) * X - C (icosahedralT₁ Y) := by
  set P : F[X] := X ^ 5 - C (10 * icosahedralF₁ Y) * X ^ 3 +
    C (45 * icosahedralF₁ Y ^ 2) * X - C (icosahedralT₁ Y)
  have hP_mon : P.Monic :=
    (show P = X ^ 5 + (-C (10 * icosahedralF₁ Y) * X ^ 3 +
      C (45 * icosahedralF₁ Y ^ 2) * X - C (icosahedralT₁ Y)) by dsimp only [P]; ring) ▸
      monic_X_pow_add (by compute_degree!)
  refine prod_X_sub_C_eq_of_monic_of_natDegree_eq_five (octahedralT₁Conj_injective hε hH)
    hP_mon (by dsimp only [P]; compute_degree!) fun ν ↦ ?_
  dsimp only [P]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  have hsyz := octahedralT₁Conj_syzygy (pow_five_eq_one_of_cyclotomic hε) ν Y
  linear_combination hsyz

private theorem exists_field_ext_sq (r : F) :
    ∃ (E : Type u) (_ : Field E) (_ : CharZero E) (_ : Algebra F E) (w : E),
      w ^ 2 = algebraMap F E r := by
  classical
  by_cases hsq : IsSquare r
  · rcases hsq with ⟨w, rfl⟩; exact ⟨F, inferInstance, inferInstance, Algebra.id F, w, by simp [sq]⟩
  · set P : F[X] := X ^ 2 - C r
    have hP_deg : P.natDegree = 2 := by dsimp only [P]; compute_degree!
    have hP_irr : Irreducible P := by
      refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun A B hAB ↦ ?_⟩
      have hA0 : A ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hAB; rw [hAB] at hP_deg; simp at hP_deg
      have hB0 : B ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hAB; rw [hAB] at hP_deg; simp at hP_deg
      have hdeg_sum : A.natDegree + B.natDegree = 2 := by
        rw [← natDegree_mul hA0 hB0, ← hAB, hP_deg]
      by_cases hA_deg : A.natDegree = 0
      · left; obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hA_deg
        exact isUnit_C.mpr (Ne.isUnit (fun hc0 ↦ hA0 (by rw [hc0, C_0])))
      · by_cases hB_deg : B.natDegree = 0
        · right; obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hB_deg
          exact isUnit_C.mpr (Ne.isUnit (fun hc0 ↦ hB0 (by rw [hc0, C_0])))
        · exfalso
          have hA1 : A.natDegree = 1 := by omega
          have hA_eq : A = C (A.coeff 1) * X + C (A.coeff 0) :=
            eq_X_add_C_of_natDegree_le_one (by omega)
          have ha1_ne : A.coeff 1 ≠ 0 := by rw [← hA1]; exact leadingCoeff_ne_zero.mpr hA0
          have hA_root : A.eval (-(A.coeff 0) / A.coeff 1) = 0 := by
            rw [hA_eq]; simp [mul_div_cancel₀ _ ha1_ne]
          have hP_root := congr_arg (fun q ↦ q.eval (-(A.coeff 0) / A.coeff 1)) hAB
          dsimp only [P] at hP_root
          simp only [eval_sub, eval_pow, eval_X, eval_C, eval_mul, hA_root, zero_mul] at hP_root
          exact hsq ⟨-(A.coeff 0) / A.coeff 1, by linear_combination -hP_root⟩
    have hfact : Fact (Irreducible P) := ⟨hP_irr⟩
    let E : Type u := AdjoinRoot P
    have hroot_eq : AdjoinRoot.root P ^ 2 = algebraMap F E r := by
      have h0 : aeval (AdjoinRoot.root P) P = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      dsimp only [P] at h0; simp only [map_sub, map_pow, aeval_X, aeval_C] at h0
      exact sub_eq_zero.mp h0
    exact ⟨E, inferInstance, charZero_of_injective_algebraMap (algebraMap F E).injective,
      inferInstance, AdjoinRoot.root P, hroot_eq⟩

private theorem icosahedralBridgeScalars
    {E : Type*} [Field E] [CharZero E] {ε α β γ r Y : E}
    (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (hqua : (α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
      (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
      (α * γ - 8 * β ^ 2) ^ 2 = 0)
    (hβ : β ≠ 0) (hr : r ≠ 0) (hD : 12 * (α * γ - β ^ 2) * r - γ ^ 2 ≠ 0)
    (hsr : ((γ - 12 * α * r) / (6 * β)) ^ 2 ≠ r)
    (hJ1 : heymannJ α β γ r ((γ - 12 * α * r) / (6 * β)) ≠ 1)
    (hY : icosahedralQ Y = heymannJ α β γ r ((γ - 12 * α * r) / (6 * β))) :
    let s := (γ - 12 * α * r) / (6 * β)
    let κ := heymannKappa α β r s
    let wrwf := -icosahedralT₁ Y / (24 * κ * icosahedralF₁ Y ^ 2)
    icosahedralF₁ Y ≠ 0 ∧ icosahedralH₁ Y ≠ 0 ∧ heymannKappa α β r s ≠ 0 ∧
      (∀ ν : Fin 5, octahedralT₁Conj ε ν Y ^ 2 - 3 * icosahedralF₁ Y ≠ 0) ∧
      wrwf ^ 2 = 3 * r * icosahedralF₁ Y := by
  dsimp only
  set s := (γ - 12 * α * r) / (6 * β); set J := heymannJ α β γ r s
  set κ := heymannKappa α β r s; set f := icosahedralF₁ Y
  set H := icosahedralH₁ Y; set T := icosahedralT₁ Y; set wrwf := -T / (24 * κ * f ^ 2)
  have hε5 : ε ^ 5 = 1 := pow_five_eq_one_of_cyclotomic hε
  have hJ_ne0 : J ≠ 0 := by
    dsimp only [J]; rw [heymannJ_eq]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) hβ) (pow_ne_zero 3 (sub_ne_zero.mpr hsr))) hD
  have hf_ne : f ≠ 0 := fun hf0 ↦ hJ_ne0 (hY.symm.trans (by
    dsimp only [f] at hf0; rw [icosahedralQ_eq, hf0, zero_pow (by positivity), mul_zero, div_zero]))
  have hH_ne : H ≠ 0 := fun hH0 ↦ hJ_ne0 (hY.symm.trans (by
    dsimp only [H] at hH0; rw [icosahedralQ_eq, hH0, zero_pow (by positivity), zero_div]))
  have hksq : κ ^ 2 * r = 1 - J := heymannKappa_sq_mul hqua hβ hr hD
  have hκ_ne : κ ≠ 0 := fun hκ0 ↦ by
    rw [hκ0, zero_pow (by positivity), zero_mul] at hksq; exact hJ1 (sub_eq_zero.mp hksq.symm).symm
  have h1728f5 : 1728 * f ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hf_ne)
  have hH3 : H ^ 3 = 1728 * J * f ^ 5 := by
    have hq := hY; rw [icosahedralQ_eq, div_eq_iff h1728f5] at hq
    change H ^ 3 = J * (1728 * f ^ 5) at hq; linear_combination hq
  have hTsq : T ^ 2 = 1728 * (1 - J) * f ^ 5 := by
    have hsyz : T ^ 2 = 1728 * f ^ 5 - H ^ 3 := icosahedralT₁_sq Y
    rw [hH3] at hsyz; linear_combination hsyz
  have hwrwf_sq : wrwf ^ 2 = 3 * r * f := by
    have hden_ne : 24 * κ * f ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hκ_ne) (pow_ne_zero 2 hf_ne)
    calc wrwf ^ 2 = T ^ 2 / (24 * κ * f ^ 2) ^ 2 := by dsimp only [wrwf]; rw [div_pow, neg_sq]
      _ = (1728 * (κ ^ 2 * r) * f ^ 5) / (576 * κ ^ 2 * f ^ 4) := by rw [hTsq, hksq]; ring
      _ = 3 * r * f := by field_simp; norm_num
  have hden_t : ∀ ν : Fin 5, octahedralT₁Conj ε ν Y ^ 2 - 3 * f ≠ 0 := fun ν ht0 ↦ by
    set tν := octahedralT₁Conj ε ν Y; have htν_sq : tν ^ 2 = 3 * f := sub_eq_zero.mp ht0
    have hsyz := octahedralT₁Conj_syzygy hε5 ν Y
    change tν * (tν ^ 4 - 10 * tν ^ 2 * f + 45 * f ^ 2) = T at hsyz
    have hT_eq : T = 24 * tν * f ^ 2 := by
      calc T = tν * ((tν ^ 2) ^ 2 - 10 * tν ^ 2 * f + 45 * f ^ 2) := by linear_combination -hsyz
        _ = 24 * tν * f ^ 2 := by rw [htν_sq]; ring
    have hTsq2 : T ^ 2 = 1728 * f ^ 5 := by
      calc T ^ 2 = 576 * tν ^ 2 * f ^ 4 := by rw [hT_eq]; ring
        _ = 1728 * f ^ 5 := by rw [htν_sq]; ring
    rw [hTsq] at hTsq2
    have h1J : 1 - J = 1 := mul_right_cancel₀ h1728f5 (by linear_combination hTsq2)
    exact hJ_ne0 (by linear_combination -h1J)
  exact ⟨hf_ne, hH_ne, hκ_ne, hden_t, hwrwf_sq⟩

private theorem eta1_poly_eval_identity {E : Type*} [Field E] [CharZero E] (σ T tν : E)
    (htp : tν + σ ≠ 0) (h8T : 8 * σ ^ 5 + 3 * T ≠ 0) :
    (2 * σ / (tν + σ)) ^ 5 - 10 * (16 * σ ^ 5) / (8 * σ ^ 5 + 3 * T) *
      (2 * σ / (tν + σ)) ^ 2 +
      15 * (16 * σ ^ 5) / (8 * σ ^ 5 + 3 * T) * (2 * σ / (tν + σ)) -
      6 * (16 * σ ^ 5) / (8 * σ ^ 5 + 3 * T) =
    (-96 * σ ^ 5 * (tν ^ 5 - 10 / 3 * tν ^ 3 * σ ^ 2 + 5 * tν * σ ^ 4 - T)) /
      ((tν + σ) ^ 5 * (8 * σ ^ 5 + 3 * T)) := by
  set A : E := tν + σ; set D : E := 8 * σ ^ 5 + 3 * T
  have hA : A ≠ 0 := htp; have hD : D ≠ 0 := h8T
  field_simp [hA, hD]
  dsimp only [A, D]
  ring

/-- Main algebraic bridge theorem (`\label{mag_for}`, `\label{mag_for2}`): over any field $F$ of
characteristic zero containing a primitive fifth root of unity $\varepsilon$, given any root
$r \in F$ of Heymann's central quadratic equation with $\beta \neq 0$, $r \neq 0$,
$D = 12 (\alpha \gamma - \beta^2) r - \gamma^2 \neq 0$, $s = (\gamma - 12 \alpha r) / (6 \beta)$,
$s^2 \neq r$, and $J = \mathrm{heymannJ}\,\alpha\,\beta\,\gamma\,r\,s \neq 1$, and any solution
$Y \in F$ to the icosahedral equation $q(Y) = J$:
1. $f_1(Y) \neq 0$ and $t_\nu(Y, 1)^2 - 3 f_1(Y) \neq 0$ for all $\nu \in \mathrm{Fin}\,5$;
2. $\mathrm{wrwf} := -T_1(Y) / (24 \kappa f_1(Y)^2) \in F$ satisfies $\mathrm{wrwf}^2 = 3 r f_1(Y)$;
3. the five roots `icosahedralRootFormula s wrwf Y ε ν` ($\nu \in \mathrm{Fin}\,5$) factor the
   principal quintic $X^5 + 5 \alpha X^2 + 5 \beta X + \gamma$ in $F[X]$. -/
theorem prod_X_sub_C_icosahedralRootFormula {ε α β γ r Y : F}
    (hε : ε ^ 4 + ε ^ 3 + ε ^ 2 + ε + 1 = 0)
    (hqua : (α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
      (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
      (α * γ - 8 * β ^ 2) ^ 2 = 0)
    (hβ : β ≠ 0) (hr : r ≠ 0) (hD : 12 * (α * γ - β ^ 2) * r - γ ^ 2 ≠ 0)
    (hsr : ((γ - 12 * α * r) / (6 * β)) ^ 2 ≠ r)
    (hJ1 : heymannJ α β γ r ((γ - 12 * α * r) / (6 * β)) ≠ 1)
    (hY : icosahedralQ Y = heymannJ α β γ r ((γ - 12 * α * r) / (6 * β))) :
    let s := (γ - 12 * α * r) / (6 * β)
    let κ := heymannKappa α β r s
    let wrwf := -icosahedralT₁ Y / (24 * κ * icosahedralF₁ Y ^ 2)
    icosahedralF₁ Y ≠ 0 ∧
      (∀ ν : Fin 5, octahedralT₁Conj ε ν Y ^ 2 - 3 * icosahedralF₁ Y ≠ 0) ∧
      wrwf ^ 2 = 3 * r * icosahedralF₁ Y ∧
      ∏ ν : Fin 5, (X - C (icosahedralRootFormula s wrwf Y ε ν)) = principalQuintic α β γ := by
  dsimp only
  obtain ⟨hf_ne, _, _, hden_t, hwrwf_sq⟩ := icosahedralBridgeScalars hε hqua hβ hr hD hsr hJ1 hY
  refine ⟨hf_ne, hden_t, hwrwf_sq, ?_⟩
  obtain ⟨E, instFieldE, instCharZeroE, instAlgE, w_r, hw_r⟩ := exists_field_ext_sq r
  let φ : F →+* E := algebraMap F E
  have hεE : φ ε ^ 4 + φ ε ^ 3 + φ ε ^ 2 + φ ε + 1 = 0 := by
    simpa [map_ofNat] using congr_arg φ hε
  have hquaE : (φ α ^ 4 + φ α * φ β * φ γ - φ β ^ 3) * (12 * φ r) ^ 2 -
      (2 * φ α ^ 3 * φ γ + 11 * φ α ^ 2 * φ β ^ 2 + φ β * φ γ ^ 2) * (12 * φ r) +
      (φ α * φ γ - 8 * φ β ^ 2) ^ 2 = 0 := by
    simpa [map_ofNat] using congr_arg φ hqua
  have hβE : φ β ≠ 0 := (map_ne_zero φ).mpr hβ
  have hrE : φ r ≠ 0 := (map_ne_zero φ).mpr hr
  have hDE : 12 * (φ α * φ γ - φ β ^ 2) * φ r - φ γ ^ 2 ≠ 0 := by
    simpa [map_ofNat] using (map_ne_zero φ).mpr hD
  have hsrE : ((φ γ - 12 * φ α * φ r) / (6 * φ β)) ^ 2 ≠ φ r := by
    simpa [map_ofNat, sub_ne_zero] using (map_ne_zero φ).mpr (sub_ne_zero.mpr hsr)
  have hJ1E : heymannJ (φ α) (φ β) (φ γ) (φ r) ((φ γ - 12 * φ α * φ r) / (6 * φ β)) ≠ 1 := by
    have h0 := (map_ne_zero φ).mpr (sub_ne_zero.mpr hJ1)
    rw [heymannJ_def] at h0 ⊢
    simpa [map_ofNat, sub_ne_zero] using h0
  have hYE : icosahedralQ (φ Y) =
      heymannJ (φ α) (φ β) (φ γ) (φ r) ((φ γ - 12 * φ α * φ r) / (6 * φ β)) := by
    have h0 := congr_arg φ hY
    rw [heymannJ_def] at h0 ⊢
    simpa [map_ofNat] using h0
  obtain ⟨hfE, hHE, hκE, hdenE, hwrwfE⟩ :=
    icosahedralBridgeScalars hεE hquaE hβE hrE hDE hsrE hJ1E hYE
  set s := (φ γ - 12 * φ α * φ r) / (6 * φ β); set κ := heymannKappa (φ α) (φ β) (φ r) s
  set f := icosahedralF₁ (φ Y); set T := icosahedralT₁ (φ Y); set wrwf := -T / (24 * κ * f ^ 2)
  have hε5 : φ ε ^ 5 = 1 := pow_five_eq_one_of_cyclotomic hεE
  have hw_r_ne : w_r ≠ 0 := fun h0 ↦ hrE (by rw [← hw_r, h0, zero_pow (by positivity)])
  set σ : E := -wrwf / w_r
  have hσ_sq : σ ^ 2 = 3 * f := by
    calc σ ^ 2 = wrwf ^ 2 / w_r ^ 2 := by dsimp only [σ]; rw [div_pow, neg_sq]
      _ = (3 * φ r * f) / φ r := by rw [hwrwfE, hw_r]
      _ = 3 * f := by field_simp
  have hσ_ne : σ ≠ 0 := fun h0 ↦ mul_ne_zero (by norm_num : (3 : E) ≠ 0) hfE
    (by rw [← hσ_sq, h0, zero_pow (by positivity)])
  have ht_plus_σ : ∀ ν : Fin 5, octahedralT₁Conj (φ ε) ν (φ Y) + σ ≠ 0 := fun ν h0 ↦
    hdenE ν (by rw [eq_neg_of_add_eq_zero_left h0, neg_sq, hσ_sq, sub_self])
  set p : E := (s + w_r) / 2; set q : E := (s - w_r) / 2
  set h₁ : E := heymannH1OfRS (φ α) (φ β) s w_r; set h₂ : E := heymannH2OfRS (φ α) (φ β) s w_r
  have hh_sum : h₁ + h₂ = 1 := heymannH1OfRS_add_heymannH2OfRS hquaE hβE hrE hDE hw_r
  obtain ⟨hh₁_ne, hh₂_ne, hα_rec, hβ_rec, hγ_rec⟩ :=
    heymann_converse_recovery hquaE hβE hrE hDE hw_r hsrE
  have hh_sub : h₁ - h₂ = κ * w_r :=
    heymannH1OfRS_sub_heymannH2OfRS hw_r (heymann_denom_prod_ne_zero hquaE hβE hrE hDE hw_r)
  have hwσ : w_r * σ = -wrwf := mul_div_cancel₀ _ hw_r_ne
  have h8σ5 : 8 * σ ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hσ_ne)
  have hκw : κ * w_r = 3 * T / (8 * σ ^ 5) := by
    rw [eq_div_iff h8σ5]
    calc κ * w_r * (8 * σ ^ 5) = 8 * (σ ^ 2) ^ 2 * κ * (w_r * σ) := by ring
      _ = 3 * (24 * κ * f ^ 2 * (T / (24 * κ * f ^ 2))) := by
          rw [hσ_sq, hwσ]; dsimp only [wrwf]; ring
      _ = 3 * T := by rw [mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) hκE)
          (pow_ne_zero 2 hfE))]
  have hh₁_eq : h₁ = (8 * σ ^ 5 + 3 * T) / (16 * σ ^ 5) := by
    have h2h1 : 2 * h₁ = (8 * σ ^ 5 + 3 * T) / (8 * σ ^ 5) := by
      rw [show 2 * h₁ = (h₁ + h₂) + (h₁ - h₂) by ring, hh_sum, hh_sub, hκw]; field_simp
    rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 5 hσ_ne))]
    have h2h1' : 2 * h₁ * (8 * σ ^ 5) = 8 * σ ^ 5 + 3 * T := by rw [h2h1, div_mul_cancel₀ _ h8σ5]
    linear_combination h2h1'
  have h8T : 8 * σ ^ 5 + 3 * T ≠ 0 := fun h0 ↦ hh₁_ne (by
    rw [show heymannH1OfRS (φ α) (φ β) ((φ γ - 12 * φ α * φ r) / (6 * φ β)) w_r = h₁ from rfl,
      hh₁_eq, h0, zero_div])
  set η₁ : Fin 5 → E := fun ν ↦ 2 * σ / (octahedralT₁Conj (φ ε) ν (φ Y) + σ)
  have hη₁_inj : Function.Injective η₁ := fun i j hij ↦ by
    dsimp only [η₁] at hij; rw [div_eq_div_iff (ht_plus_σ i) (ht_plus_σ j)] at hij
    exact octahedralT₁Conj_injective hεE hHE (add_right_cancel
      (mul_left_cancel₀ (mul_ne_zero (by norm_num) hσ_ne) hij.symm))
  set f₁Poly : E[X] := X ^ 5 - C (10 / h₁) * X ^ 2 + C (15 / h₁) * X - C (6 / h₁)
  have hf₁_mon : f₁Poly.Monic :=
    (show f₁Poly = X ^ 5 + (-C (10 / h₁) * X ^ 2 + C (15 / h₁) * X - C (6 / h₁)) by
      dsimp only [f₁Poly]; ring) ▸ monic_X_pow_add (by compute_degree!)
  have hprod_η₁ : ∏ ν : Fin 5, (X - C (η₁ ν)) = f₁Poly := by
    refine prod_X_sub_C_eq_of_monic_of_natDegree_eq_five hη₁_inj hf₁_mon
      (by dsimp only [f₁Poly]; compute_degree!) fun ν ↦ ?_
    dsimp only [f₁Poly, η₁]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    set tν := octahedralT₁Conj (φ ε) ν (φ Y)
    have hsyz := octahedralT₁Conj_syzygy hε5 ν (φ Y)
    change tν * (tν ^ 4 - 10 * tν ^ 2 * f + 45 * f ^ 2) = T at hsyz
    have hT_σ : T = tν ^ 5 - 10 / 3 * tν ^ 3 * σ ^ 2 + 5 * tν * σ ^ 4 := by
      rw [← hsyz, show f = σ ^ 2 / 3 by rw [hσ_sq]; ring]; ring
    rw [hh₁_eq, div_div_eq_mul_div, div_div_eq_mul_div, div_div_eq_mul_div,
      eta1_poly_eval_identity σ T tν (ht_plus_σ ν) h8T, ← hT_σ, sub_self, mul_zero, zero_div]
  have hprod_y := (prod_X_sub_C_heymann_roots (p := p) (q := q) hh_sum hh₁_ne hh₂_ne hprod_η₁).2
  dsimp only at hprod_y; rw [hα_rec, hβ_rec, hγ_rec] at hprod_y
  have hy_eq : ∀ ν : Fin 5,
      p * η₁ ν + q * (η₁ ν / (η₁ ν - 1)) = icosahedralRootFormula s wrwf (φ Y) (φ ε) ν := fun ν ↦ by
    dsimp only [p, q, η₁]; set tν := octahedralT₁Conj (φ ε) ν (φ Y)
    have htp : tν + σ ≠ 0 := ht_plus_σ ν; have hden : tν ^ 2 - 3 * f ≠ 0 := hdenE ν
    have htm : tν - σ ≠ 0 := fun h0 ↦ hden (by rw [sub_eq_zero.mp h0, hσ_sq, sub_self])
    have hη₂ : 2 * σ / (tν + σ) / (2 * σ / (tν + σ) - 1) = -2 * σ / (tν - σ) := by
      rw [div_sub_one htp, div_div_div_cancel_right₀ htp,
        div_eq_div_iff (fun h0 ↦ htm (by linear_combination -h0)) htm]; ring
    rw [hη₂, icosahedralRootFormula_def, eq_div_iff hden]
    field_simp [htp, htm, hden]
    rw [← hσ_sq]
    linear_combination -2 * (tν ^ 2 - σ ^ 2) * s * hσ_sq + 2 * tν * (tν ^ 2 - σ ^ 2) * hwσ
  simp_rw [hy_eq] at hprod_y
  apply Polynomial.map_injective φ φ.injective
  rw [Polynomial.map_prod, map_principalQuintic]
  convert hprod_y using 2 with ν
  dsimp only [s, κ, wrwf, T, f]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_icosahedralRootFormula,
    map_icosahedralT₁, map_icosahedralF₁, map_div₀, map_sub, map_neg, map_mul, map_pow, map_ofNat]
  rw [heymannKappa_def, heymannKappa_def]
  simp only [map_div₀, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
end BridgeField
end EulerianBridgeAndSecondForm
end Papers.arxiv_2102_01019

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang-An Nguyen, "The
   $\mathfrak{gl}_2$-Skein Module of Lens Spaces via the Torus and Solid Torus",
   arXiv:2110.14618, https://arxiv.org/abs/2110.14618. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14618.Defs

/-!
# Action of the Torus $\mathfrak{gl}_2$-Skein Algebra on the Solid Torus

This module formalizes the boundary action of the torus $\mathfrak{gl}_2$-skein algebra
$G_t(\mathbb{T})$ on the solid-torus $\mathfrak{gl}_2$-skein module $G_t(S^1 \times \mathbb{D})$
from Hoang-An Nguyen, *The $\mathfrak{gl}_2$-Skein Module of Lens Spaces via the Torus and Solid
Torus* (`arXiv:2110.14618`, Sections 2.2–2.3 and Section 3), over an arbitrary commutative ring
$R$ with a unit $t \in R^\times$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_14618.projection_action`:
  $\pi(A * B) = A \cdot \pi(B)$.
- `Papers.arxiv_2110_14618.tbasis_gcd_one`, `Papers.arxiv_2110_14618.tbasis_gcd_two`,
  `Papers.arxiv_2110_14618.tbasis_gcd_ge_three`:
  recursive $T$-basis formulas on $G_t(\mathbb{T})$.
- `Papers.arxiv_2110_14618.qw18_frohman_gelca`, `Papers.arxiv_2110_14618.qw18_switch`,
  `Papers.arxiv_2110_14618.qw18_revorien`, `Papers.arxiv_2110_14618.qw18_wedge_combine`,
  `Papers.arxiv_2110_14618.qw18_zero_guys`:
  the Queffelec–Wedrich presentation relations of $G_t(\mathbb{T})$.
- `Papers.arxiv_2110_14618.solid_torus_wedge_mul`,
  `Papers.arxiv_2110_14618.solid_torus_core_mul_of_mul_nonneg`,
  `Papers.arxiv_2110_14618.solid_torus_revorien`:
  multiplication and orientation-reversal relations in $G_t(S^1 \times \mathbb{D})$.
- `Papers.arxiv_2110_14618.projX_zero_right`, `Papers.arxiv_2110_14618.projY_eq`,
  `Papers.arxiv_2110_14618.projY_zero_right`, `Papers.arxiv_2110_14618.projX_zero_left`,
  `Papers.arxiv_2110_14618.projX_one_left`, `Papers.arxiv_2110_14618.projX_neg_one_left`,
  `Papers.arxiv_2110_14618.projX_rec_pos_all`, `Papers.arxiv_2110_14618.projX_rec_neg_all`,
  `Papers.arxiv_2110_14618.projX_rec`, `Papers.arxiv_2110_14618.projX_rec_pos_mul`,
  `Papers.arxiv_2110_14618.projX_rec_neg_mul`:
  explicit projection formulas and recursions for $x_{m,n}$ and $y_{r,s}$.
- `Papers.arxiv_2110_14618.longitudinalSubmodule`,
  `Papers.arxiv_2110_14618.longitudinal_smul_eq_proj_mul`:
  action of purely longitudinal torus skeins by multiplication in $G_t(S^1 \times \mathbb{D})$.
- `Papers.arxiv_2110_14618.action_curve_chebCore_mul_wedge`,
  `Papers.arxiv_2110_14618.action_wedge_chebCore_mul_wedge`,
  `Papers.arxiv_2110_14618.torus_action_solid_torus`:
  explicit action formulas of $(m, n)_T$ and $\wedge^{(m, n)}$ on $(k)_T * \wedge^{(l)}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.14618`):
- Section 2.2, Lemma `` (`main.tex:745-752`): `projection_action`.
- Section 2.3, Equations ``, ``, ``, ``,
  ``, `` (`main.tex:773-798`): `tbasis_*`, `qw18_*`.
- Section 2.3, Equations `` and `` (`main.tex:810-826`):
  `solid_torus_wedge_mul`, `solid_torus_core_mul_of_mul_nonneg`, `solid_torus_revorien`.
- Section 3.1, Lemmas ``, ``, ``, ``
  (`main.tex:836-1065`): `projY_eq`, `projX_zero_left`, `projX_one_left`, `projX_neg_one_left`,
  `projX_rec*`.
- Section 3.2, Lemma `` and Theorem `` (``,
  `main.tex:308-319`, `1067-1149`): `longitudinalSubmodule`, `longitudinal_smul_eq_proj_mul`,
  `action_curve_chebCore_mul_wedge`, `action_wedge_chebCore_mul_wedge`,
  `torus_action_solid_torus`.

## Formalization Notes

Equation `` (`main.tex:813`) states $(n) * (m) = (n + m)$ without a sign
restriction; together with $(n) * \wedge^{(-n)} = (-n)$ (``), it holds precisely
when $m$ and $n$ have the same sign ($0 \le m n$), as recorded in
`solid_torus_core_mul_of_mul_nonneg`.
-/

public section

namespace Papers.arxiv_2110_14618

open KnotTheory

/-! ### 1. Projection Action and Queffelec–Wedrich Presentation Relations -/

section TorusAndSolidTorusRelations

variable (R : Type*) [CommRing R] (t : Rˣ)

/-- Left $G_t(\mathbb{T})$-equivariance of the solid-torus projection map:
$\pi(A * B) = A \cdot \pi(B)$ for all $A, B \in G_t(\mathbb{T})$. -/
theorem projection_action (A B : GL2TorusSkein R t) :
    GL2SolidTorusSkein.proj R t (A * B) = A • GL2SolidTorusSkein.proj R t B :=
  GL2SolidTorusSkein.proj_mul R t A B

/-- On any primitive slope $\gcd(m, n) = 1$, the $T$-basis curve $(m, n)_T$ coincides with the
standard curve $(m, n)$. -/
theorem tbasis_gcd_one {m n : ℤ} (h : Int.gcd m n = 1) :
    GL2TorusSkein.curve R t m n = GL2TorusSkein.stdCurve R t m n :=
  (GL2TorusSkein.stdCurve_of_gcd_one R t h).symm

/-- For $\gcd(m, n) = 2$, the $T$-basis curve satisfies
$(m, n)_T = (m, n) - 2 \wedge^{(m/2, n/2)}$. -/
theorem tbasis_gcd_two {m n : ℤ} (h : Int.gcd m n = 2) :
    GL2TorusSkein.curve R t m n =
      GL2TorusSkein.stdCurve R t m n - (2 : R) • GL2TorusSkein.wedge R t (m / 2) (n / 2) := by
  have hm2 : (2 : ℤ) ∣ m := by simpa [h] using Int.gcd_dvd_left (a := m) (b := n)
  have hn2 : (2 : ℤ) ∣ n := by simpa [h] using Int.gcd_dvd_right (a := m) (b := n)
  have hm : 2 * (m / 2) = m := Int.mul_ediv_cancel' hm2
  have hn : 2 * (n / 2) = n := Int.mul_ediv_cancel' hn2
  rw [GL2TorusSkein.stdCurve_def, h]
  simp only [Nat.cast_ofNat, sq]
  have htwo := GL2TorusSkein.curve_two_smul R t (m / 2) (n / 2)
  rwa [hm, hn] at htwo

/-- For $\gcd(m, n) = d \ge 3$ with $(m, n) = (da, db)$, the $T$-basis curve satisfies the
Chebyshev recursion
$(m, n)_T = (m - a, n - b)_T * (a, b) - (m - 2a, n - 2b)_T * \wedge^{(a, b)}$. -/
theorem tbasis_gcd_ge_three {m n a b : ℤ} {d : ℕ} (hd : 3 ≤ d)
    (hgcd : Int.gcd m n = d) (hm : m = (d : ℤ) * a) (hn : n = (d : ℤ) * b) :
    GL2TorusSkein.curve R t m n =
      GL2TorusSkein.curve R t (m - a) (n - b) * GL2TorusSkein.stdCurve R t a b -
        GL2TorusSkein.curve R t (m - 2 * a) (n - 2 * b) * GL2TorusSkein.wedge R t a b := by
  have hd0 : d ≠ 0 := by omega
  have hab : Int.gcd a b = 1 := by
    have hmul : d * Int.gcd a b = d := by
      simpa [hm, hn, Int.gcd_mul_left, Int.natAbs_natCast] using hgcd
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) (by simpa using hmul)
  rw [GL2TorusSkein.stdCurve_of_gcd_one R t hab, hm, hn]
  have hrec := GL2TorusSkein.curve_add_two_smul R t ((d : ℤ) - 2) a b
  have h1 : ((d : ℤ) - 2 + 2) * a = (d : ℤ) * a := by ring
  have h2 : ((d : ℤ) - 2 + 2) * b = (d : ℤ) * b := by ring
  have h3 : ((d : ℤ) - 2 + 1) * a = (d : ℤ) * a - a := by ring
  have h4 : ((d : ℤ) - 2 + 1) * b = (d : ℤ) * b - b := by ring
  have h5 : ((d : ℤ) - 2) * a = (d : ℤ) * a - 2 * a := by ring
  have h6 : ((d : ℤ) - 2) * b = (d : ℤ) * b - 2 * b := by ring
  rwa [h1, h2, h3, h4, h5, h6] at hrec

/-- Frohman–Gelca product-to-sum formula in $G_t(\mathbb{T})$:
$(m, n)_T * (r, s)_T = (m + r, n + s)_T + (m - r, n - s)_T * \wedge^{(r, s)}$. -/
theorem qw18_frohman_gelca (m n r s : ℤ) :
    GL2TorusSkein.curve R t m n * GL2TorusSkein.curve R t r s =
      GL2TorusSkein.curve R t (m + r) (n + s) +
        GL2TorusSkein.curve R t (m - r) (n - s) * GL2TorusSkein.wedge R t r s :=
  GL2TorusSkein.curve_mul_curve R t m n r s

/-- Commutation relation between $1$-labeled and $2$-labeled torus generators:
$(m, n)_T * \wedge^{(r, s)} = t^{2(ms - nr)} \wedge^{(r, s)} * (m, n)_T$. -/
theorem qw18_switch (m n r s : ℤ) :
    GL2TorusSkein.curve R t m n * GL2TorusSkein.wedge R t r s =
      (t ^ (2 * (m * s - n * r)) : Rˣ) •
        (GL2TorusSkein.wedge R t r s * GL2TorusSkein.curve R t m n) :=
  GL2TorusSkein.curve_mul_wedge R t m n r s

/-- Orientation-reversal relation in $G_t(\mathbb{T})$:
$(m, n)_T * \wedge^{(-m, -n)} = (-m, -n)_T$. -/
theorem qw18_revorien (m n : ℤ) :
    GL2TorusSkein.curve R t m n * GL2TorusSkein.wedge R t (-m) (-n) =
      GL2TorusSkein.curve R t (-m) (-n) :=
  GL2TorusSkein.curve_mul_wedge_neg R t m n

/-- Combination/splitting relation for $2$-labeled torus generators:
$\wedge^{(m, n)} * \wedge^{(r, s)} = t^{2(ms - nr)} \wedge^{(m + r, n + s)}$. -/
theorem qw18_wedge_combine (m n r s : ℤ) :
    GL2TorusSkein.wedge R t m n * GL2TorusSkein.wedge R t r s =
      (t ^ (2 * (m * s - n * r)) : Rˣ) • GL2TorusSkein.wedge R t (m + r) (n + s) :=
  GL2TorusSkein.wedge_mul_wedge R t m n r s

/-- Normalization relations at the zero homology class:
$(0, 0)_T = 2 \cdot 1$ and $\wedge^{(0, 0)} = 1$. -/
theorem qw18_zero_guys :
    GL2TorusSkein.curve R t 0 0 = (2 : R) • (1 : GL2TorusSkein R t) ∧
      GL2TorusSkein.wedge R t 0 0 = 1 :=
  ⟨GL2TorusSkein.curve_zero_zero_eq R t, GL2TorusSkein.wedge_zero_zero R t⟩

end TorusAndSolidTorusRelations

section SolidTorusRelations

variable (R : Type*) [CommRing R]

/-- Multiplication of $2$-labeled curves in the solid torus:
$\wedge^{(k)} * \wedge^{(l)} = \wedge^{(k + l)}$. -/
theorem solid_torus_wedge_mul (k l : ℤ) :
    GL2SolidTorusSkein.wedge R k * GL2SolidTorusSkein.wedge R l =
      GL2SolidTorusSkein.wedge R (k + l) :=
  GL2SolidTorusSkein.wedge_mul_wedge R k l

/-- Sign-consistent multiplication of $1$-labeled core curves in the solid torus:
$(m) * (n) = (m + n)$ whenever $0 \le mn$. -/
theorem solid_torus_core_mul_of_mul_nonneg {m n : ℤ} (h : 0 ≤ m * n) :
    GL2SolidTorusSkein.core R m * GL2SolidTorusSkein.core R n =
      GL2SolidTorusSkein.core R (m + n) :=
  GL2SolidTorusSkein.core_mul_core_of_mul_nonneg R h

/-- Orientation-reversal relation in the solid torus:
$(n) * \wedge^{(-n)} = (-n)$ for all $n \in \mathbb{Z}$. -/
theorem solid_torus_revorien (n : ℤ) :
    GL2SolidTorusSkein.core R n * GL2SolidTorusSkein.wedge R (-n) =
      GL2SolidTorusSkein.core R (-n) :=
  GL2SolidTorusSkein.core_mul_wedge_neg R n

end SolidTorusRelations

/-! ### 2. Projections of Torus Skeins onto the Solid Torus -/

section ProjectionFormulas

variable (R : Type*) [CommRing R] (t : Rˣ)

private theorem proj_units_smul (u : Rˣ) (A : GL2TorusSkein R t) :
    GL2SolidTorusSkein.proj R t (u • A) = u • GL2SolidTorusSkein.proj R t A := by
  simp only [Units.smul_def, map_smul]

private theorem torus_smul_units_smul (u : Rˣ) (A : GL2TorusSkein R t)
    (U : GL2SolidTorusSkein R) :
    A • (u • U) = u • (A • U) := by
  simp only [Units.smul_def]
  exact (smul_comm (u : R) A U).symm

/-- Projection of a purely longitudinal $T$-basis curve: $x_{m, 0} = (m)_T$. -/
theorem projX_zero_right (m : ℤ) :
    projX R t m 0 = GL2SolidTorusSkein.chebCore R m := by
  rw [projX_def, GL2SolidTorusSkein.proj_curve_zero]

/-- Explicit projection of a $2$-labeled torus generator:
$y_{r, s} = t^{-2rs} \wedge^{(r)}$ for all $r, s \in \mathbb{Z}$. -/
theorem projY_eq (r s : ℤ) :
    projY R t r s = (t ^ (-2 * r * s) : Rˣ) • GL2SolidTorusSkein.wedge R r := by
  have hsplit : GL2TorusSkein.wedge R t r s =
      (t ^ (-2 * r * s) : Rˣ) •
        (GL2TorusSkein.wedge R t r 0 * GL2TorusSkein.wedge R t 0 s) := by
    rw [qw18_wedge_combine, smul_smul, ← zpow_add]
    rw [show -2 * r * s + 2 * (r * s - 0 * 0) = 0 by ring, zpow_zero, one_smul, add_zero,
      zero_add]
  have h0s : GL2SolidTorusSkein.proj R t (GL2TorusSkein.wedge R t 0 s) = 1 := by
    rw [GL2SolidTorusSkein.proj_wedge, mul_zero, zero_mul, zpow_zero, one_smul,
      GL2SolidTorusSkein.wedge_zero]
  rw [projY_def, hsplit, proj_units_smul, projection_action, h0s,
    GL2SolidTorusSkein.wedge_zero_smul, mul_one]

/-- Projection of a purely longitudinal $2$-labeled curve: $y_{r, 0} = \wedge^{(r)}$. -/
theorem projY_zero_right (r : ℤ) :
    projY R t r 0 = GL2SolidTorusSkein.wedge R r := by
  rw [projY_eq, mul_zero, zpow_zero, one_smul]

private theorem projX_zero_left_cheb_step (n : ℤ) :
    projX R t 0 (n + 2) =
      GL2TorusSkein.curve R t 0 1 • projX R t 0 (n + 1) -
        GL2TorusSkein.wedge R t 0 1 • projX R t 0 n := by
  have hrec : GL2TorusSkein.curve R t 0 (n + 2) =
      GL2TorusSkein.curve R t 0 1 * GL2TorusSkein.curve R t 0 (n + 1) -
        GL2TorusSkein.wedge R t 0 1 * GL2TorusSkein.curve R t 0 n := by
    have h := GL2TorusSkein.curve_add_two_smul R t n 0 1
    simp only [mul_zero, mul_one] at h
    have hcomm1 : GL2TorusSkein.curve R t 0 (n + 1) * GL2TorusSkein.curve R t 0 1 =
        GL2TorusSkein.curve R t 0 1 * GL2TorusSkein.curve R t 0 (n + 1) := by
      simpa [mul_zero, mul_one] using GL2TorusSkein.curve_smul_comm R t (n + 1) 1 0 1
    have hcomm2 : GL2TorusSkein.curve R t 0 n * GL2TorusSkein.wedge R t 0 1 =
        GL2TorusSkein.wedge R t 0 1 * GL2TorusSkein.curve R t 0 n := by
      rw [qw18_switch, show 2 * (0 * 1 - n * 0) = 0 by ring, zpow_zero, one_smul]
    rw [h, hcomm1, hcomm2]
  rw [projX_def, hrec, map_sub, projection_action, projection_action, ← projX_def, ← projX_def]

private theorem projX_zero_left_nat (n : ℕ) :
    projX R t 0 (n : ℤ) =
      ((t ^ (n : ℤ) : Rˣ) : R) • (1 : GL2SolidTorusSkein R) +
        ((t ^ (-(n : ℤ)) : Rˣ) : R) • (1 : GL2SolidTorusSkein R) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [projX_def, Nat.cast_zero, neg_zero, zpow_zero, Units.val_one, one_smul,
        (qw18_zero_guys R t).1, map_smul, GL2SolidTorusSkein.proj_one, two_smul]
    | 1 =>
      rw [projX_def, Nat.cast_one, GL2SolidTorusSkein.proj_curve_zero_left]
    | 2 =>
      have h2 : GL2TorusSkein.curve R t 0 2 =
          GL2TorusSkein.curve R t 0 1 * GL2TorusSkein.curve R t 0 1 -
            (2 : R) • GL2TorusSkein.wedge R t 0 1 := by
        have htb := tbasis_gcd_two R t (m := 0) (n := 2) (by decide)
        rw [GL2TorusSkein.stdCurve_def] at htb
        simpa [sq] using htb
      have h1 : GL2SolidTorusSkein.proj R t (GL2TorusSkein.curve R t 0 1) =
          ((t : R) + ((t⁻¹ : Rˣ) : R)) • (1 : GL2SolidTorusSkein R) := by
        rw [GL2SolidTorusSkein.proj_curve_zero_left, zpow_one, zpow_neg_one, add_smul]
      have hw : GL2SolidTorusSkein.proj R t (GL2TorusSkein.wedge R t 0 1) = 1 := by
        rw [← projY_def, projY_eq, mul_zero, zero_mul, zpow_zero, one_smul,
          GL2SolidTorusSkein.wedge_zero]
      rw [projX_def, Nat.cast_ofNat, h2, map_sub, projection_action, map_smul, hw, h1,
        ← smul_comm, ← GL2SolidTorusSkein.proj_apply, h1, smul_smul, ← sub_smul, ← add_smul]
      congr 1
      have hmul : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hsq : ((t ^ (2 : ℤ) : Rˣ) : R) = (t : R) * (t : R) := by
        rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add, zpow_one, Units.val_mul]
      have hnsq : ((t ^ (-2 : ℤ) : Rˣ) : R) = ((t⁻¹ : Rˣ) : R) * ((t⁻¹ : Rˣ) : R) := by
        rw [show (-2 : ℤ) = (-1) + (-1) by norm_num, zpow_add, zpow_neg_one, Units.val_mul]
      rw [hsq, hnsq]
      linear_combination 2 * hmul
    | k + 3 =>
      have hk1 : k + 1 < k + 3 := by omega
      have hk2 : k + 2 < k + 3 := by omega
      have ih1 := ih (k + 1) hk1
      have ih2 := ih (k + 2) hk2
      have hstep := projX_zero_left_cheb_step R t ((k + 1 : ℕ) : ℤ)
      rw [show ((k + 3 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 2 by push_cast; ring]
      rw [hstep, show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by push_cast; ring, ih2, ih1]
      have hc1 : GL2TorusSkein.curve R t 0 1 • (1 : GL2SolidTorusSkein R) =
          ((t : R) + ((t⁻¹ : Rˣ) : R)) • (1 : GL2SolidTorusSkein R) := by
        rw [← GL2SolidTorusSkein.proj_apply, GL2SolidTorusSkein.proj_curve_zero_left,
          zpow_one, zpow_neg_one, add_smul]
      have hw1 : GL2TorusSkein.wedge R t 0 1 • (1 : GL2SolidTorusSkein R) = 1 := by
        rw [← GL2SolidTorusSkein.proj_apply, ← projY_def, projY_eq, mul_zero, zero_mul,
          zpow_zero, one_smul, GL2SolidTorusSkein.wedge_zero]
      rw [← add_smul, ← add_smul, ← smul_comm _ (GL2TorusSkein.curve R t 0 1),
        ← smul_comm _ (GL2TorusSkein.wedge R t 0 1), hc1, hw1, smul_smul, ← sub_smul, ← add_smul]
      congr 1
      have ht1 : ((t ^ (((k + 2 : ℕ) : ℤ)) : Rˣ) : R) * (t : R) =
          ((t ^ (((k + 1 : ℕ) : ℤ) + 2) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add_one]; congr 2
      have ht2 : ((t ^ (((k + 2 : ℕ) : ℤ)) : Rˣ) : R) * ((t⁻¹ : Rˣ) : R) =
          ((t ^ (((k + 1 : ℕ) : ℤ)) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_sub_one]; congr 2; omega
      have ht3 : ((t ^ (-((k + 2 : ℕ) : ℤ)) : Rˣ) : R) * (t : R) =
          ((t ^ (-((k + 1 : ℕ) : ℤ)) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add_one]; congr 2
      have ht4 : ((t ^ (-((k + 2 : ℕ) : ℤ)) : Rˣ) : R) * ((t⁻¹ : Rˣ) : R) =
          ((t ^ (-(((k + 1 : ℕ) : ℤ) + 2)) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_sub_one]; congr 2
      linear_combination ht1 + ht2 + ht3 + ht4

/-- Explicit projection of a purely meridional $T$-basis curve:
$x_{0, n} = (t^n + t^{-n}) \cdot 1$ for all $n \in \mathbb{Z}$. -/
theorem projX_zero_left (n : ℤ) :
    projX R t 0 n =
      ((t ^ n : Rˣ) : R) • (1 : GL2SolidTorusSkein R) +
        ((t ^ (-n) : Rˣ) : R) • (1 : GL2SolidTorusSkein R) := by
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    exact projX_zero_left_nat R t n
  · have hpos : 0 ≤ -n := by omega
    lift -n to ℕ using hpos with k hk
    have hkn : -(k : ℤ) = n := by omega
    have hneg : GL2TorusSkein.curve R t 0 n =
        GL2TorusSkein.wedge R t 0 n * GL2TorusSkein.curve R t 0 (k : ℤ) := by
      have hrev := qw18_revorien R t 0 (k : ℤ)
      rw [neg_zero, hkn] at hrev
      rw [← hrev, qw18_switch, show 2 * (0 * n - (k : ℤ) * 0) = 0 by ring, zpow_zero, one_smul]
    have hwk : GL2TorusSkein.wedge R t 0 n • (1 : GL2SolidTorusSkein R) = 1 := by
      rw [← GL2SolidTorusSkein.proj_apply, ← projY_def, projY_eq, mul_zero, zero_mul,
        zpow_zero, one_smul, GL2SolidTorusSkein.wedge_zero]
    rw [projX_def, hneg, projection_action, ← projX_def, projX_zero_left_nat, ← add_smul,
      ← smul_comm, hwk, add_smul, hkn, hk, add_comm]

/-- Explicit projection of a slope-$(1, k)$ curve: $x_{1, k} = t^k (1)$. -/
theorem projX_one_left (k : ℤ) :
    projX R t 1 k = (t ^ k : Rˣ) • GL2SolidTorusSkein.core R 1 := by
  rw [projX_def, GL2SolidTorusSkein.proj_curve_one]

/-- Explicit projection of a slope-$(-1, k)$ curve: $x_{-1, k} = t^{-k} (-1)$. -/
theorem projX_neg_one_left (k : ℤ) :
    projX R t (-1) k = (t ^ (-k) : Rˣ) • GL2SolidTorusSkein.core R (-1) := by
  rw [projX_def, GL2SolidTorusSkein.proj_curve_neg_one]

/-- Positive-direction recursion for $x_{m, k}$ valid for all $m, k \in \mathbb{Z}$:
$x_{m + 1, k} = (1, 0)_T \cdot x_{m, k} - \wedge^{(1, 0)} \cdot x_{m - 1, k}$. -/
theorem projX_rec_pos_all (m k : ℤ) :
    projX R t (m + 1) k =
      GL2TorusSkein.curve R t 1 0 • projX R t m k -
        GL2TorusSkein.wedge R t 1 0 • projX R t (m - 1) k := by
  have hfg := qw18_frohman_gelca R t 1 0 m k
  rw [show 1 + m = m + 1 by ring, zero_add, zero_sub] at hfg
  have htail : GL2TorusSkein.curve R t (1 - m) (-k) * GL2TorusSkein.wedge R t m k =
      GL2TorusSkein.wedge R t 1 0 * GL2TorusSkein.curve R t (m - 1) k := by
    rw [qw18_switch, show 2 * ((1 - m) * k - (-k) * m) = 2 * k by ring]
    have hws : GL2TorusSkein.wedge R t 1 0 * GL2TorusSkein.wedge R t (m - 1) k =
        (t ^ (2 * k) : Rˣ) • GL2TorusSkein.wedge R t m k := by
      rw [qw18_wedge_combine, show 2 * (1 * k - 0 * (m - 1)) = 2 * k by ring,
        show 1 + (m - 1) = m by ring, zero_add]
    rw [← smul_mul_assoc, ← hws, mul_assoc]
    congr 1
    have hcomm : GL2TorusSkein.curve R t (1 - m) (-k) * GL2TorusSkein.wedge R t (m - 1) k =
        GL2TorusSkein.wedge R t (m - 1) k * GL2TorusSkein.curve R t (1 - m) (-k) := by
      rw [qw18_switch, show 2 * ((1 - m) * k - (-k) * (m - 1)) = 0 by ring, zpow_zero, one_smul]
    rw [← hcomm]
    simpa [neg_sub, neg_neg] using qw18_revorien R t (1 - m) (-k)
  have hcurve : GL2TorusSkein.curve R t (m + 1) k =
      GL2TorusSkein.curve R t 1 0 * GL2TorusSkein.curve R t m k -
        GL2TorusSkein.wedge R t 1 0 * GL2TorusSkein.curve R t (m - 1) k := by
    rw [htail] at hfg
    exact eq_sub_of_add_eq hfg.symm
  rw [projX_def, hcurve, map_sub, projection_action, projection_action, ← projX_def, ← projX_def]

/-- Negative-direction recursion for $x_{-m, k}$ valid for all $m, k \in \mathbb{Z}$:
$x_{-m - 1, k} = (-1, 0)_T \cdot x_{-m, k} - \wedge^{(-1, 0)} \cdot x_{-m + 1, k}$. -/
theorem projX_rec_neg_all (m k : ℤ) :
    projX R t (-m - 1) k =
      GL2TorusSkein.curve R t (-1) 0 • projX R t (-m) k -
        GL2TorusSkein.wedge R t (-1) 0 • projX R t (-m + 1) k := by
  have hfg := qw18_frohman_gelca R t (-1) 0 (-m) k
  rw [show -1 + -m = -m - 1 by ring, show -1 - -m = m - 1 by ring, zero_add, zero_sub] at hfg
  have htail : GL2TorusSkein.curve R t (m - 1) (-k) * GL2TorusSkein.wedge R t (-m) k =
      GL2TorusSkein.wedge R t (-1) 0 * GL2TorusSkein.curve R t (-m + 1) k := by
    rw [qw18_switch, show 2 * ((m - 1) * k - (-k) * (-m)) = -2 * k by ring]
    have hws : GL2TorusSkein.wedge R t (-1) 0 * GL2TorusSkein.wedge R t (-m + 1) k =
        (t ^ (-2 * k) : Rˣ) • GL2TorusSkein.wedge R t (-m) k := by
      rw [qw18_wedge_combine, show 2 * ((-1) * k - 0 * (-m + 1)) = -2 * k by ring,
        show -1 + (-m + 1) = -m by ring, zero_add]
    rw [← smul_mul_assoc, ← hws, mul_assoc]
    congr 1
    have hcomm : GL2TorusSkein.curve R t (m - 1) (-k) * GL2TorusSkein.wedge R t (-m + 1) k =
        GL2TorusSkein.wedge R t (-m + 1) k * GL2TorusSkein.curve R t (m - 1) (-k) := by
      rw [qw18_switch, show 2 * ((m - 1) * k - (-k) * (-m + 1)) = 0 by ring, zpow_zero, one_smul]
    rw [← hcomm]
    have hrev := qw18_revorien R t (m - 1) (-k)
    rwa [show -(m - 1) = -m + 1 by ring, neg_neg] at hrev
  have hcurve : GL2TorusSkein.curve R t (-m - 1) k =
      GL2TorusSkein.curve R t (-1) 0 * GL2TorusSkein.curve R t (-m) k -
        GL2TorusSkein.wedge R t (-1) 0 * GL2TorusSkein.curve R t (-m + 1) k := by
    rw [htail] at hfg
    exact eq_sub_of_add_eq hfg.symm
  rw [projX_def, hcurve, map_sub, projection_action, projection_action, ← projX_def, ← projX_def]

/-- Combined positive and negative recursion formulas for the projected torus curves
$x_{m, k}$. -/
theorem projX_rec (m k : ℤ) :
    projX R t (m + 1) k =
      GL2TorusSkein.curve R t 1 0 • projX R t m k -
        GL2TorusSkein.wedge R t 1 0 • projX R t (m - 1) k ∧
    projX R t (-m - 1) k =
      GL2TorusSkein.curve R t (-1) 0 • projX R t (-m) k -
        GL2TorusSkein.wedge R t (-1) 0 • projX R t (-m + 1) k :=
  ⟨projX_rec_pos_all R t m k, projX_rec_neg_all R t m k⟩

/-- Explicit solid-torus multiplication form of the positive recursion:
$x_{m + 1, k} = (1) * x_{m, k} - \wedge^{(1)} * x_{m - 1, k}$. -/
theorem projX_rec_pos_mul (m k : ℤ) :
    projX R t (m + 1) k =
      GL2SolidTorusSkein.core R 1 * projX R t m k -
        GL2SolidTorusSkein.wedge R 1 * projX R t (m - 1) k := by
  rw [projX_rec_pos_all, GL2SolidTorusSkein.curve_zero_smul, GL2SolidTorusSkein.chebCore_one,
    GL2SolidTorusSkein.wedge_zero_smul]

/-- Explicit solid-torus multiplication form of the negative recursion:
$x_{-m - 1, k} = (-1) * x_{-m, k} - \wedge^{(-1)} * x_{-m + 1, k}$. -/
theorem projX_rec_neg_mul (m k : ℤ) :
    projX R t (-m - 1) k =
      GL2SolidTorusSkein.core R (-1) * projX R t (-m) k -
        GL2SolidTorusSkein.wedge R (-1) * projX R t (-m + 1) k := by
  rw [projX_rec_neg_all, GL2SolidTorusSkein.curve_zero_smul, GL2SolidTorusSkein.chebCore_neg_one,
    GL2SolidTorusSkein.wedge_zero_smul]

end ProjectionFormulas

/-! ### 3. Longitudinal Skeins and Main Solid-Torus Action Theorem -/

section LongitudinalAndMainAction

variable (R : Type*) [CommRing R] (t : Rˣ)

/-- Submodule of purely longitudinal torus skeins (having no meridional component), defined as
the $R$-span of all standard longitudinal products $(m, 0) * \wedge^{(r, 0)}$ with
$m, r \in \mathbb{Z}$. -/
noncomputable def longitudinalSubmodule : Submodule R (GL2TorusSkein R t) :=
  Submodule.span R
    {W | ∃ m r : ℤ, W = GL2TorusSkein.stdCurve R t m 0 * GL2TorusSkein.wedge R t r 0}

/-- Definitional formula for `longitudinalSubmodule`. -/
theorem longitudinalSubmodule_def :
    longitudinalSubmodule R t =
      Submodule.span R
        {W | ∃ m r : ℤ, W = GL2TorusSkein.stdCurve R t m 0 * GL2TorusSkein.wedge R t r 0} := by
  rfl

/-- Every standard longitudinal product $(m, 0) * \wedge^{(r, 0)}$ lies in
`longitudinalSubmodule`. -/
theorem stdCurve_zero_mul_wedge_zero_mem_longitudinalSubmodule (m r : ℤ) :
    GL2TorusSkein.stdCurve R t m 0 * GL2TorusSkein.wedge R t r 0 ∈ longitudinalSubmodule R t :=
  Submodule.subset_span ⟨m, r, rfl⟩

private theorem wedge_zero_mul_wedge_zero (r s : ℤ) :
    GL2TorusSkein.wedge R t r 0 * GL2TorusSkein.wedge R t s 0 =
      GL2TorusSkein.wedge R t (r + s) 0 := by
  rw [qw18_wedge_combine, show 2 * (r * 0 - 0 * s) = 0 by ring, zpow_zero, one_smul, add_zero]

private theorem curve_zero_comm_wedge_zero (m r : ℤ) :
    GL2TorusSkein.curve R t m 0 * GL2TorusSkein.wedge R t r 0 =
      GL2TorusSkein.wedge R t r 0 * GL2TorusSkein.curve R t m 0 := by
  rw [qw18_switch, show 2 * (m * 0 - 0 * r) = 0 by ring, zpow_zero, one_smul]

private theorem wedge_neg_one_zero_pow (d : ℕ) :
    GL2TorusSkein.wedge R t (-1) 0 ^ d = GL2TorusSkein.wedge R t (-(d : ℤ)) 0 := by
  induction d with
  | zero =>
    simp [GL2TorusSkein.wedge_zero_zero]
  | succ d ih =>
    rw [pow_succ, ih, wedge_zero_mul_wedge_zero]
    congr 1; push_cast; ring

private theorem stdCurve_natCast_zero (d : ℕ) :
    GL2TorusSkein.stdCurve R t (d : ℤ) 0 = GL2TorusSkein.curve R t 1 0 ^ d := by
  simpa [mul_one, mul_zero] using
    GL2TorusSkein.stdCurve_smul_of_gcd_one R t d (a := 1) (b := 0) (by decide)

private theorem stdCurve_zero_eq_pow_mul_wedge (m : ℤ) :
    ∃ (d : ℕ) (s : ℤ),
      GL2TorusSkein.stdCurve R t m 0 =
        GL2TorusSkein.curve R t 1 0 ^ d * GL2TorusSkein.wedge R t s 0 := by
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    refine ⟨m, 0, ?_⟩
    rw [stdCurve_natCast_zero, GL2TorusSkein.wedge_zero_zero, mul_one]
  · have hpos : 0 ≤ -m := by omega
    lift -m to ℕ using hpos with d hd
    refine ⟨d, -(d : ℤ), ?_⟩
    have hm' : m = (d : ℤ) * (-1) := by omega
    have hstd : GL2TorusSkein.stdCurve R t m 0 = GL2TorusSkein.curve R t (-1) 0 ^ d := by
      rw [hm']
      simpa [mul_zero] using
        GL2TorusSkein.stdCurve_smul_of_gcd_one R t d (a := -1) (b := 0) (by decide)
    have hrev : GL2TorusSkein.curve R t (-1) 0 =
        GL2TorusSkein.curve R t 1 0 * GL2TorusSkein.wedge R t (-1) 0 := by
      simpa using (qw18_revorien R t 1 0).symm
    have hcomm : Commute (GL2TorusSkein.curve R t 1 0) (GL2TorusSkein.wedge R t (-1) 0) :=
      curve_zero_comm_wedge_zero R t 1 (-1)
    rw [hstd, hrev, hcomm.mul_pow, wedge_neg_one_zero_pow]

private theorem curve_one_zero_pow_mul_wedge_mem (d : ℕ) (r : ℤ) :
    GL2TorusSkein.curve R t 1 0 ^ d * GL2TorusSkein.wedge R t r 0 ∈
      longitudinalSubmodule R t := by
  rw [← stdCurve_natCast_zero]
  exact stdCurve_zero_mul_wedge_zero_mem_longitudinalSubmodule R t (d : ℤ) r

private theorem mul_wedge_zero_mem_longitudinalSubmodule {W : GL2TorusSkein R t}
    (hW : W ∈ longitudinalSubmodule R t) (s : ℤ) :
    W * GL2TorusSkein.wedge R t s 0 ∈ longitudinalSubmodule R t := by
  rw [longitudinalSubmodule_def] at hW ⊢
  refine Submodule.span_induction (p := fun W _ ↦ W * GL2TorusSkein.wedge R t s 0 ∈ _)
    ?_ ?_ ?_ ?_ hW
  · rintro _ ⟨m, r, rfl⟩
    rw [mul_assoc, wedge_zero_mul_wedge_zero]
    exact Submodule.subset_span ⟨m, r + s, rfl⟩
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

private theorem curve_one_zero_mul_mem_longitudinalSubmodule {W : GL2TorusSkein R t}
    (hW : W ∈ longitudinalSubmodule R t) :
    GL2TorusSkein.curve R t 1 0 * W ∈ longitudinalSubmodule R t := by
  rw [longitudinalSubmodule_def] at hW
  refine Submodule.span_induction (p := fun W _ ↦
      GL2TorusSkein.curve R t 1 0 * W ∈ longitudinalSubmodule R t)
    ?_ ?_ ?_ ?_ hW
  · rintro _ ⟨m, r, rfl⟩
    rcases stdCurve_zero_eq_pow_mul_wedge R t m with ⟨d, s, hs⟩
    rw [hs, mul_assoc, wedge_zero_mul_wedge_zero, ← mul_assoc, ← pow_succ']
    exact curve_one_zero_pow_mul_wedge_mem R t (d + 1) (s + r)
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

private theorem curve_natCast_zero_mem_longitudinalSubmodule (d : ℕ) :
    GL2TorusSkein.curve R t (d : ℤ) 0 ∈ longitudinalSubmodule R t := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 =>
      rw [Nat.cast_zero, (qw18_zero_guys R t).1]
      have h1 : (1 : GL2TorusSkein R t) ∈ longitudinalSubmodule R t := by
        simpa [GL2TorusSkein.stdCurve_zero_zero, GL2TorusSkein.wedge_zero_zero] using
          stdCurve_zero_mul_wedge_zero_mem_longitudinalSubmodule R t 0 0
      exact Submodule.smul_mem _ (2 : R) h1
    | 1 =>
      simpa [GL2TorusSkein.wedge_zero_zero] using curve_one_zero_pow_mul_wedge_mem R t 1 0
    | k + 2 =>
      have hk : k < k + 2 := by omega
      have hk1 : k + 1 < k + 2 := by omega
      have hrec := GL2TorusSkein.curve_succ_mul R t k 1 0
      simp only [mul_one, mul_zero] at hrec
      have hcomm : GL2TorusSkein.curve R t ((k : ℤ) + 1) 0 * GL2TorusSkein.curve R t 1 0 =
          GL2TorusSkein.curve R t 1 0 * GL2TorusSkein.curve R t ((k : ℤ) + 1) 0 := by
        simpa [mul_one, mul_zero] using GL2TorusSkein.curve_smul_comm R t ((k : ℤ) + 1) 1 1 0
      rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring, hrec, hcomm]
      have hleft : GL2TorusSkein.curve R t 1 0 * GL2TorusSkein.curve R t ((k : ℤ) + 1) 0 ∈
          longitudinalSubmodule R t := by
        rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring]
        exact curve_one_zero_mul_mem_longitudinalSubmodule R t (ih (k + 1) hk1)
      have hright : GL2TorusSkein.curve R t (k : ℤ) 0 * GL2TorusSkein.wedge R t 1 0 ∈
          longitudinalSubmodule R t :=
        mul_wedge_zero_mem_longitudinalSubmodule R t (ih k hk) 1
      exact Submodule.sub_mem _ hleft hright

/-- Every purely longitudinal $2$-labeled generator $\wedge^{(r, 0)}$ lies in
`longitudinalSubmodule`. -/
theorem wedge_zero_mem_longitudinalSubmodule (r : ℤ) :
    GL2TorusSkein.wedge R t r 0 ∈ longitudinalSubmodule R t := by
  simpa [GL2TorusSkein.stdCurve_zero_zero] using
    stdCurve_zero_mul_wedge_zero_mem_longitudinalSubmodule R t 0 r

/-- Every purely longitudinal $T$-basis curve $(m, 0)_T$ lies in `longitudinalSubmodule`. -/
theorem curve_zero_mem_longitudinalSubmodule (m : ℤ) :
    GL2TorusSkein.curve R t m 0 ∈ longitudinalSubmodule R t := by
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    exact curve_natCast_zero_mem_longitudinalSubmodule R t m
  · have hpos : 0 ≤ -m := by omega
    lift -m to ℕ using hpos with d hd
    have hdm : -(d : ℤ) = m := by omega
    have hrev : GL2TorusSkein.curve R t m 0 =
        GL2TorusSkein.curve R t (d : ℤ) 0 * GL2TorusSkein.wedge R t m 0 := by
      have h := qw18_revorien R t (d : ℤ) 0
      rw [neg_zero, hdm] at h
      exact h.symm
    rw [hrev]
    exact mul_wedge_zero_mem_longitudinalSubmodule R t
      (curve_natCast_zero_mem_longitudinalSubmodule R t d) m

/-- Every product $(m, 0)_T * \wedge^{(r, 0)}$ of longitudinal $T$-basis generators lies in
`longitudinalSubmodule`. -/
theorem curve_zero_mul_wedge_zero_mem_longitudinalSubmodule (m r : ℤ) :
    GL2TorusSkein.curve R t m 0 * GL2TorusSkein.wedge R t r 0 ∈ longitudinalSubmodule R t :=
  mul_wedge_zero_mem_longitudinalSubmodule R t (curve_zero_mem_longitudinalSubmodule R t m) r

private theorem curve_one_zero_pow_smul (d : ℕ) (U : GL2SolidTorusSkein R) :
    GL2TorusSkein.curve R t 1 0 ^ d • U = GL2SolidTorusSkein.core R 1 ^ d * U := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [pow_succ', mul_smul, ih, GL2SolidTorusSkein.curve_zero_smul,
      GL2SolidTorusSkein.chebCore_one, pow_succ', mul_assoc]

/-- Action of a purely longitudinal torus skein equals multiplication by its solid-torus
projection: $W \cdot U = \pi(W) * U$ for every $W \in \mathrm{longitudinalSubmodule}$ and
$U \in G_t(S^1 \times \mathbb{D})$. -/
theorem longitudinal_smul_eq_proj_mul (W : GL2TorusSkein R t)
    (hW : W ∈ longitudinalSubmodule R t) (U : GL2SolidTorusSkein R) :
    W • U = GL2SolidTorusSkein.proj R t W * U := by
  rw [longitudinalSubmodule_def] at hW
  refine Submodule.span_induction
    (p := fun W _ ↦ W • U = GL2SolidTorusSkein.proj R t W * U) ?_ ?_ ?_ ?_ hW
  · rintro _ ⟨m, r, rfl⟩
    rcases stdCurve_zero_eq_pow_mul_wedge R t m with ⟨d, s, hs⟩
    rw [hs, mul_assoc, wedge_zero_mul_wedge_zero]
    rw [GL2SolidTorusSkein.proj_apply, mul_smul, mul_smul,
      GL2SolidTorusSkein.wedge_zero_smul, GL2SolidTorusSkein.wedge_zero_smul,
      curve_one_zero_pow_smul, curve_one_zero_pow_smul, mul_one, mul_assoc]
  · simp
  · intro x y _ _ hx hy
    rw [add_smul, map_add, add_mul, hx, hy]
  · intro c x _ hx
    rw [smul_assoc, map_smul, smul_mul_assoc, hx]

private theorem proj_curve_zero_mul_wedge_zero (k l : ℤ) :
    GL2SolidTorusSkein.proj R t
        (GL2TorusSkein.curve R t k 0 * GL2TorusSkein.wedge R t l 0) =
      GL2SolidTorusSkein.chebCore R k * GL2SolidTorusSkein.wedge R l := by
  rw [projection_action,
    longitudinal_smul_eq_proj_mul R t _ (curve_zero_mem_longitudinalSubmodule R t k),
    ← projX_def, projX_zero_right, ← projY_def, projY_zero_right]

/-- Action of a $1$-labeled torus $T$-basis curve $(m, n)_T$ on a solid-torus basis element
$(k)_T * \wedge^{(l)}$:
$(m, n)_T \cdot ((k)_T * \wedge^{(l)}) =
t^{-2nl} \wedge^{(l)} * x_{m + k, n} + t^{-2n(k + l)} \wedge^{(k + l)} * x_{m - k, n}$. -/
theorem action_curve_chebCore_mul_wedge (m n k l : ℤ) :
    GL2TorusSkein.curve R t m n •
        (GL2SolidTorusSkein.chebCore R k * GL2SolidTorusSkein.wedge R l) =
      (t ^ (-2 * n * l) : Rˣ) •
        (GL2SolidTorusSkein.wedge R l * projX R t (m + k) n) +
      (t ^ (-2 * n * (k + l)) : Rˣ) •
        (GL2SolidTorusSkein.wedge R (k + l) * projX R t (m - k) n) := by
  have hprod : GL2TorusSkein.curve R t m n *
        (GL2TorusSkein.curve R t k 0 * GL2TorusSkein.wedge R t l 0) =
      (t ^ (-2 * n * l) : Rˣ) •
        (GL2TorusSkein.wedge R t l 0 * GL2TorusSkein.curve R t (m + k) n) +
      (t ^ (-2 * n * (k + l)) : Rˣ) •
        (GL2TorusSkein.wedge R t (k + l) 0 * GL2TorusSkein.curve R t (m - k) n) := by
    rw [← mul_assoc, qw18_frohman_gelca, add_zero, sub_zero, add_mul, mul_assoc,
      wedge_zero_mul_wedge_zero]
    rw [qw18_switch R t (m + k) n l 0, qw18_switch R t (m - k) n (k + l) 0]
    rw [show 2 * ((m + k) * 0 - n * l) = -2 * n * l by ring,
      show 2 * ((m - k) * 0 - n * (k + l)) = -2 * n * (k + l) by ring]
  have hproj := congrArg (GL2SolidTorusSkein.proj R t) hprod
  rw [projection_action, proj_curve_zero_mul_wedge_zero] at hproj
  rw [map_add, proj_units_smul, proj_units_smul, projection_action, projection_action,
    ← projX_def, ← projX_def,
    longitudinal_smul_eq_proj_mul R t _ (wedge_zero_mem_longitudinalSubmodule R t l),
    longitudinal_smul_eq_proj_mul R t _ (wedge_zero_mem_longitudinalSubmodule R t (k + l)),
    ← projY_def, ← projY_def, projY_zero_right, projY_zero_right] at hproj
  exact hproj

/-- Action of a $2$-labeled torus generator $\wedge^{(m, n)}$ on a solid-torus basis element
$(k)_T * \wedge^{(l)}$:
$\wedge^{(m, n)} \cdot ((k)_T * \wedge^{(l)}) =
t^{-2n(m + k + 2l)} (k)_T * \wedge^{(l + m)}$. -/
theorem action_wedge_chebCore_mul_wedge (m n k l : ℤ) :
    GL2TorusSkein.wedge R t m n •
        (GL2SolidTorusSkein.chebCore R k * GL2SolidTorusSkein.wedge R l) =
      (t ^ (-2 * n * (m + k + 2 * l)) : Rˣ) •
        (GL2SolidTorusSkein.chebCore R k * GL2SolidTorusSkein.wedge R (l + m)) := by
  have hwmn : GL2TorusSkein.wedge R t m n =
      (t ^ (-2 * (m * n)) : Rˣ) •
        (GL2TorusSkein.wedge R t m 0 * GL2TorusSkein.wedge R t 0 n) := by
    rw [qw18_wedge_combine, smul_smul, ← zpow_add,
      show -2 * (m * n) + 2 * (m * n - 0 * 0) = 0 by ring, zpow_zero, one_smul, add_zero,
      zero_add]
  have hsw : GL2TorusSkein.wedge R t 0 n * GL2TorusSkein.curve R t k 0 =
      (t ^ (-2 * (k * n)) : Rˣ) •
        (GL2TorusSkein.curve R t k 0 * GL2TorusSkein.wedge R t 0 n) := by
    rw [qw18_switch, smul_smul, ← zpow_add,
      show -2 * (k * n) + 2 * (k * n - 0 * 0) = 0 by ring, zpow_zero, one_smul]
  have hwl : GL2TorusSkein.wedge R t 0 n * GL2TorusSkein.wedge R t l 0 =
      (t ^ (-2 * (n * l)) : Rˣ) • GL2TorusSkein.wedge R t l n := by
    rw [qw18_wedge_combine, zero_add, add_zero,
      show 2 * (0 * 0 - n * l) = -2 * (n * l) by ring]
  have hprod : GL2TorusSkein.wedge R t m n *
        (GL2TorusSkein.curve R t k 0 * GL2TorusSkein.wedge R t l 0) =
      (t ^ (-2 * (m * n + k * n + n * l)) : Rˣ) •
        ((GL2TorusSkein.wedge R t m 0 * GL2TorusSkein.curve R t k 0) *
          GL2TorusSkein.wedge R t l n) := by
    calc
      GL2TorusSkein.wedge R t m n *
          (GL2TorusSkein.curve R t k 0 * GL2TorusSkein.wedge R t l 0)
        = (t ^ (-2 * (m * n)) : Rˣ) •
            (GL2TorusSkein.wedge R t m 0 *
              (GL2TorusSkein.wedge R t 0 n * GL2TorusSkein.curve R t k 0) *
              GL2TorusSkein.wedge R t l 0) := by
          rw [hwmn, smul_mul_assoc, mul_assoc, mul_assoc, mul_assoc]
      _ = (t ^ (-2 * (m * n)) : Rˣ) • ((t ^ (-2 * (k * n)) : Rˣ) •
            ((GL2TorusSkein.wedge R t m 0 * GL2TorusSkein.curve R t k 0) *
              (GL2TorusSkein.wedge R t 0 n * GL2TorusSkein.wedge R t l 0))) := by
          rw [hsw, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc,
            ← mul_assoc (GL2TorusSkein.wedge R t m 0)]
      _ = (t ^ (-2 * (m * n + k * n + n * l)) : Rˣ) •
            ((GL2TorusSkein.wedge R t m 0 * GL2TorusSkein.curve R t k 0) *
              GL2TorusSkein.wedge R t l n) := by
          rw [hwl, mul_smul_comm, smul_smul, smul_smul, ← zpow_add, ← zpow_add]
          congr 2; ring
  have hproj := congrArg (GL2SolidTorusSkein.proj R t) hprod
  rw [projection_action, proj_curve_zero_mul_wedge_zero] at hproj
  rw [proj_units_smul, projection_action, ← projY_def, projY_eq,
    mul_smul, torus_smul_units_smul, torus_smul_units_smul,
    longitudinal_smul_eq_proj_mul R t _ (curve_zero_mem_longitudinalSubmodule R t k),
    longitudinal_smul_eq_proj_mul R t _ (wedge_zero_mem_longitudinalSubmodule R t m),
    ← projX_def, projX_zero_right, ← projY_def, projY_zero_right,
    smul_smul, ← zpow_add] at hproj
  rw [hproj]
  have hexp : -2 * (m * n + k * n + n * l) + -2 * l * n = -2 * n * (m + k + 2 * l) := by ring
  rw [hexp]
  congr 1
  rw [mul_left_comm, mul_comm (GL2SolidTorusSkein.wedge R m) (GL2SolidTorusSkein.wedge R l),
    solid_torus_wedge_mul]

/-- Explicit formulas for the canonical left action of the torus $\mathfrak{gl}_2$-skein algebra
$G_t(\mathbb{T})$ on the solid-torus $\mathfrak{gl}_2$-skein module
$G_t(S^1 \times \mathbb{D})$. -/
theorem torus_action_solid_torus (m n k l : ℤ) :
    GL2TorusSkein.curve R t m n •
        (GL2SolidTorusSkein.chebCore R k * GL2SolidTorusSkein.wedge R l) =
      (t ^ (-2 * n * l) : Rˣ) •
        (GL2SolidTorusSkein.wedge R l * projX R t (m + k) n) +
      (t ^ (-2 * n * (k + l)) : Rˣ) •
        (GL2SolidTorusSkein.wedge R (k + l) * projX R t (m - k) n) ∧
    GL2TorusSkein.wedge R t m n •
        (GL2SolidTorusSkein.chebCore R k * GL2SolidTorusSkein.wedge R l) =
      (t ^ (-2 * n * (m + k + 2 * l)) : Rˣ) •
        (GL2SolidTorusSkein.chebCore R k * GL2SolidTorusSkein.wedge R (l + m)) :=
  ⟨action_curve_chebCore_mul_wedge R t m n k l,
   action_wedge_chebCore_mul_wedge R t m n k l⟩

end LongitudinalAndMainAction

end Papers.arxiv_2110_14618

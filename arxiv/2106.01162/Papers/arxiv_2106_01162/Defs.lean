module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John McKay, Yang-Hui He, "Kashiwa Lectures
   on "New Approaches to the Monster"", arXiv:2106.01162 (v1), https://arxiv.org/abs/2106.01162.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.HeckeCoordinates
public import PaperLib.NumberTheory.ModularForms.ReplicableFunction
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.Hecke

import Mathlib.NumberTheory.Divisors

/-!
# Shared Definitions for *Kashiwa Lectures on "New Approaches to the Monster"*

This module collects the paper-specific objects used across the formalization of John McKay and
Yang-Hui He, *Kashiwa Lectures on "New Approaches to the Monster"* (`arXiv:2106.01162v1`):
the prime-factorized Monster group order, balanced partitions, the Hessenberg and Newton–Girard
determinant matrices for Faber polynomials, Norton's 12-element basis, weight-zero classical and
twisted Hecke operators on the upper half-plane and on formal Laurent series, and the Atkin $U_p$
and Adams $V_p$ operators on formal Laurent series.

## Main declarations

- `Papers.arxiv_2106_01162.monsterOrder`: the order of the Monster group
  $2^{46}\cdot 3^{20}\cdot 5^9\cdot 7^6\cdot 11^2\cdot 13^3\cdot 17\cdot 19\cdot 23\cdot 29\cdot
  31\cdot 41\cdot 47\cdot 59\cdot 71$.
- `Papers.arxiv_2106_01162.IsBalancedPartition`: outside-in constant-product balanced partition
  predicate with balance number $N$.
- `Papers.arxiv_2106_01162.faberHessenberg`, `Papers.arxiv_2106_01162.newtonGirardMatrix`:
  the $n \times n$ Hessenberg matrix $A_n$ for $F_n(z) = \det(z I - A_n)$ and the Newton–Girard
  power-sum determinant matrix.
- `Papers.arxiv_2106_01162.nortonBasis`: the 12-element Norton basis
  $\{1, 2, 3, 4, 5, 7, 8, 9, 11, 17, 19, 23\}$.
- `Papers.arxiv_2106_01162.jNormalizedFaberPoly`: normalized Faber polynomials of $j_0 = j - 744$.
- `Papers.arxiv_2106_01162.heckeZero`, `Papers.arxiv_2106_01162.twistedHecke`: weight-zero
  Hecke operator $T_n$ and twisted Hecke operator $\widehat{T}_n$ on $\mathbb{H} \to \mathbb{C}$.
- `Papers.arxiv_2106_01162.atkinULaurent`, `Papers.arxiv_2106_01162.adamsVLaurent`,
  `Papers.arxiv_2106_01162.heckeLaurent`, `Papers.arxiv_2106_01162.twistedHeckeLaurent`:
  formal $q$-series operators $U_p$, $V_p$, $T_n$, and $\widehat{T}_n$ on Laurent series.

## Source correspondence

- `kashiwa-lect.tex` (`arXiv:2106.01162v1`):
  - §2 (L334–337): `monsterOrder`
  - §2.2 (L420–425): `IsBalancedPartition`
  - §2.6 Footnote 28 (L630–644) and §3.3 (L990–999): `faberHessenberg`,
    `newtonGirardMatrix`
  - §3 (L662–671, L785): `jNormalizedFaberPoly`, `heckeZero`, `twistedHecke`
  - §3.1 (L848–850, L884–888): `nortonBasis`
  - §3.5 (L1124–1135): `atkinULaurent`, `adamsVLaurent`, `heckeLaurent`, `twistedHeckeLaurent`

## Formalization Notes

None in this definitions module; see `README.md` (`## Formalization Notes`) for discrepancies in
recursion and determinant formulas formalized in the companion modules.
-/

public section

namespace UpperHalfPlane

/-- Compatibility alias for `PaperLib.ModularForm.im_add_natCast_div_pos`. -/
lemma im_add_natCast_div_pos (z : ℍ) (b : ℕ) {p : ℕ} (hp : 0 < p) :
    0 < (((z : ℂ) + b) / p).im :=
  PaperLib.ModularForm.im_add_natCast_div_pos z b hp

/-- Compatibility alias for `PaperLib.ModularForm.im_natCast_mul_pos`. -/
lemma im_natCast_mul_pos {p : ℕ} (hp : 0 < p) (z : ℍ) :
    0 < ((p : ℂ) * z).im :=
  PaperLib.ModularForm.im_natCast_mul_pos hp z

end UpperHalfPlane

open UpperHalfPlane
open scoped LaurentSeries MatrixGroups Polynomial

namespace Papers.arxiv_2106_01162

/-! ### Monster Order, Balanced Partitions, and Norton Basis -/

/-- The order of the Monster simple group:
$|\mathbb{M}| = 2^{46}\cdot 3^{20}\cdot 5^9\cdot 7^6\cdot 11^2\cdot 13^3\cdot 17\cdot 19\cdot
23\cdot 29\cdot 31\cdot 41\cdot 47\cdot 59\cdot 71$. -/
def monsterOrder : ℕ :=
  2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 *
    17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71

/-- Explicit defining formula for `monsterOrder`. -/
theorem monsterOrder_def :
    monsterOrder =
      2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 *
        17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71 := by
  rw [monsterOrder]

/-- A list of cycle lengths `l` is a *balanced partition* with *balance number* `N` if its parts
are positive, nondecreasing, and every outside-in pair multiplies to `N`. -/
def IsBalancedPartition (l : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ l, 0 < x) ∧ l.Pairwise (· ≤ ·) ∧
    ∀ (i : ℕ) (hi : i < l.length),
      l[i] * l[l.length - 1 - i]'(by omega) = N

/-- Explicit defining characterization of `IsBalancedPartition`. -/
theorem isBalancedPartition_def (l : List ℕ) (N : ℕ) :
    IsBalancedPartition l N ↔
      (∀ x ∈ l, 0 < x) ∧ l.Pairwise (· ≤ ·) ∧
        ∀ (i : ℕ) (hi : i < l.length),
          l[i] * l[l.length - 1 - i]'(by omega) = N := Iff.rfl

/-- Norton's 12-element basis $B = \{1, 2, 3, 4, 5, 7, 8, 9, 11, 17, 19, 23\}$ for replicable
functions. -/
def nortonBasis : Finset ℕ := {1, 2, 3, 4, 5, 7, 8, 9, 11, 17, 19, 23}

/-- Explicit defining formula for `nortonBasis`. -/
theorem nortonBasis_def :
    nortonBasis = ({1, 2, 3, 4, 5, 7, 8, 9, 11, 17, 19, 23} : Finset ℕ) := by
  rw [nortonBasis]

/-- Cardinality of Norton's basis: $|B| = 12$. -/
@[simp]
theorem card_nortonBasis : nortonBasis.card = 12 := by
  rw [nortonBasis_def]; decide

/-- Membership characterization for `nortonBasis`. -/
@[simp]
theorem mem_nortonBasis_iff (k : ℕ) :
    k ∈ nortonBasis ↔
      k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 11 ∨ k = 17 ∨ k = 19 ∨ k = 23 := by
  simp [nortonBasis_def]

/-! ### Hessenberg and Newton–Girard Matrices for Faber Polynomials -/

section Matrices

variable {R : Type*} [CommRing R]

/-- The $n \times n$ lower-Hessenberg matrix $A_n$ associated to a coefficient sequence
$a : \mathbb{N} \to R$ (with entries $(A_n)_{i,0} = (i + 1) a_i$, $(A_n)_{i,j} = a_{i - j}$ for
$0 < j \le i$, $(A_n)_{i, i + 1} = 1$, and $0$ for $j > i + 1$), whose characteristic polynomial
$\det(z I - A_n)$ equals the $n$-th Faber polynomial $\Phi_{a, n}(z)$. -/
def faberHessenberg (a : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if j.1 = i.1 + 1 then 1
    else if j.1 = 0 then ((i.1 + 1 : ℕ) : R) * a i.1
    else if j.1 ≤ i.1 then a (i.1 - j.1)
    else 0

/-- Explicit entrywise formula for `faberHessenberg`. -/
@[simp, grind =]
theorem faberHessenberg_apply (a : ℕ → R) (n : ℕ) (i j : Fin n) :
    faberHessenberg a n i j =
      if j.1 = i.1 + 1 then 1
      else if j.1 = 0 then ((i.1 + 1 : ℕ) : R) * a i.1
      else if j.1 ≤ i.1 then a (i.1 - j.1)
      else 0 := by
  rw [faberHessenberg, Matrix.of_apply]

/-- The $n \times n$ Newton–Girard Hessenberg matrix associated to shifted coefficients
$b : \mathbb{N} \to R$ (indexed $1$-based via $b_1, b_2, \dots, b_n$), with entries
$(i, 0) \mapsto (i + 1) b_{i + 1}$, $(i, j) \mapsto b_{i + 1 - j}$ for $0 < j \le i$,
$(i, i + 1) \mapsto 1$, and $0$ above the superdiagonal. Its determinant equals the Newton–Girard
power-sum polynomial $p_n(b_1, \dots, b_n)$. -/
def newtonGirardMatrix (b : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if j.1 = i.1 + 1 then 1
    else if j.1 = 0 then ((i.1 + 1 : ℕ) : R) * b (i.1 + 1)
    else if j.1 ≤ i.1 then b (i.1 + 1 - j.1)
    else 0

/-- Explicit entrywise formula for `newtonGirardMatrix`. -/
@[simp, grind =]
theorem newtonGirardMatrix_apply (b : ℕ → R) (n : ℕ) (i j : Fin n) :
    newtonGirardMatrix b n i j =
      if j.1 = i.1 + 1 then 1
      else if j.1 = 0 then ((i.1 + 1 : ℕ) : R) * b (i.1 + 1)
      else if j.1 ≤ i.1 then b (i.1 + 1 - j.1)
      else 0 := by
  rw [newtonGirardMatrix, Matrix.of_apply]

end Matrices

/-! ### Normalized $j$-Faber Polynomials and Weight-Zero Hecke Operators on $\mathbb{H}$ -/

/-- The $n$-th Faber polynomial of the normalized modular invariant $j_0 = j - 744$ in
$\mathbb{Z}[X]$. -/
noncomputable def jNormalizedFaberPoly (n : ℕ) : ℤ[X] :=
  Polynomial.faberPoly ModularForm.jNormalizedCoeff n

/-- Explicit defining formula for `jNormalizedFaberPoly`. -/
theorem jNormalizedFaberPoly_def (n : ℕ) :
    jNormalizedFaberPoly n = Polynomial.faberPoly ModularForm.jNormalizedCoeff n := by
  rw [jNormalizedFaberPoly]

/-- The weight-zero classical level-one Hecke operator $T_n$ on functions $\mathbb{H} \to
\mathbb{C}$, defined directly via `TauCeti.heckeSlashLevelOne 0 n`. -/
noncomputable def heckeZero (n : ℕ) [NeZero n] (f : ℍ → ℂ) : ℍ → ℂ :=
  TauCeti.heckeSlashLevelOne 0 n f

/-- Explicit defining formula for `heckeZero`. -/
theorem heckeZero_def (n : ℕ) [NeZero n] (f : ℍ → ℂ) :
    heckeZero n f = TauCeti.heckeSlashLevelOne 0 n f := by
  rw [heckeZero]

/-- The weight-zero twisted Hecke operator $\widehat{T}_n$ acting on a family of replicate
functions $\{f^{(a)}\}_{a \ge 1}$ on $\mathbb{H}$:
$$(\widehat{T}_n f)(z) = \frac{1}{n} \sum_{a \mid n} \sum_{0 \le b < n/a}
  f^{(a)}\!\left(\frac{a z + b}{n / a}\right).$$ -/
noncomputable def twistedHecke (n : ℕ) (f : ℕ → ℍ → ℂ) (z : ℍ) : ℂ :=
  (1 / (n : ℂ)) * ∑ a ∈ n.divisors, ∑ b ∈ Finset.range (n / a),
    if h : 0 < a ∧ 0 < n / a then
      f a ⟨((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((n / a : ℕ) : ℂ), by
        simpa [mul_comm] using UpperHalfPlane.im_add_natCast_div_pos
          ⟨(a : ℂ) * (z : ℂ), UpperHalfPlane.im_natCast_mul_pos h.1 z⟩ b h.2⟩
    else 0

/-- Explicit evaluation formula for `twistedHecke`. -/
theorem twistedHecke_apply (n : ℕ) (f : ℕ → ℍ → ℂ) (z : ℍ) :
    twistedHecke n f z =
      (1 / (n : ℂ)) * ∑ a ∈ n.divisors, ∑ b ∈ Finset.range (n / a),
        if h : 0 < a ∧ 0 < n / a then
          f a ⟨((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((n / a : ℕ) : ℂ), by
            simpa [mul_comm] using UpperHalfPlane.im_add_natCast_div_pos
              ⟨(a : ℂ) * (z : ℂ), UpperHalfPlane.im_natCast_mul_pos h.1 z⟩ b h.2⟩
        else 0 := by
  rw [twistedHecke]

/-! ### Formal $q$-Series Operators $U_p$, $V_p$, $T_n$, and $\widehat{T}_n$ -/

section FormalLaurentOperators

variable {R : Type*} [CommRing R]

/-- The formal Atkin $U_p$ operator on Laurent series: $(U_p f)|_{q^k} = f|_{q^{pk}}$ for $p \ge 1$
(and $0$ if $p = 0$). -/
noncomputable def atkinULaurent (p : ℕ) (f : R⸨X⸩) : R⸨X⸩ :=
  if hp : 0 < p then
    { coeff := fun k ↦ f.coeff ((p : ℤ) * k)
      isPWO_support' := by
        have hsub : Function.support (fun k : ℤ ↦ f.coeff ((p : ℤ) * k)) ⊆
            (fun m : ℤ ↦ m / (p : ℤ)) '' f.support := by
          intro k hk
          refine ⟨(p : ℤ) * k, hk, ?_⟩
          exact Int.mul_ediv_cancel_left k (Int.natCast_ne_zero.mpr hp.ne')
        refine Set.IsPWO.mono ?_ hsub
        exact f.isPWO_support.image_of_monotone fun a b hab ↦
          Int.ediv_le_ediv (Int.natCast_pos.mpr hp) hab }
  else 0

/-- Coefficient formula for `atkinULaurent` at $p \ge 1$. -/
@[simp, grind =]
theorem coeff_atkinULaurent {p : ℕ} (hp : 0 < p) (f : R⸨X⸩) (k : ℤ) :
    (atkinULaurent p f).coeff k = f.coeff ((p : ℤ) * k) := by
  simp [atkinULaurent, hp]

/-- The formal Adams $V_p$ operator on Laurent series: $(V_p f)(q) = f(q^p)$ for $p \ge 1$
(and $0$ if $p = 0$). -/
noncomputable def adamsVLaurent (p : ℕ) (f : R⸨X⸩) : R⸨X⸩ :=
  if hp : 0 < p then
    { coeff := fun k ↦ if (p : ℤ) ∣ k then f.coeff (k / (p : ℤ)) else 0
      isPWO_support' := by
        have hsub : Function.support
              (fun k : ℤ ↦ if (p : ℤ) ∣ k then f.coeff (k / (p : ℤ)) else 0) ⊆
            (fun m : ℤ ↦ (p : ℤ) * m) '' f.support := by
          intro k hk
          simp only [Function.mem_support, ne_eq] at hk
          split_ifs at hk with hdvd
          · refine ⟨k / (p : ℤ), hk, ?_⟩
            exact Int.mul_ediv_cancel' hdvd
          · exact absurd rfl hk
        refine Set.IsPWO.mono ?_ hsub
        exact f.isPWO_support.image_of_monotone fun a b hab ↦
          mul_le_mul_of_nonneg_left hab (Int.natCast_nonneg p) }
  else 0

/-- Coefficient formula for `adamsVLaurent` at $p \ge 1$. -/
@[simp, grind =]
theorem coeff_adamsVLaurent {p : ℕ} (hp : 0 < p) (f : R⸨X⸩) (k : ℤ) :
    (adamsVLaurent p f).coeff k = if (p : ℤ) ∣ k then f.coeff (k / (p : ℤ)) else 0 := by
  simp [adamsVLaurent, hp]

/-- The formal weight-zero twisted Hecke operator $\widehat{T}_n$ on a family of formal Laurent
series $\{f^{(a)}\}_{a \ge 1}$ over a commutative $\mathbb{Q}$-algebra $R$:
$$\widehat{T}_n(f) = \frac{1}{n} \sum_{a \mid n} (n / a)\, V_a\bigl(U_{n/a}(f^{(a)})\bigr).$$ -/
noncomputable def twistedHeckeLaurent [Algebra ℚ R] (n : ℕ) (f : ℕ → R⸨X⸩) : R⸨X⸩ :=
  (algebraMap ℚ R (n : ℚ)⁻¹) •
    ∑ a ∈ n.divisors, ((n / a : ℕ) : R) • adamsVLaurent a (atkinULaurent (n / a) (f a))

/-- Explicit defining formula for `twistedHeckeLaurent`. -/
theorem twistedHeckeLaurent_def [Algebra ℚ R] (n : ℕ) (f : ℕ → R⸨X⸩) :
    twistedHeckeLaurent n f =
      (algebraMap ℚ R (n : ℚ)⁻¹) •
        ∑ a ∈ n.divisors, ((n / a : ℕ) : R) • adamsVLaurent a (atkinULaurent (n / a) (f a)) := by
  rw [twistedHeckeLaurent]

/-- The formal weight-zero classical Hecke operator $T_n$ on a single Laurent series $f$, obtained
as the untwisted specialization $f^{(a)} = f$ of `twistedHeckeLaurent`. -/
noncomputable def heckeLaurent [Algebra ℚ R] (n : ℕ) (f : R⸨X⸩) : R⸨X⸩ :=
  twistedHeckeLaurent n (fun _ ↦ f)

/-- Explicit defining formula for `heckeLaurent`. -/
theorem heckeLaurent_def [Algebra ℚ R] (n : ℕ) (f : R⸨X⸩) :
    heckeLaurent n f = twistedHeckeLaurent n (fun _ ↦ f) := by
  rw [heckeLaurent]

end FormalLaurentOperators

end Papers.arxiv_2106_01162

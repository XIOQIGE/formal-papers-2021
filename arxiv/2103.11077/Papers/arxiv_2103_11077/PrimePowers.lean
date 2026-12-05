module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bohra, A. Satyanarayana Reddy,
   "Permanents of $2\times 2$ Matrices Modulo $n$", arXiv:2103.11077 (v1),
   https://arxiv.org/abs/2103.11077. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11077.Multiplicativity

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.LinearCombination

/-!
# Prime-Power Evaluation, GCD Invariance, and Partition Identities for $g_n(x)$

Formalizes Remark 2.1, Equation (2), Proposition 2.3, Corollary 2.5, and Corollary 2.6 of Bohra and
Reddy, together with the GCD invariance and divisor-partition identities for $|F_n(x)|$ and
$g_n(x)$.

## Main declarations

* `Papers.arxiv_2103_11077.isUnit_entry_of_mem_glPermSet_zero`: every entry of a matrix in
  $G_n(0)$ is a unit in $\mathbb{Z}/n\mathbb{Z}$.
* `Papers.arxiv_2103_11077.g_prime_pow_zero`: $g_{p^k}(0) = (p^k - p^{k-1})^3$ for odd primes
  $p$ and $k \ge 1$.
* `Papers.arxiv_2103_11077.g_prime_pow_of_dvd`: $g_{p^k}(x) = g_{p^k}(0)$ whenever $p \mid x$.
* `Papers.arxiv_2103_11077.g_two_pow_zero`: $g_{2^k}(0) = 0$ for $k \ge 1$.
* `Papers.arxiv_2103_11077.g_prime_pow_of_not_dvd`: $g_{p^k}(x) = g_{p^k}(1)$ whenever
  $p \nmid x$.
* `Papers.arxiv_2103_11077.g_eq_of_gcd_eq`: GCD invariance $g_n(a) = g_n(b)$ whenever
  $\gcd(a, n) = \gcd(b, n)$.
* `Papers.arxiv_2103_11077.sum_totient_mul_g`:
  $|\mathrm{GL}_2(\mathbb{Z}/n\mathbb{Z})| = \sum_{d \mid n} \varphi(n/d)\, g_n(d)$.
* `Papers.arxiv_2103_11077.g_prime_pow_one`: $g_{p^k}(1) = p^{3(k-1)}(p - 1)(p^2 + 1)$ for odd
  primes $p$ and $k \ge 1$.
* `Papers.arxiv_2103_11077.g_two_pow_one`: $g_{2^k}(1) = 6 \cdot 8^{k-1}$ for $k \ge 1$.

## Source correspondence

* Section 1 (``): GCD invariance and divisor partition of $|F_n(x)|$
  (`main.tex:226-230`) for `arXiv:2103.11077v1`.
* Section 2 (``): Remark `\ref{rem:rp}` (`main.tex:258-265`), Equation
  `\eqref{eq-two}` (`main.tex:266-269`), Proposition `\ref{pro:zero}` (`main.tex:288-353`),
  Corollary `\ref{thm:main}` (`main.tex:361-372`), and the explicit prime-power formulas
  (`main.tex:374-386`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for global conventions and errata.
-/

public section

namespace Papers.arxiv_2103_11077

/-- Every entry of a matrix $A \in G_n(0)$ is a unit in $\mathbb{Z}/n\mathbb{Z}$. -/
theorem isUnit_entry_of_mem_glPermSet_zero {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n)} (hA : A ∈ glPermSet n 0)
    (i j : Fin 2) : IsUnit (A i j) := by
  have hperm := mem_glPermSet_iff.mp hA
  rw [permanent_fin_two, Int.cast_zero] at hperm
  have hdet : IsUnit (A.1.det) := A.det.isUnit
  rw [Matrix.det_fin_two] at hdet
  have h00 : A 0 0 * (2 * A 1 1) = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by linear_combination hperm
  have h01 : A 0 1 * (-2 * A 1 0) = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by linear_combination -hperm
  have h10 : A 1 0 * (-2 * A 0 1) = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by linear_combination -hperm
  have h11 : A 1 1 * (2 * A 0 0) = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by linear_combination hperm
  fin_cases i <;> fin_cases j
  · exact isUnit_of_mul_isUnit_left (h00.symm ▸ hdet)
  · exact isUnit_of_mul_isUnit_left (h01.symm ▸ hdet)
  · exact isUnit_of_mul_isUnit_left (h10.symm ▸ hdet)
  · exact isUnit_of_mul_isUnit_left (h11.symm ▸ hdet)

/-- For $n > 0$, every entry of $A \in G_n(0)$ has residue coprime to $n$. -/
theorem coprime_entry_val_of_mem_glPermSet_zero {n : ℕ} [NeZero n]
    {A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n)} (hA : A ∈ glPermSet n 0)
    (i j : Fin 2) : Nat.Coprime (A i j).val n := by
  have hu := isUnit_entry_of_mem_glPermSet_zero hA i j
  rw [← ZMod.natCast_zmod_val (A i j), ZMod.isUnit_iff_coprime] at hu
  exact hu

private lemma isUnit_two_mul_of_odd_prime_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {u v : (ZMod (p ^ k))ˣ} : IsUnit (-(2 : ZMod (p ^ k)) * u.1 * v.1) := by
  by_cases hk : k = 0
  · subst hk
    have : Subsingleton (ZMod (p ^ 0)) := by
      rw [pow_zero]
      infer_instance
    rw [Subsingleton.elim (-(2 : ZMod (p ^ 0)) * u.1 * v.1) 1]
    exact isUnit_one
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    have h2 : IsUnit (2 : ZMod (p ^ k)) := by
      have hcast : ((2 : ℕ) : ZMod (p ^ k)) = (2 : ZMod (p ^ k)) := Nat.cast_two
      rw [← hcast, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hkpos]
      exact (hp.coprime_iff_not_dvd.mpr (by
        intro hdvd
        have hle := Nat.le_of_dvd (by decide) hdvd
        have hge := hp.two_le
        omega)).symm
    exact ((h2.neg).mul u.isUnit).mul v.isUnit

/-- Bijection between $G_{p^k}(0)$ and $((\mathbb{Z}/p^k\mathbb{Z})^\times)^3$ for an odd prime
$p$, sending $A$ to $(A_{00}, A_{01}, A_{10})$ with inverse $(a, b, c) \mapsto
\begin{bmatrix} a & b \\ c & -a^{-1}bc \end{bmatrix}$. -/
noncomputable def glPermSetOddPrimePowZeroEquiv {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    glPermSet (p ^ k) 0 ≃
      (ZMod (p ^ k))ˣ × (ZMod (p ^ k))ˣ × (ZMod (p ^ k))ˣ where
  toFun A :=
    ((isUnit_entry_of_mem_glPermSet_zero A.2 0 0).unit,
      (isUnit_entry_of_mem_glPermSet_zero A.2 0 1).unit,
      (isUnit_entry_of_mem_glPermSet_zero A.2 1 0).unit)
  invFun T :=
    let a := T.1
    let b := T.2.1
    let c := T.2.2
    let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) :=
      Matrix.of ![![a.1, b.1], ![c.1, -(a⁻¹.1 * b.1 * c.1)]]
    have hdet : IsUnit M.det := by
      rw [Matrix.det_fin_two]
      have heq : M 0 0 * M 1 1 - M 0 1 * M 1 0 = -(2 : ZMod (p ^ k)) * b.1 * c.1 := by
        simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc
          a.1 * -(a⁻¹.1 * b.1 * c.1) - b.1 * c.1 =
              -((a.1 * a⁻¹.1) * b.1 * c.1) - b.1 * c.1 := by ring
          _ = -(1 * b.1 * c.1) - b.1 * c.1 := by rw [Units.mul_inv]
          _ = -(2 : ZMod (p ^ k)) * b.1 * c.1 := by ring
      rw [heq]
      exact isUnit_two_mul_of_odd_prime_pow hp hp2
    ⟨Matrix.GeneralLinearGroup.mk'' M hdet, by
      rw [mem_glPermSet_iff, permanent_fin_two, Int.cast_zero]
      change M 0 0 * M 1 1 + M 0 1 * M 1 0 = 0
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc
        a.1 * -(a⁻¹.1 * b.1 * c.1) + b.1 * c.1 =
            -((a.1 * a⁻¹.1) * b.1 * c.1) + b.1 * c.1 := by ring
        _ = -(1 * b.1 * c.1) + b.1 * c.1 := by rw [Units.mul_inv]
        _ = 0 := by ring⟩
  left_inv A := by
    ext i j
    dsimp only
    have hperm := mem_glPermSet_iff.mp A.2
    rw [permanent_fin_two, Int.cast_zero] at hperm
    have ha : IsUnit (A.1 0 0) := isUnit_entry_of_mem_glPermSet_zero A.2 0 0
    fin_cases i <;> fin_cases j
    · change ha.unit.1 = A.1 0 0
      exact IsUnit.unit_spec ha
    · change (isUnit_entry_of_mem_glPermSet_zero A.2 0 1).unit.1 = A.1 0 1
      exact IsUnit.unit_spec _
    · change (isUnit_entry_of_mem_glPermSet_zero A.2 1 0).unit.1 = A.1 1 0
      exact IsUnit.unit_spec _
    · change -(ha.unit⁻¹.1 * (isUnit_entry_of_mem_glPermSet_zero A.2 0 1).unit.1 *
          (isUnit_entry_of_mem_glPermSet_zero A.2 1 0).unit.1) = A.1 1 1
      rw [IsUnit.unit_spec, IsUnit.unit_spec]
      apply ha.mul_left_cancel
      calc
        A.1 0 0 * -(ha.unit⁻¹.1 * A.1 0 1 * A.1 1 0) =
            -((A.1 0 0 * ha.unit⁻¹.1) * A.1 0 1 * A.1 1 0) := by ring
        _ = -(1 * A.1 0 1 * A.1 1 0) := by rw [ha.mul_val_inv]
        _ = A.1 0 0 * A.1 1 1 := by linear_combination -hperm
  right_inv T := by
    rcases T with ⟨a, b, c⟩
    dsimp only
    refine Prod.ext (Units.ext ?_) (Prod.ext (Units.ext ?_) (Units.ext ?_))
    · exact IsUnit.unit_spec _
    · exact IsUnit.unit_spec _
    · exact IsUnit.unit_spec _

@[simp]
theorem glPermSetOddPrimePowZeroEquiv_apply_fst {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (A : glPermSet (p ^ k) 0) :
    ((glPermSetOddPrimePowZeroEquiv hp hp2 A).1 : ZMod (p ^ k)) = A.1 0 0 := by
  exact IsUnit.unit_spec _

@[simp]
theorem glPermSetOddPrimePowZeroEquiv_apply_snd_fst {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (A : glPermSet (p ^ k) 0) :
    ((glPermSetOddPrimePowZeroEquiv hp hp2 A).2.1 : ZMod (p ^ k)) = A.1 0 1 := by
  exact IsUnit.unit_spec _

@[simp]
theorem glPermSetOddPrimePowZeroEquiv_apply_snd_snd {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (A : glPermSet (p ^ k) 0) :
    ((glPermSetOddPrimePowZeroEquiv hp hp2 A).2.2 : ZMod (p ^ k)) = A.1 1 0 := by
  exact IsUnit.unit_spec _

@[simp]
theorem glPermSetOddPrimePowZeroEquiv_symm_apply_zero_zero {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (T : (ZMod (p ^ k))ˣ × (ZMod (p ^ k))ˣ × (ZMod (p ^ k))ˣ) :
    ((glPermSetOddPrimePowZeroEquiv hp hp2).symm T).1 0 0 = T.1.1 := by rfl

@[simp]
theorem glPermSetOddPrimePowZeroEquiv_symm_apply_zero_one {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (T : (ZMod (p ^ k))ˣ × (ZMod (p ^ k))ˣ × (ZMod (p ^ k))ˣ) :
    ((glPermSetOddPrimePowZeroEquiv hp hp2).symm T).1 0 1 = T.2.1.1 := by rfl

@[simp]
theorem glPermSetOddPrimePowZeroEquiv_symm_apply_one_zero {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (T : (ZMod (p ^ k))ˣ × (ZMod (p ^ k))ˣ × (ZMod (p ^ k))ˣ) :
    ((glPermSetOddPrimePowZeroEquiv hp hp2).symm T).1 1 0 = T.2.2.1 := by rfl

@[simp]
theorem glPermSetOddPrimePowZeroEquiv_symm_apply_one_one {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (T : (ZMod (p ^ k))ˣ × (ZMod (p ^ k))ˣ × (ZMod (p ^ k))ˣ) :
    ((glPermSetOddPrimePowZeroEquiv hp hp2).symm T).1 1 1 =
      -(T.1⁻¹.1 * T.2.1.1 * T.2.2.1) := by rfl

/-- For an odd prime $p$ and any $k \in \mathbb{N}$, $g_{p^k}(0) = \varphi(p^k)^3$. -/
theorem g_prime_pow_zero_eq_totient_cube {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    g (p ^ k) 0 = (Nat.totient (p ^ k)) ^ 3 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [g_def, Nat.card_congr (glPermSetOddPrimePowZeroEquiv hp hp2), Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  ring

/-- Equation (2): for an odd prime $p$ and $k \ge 1$,
$g_{p^k}(0) = (p^k - p^{k-1})^3$. -/
theorem g_prime_pow_zero {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    g (p ^ k) 0 = (p ^ k - p ^ (k - 1)) ^ 3 := by
  rw [g_prime_pow_zero_eq_totient_cube hp hp2 k, Nat.totient_prime_pow hp hk]
  congr 1
  calc
    p ^ (k - 1) * (p - 1) = p ^ (k - 1) * p - p ^ (k - 1) * 1 := Nat.mul_sub _ _ _
    _ = p ^ k - p ^ (k - 1) := by rw [← pow_succ, Nat.sub_add_cancel hk, mul_one]

private lemma zmod_two_eq_one_of_isUnit {z : ZMod 2} (hz : IsUnit z) : z = 1 := by
  fin_cases z
  · exact absurd hz not_isUnit_zero
  · rfl

/-- For $k \ge 1$, $g_{2^k}(0) = 0$. -/
theorem g_two_pow_zero {k : ℕ} (hk : 0 < k) : g (2 ^ k) 0 = 0 := by
  rw [g_def]
  have : IsEmpty (glPermSet (2 ^ k) 0) := by
    refine ⟨fun A ↦ ?_⟩
    have h00 := isUnit_entry_of_mem_glPermSet_zero A.2 0 0
    have h01 := isUnit_entry_of_mem_glPermSet_zero A.2 0 1
    have h10 := isUnit_entry_of_mem_glPermSet_zero A.2 1 0
    have h11 := isUnit_entry_of_mem_glPermSet_zero A.2 1 1
    let f : ZMod (2 ^ k) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 hk.ne') (ZMod 2)
    have hu00 : f (A.1 0 0) = 1 := zmod_two_eq_one_of_isUnit (h00.map f)
    have hu01 : f (A.1 0 1) = 1 := zmod_two_eq_one_of_isUnit (h01.map f)
    have hu10 : f (A.1 1 0) = 1 := zmod_two_eq_one_of_isUnit (h10.map f)
    have hu11 : f (A.1 1 1) = 1 := zmod_two_eq_one_of_isUnit (h11.map f)
    have hdet2 : IsUnit (f A.1.1.det) := A.1.det.isUnit.map f
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, hu00, hu01, hu10, hu11] at hdet2
    simp at hdet2
  exact Nat.card_of_isEmpty

private lemma isUnit_of_isUnit_add_prime_pow {p k i : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hi : 0 < i) {u : ZMod (p ^ k)} (hu : IsUnit u) :
    IsUnit (u + (p ^ i : ZMod (p ^ k))) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let f : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have hf_pi : f (p ^ i : ZMod (p ^ k)) = 0 := by
    rw [map_pow, map_natCast, ZMod.natCast_self, zero_pow hi.ne']
  have hfu : f u ≠ 0 := (hu.map f).ne_zero
  rw [← ZMod.natCast_zmod_val (u + (p ^ i : ZMod (p ^ k))), ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff hk, Nat.coprime_comm, hp.coprime_iff_not_dvd,
    ← ZMod.natCast_eq_zero_iff, ← map_natCast f, ZMod.natCast_zmod_val, map_add, hf_pi, add_zero]
  exact hfu

/-- For a prime $p$ and $k, i \ge 1$, the $(0, 0)$-entry of any $B \in G_{p^k}(p^i)$ is a unit
in $\mathbb{Z}/p^k\mathbb{Z}$. -/
theorem isUnit_entry00_of_mem_glPermSet_prime_pow {p k i : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hi : 0 < i) {B : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ k))}
    (hB : B ∈ glPermSet (p ^ k) ((p : ℤ) ^ i)) : IsUnit (B 0 0) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let f : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have hf_pi : f (p ^ i : ZMod (p ^ k)) = 0 := by
    rw [map_pow, map_natCast, ZMod.natCast_self, zero_pow hi.ne']
  have hperm : B 0 0 * B 1 1 + B 0 1 * B 1 0 = (p ^ i : ZMod (p ^ k)) := by
    simpa [permanent_fin_two] using mem_glPermSet_iff.mp hB
  have hf_perm : f (B 0 0) * f (B 1 1) + f (B 0 1) * f (B 1 0) = 0 := by
    have h0 := congrArg f hperm
    rw [map_add, map_mul, map_mul, hf_pi] at h0
    exact h0
  have hdet : IsUnit (f B.1.det) := B.det.isUnit.map f
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at hdet
  have hb00 : f (B 0 0) ≠ 0 := by
    intro hz
    rw [hz, zero_mul, zero_add] at hf_perm
    rw [hz, zero_mul, zero_sub, hf_perm, neg_zero] at hdet
    exact not_isUnit_zero hdet
  rw [← ZMod.natCast_zmod_val (B 0 0), ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff hk, Nat.coprime_comm, hp.coprime_iff_not_dvd,
    ← ZMod.natCast_eq_zero_iff, ← map_natCast f, ZMod.natCast_zmod_val]
  exact hb00

private noncomputable def shearGL {p k i : ℕ} (hp : p.Prime) (hk : 0 < k) (hi : 0 < i)
    (A : glPermSet (p ^ k) 0) : glPermSet (p ^ k) ((p : ℤ) ^ i) :=
  let ha := isUnit_entry_of_mem_glPermSet_zero A.2 0 0
  let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) :=
    Matrix.of ![![A.1 0 0, A.1 0 1], ![A.1 1 0, A.1 1 1 + ha.unit⁻¹.1 * (p ^ i : ZMod (p ^ k))]]
  have hdet : IsUnit M.det := by
    rw [Matrix.det_fin_two]
    have heq : M 0 0 * M 1 1 - M 0 1 * M 1 0 =
        A.1.1.det + (p ^ i : ZMod (p ^ k)) := by
      rw [Matrix.det_fin_two]
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc
        A.1 0 0 * (A.1 1 1 + ha.unit⁻¹.1 * (p ^ i : ZMod (p ^ k))) - A.1 0 1 * A.1 1 0 =
            A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 +
              (A.1 0 0 * ha.unit⁻¹.1) * (p ^ i : ZMod (p ^ k)) := by ring
        _ = A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 + (p ^ i : ZMod (p ^ k)) := by
            rw [ha.mul_val_inv, one_mul]
    rw [heq]
    exact isUnit_of_isUnit_add_prime_pow hp hk hi A.1.det.isUnit
  ⟨Matrix.GeneralLinearGroup.mk'' M hdet, by
    rw [mem_glPermSet_iff, permanent_fin_two, Int.cast_pow, Int.cast_natCast]
    change M 0 0 * M 1 1 + M 0 1 * M 1 0 = (p ^ i : ZMod (p ^ k))
    have hperm := mem_glPermSet_iff.mp A.2
    rw [permanent_fin_two, Int.cast_zero] at hperm
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      A.1 0 0 * (A.1 1 1 + ha.unit⁻¹.1 * (p ^ i : ZMod (p ^ k))) + A.1 0 1 * A.1 1 0 =
          (A.1 0 0 * A.1 1 1 + A.1 0 1 * A.1 1 0) +
            (A.1 0 0 * ha.unit⁻¹.1) * (p ^ i : ZMod (p ^ k)) := by ring
      _ = (p ^ i : ZMod (p ^ k)) := by
          rw [hperm, zero_add, ha.mul_val_inv, one_mul]⟩

private noncomputable def unshearGL {p k i : ℕ} (hp : p.Prime) (hk : 0 < k) (hi : 0 < i)
    (B : glPermSet (p ^ k) ((p : ℤ) ^ i)) : glPermSet (p ^ k) 0 :=
  let hb := isUnit_entry00_of_mem_glPermSet_prime_pow hp hk hi B.2
  let N : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) :=
    Matrix.of ![![B.1 0 0, B.1 0 1], ![B.1 1 0, B.1 1 1 - hb.unit⁻¹.1 * (p ^ i : ZMod (p ^ k))]]
  have hdet : IsUnit N.det := by
    have hdet_add : N.det + (p ^ i : ZMod (p ^ k)) = B.1.1.det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [N, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc
        B.1 0 0 * (B.1 1 1 - hb.unit⁻¹.1 * (p ^ i : ZMod (p ^ k))) - B.1 0 1 * B.1 1 0 +
            (p ^ i : ZMod (p ^ k)) =
            B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 -
              (B.1 0 0 * hb.unit⁻¹.1) * (p ^ i : ZMod (p ^ k)) + (p ^ i : ZMod (p ^ k)) := by
          ring
        _ = B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 := by
            rw [hb.mul_val_inv, one_mul, sub_add_cancel]
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    have : Fact p.Prime := ⟨hp⟩
    let f : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
    have hf_pi : f (p ^ i : ZMod (p ^ k)) = 0 := by
      rw [map_pow, map_natCast, ZMod.natCast_self, zero_pow hi.ne']
    have hfN : f N.det ≠ 0 := by
      have h0 := congrArg f hdet_add
      rw [map_add, hf_pi, add_zero] at h0
      rw [h0]
      exact (B.1.det.isUnit.map f).ne_zero
    rw [← ZMod.natCast_zmod_val N.det, ZMod.isUnit_iff_coprime,
      Nat.coprime_pow_right_iff hk, Nat.coprime_comm, hp.coprime_iff_not_dvd,
      ← ZMod.natCast_eq_zero_iff, ← map_natCast f, ZMod.natCast_zmod_val]
    exact hfN
  ⟨Matrix.GeneralLinearGroup.mk'' N hdet, by
    rw [mem_glPermSet_iff, permanent_fin_two, Int.cast_zero]
    change N 0 0 * N 1 1 + N 0 1 * N 1 0 = 0
    have hperm : B.1 0 0 * B.1 1 1 + B.1 0 1 * B.1 1 0 = (p ^ i : ZMod (p ^ k)) := by
      simpa [permanent_fin_two] using mem_glPermSet_iff.mp B.2
    simp only [N, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      B.1 0 0 * (B.1 1 1 - hb.unit⁻¹.1 * (p ^ i : ZMod (p ^ k))) + B.1 0 1 * B.1 1 0 =
          (B.1 0 0 * B.1 1 1 + B.1 0 1 * B.1 1 0) -
            (B.1 0 0 * hb.unit⁻¹.1) * (p ^ i : ZMod (p ^ k)) := by ring
      _ = 0 := by
          rw [hperm, hb.mul_val_inv, one_mul, sub_self]⟩

private lemma shearGL_apply {p k i : ℕ} (hp : p.Prime) (hk : 0 < k) (hi : 0 < i)
    (A : glPermSet (p ^ k) 0) :
    ((shearGL hp hk hi A).1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) =
      Matrix.of ![![A.1 0 0, A.1 0 1],
        ![A.1 1 0, A.1 1 1 + (isUnit_entry_of_mem_glPermSet_zero A.2 0 0).unit⁻¹.1 *
          (p ^ i : ZMod (p ^ k))]] :=
  rfl

private lemma unshearGL_apply {p k i : ℕ} (hp : p.Prime) (hk : 0 < k) (hi : 0 < i)
    (B : glPermSet (p ^ k) ((p : ℤ) ^ i)) :
    ((unshearGL hp hk hi B).1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) =
      Matrix.of ![![B.1 0 0, B.1 0 1],
        ![B.1 1 0, B.1 1 1 - (isUnit_entry00_of_mem_glPermSet_prime_pow hp hk hi B.2).unit⁻¹.1 *
          (p ^ i : ZMod (p ^ k))]] :=
  rfl

/-- Shear bijection $\lambda : G_{p^k}(0) \simeq G_{p^k}(p^i)$ for $i \ge 1$, sending
$\begin{bmatrix} a & b \\ c & d \end{bmatrix} \mapsto
\begin{bmatrix} a & b \\ c & d + a^{-1} p^i \end{bmatrix}$. -/
noncomputable def glPermSetShearEquiv {p k i : ℕ} (hp : p.Prime) (hk : 0 < k) (hi : 0 < i) :
    glPermSet (p ^ k) 0 ≃ glPermSet (p ^ k) ((p : ℤ) ^ i) where
  toFun := shearGL hp hk hi
  invFun := unshearGL hp hk hi
  left_inv A := by
    ext r s
    rw [unshearGL_apply]
    generalize isUnit_entry00_of_mem_glPermSet_prime_pow hp hk hi (shearGL hp hk hi A).2 = hb
    revert hb
    rw [shearGL_apply]
    intro hb
    fin_cases r <;> fin_cases s <;> try rfl
    exact add_sub_cancel_right (A.1 1 1) (hb.unit⁻¹.1 * (p ^ i : ZMod (p ^ k)))
  right_inv B := by
    ext r s
    rw [shearGL_apply]
    generalize isUnit_entry_of_mem_glPermSet_zero (unshearGL hp hk hi B).2 0 0 = ha
    revert ha
    rw [unshearGL_apply]
    intro ha
    fin_cases r <;> fin_cases s <;> try rfl
    exact sub_add_cancel (B.1 1 1) (ha.unit⁻¹.1 * (p ^ i : ZMod (p ^ k)))

@[simp]
theorem glPermSetShearEquiv_apply_zero_zero {p k i : ℕ} (hp : p.Prime) (hk : 0 < k) (hi : 0 < i)
    (A : glPermSet (p ^ k) 0) :
    (glPermSetShearEquiv hp hk hi A).1 0 0 = A.1 0 0 := by rfl

@[simp]
theorem glPermSetShearEquiv_apply_zero_one {p k i : ℕ} (hp : p.Prime) (hk : 0 < k) (hi : 0 < i)
    (A : glPermSet (p ^ k) 0) :
    (glPermSetShearEquiv hp hk hi A).1 0 1 = A.1 0 1 := by rfl

@[simp]
theorem glPermSetShearEquiv_apply_one_zero {p k i : ℕ} (hp : p.Prime) (hk : 0 < k) (hi : 0 < i)
    (A : glPermSet (p ^ k) 0) :
    (glPermSetShearEquiv hp hk hi A).1 1 0 = A.1 1 0 := by rfl

@[simp]
theorem glPermSetShearEquiv_apply_one_one {p k i : ℕ} (hp : p.Prime) (hk : 0 < k) (hi : 0 < i)
    (A : glPermSet (p ^ k) 0) :
    (glPermSetShearEquiv hp hk hi A).1 1 1 =
      A.1 1 1 + (isUnit_entry_of_mem_glPermSet_zero A.2 0 0).unit⁻¹.1 *
        (p ^ i : ZMod (p ^ k)) := by rfl

theorem glPermSetShearEquiv_apply_one_one_mul {p k i : ℕ} (hp : p.Prime) (hk : 0 < k) (hi : 0 < i)
    (A : glPermSet (p ^ k) 0) :
    A.1 0 0 * ((glPermSetShearEquiv hp hk hi A).1 1 1 - A.1 1 1) =
      (p ^ i : ZMod (p ^ k)) := by
  rw [glPermSetShearEquiv_apply_one_one, add_sub_cancel_left, ← mul_assoc,
    (isUnit_entry_of_mem_glPermSet_zero A.2 0 0).mul_val_inv, one_mul]

@[simp]
theorem glPermSetShearEquiv_symm_apply_zero_zero {p k i : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hi : 0 < i) (B : glPermSet (p ^ k) ((p : ℤ) ^ i)) :
    ((glPermSetShearEquiv hp hk hi).symm B).1 0 0 = B.1 0 0 := by rfl

@[simp]
theorem glPermSetShearEquiv_symm_apply_zero_one {p k i : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hi : 0 < i) (B : glPermSet (p ^ k) ((p : ℤ) ^ i)) :
    ((glPermSetShearEquiv hp hk hi).symm B).1 0 1 = B.1 0 1 := by rfl

@[simp]
theorem glPermSetShearEquiv_symm_apply_one_zero {p k i : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hi : 0 < i) (B : glPermSet (p ^ k) ((p : ℤ) ^ i)) :
    ((glPermSetShearEquiv hp hk hi).symm B).1 1 0 = B.1 1 0 := by rfl

@[simp]
theorem glPermSetShearEquiv_symm_apply_one_one {p k i : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hi : 0 < i) (B : glPermSet (p ^ k) ((p : ℤ) ^ i)) :
    ((glPermSetShearEquiv hp hk hi).symm B).1 1 1 =
      B.1 1 1 - (isUnit_entry00_of_mem_glPermSet_prime_pow hp hk hi B.2).unit⁻¹.1 *
        (p ^ i : ZMod (p ^ k)) := by rfl

private def scaleRow1 {R : Type*} [CommRing R] (u : Rˣ) :
    Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![u.1, 0], ![0, 1]]
  inv := Matrix.of ![![u.inv, 0], ![0, 1]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma scaleRow1_mul_apply {R : Type*} [CommRing R] (u : Rˣ)
    (A : Matrix.GeneralLinearGroup (Fin 2) R) :
    Matrix.permanent ((scaleRow1 u * A : Matrix.GeneralLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) = u.1 * Matrix.permanent (A : Matrix (Fin 2) (Fin 2) R) := by
  rw [permanent_fin_two, permanent_fin_two]
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, scaleRow1,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, add_zero, one_mul, zero_add]
  ring

private lemma scaleRow1_mul_scaleRow1 {R : Type*} [CommRing R] (u v : Rˣ) :
    scaleRow1 u * scaleRow1 v = scaleRow1 (u * v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaleRow1, Matrix.mul_apply]

private lemma scaleRow1_one {R : Type*} [CommRing R] :
    scaleRow1 (1 : Rˣ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaleRow1]

/-- Proposition 2.3(i): for a prime $p$, $k \ge 1$, and $x \in \mathbb{Z}$ with $p \mid x$,
$g_{p^k}(x) = g_{p^k}(0)$. -/
theorem g_prime_pow_of_dvd {p k : ℕ} (hp : p.Prime) (hk : 0 < k) {x : ℤ}
    (hdvd : (p : ℤ) ∣ x) : g (p ^ k) x = g (p ^ k) 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  by_cases hx0 : (x : ZMod (p ^ k)) = 0
  · exact g_eq_of_intCast_eq (hx0.trans Int.cast_zero.symm)
  · let r : ℕ := (x : ZMod (p ^ k)).val
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hz ↦
      hx0 ((ZMod.val_eq_zero (x : ZMod (p ^ k))).mp hz)
    have hp_dvd_r : p ∣ r := by
      have : Fact p.Prime := ⟨hp⟩
      rw [← ZMod.natCast_eq_zero_iff]
      have hcast :
          ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) (x : ZMod (p ^ k)) = (r : ZMod p) := by
        rw [← ZMod.natCast_zmod_val (x : ZMod (p ^ k)), map_natCast]
      rw [← hcast, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd
    let i : ℕ := r.factorization p
    have hi_pos : 0 < i := hp.factorization_pos_of_dvd hr_pos.ne' hp_dvd_r
    have hpi_dvd : p ^ i ∣ r := Nat.ordProj_dvd r p
    let m : ℕ := r / p ^ i
    have hr_eq : r = p ^ i * m := (Nat.mul_div_cancel' hpi_dvd).symm
    have hp_ndvd_m : ¬ (p ∣ m) := by
      have hm_ne : m ≠ 0 := fun hz ↦ by
        rw [hz, mul_zero] at hr_eq
        omega
      have hfact : r.factorization p = i + m.factorization p := by
        rw [hr_eq, Nat.factorization_mul (pow_ne_zero i hp.ne_zero) hm_ne,
          Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
      have hm_fact : m.factorization p = 0 := by omega
      intro hdvd_m
      have hpos := hp.factorization_pos_of_dvd hm_ne hdvd_m
      omega
    have hm_unit : IsUnit ((m : ℤ) : ZMod (p ^ k)) := by
      rw [Int.cast_natCast, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hk,
        Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr hp_ndvd_m
    rcases hm_unit with ⟨um, hum⟩
    have hx_eq :
        (x : ZMod (p ^ k)) = ((m : ℤ) : ZMod (p ^ k)) * ((p ^ i : ℕ) : ZMod (p ^ k)) := by
      rw [← ZMod.natCast_zmod_val (x : ZMod (p ^ k))]
      change (r : ZMod (p ^ k)) = _
      rw [hr_eq, Nat.cast_mul, Int.cast_natCast, mul_comm]
    have hmul_equiv : glPermSet (p ^ k) ((p : ℤ) ^ i) ≃ glPermSet (p ^ k) x := by
      refine
        { toFun := fun A ↦ ⟨scaleRow1 um * A.1, ?_⟩
          invFun := fun B ↦ ⟨scaleRow1 um⁻¹ * B.1, ?_⟩
          left_inv := fun A ↦ Subtype.ext (by
            dsimp only
            rw [← mul_assoc, scaleRow1_mul_scaleRow1, inv_mul_cancel, scaleRow1_one, one_mul])
          right_inv := fun B ↦ Subtype.ext (by
            dsimp only
            rw [← mul_assoc, scaleRow1_mul_scaleRow1, mul_inv_cancel, scaleRow1_one, one_mul]) }
      · rw [mem_glPermSet_iff, scaleRow1_mul_apply]
        have hA := mem_glPermSet_iff.mp A.2
        rw [Int.cast_pow, Int.cast_natCast] at hA
        rw [hA, hum, hx_eq, Nat.cast_pow]
      · rw [mem_glPermSet_iff, scaleRow1_mul_apply]
        have hB := mem_glPermSet_iff.mp B.2
        rw [hB, hx_eq, ← hum, ← mul_assoc, Units.inv_mul, one_mul, Int.cast_pow, Int.cast_natCast,
          Nat.cast_pow]
    rw [g_def, g_def, ← Nat.card_congr hmul_equiv,
      ← Nat.card_congr (glPermSetShearEquiv hp hk hi_pos)]

/-- Proposition 2.3(ii): for a prime $p$, $k \ge 1$, and $x \in \mathbb{Z}$ with $p \nmid x$,
$g_{p^k}(x) = g_{p^k}(1)$. -/
theorem g_prime_pow_of_not_dvd {p k : ℕ} (hp : p.Prime) (hk : 0 < k) {x : ℤ}
    (hndvd : ¬ ((p : ℤ) ∣ x)) : g (p ^ k) x = g (p ^ k) 1 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  apply g_eq_g_one_of_isUnit
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_zmod_val (x : ZMod (p ^ k)), ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff hk, Nat.coprime_comm, hp.coprime_iff_not_dvd,
    ← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)),
    ZMod.natCast_zmod_val, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hndvd

/-- Piece-wise formula for $g_{p^k}(x)$ when $p$ is prime and $k \ge 1$. -/
theorem g_prime_pow_ite {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ℤ) :
    g (p ^ k) x = if (p : ℤ) ∣ x then g (p ^ k) 0 else g (p ^ k) 1 := by
  split_ifs with h
  · exact g_prime_pow_of_dvd hp hk h
  · exact g_prime_pow_of_not_dvd hp hk h

/-- For any $n > 0$ and $x \in \mathbb{Z}$, $g_n(x) = g_n(\gcd(x, n))$. -/
theorem g_eq_g_gcd (n : ℕ) [NeZero n] (x : ℤ) :
    g n x = g n (Int.gcd x n) := by
  have hfac := Nat.prod_factorization_pow_eq_self (NeZero.ne n)
  conv_lhs => rw [← hfac, Finsupp.prod]
  have hcop :
      ((n.factorization.support : Set ℕ)).Pairwise fun p q ↦
        (p ^ n.factorization p).Coprime (q ^ n.factorization q) := by
    intro p hp q hq hpq
    exact Nat.Coprime.pow _ _
      ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr fun hdvd ↦
        hpq ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mp hdvd))
  rw [g_prod_of_pairwise_coprime _ _ hcop x]
  conv_rhs => arg 1; rw [← hfac, Finsupp.prod]
  rw [g_prod_of_pairwise_coprime _ _ hcop (Int.gcd x n)]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hk_pos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hdvd_iff : (p : ℤ) ∣ x ↔ (p : ℤ) ∣ (Int.gcd x n : ℤ) := by
    rw [Int.ofNat_dvd_left, Int.gcd_comm, Int.ofNat_dvd]
    exact ⟨fun hpx ↦ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpx,
      fun hpg ↦ dvd_trans hpg (Nat.gcd_dvd_right n x.natAbs)⟩
  rw [g_prime_pow_ite hp_prime hk_pos x, g_prime_pow_ite hp_prime hk_pos (Int.gcd x n)]
  simp only [hdvd_iff]

/-- GCD invariance of $g_n(x)$: if $\gcd(a, n) = \gcd(b, n)$, then $g_n(a) = g_n(b)$. -/
theorem g_eq_of_gcd_eq {n : ℕ} [NeZero n] {a b : ℤ} (h : Int.gcd a n = Int.gcd b n) :
    g n a = g n b := by
  rw [g_eq_g_gcd n a, g_eq_g_gcd n b, h]

private lemma card_glPermSet_mul_unit_eq {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (u : (ZMod (n / d))ˣ) :
    g n ((d * u.1.val : ℕ) : ℤ) = g n d := by
  apply g_eq_of_gcd_eq
  rw [Int.gcd_natCast_natCast, Int.gcd_natCast_natCast]
  have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne n) hd
  have hnd_ne : n / d ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hd).mpr ⟨NeZero.ne n, hd_ne⟩
  have : NeZero (n / d) := ⟨hnd_ne⟩
  have hu_cop : Nat.Coprime u.1.val (n / d) := by
    have hu := u.isUnit
    rw [← ZMod.natCast_zmod_val u.1, ZMod.isUnit_iff_coprime] at hu
    exact hu
  have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  conv_lhs => arg 2; rw [hn_eq]
  rw [Nat.gcd_mul_left, hu_cop.gcd_eq_one, mul_one]
  exact (Nat.gcd_eq_left hd).symm

private lemma card_fiber_gcd_eq_divisor {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    Nat.card { A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) //
      Nat.gcd (Matrix.permanent (A : Matrix (Fin 2) (Fin 2) (ZMod n))).val n = d } =
      Nat.totient (n / d) * g n d := by
  classical
  have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne n) hd
  have hnd_ne : n / d ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hd).mpr ⟨NeZero.ne n, hd_ne⟩
  have : NeZero (n / d) := ⟨hnd_ne⟩
  have hn_eq : d * (n / d) = n := Nat.mul_div_cancel' hd
  let S := Finset.univ.filter fun A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) ↦
    Nat.gcd (Matrix.permanent (A : Matrix (Fin 2) (Fin 2) (ZMod n))).val n = d
  let U := Finset.univ.filter fun u : ZMod (n / d) ↦ IsUnit u
  let proj : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) → ZMod (n / d) := fun A ↦
    (((Matrix.permanent (A : Matrix (Fin 2) (Fin 2) (ZMod n))).val / d : ℕ) : ZMod (n / d))
  have hcardS :
      Nat.card { A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) //
        Nat.gcd (Matrix.permanent (A : Matrix (Fin 2) (Fin 2) (ZMod n))).val n = d } =
        S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmaps : Set.MapsTo proj S U := by
    intro A hA
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    simp only [U, proj, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      ZMod.isUnit_iff_coprime]
    have hcop := Nat.coprime_div_gcd_div_gcd
      (m := (Matrix.permanent (A : Matrix (Fin 2) (Fin 2) (ZMod n))).val) (n := n) (by omega)
    rwa [hA] at hcop
  have hfib : ∀ u ∈ U, (S.filter fun A ↦ proj A = u).card = g n d := by
    intro u hu
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨u_unit, rfl⟩
    have hu_cop : Nat.Coprime u_unit.1.val (n / d) := by
      have h1 := u_unit.isUnit
      rw [← ZMod.natCast_zmod_val u_unit.1, ZMod.isUnit_iff_coprime] at h1
      exact h1
    have hfilter_eq :
        (S.filter fun A ↦ proj A = u_unit.1) =
          Finset.univ.filter fun A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) ↦
            Matrix.permanent (A : Matrix (Fin 2) (Fin 2) (ZMod n)) =
              (((d * u_unit.1.val : ℕ) : ℤ) : ZMod n) := by
      ext A
      simp only [S, proj, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hgcd, hproj⟩
        have hd_dvd : d ∣ (Matrix.permanent (A : Matrix (Fin 2) (Fin 2) (ZMod n))).val := by
          rw [← hgcd]
          exact Nat.gcd_dvd_left _ _
        have hlt1 : (Matrix.permanent (A : Matrix (Fin 2) (Fin 2) (ZMod n))).val / d < n / d := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hd_ne), mul_comm, hn_eq]
          exact ZMod.val_lt _
        have hdiv_eq :
            (Matrix.permanent (A : Matrix (Fin 2) (Fin 2) (ZMod n))).val / d = u_unit.1.val := by
          have hval_eq := congrArg ZMod.val hproj
          rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1] at hval_eq
        have hval_perm :
            (Matrix.permanent (A : Matrix (Fin 2) (Fin 2) (ZMod n))).val = d * u_unit.1.val := by
          rw [← hdiv_eq, Nat.mul_div_cancel' hd_dvd]
        rw [← ZMod.natCast_zmod_val (Matrix.permanent (A : Matrix (Fin 2) (Fin 2) (ZMod n))),
          hval_perm, Int.cast_natCast]
      · intro hperm
        have hlt_prod : d * u_unit.1.val < n := by
          calc
            d * u_unit.1.val < d * (n / d) := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _)
              (Nat.pos_of_ne_zero hd_ne)
            _ = n := hn_eq
        have hval_perm :
            (Matrix.permanent (A : Matrix (Fin 2) (Fin 2) (ZMod n))).val = d * u_unit.1.val := by
          rw [hperm, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_prod]
        refine ⟨?_, ?_⟩
        · rw [hval_perm]
          conv_lhs => arg 2; rw [← hn_eq]
          rw [Nat.gcd_mul_left, hu_cop.gcd_eq_one, mul_one]
        · rw [hval_perm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd_ne),
            ZMod.natCast_zmod_val]
    rw [hfilter_eq, ← card_glPermSet_mul_unit_eq hd u_unit, g_def, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    simp only [mem_glPermSet_iff]
  have hU_card : U.card = Nat.totient (n / d) := by
    rw [← ZMod.card_units_eq_totient (n / d)]
    refine (Finset.card_bij (s := (Finset.univ : Finset (ZMod (n / d))ˣ))
      (fun u _ ↦ u.1) (fun u _ ↦ ?_) (fun _ _ _ _ h ↦ Units.ext h) ?_).symm
    · simp [U, u.isUnit]
    · intro b hb
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rcases hb with ⟨u, rfl⟩
      exact ⟨u, Finset.mem_univ u, rfl⟩
  rw [hcardS, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul, hU_card]

/-- Corollary 2.5: for every $n > 0$,
$|\mathrm{GL}_2(\mathbb{Z}/n\mathbb{Z})| = \sum_{d \mid n} \varphi(n / d)\, g_n(d)$. -/
theorem sum_totient_mul_g (n : ℕ) [NeZero n] :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) =
      ∑ d ∈ n.divisors, Nat.totient (n / d) * g n d := by
  classical
  have hn : n ≠ 0 := NeZero.ne n
  let gmap : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) → ℕ := fun A ↦
    Nat.gcd (Matrix.permanent (A : Matrix (Fin 2) (Fin 2) (ZMod n))).val n
  have hmaps : Set.MapsTo gmap (Finset.univ : Finset (Matrix.GeneralLinearGroup (Fin 2) (ZMod n)))
      n.divisors := by
    intro A _
    simp only [gmap, Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Nat.gcd_dvd_right _ _, hn⟩
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  rw [← card_fiber_gcd_eq_divisor hd_dvd, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma gl_prime_pow_partition (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ k))) =
      Nat.totient (p ^ k) * g (p ^ k) 1 + p ^ (k - 1) * g (p ^ k) 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [sum_totient_mul_g (p ^ k), Nat.divisors_prime_pow hp, Finset.sum_map,
    Finset.sum_range_succ', add_comm]
  simp only [Function.Embedding.coeFn_mk, pow_zero, Nat.div_one, Nat.cast_one]
  congr 1
  have hterm :
      ∀ x ∈ Finset.range k,
        Nat.totient (p ^ k / p ^ (x + 1)) * g (p ^ k) ((p ^ (x + 1) : ℕ) : ℤ) =
          Nat.totient (p ^ (k - 1 - x)) * g (p ^ k) 0 := by
    intro x hx
    have hxk : x + 1 ≤ k := Finset.mem_range.mp hx
    have hdiv : p ^ k / p ^ (x + 1) = p ^ (k - 1 - x) := by
      rw [Nat.pow_div hxk hp.pos]
      congr 1
      omega
    have hdvd : (p : ℤ) ∣ ((p ^ (x + 1) : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr (dvd_pow_self p (Nat.succ_ne_zero x))
    rw [hdiv, g_prime_pow_of_dvd hp hk hdvd]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  have hrev :
      ∑ x ∈ Finset.range k, Nat.totient (p ^ (k - 1 - x)) =
        ∑ x ∈ Finset.range k, Nat.totient (p ^ x) := by
    rw [← Finset.sum_range_reflect (fun x ↦ Nat.totient (p ^ x)) k]
  have htot : ∑ x ∈ Finset.range (k - 1 + 1), Nat.totient (p ^ x) = p ^ (k - 1) := by
    have hsum := Nat.sum_totient (p ^ (k - 1))
    rw [Nat.divisors_prime_pow hp, Finset.sum_map] at hsum
    simpa only [Function.Embedding.coeFn_mk] using hsum
  rw [Nat.sub_add_cancel hk] at htot
  rw [hrev]
  exact htot

/-- Corollary 2.6(ii): for an odd prime $p$ and $k \ge 1$,
$g_{p^k}(1) = p^{3(k-1)}(p - 1)(p^2 + 1)$. -/
theorem g_prime_pow_one {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    g (p ^ k) 1 = p ^ (3 * (k - 1)) * (p - 1) * (p ^ 2 + 1) := by
  have hpart := gl_prime_pow_partition p k hp hk
  rw [card_gl_prime_pow hp hk, g_prime_pow_zero hp hp2 hk, Nat.totient_prime_pow hp hk] at hpart
  have hfactor : p ^ k - p ^ (k - 1) = p ^ (k - 1) * (p - 1) := by
    calc
      p ^ k - p ^ (k - 1) = p ^ (k - 1) * p - p ^ (k - 1) * 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hk, mul_one]
      _ = p ^ (k - 1) * (p - 1) := (Nat.mul_sub _ _ _).symm
  rw [hfactor] at hpart
  have hp_pos : 0 < p := hp.pos
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hcoeff_pos : 0 < p ^ (k - 1) * (p - 1) :=
    Nat.mul_pos (pow_pos hp_pos _) hp1_pos
  apply Nat.eq_of_mul_eq_mul_left hcoeff_pos
  have hpow4 : p ^ (4 * (k - 1)) = p ^ (k - 1) * p ^ (3 * (k - 1)) := by
    rw [← pow_add]
    congr 1
    omega
  have hp2_p : p ^ 2 - p = p * (p - 1) := by
    calc
      p ^ 2 - p = p * p - p * 1 := by rw [pow_two, mul_one]
      _ = p * (p - 1) := (Nat.mul_sub _ _ _).symm
  have hp2_1 : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    calc
      p ^ 2 - 1 = p ^ 2 - 1 ^ 2 := by norm_num
      _ = (p + 1) * (p - 1) := Nat.sq_sub_sq p 1
      _ = (p - 1) * (p + 1) := mul_comm _ _
  have hlhs :
      p ^ (4 * (k - 1)) * (p ^ 2 - p) * (p ^ 2 - 1) =
        p ^ (k - 1) * (p - 1) * (p ^ (3 * (k - 1)) * (p - 1) * (p ^ 2 + 1)) +
          p ^ (k - 1) * (p ^ (k - 1) * (p - 1)) ^ 3 := by
    rw [hpow4, hp2_p, hp2_1]
    have hp3 : (p ^ (k - 1)) ^ 3 = p ^ (3 * (k - 1)) := by
      rw [← pow_mul]
      congr 1
      omega
    calc
      p ^ (k - 1) * p ^ (3 * (k - 1)) * (p * (p - 1)) * ((p - 1) * (p + 1)) =
          p ^ (k - 1) * p ^ (3 * (k - 1)) * (p - 1) ^ 2 * (p * (p + 1)) := by ring
      _ = p ^ (k - 1) * p ^ (3 * (k - 1)) * (p - 1) ^ 2 * ((p ^ 2 + 1) + (p - 1)) := by
          congr 1
          zify [hp.one_lt.le]
          ring
      _ = p ^ (k - 1) * (p - 1) * (p ^ (3 * (k - 1)) * (p - 1) * (p ^ 2 + 1)) +
            p ^ (k - 1) * ((p ^ (k - 1)) ^ 3 * (p - 1) ^ 3) := by
          rw [hp3]
          ring
      _ = p ^ (k - 1) * (p - 1) * (p ^ (3 * (k - 1)) * (p - 1) * (p ^ 2 + 1)) +
            p ^ (k - 1) * (p ^ (k - 1) * (p - 1)) ^ 3 := by ring
  linarith

/-- Corollary 2.6(iv): for $k \ge 1$, $g_{2^k}(1) = 6 \cdot 8^{k-1}$. -/
theorem g_two_pow_one {k : ℕ} (hk : 0 < k) :
    g (2 ^ k) 1 = 6 * 8 ^ (k - 1) := by
  have hpart := gl_prime_pow_partition 2 k Nat.prime_two hk
  rw [card_gl_prime_pow Nat.prime_two hk, g_two_pow_zero hk,
    Nat.totient_prime_pow Nat.prime_two hk] at hpart
  norm_num at hpart
  have hcoeff_pos : 0 < 2 ^ (k - 1) := pow_pos (by decide) _
  apply Nat.eq_of_mul_eq_mul_left hcoeff_pos
  have hpow4 : 2 ^ (4 * (k - 1)) * 2 * 3 = 2 ^ (k - 1) * (6 * 8 ^ (k - 1)) := by
    have h8 : 8 ^ (k - 1) = 2 ^ (3 * (k - 1)) := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
    have hexp : 4 * (k - 1) = (k - 1) + 3 * (k - 1) := by omega
    rw [h8, hexp, pow_add]
    ring
  linarith

end Papers.arxiv_2103_11077

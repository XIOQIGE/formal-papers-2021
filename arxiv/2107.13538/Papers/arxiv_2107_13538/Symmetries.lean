module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr Kutsenko, "On constructions and properties of self-dual generalized bent functions",
arXiv:2107.13538 (v1), https://arxiv.org/abs/2107.13538. Original paper copyright (c) 2021 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2107_13538.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Symmetries of Self-Dual and Anti-Self-Dual Generalized Bent Functions

This module formalizes Section 7 (``) of arXiv:2107.13538v1:

1. **Extended orthogonal affine action**: for $L \in \mathcal{O}_n$, $c \in \mathbb{F}_2^n$, and
   $d \in \mathbb{Z}_q$, define
   $$T_{L, c, d}(f)(x) = f(L(x + c)) + \frac{q}{2} \langle c, x \rangle + d.$$
   We prove the exact Walsh–Hadamard transformation law
   $$\mathcal{H}_n(\omega^{T_{L, c, d}(f)})(y) =
   (-1)^{\langle c, c \rangle} \omega^{\frac{q}{2}\langle c, y \rangle + d}
   (\mathcal{H}_n(\omega^f))(L(y + c)).$$
2. **Preservation of (anti-)self-duality (Theorem ``)**:
   when $\mathrm{wt}_H(c)$ is even, $T_{L, c, d}$ preserves both $\mathrm{SB}_q^+(n)$ and
   $\mathrm{SB}_q^-(n)$ (and is a bijection on $\mathcal{GF}_n^q$).
3. **Bijection between $\mathrm{SB}_q^+(n)$ and $\mathrm{SB}_q^-(n)$ (Proposition and Corollary)**:
   when $\mathrm{wt}_H(c)$ is odd, $T_{L, c, d}$ restricts to a bijection
   $\mathrm{SB}_q^+(n) \simeq \mathrm{SB}_q^-(n)$, yielding
   $|\mathrm{SB}_q^+(n)| = |\mathrm{SB}_q^-(n)|$ for every $n \ge 1$ and positive even $q$.
4. **Sign-space linear operator**: the corresponding invertible $\mathbb{C}$-linear operator
   $U_c(F)(x) = (-1)^{\langle c, x \rangle} F(x + c)$ interchanges the $+1$ and $-1$ eigenspaces
   of $\mathcal{H}_n$ when $\mathrm{wt}_H(c)$ is odd.

## Main declarations

- `Papers.arxiv_2107_13538.extendedOrthAction`: the affine transformation $f \mapsto (x \mapsto
  f(L(x + c)) + \frac{q}{2}\langle c, x \rangle + d)$.
- `Papers.arxiv_2107_13538.extendedOrthActionEquiv`: bundled equivalence on `GenBoolFun n q`.
- `Papers.arxiv_2107_13538.normHadamard_signFun_extendedOrthAction`: exact Walsh–Hadamard
  transform law.
- `Papers.arxiv_2107_13538.isSelfDualGbent_extendedOrthAction`,
  `Papers.arxiv_2107_13538.isAntiSelfDualGbent_extendedOrthAction`: preservation of self-duality
  and anti-self-duality for even-weight $c$ (Theorem ``).
- `Papers.arxiv_2107_13538.selfDualEquivAntiSelfDual`: explicit bijection between
  $\mathrm{SB}_q^+(n)$ and $\mathrm{SB}_q^-(n)$ for odd-weight $c$ (Section 7 Proposition).
- `Papers.arxiv_2107_13538.card_selfDualGbentSet_eq_card_antiSelfDualGbentSet`: cardinality
  equality $|\mathrm{SB}_q^+(n)| = |\mathrm{SB}_q^-(n)|$ for $n \ge 1$ and even $q > 0$ (Section 7
  Corollary).

## Source correspondence

Section 7 (``) of Aleksandr Kutsenko, *On constructions and properties
of self-dual generalized bent functions* (`arXiv:2107.13538v1`):
- Theorem `` (lines 914–931):
  `isSelfDualGbent_extendedOrthAction`, `isAntiSelfDualGbent_extendedOrthAction`.
- Proposition (lines 985–999): `selfDualEquivAntiSelfDual`.
- Corollary (lines 1002–1004): `card_selfDualGbentSet_eq_card_antiSelfDualGbentSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_13538

open scoped BigOperators Matrix

/-! ### Orthogonal Matrices over $\mathbb{F}_2$ and Extended Affine Action -/

/-- If $L \in \mathcal{O}_n$, then $L (L^{\mathrm{T}} x) = x$ for all $x \in \mathbb{F}_2^n$. -/
lemma orth_mulVec_transpose {n : ℕ} {L : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hL : L ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    L.mulVec (Lᵀ.mulVec x) = x := by
  have hmul : L * Lᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) (ZMod 2)).mp hL
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- If $L \in \mathcal{O}_n$, then $L^{\mathrm{T}} (L x) = x$ for all $x \in \mathbb{F}_2^n$. -/
lemma orth_transpose_mulVec {n : ℕ} {L : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hL : L ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    Lᵀ.mulVec (L.mulVec x) = x := by
  have hmul : Lᵀ * L = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) (ZMod 2)).mp hL
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- An orthogonal matrix $L \in \mathcal{O}_n$ preserves the binary inner product:
$\langle L^{\mathrm{T}} x, y \rangle = \langle x, L y \rangle$. -/
private lemma dotProduct_orth_transpose_left {n : ℕ} (L : Matrix (Fin n) (Fin n) (ZMod 2))
    (x y : Fin n → ZMod 2) :
    (Lᵀ.mulVec x) ⬝ᵥ y = x ⬝ᵥ (L.mulVec y) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- The bijection $x \mapsto L(x + c)$ on $\mathbb{F}_2^n$ for $L \in \mathcal{O}_n$ and
$c \in \mathbb{F}_2^n$. -/
def orthAffineEquiv {n : ℕ} {L : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hL : L ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2)) (c : Fin n → ZMod 2) :
    (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) where
  toFun x := L.mulVec (x + c)
  invFun z := Lᵀ.mulVec z + c
  left_inv x := by
    dsimp only
    rw [orth_transpose_mulVec hL, add_assoc, add_self_zmod2_vec, add_zero]
  right_inv z := by
    dsimp only
    rw [add_assoc, add_self_zmod2_vec, add_zero, orth_mulVec_transpose hL]

/-- Application of `orthAffineEquiv`. -/
@[simp, grind =]
lemma orthAffineEquiv_apply {n : ℕ} {L : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hL : L ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2)) (c x : Fin n → ZMod 2) :
    orthAffineEquiv hL c x = L.mulVec (x + c) :=
  rfl

/-- Inverse application of `orthAffineEquiv`. -/
@[simp, grind =]
lemma orthAffineEquiv_symm_apply {n : ℕ} {L : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hL : L ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2)) (c z : Fin n → ZMod 2) :
    (orthAffineEquiv hL c).symm z = Lᵀ.mulVec z + c :=
  rfl

/-- The extended orthogonal transformation on $\mathcal{GF}_n^q$:
$(T_{L, c, d} f)(x) = f(L(x + c)) + \frac{q}{2}\langle c, x \rangle + d$. -/
def extendedOrthAction {n q : ℕ} (L : Matrix (Fin n) (Fin n) (ZMod 2))
    (c : Fin n → ZMod 2) (d : ZMod q) (f : GenBoolFun n q) : GenBoolFun n q :=
  fun x ↦ f (L.mulVec (x + c)) + ((q / 2 : ℕ) : ZMod q) * ((c ⬝ᵥ x).val : ZMod q) + d

/-- Definitional unfolding of `extendedOrthAction`. -/
lemma extendedOrthAction_def {n q : ℕ} (L : Matrix (Fin n) (Fin n) (ZMod 2))
    (c : Fin n → ZMod 2) (d : ZMod q) (f : GenBoolFun n q) (x : Fin n → ZMod 2) :
    extendedOrthAction L c d f x =
      f (L.mulVec (x + c)) + ((q / 2 : ℕ) : ZMod q) * ((c ⬝ᵥ x).val : ZMod q) + d :=
  rfl

/-- For $L \in \mathcal{O}_n$, `extendedOrthAction L c d` is a bijection on $\mathcal{GF}_n^q$. -/
def extendedOrthActionEquiv {n q : ℕ} {L : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hL : L ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2)) (c : Fin n → ZMod 2) (d : ZMod q) :
    GenBoolFun n q ≃ GenBoolFun n q where
  toFun := extendedOrthAction L c d
  invFun g z :=
    g (Lᵀ.mulVec z + c) - ((q / 2 : ℕ) : ZMod q) * ((c ⬝ᵥ (Lᵀ.mulVec z + c)).val : ZMod q) - d
  left_inv f := by
    funext z
    simp only [extendedOrthAction_def]
    have harg : L.mulVec (Lᵀ.mulVec z + c + c) = z := by
      rw [add_assoc, add_self_zmod2_vec, add_zero, orth_mulVec_transpose hL]
    rw [harg]
    ring
  right_inv g := by
    funext x
    simp only [extendedOrthAction_def]
    have harg : Lᵀ.mulVec (L.mulVec (x + c)) + c = x := by
      rw [orth_transpose_mulVec hL, add_assoc, add_self_zmod2_vec, add_zero]
    rw [harg]
    ring

/-- Application of `extendedOrthActionEquiv`. -/
@[simp, grind =]
lemma extendedOrthActionEquiv_apply {n q : ℕ} {L : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hL : L ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2)) (c : Fin n → ZMod 2) (d : ZMod q)
    (f : GenBoolFun n q) :
    extendedOrthActionEquiv hL c d f = extendedOrthAction L c d f :=
  rfl

/-! ### Walsh–Hadamard Transform Under Extended Orthogonal Action -/

/-- Exact Walsh–Hadamard transformation law for `extendedOrthAction`: for $L \in \mathcal{O}_n$,
even $q > 0$, $c \in \mathbb{F}_2^n$, and $d \in \mathbb{Z}_q$,
$$\mathcal{H}_n(\omega^{T_{L, c, d} f})(y) =
(-1)^{\langle c, c \rangle} \omega^d (-1)^{\langle c, y \rangle}
(\mathcal{H}_n \omega^f)(L(y + c)).$$ -/
theorem normHadamard_signFun_extendedOrthAction {n q : ℕ} [NeZero q] (heven : Even q)
    {L : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hL : L ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2)) (c : Fin n → ZMod 2) (d : ZMod q)
    (f : GenBoolFun n q) (y : Fin n → ZMod 2) :
    normHadamard (signFun (extendedOrthAction L c d f)) y =
      walshChar c c * omega q ^ d.val * walshChar c y *
        normHadamard (signFun f) (L.mulVec (y + c)) := by
  rw [normHadamard_def, normHadamard_def]
  have hsum :
      (∑ x : Fin n → ZMod 2, signFun (extendedOrthAction L c d f) x * walshChar x y) =
        walshChar c c * omega q ^ d.val * walshChar c y *
          ∑ z : Fin n → ZMod 2, signFun f z * walshChar z (L.mulVec (y + c)) := by
    rw [← Equiv.sum_comp (orthAffineEquiv hL c).symm
      (fun x ↦ signFun (extendedOrthAction L c d f) x * walshChar x y)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [orthAffineEquiv_symm_apply, signFun_def, extendedOrthAction_def, signFun_def]
    have harg : L.mulVec (Lᵀ.mulVec z + c + c) = z := by
      rw [add_assoc, add_self_zmod2_vec, add_zero, orth_mulVec_transpose hL]
    rw [harg, omega_pow_zmod_add, omega_pow_zmod_add, omega_pow_half_mul_dotProduct heven]
    have hchar :
        walshChar c (Lᵀ.mulVec z + c) * walshChar (Lᵀ.mulVec z + c) y =
          walshChar c c * walshChar c y * walshChar z (L.mulVec (y + c)) := by
      rw [walshChar_add_right, walshChar_add_left, walshChar_comm c (Lᵀ.mulVec z)]
      have hcomb : walshChar (Lᵀ.mulVec z) c * walshChar (Lᵀ.mulVec z) y =
          walshChar z (L.mulVec (y + c)) := by
        rw [← walshChar_add_right, add_comm c y, walshChar_def, walshChar_def,
          dotProduct_orth_transpose_left]
      calc
        walshChar (Lᵀ.mulVec z) c * walshChar c c *
            (walshChar (Lᵀ.mulVec z) y * walshChar c y)
          = walshChar c c * walshChar c y *
              (walshChar (Lᵀ.mulVec z) c * walshChar (Lᵀ.mulVec z) y) := by ring
        _ = walshChar c c * walshChar c y * walshChar z (L.mulVec (y + c)) := by rw [hcomb]
    calc
      omega q ^ (f z).val * walshChar c (Lᵀ.mulVec z + c) * omega q ^ d.val *
          walshChar (Lᵀ.mulVec z + c) y
        = omega q ^ d.val * omega q ^ (f z).val *
            (walshChar c (Lᵀ.mulVec z + c) * walshChar (Lᵀ.mulVec z + c) y) := by ring
      _ = omega q ^ d.val * omega q ^ (f z).val *
            (walshChar c c * walshChar c y * walshChar z (L.mulVec (y + c))) := by rw [hchar]
      _ = walshChar c c * omega q ^ d.val * walshChar c y *
            (omega q ^ (f z).val * walshChar z (L.mulVec (y + c))) := by ring
  rw [hsum]
  ring

/-- Sign-function formula for `extendedOrthAction`. -/
lemma signFun_extendedOrthAction {n q : ℕ} [NeZero q] (heven : Even q)
    (L : Matrix (Fin n) (Fin n) (ZMod 2)) (c : Fin n → ZMod 2) (d : ZMod q)
    (f : GenBoolFun n q) (y : Fin n → ZMod 2) :
    signFun (extendedOrthAction L c d f) y =
      omega q ^ d.val * walshChar c y * signFun f (L.mulVec (y + c)) := by
  simp only [signFun_def, extendedOrthAction_def, omega_pow_zmod_add,
    omega_pow_half_mul_dotProduct heven]
  ring

/-! ### Preservation of (Anti-)Self-Duality (Theorem ``) -/

/-- **Theorem `` (self-dual case)**: for $L \in \mathcal{O}_n$,
$c \in \mathbb{F}_2^n$ of even Hamming weight, and $d \in \mathbb{Z}_q$ (with $q > 0$ even), the
transformation $f(x) \mapsto f(L(x + c)) + \frac{q}{2}\langle c, x \rangle + d$ preserves
self-duality of generalized bent functions. -/
theorem isSelfDualGbent_extendedOrthAction {n q : ℕ} [NeZero q] (heven : Even q)
    {L : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hL : L ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2))
    {c : Fin n → ZMod 2} (hc : Even (hammingNorm c)) (d : ZMod q)
    {f : GenBoolFun n q} (hf : IsSelfDualGbent f) :
    IsSelfDualGbent (extendedOrthAction L c d f) := by
  rw [isSelfDualGbent_iff_normHadamard] at hf ⊢
  funext y
  rw [normHadamard_signFun_extendedOrthAction heven hL c d f y, hf,
    signFun_extendedOrthAction heven L c d f y]
  have hcc : walshChar c c = 1 := by
    rw [walshChar_def, (dotProduct_self_eq_zero_iff_even c).mpr hc, ZMod.val_zero, pow_zero]
  rw [hcc, one_mul]

/-- **Theorem `` (anti-self-dual case)**: for
$L \in \mathcal{O}_n$, $c \in \mathbb{F}_2^n$ of even Hamming weight, and $d \in \mathbb{Z}_q$
(with $q > 0$ even), the transformation
$f(x) \mapsto f(L(x + c)) + \frac{q}{2}\langle c, x \rangle + d$ preserves anti-self-duality of
generalized bent functions. -/
theorem isAntiSelfDualGbent_extendedOrthAction {n q : ℕ} [NeZero q] (heven : Even q)
    {L : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hL : L ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2))
    {c : Fin n → ZMod 2} (hc : Even (hammingNorm c)) (d : ZMod q)
    {f : GenBoolFun n q} (hf : IsAntiSelfDualGbent f) :
    IsAntiSelfDualGbent (extendedOrthAction L c d f) := by
  rw [isAntiSelfDualGbent_iff_normHadamard heven] at hf ⊢
  funext y
  rw [normHadamard_signFun_extendedOrthAction heven hL c d f y, hf, Pi.neg_apply,
    Pi.neg_apply, signFun_extendedOrthAction heven L c d f y]
  have hcc : walshChar c c = 1 := by
    rw [walshChar_def, (dotProduct_self_eq_zero_iff_even c).mpr hc, ZMod.val_zero, pow_zero]
  rw [hcc, one_mul, mul_neg]

/-! ### Bijection Between $\mathrm{SB}_q^+(n)$ and $\mathrm{SB}_q^-(n)$ -/

/-- When $\mathrm{wt}_H(c)$ is odd, `extendedOrthAction L c d` maps self-dual gbent functions to
anti-self-dual gbent functions. -/
theorem isAntiSelfDualGbent_extendedOrthAction_of_odd {n q : ℕ} [NeZero q] (heven : Even q)
    {L : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hL : L ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2))
    {c : Fin n → ZMod 2} (hc : Odd (hammingNorm c)) (d : ZMod q)
    {f : GenBoolFun n q} (hf : IsSelfDualGbent f) :
    IsAntiSelfDualGbent (extendedOrthAction L c d f) := by
  rw [isSelfDualGbent_iff_normHadamard] at hf
  rw [isAntiSelfDualGbent_iff_normHadamard heven]
  funext y
  rw [normHadamard_signFun_extendedOrthAction heven hL c d f y, hf,
    Pi.neg_apply, signFun_extendedOrthAction heven L c d f y]
  have hcc : walshChar c c = -1 := by
    rw [walshChar_def, (dotProduct_self_eq_one_iff_odd c).mpr hc, ZMod.val_one, pow_one]
  rw [hcc]
  ring

/-- When $\mathrm{wt}_H(c)$ is odd, `extendedOrthAction L c d` maps anti-self-dual gbent functions
to self-dual gbent functions. -/
theorem isSelfDualGbent_extendedOrthAction_of_odd {n q : ℕ} [NeZero q] (heven : Even q)
    {L : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hL : L ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2))
    {c : Fin n → ZMod 2} (hc : Odd (hammingNorm c)) (d : ZMod q)
    {f : GenBoolFun n q} (hf : IsAntiSelfDualGbent f) :
    IsSelfDualGbent (extendedOrthAction L c d f) := by
  rw [isAntiSelfDualGbent_iff_normHadamard heven] at hf
  rw [isSelfDualGbent_iff_normHadamard]
  funext y
  rw [normHadamard_signFun_extendedOrthAction heven hL c d f y, hf,
    Pi.neg_apply, signFun_extendedOrthAction heven L c d f y]
  have hcc : walshChar c c = -1 := by
    rw [walshChar_def, (dotProduct_self_eq_one_iff_odd c).mpr hc, ZMod.val_one, pow_one]
  rw [hcc]
  ring

/-- Helper: the inverse of `extendedOrthAction L c d` is again an extended orthogonal action with
$L^{\mathrm{T}} \in \mathcal{O}_n$, $c' = L c$ (which has the same Hamming weight parity as $c$),
and $d' = -d + \frac{q}{2}\langle c, c \rangle$. -/
private lemma extendedOrthActionEquiv_symm_eq {n q : ℕ} (heven : Even q)
    {L : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hL : L ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2))
    (c : Fin n → ZMod 2) (d : ZMod q) (g : GenBoolFun n q) :
    (extendedOrthActionEquiv hL c d).symm g =
      extendedOrthAction Lᵀ (L.mulVec c)
        (-d + ((q / 2 : ℕ) : ZMod q) * ((c ⬝ᵥ c).val : ZMod q)) g := by
  funext z
  simp only [extendedOrthActionEquiv, Equiv.coe_fn_symm_mk, extendedOrthAction_def]
  have harg : Lᵀ.mulVec (z + L.mulVec c) = Lᵀ.mulVec z + c := by
    rw [Matrix.mulVec_add, orth_transpose_mulVec hL]
  rw [harg]
  have hdot : (L.mulVec c) ⬝ᵥ z = c ⬝ᵥ (Lᵀ.mulVec z) := by
    rw [dotProduct_comm, ← dotProduct_orth_transpose_left, dotProduct_comm]
  have hhalf : ∀ a b : ZMod 2,
      ((q / 2 : ℕ) : ZMod q) * (((a + b).val : ZMod q)) =
        ((q / 2 : ℕ) : ZMod q) * (a.val : ZMod q) +
          ((q / 2 : ℕ) : ZMod q) * (b.val : ZMod q) := by
    intro a b
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl
    · simp
    · simp
    · simp
    · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [h11, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
        half_zmod_add_self heven]
  have hneg_half : ∀ a : ZMod 2,
      -(((q / 2 : ℕ) : ZMod q) * (a.val : ZMod q)) =
        ((q / 2 : ℕ) : ZMod q) * (a.val : ZMod q) := by
    intro a
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · simp
    · rw [ZMod.val_one, Nat.cast_one, mul_one]
      exact neg_eq_of_add_eq_zero_right (half_zmod_add_self heven)
  rw [dotProduct_add, hhalf, sub_eq_add_neg, sub_eq_add_neg, neg_add, hneg_half, hneg_half, hdot]
  ring

/-- **Section 7 Proposition**: for $L \in \mathcal{O}_n$, $c \in \mathbb{F}_2^n$ of odd Hamming
weight, and $d \in \mathbb{Z}_q$ (with $q > 0$ even), the map
$f(x) \mapsto f(L(x + c)) + \frac{q}{2}\langle c, x \rangle + d$ defines a bijection between
$\mathrm{SB}_q^+(n)$ and $\mathrm{SB}_q^-(n)$. -/
def selfDualEquivAntiSelfDual {n q : ℕ} [NeZero q] (heven : Even q)
    {L : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hL : L ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2))
    {c : Fin n → ZMod 2} (hc : Odd (hammingNorm c)) (d : ZMod q) :
    selfDualGbentSet n q ≃ antiSelfDualGbentSet n q where
  toFun f := ⟨extendedOrthAction L c d f.1,
    isAntiSelfDualGbent_extendedOrthAction_of_odd heven hL hc d f.2⟩
  invFun g :=
    ⟨(extendedOrthActionEquiv hL c d).symm g.1, by
      rw [extendedOrthActionEquiv_symm_eq heven hL c d g.1]
      have hLT : Lᵀ ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2) := by
        rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
        exact (Matrix.mem_orthogonalGroup_iff' (Fin n) (ZMod 2)).mp hL
      have hLc : Odd (hammingNorm (L.mulVec c)) := by
        rw [← dotProduct_self_eq_one_iff_odd]
        have h1 : (L.mulVec c) ⬝ᵥ (L.mulVec c) = c ⬝ᵥ c := by
          rw [← dotProduct_orth_transpose_left, orth_transpose_mulVec hL]
        rw [h1, dotProduct_self_eq_one_iff_odd]
        exact hc
      exact isSelfDualGbent_extendedOrthAction_of_odd heven hLT hLc _ g.2⟩
  left_inv f := Subtype.ext ((extendedOrthActionEquiv hL c d).left_inv f.1)
  right_inv g := Subtype.ext ((extendedOrthActionEquiv hL c d).right_inv g.1)

/-- Application of `selfDualEquivAntiSelfDual`. -/
@[simp, grind =]
lemma selfDualEquivAntiSelfDual_apply {n q : ℕ} [NeZero q] (heven : Even q)
    {L : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hL : L ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2))
    {c : Fin n → ZMod 2} (hc : Odd (hammingNorm c)) (d : ZMod q)
    (f : selfDualGbentSet n q) :
    (selfDualEquivAntiSelfDual heven hL hc d f).1 = extendedOrthAction L c d f.1 :=
  rfl

/-- **Section 7 Corollary**: for every $n \ge 1$ and positive even $q$, the sets of self-dual and
anti-self-dual generalized bent functions have equal cardinalities:
$|\mathrm{SB}_q^+(n)| = |\mathrm{SB}_q^-(n)|$. -/
theorem card_selfDualGbentSet_eq_card_antiSelfDualGbentSet {n q : ℕ} [NeZero q]
    (hn : 1 ≤ n) (heven : Even q) :
    Nat.card (selfDualGbentSet n q) = Nat.card (antiSelfDualGbentSet n q) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let c : Fin n → ZMod 2 := Pi.single i₀ 1
  have hc : Odd (hammingNorm c) := by
    rw [← dotProduct_self_eq_one_iff_odd, dotProduct]
    rw [Finset.sum_eq_single i₀]
    · simp [c]
    · intro j _ hj; simp [c, Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h1 : (1 : Matrix (Fin n) (Fin n) (ZMod 2)) ∈ Matrix.orthogonalGroup (Fin n) (ZMod 2) :=
    Submonoid.one_mem _
  exact Nat.card_congr (selfDualEquivAntiSelfDual heven h1 hc 0)

/-! ### Linear Shift-Modulation Operator on Complex Sign Space -/

/-- The invertible $\mathbb{C}$-linear operator $U_c(F)(x) = (-1)^{\langle c, x \rangle} F(x + c)$
on $(\mathbb{F}_2^n \to \mathbb{C})$. -/
def signShiftModLinear {n : ℕ} (c : Fin n → ZMod 2) :
    ((Fin n → ZMod 2) → ℂ) →ₗ[ℂ] ((Fin n → ZMod 2) → ℂ) where
  toFun F x := walshChar c x * F (x + c)
  map_add' F G := by funext x; simp [mul_add]
  map_smul' a F := by funext x; simp; ring

/-- Application of `signShiftModLinear`. -/
@[simp, grind =]
lemma signShiftModLinear_apply {n : ℕ} (c : Fin n → ZMod 2)
    (F : (Fin n → ZMod 2) → ℂ) (x : Fin n → ZMod 2) :
    signShiftModLinear c F x = walshChar c x * F (x + c) :=
  rfl

/-- Applying `signShiftModLinear c` twice scales by $(-1)^{\langle c, c \rangle}$. -/
lemma signShiftModLinear_comp_self {n : ℕ} (c : Fin n → ZMod 2)
    (F : (Fin n → ZMod 2) → ℂ) :
    signShiftModLinear c (signShiftModLinear c F) = walshChar c c • F := by
  funext x
  simp only [signShiftModLinear_apply, Pi.smul_apply, smul_eq_mul, add_assoc,
    add_self_zmod2_vec, add_zero, walshChar_add_right]
  calc
    walshChar c x * (walshChar c x * walshChar c c * F x)
      = (walshChar c x * walshChar c x) * walshChar c c * F x := by ring
    _ = walshChar c c * F x := by rw [walshChar_mul_self, one_mul]

/-- Commutation relation between `normHadamard` and `signShiftModLinear`:
$\mathcal{H}_n(U_c F) = (-1)^{\langle c, c \rangle} U_c(\mathcal{H}_n F)$. -/
theorem normHadamard_signShiftModLinear {n : ℕ} (c : Fin n → ZMod 2)
    (F : (Fin n → ZMod 2) → ℂ) :
    normHadamard (signShiftModLinear c F) =
      walshChar c c • signShiftModLinear c (normHadamard F) := by
  funext y
  simp only [normHadamard_def, Pi.smul_apply, smul_eq_mul, signShiftModLinear_apply]
  have hsum :
      (∑ x : Fin n → ZMod 2, walshChar c x * F (x + c) * walshChar x y) =
        walshChar c c * walshChar c y *
          ∑ z : Fin n → ZMod 2, F z * walshChar z (y + c) := by
    rw [← Equiv.sum_comp (Equiv.addRight c)
      (fun x ↦ walshChar c x * F (x + c) * walshChar x y)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    change walshChar c (z + c) * F (z + c + c) * walshChar (z + c) y = _
    rw [add_assoc, add_self_zmod2_vec, add_zero,
      walshChar_add_right, walshChar_add_left, walshChar_comm c z]
    calc
      walshChar z c * walshChar c c * F z * (walshChar z y * walshChar c y)
        = walshChar c c * walshChar c y * (F z * (walshChar z y * walshChar z c)) := by ring
      _ = walshChar c c * walshChar c y * (F z * walshChar z (y + c)) := by
        rw [walshChar_add_right]
  rw [hsum]
  ring

/-- `signShiftModLinear c` acts on `signFun f` exactly as `extendedOrthAction 1 c 0`. -/
lemma signShiftModLinear_signFun {n q : ℕ} [NeZero q] (heven : Even q)
    (c : Fin n → ZMod 2) (f : GenBoolFun n q) :
    signShiftModLinear c (signFun f) = signFun (extendedOrthAction 1 c 0 f) := by
  funext x
  rw [signShiftModLinear_apply, signFun_extendedOrthAction heven 1 c 0 f x,
    ZMod.val_zero, pow_zero, one_mul, Matrix.one_mulVec]

end Papers.arxiv_2107_13538

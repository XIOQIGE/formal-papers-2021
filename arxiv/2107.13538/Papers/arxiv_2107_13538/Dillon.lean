module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr Kutsenko, "On constructions and properties of self-dual generalized bent functions",
arXiv:2107.13538 (v1), https://arxiv.org/abs/2107.13538. Original paper copyright (c) 2021 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2107_13538.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic

/-!
# Generalized Dillon $\mathcal{PS}_{ap}$ Self-Dual Gbent Functions

This module formalizes Subsection 3.3 (*Dillon functions type*) of arXiv:2107.13538v1:

1. **Trace-based generalized Walsh–Hadamard transform on $\mathbb{F}_{2^m} \times
   \mathbb{F}_{2^m}$**:
   For a finite field $K$ of cardinality $2^m$ over $\mathbb{F}_2 = \mathrm{ZMod}\,2$, we define
   the trace inner product $\langle (x, y), (u, v) \rangle_{\mathrm{Tr}} =
   \mathrm{Tr}_{K/\mathbb{F}_2}(u x + v y)$ and the corresponding generalized Walsh–Hadamard
   transform $H_f^{\mathrm{Tr}}(u, v)$ on $K \times K$.
2. **Existence of self-dual bases of $\mathbb{F}_{2^m}$ over $\mathbb{F}_2$ (Seroussi–Lempel)**:
   We prove that the trace bilinear form $(x, y) \mapsto \mathrm{Tr}_{K/\mathbb{F}_2}(x y)$ on
   every finite field $K$ of characteristic $2$ is symmetric, nondegenerate, and non-alternating,
   and therefore admits an orthonormal (self-dual) $\mathbb{F}_2$-basis
   `b : Module.Basis (Fin m) (ZMod 2) K` with $\mathrm{Tr}_{K/\mathbb{F}_2}(b_i b_j) =
   \delta_{ij}$. Along any self-dual basis, the trace Walsh–Hadamard transform on $K \times K$
   coincides identically with `genWalshHadamard` on $\mathbb{F}_2^{m + m}$.
3. **Dual and self-duality of generalized Dillon $\mathcal{PS}_{ap}$ functions (Section 3.3
   Proposition)**:
   For any $G : K \to \mathbb{Z}_q$ satisfying $G(0) = 0$ and $\sum_{t \in K} \omega_q^{G(t)} = 0$,
   the bivariate function $f(x, y) = G(x / y)$ (with the standard field convention $x / 0 = 0$)
   is regular gbent on $K \times K$ with dual $\widetilde{f}(u, v) = G(v / u)$.
   Specializing to $q = 2^k$ and $G(t) = \sum_{j=0}^{k-1} 2^j G_j(t)$ with $G_j(0) = 0$,
   $\sum_{t \in K} \omega_{2^k}^{G(t)} = 0$, and $G_j(u) = G_j(u^{-1})$ for all $u \in K$,
   we obtain both the finite-field self-duality on $K \times K$ and, via a self-dual basis,
   a self-dual generalized bent function in `GenBoolFun (m + m) (2 ^ k)`.

## Main declarations

- `Papers.arxiv_2107_13538.traceWalshHadamard`: generalized Walsh–Hadamard transform on $K \times
  K$ using the field trace inner product.
- `Papers.arxiv_2107_13538.IsSelfDualGbentOnField`: self-duality on $K \times K$ with respect to
  `traceWalshHadamard`.
- `Papers.arxiv_2107_13538.dillonGenBoolFun`: the generalized Dillon function $(x, y) \mapsto
  \sum_{j=0}^{k-1} 2^j G_j(x / y)$ on $K \times K$.
- `Papers.arxiv_2107_13538.traceWalshHadamard_dillon_dual`: exact dual formula
  $H_f^{\mathrm{Tr}}(u, v) = 2^m \omega_q^{G(v / u)}$ for $f(x, y) = G(x / y)$.
- `Papers.arxiv_2107_13538.isSelfDualGbentOnField_dillon`: Section 3.3 Proposition on $K \times
  K$.
- `Papers.arxiv_2107_13538.exists_selfDualBasis_finiteField`: every finite field $K$ of
  cardinality $2^m$ over $\mathbb{F}_2$ admits a self-dual basis over $\mathbb{F}_2$.
- `Papers.arxiv_2107_13538.isSelfDualGbent_dillon_coord`: transfer of Section 3.3 Proposition to
  $\mathbb{F}_2^{m + m} \to \mathbb{Z}_{2^k}$ via a self-dual basis.
- `Papers.arxiv_2107_13538.exists_dillon_selfDual_witness`: non-vacuity witness on
  $\mathbb{F}_4$ ($m = 2$, $k = 1$).

## Source correspondence

Section 3 (``), Subsection 3.3 (*Dillon functions type*, lines
258–274) of Aleksandr Kutsenko, *On constructions and properties of self-dual generalized bent
functions* (`arXiv:2107.13538v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_13538

open scoped BigOperators

/-! ### Trace Walsh–Hadamard Transform on $K \times K$ -/

section TraceChar

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- Trace character $(-1)^{\mathrm{Tr}_{K / \mathbb{F}_2}(a)} \in \mathbb{C}$ on a field $K$
over $\mathbb{F}_2$. -/
noncomputable def traceChar (a : K) : ℂ :=
  (-1 : ℂ) ^ (Algebra.trace (ZMod 2) K a).val

/-- Definitional unfolding of `traceChar`. -/
lemma traceChar_def (a : K) :
    traceChar a = (-1 : ℂ) ^ (Algebra.trace (ZMod 2) K a).val :=
  rfl

/-- `traceChar` maps $0$ to $1$. -/
@[simp, grind =]
lemma traceChar_zero : traceChar (0 : K) = 1 := by
  simp [traceChar_def]

/-- Additivity of `traceChar`: $(-1)^{\mathrm{Tr}(a + b)} = (-1)^{\mathrm{Tr}(a)}
(-1)^{\mathrm{Tr}(b)}$. -/
lemma traceChar_add (a b : K) : traceChar (a + b) = traceChar a * traceChar b := by
  rw [traceChar_def, traceChar_def, traceChar_def, map_add, neg_one_pow_zmod2_add]

/-- A basis $b : \mathrm{Fin}\,m \to K$ of $K$ over $\mathbb{F}_2$ is *self-dual* if
$\mathrm{Tr}_{K/\mathbb{F}_2}(b_i b_j) = \delta_{ij}$ for all $i, j \in \mathrm{Fin}\,m$. -/
def IsSelfDualBasis {m : ℕ} (b : Module.Basis (Fin m) (ZMod 2) K) : Prop :=
  ∀ i j : Fin m, Algebra.trace (ZMod 2) K (b i * b j) = if i = j then 1 else 0

/-- Given a self-dual basis $b$ of $K$ over $\mathbb{F}_2$, the trace inner product
$\mathrm{Tr}(x y)$ equals the coordinate dot product of $b.\mathrm{equivFun}\,x$ and
$b.\mathrm{equivFun}\,y$. -/
lemma trace_mul_eq_dotProduct_of_isSelfDualBasis {m : ℕ}
    {b : Module.Basis (Fin m) (ZMod 2) K} (hb : IsSelfDualBasis b) (x y : K) :
    Algebra.trace (ZMod 2) K (x * y) = b.equivFun x ⬝ᵥ b.equivFun y := by
  have hx : x = ∑ i : Fin m, b.equivFun x i • b i := (b.sum_repr x).symm
  have hy : y = ∑ j : Fin m, b.equivFun y j • b j := (b.sum_repr y).symm
  conv_lhs => rw [hx, hy]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, LinearMap.map_smul, smul_eq_mul]
  rw [Finset.sum_comm, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [hb i i]
    simp [mul_comm]
  · intro j _ hj
    rw [hb i j]
    simp [Ne.symm hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

end TraceChar

section FieldWalsh

variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]

/-- Orthogonality of additive trace characters on a finite field $K$ of characteristic $2$:
$\sum_{x \in K} (-1)^{\mathrm{Tr}(a x)} = |K| \mathbf{1}_{a = 0}$. -/
theorem sum_traceChar_mul [DecidableEq K] (a : K) :
    (∑ x : K, traceChar (a * x)) = if a = 0 then (Fintype.card K : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, traceChar_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ↓reduceIte]
  · simp only [ha, ↓reduceIte]
    have hsurj : Function.Surjective (Algebra.trace (ZMod 2) K) :=
      Algebra.trace_surjective (ZMod 2) K
    rcases hsurj 1 with ⟨w, hw⟩
    let c : K := a⁻¹ * w
    have htr : traceChar (a * c) = -1 := by
      rw [traceChar_def]
      have hac : a * c = w := by simp [c, ha]
      rw [hac, hw, ZMod.val_one, pow_one]
    have hshift : (∑ x : K, traceChar (a * x)) = ∑ x : K, traceChar (a * (x + c)) :=
      (Equiv.sum_comp (Equiv.addRight c) (fun x ↦ traceChar (a * x))).symm
    have hneg : (∑ x : K, traceChar (a * (x + c))) = -(∑ x : K, traceChar (a * x)) := by
      have hterm : ∀ x : K, traceChar (a * (x + c)) = -traceChar (a * x) := by
        intro x
        rw [mul_add, traceChar_add, htr, mul_neg_one]
      simp_rw [hterm, Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * ∑ x : K, traceChar (a * x) = 0 := by
      linear_combination hshift.trans hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Generalized Walsh–Hadamard transform on $K \times K$ with respect to the trace inner product:
$H_f^{\mathrm{Tr}}(u, v) = \sum_{x, y \in K} \omega_q^{f(x, y)}
(-1)^{\mathrm{Tr}_{K/\mathbb{F}_2}(u x + v y)}$. -/
noncomputable def traceWalshHadamard {q : ℕ} (f : K × K → ZMod q) (u v : K) : ℂ :=
  ∑ x : K, ∑ y : K, omega q ^ (f (x, y)).val * traceChar (u * x + v * y)

/-- Definitional unfolding of `traceWalshHadamard`. -/
lemma traceWalshHadamard_def {q : ℕ} (f : K × K → ZMod q) (u v : K) :
    traceWalshHadamard f u v =
      ∑ x : K, ∑ y : K, omega q ^ (f (x, y)).val * traceChar (u * x + v * y) :=
  rfl

/-- Self-duality of a bivariate generalized Boolean function $f : K \times K \to \mathbb{Z}_q$
with respect to `traceWalshHadamard`:
$H_f^{\mathrm{Tr}}(u, v) = |K| \cdot \omega_q^{f(u, v)}$ (note $|K| = 2^m = 2^{(2m)/2}$). -/
def IsSelfDualGbentOnField {q : ℕ} (f : K × K → ZMod q) : Prop :=
  ∀ u v : K, traceWalshHadamard f u v = (Fintype.card K : ℂ) * omega q ^ (f (u, v)).val

/-! ### Generalized Dillon $\mathcal{PS}_{ap}$ Dual and Self-Duality -/

/-- **Dual formula for generalized Dillon $\mathcal{PS}_{ap}$ functions**:
Let $G : K \to \mathbb{Z}_q$ satisfy $G(0) = 0$ and $\sum_{t \in K} \omega_q^{G(t)} = 0$.
Then the bivariate function $f(x, y) = G(x / y)$ (with $x / 0 = 0$) satisfies
$$H_f^{\mathrm{Tr}}(u, v) = |K| \cdot \omega_q^{G(v / u)} \qquad \forall u, v \in K.$$ -/
theorem traceWalshHadamard_dillon_dual {q : ℕ} (G : K → ZMod q)
    (hG0 : G 0 = 0) (hGsum : (∑ t : K, omega q ^ (G t).val) = 0) (u v : K) :
    traceWalshHadamard (fun p ↦ G (p.1 / p.2)) u v =
      (Fintype.card K : ℂ) * omega q ^ (G (v / u)).val := by
  classical
  rw [traceWalshHadamard_def, Finset.sum_comm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  have hy0 :
      (∑ x : K, omega q ^ (G (x / 0)).val * traceChar (u * x + v * 0)) =
        if u = 0 then (Fintype.card K : ℂ) else 0 := by
    simp only [div_zero, hG0, ZMod.val_zero, pow_zero, one_mul, mul_zero, add_zero]
    exact sum_traceChar_mul u
  have hynz :
      (∑ y ∈ Finset.univ.erase (0 : K),
          ∑ x : K, omega q ^ (G (x / y)).val * traceChar (u * x + v * y)) =
        ∑ t : K, omega q ^ (G t).val *
          ((if u * t + v = 0 then (Fintype.card K : ℂ) else 0) - 1) := by
    have hinner : ∀ y ∈ Finset.univ.erase (0 : K),
        (∑ x : K, omega q ^ (G (x / y)).val * traceChar (u * x + v * y)) =
          ∑ t : K, omega q ^ (G t).val * traceChar ((u * t + v) * y) := by
      intro y hy
      have hy0' : y ≠ 0 := (Finset.mem_erase.mp hy).1
      let e : K ≃ K := Equiv.mulRight₀ y hy0'
      rw [← Equiv.sum_comp e
        (fun x ↦ omega q ^ (G (x / y)).val * traceChar (u * x + v * y))]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change omega q ^ (G ((t * y) / y)).val * traceChar (u * (t * y) + v * y) = _
      rw [mul_div_cancel_right₀ t hy0', show u * (t * y) + v * y = (u * t + v) * y by ring]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    have hfull := sum_traceChar_mul (u * t + v)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))] at hfull
    simp only [mul_zero, traceChar_zero] at hfull
    linear_combination hfull
  rw [hy0, hynz]
  have hexpand :
      (∑ t : K, omega q ^ (G t).val *
          ((if u * t + v = 0 then (Fintype.card K : ℂ) else 0) - 1)) =
        ∑ t : K, omega q ^ (G t).val *
          (if u * t + v = 0 then (Fintype.card K : ℂ) else 0) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hGsum, sub_zero]
  rw [hexpand]
  by_cases hu : u = 0
  · subst hu
    simp only [↓reduceIte, zero_mul, zero_add, div_zero, hG0, ZMod.val_zero, pow_zero, mul_one]
    by_cases hv : v = 0
    · subst hv
      simp only [↓reduceIte, ← Finset.sum_mul, hGsum, zero_mul, add_zero]
    · simp only [hv, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
  · simp only [hu, ↓reduceIte, zero_add]
    have hchar2 : ∀ a : K, a + a = 0 := fun a ↦ by
      have h2 : (2 : K) = 0 := by
        rw [← map_ofNat (algebraMap (ZMod 2) K) 2]
        have : (2 : ZMod 2) = 0 := by decide
        rw [this, map_zero]
      calc
        a + a = (2 : K) * a := by ring
        _ = 0 := by rw [h2, zero_mul]
    have huniq : ∀ t : K, u * t + v = 0 ↔ t = v / u := by
      intro t
      constructor
      · intro h
        have h1 : u * t = v := by
          have hadd : u * t + v + v = 0 + v := congrArg (· + v) h
          rw [add_assoc, hchar2, add_zero, zero_add] at hadd
          exact hadd
        rw [← h1, mul_comm u t, mul_div_cancel_right₀ t hu]
      · rintro rfl
        rw [mul_div_cancel₀ v hu, hchar2]
    rw [Finset.sum_eq_single (v / u)]
    · simp only [(huniq (v / u)).mpr rfl, ↓reduceIte, mul_comm]
    · intro t _ ht
      have hne : u * t + v ≠ 0 := mt (huniq t).mp ht
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- The generalized Dillon function on $K \times K$ built from Boolean components
$G_0, \dots, G_{k-1} : K \to \mathbb{Z}_2$:
$$f(x, y) = \sum_{j = 0}^{k - 1} 2^j G_j(x / y) \in \mathbb{Z}_{2^k}.$$ -/
def dillonGenBoolFun {k : ℕ} (G : Fin k → K → ZMod 2) : K × K → ZMod (2 ^ k) :=
  fun p ↦ ∑ j : Fin k, ((2 ^ j.val : ℕ) : ZMod (2 ^ k)) * ((G j (p.1 / p.2)).val : ZMod (2 ^ k))

/-- **Section 3.3 Proposition (on $K \times K$)**: Assume $G_0, \dots, G_{k-1} : K \to \mathbb{F}_2$
satisfy $G_j(0) = 0$, $\sum_{t \in K} \omega_{2^k}^{\sum_{j=0}^{k-1} 2^j G_j(t)} = 0$, and
$G_j(u) = G_j(u^{-1})$ for all $u \in K$ (with $0^{-1} = 0$). Then the generalized Dillon function
$f(x, y) = \sum_{j=0}^{k-1} 2^j G_j(x / y)$ is self-dual gbent on $K \times K$. -/
theorem isSelfDualGbentOnField_dillon {k : ℕ} (G : Fin k → K → ZMod 2)
    (hG0 : ∀ j : Fin k, G j 0 = 0)
    (hGsum :
      (∑ t : K, omega (2 ^ k) ^
        (∑ j : Fin k, ((2 ^ j.val : ℕ) : ZMod (2 ^ k)) * ((G j t).val : ZMod (2 ^ k))).val) = 0)
    (hGinv : ∀ (j : Fin k) (u : K), G j u = G j u⁻¹) :
    IsSelfDualGbentOnField (dillonGenBoolFun G) := by
  intro u v
  let Gtot : K → ZMod (2 ^ k) :=
    fun t ↦ ∑ j : Fin k, ((2 ^ j.val : ℕ) : ZMod (2 ^ k)) * ((G j t).val : ZMod (2 ^ k))
  have hGtot0 : Gtot 0 = 0 := by
    simp [Gtot, hG0]
  have hdual := traceWalshHadamard_dillon_dual Gtot hGtot0 hGsum u v
  have hsymm : Gtot (v / u) = Gtot (u / v) := by
    dsimp only [Gtot]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    rw [hGinv j (v / u), inv_div]
  rw [hsymm] at hdual
  exact hdual

/-- Coordinate representation of a function $f : K \times K \to \mathbb{Z}_q$ with respect to a
basis $b : \mathrm{Fin}\,m \to K$ of $K$ over $\mathbb{F}_2$, yielding a `GenBoolFun (m + m) q`. -/
noncomputable def fieldToCoordFun {m q : ℕ} (b : Module.Basis (Fin m) (ZMod 2) K)
    (f : K × K → ZMod q) : GenBoolFun (m + m) q :=
  fun z ↦ f (b.equivFun.symm (fun i ↦ z (Fin.castAdd m i)),
    b.equivFun.symm (fun j ↦ z (Fin.natAdd m j)))

/-- Along any self-dual basis $b$ of $K$ over $\mathbb{F}_2$, `traceWalshHadamard` agrees with
`genWalshHadamard` of `fieldToCoordFun b f`. -/
theorem genWalshHadamard_fieldToCoordFun {m q : ℕ}
    {b : Module.Basis (Fin m) (ZMod 2) K} (hb : IsSelfDualBasis b)
    (f : K × K → ZMod q) (w : Fin (m + m) → ZMod 2) :
    genWalshHadamard (fieldToCoordFun b f) w =
      traceWalshHadamard f
        (b.equivFun.symm (fun i ↦ w (Fin.castAdd m i)))
        (b.equivFun.symm (fun j ↦ w (Fin.natAdd m j))) := by
  set u : K := b.equivFun.symm (fun i ↦ w (Fin.castAdd m i))
  set v : K := b.equivFun.symm (fun j ↦ w (Fin.natAdd m j))
  let e : (K × K) ≃ (Fin (m + m) → ZMod 2) :=
    { toFun := fun p ↦ Fin.addCases (b.equivFun p.1) (b.equivFun p.2)
      invFun := fun z ↦
        (b.equivFun.symm (fun i ↦ z (Fin.castAdd m i)),
         b.equivFun.symm (fun j ↦ z (Fin.natAdd m j)))
      left_inv := fun p ↦ by
        refine Prod.ext ?_ ?_
        · have h1 : (fun i ↦ Fin.addCases (b.equivFun p.1) (b.equivFun p.2) (Fin.castAdd m i)) =
              b.equivFun p.1 := funext fun i ↦ Fin.addCases_left i
          dsimp only; rw [h1, LinearEquiv.symm_apply_apply]
        · have h2 : (fun j ↦ Fin.addCases (b.equivFun p.1) (b.equivFun p.2) (Fin.natAdd m j)) =
              b.equivFun p.2 := funext fun j ↦ Fin.addCases_right j
          dsimp only; rw [h2, LinearEquiv.symm_apply_apply]
      right_inv := fun z ↦ by
        funext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · dsimp only; rw [Fin.addCases_left, LinearEquiv.apply_symm_apply]
        · dsimp only; rw [Fin.addCases_right, LinearEquiv.apply_symm_apply] }
  have he_left : ∀ (x y : K) (i : Fin m), e (x, y) (Fin.castAdd m i) = b.equivFun x i := by
    intro x y i
    change Fin.addCases (b.equivFun x) (b.equivFun y) (Fin.castAdd m i) = b.equivFun x i
    exact Fin.addCases_left i
  have he_right : ∀ (x y : K) (j : Fin m), e (x, y) (Fin.natAdd m j) = b.equivFun y j := by
    intro x y j
    change Fin.addCases (b.equivFun x) (b.equivFun y) (Fin.natAdd m j) = b.equivFun y j
    exact Fin.addCases_right j
  rw [genWalshHadamard_def, traceWalshHadamard_def, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hfe : fieldToCoordFun b f (e (x, y)) = f (x, y) := by
    have h1 : (fun i ↦ e (x, y) (Fin.castAdd m i)) = b.equivFun x := funext (he_left x y)
    have h2 : (fun j ↦ e (x, y) (Fin.natAdd m j)) = b.equivFun y := funext (he_right x y)
    simp only [fieldToCoordFun, h1, h2, LinearEquiv.symm_apply_apply]
  have hchar : walshChar (e (x, y)) w = traceChar (u * x + v * y) := by
    rw [traceChar_def, walshChar_def, map_add,
      trace_mul_eq_dotProduct_of_isSelfDualBasis hb u x,
      trace_mul_eq_dotProduct_of_isSelfDualBasis hb v y]
    congr 2
    rw [dotProduct, Fin.sum_univ_add]
    have h1 : (∑ i : Fin m, e (x, y) (Fin.castAdd m i) * w (Fin.castAdd m i)) =
        b.equivFun u ⬝ᵥ b.equivFun x := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hu1 : b.equivFun u i = w (Fin.castAdd m i) := by
        dsimp only [u]; rw [LinearEquiv.apply_symm_apply]
      rw [he_left x y i, hu1, mul_comm]
    have h2 : (∑ j : Fin m, e (x, y) (Fin.natAdd m j) * w (Fin.natAdd m j)) =
        b.equivFun v ⬝ᵥ b.equivFun y := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hv1 : b.equivFun v j = w (Fin.natAdd m j) := by
        dsimp only [v]; rw [LinearEquiv.apply_symm_apply]
      rw [he_right x y j, hv1, mul_comm]
    rw [h1, h2]
  rw [signFun_def, hfe, hchar]

/-- Transferring a self-dual gbent function on $K \times K$ along a self-dual basis $b$ gives a
self-dual gbent function on $\mathbb{F}_2^{m + m}$. -/
theorem isSelfDualGbent_fieldToCoordFun {m q : ℕ}
    {b : Module.Basis (Fin m) (ZMod 2) K} (hb : IsSelfDualBasis b)
    {f : K × K → ZMod q} (hf : IsSelfDualGbentOnField f) :
    IsSelfDualGbent (fieldToCoordFun b f) := by
  intro w
  rw [genWalshHadamard_fieldToCoordFun hb f w, hf]
  have hcard : Fintype.card K = 2 ^ m := by
    have h1 := Fintype.card_congr b.equivFun.toEquiv
    simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at h1
    exact h1
  have hrpow : (Fintype.card K : ℂ) = (((2 : ℝ) ^ (((m + m : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
    rw [hcard]
    have hreal : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (((m + m : ℕ) : ℝ) / 2) := by
      have hexp : ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    exact_mod_cast hreal
  rw [hrpow, signFun_def, fieldToCoordFun]

end FieldWalsh

/-! ### Existence of Orthonormal / Self-Dual Bases over $\mathbb{F}_2$ -/

section SelfDualBasisExistence

/-- Any symmetric, nondegenerate, non-alternating bilinear form on a finite-dimensional
$\mathbb{F}_2$-vector space admits an orthonormal basis. -/
private theorem exists_orthonormal_basis_zmod2 :
    ∀ (m : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
      (B : LinearMap.BilinForm (ZMod 2) V),
      Module.finrank (ZMod 2) V = m →
      B.IsSymm →
      B.Nondegenerate →
      (∃ v : V, B v v ≠ 0) →
      ∃ b : Module.Basis (Fin m) (ZMod 2) V, ∀ i j : Fin m, B (b i) (b j) = if i = j then 1 else 0
  | 0, V, _, _, _, B, hdim, _, _, hna => by
    exfalso
    rcases hna with ⟨v, hv⟩
    have : Subsingleton V := Module.finrank_zero_iff.mp hdim
    rw [Subsingleton.elim v 0, map_zero] at hv
    exact hv rfl
  | 1, V, _, _, _, B, hdim, _, _, hna => by
    rcases hna with ⟨v, hv⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv
      exact hv rfl
    have hvv : B v v = 1 := (zmod2_eq_zero_or_one (B v v)).resolve_left hv
    have hind : LinearIndependent (ZMod 2) (fun _ : Fin 1 ↦ v) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [Fin.sum_univ_one] at hg
      exact (smul_eq_zero.mp hg).resolve_right hv0
    have hcard : Fintype.card (Fin 1) = Module.finrank (ZMod 2) V := by
      rw [hdim, Fintype.card_fin]
    let b := basisOfLinearIndependentOfCardEqFinrank hind hcard
    refine ⟨b, fun i j ↦ ?_⟩
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank, ↓reduceIte, hvv]
  | m + 2, V, _, _, _, B, hdim, hsymm, hnondeg, hna => by
    have hchoose : ∃ e : V, B e e = 1 ∧ ∃ x : V, B e x = 0 ∧ B x x = 1 := by
      rcases hna with ⟨v, hv⟩
      have hvv : B v v = 1 := (zmod2_eq_zero_or_one (B v v)).resolve_left hv
      let W : Submodule (ZMod 2) V := LinearMap.ker (B v)
      by_cases hW : ∃ x ∈ W, B x x ≠ 0
      · rcases hW with ⟨x, hxW, hxx⟩
        exact ⟨v, hvv, x, hxW, (zmod2_eq_zero_or_one (B x x)).resolve_left hxx⟩
      · push Not at hW
        have hsurj : Function.Surjective (B v) := by
          intro c
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · exact ⟨0, map_zero _⟩
          · exact ⟨v, hvv⟩
        have hdimW : Module.finrank (ZMod 2) W = m + 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (B v)
          have hrange : LinearMap.range (B v) = ⊤ := LinearMap.range_eq_top.mpr hsurj
          rw [hrange, finrank_top, Module.finrank_self, hdim] at hrn
          change Module.finrank (ZMod 2) (LinearMap.ker (B v)) = m + 1
          omega
        have hW_nontriv : ∃ u ∈ W, u ≠ 0 := by
          have hpos : 0 < Module.finrank (ZMod 2) W := by omega
          have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
          rcases exists_ne (0 : W) with ⟨u, hu⟩
          exact ⟨u.1, u.2, mt (fun h ↦ Subtype.ext h) hu⟩
        rcases hW_nontriv with ⟨u, huW, hu0⟩
        have hexz : ∃ z : V, B u z ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hu0 (hnondeg.1 u hall)
        rcases hexz with ⟨z, huz⟩
        let w : V := z + B v z • v
        have hwW : w ∈ W := by
          change B v (z + B v z • v) = 0
          rw [map_add, map_smul, smul_eq_mul, hvv, mul_one]
          rcases zmod2_eq_zero_or_one (B v z) with h | h <;> rw [h] <;> decide
        have huw : B u w = 1 := by
          have hbuv : B u v = 0 := by
            rw [hsymm.eq]; exact huW
          have h1 : B u w = B u z := by
            simp only [w, map_add, map_smul, smul_eq_mul, hbuv, mul_zero, add_zero]
          rw [h1]
          exact (zmod2_eq_zero_or_one (B u z)).resolve_left huz
        have huu : B u u = 0 := hW u huW
        have hww : B w w = 0 := hW w hwW
        have hvu : B v u = 0 := huW
        have hvw : B v w = 0 := hwW
        have hwu : B w u = 1 := by rw [hsymm.eq]; exact huw
        have huv : B u v = 0 := by rw [hsymm.eq]; exact hvu
        have hwv : B w v = 0 := by rw [hsymm.eq]; exact hvw
        refine ⟨v + u + w, ?_, v + u, ?_, ?_⟩
        · simp only [map_add, LinearMap.add_apply, hvv, huu, hww, hvu, hvw, huv, hwv, huw, hwu]
          decide
        · simp only [map_add, LinearMap.add_apply, hvv, huu, hvu, huv, hwv, hwu]
          decide
        · simp only [map_add, LinearMap.add_apply, hvv, huu, hvu, huv]
          decide
    rcases hchoose with ⟨e, hee, x₀, hex₀, hx₀x₀⟩
    let W : Submodule (ZMod 2) V := LinearMap.ker (B e)
    have hsurj : Function.Surjective (B e) := by
      intro c
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · exact ⟨0, map_zero _⟩
      · exact ⟨e, hee⟩
    have hdimW : Module.finrank (ZMod 2) W = m + 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (B e)
      have hrange : LinearMap.range (B e) = ⊤ := LinearMap.range_eq_top.mpr hsurj
      rw [hrange, finrank_top, Module.finrank_self, hdim] at hrn
      change Module.finrank (ZMod 2) (LinearMap.ker (B e)) = m + 1
      omega
    let BW : LinearMap.BilinForm (ZMod 2) W := B.restrict W
    have hBW_symm : BW.IsSymm := ⟨fun a b ↦ hsymm.eq a.1 b.1⟩
    have hBW_nondeg : BW.Nondegenerate := by
      refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · apply Subtype.ext
        apply hnondeg.1 a.1
        intro y
        let yW : V := y + B e y • e
        have hyW : yW ∈ W := by
          change B e (y + B e y • e) = 0
          rw [map_add, map_smul, smul_eq_mul, hee, mul_one]
          rcases zmod2_eq_zero_or_one (B e y) with h | h <;> rw [h] <;> decide
        have hae : B a.1 e = 0 := by rw [hsymm.eq]; exact a.2
        have h1 : B a.1 yW = 0 := ha ⟨yW, hyW⟩
        simpa only [yW, map_add, map_smul, smul_eq_mul, hae, mul_zero, add_zero] using h1
      · apply Subtype.ext
        apply hnondeg.1 a.1
        intro y
        let yW : V := y + B e y • e
        have hyW : yW ∈ W := by
          change B e (y + B e y • e) = 0
          rw [map_add, map_smul, smul_eq_mul, hee, mul_one]
          rcases zmod2_eq_zero_or_one (B e y) with h | h <;> rw [h] <;> decide
        have hae : B a.1 e = 0 := by rw [hsymm.eq]; exact a.2
        have h1 : B a.1 yW = 0 := by rw [hsymm.eq]; exact ha ⟨yW, hyW⟩
        simpa only [yW, map_add, map_smul, smul_eq_mul, hae, mul_zero, add_zero] using h1
    have hBW_na : ∃ w : W, BW w w ≠ 0 := by
      refine ⟨⟨x₀, hex₀⟩, ?_⟩
      change B x₀ x₀ ≠ 0
      rw [hx₀x₀]
      decide
    rcases exists_orthonormal_basis_zmod2 (m + 1) W BW hdimW hBW_symm hBW_nondeg hBW_na with
      ⟨bW, hbW⟩
    let vec : Fin (m + 2) → V := Fin.cons e (fun i ↦ (bW i).1)
    have hBvec : ∀ i j : Fin (m + 2), B (vec i) (vec j) = if i = j then 1 else 0 := by
      intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [vec, hee]
      · have hne : (0 : Fin (m + 2)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
        simp only [vec, Fin.cons_zero, Fin.cons_succ, hne, ↓reduceIte]
        exact (bW j').2
      · simp only [vec, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
        rw [hsymm.eq]; exact (bW i').2
      · simp only [vec, Fin.cons_succ, Fin.succ_inj]
        exact hbW i' j'
    have hind : LinearIndependent (ZMod 2) vec := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have hdot : B (∑ i : Fin (m + 2), g i • vec i) (vec j) = 0 := by
        rw [hg, map_zero, LinearMap.zero_apply]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        hBvec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdot
      exact hdot
    have hcard : Fintype.card (Fin (m + 2)) = Module.finrank (ZMod 2) V := by
      rw [hdim, Fintype.card_fin]
    let b := basisOfLinearIndependentOfCardEqFinrank hind hcard
    refine ⟨b, fun i j ↦ ?_⟩
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    exact hBvec i j

/-- **Existence of a self-dual basis (Seroussi–Lempel)**: every finite field $K$ of cardinality
$2^m$ over $\mathbb{F}_2$ admits a self-dual $\mathbb{F}_2$-basis $b : \mathrm{Fin}\,m \to K$. -/
theorem exists_selfDualBasis_finiteField {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {m : ℕ} (hcard : Fintype.card K = 2 ^ m) :
    ∃ b : Module.Basis (Fin m) (ZMod 2) K, IsSelfDualBasis b := by
  have : FiniteDimensional (ZMod 2) K := Module.Finite.of_finite
  have hdim : Module.finrank (ZMod 2) K = m := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [ZMod.card, hcard] at hc
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hc).symm
  have hsymm : (Algebra.traceForm (ZMod 2) K).IsSymm := Algebra.traceForm_isSymm (ZMod 2)
  have hnondeg : (Algebra.traceForm (ZMod 2) K).Nondegenerate :=
    traceForm_nondegenerate (ZMod 2) K
  have hna : ∃ v : K, Algebra.traceForm (ZMod 2) K v v ≠ 0 := by
    have hsurj : Function.Surjective (Algebra.trace (ZMod 2) K) :=
      Algebra.trace_surjective (ZMod 2) K
    rcases hsurj 1 with ⟨w, hw⟩
    have hchar2 : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
    have hfr : Function.Surjective (frobenius K 2) :=
      Finite.surjective_of_injective (frobenius_inj K 2)
    rcases hfr w with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    change Algebra.trace (ZMod 2) K (v * v) ≠ 0
    have hvv : v * v = w := by
      rw [← sq]; exact hv
    rw [hvv, hw]
    decide
  rcases exists_orthonormal_basis_zmod2 m K (Algebra.traceForm (ZMod 2) K) hdim hsymm hnondeg hna
    with ⟨b, hb⟩
  exact ⟨b, hb⟩

/-- **Section 3.3 Proposition (coordinate form on $\mathbb{F}_2^{2m}$)**:
Under the hypotheses of Section 3.3 Proposition on a finite field $K$ of cardinality $2^m$ over
$\mathbb{F}_2$, transferring the generalized Dillon function
$f(x, y) = \sum_{j=0}^{k-1} 2^j G_j(x / y)$ along a self-dual basis yields a self-dual generalized
bent function in $\mathcal{GF}_{2m}^{2^k}$. -/
theorem isSelfDualGbent_dillon_coord {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {m k : ℕ} {b : Module.Basis (Fin m) (ZMod 2) K} (hb : IsSelfDualBasis b)
    (G : Fin k → K → ZMod 2)
    (hG0 : ∀ j : Fin k, G j 0 = 0)
    (hGsum :
      (∑ t : K, omega (2 ^ k) ^
        (∑ j : Fin k, ((2 ^ j.val : ℕ) : ZMod (2 ^ k)) * ((G j t).val : ZMod (2 ^ k))).val) = 0)
    (hGinv : ∀ (j : Fin k) (u : K), G j u = G j u⁻¹) :
    IsSelfDualGbent (fieldToCoordFun b (dillonGenBoolFun G)) :=
  isSelfDualGbent_fieldToCoordFun hb (isSelfDualGbentOnField_dillon G hG0 hGsum hGinv)

private lemma exists_dillon_witness_of_field {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hcard : Fintype.card K = 4) :
    Fintype.card K = 4 ∧
      ∃ (G : Fin 1 → K → ZMod 2) (b : Module.Basis (Fin 2) (ZMod 2) K),
        IsSelfDualBasis b ∧
        (∀ j : Fin 1, G j 0 = 0) ∧
        (∑ t : K, omega (2 ^ 1) ^
          (∑ j : Fin 1, ((2 ^ j.val : ℕ) : ZMod (2 ^ 1)) *
            ((G j t).val : ZMod (2 ^ 1))).val) = 0 ∧
        (∀ (j : Fin 1) (u : K), G j u = G j u⁻¹) ∧
        IsSelfDualGbent (fieldToCoordFun b (dillonGenBoolFun G)) := by
  classical
  have hcard2 : Fintype.card K = 2 ^ 2 := by rw [hcard]; norm_num
  rcases exists_selfDualBasis_finiteField (K := K) hcard2 with ⟨b, hb⟩
  let G : Fin 1 → K → ZMod 2 := fun _ t ↦ if t = 0 ∨ t = 1 then 0 else 1
  have hG0 : ∀ j : Fin 1, G j 0 = 0 := fun _ ↦ by simp [G]
  have hGinv : ∀ (j : Fin 1) (u : K), G j u = G j u⁻¹ := by
    intro _ u
    have hiff : (u = 0 ∨ u = 1) ↔ (u⁻¹ = 0 ∨ u⁻¹ = 1) := by
      simp only [inv_eq_zero, inv_eq_one]
    simp only [G, hiff]
  have hGsum :
      (∑ t : K, omega (2 ^ 1) ^
        (∑ j : Fin 1, ((2 ^ j.val : ℕ) : ZMod (2 ^ 1)) *
          ((G j t).val : ZMod (2 ^ 1))).val) = 0 := by
    have hom2 : omega 2 = -1 := by
      simpa using omega_pow_half (by decide : 0 < 2) (by decide : Even 2)
    have hterm : ∀ t : K,
        omega (2 ^ 1) ^
          (∑ j : Fin 1, ((2 ^ j.val : ℕ) : ZMod (2 ^ 1)) *
            ((G j t).val : ZMod (2 ^ 1))).val =
          if t = 0 ∨ t = 1 then (1 : ℂ) else -1 := by
      intro t
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, pow_one, Nat.cast_one, one_mul, G]
      split_ifs
      · simp
      · simp [ZMod.val_one, hom2]
    simp_rw [hterm]
    let S01 : Finset K := {0, 1}
    have hmem : ∀ t : K, (t = 0 ∨ t = 1) ↔ t ∈ S01 := fun t ↦ by simp [S01]
    have hS01 : S01.card = 2 := Finset.card_pair zero_ne_one
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset K)
      (fun t ↦ t = 0 ∨ t = 1) (fun t ↦ if t = 0 ∨ t = 1 then (1 : ℂ) else -1)).symm
    rw [hsplit]
    have hfilt1 : (Finset.univ.filter (fun t : K ↦ t = 0 ∨ t = 1)) = S01 := by
      ext t; simp [hmem]
    have hsum1 : (∑ t ∈ Finset.univ.filter (fun t : K ↦ t = 0 ∨ t = 1),
        if t = 0 ∨ t = 1 then (1 : ℂ) else -1) = (2 : ℂ) := by
      rw [hfilt1]
      have hc : ∀ t ∈ S01, (if t = 0 ∨ t = 1 then (1 : ℂ) else -1) = 1 := by
        intro t ht; simp [(hmem t).mpr ht]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hS01]
      norm_num
    have hsum2 : (∑ t ∈ Finset.univ.filter (fun t : K ↦ ¬ (t = 0 ∨ t = 1)),
        if t = 0 ∨ t = 1 then (1 : ℂ) else -1) = (-2 : ℂ) := by
      have hc : ∀ t ∈ Finset.univ.filter (fun t : K ↦ ¬ (t = 0 ∨ t = 1)),
          (if t = 0 ∨ t = 1 then (1 : ℂ) else -1) = -1 := by
        intro t ht; simp [(Finset.mem_filter.mp ht).2]
      have hcard_c :
          (Finset.univ.filter (fun t : K ↦ ¬ (t = 0 ∨ t = 1))).card = 2 := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset K)) (p := fun t ↦ t = 0 ∨ t = 1)
        rw [hfilt1, hS01, Finset.card_univ, hcard] at htot
        omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard_c]
      norm_num
    rw [hsum1, hsum2]
    norm_num
  exact ⟨hcard, G, b, hb, hG0, hGsum, hGinv, isSelfDualGbent_dillon_coord hb G hG0 hGsum hGinv⟩

/-- Non-vacuity witness for Section 3.3 Proposition (`isSelfDualGbent_dillon_coord`): on
$K = \mathbb{F}_4$ ($m = 2$, $k = 1$), setting $G_0(t) = 0$ for $t \in \{0, 1\}$ and
$G_0(t) = 1$ otherwise satisfies all hypotheses of `isSelfDualGbent_dillon_coord`
simultaneously, producing a self-dual gbent function in $\mathcal{GF}_4^2$. -/
theorem exists_dillon_selfDual_witness :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod 2) K),
      Fintype.card K = 4 ∧
      ∃ (G : Fin 1 → K → ZMod 2) (b : Module.Basis (Fin 2) (ZMod 2) K),
        IsSelfDualBasis b ∧
        (∀ j : Fin 1, G j 0 = 0) ∧
        (∑ t : K, omega (2 ^ 1) ^
          (∑ j : Fin 1, ((2 ^ j.val : ℕ) : ZMod (2 ^ 1)) *
            ((G j t).val : ZMod (2 ^ 1))).val) = 0 ∧
        (∀ (j : Fin 1) (u : K), G j u = G j u⁻¹) ∧
        IsSelfDualGbent (fieldToCoordFun b (dillonGenBoolFun G)) := by
  let instFin : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : @Fintype.card (GaloisField 2 2) instFin = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]
    norm_num
  exact ⟨GaloisField 2 2, inferInstance, instFin, inferInstance,
    @exists_dillon_witness_of_field (GaloisField 2 2) inferInstance instFin inferInstance hcard⟩

end SelfDualBasisExistence

end Papers.arxiv_2107_13538

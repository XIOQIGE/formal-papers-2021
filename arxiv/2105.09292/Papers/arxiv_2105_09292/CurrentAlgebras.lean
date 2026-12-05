module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Feng, Jun Zhao, Liangyun Chen,
   "Conformal $(\si,\t)$-Derivations on Lie conformal superalgebras", arXiv:2105.09292,
   https://arxiv.org/abs/2105.09292. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09292.Defs

/-!
# Current Lie Conformal Algebras and Zero-Mode Derivation Helpers

Constructs the general purely even current Lie conformal algebra $\mathrm{Cur}(\mathfrak{g})$
over $\mathbb{Q}$ from Lie algebra structure constants $c$, diagonal conformal automorphisms
`curScaleAut`, zero-mode conformal endomorphisms `curZeroModeMap`, derivation-membership
characterizations, and the explicit non-abelian current algebras `Cur(aff)`, `Cur(h_3)`, and
`Cur(d_6)`.
-/

namespace Papers.arxiv_2105_09292

open scoped Polynomial
open LieConformalSuperalgebra Superalgebra
open LieSuperalgebra (LieConformalSuperalgebra)
open LieSuperalgebra.LieConformalSuperalgebra

@[expose] public section

noncomputable section

/-! ### Current Lie conformal algebras `Cur(g)` -/

/-- Underlying vector space `g[∂]` of a current Lie conformal algebra on basis `ι`. -/
structure CurSpace (ι : Type*) where
  /-- Coordinate sequence `∑ p i, c_{p,i} ∂^p e_i` as a finitely supported function. -/
  toFinsupp : (ℕ × ι) →₀ ℚ

@[ext] theorem CurSpace.ext {ι : Type*} {x y : CurSpace ι}
    (h : ∀ pi : ℕ × ι, x.toFinsupp pi = y.toFinsupp pi) : x = y := by
  cases x; cases y; congr 1; exact Finsupp.ext h

instance {ι : Type*} : FunLike (CurSpace ι) (ℕ × ι) ℚ where
  coe x := x.toFinsupp
  coe_injective _ _ h := CurSpace.ext fun pi ↦ congrFun h pi

instance {ι : Type*} : Zero (CurSpace ι) := ⟨⟨0⟩⟩
instance {ι : Type*} : Add (CurSpace ι) := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩
instance {ι : Type*} : Neg (CurSpace ι) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩
instance {ι : Type*} : Sub (CurSpace ι) := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩
instance {ι : Type*} : SMul ℕ (CurSpace ι) := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩
instance {ι : Type*} : SMul ℤ (CurSpace ι) := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩
instance {ι : Type*} : SMul ℚ (CurSpace ι) := ⟨fun c x ↦ ⟨c • x.toFinsupp⟩⟩

@[simp] theorem CurSpace.zero_apply {ι : Type*} (pi : ℕ × ι) : (0 : CurSpace ι) pi = 0 := rfl
@[simp] theorem CurSpace.add_apply {ι : Type*} (x y : CurSpace ι) (pi : ℕ × ι) :
    (x + y) pi = x pi + y pi := rfl
@[simp] theorem CurSpace.neg_apply {ι : Type*} (x : CurSpace ι) (pi : ℕ × ι) :
    (-x) pi = -x pi := rfl
@[simp] theorem CurSpace.sub_apply {ι : Type*} (x y : CurSpace ι) (pi : ℕ × ι) :
    (x - y) pi = x pi - y pi := rfl
@[simp] theorem CurSpace.smul_apply {ι : Type*} (c : ℚ) (x : CurSpace ι) (pi : ℕ × ι) :
    (c • x) pi = c * x pi := rfl

instance {ι : Type*} : AddCommGroup (CurSpace ι) :=
  Function.Injective.addCommGroup CurSpace.toFinsupp
    (fun _ _ h ↦ CurSpace.ext fun pi ↦ DFunLike.congr_fun h pi)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance {ι : Type*} : Module ℚ (CurSpace ι) :=
  Function.Injective.module ℚ
    { toFun := CurSpace.toFinsupp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ CurSpace.ext fun pi ↦ DFunLike.congr_fun h pi) (fun _ _ ↦ rfl)

/-- Standard monomial basis element `∂^p e_i` of `Cur(g)`. -/
def curBasis {ι : Type*} (p : ℕ) (i : ι) : CurSpace ι := ⟨Finsupp.single (p, i) 1⟩

@[simp] theorem curBasis_apply {ι : Type*} [DecidableEq ι] (p q : ℕ) (i j : ι) :
    curBasis p i (q, j) = if p = q ∧ i = j then 1 else 0 := by
  change (Finsupp.single (p, i) (1 : ℚ)) (q, j) = _
  simp [Finsupp.single_apply, Prod.mk.injEq]

/-- Support finset of a current algebra element. -/
def CurSpace.support {ι : Type*} (x : CurSpace ι) : Finset (ℕ × ι) := x.toFinsupp.support

@[simp] theorem CurSpace.mem_support_iff {ι : Type*} {x : CurSpace ι} {pi : ℕ × ι} :
    pi ∈ CurSpace.support x ↔ x pi ≠ 0 := Finsupp.mem_support_iff

theorem CurSpace.notMem_support_iff {ι : Type*} {x : CurSpace ι} {pi : ℕ × ι} :
    pi ∉ CurSpace.support x ↔ x pi = 0 := Finsupp.notMem_support_iff

/-- Linear extension out of `CurSpace ι` from values on `curBasis`. -/
def CurSpace.lsum {ι M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : ℕ × ι → ℚ →ₗ[ℚ] M) : CurSpace ι →ₗ[ℚ] M :=
  (Finsupp.lsum ℚ f).comp
    ({ toFun := CurSpace.toFinsupp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      CurSpace ι →ₗ[ℚ] ((ℕ × ι) →₀ ℚ))

@[simp] theorem CurSpace.lsum_curBasis {ι M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : ℕ × ι → ℚ →ₗ[ℚ] M) (p : ℕ) (i : ι) :
    CurSpace.lsum f (curBasis p i) = f (p, i) 1 := by simp [CurSpace.lsum, curBasis]

theorem cur_finset_sum_apply {ι α : Type*} (s : Finset α) (f : α → CurSpace ι)
    (x : ℕ × ι) : (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem CurSpace.sum_single {ι : Type*} (x : CurSpace ι) :
    ∑ pi ∈ CurSpace.support x, x pi • curBasis pi.1 pi.2 = x := by
  classical
  apply CurSpace.ext; intro q
  have hs := DFunLike.congr_fun (Finsupp.sum_single x.toFinsupp) q
  rw [Finsupp.sum_apply, Finsupp.sum] at hs
  change (∑ pi ∈ CurSpace.support x, x pi • curBasis pi.1 pi.2) q = x.toFinsupp q
  rw [cur_finset_sum_apply, ← hs]
  refine Finset.sum_congr rfl fun pi _ ↦ ?_
  change (x pi • curBasis pi.1 pi.2) q = (Finsupp.single pi (x.toFinsupp pi)) q
  rw [CurSpace.smul_apply, curBasis]
  change x.toFinsupp pi * (Finsupp.single (pi.1, pi.2) (1 : ℚ)) q =
    (Finsupp.single pi (x.toFinsupp pi)) q
  rcases pi with ⟨p, i⟩; simp [Finsupp.single_apply]

@[elab_as_elim] theorem CurSpace.induction_linear {ι : Type*} {P : CurSpace ι → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (single : ∀ (pi : ℕ × ι) (r : ℚ), P (r • curBasis pi.1 pi.2)) (x : CurSpace ι) : P x := by
  rw [← CurSpace.sum_single x]
  exact Finset.sum_induction _ _ (fun a b ha hb ↦ add a b ha hb) zero fun pi _ ↦ single pi (x pi)

theorem curBasis_sum_apply {ι : Type*} [Fintype ι] (f : ι → ℚ) (p q : ℕ) (k : ι) :
    (∑ r : ι, f r • curBasis p r) (q, k) = if p = q then f k else 0 := by
  classical
  rw [cur_finset_sum_apply]
  simp only [CurSpace.smul_apply, curBasis_apply, mul_ite, mul_one, mul_zero]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq]

/-- Translation operator `∂(∂^p e_i) = ∂^{p+1} e_i` on `CurSpace ι`. -/
def curPartial {ι : Type*} : CurSpace ι →ₗ[ℚ] CurSpace ι :=
  CurSpace.lsum fun pi ↦ LinearMap.toSpanSingleton ℚ (CurSpace ι) (curBasis (pi.1 + 1) pi.2)

@[simp] theorem curPartial_curBasis {ι : Type*} (p : ℕ) (i : ι) :
    curPartial (curBasis p i) = curBasis (p + 1) i := by
  simp [curPartial]

instance {ι : Type*} : Module ℚ[X] (CurSpace ι) :=
  Module.compHom (CurSpace ι) (Polynomial.aeval (R := ℚ) (curPartial (ι := ι))).toRingHom

instance {ι : Type*} : IsScalarTower ℚ ℚ[X] (CurSpace ι) where
  smul_assoc c p x := by
    change (Polynomial.aeval (R := ℚ) (curPartial (ι := ι))) (c • p) x =
      c • (Polynomial.aeval (R := ℚ) (curPartial (ι := ι))) p x
    rw [map_smul, LinearMap.smul_apply]

@[simp] theorem curX_smul_eq {ι : Type*} (x : CurSpace ι) :
    (Polynomial.X : ℚ[X]) • x = curPartial x := by
  change (Polynomial.aeval (R := ℚ) (curPartial (ι := ι))) Polynomial.X x = curPartial x
  rw [Polynomial.aeval_X]

theorem curX_pow_smul_curBasis {ι : Type*} (r p : ℕ) (i : ι) :
    (Polynomial.X ^ r : ℚ[X]) • curBasis p i = curBasis (p + r) i := by
  induction r with
  | zero => simp
  | succ r ihr => rw [pow_succ', mul_smul, ihr, curX_smul_eq, curPartial_curBasis]; ring_nf

/-- Purely even `ZMod 2`-grading on `CurSpace ι`. -/
def curGrading (ι : Type*) : ZMod 2 → Submodule ℚ (CurSpace ι) := fun θ ↦ if θ = 0 then ⊤ else ⊥

@[simp] theorem curGrading_zero (ι : Type*) : curGrading ι 0 = ⊤ := by simp [curGrading]
@[simp] theorem curGrading_one (ι : Type*) : curGrading ι 1 = ⊥ := by simp [curGrading]

instance (ι : Type*) : DirectSum.Decomposition (curGrading ι) where
  decompose' x := DirectSum.of (fun θ ↦ ↥(curGrading ι θ)) 0 ⟨x, by simp [curGrading]⟩
  left_inv x := by simp
  right_inv d := by
    have hd1 : (d 1 : CurSpace ι) = 0 := by simpa [curGrading_one] using (d 1).2
    have hd_eq : d = DirectSum.of (fun θ ↦ ↥(curGrading ι θ)) 0 (d 0) +
        DirectSum.of (fun θ ↦ ↥(curGrading ι θ)) 1 (d 1) := by
      ext θ : 1; rcases eq_zero_or_eq_one θ with rfl | rfl
      · simp [DirectSum.of_eq_of_ne (1 : ZMod 2) (0 : ZMod 2) _ (by decide)]
      · simp [DirectSum.of_eq_of_ne (0 : ZMod 2) (1 : ZMod 2) _ (by decide)]
    have hcoe : (DirectSum.coeAddMonoidHom (curGrading ι)) d = (d 0 : CurSpace ι) := by
      conv_lhs => rw [hd_eq]
      rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of, hd1, add_zero]
    ext θ : 1; rcases eq_zero_or_eq_one θ with rfl | rfl
    · simp only [DirectSum.of_eq_same]; exact Subtype.ext hcoe
    · exact Subtype.ext (by
        simp [DirectSum.of_eq_of_ne (0 : ZMod 2) (1 : ZMod 2) _ (by decide), hd1])

instance (ι : Type*) : IsEvenTranslation ℚ (curGrading ι) where
  partial_mem_grading {θ x} hx := by
    rcases eq_zero_or_eq_one θ with rfl | rfl
    · simp [curGrading]
    · simp only [curGrading_one, Submodule.mem_bot] at hx ⊢; simp [hx]

/-- Basis `n`-product `(∂^p e_i)_{(n)} (∂^q e_j)` for a current Lie conformal algebra. -/
def curBasisNProd {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ) (n : ℕ)
    (pi qj : ℕ × ι) : CurSpace ι := if pi.1 ≤ n ∧ n ≤ pi.1 + qj.1 then
    ((-1 : ℚ) ^ pi.1 * (n.factorial : ℚ) * (qj.1.choose (n - pi.1) : ℚ)) •
      ∑ k : ι, c pi.2 qj.2 k • curBasis (pi.1 + qj.1 - n) k else 0

theorem curBasisNProd_def {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ) (n : ℕ)
    (pi qj : ℕ × ι) :
    curBasisNProd c n pi qj = if pi.1 ≤ n ∧ n ≤ pi.1 + qj.1 then
      ((-1 : ℚ) ^ pi.1 * (n.factorial : ℚ) * (qj.1.choose (n - pi.1) : ℚ)) •
        ∑ k : ι, c pi.2 qj.2 k • curBasis (pi.1 + qj.1 - n) k else 0 :=
  rfl

@[simp] theorem curBasisNProd_zero_zero {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (i j : ι) : curBasisNProd c 0 (0, i) (0, j) = ∑ k : ι, c i j k • curBasis 0 k := by
  simp [curBasisNProd]

/-- Bilinear `n`-product `a_{(n)} b` on `CurSpace ι` induced by structure constants `c`. -/
def curNProd {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ) (n : ℕ) :
    CurSpace ι →ₗ[ℚ] CurSpace ι →ₗ[ℚ] CurSpace ι :=
  CurSpace.lsum fun pi : ℕ × ι ↦ LinearMap.toSpanSingleton ℚ (CurSpace ι →ₗ[ℚ] CurSpace ι)
    (CurSpace.lsum fun qj : ℕ × ι ↦ LinearMap.toSpanSingleton ℚ (CurSpace ι)
      (curBasisNProd c n pi qj))

@[simp] theorem curNProd_curBasis {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ) (n p q : ℕ)
    (i j : ι) : curNProd c n (curBasis p i) (curBasis q j) = curBasisNProd c n (p, i) (q, j) := by
  simp [curNProd]

theorem neg_one_pow_sub_eq {a b : ℕ} (h : b ≤ a) :
    (-1 : ℚ) ^ (a - b) = (-1 : ℚ) ^ a * (-1 : ℚ) ^ b := by
  have h2 : (-1 : ℚ) ^ b * (-1 : ℚ) ^ b = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℚ) ^ (a - b) = (-1 : ℚ) ^ (a - b) * ((-1 : ℚ) ^ b * (-1 : ℚ) ^ b) := by
          rw [h2, mul_one]
    _ = (-1 : ℚ) ^ ((a - b) + b) * (-1 : ℚ) ^ b := by rw [← pow_add]; ring
    _ = (-1 : ℚ) ^ a * (-1 : ℚ) ^ b := by rw [Nat.sub_add_cancel h]

theorem mul_choose_eq_factorial {a b : ℕ} :
    (a.choose b : ℚ) * (b.factorial : ℚ) * ((a - b).factorial : ℚ) =
      if b ≤ a then (a.factorial : ℚ) else 0 := by
  split_ifs with h
  · have h1 := Nat.add_choose_mul_factorial_mul_factorial b (a - b)
    rw [Nat.add_sub_cancel' h, Nat.choose_symm h] at h1; exact_mod_cast h1
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

theorem factorial_add_inv_mul {a b : ℕ} :
    ((a.factorial : ℚ)⁻¹ * (b.factorial : ℚ)⁻¹) * ((a + b).factorial : ℚ) =
      ((a + b).choose b : ℚ) := by
  have h1 := Nat.add_choose_mul_factorial_mul_factorial a b
  have h1' : ((a + b).factorial : ℚ) =
      ((a + b).choose b : ℚ) * ((a.factorial : ℚ) * (b.factorial : ℚ)) := by
    exact_mod_cast
      (by linarith : (a + b).factorial = (a + b).choose b * (a.factorial * b.factorial))
  have ha : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hb : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  rw [h1']; field_simp [ha, hb]

private theorem coeff_one_add_X_pow (m n : ℕ) :
    ((1 + Polynomial.X : ℚ[X]) ^ m).coeff n = (m.choose n : ℚ) := by
  rw [add_comm]; simpa using (Polynomial.coeff_X_add_one_pow ℚ m n)

theorem skew_binomial_id (p q n : ℕ) :
    (if p ≤ n ∧ n ≤ p + q then (-1 : ℚ) ^ p * (q.choose (n - p) : ℚ) else 0) =
      ∑ s ∈ Finset.range (p + 1), (-1 : ℚ) ^ s * (p.choose s : ℚ) * ((q + s).choose n : ℚ) := by
  have hpoly : (1 + Polynomial.X : ℚ[X]) ^ q * (1 - (1 + Polynomial.X : ℚ[X])) ^ p =
      Polynomial.C ((-1 : ℚ) ^ p) * (Polynomial.X ^ p * (1 + Polynomial.X : ℚ[X]) ^ q) := by
    have hsub : (1 - (1 + Polynomial.X : ℚ[X])) = -Polynomial.X := by ring
    rw [hsub, neg_pow, map_pow, map_neg, map_one]; ring
  have hcoeff := congrArg (fun f : ℚ[X] ↦ f.coeff n) hpoly
  have hrhs : (Polynomial.C ((-1 : ℚ) ^ p) *
      (Polynomial.X ^ p * (1 + Polynomial.X : ℚ[X]) ^ q)).coeff n =
      if p ≤ n ∧ n ≤ p + q then (-1 : ℚ) ^ p * (q.choose (n - p) : ℚ) else 0 := by
    rw [Polynomial.coeff_C_mul]; by_cases hpn : p ≤ n
    · conv_lhs => rw [(Nat.sub_add_cancel hpn).symm]
      rw [Polynomial.coeff_X_pow_mul, coeff_one_add_X_pow]; by_cases hnpq : n ≤ p + q
      · simp [hpn, hnpq]
      · simp [hpn, hnpq, Nat.choose_eq_zero_of_lt (by omega : q < n - p)]
    · simp [hpn, Polynomial.coeff_X_pow_mul']
  have hlhs : ((1 + Polynomial.X : ℚ[X]) ^ q * (1 - (1 + Polynomial.X : ℚ[X])) ^ p).coeff n =
      ∑ s ∈ Finset.range (p + 1), (-1 : ℚ) ^ s * (p.choose s : ℚ) * ((q + s).choose n : ℚ) := by
    have h1 : (1 - (1 + Polynomial.X : ℚ[X])) ^ p =
        ((-1 : ℚ[X]) * (1 + Polynomial.X : ℚ[X]) + (1 : ℚ[X])) ^ p := by ring_nf
    rw [h1, add_pow ((-1 : ℚ[X]) * (1 + Polynomial.X : ℚ[X])) (1 : ℚ[X]) p, Finset.mul_sum]
    change (Polynomial.lcoeff ℚ n) (∑ _ ∈ _, _) = _; rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hterm : (1 + Polynomial.X : ℚ[X]) ^ q * (((-1 : ℚ[X]) * (1 + Polynomial.X : ℚ[X])) ^ s *
          (1 : ℚ[X]) ^ (p - s) * (p.choose s : ℚ[X])) =
        Polynomial.C ((-1 : ℚ) ^ s * (p.choose s : ℚ)) * (1 + Polynomial.X : ℚ[X]) ^ (q + s) := by
      rw [one_pow, mul_one, mul_pow, pow_add]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
    change ((1 + Polynomial.X : ℚ[X]) ^ q * (((-1 : ℚ[X]) * (1 + Polynomial.X : ℚ[X])) ^ s *
      (1 : ℚ[X]) ^ (p - s) * (p.choose s : ℚ[X]))).coeff n = _
    rw [hterm, Polynomial.coeff_C_mul, coeff_one_add_X_pow]
  rw [hlhs, hrhs] at hcoeff; exact hcoeff.symm

theorem jacobi_binomial_id (p q m n : ℕ) (hpq : p + q ≤ m + n) :
    (if q ≤ n then ((m + n - p - q).choose (n - q) : ℚ) else 0) = ∑ t ∈ Finset.range (q + 1),
        (-1 : ℚ) ^ t * (q.choose t : ℚ) * ((m + n - p - t).choose n : ℚ) := by
  have hpoly : (1 + Polynomial.X : ℚ[X]) ^ (m + n - p - q) *
      ((-1 : ℚ[X]) + (1 + Polynomial.X : ℚ[X])) ^ q =
      Polynomial.X ^ q * (1 + Polynomial.X : ℚ[X]) ^ (m + n - p - q) := by
    have hsub : (-1 : ℚ[X]) + (1 + Polynomial.X : ℚ[X]) = Polynomial.X := by ring
    rw [hsub, mul_comm]
  have hcoeff := congrArg (fun f : ℚ[X] ↦ f.coeff n) hpoly
  have hrhs : (Polynomial.X ^ q * (1 + Polynomial.X : ℚ[X]) ^ (m + n - p - q)).coeff n =
      if q ≤ n then ((m + n - p - q).choose (n - q) : ℚ) else 0 := by
    by_cases hqn : q ≤ n
    · conv_lhs => rw [(Nat.sub_add_cancel hqn).symm]
      rw [Polynomial.coeff_X_pow_mul, coeff_one_add_X_pow]; simp [hqn]
    · simp [hqn, Polynomial.coeff_X_pow_mul']
  have hlhs : ((1 + Polynomial.X : ℚ[X]) ^ (m + n - p - q) *
      ((-1 : ℚ[X]) + (1 + Polynomial.X : ℚ[X])) ^ q).coeff n = ∑ t ∈ Finset.range (q + 1),
        (-1 : ℚ) ^ t * (q.choose t : ℚ) * ((m + n - p - t).choose n : ℚ) := by
    rw [add_pow (-1 : ℚ[X]) (1 + Polynomial.X : ℚ[X]) q, Finset.mul_sum]
    change (Polynomial.lcoeff ℚ n) (∑ _ ∈ _, _) = _; rw [map_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_le : t ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hexp : m + n - p - q + (q - t) = m + n - p - t := by omega
    have hterm : (1 + Polynomial.X : ℚ[X]) ^ (m + n - p - q) *
        ((-1 : ℚ[X]) ^ t * (1 + Polynomial.X : ℚ[X]) ^ (q - t) * (q.choose t : ℚ[X])) =
        Polynomial.C ((-1 : ℚ) ^ t * (q.choose t : ℚ)) *
          (1 + Polynomial.X : ℚ[X]) ^ (m + n - p - t) := by
      rw [← hexp, pow_add]; simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
    change ((1 + Polynomial.X : ℚ[X]) ^ (m + n - p - q) *
      ((-1 : ℚ[X]) ^ t * (1 + Polynomial.X : ℚ[X]) ^ (q - t) * (q.choose t : ℚ[X]))).coeff n = _
    rw [hterm, Polynomial.coeff_C_mul, coeff_one_add_X_pow]
  rw [hlhs, hrhs] at hcoeff; exact hcoeff.symm

private theorem curBasisNProd_skew {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (hc_skew : ∀ i j k, c i j k = -c j i k) (n p q : ℕ) (i j : ι) :
    curBasisNProd c n (p, i) (q, j) = -(∑ k ∈ Finset.range (p + q + 1),
      ((-1 : ℚ) ^ (k + n) * (k.factorial : ℚ)⁻¹) •
        ((Polynomial.X ^ k : ℚ[X]) • curBasisNProd c (n + k) (q, j) (p, i))) := by
  let H : ℕ → ι → ℚ := fun k r ↦ if q ≤ n + k ∧ n + k ≤ p + q then -((n.factorial : ℚ) *
    ((-1 : ℚ) ^ (n + k - q) * ((n + k).choose n : ℚ) * (p.choose (n + k - q) : ℚ)) * c i j r)
    else 0
  have hterm : ∀ k : ℕ, ((-1 : ℚ) ^ (k + n) * (k.factorial : ℚ)⁻¹) •
      ((Polynomial.X ^ k : ℚ[X]) • curBasisNProd c (n + k) (q, j) (p, i)) =
      ∑ r : ι, H k r • curBasis (p + q - n) r := by
    intro k; dsimp only [H]; by_cases hk : q ≤ n + k ∧ n + k ≤ p + q
    · have hk' : q ≤ n + k ∧ n + k ≤ q + p := ⟨hk.1, by omega⟩
      have hexp : q + p - (n + k) + k = p + q - n := by omega
      simp only [curBasisNProd, hk', and_self, ↓reduceIte, hk, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_comm (Polynomial.X ^ k : ℚ[X]), smul_comm (Polynomial.X ^ k : ℚ[X]),
        curX_pow_smul_curBasis, hexp, smul_smul, smul_smul]
      refine congrArg (fun a : ℚ ↦ a • curBasis (p + q - n) r) ?_
      have hfac : ((n + k).factorial : ℚ) =
          (k.factorial : ℚ) * (n.factorial : ℚ) * ((n + k).choose n : ℚ) := by
        have h := mul_choose_eq_factorial (a := n + k) (b := n)
        have hle : n ≤ n + k := Nat.le_add_right n k
        simp only [hle, ↓reduceIte, Nat.add_sub_cancel_left] at h; rw [← h]; ring
      have hkne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hpow : (-1 : ℚ) ^ (k + n) * (-1 : ℚ) ^ q = (-1 : ℚ) ^ (n + k - q) := by
        have h := neg_one_pow_sub_eq (a := k + n + q) (b := 2 * q) (by omega)
        have h2 : (-1 : ℚ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
        have heq1 : k + n + q - 2 * q = n + k - q := by omega
        rw [heq1, h2, mul_one, pow_add] at h; exact h.symm
      rw [hc_skew j i r, hfac]
      calc _ = -(((-1 : ℚ) ^ (k + n) * (-1 : ℚ) ^ q) * ((k.factorial : ℚ)⁻¹ * (k.factorial : ℚ)) *
              (n.factorial : ℚ) * ((n + k).choose n : ℚ) * (p.choose (n + k - q) : ℚ) *
              c i j r) := by ring
        _ = _ := by rw [hpow, inv_mul_cancel₀ hkne]; ring
    · have hk' : ¬ (q ≤ n + k ∧ n + k ≤ q + p) := fun h ↦ hk ⟨h.1, by omega⟩
      simp [curBasisNProd, hk, hk']
  simp_rw [hterm]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  simp only [curBasisNProd, ← Finset.sum_smul, Finset.smul_sum]
  have hsum_all : ∀ r : ι, -(∑ k ∈ Finset.range (p + q + 1), H k r) = ((n.factorial : ℚ) *
      c i j r) * ∑ s ∈ Finset.range (p + 1), (-1 : ℚ) ^ s * (p.choose s : ℚ) *
        ((q + s).choose n : ℚ) := by
    intro r; dsimp only [H]; rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
    have hsplit : (∑ s ∈ Finset.range (p + 1),
        (-1 : ℚ) ^ s * (p.choose s : ℚ) * ((q + s).choose n : ℚ)) =
        ∑ s ∈ (Finset.range (p + 1)).filter (fun s ↦ n ≤ q + s),
          (-1 : ℚ) ^ s * (p.choose s : ℚ) * ((q + s).choose n : ℚ) := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _); intro s _ hs
      simp only [Finset.mem_filter, not_and, not_le] at hs
      have hch0 : ((q + s).choose n : ℚ) = 0 := by
        exact_mod_cast Nat.choose_eq_zero_of_lt (hs (by assumption))
      simp [hch0]
    rw [hsplit, Finset.mul_sum]; refine Finset.sum_nbij' (fun k ↦ n + k - q) (fun s ↦ q + s - n)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
      (fun s hs ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega)
      (fun k hk ↦ by simp only [Finset.mem_filter] at hk; omega)
      (fun s hs ↦ by simp only [Finset.mem_filter] at hs; omega) (fun k hk ↦ by
        simp only [Finset.mem_filter] at hk
        have hqs : q + (n + k - q) = n + k := by omega
        rw [neg_neg, hqs]; ring)
  split_ifs with hpn
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul, ← neg_smul]; refine congrArg (fun a : ℚ ↦ a • curBasis (p + q - n) r) ?_
    rw [hsum_all r, ← skew_binomial_id p q n]; simp only [hpn, and_self, ↓reduceIte]; ring
  · symm; apply Finset.sum_eq_zero; intro r _
    rw [← neg_smul, hsum_all r, ← skew_binomial_id p q n]; simp [hpn]

theorem binom_triple_eq (p q s m n : ℕ) (hpm : p ≤ m) (hqn : q ≤ n)
    (hmn : m + n ≤ p + q + s) : (s.choose (n - q) : ℚ) * ((q + s - n).choose (m - p) : ℚ) =
      (s.choose (m - p) : ℚ) * ((p + s - m).choose (n - q) : ℚ) ∧
    (s.choose (n - q) : ℚ) * ((q + s - n).choose (m - p) : ℚ) =
      (s.choose (m + n - p - q) : ℚ) * ((m + n - p - q).choose (n - q) : ℚ) := by
  have h1 : s.choose (n - q) * (q + s - n).choose (m - p) =
      s.choose (m - p) * (p + s - m).choose (n - q) := by
    have hmul1 := Nat.choose_mul (n := s) (k := q + s - n) (s := m - p) (by omega)
    have hsym1 : s.choose (q + s - n) = s.choose (n - q) := by
      have heq : s - (n - q) = q + s - n := by omega
      rw [← heq]; exact Nat.choose_symm (by omega : n - q ≤ s)
    have heq1 : q + s - n - (m - p) = p + q + s - m - n := by omega
    have heq2 : p + s - m - (n - q) = p + q + s - m - n := by omega
    have hs1 : s - (m - p) = p + s - m := by omega
    have hsym4 : (p + s - m).choose (p + q + s - m - n) = (p + s - m).choose (n - q) := by
      rw [← heq2]; exact Nat.choose_symm (by omega : n - q ≤ p + s - m)
    rw [hsym1, heq1, hs1, hsym4] at hmul1; exact hmul1
  have h2 : s.choose (n - q) * (q + s - n).choose (m - p) =
      s.choose (m + n - p - q) * (m + n - p - q).choose (n - q) := by
    have hmul := Nat.choose_mul (n := s) (k := m + n - p - q) (s := m - p) (by omega)
    have heq1 : s - (m - p) = p + s - m := by omega
    have heq2 : m + n - p - q - (m - p) = n - q := by omega
    have hsym3 : (m + n - p - q).choose (m - p) = (m + n - p - q).choose (n - q) := by
      rw [← heq2]; exact (Nat.choose_symm (by omega : m - p ≤ m + n - p - q)).symm
    rw [heq1, heq2, hsym3] at hmul; linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem curBasisNProd_left_right {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (m n p q s : ℕ) (i j l : ι) :
    curNProd c m (curBasis p i) (curBasisNProd c n (q, j) (s, l)) = ∑ u : ι, (∑ r : ι,
        if p ≤ m ∧ q ≤ n ∧ m + n ≤ p + q + s then
          (-1 : ℚ) ^ (p + q) * (m.factorial : ℚ) * (n.factorial : ℚ) *
            ((s.choose (n - q) : ℚ) * ((q + s - n).choose (m - p) : ℚ)) * (c j l r * c i r u)
        else 0) • curBasis (p + q + s - m - n) u := by
  conv_lhs => rw [curBasisNProd]; dsimp only
  by_cases hqn : q ≤ n ∧ n ≤ q + s
  · simp only [hqn, and_self, ↓reduceIte, map_smul, map_sum, curNProd_curBasis]
    by_cases hpm : p ≤ m ∧ m ≤ p + (q + s - n)
    · have hexp : p + (q + s - n) - m = p + q + s - m - n := by omega
      have hcond : p ≤ m ∧ q ≤ n ∧ m + n ≤ p + q + s := ⟨hpm.1, hqn.1, by omega⟩
      simp only [curBasisNProd, hpm, and_self, ↓reduceIte, Finset.smul_sum, smul_smul, hexp, hcond]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← Finset.sum_smul]
      refine congrArg (fun a : ℚ ↦ a • curBasis (p + q + s - m - n) u)
        (Finset.sum_congr rfl fun r _ ↦ ?_); rw [pow_add]; ring
    · simp only [curBasisNProd, hpm, ↓reduceIte, Finset.sum_const_zero, smul_zero]
      symm; refine Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [Finset.sum_eq_zero, zero_smul]; intro _ _; split_ifs <;> first | omega | rfl
  · have hcond : ¬ (p ≤ m ∧ q ≤ n ∧ m + n ≤ p + q + s) := by omega
    simp only [hqn, hcond, ↓reduceIte, map_zero, zero_smul, Finset.sum_const_zero]

private theorem curBasisNProd_jacobi {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (hc_jacobi : ∀ i j k l,
      ∑ r : ι, (c j k r * c i r l - c i k r * c j r l - c i j r * c r k l) = 0)
    (m n p q s : ℕ) (i j l : ι) :
    curNProd c m (curBasis p i) (curBasisNProd c n (q, j) (s, l)) = (∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℚ) •
          curNProd c (m + n - k) (curBasisNProd c k (p, i) (q, j)) (curBasis s l)) +
      curNProd c n (curBasis q j) (curBasisNProd c m (p, i) (s, l)) := by
  let G : ℕ → ι → ι → ℚ := fun k u r ↦
    if p + q ≤ m + n ∧ m + n ≤ p + q + s ∧ p ≤ k ∧ k ≤ p + q then
      (-1 : ℚ) ^ (p + q) * (m.factorial : ℚ) * (n.factorial : ℚ) *
        (s.choose (m + n - p - q) : ℚ) *
        ((-1 : ℚ) ^ (k - p) * (q.choose (k - p) : ℚ) * ((m + n - k).choose n : ℚ)) *
        (c i j r * c r l u) else 0
  have ht2 : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) •
        curNProd c (m + n - k) (curBasisNProd c k (p, i) (q, j)) (curBasis s l)) =
      ∑ u : ι, (∑ r : ι, if p ≤ m ∧ q ≤ n ∧ m + n ≤ p + q + s then
          (-1 : ℚ) ^ (p + q) * (m.factorial : ℚ) * (n.factorial : ℚ) *
            ((s.choose (m + n - p - q) : ℚ) * ((m + n - p - q).choose (n - q) : ℚ)) *
            (c i j r * c r l u) else 0) • curBasis (p + q + s - m - n) u := by
    have hk_term : ∀ k ∈ Finset.range (m + 1), (m.choose k : ℚ) •
          curNProd c (m + n - k) (curBasisNProd c k (p, i) (q, j)) (curBasis s l) =
        ∑ u : ι, (∑ r : ι, G k u r) • curBasis (p + q + s - m - n) u := by
      intro k hk; dsimp only [G]; have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      conv_lhs => rw [curBasisNProd]; dsimp only
      by_cases hpk : p ≤ k ∧ k ≤ p + q
      · simp only [hpk, and_self, ↓reduceIte, map_smul, map_sum, LinearMap.smul_apply,
          LinearMap.sum_apply, curNProd_curBasis]
        by_cases hmnk : p + q - k ≤ m + n - k ∧ m + n - k ≤ p + q - k + s
        · have hexp1 : m + n - k - (p + q - k) = m + n - p - q := by omega
          have hexp2 : p + q - k + s - (m + n - k) = p + q + s - m - n := by omega
          have hcond : p + q ≤ m + n ∧ m + n ≤ p + q + s ∧ p ≤ k ∧ k ≤ p + q :=
            ⟨by omega, by omega, hpk.1, hpk.2⟩
          simp only [curBasisNProd, hmnk, and_self, ↓reduceIte, Finset.smul_sum, smul_smul,
            hexp1, hexp2, hcond]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← Finset.sum_smul]
          refine congrArg (fun a : ℚ ↦ a • curBasis (p + q + s - m - n) u)
            (Finset.sum_congr rfl fun r _ ↦ ?_)
          have hfac1 : (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) =
              (m.factorial : ℚ) := by simpa [hk_le] using mul_choose_eq_factorial (a := m) (b := k)
          have hfac2 : ((m + n - k).factorial : ℚ) =
              (n.factorial : ℚ) * ((m - k).factorial : ℚ) * ((m + n - k).choose n : ℚ) := by
            have h := mul_choose_eq_factorial (a := m + n - k) (b := n)
            have heq : m + n - k - n = m - k := by omega
            have hle : n ≤ m + n - k := by omega
            simp only [hle, ↓reduceIte, heq] at h; rw [← h]; ring
          have hpow : (-1 : ℚ) ^ p * (-1 : ℚ) ^ (p + q - k) =
              (-1 : ℚ) ^ (p + q) * (-1 : ℚ) ^ (k - p) := by
            have h := neg_one_pow_sub_eq (a := p + q) (b := k - p) (by omega)
            have heq1 : p + q - (k - p) = p + (p + q - k) := by omega
            rw [heq1, pow_add] at h; exact h
          rw [hfac2, ← hfac1]
          calc _ = ((-1 : ℚ) ^ p * (-1 : ℚ) ^ (p + q - k)) * ((m.choose k : ℚ) *
                  (k.factorial : ℚ) * ((m - k).factorial : ℚ)) * (n.factorial : ℚ) *
                  (s.choose (m + n - p - q) : ℚ) * ((q.choose (k - p) : ℚ) *
                  ((m + n - k).choose n : ℚ)) * (c i j r * c r l u) := by ring
            _ = _ := by rw [hpow]; ring
        · simp only [curBasisNProd, hmnk, ↓reduceIte, Finset.sum_const_zero, smul_zero]
          symm; refine Finset.sum_eq_zero fun _ _ ↦ ?_
          rw [Finset.sum_eq_zero, zero_smul]; intro _ _; split_ifs <;> first | omega | rfl
      · simp only [hpk, ↓reduceIte, map_zero, LinearMap.zero_apply, smul_zero]
        symm; refine Finset.sum_eq_zero fun _ _ ↦ ?_
        rw [Finset.sum_eq_zero, zero_smul]; intro _ _; split_ifs <;> tauto
    rw [Finset.sum_congr rfl hk_term, Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp_rw [← Finset.sum_smul]; rw [Finset.sum_comm]
    refine congrArg (fun a : ℚ ↦ a • curBasis (p + q + s - m - n) u)
      (Finset.sum_congr rfl fun r _ ↦ ?_)
    dsimp only [G]; by_cases hpqmn : p + q ≤ m + n ∧ m + n ≤ p + q + s
    · have hsum_k : (∑ k ∈ Finset.range (m + 1),
          if p + q ≤ m + n ∧ m + n ≤ p + q + s ∧ p ≤ k ∧ k ≤ p + q then
            (-1 : ℚ) ^ (p + q) * (m.factorial : ℚ) * (n.factorial : ℚ) *
              (s.choose (m + n - p - q) : ℚ) *
              ((-1 : ℚ) ^ (k - p) * (q.choose (k - p) : ℚ) * ((m + n - k).choose n : ℚ)) *
              (c i j r * c r l u) else 0) =
          ((-1 : ℚ) ^ (p + q) * (m.factorial : ℚ) * (n.factorial : ℚ) *
            (s.choose (m + n - p - q) : ℚ) * (c i j r * c r l u)) * ∑ t ∈ Finset.range (q + 1),
              (-1 : ℚ) ^ t * (q.choose t : ℚ) * ((m + n - p - t).choose n : ℚ) := by
        rw [← Finset.sum_filter]; have hsplit : (∑ t ∈ Finset.range (q + 1),
            (-1 : ℚ) ^ t * (q.choose t : ℚ) * ((m + n - p - t).choose n : ℚ)) =
            ∑ t ∈ (Finset.range (q + 1)).filter (fun t ↦ p + t ≤ m),
              (-1 : ℚ) ^ t * (q.choose t : ℚ) * ((m + n - p - t).choose n : ℚ) := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _); intro t ht_mem hs
          have ht_le : t ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_mem)
          simp only [Finset.mem_filter, ht_mem, true_and, not_le] at hs
          have hch0 : ((m + n - p - t).choose n : ℚ) = 0 := by
            exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : m + n - p - t < n)
          simp [hch0]
        rw [hsplit, Finset.mul_sum]; refine Finset.sum_nbij' (fun k ↦ k - p) (fun t ↦ p + t)
          (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
          (fun t ht ↦ by simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega)
          (fun k hk ↦ by simp only [Finset.mem_filter] at hk; omega)
          (fun t ht ↦ by simp only [Finset.mem_filter] at ht; omega) (fun k hk ↦ by
            simp only [Finset.mem_filter] at hk
            have hmnk : m + n - k = m + n - p - (k - p) := by omega
            rw [hmnk]; ring)
      rw [hsum_k, ← jacobi_binomial_id p q m n hpqmn.1]
      by_cases hqn : q ≤ n
      · by_cases hpm : p ≤ m
        · have hcond : p ≤ m ∧ q ≤ n ∧ m + n ≤ p + q + s := ⟨hpm, hqn, hpqmn.2⟩
          simp only [hqn, hcond, and_self, ↓reduceIte]; ring
        · have hch0 : ((m + n - p - q).choose (n - q) : ℚ) = 0 := by
            exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : m + n - p - q < n - q)
          simp only [hqn, hpm, false_and, ↓reduceIte, hch0, mul_zero]
      · simp only [hqn, and_false, false_and, ↓reduceIte, mul_zero]
    · have hcond : ¬ (p ≤ m ∧ q ≤ n ∧ m + n ≤ p + q + s) := by omega
      simp only [hcond, ↓reduceIte]; apply Finset.sum_eq_zero; intro x _
      have hkx : ¬ (p + q ≤ m + n ∧ m + n ≤ p + q + s ∧ p ≤ x ∧ x ≤ p + q) := by tauto
      simp [hkx]
  rw [curBasisNProd_left_right c m n p q s i j l, ht2,
    curBasisNProd_left_right c n m q p s j i l, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hexp : q + p + s - n - m = p + q + s - m - n := by omega
  rw [hexp, ← add_smul]; refine congrArg (fun a : ℚ ↦ a • curBasis (p + q + s - m - n) u) ?_
  split_ifs with h1 h2
  · have hpow : (-1 : ℚ) ^ (q + p) = (-1 : ℚ) ^ (p + q) := by rw [add_comm]
    obtain ⟨hb1, hb2⟩ := binom_triple_eq p q s m n h1.1 h1.2.1 h1.2.2
    simp only [hpow, ← hb1, ← hb2, ← Finset.sum_add_distrib]
    have hjac := congrArg (fun x ↦ ((-1 : ℚ) ^ (p + q) * (m.factorial : ℚ) * (n.factorial : ℚ) *
      ((s.choose (n - q) : ℚ) * ((q + s - n).choose (m - p) : ℚ))) * x) (hc_jacobi i j l u)
    rw [Finset.mul_sum, mul_zero] at hjac
    have hdiff : (∑ r : ι, (-1 : ℚ) ^ (p + q) * (m.factorial : ℚ) * (n.factorial : ℚ) *
        ((s.choose (n - q) : ℚ) * ((q + s - n).choose (m - p) : ℚ)) *
        (c j l r * c i r u)) -
      (∑ r : ι, ((-1 : ℚ) ^ (p + q) * (m.factorial : ℚ) * (n.factorial : ℚ) *
          ((s.choose (n - q) : ℚ) * ((q + s - n).choose (m - p) : ℚ)) *
          (c i j r * c r l u) +
        (-1 : ℚ) ^ (p + q) * (n.factorial : ℚ) * (m.factorial : ℚ) *
          ((s.choose (n - q) : ℚ) * ((q + s - n).choose (m - p) : ℚ)) *
          (c i l r * c j r u))) = 0 := by
      rw [← Finset.sum_sub_distrib, ← hjac]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    exact sub_eq_zero.mp hdiff
  · omega
  · omega
  · simp [Finset.sum_const_zero]

theorem curNProd_eq_zero_of_sup_lt {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (a b : CurSpace ι) {n : ℕ} (hn : a.support.sup Prod.fst + b.support.sup Prod.fst + 1 ≤ n) :
    curNProd c n a b = 0 := by
  conv_lhs => rw [← CurSpace.sum_single a, ← CurSpace.sum_single b]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, curNProd_curBasis]
  refine Finset.sum_eq_zero fun qj hqj ↦ ?_
  rw [Finset.sum_eq_zero (fun pi hpi ↦ ?_), smul_zero]
  have hpi_le : pi.1 ≤ a.support.sup Prod.fst := Finset.le_sup hpi
  have hqj_le : qj.1 ≤ b.support.sup Prod.fst := Finset.le_sup hqj
  have hnot : ¬ (pi.1 ≤ n ∧ n ≤ pi.1 + qj.1) := by omega
  simp [curBasisNProd, hnot]

private theorem curNProd_skew_of_le {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (hc_skew : ∀ i j k, c i j k = -c j i k) (n N : ℕ) (a b : CurSpace ι)
    (hN : a.support.sup Prod.fst + b.support.sup Prod.fst + 1 ≤ N) :
    curNProd c n a b = -∑ k ∈ Finset.range N, ((-1 : ℚ) ^ (k + n) * (k.factorial : ℚ)⁻¹) •
      ((Polynomial.X ^ k : ℚ[X]) • curNProd c (n + k) b a) := by
  have hlhs : curNProd c n a b = ∑ pi ∈ a.support, ∑ qj ∈ b.support,
      curNProd c n (a pi • curBasis pi.1 pi.2) (b qj • curBasis qj.1 qj.2) := by
    conv_lhs => rw [← CurSpace.sum_single a, ← CurSpace.sum_single b]
    simp only [map_sum, LinearMap.sum_apply]; rw [Finset.sum_comm]
  have hrhs : -∑ k ∈ Finset.range N, ((-1 : ℚ) ^ (k + n) * (k.factorial : ℚ)⁻¹) •
        ((Polynomial.X ^ k : ℚ[X]) • curNProd c (n + k) b a) =
      ∑ pi ∈ a.support, ∑ qj ∈ b.support, -(∑ k ∈ Finset.range N,
        ((-1 : ℚ) ^ (k + n) * (k.factorial : ℚ)⁻¹) • ((Polynomial.X ^ k : ℚ[X]) •
          curNProd c (n + k) (b qj • curBasis qj.1 qj.2) (a pi • curBasis pi.1 pi.2))) := by
    conv_lhs => rw [← CurSpace.sum_single a, ← CurSpace.sum_single b]
    simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum]
    have hsw : (∑ k ∈ Finset.range N, ∑ x ∈ a.support, ∑ y ∈ b.support,
          ((-1 : ℚ) ^ (k + n) * (k.factorial : ℚ)⁻¹) • ((Polynomial.X ^ k : ℚ[X]) •
            curNProd c (n + k) (b y • curBasis y.1 y.2) (a x • curBasis x.1 x.2))) =
        ∑ pi ∈ a.support, ∑ qj ∈ b.support, ∑ k ∈ Finset.range N,
          ((-1 : ℚ) ^ (k + n) * (k.factorial : ℚ)⁻¹) • ((Polynomial.X ^ k : ℚ[X]) •
            curNProd c (n + k) (b qj • curBasis qj.1 qj.2) (a pi • curBasis pi.1 pi.2)) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hsw, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun pi _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
  rw [hlhs, hrhs]; refine Finset.sum_congr rfl fun pi hpi ↦ Finset.sum_congr rfl fun qj hqj ↦ ?_
  have hpi_le : pi.1 ≤ a.support.sup Prod.fst := Finset.le_sup hpi
  have hqj_le : qj.1 ≤ b.support.sup Prod.fst := Finset.le_sup hqj
  simp only [map_smul, LinearMap.smul_apply, curNProd_curBasis]
  rw [curBasisNProd_skew c hc_skew n pi.1 qj.1 pi.2 qj.2, smul_neg, smul_neg,
    Finset.smul_sum, Finset.smul_sum]
  have hsub : Finset.range (pi.1 + qj.1 + 1) ⊆ Finset.range N := Finset.range_mono (by omega)
  refine congrArg Neg.neg ((Finset.sum_subset hsub ?_).trans ?_)
  · intro k _ hk_not; rw [Finset.mem_range, not_lt] at hk_not
    have hnot : ¬ (qj.1 ≤ n + k ∧ n + k ≤ qj.1 + pi.1) := by omega
    simp [curBasisNProd, hnot]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_comm (a pi) ((-1) ^ (k + n) * (k.factorial : ℚ)⁻¹),
      smul_comm (b qj) ((-1) ^ (k + n) * (k.factorial : ℚ)⁻¹)]
    refine congrArg (fun x : CurSpace ι ↦ ((-1 : ℚ) ^ (k + n) * (k.factorial : ℚ)⁻¹) • x) ?_
    rw [smul_algebra_smul_comm (a pi) (Polynomial.X ^ k),
      smul_algebra_smul_comm (b qj) (Polynomial.X ^ k), smul_comm (b qj) (a pi)]

theorem curNProd_partial_left {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (n : ℕ) (a b : CurSpace ι) :
    curNProd c n (curPartial a) b = if n = 0 then 0 else -((n : ℚ) • curNProd c (n - 1) a b) := by
  induction a using CurSpace.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]; split_ifs <;> simp [smul_add, add_comm]
  | single pi r =>
    induction b using CurSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; split_ifs <;> simp [smul_add, add_comm]
    | single qj s =>
      simp only [map_smul, LinearMap.smul_apply, curPartial_curBasis, curNProd_curBasis]
      cases n with
      | zero => simp [curBasisNProd]
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          smul_smul, ← neg_smul]
        by_cases hpm : pi.1 ≤ m ∧ m ≤ pi.1 + qj.1
        · have hpm' : pi.1 + 1 ≤ m + 1 ∧ m + 1 ≤ pi.1 + 1 + qj.1 := ⟨by omega, by omega⟩
          have hsub1 : m + 1 - (pi.1 + 1) = m - pi.1 := by omega
          have hsub2 : pi.1 + 1 + qj.1 - (m + 1) = pi.1 + qj.1 - m := by omega
          simp only [curBasisNProd, hpm, hpm', and_self, ↓reduceIte, hsub1, hsub2,
            Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          refine congrArg (fun a : ℚ ↦ a • curBasis (pi.1 + qj.1 - m) k) ?_
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
        · simp only [curBasisNProd_def]; split_ifs <;> first | omega | simp

/-- Constructs a purely even `LieConformalSuperalgebra ℚ (curGrading ι)` on `CurSpace ι`
from skew-symmetric Lie algebra structure constants `c` satisfying the Jacobi identity. -/
@[instance_reducible]
def curLieConformal {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (hc_skew : ∀ i j k, c i j k = -c j i k) (hc_jacobi : ∀ i j k l,
      ∑ r : ι, (c j k r * c i r l - c i k r * c j r l - c i j r * c r k l) = 0) :
    LieConformalSuperalgebra ℚ (curGrading ι) where
  nProd := curNProd c; nProd_eventually_zero a b :=
    ⟨a.support.sup Prod.fst + b.support.sup Prod.fst + 1,
      fun _ hn ↦ curNProd_eq_zero_of_sup_lt c a b hn⟩
  nProd_mem_grading n i j a b ha hb := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rcases eq_zero_or_eq_one j with rfl | rfl
      · simp [curGrading]
      · simp only [curGrading_one, Submodule.mem_bot] at hb; simp [hb]
    · simp only [curGrading_one, Submodule.mem_bot] at ha; simp [ha]
  partial_nProd n a b := by rw [curX_smul_eq]; exact curNProd_partial_left c n a b
  nProd_skew n i j a b ha hb := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rcases eq_zero_or_eq_one j with rfl | rfl
      · refine ⟨a.support.sup Prod.fst + b.support.sup Prod.fst + 1,
          fun k hk ↦ curNProd_eq_zero_of_sup_lt c b a (by omega), ?_⟩
        simp only [Superalgebra.koszulSign_zero_left, one_smul]
        exact curNProd_skew_of_le c hc_skew n _ a b (le_refl _)
      · simp only [curGrading_one, Submodule.mem_bot] at hb
        exact ⟨0, fun _ _ ↦ by simp [hb], by simp [hb]⟩
    · simp only [curGrading_one, Submodule.mem_bot] at ha
      exact ⟨0, fun _ _ ↦ by simp [ha], by simp [ha]⟩
  nProd_jacobi m n i j a b d ha hb := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rcases eq_zero_or_eq_one j with rfl | rfl
      · clear ha hb; simp only [Superalgebra.koszulSign_zero_left, one_smul]
        induction a using CurSpace.induction_linear with
        | zero => simp
        | add x y hx hy =>
          simp only [map_add, LinearMap.add_apply, hx, hy, smul_add, Finset.sum_add_distrib]; abel
        | single pi r => induction b using CurSpace.induction_linear with
          | zero => simp
          | add x y hx hy =>
            simp only [map_add, LinearMap.add_apply, hx, hy, smul_add, Finset.sum_add_distrib]; abel
          | single qj s => induction d using CurSpace.induction_linear with
            | zero => simp
            | add x y hx hy =>
              simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]; abel
            | single ul t =>
              simp only [map_smul, LinearMap.smul_apply, curNProd_curBasis]
              rw [curBasisNProd_jacobi c hc_jacobi m n pi.1 qj.1 ul.1 pi.2 qj.2 ul.2, smul_add,
                smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [smul_comm (m.choose k : ℚ), smul_comm (m.choose k : ℚ),
                  smul_comm (m.choose k : ℚ)]
              · rw [smul_comm s r]
      · simp only [curGrading_one, Submodule.mem_bot] at hb; simp [hb]
    · simp only [curGrading_one, Submodule.mem_bot] at ha; simp [ha]

/-! ### Diagonal conformal automorphisms and zero-mode conformal endomorphisms -/

/-- `ℚ`-linear diagonal scaling on `CurSpace ι` induced by weights `ε : ι → ℚ`. -/
def curScaleMap {ι : Type*} (ε : ι → ℚ) : CurSpace ι →ₗ[ℚ] CurSpace ι :=
  CurSpace.lsum fun pi : ℕ × ι ↦
    LinearMap.toSpanSingleton ℚ (CurSpace ι) (ε pi.2 • curBasis pi.1 pi.2)

@[simp] theorem curScaleMap_curBasis {ι : Type*} (ε : ι → ℚ) (p : ℕ) (i : ι) :
    curScaleMap ε (curBasis p i) = ε i • curBasis p i := by
  simp [curScaleMap]

private theorem curScaleMap_comp_partial {ι : Type*} (ε : ι → ℚ) (x : CurSpace ι) :
    curScaleMap ε (curPartial x) = curPartial (curScaleMap ε x) := by
  induction x using CurSpace.induction_linear with
  | zero => simp | add a b ha hb => simp [map_add, ha, hb]
  | single pi r => simp only [map_smul, curPartial_curBasis, curScaleMap_curBasis]

theorem curScaleMap_smul_poly {ι : Type*} (ε : ι → ℚ) (p : ℚ[X]) (x : CurSpace ι) :
    curScaleMap ε (p • x) = p • curScaleMap ε x := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [add_smul, map_add, hf, hg]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, mul_smul,
      ← Polynomial.algebraMap_eq, algebraMap_smul ℚ[X] a, algebraMap_smul ℚ[X] a, map_smul]
    congr 1; induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ', mul_smul, mul_smul, curX_smul_eq, curX_smul_eq, curScaleMap_comp_partial, ihk]

theorem curScaleMap_id {ι : Type*} (b : CurSpace ι) :
    curScaleMap (fun _ : ι ↦ (1 : ℚ)) b = b := by
  induction b using CurSpace.induction_linear with
  | zero => simp | add x y hx hy => simp [map_add, hx, hy]
  | single pi r => simp

/-- Diagonal conformal automorphism of `Cur(g)` induced by nonzero weights `ε : ι → ℚ`
satisfying `c i j k ≠ 0 → ε k = ε i * ε j`. -/
def curScaleAut {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (hc_skew : ∀ i j k, c i j k = -c j i k) (hc_jacobi : ∀ i j k l,
      ∑ r : ι, (c j k r * c i r l - c i k r * c j r l - c i j r * c r k l) = 0)
    (ε : ι → ℚ) (hε : ∀ i, ε i ≠ 0) (hc : ∀ i j k, c i j k ≠ 0 → ε k = ε i * ε j) :
    let _ := curLieConformal c hc_skew hc_jacobi; ConformalAut ℚ (curGrading ι) :=
  let _ := curLieConformal c hc_skew hc_jacobi
  { toFun := curScaleMap ε, map_add' := map_add _, map_smul' := curScaleMap_smul_poly ε
    invFun := curScaleMap (fun i ↦ (ε i)⁻¹)
    left_inv := fun x ↦ by
      induction x using CurSpace.induction_linear with
      | zero => simp | add a b ha hb => simp [map_add, ha, hb]
      | single pi r =>
        simp only [map_smul, curScaleMap_curBasis, smul_smul]
        rw [mul_assoc, mul_inv_cancel₀ (hε pi.2), mul_one]
    right_inv := fun x ↦ by
      induction x using CurSpace.induction_linear with
      | zero => simp | add a b ha hb => simp [map_add, ha, hb]
      | single pi r =>
        simp only [map_smul, curScaleMap_curBasis, smul_smul]
        rw [mul_assoc, inv_mul_cancel₀ (hε pi.2), mul_one]
    map_mem_grading := fun {θ x} hx ↦ by
      rcases eq_zero_or_eq_one θ with rfl | rfl
      · simp [curGrading]
      · simp only [curGrading_one, Submodule.mem_bot] at hx ⊢; simp [hx]
    map_nProd := fun n a b ↦ by
      change curScaleMap ε (curNProd c n a b) = curNProd c n (curScaleMap ε a) (curScaleMap ε b)
      induction a using CurSpace.induction_linear with
      | zero => simp | add x y hx hy => simp [map_add, LinearMap.add_apply, hx, hy]
      | single pi r => induction b using CurSpace.induction_linear with
        | zero => simp | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
        | single qj s =>
          simp only [map_smul, LinearMap.smul_apply, curScaleMap_curBasis, curNProd_curBasis,
            smul_smul]
          have hscal : s * r = (s * ε qj.2) * (r * ε pi.2) * (ε pi.2 * ε qj.2)⁻¹ := by
            have h1' := hε pi.2; have h2' := hε qj.2; field_simp [h1', h2']
          rw [hscal, ← smul_smul]; congr 1; simp only [curBasisNProd]; split_ifs with hpn
          · simp only [map_smul, map_sum, curScaleMap_curBasis, Finset.smul_sum, smul_smul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            refine congrArg (fun a : ℚ ↦ a • curBasis (pi.1 + qj.1 - n) k) ?_
            by_cases hck : c pi.2 qj.2 k = 0
            · simp [hck]
            · rw [hc pi.2 qj.2 k hck]; have h1' := hε pi.2; have h2' := hε qj.2
              field_simp [h1', h2']
          · simp }

theorem curScaleAut_toLinearEquiv_apply {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (hc_skew : ∀ i j k, c i j k = -c j i k) (hc_jacobi : ∀ i j k l,
      ∑ r : ι, (c j k r * c i r l - c i k r * c j r l - c i j r * c r k l) = 0)
    (ε : ι → ℚ) (hε : ∀ i, ε i ≠ 0) (hc : ∀ i j k, c i j k ≠ 0 → ε k = ε i * ε j)
    (x : CurSpace ι) :
    let _ := curLieConformal c hc_skew hc_jacobi
    (curScaleAut c hc_skew hc_jacobi ε hε hc).toLinearEquiv x = curScaleMap ε x := rfl

theorem curScaleAut_apply_curBasis {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (hc_skew : ∀ i j k, c i j k = -c j i k) (hc_jacobi : ∀ i j k l,
      ∑ r : ι, (c j k r * c i r l - c i k r * c j r l - c i j r * c r k l) = 0)
    (ε : ι → ℚ) (hε : ∀ i, ε i ≠ 0) (hc : ∀ i j k, c i j k ≠ 0 → ε k = ε i * ε j)
    (p : ℕ) (i : ι) :
    let _ := curLieConformal c hc_skew hc_jacobi
    (curScaleAut c hc_skew hc_jacobi ε hε hc) (curBasis p i) = ε i • curBasis p i :=
  curScaleMap_curBasis ε p i

/-- The `n`-th mode `f_{(n)}(∂^p e_i) = p^{\underline{n}} ∂^{p-n} T(e_i)` of a zero-mode
conformal endomorphism `f_λ(e_i) = T(e_i)`. -/
def curModeEndo {ι : Type*} [Fintype ι] (T : ι → ι → ℚ) (n : ℕ) :
    CurSpace ι →ₗ[ℚ] CurSpace ι :=
  CurSpace.lsum fun pi : ℕ × ι ↦ LinearMap.toSpanSingleton ℚ (CurSpace ι) (if n ≤ pi.1 then
      (pi.1.descFactorial n : ℚ) • ∑ k : ι, T pi.2 k • curBasis (pi.1 - n) k else 0)

@[simp] theorem curModeEndo_curBasis {ι : Type*} [Fintype ι] (T : ι → ι → ℚ) (n p : ℕ) (i : ι) :
    curModeEndo T n (curBasis p i) =
      if n ≤ p then (p.descFactorial n : ℚ) • ∑ k : ι, T i k • curBasis (p - n) k else 0 := by
  simp [curModeEndo]

theorem curModeEndo_zero_curBasis {ι : Type*} [Fintype ι] (T : ι → ι → ℚ) (p : ℕ)
    (i : ι) : curModeEndo T 0 (curBasis p i) = ∑ k : ι, T i k • curBasis p k := by simp

theorem curModeEndo_succ_curBasis_zero {ι : Type*} [Fintype ι] (T : ι → ι → ℚ) (n : ℕ)
    (i : ι) : curModeEndo T (n + 1) (curBasis 0 i) = 0 := by simp

private theorem curModeEndo_partial_comm {ι : Type*} [Fintype ι] (T : ι → ι → ℚ) (n : ℕ)
    (x : CurSpace ι) : curPartial (curModeEndo T n x) - curModeEndo T n (curPartial x) =
      if n = 0 then 0 else -((n : ℚ) • curModeEndo T (n - 1) x) := by
  induction x using CurSpace.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add]; rw [← sub_add_sub_comm, ha, hb]; split_ifs <;> simp [smul_add, add_comm]
  | single pi r =>
    simp only [map_smul, ← smul_sub]
    split_ifs with hn
    · subst hn; simp [curPartial_curBasis]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp only [Nat.succ_sub_one, ← smul_neg]; rw [smul_comm ((m.succ : ℕ) : ℚ) r]; congr 1
      rw [curPartial_curBasis, curModeEndo_curBasis, curModeEndo_curBasis, curModeEndo_curBasis]
      by_cases hmp : m ≤ pi.1
      · by_cases hm1p : m + 1 ≤ pi.1
        · have hexp1 : pi.1 - (m + 1) + 1 = pi.1 - m := by omega
          have hexp2 : pi.1 + 1 - (m + 1) = pi.1 - m := by omega
          have hm1p' : m + 1 ≤ pi.1 + 1 := by omega
          simp only [hm1p, hm1p', hmp, ↓reduceIte, map_smul, map_sum, curPartial_curBasis,
            hexp1, hexp2, smul_smul, ← sub_smul, ← neg_smul]
          refine congrArg (fun a : ℚ ↦ a • ∑ k : ι, T pi.2 k • curBasis (pi.1 - m) k) ?_
          rw [Nat.descFactorial_succ, Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
            Nat.cast_sub hmp]; push_cast; ring
        · have hpeq : pi.1 = m := by omega
          subst hpeq
          simp only [Nat.not_succ_le_self, le_refl, ↓reduceIte, zero_sub, map_zero, smul_smul,
            ← neg_smul, Nat.sub_self]
          refine congrArg (fun a : ℚ ↦ a • ∑ k : ι, T pi.2 k • curBasis 0 k) ?_
          rw [Nat.succ_descFactorial_succ, Nat.cast_mul]; ring
      · have hm1p : ¬ (m + 1 ≤ pi.1) := by omega
        have hm1p' : ¬ (m + 1 ≤ pi.1 + 1) := by omega
        simp [hm1p, hm1p', hmp]

/-- Zero-mode conformal endomorphism `f ∈ Cend(Cur(g))` with `f_λ(e_i) = T(e_i)`. -/
def curZeroModeMap {ι : Type*} [Fintype ι] (T : ι → ι → ℚ) :
    ConformalLinearMap ℚ (curGrading ι) (curGrading ι) where
  nMap := curModeEndo T; nMap_eventually_zero x := by
    refine ⟨x.support.sup Prod.fst + 1, fun n hn ↦ ?_⟩
    rw [← CurSpace.sum_single x, map_sum]; apply Finset.sum_eq_zero; intro pi hpi
    have hpi_le : pi.1 ≤ x.support.sup Prod.fst := Finset.le_sup hpi
    rw [map_smul, curModeEndo_curBasis, ite_eq_right (by omega : ¬ (n ≤ pi.1)), smul_zero]
  partial_comm n x := by simp only [curX_smul_eq]; exact curModeEndo_partial_comm T n x

@[simp] theorem curZeroModeMap_nMap_zero_curBasis {ι : Type*} [Fintype ι] (T : ι → ι → ℚ)
    (p : ℕ) (i : ι) : (curZeroModeMap T).nMap 0 (curBasis p i) = ∑ k : ι, T i k • curBasis p k :=
  curModeEndo_zero_curBasis T p i

@[simp] theorem curZeroModeMap_nMap_succ_curBasis_zero {ι : Type*} [Fintype ι] (T : ι → ι → ℚ)
    (n : ℕ) (i : ι) : (curZeroModeMap T).nMap (n + 1) (curBasis 0 i) = 0 :=
  curModeEndo_succ_curBasis_zero T n i

/-! ### General derivation membership helpers on `CurSpace ι` -/

theorem cur_mem_chomGrading_zero {ι : Type*}
    (f : ConformalLinearMap ℚ (curGrading ι) (curGrading ι)) :
    f ∈ ConformalLinearMap.chomGrading (curGrading ι) (curGrading ι) 0 := by
  intro _ i _ hx; rcases eq_zero_or_eq_one i with rfl | rfl
  · simp [curGrading]
  · simp only [curGrading_one, Submodule.mem_bot] at hx; simp [hx, curGrading]

theorem cur_chomGrading_one {ι : Type*} :
    ConformalLinearMap.chomGrading (curGrading ι) (curGrading ι) 1 = ⊥ := by
  rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]; ext n x
  have hfx := hf n (by simp [curGrading] : x ∈ curGrading ι 0)
  have h01 : (0 : ZMod 2) + 1 = 1 := by decide
  rw [h01, curGrading_one, Submodule.mem_bot] at hfx; exact DFunLike.congr_fun hfx _

theorem cur_cderSigmaSubmodule_iff_at_zero {ι : Type*} [LieConformalSuperalgebra ℚ (curGrading ι)]
    (σ : ConformalAut ℚ (curGrading ι)) (d : ConformalLinearMap ℚ (curGrading ι) (curGrading ι)) :
    d ∈ cderSigmaSubmodule (curGrading ι) σ ↔
      IsConformalSigmaDerivationAt (curGrading ι) σ 0 d := by
  have h1 : cderSigmaTauAtSubmodule (curGrading ι) σ 1 1 = ⊥ := by
    rw [eq_bot_iff]; intro f hf
    have hmem : f ∈ ConformalLinearMap.chomGrading (curGrading ι) (curGrading ι) 1 := hf.1
    rw [cur_chomGrading_one, Submodule.mem_bot] at hmem; rw [Submodule.mem_bot]; exact hmem
  rw [cderSigmaSubmodule_def, cderSigmaTauSubmodule_def, h1, sup_bot_eq]; rfl

theorem cur_cderAlphaBetaGammaSubmodule_iff_at_zero {ι : Type*}
    [LieConformalSuperalgebra ℚ (curGrading ι)] (α β γ : ℚ)
    (d : ConformalLinearMap ℚ (curGrading ι) (curGrading ι)) :
    d ∈ cderAlphaBetaGammaSubmodule (curGrading ι) α β γ ↔
      IsConformalAlphaBetaGammaDerivationAt (curGrading ι) α β γ 0 d := by
  have h1 : cderAlphaBetaGammaAtSubmodule (curGrading ι) α β γ 1 = ⊥ := by
    rw [eq_bot_iff]; intro f hf
    have hmem : f ∈ ConformalLinearMap.chomGrading (curGrading ι) (curGrading ι) 1 := hf.1
    rw [cur_chomGrading_one, Submodule.mem_bot] at hmem; rw [Submodule.mem_bot]; exact hmem
  change d ∈ cderAlphaBetaGammaAtSubmodule (curGrading ι) α β γ 0 ⊔
    cderAlphaBetaGammaAtSubmodule (curGrading ι) α β γ 1 ↔ _
  rw [h1, sup_bot_eq]; rfl

theorem curZeroModeMap_mem_cderSubmodule_iff {ι : Type*} [Fintype ι]
    [LieConformalSuperalgebra ℚ (curGrading ι)] (T : ι → ι → ℚ) :
    curZeroModeMap T ∈ cderSubmodule (curGrading ι) ↔
      curZeroModeMap T ∈ cderAlphaBetaGammaSubmodule (curGrading ι) 1 1 1 := by
  have h1 : isConformalDerivationAtSubmodule (curGrading ι) 1 = ⊥ := by
    rw [eq_bot_iff]; intro f hf
    have hmem : f ∈ ConformalLinearMap.chomGrading (curGrading ι) (curGrading ι) 1 := hf.1
    rw [cur_chomGrading_one, Submodule.mem_bot] at hmem; rw [Submodule.mem_bot]; exact hmem
  change curZeroModeMap T ∈ isConformalDerivationAtSubmodule (curGrading ι) 0 ⊔
    isConformalDerivationAtSubmodule (curGrading ι) 1 ↔ _
  rw [h1, sup_bot_eq, cur_cderAlphaBetaGammaSubmodule_iff_at_zero]
  change (curZeroModeMap T ∈ ConformalLinearMap.chomGrading (curGrading ι) (curGrading ι) 0 ∧
      ∀ ⦃i : ZMod 2⦄ ⦃a : CurSpace ι⦄ (b : CurSpace ι), a ∈ curGrading ι i →
        (curZeroModeMap T).evalOnConfPolyRight (curGrading ι) (lambdaBracket (curGrading ι) a b) =
          bracketRightPoly (curGrading ι) ((curZeroModeMap T).evalLambda a) b +
            Superalgebra.koszulSign 0 i •
              bracketRightVarPoly (curGrading ι) a ((curZeroModeMap T).evalLambda b)) ↔
    (curZeroModeMap T ∈ ConformalLinearMap.chomGrading (curGrading ι) (curGrading ι) 0 ∧
      ∀ ⦃i : ZMod 2⦄ ⦃a : CurSpace ι⦄ (b : CurSpace ι), a ∈ curGrading ι i →
        (1 : ℚ) • (curZeroModeMap T).evalOnConfPolyRight (curGrading ι)
            (lambdaBracket (curGrading ι) a b) =
          (1 : ℚ) • bracketRightPoly (curGrading ι) ((curZeroModeMap T).evalLambda a) b +
            ((1 : ℚ) * (Superalgebra.koszulSign 0 i : ℚ)) •
              bracketRightVarPoly (curGrading ι) a ((curZeroModeMap T).evalLambda b))
  simp

private theorem descFactorial_div_factorial (a b : ℕ) :
    (b.factorial : ℚ)⁻¹ * (a.descFactorial b : ℚ) = (a.choose b : ℚ) := by
  have h1 : (a.descFactorial b : ℚ) = (a.choose b : ℚ) * (b.factorial : ℚ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose a b).trans (mul_comm _ _)
  have hb : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  rw [h1]; field_simp [hb]

private theorem curZeroModeMap_basis_rel {ι : Type*} [Fintype ι]
    (c : ι → ι → ι → ℚ) (hc_skew : ∀ i j k, c i j k = -c j i k) (hc_jacobi : ∀ i j k l,
      ∑ r : ι, (c j k r * c i r l - c i k r * c j r l - c i j r * c r k l) = 0)
    (α β γ : ℚ) (ε : ι → ℚ) (T : ι → ι → ℚ) (h : ∀ i j k : ι, α * ∑ r : ι, c i j r * T r k =
      ∑ r : ι, (β * T i r * ε j * c r j k + γ * T j r * c i r k)) (p q m n : ℕ) (i j : ι) :
    let _ := curLieConformal c hc_skew hc_jacobi
    (α • (curZeroModeMap T).evalOnConfPolyRight (curGrading ι)
      (lambdaBracket (curGrading ι) (curBasis p i) (curBasis q j))) (m, n) =
    (β • bracketRightPoly (curGrading ι) ((curZeroModeMap T).evalLambda (curBasis p i))
        ((curScaleMap ε) (curBasis q j)) + γ • bracketRightVarPoly (curGrading ι) (curBasis p i)
        ((curZeroModeMap T).evalLambda (curBasis q j))) (m, n) := by
  let _ := curLieConformal c hc_skew hc_jacobi
  simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_add, Pi.add_apply,
    ConformalLinearMap.evalOnConfPolyRight_apply, lambdaBracket_apply,
    bracketRightPoly_apply, ConformalLinearMap.evalLambda_apply, curScaleMap_curBasis,
    bracketRightVarPoly_apply]
  change α • ((m.factorial : ℚ)⁻¹ • curModeEndo T m
      ((n.factorial : ℚ)⁻¹ • curNProd c n (curBasis p i) (curBasis q j))) =
    β • ∑ x ∈ Finset.range (m + 1), ((x.factorial : ℚ)⁻¹ * (n.factorial : ℚ)⁻¹) •
        curNProd c (x + n) (((m - x).factorial : ℚ)⁻¹ • curModeEndo T (m - x) (curBasis p i))
          (ε j • curBasis q j) + γ • ((n.factorial : ℚ)⁻¹ • curNProd c n (curBasis p i)
      ((m.factorial : ℚ)⁻¹ • curModeEndo T m (curBasis q j)))
  have ht1 : α • ((m.factorial : ℚ)⁻¹ • curModeEndo T m
      ((n.factorial : ℚ)⁻¹ • curNProd c n (curBasis p i) (curBasis q j))) =
      if p ≤ n ∧ m + n ≤ p + q then
        ((-1 : ℚ) ^ p * (((p + q - n).choose m : ℚ) * (q.choose (n - p) : ℚ))) •
          ∑ k : ι, (α * ∑ r : ι, c i j r * T r k) • curBasis (p + q - m - n) k else 0 := by
    simp only [curNProd_curBasis, curBasisNProd]; by_cases hpn : p ≤ n ∧ n ≤ p + q
    · simp only [hpn, and_self, ↓reduceIte, map_smul, map_sum, curModeEndo_curBasis]
      by_cases hmn : m ≤ p + q - n
      · have hexp : p + q - n - m = p + q - m - n := by omega
        have hcond : p ≤ n ∧ m + n ≤ p + q := ⟨hpn.1, by omega⟩
        simp only [hmn, hcond, and_self, ↓reduceIte, hexp, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_smul]
        refine congrArg (fun a : ℚ ↦ a • curBasis (p + q - m - n) k) ?_
        have hnne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hch := descFactorial_div_factorial (p + q - n) m
        simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        calc _ = (-1 : ℚ) ^ p * (((m.factorial : ℚ)⁻¹ * ((p + q - n).descFactorial m : ℚ)) *
                (q.choose (n - p) : ℚ)) * (α * (c i j r * T r k)) *
                ((n.factorial : ℚ)⁻¹ * (n.factorial : ℚ)) := by ring
          _ = _ := by rw [hch, inv_mul_cancel₀ hnne]; ring
      · simp only [hmn, ↓reduceIte, smul_zero, Finset.sum_const_zero]
        split_ifs <;> first | omega | rfl
    · simp only [hpn, ↓reduceIte, map_zero, smul_zero]; split_ifs <;> first | omega | rfl
  have ht3 : γ • ((n.factorial : ℚ)⁻¹ • curNProd c n (curBasis p i)
      ((m.factorial : ℚ)⁻¹ • curModeEndo T m (curBasis q j))) = if p ≤ n ∧ m + n ≤ p + q then
        ((-1 : ℚ) ^ p * (((p + q - n).choose m : ℚ) * (q.choose (n - p) : ℚ))) •
          ∑ k : ι, (∑ r : ι, γ * T j r * c i r k) • curBasis (p + q - m - n) k else 0 := by
    simp only [curModeEndo_curBasis]; by_cases hmq : m ≤ q
    · simp only [hmq, ↓reduceIte, map_smul, map_sum, curNProd_curBasis, curBasisNProd]
      by_cases hpn : p ≤ n ∧ n ≤ p + (q - m)
      · have hexp : p + (q - m) - n = p + q - m - n := by omega
        have hcond : p ≤ n ∧ m + n ≤ p + q := ⟨hpn.1, by omega⟩
        simp only [hpn, hcond, and_self, ↓reduceIte, hexp, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_smul]
        refine congrArg (fun a : ℚ ↦ a • curBasis (p + q - m - n) k) ?_
        have hnne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hch := descFactorial_div_factorial q m
        have hbinom : (q.choose m : ℚ) * ((q - m).choose (n - p) : ℚ) =
            ((p + q - n).choose m : ℚ) * (q.choose (n - p) : ℚ) := by
          have hm1 := Nat.choose_mul (n := q) (k := q - (n - p)) (s := m) (by omega)
          have hs1 : q.choose (q - (n - p)) = q.choose (n - p) :=
            Nat.choose_symm (by omega : n - p ≤ q)
          have hs2 : (q - m).choose (q - (n - p) - m) = (q - m).choose (n - p) := by
            have heq : q - m - (n - p) = q - (n - p) - m := by omega
            rw [← heq]; exact Nat.choose_symm (by omega : n - p ≤ q - m)
          have heq3 : q - (n - p) = p + q - n := by omega
          rw [hs1, hs2, heq3] at hm1
          have hm1' := congrArg (Nat.cast : ℕ → ℚ) hm1
          simp only [Nat.cast_mul] at hm1'; rw [mul_comm] at hm1'; exact hm1'.symm
        simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        calc _ = (-1 : ℚ) ^ p * (((m.factorial : ℚ)⁻¹ * (q.descFactorial m : ℚ)) *
                ((q - m).choose (n - p) : ℚ)) * (γ * T j r * c i r k) *
                ((n.factorial : ℚ)⁻¹ * (n.factorial : ℚ)) := by ring
          _ = _ := by rw [hch, hbinom, inv_mul_cancel₀ hnne]; ring
      · have hcond : ¬ (p ≤ n ∧ m + n ≤ p + q) := by omega
        simp only [hpn, ↓reduceIte, Finset.sum_const_zero, smul_zero]
        exact (ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond).symm
    · have hcond : ¬ (p ≤ n ∧ m + n ≤ p + q) := by omega
      simp only [hmq, ↓reduceIte, map_zero, smul_zero]
      exact (ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond).symm
  let F : ℕ → ι → ℚ := fun s k ↦ if p ≤ m + n ∧ m + n ≤ p + q ∧ m - p ≤ s then
    (-1 : ℚ) ^ p * (q.choose (m + n - p) : ℚ) *
      ((-1 : ℚ) ^ (m - s) * (p.choose (m - s) : ℚ) * ((s + n).choose n : ℚ)) *
      (∑ r : ι, T i r * ε j * c r j k) else 0
  have ht2 : β • ∑ x ∈ Finset.range (m + 1), ((x.factorial : ℚ)⁻¹ * (n.factorial : ℚ)⁻¹) •
        curNProd c (x + n) (((m - x).factorial : ℚ)⁻¹ • curModeEndo T (m - x) (curBasis p i))
          (ε j • curBasis q j) = if p ≤ n ∧ m + n ≤ p + q then
        ((-1 : ℚ) ^ p * (((p + q - n).choose m : ℚ) * (q.choose (n - p) : ℚ))) •
          ∑ k : ι, (∑ r : ι, β * T i r * ε j * c r j k) • curBasis (p + q - m - n) k else 0 := by
    have hsterm : ∀ s ∈ Finset.range (m + 1), ((s.factorial : ℚ)⁻¹ * (n.factorial : ℚ)⁻¹) •
          curNProd c (s + n) (((m - s).factorial : ℚ)⁻¹ • curModeEndo T (m - s) (curBasis p i))
            (ε j • curBasis q j) = ∑ k : ι, F s k • curBasis (p + q - m - n) k := by
      intro s hs; dsimp only [F]; have hs_le : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      simp only [curModeEndo_curBasis]; by_cases hms : m - s ≤ p
      · simp only [hms, ↓reduceIte, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
          curNProd_curBasis, curBasisNProd]
        by_cases hcond : p ≤ m + n ∧ m + n ≤ p + q
        · have hsub1 : p - (m - s) ≤ s + n ∧ s + n ≤ p - (m - s) + q := ⟨by omega, by omega⟩
          have hsub2 : s + n - (p - (m - s)) = m + n - p := by omega
          have hsub3 : p - (m - s) + q - (s + n) = p + q - m - n := by omega
          have hcond' : p ≤ m + n ∧ m + n ≤ p + q ∧ m - p ≤ s := ⟨hcond.1, hcond.2, by omega⟩
          simp only [hsub1, and_self, ↓reduceIte, hsub2, hsub3, hcond', Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_smul]
          refine congrArg (fun a : ℚ ↦ a • curBasis (p + q - m - n) k) ?_
          have hch1 := descFactorial_div_factorial p (m - s)
          have hch2 := factorial_add_inv_mul (a := s) (b := n)
          have hpow := neg_one_pow_sub_eq (a := p) (b := m - s) hms
          simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          calc _ = (q.choose (m + n - p) : ℚ) * (-1 : ℚ) ^ (p - (m - s)) *
                  (((m - s).factorial : ℚ)⁻¹ * (p.descFactorial (m - s) : ℚ)) *
                  (((s.factorial : ℚ)⁻¹ * (n.factorial : ℚ)⁻¹) * ((s + n).factorial : ℚ)) *
                  (T i r * ε j * c r j k) := by ring
            _ = _ := by rw [hch1, hch2, hpow]; ring
        · have hsub1 : ¬ (p - (m - s) ≤ s + n ∧ s + n ≤ p - (m - s) + q) := by omega
          have hcond' : ¬ (p ≤ m + n ∧ m + n ≤ p + q ∧ m - p ≤ s) := by omega
          simp only [hsub1, ↓reduceIte, smul_zero, hcond', zero_smul, Finset.sum_const_zero]
      · have hcond' : ¬ (p ≤ m + n ∧ m + n ≤ p + q ∧ m - p ≤ s) := by omega
        simp only [hms, ↓reduceIte, map_zero, LinearMap.zero_apply, smul_zero, hcond', zero_smul,
          Finset.sum_const_zero]
    have hsum_k : ∀ k : ι, (∑ s ∈ Finset.range (m + 1), F s k) = if p ≤ n ∧ m + n ≤ p + q then
          (-1 : ℚ) ^ p * (((p + q - n).choose m : ℚ) * (q.choose (n - p) : ℚ)) *
            (∑ r : ι, T i r * ε j * c r j k) else 0 := by
      intro k; dsimp only [F]; by_cases hcond : p ≤ m + n ∧ m + n ≤ p + q
      · have hcongr : (∑ s ∈ Finset.range (m + 1),
            if p ≤ m + n ∧ m + n ≤ p + q ∧ m - p ≤ s then
              (-1 : ℚ) ^ p * (q.choose (m + n - p) : ℚ) *
                ((-1 : ℚ) ^ (m - s) * (p.choose (m - s) : ℚ) * ((s + n).choose n : ℚ)) *
                (∑ r : ι, T i r * ε j * c r j k) else 0) =
            ∑ s ∈ Finset.range (m + 1), if m - p ≤ s then
              (-1 : ℚ) ^ p * (q.choose (m + n - p) : ℚ) *
                ((-1 : ℚ) ^ (m - s) * (p.choose (m - s) : ℚ) * ((s + n).choose n : ℚ)) *
                (∑ r : ι, T i r * ε j * c r j k) else 0 :=
          Finset.sum_congr rfl fun s _ ↦ by
            simp only [hcond.1, hcond.2, true_and]
        rw [hcongr, ← Finset.sum_filter]
        have hsum_t : (∑ s ∈ (Finset.range (m + 1)).filter (fun s ↦ m - p ≤ s),
              (-1 : ℚ) ^ p * (q.choose (m + n - p) : ℚ) *
                ((-1 : ℚ) ^ (m - s) * (p.choose (m - s) : ℚ) * ((s + n).choose n : ℚ)) *
                (∑ r : ι, T i r * ε j * c r j k)) =
            ((-1 : ℚ) ^ p * (q.choose (m + n - p) : ℚ) * (∑ r : ι, T i r * ε j * c r j k)) *
              ∑ t ∈ Finset.range (p + 1),
                (-1 : ℚ) ^ t * (p.choose t : ℚ) * ((m + n - t).choose n : ℚ) := by
          have hsplit : (∑ t ∈ Finset.range (p + 1),
              (-1 : ℚ) ^ t * (p.choose t : ℚ) * ((m + n - t).choose n : ℚ)) =
              ∑ t ∈ (Finset.range (p + 1)).filter (fun t ↦ t ≤ m),
                (-1 : ℚ) ^ t * (p.choose t : ℚ) * ((m + n - t).choose n : ℚ) := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _); intro t ht_mem hs
            have ht_le : t ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_mem)
            simp only [Finset.mem_filter, ht_mem, true_and, not_le] at hs
            have hch0 : ((m + n - t).choose n : ℚ) = 0 := by
              exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : m + n - t < n)
            simp [hch0]
          rw [hsplit, Finset.mul_sum]; refine Finset.sum_nbij' (fun s ↦ m - s) (fun t ↦ m - t)
            (fun s hs ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega)
            (fun t ht ↦ by simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega)
            (fun s hs ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hs; omega)
            (fun t ht ↦ by simp only [Finset.mem_filter, Finset.mem_range] at ht; omega)
            (fun s hs ↦ by
              simp only [Finset.mem_filter, Finset.mem_range] at hs
              have heq : m + n - (m - s) = s + n := by omega
              rw [heq]; ring)
        have hjac := jacobi_binomial_id 0 p m n (by omega)
        simp_rw [Nat.sub_zero] at hjac; rw [hsum_t, ← hjac]
        by_cases hpn : p ≤ n
        · have hfull : p ≤ n ∧ m + n ≤ p + q := ⟨hpn, hcond.2⟩
          obtain ⟨_, hb2⟩ := binom_triple_eq 0 p q m n (Nat.zero_le m) hpn (by omega)
          simp only [hpn, hfull, and_self, ↓reduceIte, Nat.sub_zero] at hb2 ⊢
          calc _ = (-1 : ℚ) ^ p * ((q.choose (m + n - p) : ℚ) * ((m + n - p).choose (n - p) : ℚ)) *
                  (∑ r : ι, T i r * ε j * c r j k) := by ring
            _ = _ := by rw [← hb2]; ring
        · simp [hpn]
      · have hfull : ¬ (p ≤ n ∧ m + n ≤ p + q) := by omega
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hfull)]
        apply Finset.sum_eq_zero; intro s _
        have hs' : ¬ (p ≤ m + n ∧ m + n ≤ p + q ∧ m - p ≤ s) := by tauto
        exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hs'
    rw [Finset.sum_congr rfl hsterm, Finset.sum_comm, Finset.smul_sum]
    have hsum_k' : ∑ k : ι, β • ∑ s ∈ Finset.range (m + 1), F s k • curBasis (p + q - m - n) k =
        ∑ k : ι, (if p ≤ n ∧ m + n ≤ p + q then
          β * ((-1 : ℚ) ^ p * (((p + q - n).choose m : ℚ) * (q.choose (n - p) : ℚ))) *
            (∑ r : ι, T i r * ε j * c r j k) else 0) • curBasis (p + q - m - n) k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_smul, hsum_k k, smul_smul]
      split_ifs <;> simp [mul_assoc]
    rw [hsum_k']
    by_cases hfull : p ≤ n ∧ m + n ≤ p + q
    · simp only [hfull, and_self, ↓reduceIte, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul]; refine congrArg (fun a : ℚ ↦ a • curBasis (p + q - m - n) k) ?_
      simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    · simp [hfull]
  rw [ht1, ht2, ht3]; split_ifs with hfull
  · rw [← smul_add]; congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_smul]; refine congrArg (fun a : ℚ ↦ a • curBasis (p + q - m - n) k) ?_
    rw [h i j k, Finset.sum_add_distrib]
  · simp

private theorem curZeroModeMap_all_rel {ι : Type*} [Fintype ι]
    (c : ι → ι → ι → ℚ) (hc_skew : ∀ i j k, c i j k = -c j i k) (hc_jacobi : ∀ i j k l,
      ∑ r : ι, (c j k r * c i r l - c i k r * c j r l - c i j r * c r k l) = 0)
    (α β γ : ℚ) (ε : ι → ℚ) (T : ι → ι → ℚ) (h : ∀ i j k : ι, α * ∑ r : ι, c i j r * T r k =
      ∑ r : ι, (β * T i r * ε j * c r j k + γ * T j r * c i r k)) (a b : CurSpace ι) :
    let _ := curLieConformal c hc_skew hc_jacobi
    α • (curZeroModeMap T).evalOnConfPolyRight (curGrading ι) (lambdaBracket (curGrading ι) a b) =
      β • bracketRightPoly (curGrading ι) ((curZeroModeMap T).evalLambda a) (curScaleMap ε b) +
        γ • bracketRightVarPoly (curGrading ι) a ((curZeroModeMap T).evalLambda b) := by
  let _ := curLieConformal c hc_skew hc_jacobi
  induction a using CurSpace.induction_linear with
  | zero => refine Finsupp.ext fun ⟨m, n⟩ ↦ ?_; simp [ConformalLinearMap.evalOnConfPolyRight_apply,
      bracketRightPoly_apply, bracketRightVarPoly_apply]
  | add x y hx hy =>
    refine Finsupp.ext fun ⟨m, n⟩ ↦ ?_
    have hx' := DFunLike.congr_fun hx (m, n); have hy' := DFunLike.congr_fun hy (m, n)
    have hlb : lambdaBracket (curGrading ι) (x + y) b =
        lambdaBracket (curGrading ι) x b + lambdaBracket (curGrading ι) y b := by
      ext k; simp [lambdaBracket_apply]
    rw [hlb]; simp only [map_add, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
      ConformalLinearMap.evalOnConfPolyRight_apply, bracketRightPoly_apply,
      ConformalLinearMap.evalLambda_apply, bracketRightVarPoly_apply, smul_add] at hx' hy' ⊢
    rw [hx', hy']; simp only [LinearMap.add_apply, smul_add, Finset.sum_add_distrib, add_comm _ n]
    abel
  | single pi r =>
    induction b using CurSpace.induction_linear with
    | zero => refine Finsupp.ext fun ⟨m, n⟩ ↦ ?_; simp [
        ConformalLinearMap.evalOnConfPolyRight_apply, bracketRightPoly_apply,
        bracketRightVarPoly_apply]
    | add x y hx hy =>
      refine Finsupp.ext fun ⟨m, n⟩ ↦ ?_
      have hx' := DFunLike.congr_fun hx (m, n); have hy' := DFunLike.congr_fun hy (m, n)
      have hlb : lambdaBracket (curGrading ι) (r • curBasis pi.1 pi.2) (x + y) =
          lambdaBracket (curGrading ι) (r • curBasis pi.1 pi.2) x +
            lambdaBracket (curGrading ι) (r • curBasis pi.1 pi.2) y := by
        ext k; simp [lambdaBracket_apply]
      rw [hlb]; simp only [map_add, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
        ConformalLinearMap.evalOnConfPolyRight_apply, bracketRightPoly_apply,
        ConformalLinearMap.evalLambda_apply, bracketRightVarPoly_apply, smul_add] at hx' hy' ⊢
      rw [hx', hy']; simp only [smul_add, Finset.sum_add_distrib, add_comm _ n]; abel
    | single qj s =>
      refine Finsupp.ext fun ⟨m, n⟩ ↦ ?_
      have h0 := curZeroModeMap_basis_rel c hc_skew hc_jacobi α β γ ε T h pi.1 qj.1 m n pi.2 qj.2
      have hlb : lambdaBracket (curGrading ι) (r • curBasis pi.1 pi.2) (s • curBasis qj.1 qj.2) =
          (r * s) • lambdaBracket (curGrading ι) (curBasis pi.1 pi.2) (curBasis qj.1 qj.2) := by
        ext k; simp only [lambdaBracket_apply, Finsupp.coe_smul, Pi.smul_apply, map_smul,
          LinearMap.smul_apply, smul_smul, mul_comm]
      rw [hlb]; simp only [map_smul, LinearMap.smul_apply, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.coe_add, Pi.add_apply, ConformalLinearMap.evalOnConfPolyRight_apply,
        bracketRightPoly_apply, ConformalLinearMap.evalLambda_apply,
        bracketRightVarPoly_apply] at h0 ⊢
      have hscal := congrArg (fun x : CurSpace ι ↦ (r * s) • x) h0
      simp only [smul_add, smul_smul, Finset.smul_sum] at hscal
      refine Eq.trans ?_ (hscal.trans ?_)
      · simp only [smul_smul]; congr 1; ring
      · congr 1
        · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [smul_smul]; congr 1; ring
        · simp only [smul_smul]; congr 1; ring

private theorem curZeroModeMap_coeff_of_rel {ι : Type*} [Fintype ι]
    (c : ι → ι → ι → ℚ) (hc_skew : ∀ i j k, c i j k = -c j i k) (hc_jacobi : ∀ i j k l,
      ∑ r : ι, (c j k r * c i r l - c i k r * c j r l - c i j r * c r k l) = 0)
    (α β γ : ℚ) (ε : ι → ℚ) (T : ι → ι → ℚ) (h : ∀ a b : CurSpace ι,
      let _ := curLieConformal c hc_skew hc_jacobi
      α • (curZeroModeMap T).evalOnConfPolyRight (curGrading ι) (lambdaBracket (curGrading ι) a b) =
        β • bracketRightPoly (curGrading ι) ((curZeroModeMap T).evalLambda a) (curScaleMap ε b) +
          γ • bracketRightVarPoly (curGrading ι) a ((curZeroModeMap T).evalLambda b))
    (i j k : ι) :
    α * ∑ r : ι, c i j r * T r k =
      ∑ r : ι, (β * T i r * ε j * c r j k + γ * T j r * c i r k) := by
  let _ := curLieConformal c hc_skew hc_jacobi
  have hb := DFunLike.congr_fun
    (DFunLike.congr_fun (h (curBasis 0 i) (curBasis 0 j)) (0, 0)) (0, k)
  simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_add, Pi.add_apply,
    ConformalLinearMap.evalOnConfPolyRight_apply, lambdaBracket_apply, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul, bracketRightPoly_apply, Nat.zero_add, Finset.range_one,
    Finset.sum_singleton, Nat.sub_zero, mul_one, ConformalLinearMap.evalLambda_apply,
    bracketRightVarPoly_apply] at hb
  change α * ((curZeroModeMap T).nMap 0 (curNProd c 0 (curBasis 0 i) (curBasis 0 j))) (0, k) =
    β * (curNProd c 0 ((curZeroModeMap T).nMap 0 (curBasis 0 i)) (curScaleMap ε (curBasis 0 j)))
      (0, k) +
    γ * (curNProd c 0 (curBasis 0 i) ((curZeroModeMap T).nMap 0 (curBasis 0 j))) (0, k) at hb
  simp only [curNProd_curBasis, curBasisNProd_zero_zero, map_sum, map_smul,
    curZeroModeMap_nMap_zero_curBasis, curScaleMap_curBasis] at hb
  have h1 : (∑ x : ι, c i j x • ∑ k_1 : ι, T x k_1 • curBasis 0 k_1) (0, k) =
      ∑ r : ι, c i j r * T r k := by
    rw [cur_finset_sum_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [CurSpace.smul_apply, curBasis_sum_apply]; simp
  have h3 : (∑ x : ι, T j x • ∑ k_1 : ι, c i x k_1 • curBasis 0 k_1) (0, k) =
      ∑ r : ι, T j r * c i r k := by
    rw [cur_finset_sum_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [CurSpace.smul_apply, curBasis_sum_apply]; simp
  have h2' : ((∑ x : ι, T i x • (curNProd c 0) (curBasis 0 x)) (curBasis 0 j)) (0, k) =
      ∑ r : ι, T i r * (c r j k) := by
    rw [LinearMap.sum_apply, cur_finset_sum_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [LinearMap.smul_apply, CurSpace.smul_apply, curNProd_curBasis,
      curBasisNProd_zero_zero, curBasis_sum_apply]; simp
  rw [h1, h3, CurSpace.smul_apply, h2'] at hb
  simp only [Finset.mul_sum] at hb ⊢; rw [← Finset.sum_add_distrib] at hb
  exact hb.trans (Finset.sum_congr rfl fun r _ ↦ by ring)

theorem curZeroModeMap_mem_cderSigma {ι : Type*} [Fintype ι]
    (c : ι → ι → ι → ℚ) (hc_skew : ∀ i j k, c i j k = -c j i k) (hc_jacobi : ∀ i j k l,
      ∑ r : ι, (c j k r * c i r l - c i k r * c j r l - c i j r * c r k l) = 0)
    (ε : ι → ℚ) (hε : ∀ i, ε i ≠ 0) (hc : ∀ i j k, c i j k ≠ 0 → ε k = ε i * ε j)
    (T : ι → ι → ℚ) :
    let _ := curLieConformal c hc_skew hc_jacobi
    curZeroModeMap T ∈
      cderSigmaSubmodule (curGrading ι) (curScaleAut c hc_skew hc_jacobi ε hε hc) ↔
    (∀ i j k : ι,
      ∑ r : ι, c i j r * T r k = ∑ r : ι, (T i r * ε j * c r j k + T j r * c i r k)) := by
  let _ := curLieConformal c hc_skew hc_jacobi; dsimp only; rw [cur_cderSigmaSubmodule_iff_at_zero]
  change (curZeroModeMap T ∈ ConformalLinearMap.chomGrading (curGrading ι) (curGrading ι) 0 ∧
      ∀ ⦃a_deg : ZMod 2⦄ ⦃a : CurSpace ι⦄ (b : CurSpace ι), a ∈ curGrading ι a_deg →
        (curZeroModeMap T).evalOnConfPolyRight (curGrading ι) (lambdaBracket (curGrading ι) a b) =
          bracketRightPoly (curGrading ι) ((curZeroModeMap T).evalLambda a)
            ((curScaleAut c hc_skew hc_jacobi ε hε hc).toLinearEquiv b) +
            Superalgebra.koszulSign 0 a_deg • bracketRightVarPoly (curGrading ι)
              ((1 : ConformalAut ℚ (curGrading ι)).toLinearEquiv a)
              ((curZeroModeMap T).evalLambda b)) ↔ _
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨cur_mem_chomGrading_zero _, fun a_deg a b ha ↦ ?_⟩⟩
  · simpa using curZeroModeMap_coeff_of_rel c hc_skew hc_jacobi 1 1 1 ε T fun a b ↦ by
      have hab := h b (by simp [curGrading] : a ∈ curGrading ι 0)
      simpa only [Superalgebra.koszulSign_zero_left, one_smul,
        curScaleAut_toLinearEquiv_apply, ConformalAut.one_apply] using hab
  · rcases eq_zero_or_eq_one a_deg with rfl | rfl
    · have hrel := curZeroModeMap_all_rel c hc_skew hc_jacobi 1 1 1 ε T
        (fun i j k ↦ by simpa [one_mul] using h i j k) a b
      simpa only [Superalgebra.koszulSign_zero_left, one_smul,
        curScaleAut_toLinearEquiv_apply, ConformalAut.one_apply] using hrel
    · simp only [curGrading_one, Submodule.mem_bot] at ha; subst ha; ext ⟨m, n⟩; simp

theorem curZeroModeMap_mem_cderAlphaBetaGamma {ι : Type*} [Fintype ι]
    (c : ι → ι → ι → ℚ) (hc_skew : ∀ i j k, c i j k = -c j i k) (hc_jacobi : ∀ i j k l,
      ∑ r : ι, (c j k r * c i r l - c i k r * c j r l - c i j r * c r k l) = 0)
    (α β γ : ℚ) (T : ι → ι → ℚ) :
    let _ := curLieConformal c hc_skew hc_jacobi
    curZeroModeMap T ∈ cderAlphaBetaGammaSubmodule (curGrading ι) α β γ ↔ (∀ i j k : ι,
      α * ∑ r : ι, c i j r * T r k = ∑ r : ι, (β * T i r * c r j k + γ * T j r * c i r k)) := by
  let _ := curLieConformal c hc_skew hc_jacobi; dsimp only
  rw [cur_cderAlphaBetaGammaSubmodule_iff_at_zero]
  change (curZeroModeMap T ∈ ConformalLinearMap.chomGrading (curGrading ι) (curGrading ι) 0 ∧
      ∀ ⦃a_deg : ZMod 2⦄ ⦃a : CurSpace ι⦄ (b : CurSpace ι), a ∈ curGrading ι a_deg →
        α • (curZeroModeMap T).evalOnConfPolyRight (curGrading ι)
            (lambdaBracket (curGrading ι) a b) =
          β • bracketRightPoly (curGrading ι) ((curZeroModeMap T).evalLambda a) b +
            (γ * (Superalgebra.koszulSign 0 a_deg : ℚ)) •
              bracketRightVarPoly (curGrading ι) a ((curZeroModeMap T).evalLambda b)) ↔ _
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨cur_mem_chomGrading_zero _, fun a_deg a b ha ↦ ?_⟩⟩
  · have h' := curZeroModeMap_coeff_of_rel c hc_skew hc_jacobi α β γ (fun _ ↦ 1) T fun a b ↦ by
      have hab := h b (by simp [curGrading] : a ∈ curGrading ι 0)
      simpa only [Superalgebra.koszulSign_zero_left, Units.val_one, Int.cast_one, mul_one,
        curScaleMap_id] using hab
    simpa [mul_one] using h'
  · rcases eq_zero_or_eq_one a_deg with rfl | rfl
    · have hrel := curZeroModeMap_all_rel c hc_skew hc_jacobi α β γ (fun _ ↦ 1) T
        (fun i j k ↦ by simpa [mul_one] using h i j k) a b
      simpa only [Superalgebra.koszulSign_zero_left, Units.val_one, Int.cast_one, mul_one,
        curScaleMap_id] using hrel
    · simp only [curGrading_one, Submodule.mem_bot] at ha; subst ha; ext ⟨m, n⟩; simp

/-! ### Explicit non-abelian current Lie conformal algebras: `Cur(aff)`, `Cur(h_3)`, `Cur(d_6)` -/

/-- Structure constants of the 2-dimensional non-abelian Lie algebra `[e_0, e_1] = e_1`. -/
def affCoeff (i j k : Fin 2) : ℚ :=
  if i = 0 ∧ j = 1 ∧ k = 1 then 1 else if i = 1 ∧ j = 0 ∧ k = 1 then -1 else 0

theorem affCoeff_def (i j k : Fin 2) :
    affCoeff i j k = if i = 0 ∧ j = 1 ∧ k = 1 then 1 else if i = 1 ∧ j = 0 ∧ k = 1 then -1 else 0 :=
  rfl

theorem affCoeff_skew (i j k : Fin 2) : affCoeff i j k = -affCoeff j i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [affCoeff]

theorem affCoeff_jacobi (i j k l : Fin 2) :
    ∑ r : Fin 2, (affCoeff j k r * affCoeff i r l - affCoeff i k r * affCoeff j r l -
      affCoeff i j r * affCoeff r k l) = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [affCoeff]

/-- The 2-dimensional non-abelian current Lie conformal algebra `Cur(aff)`. -/
@[instance_reducible] def curAff : LieConformalSuperalgebra ℚ (curGrading (Fin 2)) :=
  curLieConformal affCoeff affCoeff_skew affCoeff_jacobi

theorem curAff_nonabelian :
    let _ := curAff; lambdaBracket (curGrading (Fin 2)) (curBasis 0 0) (curBasis 0 1) ≠ 0 := by
  dsimp only; intro h; have h0 := DFunLike.congr_fun (DFunLike.congr_fun h 0) (0, 1)
  rw [lambdaBracket_apply] at h0
  change (((0 : ℕ).factorial : ℚ)⁻¹ • curNProd affCoeff 0 (curBasis 0 0) (curBasis 0 1)) (0, 1) =
    0 at h0
  rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, curNProd_curBasis,
    curBasisNProd_zero_zero, cur_finset_sum_apply] at h0
  simp [affCoeff, curBasis_apply] at h0

theorem curAff_center_eq_bot :
    let _ := curAff; center (curGrading (Fin 2)) = ⊥ := by
  dsimp only; rw [eq_bot_iff]; intro a ha; rw [mem_center_iff] at ha; ext ⟨p, i⟩
  have haux : ∀ (j₀ : Fin 2) (s₀ : ℚ), (∀ q j, (curBasisNProd affCoeff p (q, j) (0, j₀)) (0, 1) =
      if (q, j) = (p, i) then s₀ else 0) → s₀ ≠ 0 → a (p, i) = 0 := by
    intro j₀ s₀ hspec hs₀
    have ha_pj : curNProd affCoeff p a (curBasis 0 j₀) = 0 := ha p (curBasis 0 j₀)
    have hsum : curNProd affCoeff p a (curBasis 0 j₀) =
        ∑ qj ∈ a.support, curNProd affCoeff p (a qj • curBasis qj.1 qj.2) (curBasis 0 j₀) := by
      conv_lhs => rw [← CurSpace.sum_single a]; rw [map_sum, LinearMap.sum_apply]
    have h0 := DFunLike.congr_fun (hsum.symm.trans ha_pj) (0, 1); rw [cur_finset_sum_apply] at h0
    have hterm : ∀ qj ∈ a.support,
        (curNProd affCoeff p (a qj • curBasis qj.1 qj.2) (curBasis 0 j₀)) (0, 1) =
          if qj = (p, i) then s₀ * a (p, i) else 0 := by
      intro qj _; simp only [map_smul, LinearMap.smul_apply, curNProd_curBasis, CurSpace.smul_apply,
        hspec qj.1 qj.2, mul_ite, mul_zero]
      split_ifs with hq
      · rcases qj with ⟨q1, q2⟩; rw [hq, mul_comm]
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0; split_ifs at h0 with hmem
    · exact (mul_eq_zero.mp h0).resolve_left hs₀
    · exact CurSpace.notMem_support_iff.mp hmem
  have hpne : (-1 : ℚ) ^ p * (p.factorial : ℚ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero p (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))
  fin_cases i
  · refine haux 1 ((-1 : ℚ) ^ p * (p.factorial : ℚ)) (fun q j ↦ ?_) hpne
    by_cases hqp : q = p
    · subst hqp; fin_cases j <;> simp [curBasisNProd, affCoeff, curBasis_apply]
    · have h0 : ¬ (q ≤ p ∧ p ≤ q + 0) := by omega
      have h1 : (q, j) ≠ (p, (0 : Fin 2)) := fun h ↦ hqp (congrArg Prod.fst h)
      rw [curBasisNProd_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc h0)]; simp [h1]
  · refine haux 0 (-((-1 : ℚ) ^ p * (p.factorial : ℚ))) (fun q j ↦ ?_) (neg_ne_zero.mpr hpne)
    by_cases hqp : q = p
    · subst hqp; fin_cases j <;> simp [curBasisNProd, affCoeff, curBasis_apply]
    · have h0 : ¬ (q ≤ p ∧ p ≤ q + 0) := by omega
      have h1 : (q, j) ≠ (p, (1 : Fin 2)) := fun h ↦ hqp (congrArg Prod.fst h)
      rw [curBasisNProd_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc h0)]; simp [h1]

/-- Structure constants of the 3-dimensional Heisenberg Lie algebra `[e_0, e_1] = e_2`. -/
def h3Coeff (i j k : Fin 3) : ℚ :=
  if i = 0 ∧ j = 1 ∧ k = 2 then 1 else if i = 1 ∧ j = 0 ∧ k = 2 then -1 else 0

theorem h3Coeff_def (i j k : Fin 3) : h3Coeff i j k =
    if i = 0 ∧ j = 1 ∧ k = 2 then 1 else if i = 1 ∧ j = 0 ∧ k = 2 then -1 else 0 := rfl

theorem h3Coeff_skew (i j k : Fin 3) : h3Coeff i j k = -h3Coeff j i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [h3Coeff]

theorem h3Coeff_jacobi (i j k l : Fin 3) : ∑ r : Fin 3, (h3Coeff j k r * h3Coeff i r l -
    h3Coeff i k r * h3Coeff j r l - h3Coeff i j r * h3Coeff r k l) = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [h3Coeff]

/-- The 3-dimensional Heisenberg current Lie conformal algebra `Cur(h_3)`. -/
@[instance_reducible] def curH3 : LieConformalSuperalgebra ℚ (curGrading (Fin 3)) :=
  curLieConformal h3Coeff h3Coeff_skew h3Coeff_jacobi

theorem curH3_nonabelian :
    let _ := curH3; lambdaBracket (curGrading (Fin 3)) (curBasis 0 0) (curBasis 0 1) ≠ 0 := by
  dsimp only; intro h; have h0 := DFunLike.congr_fun (DFunLike.congr_fun h 0) (0, 2)
  rw [lambdaBracket_apply] at h0
  change (((0 : ℕ).factorial : ℚ)⁻¹ • curNProd h3Coeff 0 (curBasis 0 0) (curBasis 0 1)) (0, 2) =
    0 at h0
  rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, curNProd_curBasis,
    curBasisNProd_zero_zero, curBasis_sum_apply] at h0; norm_num [h3Coeff_def] at h0

theorem curH3_basis_two_mem_center (p : ℕ) :
    let _ := curH3; curBasis p 2 ∈ center (curGrading (Fin 3)) := by
  dsimp only; rw [mem_center_iff]; intro n b; change curNProd h3Coeff n (curBasis p 2) b = 0
  induction b using CurSpace.induction_linear with
  | zero => simp | add x y hx hy => simp [map_add, hx, hy]
  | single qj s =>
    simp only [map_smul, curNProd_curBasis, curBasisNProd]; split_ifs
    · have hc0 : ∀ k : Fin 3, h3Coeff 2 qj.2 k = 0 := fun k ↦ by
        fin_cases k <;> rcases qj with ⟨q, j⟩ <;> fin_cases j <;> norm_num [h3Coeff]
      simp [hc0]
    · simp

/-- Positive bracket table for `d_6 = span {h, p_1, q_1, p_2, q_2, z}`. -/
def d6PosInt (i j k : Fin 6) : ℤ :=
  if (i = 0 ∧ j = 1 ∧ k = 1) ∨ (i = 0 ∧ j = 3 ∧ k = 3) ∨
     (i = 1 ∧ j = 2 ∧ k = 5) ∨ (i = 3 ∧ j = 4 ∧ k = 5) then 1
  else if (i = 0 ∧ j = 2 ∧ k = 2) ∨ (i = 0 ∧ j = 4 ∧ k = 4) then -1 else 0

theorem d6PosInt_def (i j k : Fin 6) : d6PosInt i j k =
    if (i = 0 ∧ j = 1 ∧ k = 1) ∨ (i = 0 ∧ j = 3 ∧ k = 3) ∨
       (i = 1 ∧ j = 2 ∧ k = 5) ∨ (i = 3 ∧ j = 4 ∧ k = 5) then 1
    else if (i = 0 ∧ j = 2 ∧ k = 2) ∨ (i = 0 ∧ j = 4 ∧ k = 4) then -1 else 0 := rfl

private theorem d6PosInt_jacobi (i j k l : Fin 6) :
    ∑ r : Fin 6, ((d6PosInt j k r - d6PosInt k j r) * (d6PosInt i r l - d6PosInt r i l) -
       (d6PosInt i k r - d6PosInt k i r) * (d6PosInt j r l - d6PosInt r j l) -
       (d6PosInt i j r - d6PosInt j i r) * (d6PosInt r k l - d6PosInt k r l)) = 0 := by
  revert i j k l; decide

/-- Structure constants of the 6-dimensional diamond Lie algebra `d_6`. -/
def d6Coeff (i j k : Fin 6) : ℚ := ((d6PosInt i j k - d6PosInt j i k : ℤ) : ℚ)

theorem d6Coeff_def (i j k : Fin 6) :
    d6Coeff i j k = ((d6PosInt i j k - d6PosInt j i k : ℤ) : ℚ) := rfl

theorem d6Coeff_skew (i j k : Fin 6) : d6Coeff i j k = -d6Coeff j i k := by simp [d6Coeff]

theorem d6Coeff_jacobi (i j k l : Fin 6) :
    ∑ r : Fin 6, (d6Coeff j k r * d6Coeff i r l - d6Coeff i k r * d6Coeff j r l -
      d6Coeff i j r * d6Coeff r k l) = 0 := by
  have h : (((∑ r : Fin 6,
      ((d6PosInt j k r - d6PosInt k j r) * (d6PosInt i r l - d6PosInt r i l) -
       (d6PosInt i k r - d6PosInt k i r) * (d6PosInt j r l - d6PosInt r j l) -
       (d6PosInt i j r - d6PosInt j i r) * (d6PosInt r k l - d6PosInt k r l)) : ℤ) : ℚ)) = 0 := by
    exact_mod_cast d6PosInt_jacobi i j k l
  dsimp only [d6Coeff]; push_cast at h ⊢; exact h

/-- The 6-dimensional diamond current Lie conformal algebra `Cur(d_6)`. -/
@[instance_reducible] def curD6 : LieConformalSuperalgebra ℚ (curGrading (Fin 6)) :=
  curLieConformal d6Coeff d6Coeff_skew d6Coeff_jacobi

theorem curD6_nonabelian :
    let _ := curD6; lambdaBracket (curGrading (Fin 6)) (curBasis 0 1) (curBasis 0 2) ≠ 0 := by
  dsimp only; intro h; have h0 := DFunLike.congr_fun (DFunLike.congr_fun h 0) (0, 5)
  rw [lambdaBracket_apply] at h0
  change (((0 : ℕ).factorial : ℚ)⁻¹ • curNProd d6Coeff 0 (curBasis 0 1) (curBasis 0 2)) (0, 5) =
    0 at h0
  rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, curNProd_curBasis,
    curBasisNProd_zero_zero, cur_finset_sum_apply] at h0
  simp only [CurSpace.smul_apply, curBasis_apply] at h0
  norm_num [Fin.sum_univ_six, d6Coeff, d6PosInt] at h0

end
end
end Papers.arxiv_2105_09292

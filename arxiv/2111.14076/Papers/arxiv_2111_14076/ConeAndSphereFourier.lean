module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, Minh Quy Pham, Thang Pham,
   "Structural theorems on the distance sets over finite fields", arXiv:2111.14076,
   https://arxiv.org/abs/2111.14076. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_14076.FourierPrelims

/-!
# Cone and Zero-Radius Sphere Discrete Fourier Analysis

Discrete Fourier analysis of the isotropic cone $C_n \subseteq F^n$ and zero-radius sphere
$S_0 \subseteq F^d$ over finite fields of odd characteristic, spectral weights
$\Omega^+, \Omega^-, \Omega^0$ of $|\widehat{1_A}|^2$, and master identities for
$\mathcal{SQ}(A) + \mathcal{ZR}(A)/2$ and $\mathcal{ZR}(A)/2$.

## Main declarations

- **Cone, sphere, cylinder**: `coneNorm`, `coneNorm_def`, `coneNorm_snoc`, `coneNorm_zero`,
  `coneNorm_neg`, `coneNorm_smul`, `coneSet`, `coneSet_def`, `mem_coneSet_iff`,
  `mem_coneSet_snoc_iff`, `zeroSphere`, `zeroSphere_def`, `mem_zeroSphere_iff`,
  `zero_mem_zeroSphere`, `liftCylinder`, `liftCylinder_def`, `mem_liftCylinder_iff`,
  `card_liftCylinder`, `normFourier_setIndicator_liftCylinder`.
- **Fourier & spectral weights**: `normFourier_setIndicator_coneSet`,
  `normFourier_setIndicator_zeroSphere`, `omegaPos`, `omegaPos_def`, `omegaPos_nonneg`, `omegaNeg`,
  `omegaNeg_def`, `omegaNeg_nonneg`, `omegaZero`, `omegaZero_def`, `omegaZero_nonneg`,
  `omegaZero_eq_sum_filter_quadraticChar`, `omegaPos_add_omegaNeg_add_omegaZero`,
  `omegaPos_le_plancherel_sub_omegaZero`, `omegaNeg_le_plancherel_sub_omegaZero`,
  `omegaZero_le_plancherel_sub_omegaPos`, `omegaZero_le_plancherel_sub_omegaNeg`,
  `sq_card_mul_le_omegaZero`, `omegaZero_eq_sum_zeroSphere_fourier`, `omegaZero_eq_odd`,
  `omegaZero_le_min_odd`.
- **Master identities & witnesses**: `sqDistCount_add_half_zeroDistCount_eq_cone`,
  `sqDistCount_add_half_zeroDistCount_eq_sum`, `half_zeroDistCount_eq_sum`,
  `normFourier_setIndicator_coneSet_witness_zmod3`,
  `omegaPos_add_omegaNeg_add_omegaZero_witness_zmod3`,
  `sqDistCount_add_half_zeroDistCount_eq_sum_witness_zmod5`.

## Source correspondence

`main.tex`: Section 2 (`\eqref{conDe}`, ``,
`\eqref{FFC}`), Section 3.1 (`\eqref{MainForm}`, `\eqref{A+F}`, `\eqref{triv}`,
`\eqref{S0Fourier}`, `\eqref{Omezero}`), Section 3.2 (`\eqref{defA0}`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2111_14076.FiniteFieldDistance

open FiniteFieldRestriction (dotProd quadGaussSum)

/-! ### Private Helpers -/

private lemma addChar_map_sum_eq_prod {A M ι : Type*} [AddCommMonoid A] [CommMonoid M]
    (e : AddChar A M) (s : Finset ι) (f : ι → A) : e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical induction s using Finset.induction with
  | empty => simp | insert a t hat ih => simp [hat, e.map_add_eq_mul, ih]

private lemma snoc_sub_snoc {α : Type*} [Sub α] {d : ℕ} (u v : Fin d → α) (s t : α) :
    (Fin.snoc u s : Fin (d + 1) → α) - Fin.snoc v t = Fin.snoc (u - v) (s - t) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]

private lemma snoc_eq_zero_iff {α : Type*} [Zero α] {d : ℕ} (u : Fin d → α) (s : α) :
    (Fin.snoc u s : Fin (d + 1) → α) = 0 ↔ u = 0 ∧ s = 0 := by
  refine ⟨fun h ↦ ⟨funext fun j ↦ ?_, ?_⟩, fun ⟨hu, hs⟩ ↦ ?_⟩
  · simpa [Fin.snoc_castSucc] using congrFun h (Fin.castSucc j)
  · simpa [Fin.snoc_last] using congrFun h (Fin.last d)
  · subst hu hs; ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private lemma sum_dotProd_mul_setIndicator {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} (e : AddChar F ℂ) (S : Finset (Fin n → F)) (m : Fin n → F) :
    ∑ x : Fin n → F, e (-(dotProd m x)) * setIndicator S x = ∑ x ∈ S, e (-(dotProd m x)) := by
  simp only [setIndicator_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

private lemma quadraticChar_four_eq_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) : quadraticChar F (4 : F) = 1 := by
  rw [show (4 : F) = 2 ^ 2 by norm_num, map_pow, quadraticChar_sq_one (Ring.two_ne_zero hF)]

private lemma zpow_neg_succ_mul {q : ℂ} (hq : q ≠ 0) (n : ℕ) :
    q ^ (-((n + 1 : ℕ) : ℤ)) * q = q ^ (-(n : ℤ)) := by
  nth_rw 2 [← zpow_one q]; rw [← zpow_add₀ hq]; congr 1; omega

private lemma sum_addChar_mul_sqNorm_sub_dotProd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {d : ℕ} {a : F} (ha : a ≠ 0)
    (u : Fin d → F) : ∑ x : Fin d → F, e (a * sqNorm x - dotProd u x) =
      (quadraticChar F a : ℂ) ^ d * quadGaussSum e 1 ^ d * e (-(sqNorm u / (4 * a))) := by
  have h4 : (4 : F) ≠ 0 := four_ne_zero hF
  simp_rw [fun x : Fin d → F ↦ show e (a * sqNorm x - dotProd u x) =
      ∏ i : Fin d, e (a * x i ^ 2 + (-u i) * x i) from by
    rw [sqNorm_eq_sum_sq, FiniteFieldRestriction.dotProd_def, ← addChar_map_sum_eq_prod]
    congr 1; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [(Fintype.prod_sum fun (i : Fin d) (t : F) ↦ e (a * t ^ 2 + (-u i) * t)).symm]
  simp_rw [fun i ↦ show ∑ t : F, e (a * t ^ 2 + (-u i) * t) =
      ((quadraticChar F a : ℂ) * quadGaussSum e 1) * e (-(u i ^ 2 / (4 * a))) by
    rw [sum_addChar_mul_sq_add_mul hF he ha (-u i)]; congr 2; field_simp [h4, ha]]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_pow,
    ← addChar_map_sum_eq_prod, Finset.sum_neg_distrib, ← Finset.sum_div, ← sqNorm_eq_sum_sq]

private lemma normFourier_setIndicator_filter_zero {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {k : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive) (q : (Fin k → F) → F)
    (m : Fin k → F) (C : ℂ) (f : F → ℂ)
    (hs : ∀ s ∈ Finset.univ.erase (0 : F), ∑ x : Fin k → F, e (s * q x - dotProd m x) = C * f s) :
    normFourier e (setIndicator (Finset.univ.filter fun x ↦ q x = 0)) m =
      (if m = 0 then (Fintype.card F : ℂ) ^ (-(1 : ℤ)) else 0) +
        (Fintype.card F : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) * C * ∑ s ∈ Finset.univ.erase (0 : F), f s := by
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [normFourier_def, sum_dotProd_mul_setIndicator, ← zpow_neg_succ_mul hqC k,
    mul_assoc _ (Fintype.card F : ℂ),
    show (Fintype.card F : ℂ) * ∑ x ∈ Finset.univ.filter (fun x ↦ q x = 0), e (-(dotProd m x)) =
        ∑ s : F, ∑ x : Fin k → F, e (s * q x - dotProd m x) from by
      rw [Finset.sum_comm]; simp_rw [fun x : Fin k → F ↦ show ∑ s : F, e (s * q x - dotProd m x) =
          if q x = 0 then (Fintype.card F : ℂ) * e (-(dotProd m x)) else 0 from by
        simp_rw [fun s ↦ show e (s * q x - dotProd m x) = e (-(dotProd m x)) * e (s * q x) by
          rw [sub_eq_add_neg, add_comm, e.map_add_eq_mul], ← Finset.mul_sum,
          show ∑ s : F, e (s * q x) = if q x = 0 then (Fintype.card F : ℂ) else 0 from by
            simpa [AddChar.mulShift_apply] using AddChar.sum_mulShift (q x) he]
        split_ifs <;> ring, Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
    show ∑ x : Fin k → F, e ((0 : F) * q x - dotProd m x) =
        if m = 0 then (Fintype.card F : ℂ) ^ k else 0 from by
      simp_rw [fun x : Fin k → F ↦ show e ((0 : F) * q x - dotProd m x) = e (dotProd x (-m)) from by
        rw [zero_mul, zero_sub, FiniteFieldRestriction.dotProd_comm,
          FiniteFieldRestriction.dotProd_neg_right],
        FiniteFieldRestriction.sum_addChar_dotProd_eq_ite he (-m), neg_eq_zero],
    Finset.sum_congr rfl hs, ← Finset.mul_sum, mul_add]
  congr 1
  · by_cases hm : m = 0
    · subst hm; simp only [ite_true]
      rw [← zpow_natCast (Fintype.card F : ℂ) k, ← zpow_add₀ hqC]; congr 1; omega
    · simp [hm]
  · ring

private lemma sum_erase_zero_quadraticChar_pow_mul_addChar_div {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (e : AddChar F ℂ) {c : F} (hc : c ≠ 0) (k : ℕ) (a : F) :
    ∑ s ∈ Finset.univ.erase (0 : F), (quadraticChar F s : ℂ) ^ k * e (a / (c * s)) =
      (quadraticChar F c : ℂ) ^ k *
        ∑ u ∈ Finset.univ.erase (0 : F), (quadraticChar F u : ℂ) ^ k * e (u * a) := by
  rw [show ∑ s ∈ Finset.univ.erase (0 : F), (quadraticChar F s : ℂ) ^ k * e (a / (c * s)) =
      ∑ u ∈ Finset.univ.erase (0 : F), (quadraticChar F ((c * u)⁻¹) : ℂ) ^ k * e (u * a) from
    Finset.sum_bij (fun s _ ↦ (c * s)⁻¹) (fun _ hs ↦ Finset.mem_erase.mpr
      ⟨inv_ne_zero (mul_ne_zero hc (Finset.mem_erase.mp hs).1), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ hc (inv_injective h))
      (fun _ hu ↦ ⟨_, Finset.mem_erase.mpr ⟨inv_ne_zero (mul_ne_zero hc
        (Finset.mem_erase.mp hu).1), Finset.mem_univ _⟩,
        by field_simp [hc, (Finset.mem_erase.mp hu).1]⟩)
      (fun s hs ↦ by rw [show (c * (c * s)⁻¹)⁻¹ = s by field_simp [hc, (Finset.mem_erase.mp hs).1],
        div_eq_mul_inv, mul_comm a _]), Finset.mul_sum]
  exact Finset.sum_congr rfl fun u hu ↦ by
    have hcu : c * u ≠ 0 := mul_ne_zero hc (Finset.mem_erase.mp hu).1
    have hinv : quadraticChar F (c * u)⁻¹ = quadraticChar F (c * u) := by
      have hm : quadraticChar F (c * u) * quadraticChar F (c * u)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hcu, map_one]
      rcases quadraticChar_dichotomy hcu with h1 | h1 <;>
        [rw [h1, one_mul] at hm; rw [h1, neg_one_mul] at hm] <;> linarith
    rw [hinv, map_mul, Int.cast_mul, mul_pow, mul_assoc]

private lemma sum_erase_zero_quadraticChar_mul_addChar {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) (a : F) :
    ∑ u ∈ Finset.univ.erase (0 : F), (quadraticChar F u : ℂ) * e (a * u) =
      (quadraticChar F a : ℂ) * quadGaussSum e 1 := by
  by_cases ha : a = 0
  · subst ha; have hz : ∑ u : F, (quadraticChar F u : ℂ) = 0 := by
      exact_mod_cast quadraticChar_sum_zero hF
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), quadraticChar_zero, Int.cast_zero,
      zero_add] at hz
    simp_rw [zero_mul, AddChar.map_zero_eq_one, mul_one, hz, quadraticChar_zero, Int.cast_zero,
      zero_mul]
  · rw [show ∑ u ∈ Finset.univ.erase (0 : F), (quadraticChar F u : ℂ) * e (a * u) =
        ∑ u : F, (quadraticChar F u : ℂ) * e (a * u) from by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]; simp,
      ← FiniteFieldRestriction.quadGaussSum_eq_quadraticChar_mul hF he ha,
      FiniteFieldRestriction.quadGaussSum_eq_gaussSum hF he ha, gaussSum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [MulChar.ringHomComp_apply, eq_intCast, AddChar.mulShift_apply, mul_comm]

private lemma normFourier_setIndicator_mul_star_sum {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {n : ℕ} (e : AddChar F ℂ) (E : Finset (Fin n → F)) (m : Fin n → F) :
    ((‖normFourier e (setIndicator E) m‖ ^ 2 : ℝ) : ℂ) =
      ((Fintype.card F : ℂ) ^ (-(n : ℤ)) * (Fintype.card F : ℂ) ^ (-(n : ℤ))) *
        ∑ x ∈ E, ∑ y ∈ E, e (dotProd m (x - y)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, normFourier_def,
    star_mul', show star ((Fintype.card F : ℂ) ^ (-(n : ℤ))) = (Fintype.card F : ℂ) ^ (-(n : ℤ))
      from by rw [Complex.star_def, map_zpow₀, Complex.conj_natCast],
    star_sum, sum_dotProd_mul_setIndicator,
    show ∑ y : Fin n → F, star (e (-(dotProd m y)) * setIndicator E y) = ∑ y ∈ E, e (dotProd m y)
      from by simp_rw [fun y ↦ show star (e (-(dotProd m y)) * setIndicator E y) =
        if y ∈ E then e (dotProd m y) else 0 from by
          by_cases hyE : y ∈ E <;>
            simp [hyE, setIndicator_apply, FiniteFieldRestriction.star_addChar_eq_neg],
        Finset.sum_ite_mem, Finset.univ_inter], mul_mul_mul_comm]
  congr 1; rw [Finset.sum_mul, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [FiniteFieldRestriction.dotProd_sub_right, sub_eq_add_neg, add_comm, e.map_add_eq_mul]

private lemma normFourier_setIndicator_zero_norm_sq {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {d : ℕ} (e : AddChar F ℂ) (A : Finset (Fin d → F)) :
    ((‖normFourier e (setIndicator A) 0‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card F : ℂ) ^ (-(2 * (d : ℤ))) * (A.card : ℂ) ^ 2 := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [normFourier_setIndicator_at_zero, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    ← Complex.star_def, star_mul',
    show star ((Fintype.card F : ℂ) ^ (-(d : ℤ))) = (Fintype.card F : ℂ) ^ (-(d : ℤ)) by
      rw [Complex.star_def, map_zpow₀, Complex.conj_natCast],
    show star (A.card : ℂ) = (A.card : ℂ) by rw [Complex.star_def, Complex.conj_natCast],
    mul_mul_mul_comm, ← zpow_add₀ hq, ← sq]; congr 3; omega

private lemma master_split_zpow_eval {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {d : ℕ} (e : AddChar F ℂ) (A : Finset (Fin d → F)) (w : (Fin d → F) → ℂ)
    (a m : ℕ) (c : ℂ) (g : (Fin d → F) → ℂ)
    (h : ∀ x, w x = (if x = 0 then (Fintype.card F : ℂ) ^ (-(1 : ℤ)) else 0) +
      (Fintype.card F : ℂ) ^ (-((m : ℕ) : ℤ)) * c * g x) :
    ((Fintype.card F : ℂ) ^ (a : ℤ) / 2) *
        ∑ x : Fin d → F, w x * ((‖normFourier e (setIndicator A) x‖ ^ 2 : ℝ) : ℂ) =
      ((Fintype.card F : ℂ) ^ ((a : ℤ) - 1 - 2 * (d : ℤ)) * (A.card : ℂ) ^ 2 / 2) +
        ((Fintype.card F : ℂ) ^ ((a : ℤ) - (m : ℤ)) * c / 2) *
          ∑ x : Fin d → F, g x * ((‖normFourier e (setIndicator A) x‖ ^ 2 : ℝ) : ℂ) := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [h, add_mul, Finset.sum_add_distrib,
    fun x ↦ show (if x = 0 then (Fintype.card F : ℂ) ^ (-(1 : ℤ)) else 0) *
        ((‖normFourier e (setIndicator A) x‖ ^ 2 : ℝ) : ℂ) =
      if x = 0 then (Fintype.card F : ℂ) ^ (-(1 : ℤ)) *
        ((‖normFourier e (setIndicator A) 0‖ ^ 2 : ℝ) : ℂ) else 0 from by
      split_ifs with hx <;> simp [hx],
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, normFourier_setIndicator_zero_norm_sq e A,
    mul_assoc, ← Finset.mul_sum, mul_add]
  congr 1
  · rw [← mul_assoc, ← mul_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, ← zpow_add₀ hq,
      ← zpow_add₀ hq, show (a : ℤ) + -(1 : ℤ) + -(2 * (d : ℤ)) = (a : ℤ) - 1 - 2 * (d : ℤ) by
      omega]; ring
  · rw [← mul_assoc, ← mul_assoc, div_mul_eq_mul_div, ← zpow_add₀ hq,
      show (a : ℤ) + -((m : ℕ) : ℤ) = (a : ℤ) - (m : ℤ) by omega]; ring

/-! ### 1. Cone, Zero-Radius Sphere, and Cylinder Lift -/

section ConeNorm
variable {F : Type*} [CommRing F]

/-- The algebraic cone form $\|x\|_{C_n} = x_1^2 + \cdots + x_{n-1}^2 - x_n^2$ on $F^n$. -/
def coneNorm {n : ℕ} (x : Fin n → F) : F :=
  ∑ i : Fin n, if (i : ℕ) + 1 < n then x i ^ 2 else -(x i ^ 2)
/-- Definitional expansion of `FiniteFieldDistance.coneNorm`. -/
theorem coneNorm_def {n : ℕ} (x : Fin n → F) :
    coneNorm x = ∑ i : Fin n, if (i : ℕ) + 1 < n then x i ^ 2 else -(x i ^ 2) := rfl
/-- Splitting formula `coneNorm (Fin.snoc u s) = sqNorm u - s ^ 2` on `Fin (d + 1) → F`. -/
@[simp, grind =] theorem coneNorm_snoc {d : ℕ} (u : Fin d → F) (s : F) :
    coneNorm (Fin.snoc u s) = sqNorm u - s ^ 2 := by
  rw [coneNorm_def, Fin.sum_univ_castSucc, sqNorm_eq_sum_sq, sub_eq_add_neg]; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.snoc_castSucc]
  · simp [Fin.snoc_last]
/-- The cone form vanishes at the origin. -/
@[simp, grind =] theorem coneNorm_zero {n : ℕ} : coneNorm (0 : Fin n → F) = 0 := by
  simp [coneNorm_def]
/-- The cone form is invariant under negation. -/
@[simp, grind =] theorem coneNorm_neg {n : ℕ} (x : Fin n → F) : coneNorm (-x) = coneNorm x := by
  simp [coneNorm_def]
/-- Quadratic homogeneity `coneNorm (c • x) = c ^ 2 * coneNorm x`. -/
@[simp, grind =] theorem coneNorm_smul {n : ℕ} (c : F) (x : Fin n → F) :
    coneNorm (c • x) = c ^ 2 * coneNorm x := by
  simp only [coneNorm_def, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

end ConeNorm

/-- The isotropic cone $C_n = \{x \in F^n : \|x\|_{C_n} = 0\}$ inside $F^n$. -/
def coneSet (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] (n : ℕ) :
    Finset (Fin n → F) := Finset.univ.filter fun x ↦ coneNorm x = 0
/-- Definitional expansion of `FiniteFieldDistance.coneSet`. -/
theorem coneSet_def (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] (n : ℕ) :
    coneSet F n = Finset.univ.filter fun x ↦ coneNorm x = 0 := rfl
/-- The zero-radius sphere $S_0 = \{x \in F^d : \|x\| = 0\}$ inside $F^d$. -/
def zeroSphere (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] (d : ℕ) :
    Finset (Fin d → F) := Finset.univ.filter fun x ↦ sqNorm x = 0
/-- Definitional expansion of `FiniteFieldDistance.zeroSphere`. -/
theorem zeroSphere_def (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] (d : ℕ) :
    zeroSphere F d = Finset.univ.filter fun x ↦ sqNorm x = 0 := rfl

section ConeAndSphereMem
variable {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]

/-- Membership characterization for `FiniteFieldDistance.coneSet`. -/
@[simp, grind =] theorem mem_coneSet_iff {n : ℕ} {x : Fin n → F} :
    x ∈ coneSet F n ↔ coneNorm x = 0 := by simp [coneSet_def]
/-- Membership characterization for `Fin.snoc u s` in `coneSet F (d + 1)`. -/
theorem mem_coneSet_snoc_iff {d : ℕ} {u : Fin d → F} {s : F} :
    Fin.snoc u s ∈ coneSet F (d + 1) ↔ sqNorm u = s ^ 2 := by
  rw [mem_coneSet_iff, coneNorm_snoc, sub_eq_zero]
/-- Membership characterization for `FiniteFieldDistance.zeroSphere`. -/
@[simp, grind =] theorem mem_zeroSphere_iff {d : ℕ} {x : Fin d → F} :
    x ∈ zeroSphere F d ↔ sqNorm x = 0 := by simp [zeroSphere_def]
/-- The origin belongs to the zero-radius sphere `zeroSphere F d`. -/
theorem zero_mem_zeroSphere {d : ℕ} : (0 : Fin d → F) ∈ zeroSphere F d := by simp

end ConeAndSphereMem

section LiftCylinder
variable {F : Type*}

/-- The cylinder lift $E = A \times F \subseteq F^{d + 1}$ of a subset $A \subseteq F^d$. -/
def liftCylinder [Fintype F] [DecidableEq F] {d : ℕ} (A : Finset (Fin d → F)) :
    Finset (Fin (d + 1) → F) :=
  (A ×ˢ (Finset.univ : Finset F)).image fun p ↦ Fin.snoc p.1 p.2
/-- Definitional expansion of `FiniteFieldDistance.liftCylinder`. -/
theorem liftCylinder_def [Fintype F] [DecidableEq F] {d : ℕ} (A : Finset (Fin d → F)) :
    liftCylinder A = (A ×ˢ (Finset.univ : Finset F)).image fun p ↦ Fin.snoc p.1 p.2 := rfl
/-- Membership characterization for `FiniteFieldDistance.liftCylinder`. -/
@[simp, grind =] theorem mem_liftCylinder_iff [Fintype F] [DecidableEq F] {d : ℕ}
    {A : Finset (Fin d → F)} {x : Fin (d + 1) → F} : x ∈ liftCylinder A ↔ Fin.init x ∈ A := by
  simp only [liftCylinder_def, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
    Prod.exists]
  exact ⟨fun ⟨_, _, hu, h⟩ ↦ h ▸ (by simpa using hu),
    fun hx ↦ ⟨Fin.init x, x (Fin.last d), hx, Fin.snoc_init_self x⟩⟩
/-- Cardinality of the cylinder lift `liftCylinder A`. -/
@[simp] theorem card_liftCylinder [Fintype F] [DecidableEq F] {d : ℕ} (A : Finset (Fin d → F)) :
    (liftCylinder A).card = A.card * Fintype.card F := by
  rw [liftCylinder_def, Finset.card_image_of_injective, Finset.card_product, Finset.card_univ]
  intro p q hpq; simpa using congrArg (FiniteFieldRestriction.coordSplitEquiv F d).symm hpq

/-- Normalized Fourier transform of the cylinder lift indicator:
$\widehat{1_{A \times F}}(\mathrm{snoc}\,m\,t) = \widehat{1_A}(m)$ if $t = 0$, and $0$ otherwise. -/
theorem normFourier_setIndicator_liftCylinder [CommRing F] [Fintype F] [DecidableEq F] {d : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) (A : Finset (Fin d → F)) (m : Fin d → F) (t : F) :
    normFourier e (setIndicator (liftCylinder A)) (Fin.snoc m t) =
      if t = 0 then normFourier e (setIndicator A) m else 0 := by
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [normFourier_def,
    ← Fintype.sum_equiv (FiniteFieldRestriction.coordSplitEquiv F d) _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp_rw [fun (u : Fin d → F) (y : F) ↦ show
      e (-(dotProd (Fin.snoc m t) (FiniteFieldRestriction.coordSplitEquiv F d (u, y)))) *
          setIndicator (liftCylinder A) (FiniteFieldRestriction.coordSplitEquiv F d (u, y)) =
        (e (-(dotProd m u)) * setIndicator A u) * e (y * (-t)) from by
    rw [show (Fin.snoc m t : Fin (d + 1) → F) = FiniteFieldRestriction.coordSplitEquiv F d (m, t)
        from rfl, FiniteFieldRestriction.dotProd_coordSplitEquiv,
      FiniteFieldRestriction.coordSplitEquiv_apply, FiniteFieldRestriction.dotProdExt_mk,
      setIndicator_apply, setIndicator_apply]
    simp only [mem_liftCylinder_iff, Fin.init_snoc]
    rw [show -(dotProd m u + t * y) = -(dotProd m u) + y * (-t) by ring, e.map_add_eq_mul]; ring,
    ← Finset.mul_sum, ← Finset.sum_mul, show ∑ y : F, e (y * (-t)) =
      if t = 0 then (Fintype.card F : ℂ) else 0 from by
      simpa [AddChar.mulShift_apply, neg_eq_zero] using AddChar.sum_mulShift (-t) he]
  by_cases ht : t = 0
  · subst ht; simp only [ite_true]
    rw [normFourier_def, mul_comm _ (Fintype.card F : ℂ), ← mul_assoc, zpow_neg_succ_mul hqC]
  · simp [ht]

end LiftCylinder

/-! ### 2. Cone and Zero-Sphere Fourier Transforms -/

section ConeAndSphereFourier
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Explicit normalized Fourier transform of the isotropic cone `coneSet F n` for `1 ≤ n` over a
finite field of odd characteristic. -/
theorem normFourier_setIndicator_coneSet (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {n : ℕ} (hn : 1 ≤ n) (m : Fin n → F) :
    normFourier e (setIndicator (coneSet F n)) m =
      (if m = 0 then (Fintype.card F : ℂ) ^ (-(1 : ℤ)) else 0) +
        (Fintype.card F : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) *
          (quadraticChar F (-1) : ℂ) * quadGaussSum e 1 ^ n *
            ∑ s ∈ Finset.univ.erase (0 : F),
              (quadraticChar F s : ℂ) ^ n * e (coneNorm m / (-(4 : F) * s)) := by
  cases n with
  | zero => omega
  | succ d =>
    have h4 : (4 : F) ≠ 0 := four_ne_zero hF
    let m₀ : Fin d → F := Fin.init m; let m₁ : F := m (Fin.last d)
    have hm_snoc : Fin.snoc m₀ m₁ = m := Fin.snoc_init_self m
    rw [coneSet_def, normFourier_setIndicator_filter_zero he coneNorm m
      ((quadraticChar F (-1) : ℂ) * quadGaussSum e 1 ^ (d + 1))
      (fun s ↦ (quadraticChar F s : ℂ) ^ (d + 1) * e (coneNorm m / (-(4 : F) * s)))
      (fun s hs ↦ by
        have hs0' : s ≠ 0 := (Finset.mem_erase.mp hs).1
        rw [← Fintype.sum_equiv (FiniteFieldRestriction.coordSplitEquiv F d) _ _ (fun _ ↦ rfl),
          Fintype.sum_prod_type]
        simp_rw [fun (u : Fin d → F) (y : F) ↦ show
            e (s * coneNorm (FiniteFieldRestriction.coordSplitEquiv F d (u, y)) -
                dotProd m (FiniteFieldRestriction.coordSplitEquiv F d (u, y))) =
              e (s * sqNorm u - dotProd m₀ u) * e ((-s) * y ^ 2 + (-m₁) * y) from by
          rw [FiniteFieldRestriction.coordSplitEquiv_apply, coneNorm_snoc, ← hm_snoc,
            ← FiniteFieldRestriction.coordSplitEquiv_apply (F := F) (m := d) (m₀, m₁),
            ← FiniteFieldRestriction.coordSplitEquiv_apply (F := F) (m := d) (u, y),
            FiniteFieldRestriction.dotProd_coordSplitEquiv, FiniteFieldRestriction.dotProdExt_mk,
            show s * (sqNorm u - y ^ 2) - (dotProd m₀ u + m₁ * y) =
              (s * sqNorm u - dotProd m₀ u) + ((-s) * y ^ 2 + (-m₁) * y) by ring,
            e.map_add_eq_mul], ← Finset.mul_sum]
        rw [← Finset.sum_mul, sum_addChar_mul_sqNorm_sub_dotProd hF he hs0' m₀,
          sum_addChar_mul_sq_add_mul hF he (neg_ne_zero.mpr hs0') (-m₁),
          show quadraticChar F (-s) = quadraticChar F (-1) * quadraticChar F s by
            rw [neg_eq_neg_one_mul, map_mul], Int.cast_mul, mul_mul_mul_comm,
          show e (-(sqNorm m₀ / (4 * s))) * e (-((-m₁) ^ 2 / (4 * -s))) =
              e (coneNorm m / (-(4 : F) * s)) from by
            rw [← e.map_add_eq_mul, ← hm_snoc, coneNorm_snoc]; congr 1
            field_simp [h4, hs0']; ring,
          show (quadraticChar F s : ℂ) ^ d * quadGaussSum e 1 ^ d * ((quadraticChar F (-1) : ℂ) *
              (quadraticChar F s : ℂ) * quadGaussSum e 1) = (quadraticChar F (-1) : ℂ) *
            (quadGaussSum e 1 ^ d * quadGaussSum e 1) * ((quadraticChar F s : ℂ) ^ d *
              (quadraticChar F s : ℂ)) by ring, ← pow_succ, ← pow_succ]; ring)]; ring

/-- Explicit normalized Fourier transform of the zero-radius sphere `zeroSphere F d` over a finite
field of odd characteristic. -/
theorem normFourier_setIndicator_zeroSphere (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {d : ℕ} (m : Fin d → F) :
    normFourier e (setIndicator (zeroSphere F d)) m =
      (if m = 0 then (Fintype.card F : ℂ) ^ (-(1 : ℤ)) else 0) +
        (Fintype.card F : ℂ) ^ (-((d + 1 : ℕ) : ℤ)) *
          (quadraticChar F (-1) : ℂ) ^ d * quadGaussSum e 1 ^ d *
            ∑ s ∈ Finset.univ.erase (0 : F),
              (quadraticChar F s : ℂ) ^ d * e (sqNorm m / (4 * s)) := by
  have h4 : (4 : F) ≠ 0 := four_ne_zero hF
  rw [zeroSphere_def, normFourier_setIndicator_filter_zero he sqNorm m
      ((quadraticChar F (-1) : ℂ) ^ d * quadGaussSum e 1 ^ d)
      (fun s ↦ (quadraticChar F (-s) : ℂ) ^ d * e (sqNorm m / (4 * (-s)))) (fun s hs ↦ by
        have hs0' : s ≠ 0 := (Finset.mem_erase.mp hs).1
        rw [sum_addChar_mul_sqNorm_sub_dotProd hF he hs0' m,
          show (quadraticChar F s : ℂ) ^ d =
            (quadraticChar F (-1) : ℂ) ^ d * (quadraticChar F (-s) : ℂ) ^ d by
              rw [← mul_pow, ← Int.cast_mul, ← map_mul, neg_mul_neg, one_mul],
          show -(sqNorm m / (4 * s)) = sqNorm m / (4 * (-s)) by field_simp [h4, hs0']]; ring),
    show ∑ s ∈ Finset.univ.erase (0 : F),
        (quadraticChar F (-s) : ℂ) ^ d * e (sqNorm m / (4 * (-s))) =
      ∑ u ∈ Finset.univ.erase (0 : F), (quadraticChar F u : ℂ) ^ d * e (sqNorm m / (4 * u)) from
      Finset.sum_bij (fun s _ ↦ -s) (fun _ hs ↦ Finset.mem_erase.mpr ⟨neg_ne_zero.mpr
        (Finset.mem_erase.mp hs).1, Finset.mem_univ _⟩) (fun _ _ _ _ ↦ neg_inj.mp)
        (fun _ hu ↦ ⟨_, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hu).1,
          Finset.mem_univ _⟩, neg_neg _⟩) (fun _ _ ↦ rfl)]; ring

end ConeAndSphereFourier

/-! ### 3. Spectral Weights `Ω⁺`, `Ω⁻`, `Ω⁰` -/

section OmegaWeights

section OmegaDefs
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

/-- Spectral weight $\Omega^+(A) = \sum_{\|m\| \in (F^*)^2} |\widehat{1_A}(m)|^2$. -/
noncomputable def omegaPos (e : AddChar F ℂ) (A : Finset (Fin d → F)) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin d → F ↦ quadraticChar F (sqNorm m) = 1),
    ‖normFourier e (setIndicator A) m‖ ^ 2
/-- Definitional expansion of `FiniteFieldDistance.omegaPos`. -/
theorem omegaPos_def (e : AddChar F ℂ) (A : Finset (Fin d → F)) : omegaPos e A =
    ∑ m ∈ Finset.univ.filter (fun m : Fin d → F ↦ quadraticChar F (sqNorm m) = 1),
      ‖normFourier e (setIndicator A) m‖ ^ 2 := rfl
/-- Nonnegativity of `omegaPos e A`. -/
theorem omegaPos_nonneg (e : AddChar F ℂ) (A : Finset (Fin d → F)) : 0 ≤ omegaPos e A :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Spectral weight $\Omega^-(A) = \sum_{\eta(\|m\|) = -1} |\widehat{1_A}(m)|^2$. -/
noncomputable def omegaNeg (e : AddChar F ℂ) (A : Finset (Fin d → F)) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin d → F ↦ quadraticChar F (sqNorm m) = -1),
    ‖normFourier e (setIndicator A) m‖ ^ 2
/-- Definitional expansion of `FiniteFieldDistance.omegaNeg`. -/
theorem omegaNeg_def (e : AddChar F ℂ) (A : Finset (Fin d → F)) : omegaNeg e A =
    ∑ m ∈ Finset.univ.filter (fun m : Fin d → F ↦ quadraticChar F (sqNorm m) = -1),
      ‖normFourier e (setIndicator A) m‖ ^ 2 := rfl
/-- Nonnegativity of `omegaNeg e A`. -/
theorem omegaNeg_nonneg (e : AddChar F ℂ) (A : Finset (Fin d → F)) : 0 ≤ omegaNeg e A :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end OmegaDefs

section OmegaZeroDef
variable {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {d : ℕ}

/-- Spectral weight $\Omega^0(A) = \sum_{\|m\| = 0} |\widehat{1_A}(m)|^2$. -/
noncomputable def omegaZero (e : AddChar F ℂ) (A : Finset (Fin d → F)) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin d → F ↦ sqNorm m = 0),
    ‖normFourier e (setIndicator A) m‖ ^ 2
/-- Definitional expansion of `FiniteFieldDistance.omegaZero`. -/
theorem omegaZero_def (e : AddChar F ℂ) (A : Finset (Fin d → F)) : omegaZero e A =
    ∑ m ∈ Finset.univ.filter (fun m : Fin d → F ↦ sqNorm m = 0),
      ‖normFourier e (setIndicator A) m‖ ^ 2 := rfl
/-- Nonnegativity of `omegaZero e A`. -/
theorem omegaZero_nonneg (e : AddChar F ℂ) (A : Finset (Fin d → F)) : 0 ≤ omegaZero e A :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Lower bound $\Omega^0(A) \ge |\widehat{1_A}(0)|^2 = |F|^{-2d} |A|^2$. -/
theorem sq_card_mul_le_omegaZero (e : AddChar F ℂ) (A : Finset (Fin d → F)) :
    (Fintype.card F : ℝ) ^ (-(2 * (d : ℝ))) * (A.card : ℝ) ^ 2 ≤ omegaZero e A := by
  have hC := normFourier_setIndicator_zero_norm_sq e A
  rw [show ((Fintype.card F : ℂ) ^ (-(2 * (d : ℤ))) * (A.card : ℂ) ^ 2) =
      (((Fintype.card F : ℝ) ^ (-(2 * (d : ℝ))) * (A.card : ℝ) ^ 2 : ℝ) : ℂ) by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
      show -(2 * (d : ℝ)) = ((-(2 * (d : ℤ)) : ℤ) : ℝ) by simp, Real.rpow_intCast,
      Complex.ofReal_zpow, Complex.ofReal_natCast]] at hC
  rw [show ((Fintype.card F : ℝ) ^ (-(2 * (d : ℝ))) * (A.card : ℝ) ^ 2) =
      ‖normFourier e (setIndicator A) 0‖ ^ 2 by exact_mod_cast hC.symm, omegaZero_def]
  exact Finset.single_le_sum (f := fun m : Fin d → F ↦ ‖normFourier e (setIndicator A) m‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (by simp)

/-- Expression for $\Omega^0(A)$ in terms of the Fourier transform of `zeroSphere F d`:
$\Omega^0(A) = |F|^{-d} \sum_{x, y \in A} \widehat{1_{S_0}}(x - y)$. -/
theorem omegaZero_eq_sum_zeroSphere_fourier (e : AddChar F ℂ) (A : Finset (Fin d → F)) :
    (omegaZero e A : ℂ) =
      (Fintype.card F : ℂ) ^ (-(d : ℤ)) *
        ∑ x ∈ A, ∑ y ∈ A, normFourier e (setIndicator (zeroSphere F d)) (x - y) := by
  rw [omegaZero_def, Complex.ofReal_sum]; simp_rw [normFourier_setIndicator_mul_star_sum e A]
  rw [← zeroSphere_def, ← Finset.mul_sum, mul_assoc, Finset.sum_comm,
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [normFourier_def, sum_dotProd_mul_setIndicator]
  congr 1; exact Finset.sum_bij (fun m _ ↦ -m) (fun _ hm ↦ by simpa [mem_zeroSphere_iff] using hm)
    (fun _ _ _ _ ↦ neg_inj.mp) (fun _ hm ↦ ⟨_, by simpa [mem_zeroSphere_iff] using hm,
      neg_neg _⟩) (fun _ _ ↦ by rw [FiniteFieldRestriction.dotProd_neg_right, neg_neg,
        FiniteFieldRestriction.dotProd_comm])

end OmegaZeroDef

section OmegaIdentities
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

/-- Characterization of `omegaZero` using `quadraticChar F (sqNorm m) = 0`. -/
theorem omegaZero_eq_sum_filter_quadraticChar (e : AddChar F ℂ) (A : Finset (Fin d → F)) :
    omegaZero e A =
      ∑ m ∈ Finset.univ.filter (fun m : Fin d → F ↦ quadraticChar F (sqNorm m) = 0),
        ‖normFourier e (setIndicator A) m‖ ^ 2 := by
  rw [omegaZero_def]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m; simp [quadraticChar_eq_zero_iff.symm]

/-- Plancherel partition identity $\Omega^+(A) + \Omega^-(A) + \Omega^0(A) = |F|^{-d} |A|$. -/
theorem omegaPos_add_omegaNeg_add_omegaZero {e : AddChar F ℂ} (he : e.IsPrimitive)
    (A : Finset (Fin d → F)) :
    omegaPos e A + omegaNeg e A + omegaZero e A =
      (Fintype.card F : ℝ) ^ (-(d : ℝ)) * (A.card : ℝ) := by
  rw [omegaPos_def, omegaNeg_def, omegaZero_eq_sum_filter_quadraticChar,
    ← plancherel_normFourier_setIndicator he A]
  simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm0 : sqNorm m = 0
  · simp [quadraticChar_eq_zero_iff.mpr hm0]
  · rcases quadraticChar_dichotomy hm0 with hχ | hχ <;> simp [hχ]

/-- Plancherel upper bound $\Omega^+(A) \le |F|^{-d} |A| - \Omega^0(A)$. -/
theorem omegaPos_le_plancherel_sub_omegaZero {e : AddChar F ℂ} (he : e.IsPrimitive)
    (A : Finset (Fin d → F)) : omegaPos e A ≤
    (Fintype.card F : ℝ) ^ (-(d : ℝ)) * (A.card : ℝ) - omegaZero e A := by
  linarith [omegaPos_add_omegaNeg_add_omegaZero he A, omegaNeg_nonneg e A]
/-- Plancherel upper bound $\Omega^-(A) \le |F|^{-d} |A| - \Omega^0(A)$. -/
theorem omegaNeg_le_plancherel_sub_omegaZero {e : AddChar F ℂ} (he : e.IsPrimitive)
    (A : Finset (Fin d → F)) : omegaNeg e A ≤
    (Fintype.card F : ℝ) ^ (-(d : ℝ)) * (A.card : ℝ) - omegaZero e A := by
  linarith [omegaPos_add_omegaNeg_add_omegaZero he A, omegaPos_nonneg e A]
/-- Plancherel upper bound $\Omega^0(A) \le |F|^{-d} |A| - \Omega^+(A)$. -/
theorem omegaZero_le_plancherel_sub_omegaPos {e : AddChar F ℂ} (he : e.IsPrimitive)
    (A : Finset (Fin d → F)) : omegaZero e A ≤
    (Fintype.card F : ℝ) ^ (-(d : ℝ)) * (A.card : ℝ) - omegaPos e A := by
  linarith [omegaPos_add_omegaNeg_add_omegaZero he A, omegaNeg_nonneg e A]
/-- Plancherel upper bound $\Omega^0(A) \le |F|^{-d} |A| - \Omega^-(A)$. -/
theorem omegaZero_le_plancherel_sub_omegaNeg {e : AddChar F ℂ} (he : e.IsPrimitive)
    (A : Finset (Fin d → F)) : omegaZero e A ≤
    (Fintype.card F : ℝ) ^ (-(d : ℝ)) * (A.card : ℝ) - omegaNeg e A := by
  linarith [omegaPos_add_omegaNeg_add_omegaZero he A, omegaPos_nonneg e A]

/-- Explicit odd-dimensional formula for $\Omega^0(A)$ over a finite field of odd characteristic:
$\Omega^0(A) = |F|^{-d-1}|A| + |F|^{-2d-1} \eta(-1) G_1^{d+1} \sum_{x, y \in A} \eta(\|x - y\|)$.
-/
theorem omegaZero_eq_odd (hF : ringChar F ≠ 2) (hd : Odd d) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    (omegaZero e A : ℂ) =
      (Fintype.card F : ℂ) ^ (-((d + 1 : ℕ) : ℤ)) * (A.card : ℂ) +
        (Fintype.card F : ℂ) ^ (-((2 * d + 1 : ℕ) : ℤ)) *
          (quadraticChar F (-1) : ℂ) * quadGaussSum e 1 ^ (d + 1) *
            ∑ x ∈ A, ∑ y ∈ A, (quadraticChar F (sqDist x y) : ℂ) := by
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h4 : (4 : F) ≠ 0 := four_ne_zero hF
  have hodd : ∀ a : ℤ, a ^ 2 = 1 → (a : ℂ) ^ d = (a : ℂ) := fun a ha ↦ by
    rcases hd with ⟨k, rfl⟩; rw [pow_add, pow_mul, pow_one, ← Int.cast_pow, ← Int.cast_pow, ha,
      one_pow, Int.cast_one, one_mul]
  have hneg1 : (quadraticChar F (-1) : ℂ) ^ d = (quadraticChar F (-1) : ℂ) :=
    hodd _ (quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero))
  have hrow : ∀ x ∈ A, ∑ y ∈ A, normFourier e (setIndicator (zeroSphere F d)) (x - y) =
      (Fintype.card F : ℂ) ^ (-(1 : ℤ)) + (Fintype.card F : ℂ) ^ (-((d + 1 : ℕ) : ℤ)) *
        (quadraticChar F (-1) : ℂ) * quadGaussSum e 1 ^ (d + 1) *
        ∑ y ∈ A, (quadraticChar F (sqDist x y) : ℂ) := fun x hx ↦ by
    rw [Finset.sum_congr rfl fun y _ ↦ show normFourier e (setIndicator (zeroSphere F d)) (x - y) =
          (if y = x then (Fintype.card F : ℂ) ^ (-(1 : ℤ)) else 0) +
            (Fintype.card F : ℂ) ^ (-((d + 1 : ℕ) : ℤ)) * (quadraticChar F (-1) : ℂ) *
              quadGaussSum e 1 ^ (d + 1) * (quadraticChar F (sqDist x y) : ℂ) from by
      rw [normFourier_setIndicator_zeroSphere hF he (x - y), hneg1, ← sqDist_def,
        sum_erase_zero_quadraticChar_pow_mul_addChar_div e h4 d (sqDist x y),
        quadraticChar_four_eq_one hF, Int.cast_one, one_pow, one_mul]
      simp only [sub_eq_zero, eq_comm]
      rw [Finset.sum_congr rfl (fun u hu ↦ by rw [hodd _ (quadraticChar_sq_one
        (Finset.mem_erase.mp hu).1), mul_comm u (sqDist x y)]),
        sum_erase_zero_quadraticChar_mul_addChar hF he (sqDist x y), pow_succ]; ring,
      Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hx h,
      ← Finset.mul_sum]
  rw [omegaZero_eq_sum_zeroSphere_fourier, Finset.sum_congr rfl hrow, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_comm (A.card : ℂ), ← Finset.mul_sum, mul_add]
  congr 1 <;> [rw [← mul_assoc, ← zpow_add₀ hqC];
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hqC]] <;> [congr 2; congr 4] <;> omega

/-- Odd-dimensional upper bound
$\Omega^0(A) \le \min\{|F|^{-d}|A|,\; |F|^{-d-1}|A| + |F|^{-(3d+1)/2}|A|^2\}$. -/
theorem omegaZero_le_min_odd (hF : ringChar F ≠ 2) (hd : Odd d) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    omegaZero e A ≤
      min ((Fintype.card F : ℝ) ^ (-(d : ℝ)) * (A.card : ℝ))
        ((Fintype.card F : ℝ) ^ (-((d + 1 : ℝ))) * (A.card : ℝ) +
          (Fintype.card F : ℝ) ^ (-((3 * (d : ℝ) + 1) / 2)) * (A.card : ℝ) ^ 2) := by
  refine le_min ((omegaZero_le_plancherel_sub_omegaPos he A).trans
    (by linarith [omegaPos_nonneg e A])) ?_
  let q : ℝ := (Fintype.card F : ℝ); have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hC := congrArg Complex.re (omegaZero_eq_odd hF hd he A)
  let T : ℂ := (Fintype.card F : ℂ) ^ (-((2 * d + 1 : ℕ) : ℤ)) * (quadraticChar F (-1) : ℂ) *
    quadGaussSum e 1 ^ (d + 1) * ∑ x ∈ A, ∑ y ∈ A, (quadraticChar F (sqDist x y) : ℂ)
  rw [Complex.ofReal_re, Complex.add_re,
    show ((Fintype.card F : ℂ) ^ (-((d + 1 : ℕ) : ℤ)) * (A.card : ℂ)).re =
        q ^ (-((d + 1 : ℝ))) * (A.card : ℝ) from by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_zpow, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, Complex.ofReal_re, ← Real.rpow_intCast]; congr 2; push_cast; ring]
    at hC
  have hnorm_T : ‖T‖ ≤ q ^ (-((3 * (d : ℝ) + 1) / 2)) * (A.card : ℝ) ^ 2 := by
    have hsum : ‖∑ x ∈ A, ∑ y ∈ A, (quadraticChar F (sqDist x y) : ℂ)‖ ≤ (A.card : ℝ) ^ 2 :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
          change ‖(quadraticChar F (sqDist x y) : ℂ)‖ ≤ (1 : ℝ); by_cases h0 : sqDist x y = 0
          · simp [quadraticChar_eq_zero_iff.mpr h0]
          · rcases quadraticChar_dichotomy h0 with h1 | h1 <;> simp [h1]).trans (by simp [sq])
    dsimp only [T]; rw [norm_mul, norm_mul, norm_mul, norm_zpow, Complex.norm_natCast,
      ← Real.rpow_intCast, show ‖(quadraticChar F (-1) : ℂ)‖ = 1 by
        rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := F))) with h1 | h1 <;>
          simp [h1], mul_one, norm_pow,
      FiniteFieldRestriction.norm_quadGaussSum_eq_sqrt_card hF he one_ne_zero, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos, Int.cast_neg,
      Int.cast_natCast, show (-((2 * d + 1 : ℕ) : ℝ) + 1 / 2 * ((d + 1 : ℕ) : ℝ)) =
        -((3 * (d : ℝ) + 1) / 2) by push_cast; ring]
    exact mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hq_pos.le _)
  linarith [Complex.re_le_norm T]

end OmegaIdentities

end OmegaWeights

/-! ### 4. Master Identities for `SQ(A) + ZR(A) / 2` and `ZR(A) / 2` -/

section MasterIdentities
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Cone Fourier formula for $\mathcal{SQ}(A) + \mathcal{ZR}(A)/2$:
$\mathcal{SQ}(A) + \mathcal{ZR}(A)/2 =
\frac{|F|^{2(d+1)}}{2|F|} \sum_{\widetilde{m} \in F^{d+1}}
\widehat{1_{C_{d+1}}}(\widetilde{m})\,|\widehat{1_{A \times F}}(\widetilde{m})|^2$. -/
theorem sqDistCount_add_half_zeroDistCount_eq_cone (hF : ringChar F ≠ 2) {d : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    (sqDistCount A : ℂ) + (zeroDistCount A : ℂ) / 2 =
      ((Fintype.card F : ℂ) ^ (2 * (d + 1)) / (2 * (Fintype.card F : ℂ))) *
        ∑ m : Fin (d + 1) → F,
          normFourier e (setIndicator (coneSet F (d + 1))) m *
            ((‖normFourier e (setIndicator (liftCylinder A)) m‖ ^ 2 : ℝ) : ℂ) := by
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let Scone := (liftCylinder A ×ˢ liftCylinder A).filter fun q ↦ q.1 - q.2 ∈ coneSet F (d + 1)
  let Smid := ((A ×ˢ A) ×ˢ (Finset.univ ×ˢ (Finset.univ : Finset F))).filter
    fun t ↦ sqDist t.1.1 t.1.2 = (t.2.1 - t.2.2) ^ 2
  have hbij : Scone.card = Smid.card := (Finset.card_bij
    (fun t _ ↦ (Fin.snoc t.1.1 t.2.1, Fin.snoc t.1.2 t.2.2))
    (fun _ ht ↦ by
      simp only [Smid, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_liftCylinder_iff.mpr
        (by rw [Fin.init_snoc]; exact ht.1.1), mem_liftCylinder_iff.mpr
        (by rw [Fin.init_snoc]; exact ht.1.2)⟩,
        by rw [snoc_sub_snoc, mem_coneSet_snoc_iff, ← sqDist_def]; exact ht.2⟩)
    (fun _ _ _ _ h ↦ by
      have h1 := congrArg (FiniteFieldRestriction.coordSplitEquiv F d).symm (congrArg Prod.fst h)
      have h2 := congrArg (FiniteFieldRestriction.coordSplitEquiv F d).symm (congrArg Prod.snd h)
      simp only [FiniteFieldRestriction.coordSplitEquiv_symm_apply, Fin.init_snoc, Fin.snoc_last,
        Prod.mk.injEq] at h1 h2; exact Prod.ext (Prod.ext h1.1 h2.1) (Prod.ext h1.2 h2.2))
    (fun q hq ↦ by
      simp only [Scone, Finset.mem_filter, Finset.mem_product, mem_liftCylinder_iff] at hq
      exact ⟨((Fin.init q.1, Fin.init q.2), (q.1 (Fin.last d), q.2 (Fin.last d))),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hq.1.1, hq.1.2⟩,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
          by dsimp only; rw [sqDist_def, ← mem_coneSet_snoc_iff, ← snoc_sub_snoc,
            Fin.snoc_init_self, Fin.snoc_init_self]; exact hq.2⟩,
        Prod.ext (Fin.snoc_init_self q.1) (Fin.snoc_init_self q.2)⟩)).symm
  have hmid : Smid.card =
      Fintype.card F * ∑ r : F, ((A ×ˢ A).filter fun p ↦ sqDist p.1 p.2 = r ^ 2).card := by
    rw [show Smid.card = ∑ p ∈ A ×ˢ A, ∑ s : F, ∑ s' : F,
        if sqDist p.1 p.2 = (s - s') ^ 2 then 1 else 0 by
      simp only [Smid, Finset.card_filter, Finset.sum_product]]
    simp_rw [fun (p : (Fin d → F) × (Fin d → F)) (s : F) ↦ Fintype.sum_equiv (Equiv.subLeft s)
        (fun s' ↦ if sqDist p.1 p.2 = (s - s') ^ 2 then 1 else 0)
        (fun r ↦ if sqDist p.1 p.2 = r ^ 2 then 1 else 0) (fun r ↦ by simp [Equiv.subLeft_apply]),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Finset.card_filter]
    congr 1; exact Finset.sum_comm
  have hnatC : (Scone.card : ℂ) = (Fintype.card F : ℂ) *
      (2 * (sqDistCount A : ℂ) + (zeroDistCount A : ℂ)) := by
    exact_mod_cast hbij.trans
      (hmid.trans (by rw [two_mul_sqDistCount_add_zeroDistCount_eq_sum_card_sqDist_eq_sq hF A]))
  have hC := pair_sub_mem_count_eq_fourier he (coneSet F (d + 1)) (liftCylinder A)
  rw [hnatC] at hC; rw [show (sqDistCount A : ℂ) + (zeroDistCount A : ℂ) / 2 =
    ((Fintype.card F : ℂ) * (2 * (sqDistCount A : ℂ) + (zeroDistCount A : ℂ))) /
      (2 * (Fintype.card F : ℂ)) by field_simp [hqC], hC]; ring

/-- Fourier character sum identity for $\mathcal{SQ}(A) + \mathcal{ZR}(A)/2$:
$\mathcal{SQ}(A) + \mathcal{ZR}(A)/2 = \frac{|A|^2}{2} +
\frac{|F|^{d - 1} \eta^d(-1) G_1^{d + 1}}{2}
\sum_{m \in F^d} \bigl(\sum_{s \ne 0} \eta^{d + 1}(s)\,e(s \|m\|)\bigr) |\widehat{1_A}(m)|^2$. -/
theorem sqDistCount_add_half_zeroDistCount_eq_sum (hF : ringChar F ≠ 2) {d : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    (sqDistCount A : ℂ) + (zeroDistCount A : ℂ) / 2 =
      (A.card : ℂ) ^ 2 / 2 +
        ((Fintype.card F : ℂ) ^ ((d : ℤ) - 1) * (quadraticChar F (-1) : ℂ) ^ d *
            quadGaussSum e 1 ^ (d + 1) / 2) *
          ∑ m : Fin d → F,
            (∑ s ∈ Finset.univ.erase (0 : F),
              (quadraticChar F s : ℂ) ^ (d + 1) * e (s * sqNorm m)) *
              ((‖normFourier e (setIndicator A) m‖ ^ 2 : ℝ) : ℂ) := by
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hneg4 : (-(4 : F)) ≠ 0 := neg_ne_zero.mpr (four_ne_zero hF)
  rw [sqDistCount_add_half_zeroDistCount_eq_cone hF he A,
    ← Fintype.sum_equiv (FiniteFieldRestriction.coordSplitEquiv F d) _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp_rw [fun m : Fin d → F ↦ show ∑ t : F, normFourier e (setIndicator (coneSet F (d + 1)))
        (FiniteFieldRestriction.coordSplitEquiv F d (m, t)) *
        ((‖normFourier e (setIndicator (liftCylinder A))
            (FiniteFieldRestriction.coordSplitEquiv F d (m, t))‖ ^ 2 : ℝ) : ℂ) =
      normFourier e (setIndicator (coneSet F (d + 1))) (Fin.snoc m 0) *
        ((‖normFourier e (setIndicator A) m‖ ^ 2 : ℝ) : ℂ) from by
    simp_rw [FiniteFieldRestriction.coordSplitEquiv_apply, fun t : F ↦ show
        normFourier e (setIndicator (coneSet F (d + 1))) (Fin.snoc m t) *
            ((‖normFourier e (setIndicator (liftCylinder A)) (Fin.snoc m t)‖ ^ 2 : ℝ) : ℂ) =
          if t = 0 then normFourier e (setIndicator (coneSet F (d + 1))) (Fin.snoc m 0) *
            ((‖normFourier e (setIndicator A) m‖ ^ 2 : ℝ) : ℂ) else 0 from by
      rw [normFourier_setIndicator_liftCylinder he A m t]; split_ifs with ht <;> simp [ht]]; simp]
  rw [show (Fintype.card F : ℂ) ^ (2 * (d + 1)) / (2 * (Fintype.card F : ℂ)) =
      (Fintype.card F : ℂ) ^ ((2 * d + 1 : ℕ) : ℤ) / 2 from by
    rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega, pow_succ]; field_simp [hqC]; rw [zpow_natCast],
    master_split_zpow_eval e A _ (2 * d + 1) (d + 2)
      ((quadraticChar F (-1) : ℂ) ^ d * quadGaussSum e 1 ^ (d + 1))
      (fun m ↦ ∑ s ∈ Finset.univ.erase (0 : F),
        (quadraticChar F s : ℂ) ^ (d + 1) * e (s * sqNorm m)) (fun m ↦ by
      rw [normFourier_setIndicator_coneSet hF he (Nat.succ_pos d) (Fin.snoc m 0), coneNorm_snoc,
        zero_pow (by norm_num), sub_zero,
        sum_erase_zero_quadraticChar_pow_mul_addChar_div e hneg4 (d + 1) (sqNorm m)]
      simp only [snoc_eq_zero_iff, and_true]
      rw [show quadraticChar F (-(4 : F)) = quadraticChar F (-1) by
          rw [neg_eq_neg_one_mul, map_mul, quadraticChar_four_eq_one hF, mul_one],
        show (d + 1 + 1 : ℕ) = d + 2 by rfl, show (Fintype.card F : ℂ) ^ (-((d + 2 : ℕ) : ℤ)) *
          (quadraticChar F (-1) : ℂ) * quadGaussSum e 1 ^ (d + 1) *
          ((quadraticChar F (-1) : ℂ) ^ (d + 1) * ∑ u ∈ Finset.univ.erase (0 : F),
            (quadraticChar F u : ℂ) ^ (d + 1) * e (u * sqNorm m)) =
        (Fintype.card F : ℂ) ^ (-((d + 2 : ℕ) : ℤ)) * (((quadraticChar F (-1) : ℂ) ^ d *
          ((quadraticChar F (-1) : ℂ)) ^ 2) * quadGaussSum e 1 ^ (d + 1)) *
          ∑ u ∈ Finset.univ.erase (0 : F), (quadraticChar F u : ℂ) ^ (d + 1) * e (u * sqNorm m)
          by ring,
        show ((quadraticChar F (-1) : ℂ)) ^ 2 = 1 from by
          exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero (α := F))), mul_one]),
    show ((2 * d + 1 : ℕ) : ℤ) - 1 - 2 * (d : ℤ) = 0 by omega,
    show ((2 * d + 1 : ℕ) : ℤ) - ((d + 2 : ℕ) : ℤ) = (d : ℤ) - 1 by omega, zpow_zero, one_mul]
  congr 1; ring

/-- Fourier character sum identity for $\mathcal{ZR}(A)/2$:
$\mathcal{ZR}(A)/2 = \frac{|A|^2}{2|F|} +
\frac{|F|^{d - 1} \eta^d(-1) G_1^d}{2}
\sum_{m \in F^d} \bigl(\sum_{s \ne 0} \eta^d(s)\,e(s \|m\|)\bigr) |\widehat{1_A}(m)|^2$. -/
theorem half_zeroDistCount_eq_sum (hF : ringChar F ≠ 2) {d : ℕ} {e : AddChar F ℂ}
    (he : e.IsPrimitive) (A : Finset (Fin d → F)) :
    (zeroDistCount A : ℂ) / 2 =
      (A.card : ℂ) ^ 2 / (2 * (Fintype.card F : ℂ)) +
        ((Fintype.card F : ℂ) ^ ((d : ℤ) - 1) * (quadraticChar F (-1) : ℂ) ^ d *
            quadGaussSum e 1 ^ d / 2) *
          ∑ m : Fin d → F,
            (∑ s ∈ Finset.univ.erase (0 : F),
              (quadraticChar F s : ℂ) ^ d * e (s * sqNorm m)) *
              ((‖normFourier e (setIndicator A) m‖ ^ 2 : ℝ) : ℂ) := by
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h4 : (4 : F) ≠ 0 := four_ne_zero hF
  have hfilt : ((A ×ˢ A).filter fun p ↦ sqDist p.1 p.2 = 0) =
      ((A ×ˢ A).filter fun p ↦ p.1 - p.2 ∈ zeroSphere F d) := by
    congr 1; ext p; simp only [sqDist_def, mem_zeroSphere_iff]
  rw [show (zeroDistCount A : ℂ) / 2 = ((Fintype.card F : ℂ) ^ ((2 * d : ℕ) : ℤ) / 2) *
      ∑ m : Fin d → F, normFourier e (setIndicator (zeroSphere F d)) m *
        ((‖normFourier e (setIndicator A) m‖ ^ 2 : ℝ) : ℂ) from by
      rw [zeroDistCount_eq_card_filter_sqDist_eq_zero, hfilt,
        pair_sub_mem_count_eq_fourier he (zeroSphere F d) A, zpow_natCast]; ring,
    master_split_zpow_eval e A _ (2 * d) (d + 1)
      ((quadraticChar F (-1) : ℂ) ^ d * quadGaussSum e 1 ^ d)
      (fun m ↦ ∑ s ∈ Finset.univ.erase (0 : F), (quadraticChar F s : ℂ) ^ d * e (s * sqNorm m))
      (fun m ↦ by
        rw [normFourier_setIndicator_zeroSphere hF he m,
          sum_erase_zero_quadraticChar_pow_mul_addChar_div e h4 d (sqNorm m),
          quadraticChar_four_eq_one hF, Int.cast_one, one_pow, one_mul]; ring),
    show ((2 * d : ℕ) : ℤ) - 1 - 2 * (d : ℤ) = -(1 : ℤ) by omega,
    show ((2 * d : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ) = (d : ℤ) - 1 by omega, zpow_neg_one]
  congr 1 <;> [field_simp [hqC]; ring]

end MasterIdentities

/-! ### 5. Active Concrete Witnesses over `ZMod 3` and `ZMod 5` -/

section Witnesses

local instance instFactPrimeFiveWitness : Fact (Nat.Prime 5) := ⟨by decide⟩
private lemma zmod3_ringChar_ne_two : ringChar (ZMod 3) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; norm_num
private lemma zmod5_ringChar_ne_two : ringChar (ZMod 5) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; norm_num

/-- Active witness for `normFourier_setIndicator_coneSet` in dimension `n = 2` over `ZMod 3` at
the off-cone frequency `m = ![1, 0]`: $\widehat{1_{C_2}}(1, 0) = -1/9$. -/
theorem normFourier_setIndicator_coneSet_witness_zmod3 :
    normFourier (ZMod.stdAddChar (N := 3)) (setIndicator (coneSet (ZMod 3) 2))
        (![(1 : ZMod 3), 0]) = -(1 / 9 : ℂ) := by
  have hm_ne : (![(1 : ZMod 3), 0] : Fin 2 → ZMod 3) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hc : coneNorm (![(1 : ZMod 3), 0]) = 1 := by rw [coneNorm_def, Fin.sum_univ_two]; decide
  have hsum0 : ZMod.stdAddChar (N := 3) 1 + ZMod.stdAddChar (N := 3) 2 = -1 := by
    have h := AddChar.sum_mulShift (1 : ZMod 3) (ZMod.isPrimitive_stdAddChar 3)
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at h; simp at h; linear_combination h
  rw [normFourier_setIndicator_coneSet zmod3_ringChar_ne_two (ZMod.isPrimitive_stdAddChar 3)
      (n := 2) (by norm_num) (![(1 : ZMod 3), 0]),
    ite_eq_right_iff.mpr fun h ↦ absurd h hm_ne, zero_add, ZMod.card, Nat.cast_ofNat,
    show ∑ s ∈ Finset.univ.erase (0 : ZMod 3), (quadraticChar (ZMod 3) s : ℂ) ^ 2 *
        ZMod.stdAddChar (N := 3) (coneNorm (![(1 : ZMod 3), 0]) / (-(4 : ZMod 3) * s)) = -1
      from by
      rw [hc, show (Finset.univ.erase (0 : ZMod 3)) = {1, 2} by decide, Finset.sum_pair (by decide),
        show (quadraticChar (ZMod 3) 1 : ℂ) ^ 2 = 1 by simp,
        show (quadraticChar (ZMod 3) 2 : ℂ) ^ 2 = 1 from by
          exact_mod_cast quadraticChar_sq_one (by decide : (2 : ZMod 3) ≠ 0),
        show (1 : ZMod 3) / (-(4 : ZMod 3) * 1) = 2 from
          (div_eq_iff (by decide : -(4 : ZMod 3) * 1 ≠ 0)).mpr (by decide),
        show (1 : ZMod 3) / (-(4 : ZMod 3) * 2) = 1 from
          (div_eq_iff (by decide : -(4 : ZMod 3) * 2 ≠ 0)).mpr (by decide),
        one_mul, one_mul, add_comm, hsum0],
    mul_assoc ((3 : ℂ) ^ (-((2 + 1 : ℕ) : ℤ))),
    show quadGaussSum (ZMod.stdAddChar (N := 3)) 1 ^ 2 = (quadraticChar (ZMod 3) (-1) : ℂ) * 3
      from by simpa [ZMod.card] using (FiniteFieldRestriction.quadGaussSum_sq
        zmod3_ringChar_ne_two (ZMod.isPrimitive_stdAddChar 3) (a := (1 : ZMod 3)) one_ne_zero),
    show (quadraticChar (ZMod 3) (-1) : ℂ) * ((quadraticChar (ZMod 3) (-1) : ℂ) * 3) =
      ((quadraticChar (ZMod 3) (-1) : ℂ)) ^ 2 * 3 by ring,
    show (quadraticChar (ZMod 3) (-1) : ℂ) ^ 2 = 1 from by
      exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero (α := ZMod 3)))]; norm_num

/-- Active witness for `omegaPos_add_omegaNeg_add_omegaZero` in `Fin 2 → ZMod 3` on the line
`A = {![0, 0], ![1, 0], ![2, 0]}`: `omegaPos = 2/9`, `omegaNeg = 0`, `omegaZero = 1/9`, summing
to `1/3 = 3⁻² * 3`. -/
theorem omegaPos_add_omegaNeg_add_omegaZero_witness_zmod3 :
    let e := ZMod.stdAddChar (N := 3)
    let A : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0], ![2, 0]}
    omegaPos e A = 2 / 9 ∧ omegaNeg e A = 0 ∧ omegaZero e A = 1 / 9 ∧
      omegaPos e A + omegaNeg e A + omegaZero e A = (3 : ℝ) ^ (-(2 : ℝ)) * (A.card : ℝ) := by
  intro e A
  have hnorm : ∀ m : Fin 2 → ZMod 3,
      ‖normFourier e (setIndicator A) m‖ ^ 2 = if m 0 = 0 then 1 / 9 else 0 := fun m ↦ by
    have hinj : Function.Injective (fun t : ZMod 3 ↦ ![t, (0 : ZMod 3)]) := fun _ _ h ↦ by
      simpa using congrFun h 0
    rw [normFourier_def, ZMod.card, Nat.cast_ofNat, sum_dotProd_mul_setIndicator,
      show A = Finset.univ.image (fun t : ZMod 3 ↦ ![t, 0]) by decide,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h), show ∑ t : ZMod 3, e (-(dotProd m ![t, 0])) =
        if m 0 = 0 then (3 : ℂ) else 0 from by
      simp_rw [fun t : ZMod 3 ↦ show e (-(dotProd m ![t, 0])) = e (t * (-m 0)) from by
        rw [FiniteFieldRestriction.dotProd_def, Fin.sum_univ_two]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm, mul_neg]]
      simpa [AddChar.mulShift_apply, neg_eq_zero, ZMod.card] using
        AddChar.sum_mulShift (-m 0) (ZMod.isPrimitive_stdAddChar 3)]
    split_ifs <;> norm_num
  have hneg : omegaNeg e A = 0 := by
    rw [omegaNeg_def, Finset.sum_eq_zero]; intro m hm; have hmχ := (Finset.mem_filter.mp hm).2
    rw [hnorm]; split_ifs with hm0
    · exfalso; rw [show m = ![0, m 1] from by ext i; fin_cases i <;> simp [hm0],
        sqNorm_eq_sum_sq, Fin.sum_univ_two] at hmχ
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, map_pow] at hmχ
      by_cases hm1 : m 1 = 0
      · simp [hm1] at hmχ
      · rw [quadraticChar_sq_one hm1] at hmχ; norm_num at hmχ
    · rfl
  have hzero : omegaZero e A = 1 / 9 := by
    have hfilt : Finset.univ.filter (fun m : Fin 2 → ZMod 3 ↦ sqNorm m = 0) = {0} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        sqNorm_eq_sum_sq, Fin.sum_univ_two]
      refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
      have h0 : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
      have hm := h0 (m 0) (m 1) h; ext i; fin_cases i <;> simp [hm]
    rw [omegaZero_def, hfilt, Finset.sum_singleton, hnorm]; simp
  have htot := omegaPos_add_omegaNeg_add_omegaZero (ZMod.isPrimitive_stdAddChar 3) A
  rw [ZMod.card, Nat.cast_ofNat] at htot
  exact ⟨by rw [show A.card = 3 by decide] at htot; norm_num at htot; linarith, hneg, hzero, htot⟩

/-- Active witness for `sqDistCount_add_half_zeroDistCount_eq_sum` on `Fin 2 → ZMod 5` with
the isotropic line `A = {![0, 0], ![1, 2]}`, where `sqDistCount A = 0`, `zeroDistCount A = 4`,
and both sides equal `2`. -/
theorem sqDistCount_add_half_zeroDistCount_eq_sum_witness_zmod5 :
    let e := ZMod.stdAddChar (N := 5)
    let A : Finset (Fin 2 → ZMod 5) := {![0, 0], ![1, 2]}
    (sqDistCount A : ℂ) + (zeroDistCount A : ℂ) / 2 = 2 ∧
      (A.card : ℂ) ^ 2 / 2 +
        ((5 : ℂ) ^ ((2 : ℤ) - 1) * (quadraticChar (ZMod 5) (-1) : ℂ) ^ 2 *
            quadGaussSum e 1 ^ (2 + 1) / 2) *
          ∑ m : Fin 2 → ZMod 5,
            (∑ s ∈ Finset.univ.erase (0 : ZMod 5),
              (quadraticChar (ZMod 5) s : ℂ) ^ (2 + 1) * e (s * sqNorm m)) *
              ((‖normFourier e (setIndicator A) m‖ ^ 2 : ℝ) : ℂ) =
        2 := by
  intro e A
  have hlhs : (sqDistCount A : ℂ) + (zeroDistCount A : ℂ) / 2 = 2 := by
    rw [isSquareDistSet_witness_zmod5.2.1, isSquareDistSet_witness_zmod5.2.2]; norm_num
  have hrhs := sqDistCount_add_half_zeroDistCount_eq_sum zmod5_ringChar_ne_two
    (ZMod.isPrimitive_stdAddChar 5) A
  rw [ZMod.card, Nat.cast_ofNat] at hrhs; exact ⟨hlhs, hrhs.symm.trans hlhs⟩

end Witnesses

end Papers.arxiv_2111_14076.FiniteFieldDistance

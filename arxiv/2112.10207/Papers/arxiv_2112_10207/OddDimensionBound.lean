module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyung Kyu Jun, "On the non primality of
   certain symmetric ideals", arXiv:2112.10207, https://arxiv.org/abs/2112.10207. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Papers.arxiv_2112_10207.OddTranslation

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring
import Papers.arxiv_2112_10207.LinearAlgebra

/-!
# Upper Dimension Bound for Local Difference Ideals

This module establishes the `k`-linear descent `phiBarQuot` from
`MvPolynomial (Fin n) k ⧸ localDiffIdeal k n m` into
`MvPolynomial (Fin (n + 1)) k ⧸ finTruncIdeal k (n + 1) (m + 1)` and proves the Toeplitz-based
upper dimension bound
$$\dim_k \bigl(k[X_0, \dots, X_{n - 1}] / \mathrm{localDiffIdeal}\bigr)
  \le (m + 1)^{n + 1} - m^{n + 1}$$
(`finrank_localDiffQuot_le`) over any characteristic-zero field `k`.

## Main declarations

* `Papers.«arxiv-2112.10207».localDiffIdeal_le_ker_phiBarAlg`: inclusion
  `localDiffIdeal k n m ≤ RingHom.ker (phiBarAlg k n m)`.
* `Papers.«arxiv-2112.10207».phiBarQuot`: induced `k`-linear quotient map
  `(MvPolynomial (Fin n) k ⧸ localDiffIdeal k n m) →ₗ[k]
  (MvPolynomial (Fin (n + 1)) k ⧸ finTruncIdeal k (n + 1) (m + 1))`.
* `Papers.«arxiv-2112.10207».finrank_localDiffQuot_le`: upper bound
  `Module.finrank k (MvPolynomial (Fin n) k ⧸ localDiffIdeal k n m) ≤`
  `(m + 1) ^ (n + 1) - m ^ (n + 1)`.

## Source correspondence

* `main.tex` (`arXiv:2112.10207v1`), Section 1.1
  (`\label{theorem:NS}`, odd direction via Nagpal–Snowden [NS21]): `phiBarQuot`,
  `finrank_localDiffQuot_le`.
-/

public section

namespace Papers.arxiv_2112_10207

/-! ### Quotient Descent of `phiBarAlg` -/

/-- The local difference ideal `localDiffIdeal k n m` is contained in the kernel of
`phiBarAlg k n m`. -/
theorem localDiffIdeal_le_ker_phiBarAlg (k : Type*) [CommRing k] (n m : ℕ) :
    localDiffIdeal k n m ≤ RingHom.ker (phiBarAlg k n m).toRingHom := by
  intro c hc
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hpow : ∀ a : Fin (n + 1),
      (Ideal.Quotient.mk (finTruncIdeal k (n + 1) (m + 1)) (MvPolynomial.X a)) ^ (m + 1) = 0 := by
    intro a; rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact pow_X_mem_finTruncIdeal k (n + 1) (m + 1) a
  refine localDiffIdeal_induction (k := k) (n := n) (m := m)
    (P := fun x ↦ phiBarAlg k n m x = 0) ?_ ?_ (map_zero _) ?_ ?_ hc
  · intro j
    simp only [phiBarAlg_apply, map_pow, phiBarRaw_X, map_sub]
    exact sub_pow_two_mul_add_one_eq_zero (hpow j.succ) (hpow 0)
  · intro i j
    simp only [phiBarAlg_apply, map_pow, map_sub, phiBarRaw_X]
    rw [show Ideal.Quotient.mk (finTruncIdeal k (n + 1) (m + 1)) (MvPolynomial.X i.succ) -
          Ideal.Quotient.mk (finTruncIdeal k (n + 1) (m + 1)) (MvPolynomial.X 0) -
        (Ideal.Quotient.mk (finTruncIdeal k (n + 1) (m + 1)) (MvPolynomial.X j.succ) -
          Ideal.Quotient.mk (finTruncIdeal k (n + 1) (m + 1)) (MvPolynomial.X 0)) =
        Ideal.Quotient.mk (finTruncIdeal k (n + 1) (m + 1)) (MvPolynomial.X i.succ) -
          Ideal.Quotient.mk (finTruncIdeal k (n + 1) (m + 1)) (MvPolynomial.X j.succ) by ring]
    exact sub_pow_two_mul_add_one_eq_zero (hpow i.succ) (hpow j.succ)
  · intro x y hx hy; rw [map_add, hx, hy, add_zero]
  · intro a x hx; rw [map_mul, hx, mul_zero]

/-- The induced `k`-linear map from `MvPolynomial (Fin n) k ⧸ localDiffIdeal k n m` into
`MvPolynomial (Fin (n + 1)) k ⧸ finTruncIdeal k (n + 1) (m + 1)`. -/
noncomputable def phiBarQuot (k : Type*) [CommRing k] (n m : ℕ) :
    (MvPolynomial (Fin n) k ⧸ localDiffIdeal k n m) →ₗ[k]
      (MvPolynomial (Fin (n + 1)) k ⧸ finTruncIdeal k (n + 1) (m + 1)) :=
  Submodule.liftQ ((localDiffIdeal k n m).restrictScalars k) (phiBarAlg k n m).toLinearMap
    fun _ hf ↦ localDiffIdeal_le_ker_phiBarAlg k n m hf

/-- Evaluation of `phiBarQuot` on a quotient residue class. -/
@[simp, grind =]
theorem phiBarQuot_apply (k : Type*) [CommRing k] (n m : ℕ) (c : MvPolynomial (Fin n) k) :
    phiBarQuot k n m (Ideal.Quotient.mk (localDiffIdeal k n m) c) = phiBarAlg k n m c := by
  rfl

/-! ### Upper Dimension Bound via Toeplitz Reduction and Standard Exponents -/

private theorem two_elem_toeplitz_reduction {k R : Type*} [Field k] [CharZero k]
    [CommRing R] [Algebra k R] {m k_idx : ℕ} (hk1 : 1 ≤ k_idx) (hkm : k_idx ≤ m)
    {x y : R} (hx : x ^ (2 * m + 1) = 0) (hxy : (x - y) ^ (2 * m + 1) = 0) :
    x ^ (m + k_idx) * y ^ (2 * (m - k_idx) + 1) ∈
      Submodule.span k { z : R | ∃ b < m + k_idx, ∃ c : ℕ, x ^ b * y ^ c = z } := by
  set L : ℕ := m - k_idx + 1
  let y' : R := -y
  let S_low : Submodule k R :=
    Submodule.span k { z : R | ∃ b < m + k_idx, ∃ c : ℕ, x ^ b * y ^ c = z }
  have hy'_mem : ∀ b c : ℕ, b < m + k_idx → x ^ b * y' ^ c ∈ S_low := by
    intro b c hb
    have hpow : x ^ b * y' ^ c = ((-1 : k) ^ c) • (x ^ b * y ^ c) := by
      rw [Algebra.smul_def, map_pow, map_neg, map_one]; dsimp only [y']
      rw [neg_eq_neg_one_mul, mul_pow]; ring
    rw [hpow]; exact Submodule.smul_mem S_low _ (Submodule.subset_span ⟨b, hb, c, rfl⟩)
  let v : Fin L → R := fun j ↦ x ^ (2 * m - j.val) * y' ^ (L + j.val)
  let T : Matrix (Fin L) (Fin L) k := binomialToeplitzMatrix k (2 * m + 1) (m + k_idx) L
  have hrow : ∀ i : Fin L, ∑ j : Fin L, T i j • v j ∈ S_low := by
    intro i
    have hzero : x ^ (L - 1 - i.val) * y' ^ i.val * (x + y') ^ (2 * m + 1) = 0 := by
      rw [show x + y' = x - y from (sub_eq_add_neg x y).symm, hxy, mul_zero]
    rw [add_pow, Finset.mul_sum] at hzero
    let term : ℕ → R := fun r ↦
      ((2 * m + 1).choose r : k) • (x ^ (L - 1 - i.val + r) * y' ^ (i.val + (2 * m + 1 - r)))
    have hzero' : ∑ r ∈ Finset.range (2 * m + 2), term r = 0 := by
      rw [← hzero]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [term]; rw [Algebra.smul_def, map_natCast]; ring
    let r₀ : ℕ := 2 * k_idx + i.val
    let R_rem : ℕ := 2 * m + 2 - (r₀ + L)
    rw [show 2 * m + 2 = r₀ + L + R_rem by omega, Finset.sum_range_add,
      Finset.sum_range_add] at hzero'
    have hhigh : ∑ u ∈ Finset.range R_rem, term (r₀ + L + u) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      dsimp only [term]
      have hx0 : x ^ (L - 1 - i.val + (r₀ + L + u)) = 0 := by
        rw [show L - 1 - i.val + (r₀ + L + u) =
              (L - 1 - i.val + (r₀ + L + u) - (2 * m + 1)) + (2 * m + 1) by omega,
          pow_add, hx, mul_zero]
      simp [hx0]
    rw [hhigh, add_zero] at hzero'
    have hlow : ∑ r ∈ Finset.range r₀, term r ∈ S_low := by
      refine Submodule.sum_mem S_low fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      exact Submodule.smul_mem S_low _ (hy'_mem _ _ (by omega))
    have hmid : ∑ t ∈ Finset.range L, term (r₀ + t) = ∑ j : Fin L, T i j • v j := by
      symm
      refine Finset.sum_bij (fun (j : Fin L) _ ↦ L - 1 - j.val) ?_ ?_ ?_ ?_
      · intro j _; rw [Finset.mem_range]; omega
      · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
      · intro t ht; rw [Finset.mem_range] at ht
        refine ⟨⟨L - 1 - t, by omega⟩, Finset.mem_univ _, ?_⟩
        change L - 1 - (L - 1 - t) = t; omega
      · intro j _
        have hj_le : j.val ≤ m + k_idx + i.val := by omega
        have h1 : r₀ + (L - 1 - j.val) = m + k_idx + i.val - j.val := by omega
        have h2 : L - 1 - i.val + (r₀ + (L - 1 - j.val)) = 2 * m - j.val := by omega
        have h3 : i.val + (2 * m + 1 - (r₀ + (L - 1 - j.val))) = L + j.val := by omega
        dsimp only [term, T, v]
        rw [binomialToeplitzMatrix_apply]
        split_ifs
        rw [← h1, h2, h3]
    rw [hmid] at hzero'
    rw [eq_neg_of_add_eq_zero_right hzero']
    exact Submodule.neg_mem S_low hlow
  have hT : IsUnit T := isUnit_binomialToeplitzMatrix k (by omega : m + k_idx ≤ 2 * m + 1) L
  have hinv : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  let j₀ : Fin L := ⟨L - 1, by omega⟩
  have hv_mem : v j₀ ∈ S_low := by
    have hv_eq : v j₀ = ∑ i : Fin L, T⁻¹ j₀ i • (∑ j : Fin L, T i j • v j) := by
      calc
        v j₀ = ∑ j : Fin L, (1 : Matrix (Fin L) (Fin L) k) j₀ j • v j := by simp [Matrix.one_apply]
        _ = ∑ j : Fin L, (∑ i : Fin L, T⁻¹ j₀ i * T i j) • v j := by
          simp_rw [← Matrix.mul_apply, hinv]
        _ = ∑ i : Fin L, T⁻¹ j₀ i • (∑ j : Fin L, T i j • v j) := by
          simp_rw [Finset.sum_smul, mul_smul, Finset.smul_sum]; exact Finset.sum_comm
    rw [hv_eq]
    exact Submodule.sum_mem S_low fun i _ ↦ Submodule.smul_mem S_low _ (hrow i)
  have hv_j₀ : v j₀ = -(x ^ (m + k_idx) * y ^ (2 * (m - k_idx) + 1)) := by
    dsimp only [v, y']
    rw [show 2 * m - j₀.val = m + k_idx by dsimp [j₀]; omega,
      show L + j₀.val = 2 * (m - k_idx) + 1 by dsimp [j₀]; omega,
      Odd.neg_pow ⟨m - k_idx, rfl⟩, mul_neg]
  rw [hv_j₀] at hv_mem
  simpa using Submodule.neg_mem S_low hv_mem

private theorem cons_injective_right {n : ℕ} (e₀ : ℕ) :
    Function.Injective (Finsupp.cons e₀ : (Fin n →₀ ℕ) → Fin (n + 1) →₀ ℕ) := by
  intro x y h
  simpa using congrArg Finsupp.tail h

private noncomputable def stdExps : (n m : ℕ) → Finset (Fin n →₀ ℕ)
  | 0, _ => {0}
  | n + 1, m =>
    (Finset.range (2 * m + 1)).biUnion fun e₀ ↦
      (stdExps n (if e₀ ≤ m then m else 2 * m - e₀)).map ⟨Finsupp.cons e₀, cons_injective_right e₀⟩

private theorem sum_range_pow_succ_sub (r m : ℕ) :
    (∑ j ∈ Finset.range m, ((j + 1) ^ (r + 1) - j ^ (r + 1))) = m ^ (r + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hle : m ^ (r + 1) ≤ (m + 1) ^ (r + 1) := Nat.pow_le_pow_left (Nat.le_succ m) (r + 1)
    omega

private theorem card_stdExps (n m : ℕ) :
    (stdExps n m).card = (m + 1) ^ (n + 1) - m ^ (n + 1) := by
  induction n generalizing m with
  | zero => simp [stdExps]
  | succ n ih =>
    dsimp only [stdExps]
    rw [Finset.card_biUnion]
    · simp_rw [Finset.card_map, ih]
      rw [show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add]
      have hfirst :
          (∑ x ∈ Finset.range (m + 1),
              (((if x ≤ m then m else 2 * m - x) + 1) ^ (n + 1) -
                (if x ≤ m then m else 2 * m - x) ^ (n + 1))) =
            (m + 1) * ((m + 1) ^ (n + 1) - m ^ (n + 1)) := by
        have hcongr : ∀ x ∈ Finset.range (m + 1),
            (((if x ≤ m then m else 2 * m - x) + 1) ^ (n + 1) -
              (if x ≤ m then m else 2 * m - x) ^ (n + 1)) =
            (m + 1) ^ (n + 1) - m ^ (n + 1) := fun x hx ↦ by
          rw [Finset.mem_range] at hx; simp [show x ≤ m by omega]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hsecond :
          (∑ x ∈ Finset.range m,
              (((if m + 1 + x ≤ m then m else 2 * m - (m + 1 + x)) + 1) ^ (n + 1) -
                (if m + 1 + x ≤ m then m else 2 * m - (m + 1 + x)) ^ (n + 1))) =
            m ^ (n + 1) := by
        rw [← Finset.sum_range_reflect
          (fun x ↦ (((if m + 1 + x ≤ m then m else 2 * m - (m + 1 + x)) + 1) ^ (n + 1) -
            (if m + 1 + x ≤ m then m else 2 * m - (m + 1 + x)) ^ (n + 1))) m]
        have hcongr : ∀ j ∈ Finset.range m,
            (((if m + 1 + (m - 1 - j) ≤ m then m else 2 * m - (m + 1 + (m - 1 - j))) + 1) ^
                (n + 1) -
              (if m + 1 + (m - 1 - j) ≤ m then m else 2 * m - (m + 1 + (m - 1 - j))) ^ (n + 1)) =
            (j + 1) ^ (n + 1) - j ^ (n + 1) := fun j hj ↦ by
          rw [Finset.mem_range] at hj
          simp [show ¬(m + 1 + (m - 1 - j) ≤ m) by omega,
            show 2 * m - (m + 1 + (m - 1 - j)) = j by omega]
        rw [Finset.sum_congr rfl hcongr, sum_range_pow_succ_sub]
      rw [hfirst, hsecond, Nat.mul_sub_left_distrib]
      have hle : m ^ (n + 1) ≤ (m + 1) ^ (n + 1) := Nat.pow_le_pow_left (Nat.le_succ m) (n + 1)
      have hle2 : (m + 1) * m ^ (n + 1) ≤ (m + 1) * (m + 1) ^ (n + 1) :=
        Nat.mul_le_mul_left (m + 1) hle
      have hp1 : (m + 1) ^ (n + 1 + 1) = (m + 1) * (m + 1) ^ (n + 1) := pow_succ' _ _
      have hp2 : (m + 1) * m ^ (n + 1) = m ^ (n + 1 + 1) + m ^ (n + 1) := by
        rw [pow_succ' m (n + 1)]; ring
      omega
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e hea heb
      obtain ⟨ta, _, rfl⟩ := Finset.mem_map.mp hea
      obtain ⟨tb, _, heq⟩ := Finset.mem_map.mp heb
      exact hab (by simpa using (congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f 0) heq).symm)

private theorem monomial_cons_eq {k : Type*} [CommSemiring k] {n : ℕ} (e₀ : ℕ) (t : Fin n →₀ ℕ) :
    (MvPolynomial.monomial (Finsupp.cons e₀ t) (1 : k)) =
      MvPolynomial.X 0 ^ e₀ * MvPolynomial.rename Fin.succ (MvPolynomial.monomial t 1) := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.rename_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]
  have hexp : Finsupp.cons e₀ t = Finsupp.single 0 e₀ + Finsupp.mapDomain Fin.succ t := by
    ext i; refine Fin.cases ?_ ?_ i
    · simp only [Finsupp.cons_zero, Finsupp.add_apply, Finsupp.single_eq_same]
      have hnot : (0 : Fin (n + 1)) ∉ Set.range (Fin.succ : Fin n → Fin (n + 1)) := by simp
      rw [Finsupp.mapDomain_of_notMem_range t 0 hnot, add_zero]
    · intro j
      simp only [Finsupp.cons_succ, Finsupp.add_apply]
      rw [Finsupp.single_eq_of_ne (Fin.succ_ne_zero j), zero_add]
      exact (Finsupp.mapDomain_apply_of_injective (Fin.succ_injective n) t j).symm
  rw [hexp]

private noncomputable def stdSpanMap (k : Type*) [CommRing k] (n m : ℕ) :
    (↥(stdExps n m) → k) →ₗ[k] (MvPolynomial (Fin n) k ⧸ localDiffIdeal k n m) where
  toFun c :=
    ∑ e : ↥(stdExps n m),
      c e • Ideal.Quotient.mk (localDiffIdeal k n m) (MvPolynomial.monomial e.1 1)
  map_add' c₁ c₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
    mul_smul]

private theorem mem_range_stdSpanMap_of_mem_stdExps {k : Type*} [CommRing k] {n m : ℕ}
    {e : Fin n →₀ ℕ} (he : e ∈ stdExps n m) :
    Ideal.Quotient.mk (localDiffIdeal k n m) (MvPolynomial.monomial e 1) ∈
      LinearMap.range (stdSpanMap k n m) := by
  classical
  refine ⟨Pi.single (M := fun _ ↦ k) ⟨e, he⟩ 1, ?_⟩
  change ∑ b : ↥(stdExps n m),
    (Pi.single (M := fun _ ↦ k) ⟨e, he⟩ (1 : k) b) •
      Ideal.Quotient.mk (localDiffIdeal k n m) (MvPolynomial.monomial b.1 1) = _
  rw [Finset.sum_eq_single ⟨e, he⟩]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem sub_pow_term_eq_smul {k : Type*} [CommRing k] {n : ℕ} (b s : ℕ) (j : Fin n)
    (q : MvPolynomial (Fin n) k) :
    (-1 : MvPolynomial (Fin (n + 1)) k) ^ (s + b) * MvPolynomial.X 0 ^ s *
        MvPolynomial.X j.succ ^ (b - s) * (b.choose s : MvPolynomial (Fin (n + 1)) k) *
        MvPolynomial.rename Fin.succ q =
      ((-1 : k) ^ (s + b) * (b.choose s : k)) •
        (MvPolynomial.X 0 ^ s * MvPolynomial.rename Fin.succ (MvPolynomial.X j ^ (b - s) * q)) := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have hC :
      MvPolynomial.C ((-1 : k) ^ (s + b) * (b.choose s : k)) =
        (-1 : MvPolynomial (Fin (n + 1)) k) ^ (s + b) *
          (b.choose s : MvPolynomial (Fin (n + 1)) k) := by
    simp [map_mul, map_pow]
  rw [hC]
  simp only [map_mul, map_pow, MvPolynomial.rename_X]
  ring

private theorem surjective_stdSpanMap (k : Type*) [Field k] [CharZero k] (n m : ℕ) :
    Function.Surjective (stdSpanMap k n m) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  induction n generalizing m with
  | zero =>
    rintro x -
    refine Submodule.Quotient.induction_on _ x fun f ↦ ?_
    change Ideal.Quotient.mk (localDiffIdeal k 0 m) f ∈ LinearMap.range (stdSpanMap k 0 m)
    rw [← MvPolynomial.support_sum_monomial_coeff f, map_sum]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    rw [show MvPolynomial.monomial e (f.coeff e) = f.coeff e • MvPolynomial.monomial 0 1 by
          rw [Subsingleton.elim e 0, MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
      ← Ideal.Quotient.mkₐ_eq_mk k, map_smul, Ideal.Quotient.mkₐ_eq_mk]
    exact Submodule.smul_mem _ _ (mem_range_stdSpanMap_of_mem_stdExps (by simp [stdExps]))
  | succ n ih =>
    let Q := MvPolynomial (Fin (n + 1)) k ⧸ localDiffIdeal k (n + 1) m
    let mkQ := Ideal.Quotient.mk (localDiffIdeal k (n + 1) m)
    let degSpan : ℕ → Submodule k Q := fun D ↦ Submodule.span k
      { z : Q | ∃ b < D, ∃ q : MvPolynomial (Fin n) k,
          mkQ (MvPolynomial.X 0 ^ b * MvPolynomial.rename Fin.succ q) = z }
    have hdeg_mul : ∀ D : ℕ, ∀ z ∈ degSpan D, ∀ r : MvPolynomial (Fin n) k,
        z * mkQ (MvPolynomial.rename Fin.succ r) ∈ degSpan D := by
      intro D z hz r
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨b, hb, q, rfl⟩ := hz
        change mkQ _ * mkQ _ ∈ degSpan D
        rw [← map_mul, mul_assoc, ← map_mul]
        exact Submodule.subset_span ⟨b, hb, q * r, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx
    have hsub_deg : ∀ D b : ℕ, b < D → ∀ j : Fin n, ∀ q : MvPolynomial (Fin n) k,
        mkQ ((MvPolynomial.X 0 - MvPolynomial.X j.succ) ^ b * MvPolynomial.rename Fin.succ q) ∈
          degSpan D := by
      intro D b hb j q
      rw [sub_pow, Finset.sum_mul, map_sum]
      refine Submodule.sum_mem _ fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      change mkQ _ ∈ degSpan D
      rw [sub_pow_term_eq_smul, ← Ideal.Quotient.mkₐ_eq_mk k, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, by omega, _, rfl⟩)
    have hred_ideal : ∀ e₀ : ℕ, e₀ ≤ 2 * m →
        ∀ g ∈ localDiffIdeal k n (if e₀ ≤ m then m else 2 * m - e₀),
          mkQ (MvPolynomial.X 0 ^ e₀ * MvPolynomial.rename Fin.succ g) ∈ degSpan e₀ := by
      intro e₀ he₀ g hg
      by_cases hle : e₀ ≤ m
      · simp only [hle, ↓reduceIte] at hg
        have hmem : MvPolynomial.rename Fin.succ g ∈ localDiffIdeal k (n + 1) m := by
          refine localDiffIdeal_induction (k := k) (n := n) (m := m)
            (P := fun u ↦ MvPolynomial.rename Fin.succ u ∈ localDiffIdeal k (n + 1) m)
            ?_ ?_ (by simp) ?_ ?_ hg
          · intro i
            simpa [map_pow] using pow_X_mem_localDiffIdeal k (n + 1) m i.succ
          · intro i j
            simpa [map_pow, map_sub] using pow_sub_mem_localDiffIdeal k (n + 1) m i.succ j.succ
          · intro x y hx hy
            rw [map_add]; exact Ideal.add_mem _ hx hy
          · intro a x hx
            rw [map_mul]; exact Ideal.mul_mem_left _ _ hx
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ hmem)]
        exact Submodule.zero_mem _
      · simp only [hle, ↓reduceIte] at hg
        let k_idx : ℕ := e₀ - m
        have hk1 : 1 ≤ k_idx := by omega
        have hkm : k_idx ≤ m := by omega
        rw [show 2 * m - e₀ = m - k_idx by omega] at hg
        rw [show e₀ = m + k_idx by omega]
        refine localDiffIdeal_induction (k := k) (n := n) (m := m - k_idx)
          (P := fun u ↦
            mkQ (MvPolynomial.X 0 ^ (m + k_idx) * MvPolynomial.rename Fin.succ u) ∈
              degSpan (m + k_idx))
          ?_ ?_ (by simp) ?_ ?_ hg
        · intro i
          simp only [map_pow, MvPolynomial.rename_X]
          have h0_pow : mkQ (MvPolynomial.X 0) ^ (2 * m + 1) = 0 := by
            rw [← map_pow]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (pow_X_mem_localDiffIdeal k (n + 1) m 0)
          have h0i_pow : (mkQ (MvPolynomial.X 0) - mkQ (MvPolynomial.X i.succ)) ^ (2 * m + 1) =
              0 := by
            rw [← map_sub, ← map_pow]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr
              (pow_sub_mem_localDiffIdeal k (n + 1) m 0 i.succ)
          have htoe := two_elem_toeplitz_reduction (k := k) hk1 hkm h0_pow h0i_pow
          have hspan : Submodule.span k
              { z : Q | ∃ b < m + k_idx, ∃ c : ℕ,
                  mkQ (MvPolynomial.X 0) ^ b * mkQ (MvPolynomial.X i.succ) ^ c = z } ≤
              degSpan (m + k_idx) := by
            refine Submodule.span_le.mpr fun z hz ↦ ?_
            obtain ⟨b, hb, c, rfl⟩ := hz
            rw [show mkQ (MvPolynomial.X 0) ^ b * mkQ (MvPolynomial.X i.succ) ^ c =
                  mkQ (MvPolynomial.X 0 ^ b * MvPolynomial.rename Fin.succ (MvPolynomial.X i ^ c))
                by simp [mkQ, map_mul, map_pow]]
            exact Submodule.subset_span ⟨b, hb, _, rfl⟩
          have hgoal := hspan htoe
          simpa [mkQ, map_mul, map_pow] using hgoal
        · intro i j
          set g₀ : MvPolynomial (Fin n) k :=
            (MvPolynomial.X i - MvPolynomial.X j) ^ (2 * (m - k_idx) + 1)
          have hx_pow : mkQ (MvPolynomial.X 0 - MvPolynomial.X j.succ) ^ (2 * m + 1) = 0 := by
            rw [← map_pow]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr
              (pow_sub_mem_localDiffIdeal k (n + 1) m 0 j.succ)
          have hxy_pow :
              (mkQ (MvPolynomial.X 0 - MvPolynomial.X j.succ) -
                mkQ (MvPolynomial.X i.succ - MvPolynomial.X j.succ)) ^ (2 * m + 1) = 0 := by
            rw [← map_sub, show (MvPolynomial.X 0 - MvPolynomial.X j.succ -
                  (MvPolynomial.X i.succ - MvPolynomial.X j.succ) :
                  MvPolynomial (Fin (n + 1)) k) =
                MvPolynomial.X 0 - MvPolynomial.X i.succ by ring, ← map_pow]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr
              (pow_sub_mem_localDiffIdeal k (n + 1) m 0 i.succ)
          have htoe := two_elem_toeplitz_reduction (k := k) hk1 hkm hx_pow hxy_pow
          have h1_mem : mkQ ((MvPolynomial.X 0 - MvPolynomial.X j.succ) ^ (m + k_idx) *
              MvPolynomial.rename Fin.succ g₀) ∈ degSpan (m + k_idx) := by
            have hspan : Submodule.span k
                { z : Q | ∃ b < m + k_idx, ∃ c : ℕ,
                    mkQ (MvPolynomial.X 0 - MvPolynomial.X j.succ) ^ b *
                      mkQ (MvPolynomial.X i.succ - MvPolynomial.X j.succ) ^ c = z } ≤
                degSpan (m + k_idx) := by
              refine Submodule.span_le.mpr fun z hz ↦ ?_
              obtain ⟨b, hb, c, rfl⟩ := hz
              rw [show mkQ (MvPolynomial.X 0 - MvPolynomial.X j.succ) ^ b *
                      mkQ (MvPolynomial.X i.succ - MvPolynomial.X j.succ) ^ c =
                    mkQ ((MvPolynomial.X 0 - MvPolynomial.X j.succ) ^ b *
                      MvPolynomial.rename Fin.succ ((MvPolynomial.X i - MvPolynomial.X j) ^ c)) by
                  simp [mkQ, map_mul, map_pow, map_sub]]
              exact hsub_deg (m + k_idx) b hb j _
            have hgoal := hspan htoe
            simpa [g₀, mkQ, map_mul, map_pow, map_sub] using hgoal
          have hdiff_mem : mkQ (((MvPolynomial.X 0 - MvPolynomial.X j.succ) ^ (m + k_idx) -
                MvPolynomial.X 0 ^ (m + k_idx)) * MvPolynomial.rename Fin.succ g₀) ∈
              degSpan (m + k_idx) := by
            rw [sub_pow, Finset.sum_range_succ]
            simp only [tsub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
            have h1pow : (-1 : MvPolynomial (Fin (n + 1)) k) ^ (m + k_idx + (m + k_idx)) = 1 := by
              rw [← two_mul]; simp
            rw [h1pow, one_mul, add_sub_cancel_right, Finset.sum_mul, map_sum]
            refine Submodule.sum_mem _ fun s hs ↦ ?_
            rw [Finset.mem_range] at hs
            change mkQ _ ∈ degSpan (m + k_idx)
            rw [sub_pow_term_eq_smul, ← Ideal.Quotient.mkₐ_eq_mk k, map_smul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, _, rfl⟩)
          have hsub_eq := Submodule.sub_mem _ h1_mem hdiff_mem
          rwa [← map_sub, show (MvPolynomial.X 0 - MvPolynomial.X j.succ) ^ (m + k_idx) *
                  MvPolynomial.rename Fin.succ g₀ -
                ((MvPolynomial.X 0 - MvPolynomial.X j.succ) ^ (m + k_idx) -
                  MvPolynomial.X 0 ^ (m + k_idx)) * MvPolynomial.rename Fin.succ g₀ =
              MvPolynomial.X 0 ^ (m + k_idx) * MvPolynomial.rename Fin.succ g₀ by ring] at hsub_eq
        · intro x y hx hy; rw [map_add, mul_add, map_add]; exact Submodule.add_mem _ hx hy
        · intro a x hx
          have hmul :
              mkQ (MvPolynomial.X 0 ^ (m + k_idx) * MvPolynomial.rename Fin.succ (a * x)) =
                mkQ (MvPolynomial.X 0 ^ (m + k_idx) * MvPolynomial.rename Fin.succ x) *
                  mkQ (MvPolynomial.rename Fin.succ a) := by
            rw [mul_comm a x, map_mul (MvPolynomial.rename Fin.succ), ← mul_assoc, map_mul]
          rw [hmul]
          exact hdeg_mul (m + k_idx) _ hx a
    have hmain : ∀ e₀ : ℕ, ∀ q : MvPolynomial (Fin n) k,
        mkQ (MvPolynomial.X 0 ^ e₀ * MvPolynomial.rename Fin.succ q) ∈
          LinearMap.range (stdSpanMap k (n + 1) m) := by
      intro e₀
      induction e₀ using Nat.strong_induction_on with
      | ind e₀ ihe₀ =>
        intro q
        rcases lt_or_ge e₀ (2 * m + 1) with he₀_lt | he₀_ge
        · have hdeg_le : degSpan e₀ ≤ LinearMap.range (stdSpanMap k (n + 1) m) :=
            Submodule.span_le.mpr fun _ ⟨b, hb, q', hq'⟩ ↦ hq' ▸ ihe₀ b hb q'
          set μ : ℕ := if e₀ ≤ m then m else 2 * m - e₀
          obtain ⟨c, hc⟩ : Ideal.Quotient.mk (localDiffIdeal k n μ) q ∈
              LinearMap.range (stdSpanMap k n μ) := ih μ (Submodule.mem_top)
          let q_red : MvPolynomial (Fin n) k :=
            ∑ t : ↥(stdExps n μ), c t • MvPolynomial.monomial t.1 (1 : k)
          have hdiff_μ : q - q_red ∈ localDiffIdeal k n μ := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← hc]
            simp only [stdSpanMap, LinearMap.coe_mk, AddHom.coe_mk, q_red, map_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← Ideal.Quotient.mkₐ_eq_mk k, map_smul, Ideal.Quotient.mkₐ_eq_mk]
          have hrem := hdeg_le (hred_ideal e₀ (by omega) _ hdiff_μ)
          have hstd : mkQ (MvPolynomial.X 0 ^ e₀ * MvPolynomial.rename Fin.succ q_red) ∈
              LinearMap.range (stdSpanMap k (n + 1) m) := by
            simp only [q_red, map_sum, Finset.mul_sum, map_smul]
            refine Submodule.sum_mem _ fun t _ ↦ ?_
            rw [mul_smul_comm, ← Ideal.Quotient.mkₐ_eq_mk k, map_smul,
              Ideal.Quotient.mkₐ_eq_mk, ← monomial_cons_eq]
            refine Submodule.smul_mem _ _ (mem_range_stdSpanMap_of_mem_stdExps ?_)
            exact Finset.mem_biUnion.mpr ⟨e₀, Finset.mem_range.mpr he₀_lt,
              Finset.mem_map.mpr ⟨t.1, t.2, rfl⟩⟩
          have hadd := Submodule.add_mem _ hrem hstd
          rwa [← map_add, ← mul_add, ← map_add, sub_add_cancel] at hadd
        · have hx0 : MvPolynomial.X 0 ^ e₀ ∈ localDiffIdeal k (n + 1) m := by
            rw [show e₀ = (e₀ - (2 * m + 1)) + (2 * m + 1) by omega, pow_add]
            exact Ideal.mul_mem_left _ _ (pow_X_mem_localDiffIdeal k (n + 1) m 0)
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ hx0)]
          exact Submodule.zero_mem _
    rintro x -
    refine Submodule.Quotient.induction_on _ x fun f ↦ ?_
    change mkQ f ∈ LinearMap.range (stdSpanMap k (n + 1) m)
    rw [← MvPolynomial.support_sum_monomial_coeff f, map_sum]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    rw [show MvPolynomial.monomial e (f.coeff e) =
          f.coeff e • (MvPolynomial.X 0 ^ (e 0) *
            MvPolynomial.rename Fin.succ (MvPolynomial.monomial (Finsupp.tail e) 1)) by
        rw [← monomial_cons_eq, Finsupp.cons_tail, MvPolynomial.smul_monomial, smul_eq_mul,
          mul_one],
      ← Ideal.Quotient.mkₐ_eq_mk k, map_smul]
    exact Submodule.smul_mem _ _ (hmain (e 0) _)

/-- Over any characteristic-zero field `k`, the local difference quotient
`MvPolynomial (Fin n) k ⧸ localDiffIdeal k n m` is finite-dimensional over `k`. -/
theorem moduleFinite_localDiffQuot (k : Type*) [Field k] [CharZero k] (n m : ℕ) :
    Module.Finite k (MvPolynomial (Fin n) k ⧸ localDiffIdeal k n m) :=
  Module.Finite.of_surjective (stdSpanMap k n m) (surjective_stdSpanMap k n m)

/-- Over any characteristic-zero field `k`, the local difference quotient
`MvPolynomial (Fin n) k ⧸ localDiffIdeal k n m` has `k`-dimension at most
`(m + 1) ^ (n + 1) - m ^ (n + 1)`. -/
theorem finrank_localDiffQuot_le (k : Type*) [Field k] [CharZero k] (n m : ℕ) :
    Module.finrank k (MvPolynomial (Fin n) k ⧸ localDiffIdeal k n m) ≤
      (m + 1) ^ (n + 1) - m ^ (n + 1) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (stdSpanMap k n m)
  rw [LinearMap.range_eq_top.mpr (surjective_stdSpanMap k n m), finrank_top, Module.finrank_pi,
    Fintype.card_coe, card_stdExps] at hrn
  omega

end Papers.arxiv_2112_10207

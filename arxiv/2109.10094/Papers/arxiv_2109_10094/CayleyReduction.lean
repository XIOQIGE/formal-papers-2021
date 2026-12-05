module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Raja, Sumukha Bharadwaj G V, "On the
   Hardness of the Determinant: Sum of Regular Set-Multilinear Circuits", arXiv:2109.10094,
   https://arxiv.org/abs/2109.10094. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10094.Defs
import Mathlib.Data.Matrix.Basis
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Noncommutative Cayley Determinant to Permanent Reduction

This module proves Theorem 2 (Theorem 10 of Arvind and Srinivasan, STOC 2010, cited at
`main.tex:243-245` of `arXiv:2109.10094`) unconditionally under standard Lean axioms, together
with its regular set-multilinear refinement used in Theorem 3 (`main.tex:325-327`) and
Corollary 1 (`main.tex:391-394`):

* **Block-interleaving matrix substitution** (`lift_asSubst_cayleyDet`): Substituting the
  `m × m` matrix units `X_{2i, 2j} ↦ y_{i, j} E_{0, j}`, `X_{2i+1, 2j+1} ↦ E_{j, 0}`, and `0` on
  mixed-parity entries into `cayleyDet K (2 * m)` evaluates to `cayleyPerm K m • E_{0, 0}` over
  every commutative ring `K` (the squares of permutation signs cancel to `1` unconditionally).
* **Matrix-algebra circuit simulation**: Simulating any noncommutative arithmetic circuit of size
  `s` over `Matrix (Fin m) (Fin m) _` yields a scalar arithmetic circuit of size at most
  `2 * m ^ 3 * s + 2` (`innerSize ≤ 2 * m ^ 3 * innerSize`) computing the `(0, 0)` entry,
  proving `arvind_srinivasan_theorem10`.
* **Regular set-multilinear preservation**: Under the interval halving map `RegInterval.half`,
  the exact same simulation preserves syntactic regular set-multilinearity with respect to the
  identity ordering, yielding a regular set-multilinear circuit for `PERM_m` from one for
  `DET_{2m}` (`regular_cayleyDet_to_cayleyPerm`).

## Main definitions

* `Papers.arxiv_2109_10094.RegInterval.half`: maps an interval in `2 * m` positions to its
  even-indexed positions in `m`.
* `Papers.arxiv_2109_10094.asSubst`: the `m × m` matrix-unit substitution reducing
  `cayleyDet K (2 * m)` to `cayleyPerm K m`.

## Main results

* `Papers.arxiv_2109_10094.lift_asSubst_cayleyDet`: algebraic block-interleaving identity.
* `Papers.arxiv_2109_10094.arvind_srinivasan_theorem10`: Theorem 2 (Theorem 10 of [AS10],
  `main.tex:243-245`) for arbitrary noncommutative arithmetic circuits.
* `Papers.arxiv_2109_10094.regular_cayleyDet_to_cayleyPerm`: regular set-multilinear
  specialization computing both `cayleyPerm` and commutative `PERM_m`.
-/

public section

namespace Papers.arxiv_2109_10094

open Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Interval Halving Map -/

namespace RegInterval

/-- Restrict a contiguous interval in `{0, ..., 2 * m - 1}` to its even positions `{2i}`,
reindexed as `i ∈ {0, ..., m - 1}`. -/
def half {m : ℕ} : RegInterval (2 * m) → RegInterval m
  | .empty => .empty
  | .range a b _ hb =>
      if h : (a + 1) / 2 < (b + 1) / 2 then
        .range ((a + 1) / 2) ((b + 1) / 2) h (by omega)
      else .empty

@[simp] theorem half_empty {m : ℕ} :
    (RegInterval.empty : RegInterval (2 * m)).half = .empty := by
  rfl

/-- The half of an even singleton `{2i}` is the singleton `{i}`. -/
theorem half_singleton_even {m : ℕ} (i : Fin m) :
    (RegInterval.singleton (⟨2 * i.val, by omega⟩ : Fin (2 * m))).half =
      RegInterval.singleton i := by
  rw [singleton_eq, singleton_eq, half]
  dsimp only
  rw [dite_eq_left (by omega)]
  congr 1 <;> omega

/-- The half of an odd singleton `{2i + 1}` is empty. -/
theorem half_singleton_odd {m : ℕ} (i : Fin m) :
    (RegInterval.singleton (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m))).half = .empty := by
  rw [singleton_eq, half]
  dsimp only
  rw [dite_eq_right (by omega)]

/-- The half of the full interval on `2 * m` is the full interval on `m`. -/
theorem half_full (m : ℕ) : (RegInterval.full (2 * m)).half = RegInterval.full m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [full_of_pos (by omega : 0 < 2 * m), full_of_pos hm, half]
    rw [dite_eq_left (by omega)]
    congr 1; omega

/-- Halving preserves interval concatenation. -/
theorem half_append? {m : ℕ} {I₁ I₂ I : RegInterval (2 * m)} (h : I₁.append? I₂ = some I) :
    I₁.half.append? I₂.half = some I.half := by
  cases I₁ with
  | empty =>
    simp only [append?_empty_left, Option.some.injEq] at h
    subst h
    simp
  | range a b hab hb =>
    cases I₂ with
    | empty =>
      simp only [append?_empty_right, Option.some.injEq] at h
      subst h
      simp
    | range c e hce he =>
      rw [append?_range] at h
      split_ifs at h with hbc
      · obtain rfl := Option.some.inj h
        subst hbc
        simp only [half]
        have hle1 : (a + 1) / 2 ≤ (b + 1) / 2 := by omega
        have hle2 : (b + 1) / 2 ≤ (e + 1) / 2 := by omega
        split_ifs with h1 h2 h3 <;> try omega
        · rw [append?_range, dite_eq_left rfl]
        · simp only [append?_empty_right, Option.some.injEq]
          congr 1
          omega
        · simp only [append?_empty_left, Option.some.injEq]
          congr 1
          omega

end RegInterval

/-! ### Algebraic Block-Interleaving Identity -/

section BlockInterleaving

/-- Equivalence splitting `Fin (2 * m)` into even indices (`Sum.inl i ↦ 2 * i`) and odd indices
(`Sum.inr i ↦ 2 * i + 1`). -/
private def evenOddEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun
    | .inl i => ⟨2 * i.val, by omega⟩
    | .inr i => ⟨2 * i.val + 1, by omega⟩
  invFun k :=
    if h : k.val % 2 = 0 then .inl ⟨k.val / 2, by omega⟩ else .inr ⟨k.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      dsimp only
      rw [dite_eq_left (by omega)]
      congr 1
      ext
      dsimp only
      omega
    | inr i =>
      dsimp only
      rw [dite_eq_right (by omega)]
      congr 1
      ext
      dsimp only
      omega
  right_inv k := by
    dsimp only
    split_ifs with h
    · ext
      dsimp only
      omega
    · ext
      dsimp only
      omega

/-- Interleave two permutations `σ, τ ∈ S_m` into a parity-preserving permutation in `S_{2m}`
acting as `σ` on even indices and `τ` on odd indices. -/
private def interleavePerm (m : ℕ) (σ τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (2 * m)) :=
  (evenOddEquiv m).permCongr (Equiv.Perm.sumCongr σ τ)

private theorem interleavePerm_even {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (i : Fin m) :
    interleavePerm m σ τ ⟨2 * i.val, by omega⟩ = ⟨2 * (σ i).val, by omega⟩ := by
  have h : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) = evenOddEquiv m (.inl i) := rfl
  rw [h, interleavePerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem interleavePerm_odd {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (i : Fin m) :
    interleavePerm m σ τ ⟨2 * i.val + 1, by omega⟩ = ⟨2 * (τ i).val + 1, by omega⟩ := by
  have h : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) = evenOddEquiv m (.inr i) := rfl
  rw [h, interleavePerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem sign_interleavePerm {m : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (interleavePerm m σ τ) = Equiv.Perm.sign σ * Equiv.Perm.sign τ := by
  rw [interleavePerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private theorem interleavePerm_injective (m : ℕ) :
    Function.Injective (fun p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) ↦
      interleavePerm m p.1 p.2) := by
  rintro ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ h
  have hsum : Equiv.Perm.sumCongr σ₁ τ₁ = Equiv.Perm.sumCongr σ₂ τ₂ :=
    (evenOddEquiv m).permCongr.injective h
  refine Prod.ext (Equiv.ext fun i ↦ ?_) (Equiv.ext fun i ↦ ?_)
  · exact Sum.inl.inj (Equiv.congr_fun hsum (.inl i))
  · exact Sum.inr.inj (Equiv.congr_fun hsum (.inr i))

private theorem exists_interleavePerm_of_parity {m : ℕ} {π : Equiv.Perm (Fin (2 * m))}
    (hpar : ∀ r : Fin (2 * m), (π r).val % 2 = r.val % 2) :
    ∃ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m), interleavePerm m p.1 p.2 = π := by
  let σf : Fin m → Fin m := fun i ↦ ⟨(π ⟨2 * i.val, by omega⟩).val / 2, by omega⟩
  let τf : Fin m → Fin m := fun i ↦ ⟨(π ⟨2 * i.val + 1, by omega⟩).val / 2, by omega⟩
  have hσ_inj : Function.Injective σf := by
    intro i j hij
    have hval := congrArg Fin.val hij
    have hi := hpar ⟨2 * i.val, by omega⟩
    have hj := hpar ⟨2 * j.val, by omega⟩
    have hπ : π ⟨2 * i.val, by omega⟩ = π ⟨2 * j.val, by omega⟩ := by
      ext
      dsimp only [σf] at hval
      dsimp only at hi hj
      omega
    have harg := congrArg Fin.val (π.injective hπ)
    ext
    dsimp only at harg
    omega
  have hτ_inj : Function.Injective τf := by
    intro i j hij
    have hval := congrArg Fin.val hij
    have hi := hpar ⟨2 * i.val + 1, by omega⟩
    have hj := hpar ⟨2 * j.val + 1, by omega⟩
    have hπ : π ⟨2 * i.val + 1, by omega⟩ = π ⟨2 * j.val + 1, by omega⟩ := by
      ext
      dsimp only [τf] at hval
      dsimp only at hi hj
      omega
    have harg := congrArg Fin.val (π.injective hπ)
    ext
    dsimp only at harg
    omega
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσ_inj)
  let τ : Equiv.Perm (Fin m) := Equiv.ofBijective τf (Finite.injective_iff_bijective.mp hτ_inj)
  refine ⟨(σ, τ), Equiv.ext fun r ↦ ?_⟩
  by_cases hr : r.val % 2 = 0
  · let i : Fin m := ⟨r.val / 2, by omega⟩
    have hreq : r = ⟨2 * i.val, by omega⟩ := by ext; dsimp only [i]; omega
    rw [hreq, interleavePerm_even]
    have hp := hpar ⟨2 * i.val, by omega⟩
    ext
    dsimp only [σ, Equiv.ofBijective_apply, σf]
    omega
  · let i : Fin m := ⟨r.val / 2, by omega⟩
    have hreq : r = ⟨2 * i.val + 1, by omega⟩ := by ext; dsimp only [i]; omega
    rw [hreq, interleavePerm_odd]
    have hp := hpar ⟨2 * i.val + 1, by omega⟩
    ext
    dsimp only [τ, Equiv.ofBijective_apply, τf]
    omega

private theorem list_prod_ofFn_two_mul {R : Type*} [Monoid R] :
    ∀ {m : ℕ} (f : Fin (2 * m) → R),
      (List.ofFn f).prod =
        (List.ofFn fun i : Fin m ↦ f ⟨2 * i.val, by omega⟩ * f ⟨2 * i.val + 1, by omega⟩).prod
  | 0, _ => by simp
  | m + 1, f => by
    let g : Fin (2 * m + 2) → R := fun k ↦ f ⟨k.val, by omega⟩
    have hfg : List.ofFn f = List.ofFn g := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ by simp [g]
    rw [hfg, List.ofFn_succ', List.prod_concat, List.ofFn_succ', List.prod_concat, mul_assoc]
    have hprev : (List.ofFn fun i : Fin (2 * m) ↦ g i.castSucc.castSucc).prod =
        (List.ofFn fun i : Fin m ↦
          f ⟨2 * i.val, by omega⟩ * f ⟨2 * i.val + 1, by omega⟩).prod :=
      list_prod_ofFn_two_mul (fun k : Fin (2 * m) ↦ g k.castSucc.castSucc)
    rw [hprev, List.ofFn_succ', List.prod_concat]
    rfl

private theorem list_prod_single_zero {R : Type*} [Semiring R] {m : ℕ} (hm : 0 < m) :
    ∀ {k : ℕ}, 0 < k → ∀ (a : Fin k → R),
      (List.ofFn fun i : Fin k ↦
          Matrix.single (⟨0, hm⟩ : Fin m) (⟨0, hm⟩ : Fin m) (a i)).prod =
        Matrix.single (⟨0, hm⟩ : Fin m) (⟨0, hm⟩ : Fin m) (List.ofFn a).prod
  | 0, hk, _ => (lt_irrefl 0 hk).elim
  | 1, _, a => by simp
  | k + 2, _, a => by
    have hrhs : (List.ofFn a).prod = a 0 * (List.ofFn fun i : Fin (k + 1) ↦ a i.succ).prod := by
      rw [List.ofFn_succ, List.prod_cons]
    rw [List.ofFn_succ, List.prod_cons,
      list_prod_single_zero hm (Nat.zero_lt_succ k) (fun i ↦ a i.succ),
      Matrix.single_mul_single_same, hrhs]

private theorem matrix_single_sum {R : Type*} [AddCommMonoid R] {m : ℕ} {α : Type*}
    [DecidableEq (Fin m)] (a b : Fin m) (s : Finset α) (f : α → R) :
    Matrix.single a b (∑ x ∈ s, f x) = ∑ x ∈ s, Matrix.single a b (f x) := by
  ext i j
  simp only [Matrix.single, Matrix.of_apply, Matrix.sum_apply]
  split_ifs <;> simp

/-- The Arvind–Srinivasan `m × m` matrix-unit substitution for `m > 0`:
even-even entries `(2i, 2j)` map to `y_{i, j} E_{0, j}`, odd-odd entries `(2i + 1, 2j + 1)` map
to `E_{j, 0}`, and mixed-parity entries map to `0`. -/
noncomputable def asSubst (K : Type*) [CommRing K] (m : ℕ) (hm : 0 < m)
    (k : Fin ((2 * m) * (2 * m))) :
    Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m))) :=
  let rc := finProdFinEquiv.symm k
  if rc.1.val % 2 = 0 ∧ rc.2.val % 2 = 0 then
    Matrix.single ⟨0, hm⟩ ⟨rc.2.val / 2, by omega⟩
      (FreeAlgebra.ι K (finProdFinEquiv (⟨rc.1.val / 2, by omega⟩, ⟨rc.2.val / 2, by omega⟩)))
  else if rc.1.val % 2 = 1 ∧ rc.2.val % 2 = 1 then
    Matrix.single ⟨rc.2.val / 2, by omega⟩ ⟨0, hm⟩ 1
  else 0

private theorem asSubst_even_even (K : Type*) [CommRing K] {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    asSubst K m hm (finProdFinEquiv (⟨2 * i.val, by omega⟩, ⟨2 * j.val, by omega⟩)) =
      Matrix.single ⟨0, hm⟩ j (FreeAlgebra.ι K (finProdFinEquiv (i, j))) := by
  simp only [asSubst, Equiv.symm_apply_apply]
  rw [ite_eq_left ⟨by omega, by omega⟩]
  have hi : (⟨2 * i.val / 2, by omega⟩ : Fin m) = i := by ext; dsimp only; omega
  have hj : (⟨2 * j.val / 2, by omega⟩ : Fin m) = j := by ext; dsimp only; omega
  rw [hi, hj]

private theorem asSubst_odd_odd (K : Type*) [CommRing K] {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    asSubst K m hm (finProdFinEquiv (⟨2 * i.val + 1, by omega⟩, ⟨2 * j.val + 1, by omega⟩)) =
      Matrix.single j ⟨0, hm⟩ 1 := by
  simp only [asSubst, Equiv.symm_apply_apply]
  rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
  have hj : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin m) = j := by ext; dsimp only; omega
  rw [hj]

private theorem asSubst_of_parity_ne (K : Type*) [CommRing K] {m : ℕ} (hm : 0 < m)
    {r c : Fin (2 * m)} (h : c.val % 2 ≠ r.val % 2) :
    asSubst K m hm (finProdFinEquiv (r, c)) = 0 := by
  simp only [asSubst, Equiv.symm_apply_apply]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Block-interleaving algebraic identity**: evaluating `cayleyDet K (2 * m)` under `asSubst`
yields `cayleyPerm K m` in the `(0, 0)` entry and `0` elsewhere, over every commutative ring `K`. -/
theorem lift_asSubst_cayleyDet (K : Type*) [CommRing K] {m : ℕ} (hm : 0 < m) :
    FreeAlgebra.lift K (asSubst K m hm) (cayleyDet K (2 * m)) =
      Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ (cayleyPerm K m) := by
  rw [cayleyDet_eq_sum, map_sum]
  have hterm : ∀ π : Equiv.Perm (Fin (2 * m)),
      FreeAlgebra.lift K (asSubst K m hm)
        (Equiv.Perm.sign π •
          (List.ofFn fun r : Fin (2 * m) ↦ FreeAlgebra.ι K (finProdFinEquiv (r, π r))).prod) =
      Equiv.Perm.sign π •
        (List.ofFn fun r : Fin (2 * m) ↦ asSubst K m hm (finProdFinEquiv (r, π r))).prod := by
    intro π
    rw [Units.smul_def, Units.smul_def, map_zsmul, map_list_prod, List.map_ofFn]
    congr 2
    ext r
    simp
  simp_rw [hterm]
  have hzero : ∀ π : Equiv.Perm (Fin (2 * m)),
      (∀ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m), interleavePerm m p.1 p.2 ≠ π) →
      Equiv.Perm.sign π •
        (List.ofFn fun r : Fin (2 * m) ↦ asSubst K m hm (finProdFinEquiv (r, π r))).prod = 0 := by
    intro π hnot
    have hne : ¬ ∀ r : Fin (2 * m), (π r).val % 2 = r.val % 2 := fun hpar ↦ by
      obtain ⟨p, hp⟩ := exists_interleavePerm_of_parity hpar
      exact hnot p hp
    push Not at hne
    obtain ⟨r, hr⟩ := hne
    have hmem : (0 : Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m)))) ∈
        List.ofFn fun r : Fin (2 * m) ↦ asSubst K m hm (finProdFinEquiv (r, π r)) := by
      rw [List.mem_ofFn]
      exact ⟨r, asSubst_of_parity_ne K hm hr⟩
    rw [List.prod_eq_zero hmem, smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun p :
      Equiv.Perm (Fin m) × Equiv.Perm (Fin m) ↦ interleavePerm m p.1 p.2))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ interleavePerm_injective m h), Fintype.sum_prod_type]
    rw [cayleyPerm_eq_sum, matrix_single_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_eq_single σ]
    · rw [sign_interleavePerm, Int.units_mul_self, one_smul, list_prod_ofFn_two_mul]
      have hpair : (fun i : Fin m ↦
          asSubst K m hm (finProdFinEquiv (⟨2 * i.val, by omega⟩,
              interleavePerm m σ σ ⟨2 * i.val, by omega⟩)) *
          asSubst K m hm (finProdFinEquiv (⟨2 * i.val + 1, by omega⟩,
              interleavePerm m σ σ ⟨2 * i.val + 1, by omega⟩))) =
          fun i : Fin m ↦
            Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ (FreeAlgebra.ι K (finProdFinEquiv (i, σ i))) := by
        funext i
        rw [interleavePerm_even, interleavePerm_odd, asSubst_even_even, asSubst_odd_odd,
          Matrix.single_mul_single_same, mul_one]
      rw [hpair]
      exact list_prod_single_zero hm hm _
    · intro τ _ hne
      rw [list_prod_ofFn_two_mul]
      have hex : ∃ i : Fin m, σ i ≠ τ i := by
        by_contra hall
        push Not at hall
        exact hne (Equiv.ext fun i ↦ (hall i).symm)
      obtain ⟨i, hi⟩ := hex
      have hmem : (0 : Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m)))) ∈
          List.ofFn fun i : Fin m ↦
            asSubst K m hm (finProdFinEquiv (⟨2 * i.val, by omega⟩,
                interleavePerm m σ τ ⟨2 * i.val, by omega⟩)) *
            asSubst K m hm (finProdFinEquiv (⟨2 * i.val + 1, by omega⟩,
                interleavePerm m σ τ ⟨2 * i.val + 1, by omega⟩)) := by
        rw [List.mem_ofFn]
        refine ⟨i, ?_⟩
        rw [interleavePerm_even, interleavePerm_odd, asSubst_even_even, asSubst_odd_odd,
          Matrix.single_mul_single_of_ne _ _ _ _ hi]
      rw [List.prod_eq_zero hmem, smul_zero]
    · intro h
      exact (h (Finset.mem_univ σ)).elim
  · intro π _ hnot
    exact hzero π fun p hp ↦ hnot (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)

end BlockInterleaving

/-! ### Matrix-Algebra Circuit Simulation -/

section MatrixSim

variable {K : Type*} [CommRing K]

/-- Evaluate an `Option (Wire (m * m) g')` in `FreeAlgebra K (Fin (m * m))`, treating `none` as
syntactic zero `0`. -/
private noncomputable def evalOptNC {m g' : ℕ} (p' : Program (arithSignature K) (m * m) g') :
    Option (Wire (m * m) g') → FreeAlgebra K (Fin (m * m))
  | none => 0
  | some w => p'.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w

/-- Regularity invariant for an `Option (Wire (m * m) g')` with target interval `J`. -/
private def OptHasInterval {m g' : ℕ} (p' : Program (arithSignature K) (m * m) g')
    (J : RegInterval m) (u? : Option (Wire (m * m) g')) : Prop :=
  ∀ u, u? = some u → wireInterval (rowBlock m) 1 p' u = some J

/-- Add two optional wires in `p'`, emitting at most `1` `.add` gate. -/
private theorem optAddStep {m g' : ℕ} (p' : Program (arithSignature K) (m * m) g')
    (u? v? : Option (Wire (m * m) g')) :
    ∃ (g'' : ℕ) (p'' : Program (arithSignature K) (m * m) g'')
      (liftW : Wire (m * m) g' → Wire (m * m) g'')
      (res : Option (Wire (m * m) g'')),
      g'' ≤ g' + 1 ∧
      p''.innerGates.card ≤ p'.innerGates.card + 1 ∧
      (∀ w, p''.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (liftW w) =
        p'.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w) ∧
      (∀ w, wireInterval (rowBlock m) 1 p'' (liftW w) = wireInterval (rowBlock m) 1 p' w) ∧
      evalOptNC p'' res = evalOptNC p' u? + evalOptNC p' v? ∧
      (∀ J, IsRegularProgram (rowBlock m) 1 p' →
        OptHasInterval p' J u? → OptHasInterval p' J v? →
        IsRegularProgram (rowBlock m) 1 p'' ∧ OptHasInterval p'' J res) := by
  cases u? with
  | none =>
    refine ⟨g', p', id, v?, by omega, by omega, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
    · simp [evalOptNC]
    · intro J hp' _ hv
      exact ⟨hp', hv⟩
  | some u =>
    cases v? with
    | none =>
      refine ⟨g', p', id, some u, by omega, by omega, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
      · simp [evalOptNC]
      · intro J hp' hu _
        exact ⟨hp', hu⟩
    | some v =>
      let line : Line (arithSignature K) (m * m) g' := ⟨.add, fun i ↦ if i = 0 then u else v⟩
      refine ⟨g' + 1, p'.gate line, Wire.castSucc, some (.gate (Fin.last g')), le_rfl,
        (card_innerGates_gate_add p' _).le,
        fun w ↦ p'.trace_gate_castSucc line _ _ w,
        fun w ↦ wireInterval_gate_castSucc _ _ p' line w, ?_, ?_⟩
      · change (p'.gate line).eval _ _ (Fin.last g') = _
        rw [Program.eval_gate_last]
        rfl
      · intro J hp' hu hv
        have hu' := hu u rfl
        have hv' := hv v rfl
        have hlast : regIntervalInterp K m line.op (wireInterval (rowBlock m) 1 p' ∘ line.wires) =
            some J := by
          simp [line, hu', hv']
        refine ⟨isRegularProgram_gate_iff.mpr ⟨hp', by rw [hlast]; rfl⟩, ?_⟩
        intro w hw
        obtain rfl := Option.some.inj hw
        rw [wireInterval_gate_last, hlast]

/-- Multiply two optional wires in `p'`, emitting at most `1` `.mul` gate. -/
private theorem optMulStep {m g' : ℕ} (p' : Program (arithSignature K) (m * m) g')
    (u? v? : Option (Wire (m * m) g')) :
    ∃ (g'' : ℕ) (p'' : Program (arithSignature K) (m * m) g'')
      (liftW : Wire (m * m) g' → Wire (m * m) g'')
      (res : Option (Wire (m * m) g'')),
      g'' ≤ g' + 1 ∧
      p''.innerGates.card ≤ p'.innerGates.card + 1 ∧
      (∀ w, p''.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (liftW w) =
        p'.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w) ∧
      (∀ w, wireInterval (rowBlock m) 1 p'' (liftW w) = wireInterval (rowBlock m) 1 p' w) ∧
      evalOptNC p'' res = evalOptNC p' u? * evalOptNC p' v? ∧
      (∀ J₁ J₂ J, J₁.append? J₂ = some J → IsRegularProgram (rowBlock m) 1 p' →
        OptHasInterval p' J₁ u? → OptHasInterval p' J₂ v? →
        IsRegularProgram (rowBlock m) 1 p'' ∧ OptHasInterval p'' J res) := by
  cases u? with
  | none =>
    refine ⟨g', p', id, none, by omega, by omega, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
    · simp [evalOptNC]
    · intro _ _ _ _ hp' _ _
      exact ⟨hp', fun _ h ↦ nomatch h⟩
  | some u =>
    cases v? with
    | none =>
      refine ⟨g', p', id, none, by omega, by omega, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
      · simp [evalOptNC]
      · intro _ _ _ _ hp' _ _
        exact ⟨hp', fun _ h ↦ nomatch h⟩
    | some v =>
      let line : Line (arithSignature K) (m * m) g' := ⟨.mul, fun i ↦ if i = 0 then u else v⟩
      refine ⟨g' + 1, p'.gate line, Wire.castSucc, some (.gate (Fin.last g')), le_rfl,
        (card_innerGates_gate_mul p' _).le,
        fun w ↦ p'.trace_gate_castSucc line _ _ w,
        fun w ↦ wireInterval_gate_castSucc _ _ p' line w, ?_, ?_⟩
      · change (p'.gate line).eval _ _ (Fin.last g') = _
        rw [Program.eval_gate_last]
        rfl
      · intro J₁ J₂ J happ hp' hu hv
        have hu' := hu u rfl
        have hv' := hv v rfl
        have hlast : regIntervalInterp K m line.op (wireInterval (rowBlock m) 1 p' ∘ line.wires) =
            some J := by
          simp [line, hu', hv', happ]
        refine ⟨isRegularProgram_gate_iff.mpr ⟨hp', by rw [hlast]; rfl⟩, ?_⟩
        intro w hw
        obtain rfl := Option.some.inj hw
        rw [wireInterval_gate_last, hlast]

/-- Compute the dot product `∑ r < k, A r * B r` of optional wire vectors, adding at most `2 * k`
gates (and `2 * k` inner gates). -/
private theorem optDotStep {m g' : ℕ} (p' : Program (arithSignature K) (m * m) g')
    (A B : Fin m → Option (Wire (m * m) g')) :
    ∀ (k : ℕ) (hk : k ≤ m),
      ∃ (g'' : ℕ) (p'' : Program (arithSignature K) (m * m) g'')
        (liftW : Wire (m * m) g' → Wire (m * m) g'')
        (res : Option (Wire (m * m) g'')),
        g'' ≤ g' + 2 * k ∧
        p''.innerGates.card ≤ p'.innerGates.card + 2 * k ∧
        (∀ w, p''.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (liftW w) =
          p'.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w) ∧
        (∀ w, wireInterval (rowBlock m) 1 p'' (liftW w) = wireInterval (rowBlock m) 1 p' w) ∧
        evalOptNC p'' res = ∑ r ∈ Finset.attachFin (Finset.range k) (fun _ h ↦
            lt_of_lt_of_le (Finset.mem_range.mp h) hk),
          evalOptNC p' (A r) * evalOptNC p' (B r) ∧
        (∀ J₁ J₂ J, J₁.append? J₂ = some J → IsRegularProgram (rowBlock m) 1 p' →
          (∀ r, OptHasInterval p' J₁ (A r)) → (∀ r, OptHasInterval p' J₂ (B r)) →
          IsRegularProgram (rowBlock m) 1 p'' ∧ OptHasInterval p'' J res)
  | 0, _ =>
    ⟨g', p', id, none, by omega, by omega, fun _ ↦ rfl, fun _ ↦ rfl, by
      have hempty : Finset.attachFin (Finset.range 0)
          (fun _ h ↦ lt_of_lt_of_le (Finset.mem_range.mp h) (Nat.zero_le m)) = ∅ := by
        ext x; simp
      rw [hempty, Finset.sum_empty]; rfl,
      fun _ _ _ _ hp' _ _ ↦ ⟨hp', fun _ h ↦ nomatch h⟩⟩
  | k + 1, hk => by
    obtain ⟨g₁, p₁, lift₁, acc, hg₁, hin₁, htr₁, hint₁, heval₁, hreg₁⟩ :=
      optDotStep p' A B k (by omega)
    let r₀ : Fin m := ⟨k, hk⟩
    obtain ⟨g₂, p₂, lift₂, prod, hg₂, hin₂, htr₂, hint₂, heval₂, hreg₂⟩ :=
      optMulStep p₁ (Option.map lift₁ (A r₀)) (Option.map lift₁ (B r₀))
    obtain ⟨g₃, p₃, lift₃, res, hg₃, hin₃, htr₃, hint₃, heval₃, hreg₃⟩ :=
      optAddStep p₂ (Option.map lift₂ acc) prod
    have htr12 : ∀ w, p₂.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K)
        (lift₂ (lift₁ w)) =
        p'.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w :=
      fun w ↦ (htr₂ (lift₁ w)).trans (htr₁ w)
    have htr123 : ∀ w, p₃.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K)
        (lift₃ (lift₂ (lift₁ w))) =
        p'.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w :=
      fun w ↦ (htr₃ (lift₂ (lift₁ w))).trans (htr12 w)
    have hint123 : ∀ w, wireInterval (rowBlock m) 1 p₃ (lift₃ (lift₂ (lift₁ w))) =
        wireInterval (rowBlock m) 1 p' w :=
      fun w ↦ (hint₃ _).trans ((hint₂ _).trans (hint₁ w))
    refine ⟨g₃, p₃, lift₃ ∘ lift₂ ∘ lift₁, res, by omega, by omega, htr123, hint123, ?_, ?_⟩
    · have hliftOpt (pA : Program (arithSignature K) (m * m) g')
          (pB : Program (arithSignature K) (m * m) g₁)
          (f : Wire (m * m) g' → Wire (m * m) g₁)
          (hf : ∀ w, pB.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (f w) =
            pA.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w)
          (u? : Option (Wire (m * m) g')) :
          evalOptNC pB (Option.map f u?) = evalOptNC pA u? := by
        cases u? with
        | none => rfl
        | some u => exact hf u
      have hacc2 : evalOptNC p₂ (Option.map lift₂ acc) = evalOptNC p₁ acc := by
        cases acc with
        | none => rfl
        | some u => exact htr₂ u
      rw [heval₃, hacc2, heval₂, hliftOpt p' p₁ lift₁ htr₁, hliftOpt p' p₁ lift₁ htr₁, heval₁]
      have hset : Finset.attachFin (Finset.range (k + 1)) (fun _ h ↦
            lt_of_lt_of_le (Finset.mem_range.mp h) hk) =
          insert r₀ (Finset.attachFin (Finset.range k) (fun _ h ↦
            lt_of_lt_of_le (Finset.mem_range.mp h) (by omega))) := by
        ext x
        simp only [Finset.mem_attachFin, Finset.mem_range, Finset.mem_insert, r₀, Fin.ext_iff]
        omega
      have hnot : r₀ ∉ Finset.attachFin (Finset.range k) (fun _ h ↦
          lt_of_lt_of_le (Finset.mem_range.mp h) (by omega)) := by
        simp [r₀]
      rw [hset, Finset.sum_insert hnot, add_comm]
    · intro J₁ J₂ J happ hp' hA hB
      obtain ⟨hp₁, hacc₁⟩ := hreg₁ J₁ J₂ J happ hp' hA hB
      have hA₁ : OptHasInterval p₁ J₁ (Option.map lift₁ (A r₀)) := by
        intro u hu
        cases hAr : A r₀ with
        | none => simp [hAr] at hu
        | some w =>
          simp only [hAr, Option.map_some, Option.some.injEq] at hu
          subst hu
          rw [hint₁ w]
          exact hA r₀ w hAr
      have hB₁ : OptHasInterval p₁ J₂ (Option.map lift₁ (B r₀)) := by
        intro u hu
        cases hBr : B r₀ with
        | none => simp [hBr] at hu
        | some w =>
          simp only [hBr, Option.map_some, Option.some.injEq] at hu
          subst hu
          rw [hint₁ w]
          exact hB r₀ w hBr
      obtain ⟨hp₂, hprod₂⟩ := hreg₂ J₁ J₂ J happ hp₁ hA₁ hB₁
      have hacc₂ : OptHasInterval p₂ J (Option.map lift₂ acc) := by
        intro u hu
        cases hacc : acc with
        | none => simp [hacc] at hu
        | some w =>
          simp only [hacc, Option.map_some, Option.some.injEq] at hu
          subst hu
          rw [hint₂ w]
          exact hacc₁ w hacc
      exact hreg₃ J hp₂ hacc₂ hprod₂

/-- Add two `m × m` matrices of optional wires entrywise across the first `idx ≤ m * m` entries. -/
private theorem optAddMatStep {m g' : ℕ} (p' : Program (arithSignature K) (m * m) g')
    (A B : Matrix (Fin m) (Fin m) (Option (Wire (m * m) g'))) :
    ∀ idx : ℕ, idx ≤ m * m →
      ∃ (g'' : ℕ) (p'' : Program (arithSignature K) (m * m) g'')
        (liftW : Wire (m * m) g' → Wire (m * m) g'')
        (C : Matrix (Fin m) (Fin m) (Option (Wire (m * m) g''))),
        g'' ≤ g' + idx ∧
        p''.innerGates.card ≤ p'.innerGates.card + idx ∧
        (∀ w, p''.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (liftW w) =
          p'.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w) ∧
        (∀ w, wireInterval (rowBlock m) 1 p'' (liftW w) = wireInterval (rowBlock m) 1 p' w) ∧
        (∀ a b : Fin m, (finProdFinEquiv (a, b)).val < idx →
          evalOptNC p'' (C a b) = evalOptNC p' (A a b) + evalOptNC p' (B a b)) ∧
        (∀ J, IsRegularProgram (rowBlock m) 1 p' →
          (∀ a b, OptHasInterval p' J (A a b)) → (∀ a b, OptHasInterval p' J (B a b)) →
          IsRegularProgram (rowBlock m) 1 p'' ∧
            ∀ a b, (finProdFinEquiv (a, b)).val < idx → OptHasInterval p'' J (C a b))
  | 0, _ =>
    ⟨g', p', id, fun _ _ ↦ none, by omega, by omega, fun _ ↦ rfl, fun _ ↦ rfl,
      fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ hp' _ _ ↦ ⟨hp', fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩⟩
  | idx + 1, hidx => by
    obtain ⟨g₁, p₁, lift₁, C₁, hg₁, hin₁, htr₁, hint₁, heval₁, hreg₁⟩ :=
      optAddMatStep p' A B idx (by omega)
    let ab := finProdFinEquiv.symm ⟨idx, hidx⟩
    obtain ⟨g₂, p₂, lift₂, c_ab, hg₂, hin₂, htr₂, hint₂, heval₂, hreg₂⟩ :=
      optAddStep p₁ (Option.map lift₁ (A ab.1 ab.2)) (Option.map lift₁ (B ab.1 ab.2))
    let C₂ : Matrix (Fin m) (Fin m) (Option (Wire (m * m) g₂)) :=
      fun a b ↦ if (a, b) = ab then c_ab else Option.map lift₂ (C₁ a b)
    refine ⟨g₂, p₂, lift₂ ∘ lift₁, C₂, by omega, by omega,
      fun w ↦ (htr₂ (lift₁ w)).trans (htr₁ w),
      fun w ↦ (hint₂ (lift₁ w)).trans (hint₁ w), ?_, ?_⟩
    · intro a b hlt
      by_cases hab : (a, b) = ab
      · obtain ⟨rfl, rfl⟩ : a = ab.1 ∧ b = ab.2 := Prod.mk.inj hab
        simp only [C₂, ite_eq_left rfl]
        have hA : evalOptNC p₁ (Option.map lift₁ (A ab.1 ab.2)) = evalOptNC p' (A ab.1 ab.2) := by
          cases A ab.1 ab.2 with | none => rfl | some u => exact htr₁ u
        have hB : evalOptNC p₁ (Option.map lift₁ (B ab.1 ab.2)) = evalOptNC p' (B ab.1 ab.2) := by
          cases B ab.1 ab.2 with | none => rfl | some u => exact htr₁ u
        rw [heval₂, hA, hB]
      · simp only [C₂, ite_eq_right hab]
        have hne_idx : (finProdFinEquiv (a, b)).val ≠ idx := fun h ↦ by
          have h' : finProdFinEquiv (a, b) = ⟨idx, hidx⟩ := Fin.ext h
          exact hab (by simpa [ab] using congrArg finProdFinEquiv.symm h')
        have hlt' : (finProdFinEquiv (a, b)).val < idx := by omega
        have hC : evalOptNC p₂ (Option.map lift₂ (C₁ a b)) = evalOptNC p₁ (C₁ a b) := by
          cases C₁ a b with | none => rfl | some u => exact htr₂ u
        rw [hC, heval₁ a b hlt']
    · intro J hp' hA hB
      obtain ⟨hp₁, hC₁⟩ := hreg₁ J hp' hA hB
      have hA₁ : OptHasInterval p₁ J (Option.map lift₁ (A ab.1 ab.2)) := by
        intro u hu
        cases h : A ab.1 ab.2 with
        | none => simp [h] at hu
        | some w =>
          simp only [h, Option.map_some, Option.some.injEq] at hu
          subst hu
          rw [hint₁ w]
          exact hA ab.1 ab.2 w h
      have hB₁ : OptHasInterval p₁ J (Option.map lift₁ (B ab.1 ab.2)) := by
        intro u hu
        cases h : B ab.1 ab.2 with
        | none => simp [h] at hu
        | some w =>
          simp only [h, Option.map_some, Option.some.injEq] at hu
          subst hu
          rw [hint₁ w]
          exact hB ab.1 ab.2 w h
      obtain ⟨hp₂, hcab⟩ := hreg₂ J hp₁ hA₁ hB₁
      refine ⟨hp₂, fun a b hlt ↦ ?_⟩
      by_cases hab : (a, b) = ab
      · simp only [C₂, ite_eq_left hab]
        exact hcab
      · simp only [C₂, ite_eq_right hab]
        have hne_idx : (finProdFinEquiv (a, b)).val ≠ idx := fun h ↦ by
          have h' : finProdFinEquiv (a, b) = ⟨idx, hidx⟩ := Fin.ext h
          exact hab (by simpa [ab] using congrArg finProdFinEquiv.symm h')
        have hlt' : (finProdFinEquiv (a, b)).val < idx := by omega
        intro u hu
        cases h : C₁ a b with
        | none => simp [h] at hu
        | some w =>
          simp only [h, Option.map_some, Option.some.injEq] at hu
          subst hu
          rw [hint₂ w]
          exact hC₁ a b hlt' w h

/-- Multiply two `m × m` matrices of optional wires across the first `idx ≤ m * m` entries. -/
private theorem optMulMatStep {m g' : ℕ} (p' : Program (arithSignature K) (m * m) g')
    (A B : Matrix (Fin m) (Fin m) (Option (Wire (m * m) g'))) :
    ∀ idx : ℕ, idx ≤ m * m →
      ∃ (g'' : ℕ) (p'' : Program (arithSignature K) (m * m) g'')
        (liftW : Wire (m * m) g' → Wire (m * m) g'')
        (C : Matrix (Fin m) (Fin m) (Option (Wire (m * m) g''))),
        g'' ≤ g' + 2 * m * idx ∧
        p''.innerGates.card ≤ p'.innerGates.card + 2 * m * idx ∧
        (∀ w, p''.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (liftW w) =
          p'.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w) ∧
        (∀ w, wireInterval (rowBlock m) 1 p'' (liftW w) = wireInterval (rowBlock m) 1 p' w) ∧
        (∀ a b : Fin m, (finProdFinEquiv (a, b)).val < idx →
          evalOptNC p'' (C a b) = ∑ r : Fin m, evalOptNC p' (A a r) * evalOptNC p' (B r b)) ∧
        (∀ J₁ J₂ J, J₁.append? J₂ = some J → IsRegularProgram (rowBlock m) 1 p' →
          (∀ a b, OptHasInterval p' J₁ (A a b)) → (∀ a b, OptHasInterval p' J₂ (B a b)) →
          IsRegularProgram (rowBlock m) 1 p'' ∧
            ∀ a b, (finProdFinEquiv (a, b)).val < idx → OptHasInterval p'' J (C a b))
  | 0, _ =>
    ⟨g', p', id, fun _ _ ↦ none, by omega, by omega, fun _ ↦ rfl, fun _ ↦ rfl,
      fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ hp' _ _ ↦ ⟨hp', fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩⟩
  | idx + 1, hidx => by
    obtain ⟨g₁, p₁, lift₁, C₁, hg₁, hin₁, htr₁, hint₁, heval₁, hreg₁⟩ :=
      optMulMatStep p' A B idx (by omega)
    let ab := finProdFinEquiv.symm ⟨idx, hidx⟩
    obtain ⟨g₂, p₂, lift₂, c_ab, hg₂, hin₂, htr₂, hint₂, heval₂, hreg₂⟩ :=
      optDotStep p₁ (fun r ↦ Option.map lift₁ (A ab.1 r)) (fun r ↦ Option.map lift₁ (B r ab.2))
        m le_rfl
    let C₂ : Matrix (Fin m) (Fin m) (Option (Wire (m * m) g₂)) :=
      fun a b ↦ if (a, b) = ab then c_ab else Option.map lift₂ (C₁ a b)
    have hmul_bound1 : g₂ ≤ g' + 2 * m * (idx + 1) := by
      have : 2 * m * (idx + 1) = 2 * m * idx + 2 * m := by ring
      omega
    have hmul_bound2 : p₂.innerGates.card ≤ p'.innerGates.card + 2 * m * (idx + 1) := by
      have : 2 * m * (idx + 1) = 2 * m * idx + 2 * m := by ring
      omega
    refine ⟨g₂, p₂, lift₂ ∘ lift₁, C₂, hmul_bound1, hmul_bound2,
      fun w ↦ (htr₂ (lift₁ w)).trans (htr₁ w),
      fun w ↦ (hint₂ (lift₁ w)).trans (hint₁ w), ?_, ?_⟩
    · intro a b hlt
      by_cases hab : (a, b) = ab
      · obtain ⟨rfl, rfl⟩ : a = ab.1 ∧ b = ab.2 := Prod.mk.inj hab
        simp only [C₂, ite_eq_left rfl]
        have huniv : Finset.attachFin (Finset.range m) (fun _ h ↦ by
            exact Finset.mem_range.mp h) = Finset.univ := by
          ext r
          simp
        rw [heval₂, huniv]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hA : evalOptNC p₁ (Option.map lift₁ (A ab.1 r)) = evalOptNC p' (A ab.1 r) := by
          cases A ab.1 r with | none => rfl | some u => exact htr₁ u
        have hB : evalOptNC p₁ (Option.map lift₁ (B r ab.2)) = evalOptNC p' (B r ab.2) := by
          cases B r ab.2 with | none => rfl | some u => exact htr₁ u
        rw [hA, hB]
      · simp only [C₂, ite_eq_right hab]
        have hne_idx : (finProdFinEquiv (a, b)).val ≠ idx := fun h ↦ by
          have h' : finProdFinEquiv (a, b) = ⟨idx, hidx⟩ := Fin.ext h
          exact hab (by simpa [ab] using congrArg finProdFinEquiv.symm h')
        have hlt' : (finProdFinEquiv (a, b)).val < idx := by omega
        have hC : evalOptNC p₂ (Option.map lift₂ (C₁ a b)) = evalOptNC p₁ (C₁ a b) := by
          cases C₁ a b with | none => rfl | some u => exact htr₂ u
        rw [hC, heval₁ a b hlt']
    · intro J₁ J₂ J happ hp' hA hB
      obtain ⟨hp₁, hC₁⟩ := hreg₁ J₁ J₂ J happ hp' hA hB
      have hA₁ : ∀ r, OptHasInterval p₁ J₁ (Option.map lift₁ (A ab.1 r)) := by
        intro r u hu
        cases h : A ab.1 r with
        | none => simp [h] at hu
        | some w =>
          simp only [h, Option.map_some, Option.some.injEq] at hu
          subst hu
          rw [hint₁ w]
          exact hA ab.1 r w h
      have hB₁ : ∀ r, OptHasInterval p₁ J₂ (Option.map lift₁ (B r ab.2)) := by
        intro r u hu
        cases h : B r ab.2 with
        | none => simp [h] at hu
        | some w =>
          simp only [h, Option.map_some, Option.some.injEq] at hu
          subst hu
          rw [hint₁ w]
          exact hB r ab.2 w h
      obtain ⟨hp₂, hcab⟩ := hreg₂ J₁ J₂ J happ hp₁ hA₁ hB₁
      refine ⟨hp₂, fun a b hlt ↦ ?_⟩
      by_cases hab : (a, b) = ab
      · simp only [C₂, ite_eq_left hab]
        exact hcab
      · simp only [C₂, ite_eq_right hab]
        have hne_idx : (finProdFinEquiv (a, b)).val ≠ idx := fun h ↦ by
          have h' : finProdFinEquiv (a, b) = ⟨idx, hidx⟩ := Fin.ext h
          exact hab (by simpa [ab] using congrArg finProdFinEquiv.symm h')
        have hlt' : (finProdFinEquiv (a, b)).val < idx := by omega
        intro u hu
        cases h : C₁ a b with
        | none => simp [h] at hu
        | some w =>
          simp only [h, Option.map_some, Option.some.injEq] at hu
          subst hu
          rw [hint₂ w]
          exact hC₁ a b hlt' w h

/-- Core matrix-algebra simulation of a straight-line arithmetic program `p` over `asSubst K m hm`.
Simultaneously certifies exact noncommutative semantics, `size` and `innerSize` bounds, and
regular set-multilinear preservation under `RegInterval.half`. -/
private theorem simulateProgramMatrix {m g : ℕ} (hm : 0 < m)
    (p : Program (arithSignature K) ((2 * m) * (2 * m)) g) :
    ∃ (g' : ℕ) (p' : Program (arithSignature K) (m * m) g')
      (M : Wire ((2 * m) * (2 * m)) g → Matrix (Fin m) (Fin m) (Option (Wire (m * m) g'))),
      g' ≤ 2 * m ^ 3 * g + 1 ∧
      p'.innerGates.card ≤ 2 * m ^ 3 * p.innerGates.card ∧
      (∀ w a b, evalOptNC p' (M w a b) =
        p.trace (arithInterpretationWith K (algebraMap K _)) (asSubst K m hm) w a b) ∧
      (IsRegularProgram (rowBlock (2 * m)) 1 p →
        IsRegularProgram (rowBlock m) 1 p' ∧
          ∀ w I, wireInterval (rowBlock (2 * m)) 1 p w = some I →
            ∀ a b, OptHasInterval p' I.half (M w a b)) := by
  induction p with
  | empty =>
    let p₀ : Program (arithSignature K) (m * m) 1 := Program.empty.gate ⟨.const 1, Fin.elim0⟩
    let M₀ : Wire ((2 * m) * (2 * m)) 0 → Matrix (Fin m) (Fin m) (Option (Wire (m * m) 1))
      | .gate k => k.elim0
      | .input k => Matrix.of fun a b ↦
        let rc := finProdFinEquiv.symm k
        if hr : rc.1.val % 2 = 0 ∧ rc.2.val % 2 = 0 then
          if a = ⟨0, hm⟩ ∧ b = ⟨rc.2.val / 2, by omega⟩ then
            some (.input (finProdFinEquiv (⟨rc.1.val / 2, by omega⟩, ⟨rc.2.val / 2, by omega⟩)))
          else none
        else if hr' : rc.1.val % 2 = 1 ∧ rc.2.val % 2 = 1 then
          if a = ⟨rc.2.val / 2, by omega⟩ ∧ b = ⟨0, hm⟩ then
            some (.gate (Fin.last 0))
          else none
        else none
    refine ⟨1, p₀, M₀, by simp, ?_, ?_, ?_⟩
    · rw [card_innerGates_gate_const]
      simp [Program.innerGates]
    · intro w a b
      cases w with
      | gate k => exact k.elim0
      | input k =>
        simp only [M₀, Matrix.of_apply, Program.trace_input, asSubst]
        by_cases h1 : (finProdFinEquiv.symm k).1.val % 2 = 0 ∧
            (finProdFinEquiv.symm k).2.val % 2 = 0
        · rw [dite_eq_left h1, ite_eq_left h1]
          by_cases hab : a = ⟨0, hm⟩ ∧ b = ⟨(finProdFinEquiv.symm k).2.val / 2, by omega⟩
          · rw [ite_eq_left hab]
            rcases hab with ⟨rfl, rfl⟩
            simp [evalOptNC, Matrix.single]
          · rw [ite_eq_right hab]
            simp only [evalOptNC, Matrix.single, Matrix.of_apply]
            rw [ite_eq_right (fun h ↦ hab ⟨h.1.symm, h.2.symm⟩)]
        · rw [dite_eq_right h1, ite_eq_right h1]
          by_cases h2 : (finProdFinEquiv.symm k).1.val % 2 = 1 ∧
              (finProdFinEquiv.symm k).2.val % 2 = 1
          · rw [dite_eq_left h2, ite_eq_left h2]
            by_cases hab : a = ⟨(finProdFinEquiv.symm k).2.val / 2, by omega⟩ ∧ b = ⟨0, hm⟩
            · rw [ite_eq_left hab]
              rcases hab with ⟨rfl, rfl⟩
              simp only [evalOptNC, Matrix.single, Matrix.of_apply]
              rw [Program.trace_gateWire, Program.gateFunction_apply, Program.eval_gate_last]
              simp [Line.eval, arithInterpretationWith]
            · rw [ite_eq_right hab]
              simp only [evalOptNC, Matrix.single, Matrix.of_apply]
              rw [ite_eq_right (fun h ↦ hab ⟨h.1.symm, h.2.symm⟩)]
          · rw [dite_eq_right h2, ite_eq_right h2]
            simp [evalOptNC]
    · intro _
      refine ⟨?_, ?_⟩
      · exact isRegularProgram_gate_iff.mpr ⟨isRegularProgram_empty _ _, by simp⟩
      · intro w I hI a b u hu
        have h1symm : (1 : Equiv.Perm (Fin (2 * m))).symm = 1 := rfl
        have h1symm' : (1 : Equiv.Perm (Fin m)).symm = 1 := rfl
        cases w with
        | gate k => exact k.elim0
        | input k =>
          simp only [wireInterval_input, h1symm, Equiv.Perm.coe_one, id_eq,
            Option.some.injEq] at hI
          subst hI
          simp only [M₀, Matrix.of_apply] at hu
          by_cases h1 : (finProdFinEquiv.symm k).1.val % 2 = 0 ∧
              (finProdFinEquiv.symm k).2.val % 2 = 0
          · rw [dite_eq_left h1] at hu
            split_ifs at hu with hab
            · obtain rfl := Option.some.inj hu
              simp only [wireInterval_input, h1symm', Equiv.Perm.coe_one, id_eq,
                rowBlock_finProdFinEquiv, Option.some.injEq]
              let i : Fin m := ⟨(finProdFinEquiv.symm k).1.val / 2, by omega⟩
              have hrow : rowBlock (2 * m) k = ⟨2 * i.val, by omega⟩ := by
                have hrb : rowBlock (2 * m) k = (finProdFinEquiv.symm k).1 := by
                  conv_lhs => rw [← finProdFinEquiv.apply_symm_apply k]
                  exact rowBlock_finProdFinEquiv (2 * m) _ _
                rw [hrb]
                ext; dsimp only [i]; omega
              rw [hrow]
              exact (RegInterval.half_singleton_even i).symm
          · rw [dite_eq_right h1] at hu
            by_cases h2 : (finProdFinEquiv.symm k).1.val % 2 = 1 ∧
                (finProdFinEquiv.symm k).2.val % 2 = 1
            · rw [dite_eq_left h2] at hu
              split_ifs at hu with hab
              · obtain rfl := Option.some.inj hu
                rw [wireInterval_gate_last]
                simp only [regIntervalInterp_const, Option.some.injEq]
                let i : Fin m := ⟨(finProdFinEquiv.symm k).1.val / 2, by omega⟩
                have hrow : rowBlock (2 * m) k = ⟨2 * i.val + 1, by omega⟩ := by
                  have hrb : rowBlock (2 * m) k = (finProdFinEquiv.symm k).1 := by
                    conv_lhs => rw [← finProdFinEquiv.apply_symm_apply k]
                    exact rowBlock_finProdFinEquiv (2 * m) _ _
                  rw [hrb]
                  ext; dsimp only [i]; omega
                rw [hrow]
                exact (RegInterval.half_singleton_odd i).symm
            · rw [dite_eq_right h2] at hu
              nomatch hu
  | @gate g p line ih =>
    obtain ⟨g₁, p₁, M₁, hg₁, hin₁, htr₁, hreg₁⟩ := ih
    have hm1 : 1 ≤ m := hm
    have hm3 : 1 ≤ 2 * m ^ 3 := by
      have : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m hm1
      omega
    have hm2_le : m * m ≤ 2 * m ^ 3 := by nlinarith
    have h2m3 : 2 * m * (m * m) = 2 * m ^ 3 := by ring
    rcases line with ⟨op, wires⟩
    cases op with
    | const c =>
      have hw : wires = Fin.elim0 := funext fun i ↦ i.elim0
      subst hw
      let line' : Line (arithSignature K) (m * m) g₁ := ⟨.const c, Fin.elim0⟩
      let p₂ := p₁.gate line'
      let newMat : Matrix (Fin m) (Fin m) (Option (Wire (m * m) (g₁ + 1))) :=
        fun a b ↦ if a = b then some (.gate (Fin.last g₁)) else none
      let M₂ : Wire ((2 * m) * (2 * m)) (g + 1) →
          Matrix (Fin m) (Fin m) (Option (Wire (m * m) (g₁ + 1)))
        | .input k => fun a b ↦ Option.map Wire.castSucc (M₁ (.input k) a b)
        | .gate j => Fin.lastCases newMat
            (fun j' a b ↦ Option.map Wire.castSucc (M₁ (.gate j') a b)) j
      have hM₂_cast (w : Wire ((2 * m) * (2 * m)) g) (a b : Fin m) :
          M₂ w.castSucc a b = Option.map Wire.castSucc (M₁ w a b) := by
        cases w with
        | input k => rfl
        | gate j =>
          exact congrFun (congrFun (Fin.lastCases_castSucc
            (motive := fun _ ↦ Matrix (Fin m) (Fin m) (Option (Wire (m * m) (g₁ + 1)))) j) a) b
      have hM₂_last (a b : Fin m) : M₂ (.gate (Fin.last g)) a b = newMat a b :=
        congrFun (congrFun (Fin.lastCases_last
          (motive := fun _ ↦ Matrix (Fin m) (Fin m) (Option (Wire (m * m) (g₁ + 1))))) a) b
      refine ⟨g₁ + 1, p₂, M₂, by nlinarith, ?_, ?_, ?_⟩
      · rw [card_innerGates_gate_const, card_innerGates_gate_const]
        exact hin₁
      · intro w a b
        induction w using Wire.lastCases with
        | castSucc w =>
          rw [hM₂_cast, Program.trace_gate_castSucc]
          have hlift : evalOptNC p₂ (Option.map Wire.castSucc (M₁ w a b)) =
              evalOptNC p₁ (M₁ w a b) := by
            cases M₁ w a b with
            | none => rfl
            | some u => exact p₁.trace_gate_castSucc line' _ _ u
          rw [hlift, htr₁]
        | last =>
          rw [hM₂_last]
          have heval : (p.gate ⟨.const c, Fin.elim0⟩).trace
              (arithInterpretationWith K (algebraMap K _)) (asSubst K m hm) (.gate (Fin.last g)) =
              algebraMap K (Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m)))) c := by
            change (p.gate ⟨.const c, Fin.elim0⟩).eval _ _ (Fin.last g) = _
            rw [Program.eval_gate_last]
            rfl
          rw [heval]
          by_cases hab : a = b
          · subst hab
            have hconst_p₂ : p₂.trace (arithInterpretationWith K (algebraMap K _))
                (FreeAlgebra.ι K) (.gate (Fin.last g₁)) =
                algebraMap K (FreeAlgebra K (Fin (m * m))) c := by
              change (p₁.gate line').eval _ _ (Fin.last g₁) = _
              rw [Program.eval_gate_last]
              rfl
            simp only [newMat, ite_eq_left rfl, evalOptNC, hconst_p₂,
              Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply_eq, Pi.algebraMap_apply]
          · simp only [newMat, ite_eq_right hab, evalOptNC, Matrix.algebraMap_eq_diagonal,
              Matrix.diagonal_apply_ne _ hab]
      · intro hp_reg
        obtain ⟨hp_prev, _⟩ := isRegularProgram_gate_iff.mp hp_reg
        obtain ⟨hp₁_reg, hM₁_reg⟩ := hreg₁ hp_prev
        refine ⟨isRegularProgram_gate_iff.mpr ⟨hp₁_reg, by simp [line']⟩, ?_⟩
        intro w I hI a b u hu
        induction w using Wire.lastCases with
        | castSucc w =>
          rw [wireInterval_gate_castSucc] at hI
          rw [hM₂_cast] at hu
          cases hM1 : M₁ w a b with
          | none => simp [hM1] at hu
          | some u₁ =>
            simp only [hM1, Option.map_some, Option.some.injEq] at hu
            subst hu
            rw [wireInterval_gate_castSucc]
            exact hM₁_reg w I hI a b u₁ hM1
        | last =>
          rw [wireInterval_gate_last] at hI
          simp only [regIntervalInterp_const, Option.some.injEq] at hI
          subst hI
          rw [hM₂_last] at hu
          simp only [newMat] at hu
          split_ifs at hu with hab
          · obtain rfl := Option.some.inj hu
            rw [wireInterval_gate_last]
            simp [line']
    | add =>
      obtain ⟨g₂, p₂, liftW, C, hg₂, hin₂, htr₂, hint₂, heval₂, hreg₂⟩ :=
        optAddMatStep p₁ (M₁ (wires 0)) (M₁ (wires 1)) (m * m) le_rfl
      let M₂ : Wire ((2 * m) * (2 * m)) (g + 1) →
          Matrix (Fin m) (Fin m) (Option (Wire (m * m) g₂))
        | .input k => fun a b ↦ Option.map liftW (M₁ (.input k) a b)
        | .gate j => Fin.lastCases C
            (fun j' a b ↦ Option.map liftW (M₁ (.gate j') a b)) j
      have hM₂_cast (w : Wire ((2 * m) * (2 * m)) g) (a b : Fin m) :
          M₂ w.castSucc a b = Option.map liftW (M₁ w a b) := by
        cases w with
        | input k => rfl
        | gate j =>
          exact congrFun (congrFun (Fin.lastCases_castSucc
            (motive := fun _ ↦ Matrix (Fin m) (Fin m) (Option (Wire (m * m) g₂))) j) a) b
      have hM₂_last (a b : Fin m) : M₂ (.gate (Fin.last g)) a b = C a b :=
        congrFun (congrFun (Fin.lastCases_last
          (motive := fun _ ↦ Matrix (Fin m) (Fin m) (Option (Wire (m * m) g₂)))) a) b
      refine ⟨g₂, p₂, M₂, by nlinarith, by rw [card_innerGates_gate_add]; nlinarith, ?_, ?_⟩
      · intro w a b
        induction w using Wire.lastCases with
        | castSucc w =>
          rw [hM₂_cast, Program.trace_gate_castSucc]
          have hlift : evalOptNC p₂ (Option.map liftW (M₁ w a b)) = evalOptNC p₁ (M₁ w a b) := by
            cases M₁ w a b with | none => rfl | some u => exact htr₂ u
          rw [hlift, htr₁]
        | last =>
          rw [hM₂_last, heval₂ a b (finProdFinEquiv (a, b)).isLt, htr₁, htr₁]
          have hadd : (p.gate ⟨.add, wires⟩).trace
              (arithInterpretationWith K
                (algebraMap K (Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m))))))
              (asSubst K m hm) (.gate (Fin.last g)) =
              p.trace (arithInterpretationWith K
                (algebraMap K (Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m))))))
                (asSubst K m hm) (wires 0) +
              p.trace (arithInterpretationWith K
                (algebraMap K (Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m))))))
                (asSubst K m hm) (wires 1) := by
            change (p.gate ⟨.add, wires⟩).eval _ _ (Fin.last g) = _
            rw [Program.eval_gate_last]
            rfl
          rw [hadd]
          rfl
      · intro hp_reg
        obtain ⟨hp_prev, hlast_some⟩ := isRegularProgram_gate_iff.mp hp_reg
        obtain ⟨hp₁_reg, hM₁_reg⟩ := hreg₁ hp_prev
        cases h0 : wireInterval (rowBlock (2 * m)) 1 p (wires 0) with
        | none =>
          have := hp_prev.wire_isSome (wires 0)
          simp [h0] at this
        | some I₁ =>
          cases h1 : wireInterval (rowBlock (2 * m)) 1 p (wires 1) with
          | none =>
            have := hp_prev.wire_isSome (wires 1)
            simp [h1] at this
          | some I₂ =>
            have heqI : I₁ = I₂ := by
              simp only [regIntervalInterp_add, Function.comp_apply, h0, h1] at hlast_some
              split_ifs at hlast_some with heq
              · exact heq
              · simp at hlast_some
            subst heqI
            obtain ⟨hp₂_reg, hC_reg⟩ :=
              hreg₂ I₁.half hp₁_reg (hM₁_reg (wires 0) I₁ h0) (hM₁_reg (wires 1) I₁ h1)
            refine ⟨hp₂_reg, fun w I hI a b ↦ ?_⟩
            induction w using Wire.lastCases with
            | castSucc w =>
              rw [wireInterval_gate_castSucc] at hI
              rw [hM₂_cast]
              intro u hu
              cases hM1 : M₁ w a b with
              | none => simp [hM1] at hu
              | some u' =>
                simp only [hM1, Option.map_some, Option.some.injEq] at hu
                subst hu
                rw [hint₂ u']
                exact hM₁_reg w I hI a b u' hM1
            | last =>
              rw [wireInterval_gate_last] at hI
              simp only [regIntervalInterp_add, Function.comp_apply, h0, h1, ↓reduceIte,
                Option.some.injEq] at hI
              subst hI
              rw [hM₂_last]
              exact hC_reg a b (finProdFinEquiv (a, b)).isLt
    | mul =>
      obtain ⟨g₂, p₂, liftW, C, hg₂, hin₂, htr₂, hint₂, heval₂, hreg₂⟩ :=
        optMulMatStep p₁ (M₁ (wires 0)) (M₁ (wires 1)) (m * m) le_rfl
      let M₂ : Wire ((2 * m) * (2 * m)) (g + 1) →
          Matrix (Fin m) (Fin m) (Option (Wire (m * m) g₂))
        | .input k => fun a b ↦ Option.map liftW (M₁ (.input k) a b)
        | .gate j => Fin.lastCases C
            (fun j' a b ↦ Option.map liftW (M₁ (.gate j') a b)) j
      have hM₂_cast (w : Wire ((2 * m) * (2 * m)) g) (a b : Fin m) :
          M₂ w.castSucc a b = Option.map liftW (M₁ w a b) := by
        cases w with
        | input k => rfl
        | gate j =>
          exact congrFun (congrFun (Fin.lastCases_castSucc
            (motive := fun _ ↦ Matrix (Fin m) (Fin m) (Option (Wire (m * m) g₂))) j) a) b
      have hM₂_last (a b : Fin m) : M₂ (.gate (Fin.last g)) a b = C a b :=
        congrFun (congrFun (Fin.lastCases_last
          (motive := fun _ ↦ Matrix (Fin m) (Fin m) (Option (Wire (m * m) g₂)))) a) b
      refine ⟨g₂, p₂, M₂, by nlinarith, by rw [card_innerGates_gate_mul]; nlinarith, ?_, ?_⟩
      · intro w a b
        induction w using Wire.lastCases with
        | castSucc w =>
          rw [hM₂_cast, Program.trace_gate_castSucc]
          have hlift : evalOptNC p₂ (Option.map liftW (M₁ w a b)) = evalOptNC p₁ (M₁ w a b) := by
            cases M₁ w a b with | none => rfl | some u => exact htr₂ u
          rw [hlift, htr₁]
        | last =>
          rw [hM₂_last, heval₂ a b (finProdFinEquiv (a, b)).isLt]
          have hmul : (p.gate ⟨.mul, wires⟩).trace
              (arithInterpretationWith K
                (algebraMap K (Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m))))))
              (asSubst K m hm) (.gate (Fin.last g)) =
              p.trace (arithInterpretationWith K
                (algebraMap K (Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m))))))
                (asSubst K m hm) (wires 0) *
              p.trace (arithInterpretationWith K
                (algebraMap K (Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m))))))
                (asSubst K m hm) (wires 1) := by
            change (p.gate ⟨.mul, wires⟩).eval _ _ (Fin.last g) = _
            rw [Program.eval_gate_last]
            rfl
          rw [hmul, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun r _ ↦ by rw [htr₁, htr₁]
      · intro hp_reg
        obtain ⟨hp_prev, hlast_some⟩ := isRegularProgram_gate_iff.mp hp_reg
        obtain ⟨hp₁_reg, hM₁_reg⟩ := hreg₁ hp_prev
        cases h0 : wireInterval (rowBlock (2 * m)) 1 p (wires 0) with
        | none =>
          have := hp_prev.wire_isSome (wires 0)
          simp [h0] at this
        | some I₁ =>
          cases h1 : wireInterval (rowBlock (2 * m)) 1 p (wires 1) with
          | none =>
            have := hp_prev.wire_isSome (wires 1)
            simp [h1] at this
          | some I₂ =>
            cases happ : I₁.append? I₂ with
            | none =>
              simp only [regIntervalInterp_mul, Function.comp_apply, h0, h1, happ] at hlast_some
              simp at hlast_some
            | some I₀ =>
              obtain ⟨hp₂_reg, hC_reg⟩ :=
                hreg₂ I₁.half I₂.half I₀.half (RegInterval.half_append? happ) hp₁_reg
                  (hM₁_reg (wires 0) I₁ h0) (hM₁_reg (wires 1) I₂ h1)
              refine ⟨hp₂_reg, fun w I hI a b ↦ ?_⟩
              induction w using Wire.lastCases with
              | castSucc w =>
                rw [wireInterval_gate_castSucc] at hI
                rw [hM₂_cast]
                intro u hu
                cases hM1 : M₁ w a b with
                | none => simp [hM1] at hu
                | some u' =>
                  simp only [hM1, Option.map_some, Option.some.injEq] at hu
                  subst hu
                  rw [hint₂ u']
                  exact hM₁_reg w I hI a b u' hM1
              | last =>
                rw [wireInterval_gate_last] at hI
                simp only [regIntervalInterp_mul, Function.comp_apply, h0, h1, happ,
                  Option.some.injEq] at hI
                subst hI
                rw [hM₂_last]
                exact hC_reg a b (finProdFinEquiv (a, b)).isLt

/-- Build a regular set-multilinear wire computing `0` on the prefix interval `[0, k)` (`k ≤ m`),
extending `p'` by `k + 1` gates (`k` inner gates). -/
private theorem appendZeroPrefix {m : ℕ} (hm : 0 < m) :
    ∀ (k : ℕ) (hk : k ≤ m) {g' : ℕ} (p' : Program (arithSignature K) (m * m) g'),
      ∃ (g'' : ℕ) (p'' : Program (arithSignature K) (m * m) g'') (w : Wire (m * m) g''),
        g'' = g' + k + 1 ∧
        p''.innerGates.card = p'.innerGates.card + k ∧
        p''.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w = 0 ∧
        (IsRegularProgram (rowBlock m) 1 p' →
          IsRegularProgram (rowBlock m) 1 p'' ∧
            wireInterval (rowBlock m) 1 p'' w =
              some (if h : 0 < k then .range 0 k h hk else .empty))
  | 0, _, g', p' => by
    let p'' := p'.gate ⟨.const 0, Fin.elim0⟩
    refine ⟨g' + 1, p'', .gate (Fin.last g'), by omega, card_innerGates_gate_const p' 0, ?_, ?_⟩
    · change (p'.gate _).eval _ _ (Fin.last g') = 0
      rw [Program.eval_gate_last]
      simp [Line.eval, arithInterpretationWith]
    · intro hp'
      refine ⟨isRegularProgram_gate_iff.mpr ⟨hp', by simp⟩, ?_⟩
      rw [wireInterval_gate_last]
      simp
  | k + 1, hk, g', p' => by
    obtain ⟨g₁, p₁, w₁, hg₁, hin₁, heval₁, hreg₁⟩ := appendZeroPrefix hm k (by omega) p'
    let inp : Wire (m * m) g₁ := .input (finProdFinEquiv (⟨k, hk⟩, ⟨0, hm⟩))
    let line : Line (arithSignature K) (m * m) g₁ := ⟨.mul, fun i ↦ if i = 0 then w₁ else inp⟩
    refine ⟨g₁ + 1, p₁.gate line, .gate (Fin.last g₁), by omega,
      by rw [card_innerGates_gate_mul, hin₁]; omega, ?_, ?_⟩
    · change (p₁.gate line).eval _ _ (Fin.last g₁) = 0
      rw [Program.eval_gate_last]
      change p₁.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w₁ *
        p₁.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) inp = 0
      rw [heval₁, zero_mul]
    · intro hp'
      obtain ⟨hp₁, hw₁⟩ := hreg₁ hp'
      have h1symm : (1 : Equiv.Perm (Fin m)).symm = 1 := rfl
      have hinp : wireInterval (rowBlock m) 1 p₁ inp =
          some (RegInterval.singleton ⟨k, hk⟩) := by
        simp [inp, wireInterval_input, h1symm]
      have happ : (if h : 0 < k then RegInterval.range 0 k h (by omega) else .empty).append?
          (RegInterval.singleton ⟨k, hk⟩) =
          some (.range 0 (k + 1) (Nat.zero_lt_succ k) hk) := by
        split_ifs with h0
        · rw [RegInterval.singleton_eq, RegInterval.append?_range, dite_eq_left rfl]
        · have hk0 : k = 0 := by omega
          subst hk0
          simp [RegInterval.singleton_eq]
      have hlast : regIntervalInterp K m line.op (wireInterval (rowBlock m) 1 p₁ ∘ line.wires) =
          some (.range 0 (k + 1) (Nat.zero_lt_succ k) hk) := by
        simp [line, hw₁, hinp, happ]
      refine ⟨isRegularProgram_gate_iff.mpr ⟨hp₁, by rw [hlast]; rfl⟩, ?_⟩
      rw [wireInterval_gate_last, hlast, dite_eq_left (Nat.zero_lt_succ k)]

/-- **Theorem 10 of Arvind–Srinivasan [AS10]** (`main.tex:243-245`): for every `n : ℕ` and every
noncommutative arithmetic circuit `c` of size `s` computing the Cayley determinant
`cayleyDet K (2 * n)`, there exists a noncommutative arithmetic circuit `c'` of size at most
`2 * n ^ 3 * s + 2` (and `innerSize ≤ 2 * n ^ 3 * c.innerSize`) computing the Cayley permanent
`cayleyPerm K n`. -/
theorem arvind_srinivasan_theorem10 {n : ℕ} (c : Circuit (arithSignature K) ((2 * n) * (2 * n)) 1)
    (hc : c.noncommPolynomial 0 = cayleyDet K (2 * n)) :
    ∃ c' : Circuit (arithSignature K) (n * n) 1,
      c'.noncommPolynomial 0 = cayleyPerm K n ∧
      c'.size ≤ 2 * n ^ 3 * c.size + 2 ∧
      c'.innerSize ≤ 2 * n ^ 3 * c.innerSize := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let p₀ : Program (arithSignature K) (0 * 0) 1 := Program.empty.gate ⟨.const 1, Fin.elim0⟩
    let c' : Circuit (arithSignature K) (0 * 0) 1 := ⟨p₀, fun _ ↦ .gate (Fin.last 0)⟩
    refine ⟨c', ?_, by simp [c'], ?_⟩
    · rw [Circuit.noncommPolynomial_eq_eval, Circuit.eval, cayleyPerm_zero]
      simp only [c', p₀, Function.comp_apply]
      rw [Program.trace_gateWire, Program.gateFunction_apply, Program.eval_gate_last]
      simp [Line.eval, arithInterpretationWith]
    · change p₀.innerGates.card ≤ _
      rw [card_innerGates_gate_const]
      simp [Program.innerGates]
  · obtain ⟨g', p', M, hg', hin', htr', _⟩ := simulateProgramMatrix (K := K) hn c.program
    have h00 : evalOptNC p' (M (c.outputs 0) ⟨0, hn⟩ ⟨0, hn⟩) = cayleyPerm K n := by
      rw [htr' (c.outputs 0) ⟨0, hn⟩ ⟨0, hn⟩]
      have hlift := c.lift_noncommPolynomial (asSubst K n hn) 0
      change c.eval (arithInterpretationWith K (algebraMap K _)) (asSubst K n hn)
        0 ⟨0, hn⟩ ⟨0, hn⟩ = _
      rw [← hlift, hc, lift_asSubst_cayleyDet]
      simp [Matrix.single]
    cases hout : M (c.outputs 0) ⟨0, hn⟩ ⟨0, hn⟩ with
    | some w =>
      refine ⟨⟨p', fun _ ↦ w⟩, ?_, by change g' ≤ _; omega, hin'⟩
      rw [Circuit.noncommPolynomial_eq_eval]
      simpa [evalOptNC, hout, Circuit.eval] using h00
    | none =>
      let p'' := p'.gate ⟨.const 0, Fin.elim0⟩
      refine ⟨⟨p'', fun _ ↦ .gate (Fin.last g')⟩, ?_, by change g' + 1 ≤ _; omega, ?_⟩
      · have hzero : cayleyPerm K n = 0 := by simpa [evalOptNC, hout] using h00.symm
        rw [Circuit.noncommPolynomial_eq_eval, hzero]
        change (p'.gate ⟨.const (0 : K), Fin.elim0⟩).eval _ _ (Fin.last g') = 0
        rw [Program.eval_gate_last]
        simp [Line.eval, arithInterpretationWith]
      · change p''.innerGates.card ≤ _
        rw [card_innerGates_gate_const]
        exact hin'

/-- **Regular set-multilinear refinement of [AS10] Theorem 10**: if `c` is a regular
set-multilinear circuit w.r.t. the identity ordering `1 ∈ S_{2n}` computing the commutative
determinant `DET_{2n}`, then there exists a regular set-multilinear circuit `c'` w.r.t.
`1 ∈ S_n` computing both `cayleyPerm K n` and the commutative permanent `PERM_n`, with
`c'.size ≤ 2 * n ^ 3 * c.size + n + 2` and `c'.innerSize ≤ 2 * n ^ 3 * c.innerSize + n`. -/
theorem regular_cayleyDet_to_cayleyPerm {n : ℕ}
    (c : Circuit (arithSignature K) ((2 * n) * (2 * n)) 1)
    (hreg : IsRegularSetMultilinear (rowBlock (2 * n)) 1 c)
    (hdet : c.polynomial 0 = (genericMatrix K (2 * n)).det) :
    ∃ c' : Circuit (arithSignature K) (n * n) 1,
      IsRegularSetMultilinear (rowBlock n) 1 c' ∧
      c'.noncommPolynomial 0 = cayleyPerm K n ∧
      c'.polynomial 0 = (genericMatrix K n).permanent ∧
      c'.size ≤ 2 * n ^ 3 * c.size + n + 2 ∧
      c'.innerSize ≤ 2 * n ^ 3 * c.innerSize + n := by
  have hc_nc : c.noncommPolynomial 0 = cayleyDet K (2 * n) :=
    hreg.noncommPolynomial_eq_cayleyDet hdet
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let p₀ : Program (arithSignature K) (0 * 0) 1 := Program.empty.gate ⟨.const 1, Fin.elim0⟩
    let c' : Circuit (arithSignature K) (0 * 0) 1 := ⟨p₀, fun _ ↦ .gate (Fin.last 0)⟩
    have hnc : c'.noncommPolynomial 0 = cayleyPerm K 0 := by
      rw [Circuit.noncommPolynomial_eq_eval, Circuit.eval, cayleyPerm_zero]
      simp only [c', p₀, Function.comp_apply]
      rw [Program.trace_gateWire, Program.gateFunction_apply, Program.eval_gate_last]
      simp [Line.eval, arithInterpretationWith]
    have hpoly : c'.polynomial 0 = (genericMatrix K 0).permanent := by
      rw [← c'.lift_X_noncommPolynomial, hnc, lift_X_cayleyPerm]
    refine ⟨c', ?_, hnc, hpoly, by simp [c'], ?_⟩
    · refine ⟨isRegularProgram_gate_iff.mpr ⟨isRegularProgram_empty _ _, by simp⟩, ?_⟩
      change wireInterval (rowBlock 0) 1 p₀ (.gate (Fin.last 0)) = _
      rw [wireInterval_gate_last]
      simp
    · change p₀.innerGates.card ≤ _
      rw [card_innerGates_gate_const]
      simp [Program.innerGates]
  · obtain ⟨g', p', M, hg', hin', htr', hreg'⟩ := simulateProgramMatrix (K := K) hn c.program
    obtain ⟨hp'_reg, hM_int⟩ := hreg' hreg.1
    have h00 : evalOptNC p' (M (c.outputs 0) ⟨0, hn⟩ ⟨0, hn⟩) = cayleyPerm K n := by
      rw [htr' (c.outputs 0) ⟨0, hn⟩ ⟨0, hn⟩]
      have hlift := c.lift_noncommPolynomial (asSubst K n hn) 0
      change c.eval (arithInterpretationWith K (algebraMap K _)) (asSubst K n hn)
        0 ⟨0, hn⟩ ⟨0, hn⟩ = _
      rw [← hlift, hc_nc, lift_asSubst_cayleyDet]
      simp [Matrix.single]
    cases hout : M (c.outputs 0) ⟨0, hn⟩ ⟨0, hn⟩ with
    | some w =>
      let c' : Circuit (arithSignature K) (n * n) 1 := ⟨p', fun _ ↦ w⟩
      have hnc : c'.noncommPolynomial 0 = cayleyPerm K n := by
        rw [Circuit.noncommPolynomial_eq_eval]
        simpa [c', evalOptNC, hout, Circuit.eval] using h00
      have hpoly : c'.polynomial 0 = (genericMatrix K n).permanent := by
        rw [← c'.lift_X_noncommPolynomial, hnc, lift_X_cayleyPerm]
      have hw_int : wireInterval (rowBlock n) 1 p' w = some (RegInterval.full n) := by
        have h := hM_int (c.outputs 0) (RegInterval.full (2 * n)) hreg.2 ⟨0, hn⟩ ⟨0, hn⟩ w hout
        rwa [RegInterval.half_full] at h
      refine ⟨c', ⟨hp'_reg, hw_int⟩, hnc, hpoly, by change g' ≤ _; omega,
        by change p'.innerGates.card ≤ 2 * n ^ 3 * c.program.innerGates.card + n; omega⟩
    | none =>
      obtain ⟨g'', p'', w, hg'', hin'', heval0, hreg''⟩ := appendZeroPrefix (K := K) hn n le_rfl p'
      obtain ⟨hp''_reg, hw_int⟩ := hreg'' hp'_reg
      let c' : Circuit (arithSignature K) (n * n) 1 := ⟨p'', fun _ ↦ w⟩
      have hzero : cayleyPerm K n = 0 := by simpa [evalOptNC, hout] using h00.symm
      have hnc : c'.noncommPolynomial 0 = cayleyPerm K n := by
        rw [Circuit.noncommPolynomial_eq_eval, hzero]
        exact heval0
      have hpoly : c'.polynomial 0 = (genericMatrix K n).permanent := by
        rw [← c'.lift_X_noncommPolynomial, hnc, lift_X_cayleyPerm]
      have hw_full : wireInterval (rowBlock n) 1 p'' w = some (RegInterval.full n) := by
        rw [RegInterval.full_of_pos hn]
        simpa [hn] using hw_int
      refine ⟨c', ⟨hp''_reg, hw_full⟩, hnc, hpoly, by change g'' ≤ _; omega,
        by change p''.innerGates.card ≤ 2 * n ^ 3 * c.program.innerGates.card + n; omega⟩

end MatrixSim

end Papers.arxiv_2109_10094

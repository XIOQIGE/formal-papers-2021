module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ualbai Umirbaev, Viktor Zhelyabin, "On the
   solvability of graded Novikov algebras", arXiv:2103.07464, https://arxiv.org/abs/2103.07464.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Finite.Perm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.Algebra.NonAssoc.Series
public import Papers.arxiv_2103_07464.Defs
public import Papers.arxiv_2103_07464.GradedSolvability
public import Papers.arxiv_2103_07464.ScalarExtension

/-!
# Solvability of Left Novikov Algebras under Finite Solvable Automorphism Groups

This module formalizes the prime-order eigenspace grading and main automorphism solvability
results in Section 6 (`main.tex:688-737`) of Ualbai Umirbaev and Viktor Zhelyabin, *On the
solvability of graded Novikov algebras* (`arXiv:2103.07464`), building on Lemma 9 (``)
and the scalar-extension API from `Papers.arxiv_2103_07464.ScalarExtension`:

- **Prime-order cyclic eigenspace grading** (`isSolvable_of_prime_cyclic_aut`): an automorphism
  `φ` of prime order `p` (`char L ≠ p`) decomposes a left Novikov algebra over an algebraically
  closed field `L` into a `ℤ/pℤ`-graded sum of eigenspaces with `0`-component equal to the
  fixed-point subalgebra.
- **Corollary 5** (``, `isSolvable_of_finite_abelian_aut`): if `G` is a finite abelian
  group of automorphisms of a left Novikov algebra `N` over a field `K` with `char K ∤ |G|` and
  `N^G` is solvable, then `N` is solvable.
- **Theorem 3** (``, `isSolvable_of_finite_solvable_aut`): if `G` is a finite solvable
  group of automorphisms of a left Novikov algebra `N` over a field `K` with `char K ∤ |G|` and
  `N^G` is solvable, then `N` is solvable.
- **Non-degenerate witness** (`witness_theorem3_isSolvable_of_finite_solvable_aut`): explicit
  realization on `G = Equiv.Perm (Fin 3)` acting non-trivially on the non-commutative
  2-dimensional left Novikov `ℚ`-algebra `LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul ℚ)`.
-/

public section

namespace Papers.arxiv_2103_07464

open NonAssocAlgebra LeftNovikovRing
open scoped TensorProduct TensorExt NonUnitalAlgEquiv
open Polynomial

/-! ### 1. Prime-Order Automorphism Eigenspace Grading over an Algebraically Closed Field -/

section PrimeOrderEigenspace

variable {L M : Type*} [Field L] [IsAlgClosed L]
  [LeftNovikovRing M] [LeftNovikovAlgebra L M]

private theorem exists_isPrimitiveRoot_of_prime {p : ℕ} (hp : p.Prime) (hpL : (p : L) ≠ 0) :
    ∃ ζ : L, IsPrimitiveRoot ζ p := by
  let f : L[X] := ∑ i ∈ Finset.range p, X ^ i
  have hp2 : 2 ≤ p := hp.two_le
  have hdeg : f.degree = ((p - 1 : ℕ) : WithBot ℕ) := by
    apply le_antisymm
    · refine (Polynomial.degree_sum_le (Finset.range p) (fun i : ℕ ↦ (X : L[X]) ^ i)).trans ?_
      refine Finset.sup_le fun i hi ↦ ?_
      exact (Polynomial.degree_X_pow_le i).trans
        (WithBot.coe_le_coe.mpr (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)))
    · refine Polynomial.le_degree_of_ne_zero ?_
      change Polynomial.lcoeff L (p - 1) (∑ i ∈ Finset.range p, X ^ i) ≠ 0
      rw [map_sum]
      have hcoeff : ∀ i ∈ Finset.range p, Polynomial.lcoeff L (p - 1) ((X : L[X]) ^ i) =
          if i = p - 1 then 1 else 0 := fun i _ ↦ by
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
        by_cases hi : i = p - 1 <;> simp [hi, eq_comm]
      rw [Finset.sum_congr rfl hcoeff, Finset.sum_ite_eq' (Finset.range p) (p - 1),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_range.mpr (by omega))))]
      exact one_ne_zero
  have hdeg0 : f.degree ≠ 0 := by
    rw [hdeg]; intro h0; have : p - 1 = 0 := WithBot.coe_inj.mp h0; omega
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root f hdeg0
  rw [Polynomial.IsRoot.def] at hζ
  change Polynomial.evalRingHom ζ (∑ i ∈ Finset.range p, X ^ i) = 0 at hζ
  rw [map_sum] at hζ
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X] at hζ
  have hζp : ζ ^ p = 1 := by
    have hg := geom_sum_mul ζ p
    rw [hζ, zero_mul] at hg
    exact sub_eq_zero.mp hg.symm
  have hζ1 : ζ ≠ 1 := by
    intro h1; rw [h1] at hζ
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hζ
    exact hpL hζ
  refine ⟨ζ, ?_⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨hζp, fun l hl ↦ ?_⟩
  rcases hp.eq_one_or_self_of_dvd (orderOf ζ) (orderOf_dvd_of_pow_eq_one hζp) with h1 | hp_eq
  · exact False.elim (hζ1 (orderOf_eq_one_iff.mp h1))
  · exact hp_eq ▸ orderOf_dvd_of_pow_eq_one hl

private def autLinearMap (φ : M ≃ₙₐ[L] M) : M →ₗ[L] M where
  toFun := φ
  map_add' := map_add φ
  map_smul' := map_smul φ

private def autEigenspace (p : ℕ) (φ : M ≃ₙₐ[L] M) (ζ : L) (i : ZMod p) : Submodule L M :=
  LinearMap.ker (autLinearMap φ - (ζ ^ i.val) • LinearMap.id)

omit [IsAlgClosed L] in
private theorem mem_autEigenspace_iff (p : ℕ) (φ : M ≃ₙₐ[L] M) (ζ : L) (i : ZMod p) (x : M) :
    x ∈ autEigenspace p φ ζ i ↔ φ x = (ζ ^ i.val) • x := by
  simp [autEigenspace, autLinearMap, sub_eq_zero]

omit [IsAlgClosed L] in
private theorem autEigenspace_mul_mem (p : ℕ) [NeZero p] (φ : M ≃ₙₐ[L] M)
    {ζ : L} (hζp : ζ ^ p = 1) {i j : ZMod p} {x y : M}
    (hx : x ∈ autEigenspace p φ ζ i) (hy : y ∈ autEigenspace p φ ζ j) :
    x * y ∈ autEigenspace p φ ζ (i + j) := by
  rw [mem_autEigenspace_iff] at hx hy ⊢
  rw [map_mul, hx, hy, smul_mul_smul_comm, ← pow_add, ZMod.val_add]
  have hpow : ζ ^ ((i.val + j.val) % p) = ζ ^ (i.val + j.val) := by
    conv_rhs => rw [← Nat.mod_add_div (i.val + j.val) p]
    rw [pow_add, pow_mul, hζp, one_pow, mul_one]
  exact congrArg (· • (x * y)) hpow.symm

private noncomputable def eigenspaceProj (p : ℕ) (φ : M ≃ₙₐ[L] M) (ζ : L)
    (i : ZMod p) : M →ₗ[L] M :=
  (p : L)⁻¹ • ∑ k ∈ Finset.range p, (ζ ^ (i.val * k))⁻¹ • (autLinearMap φ ^ k)

omit [IsAlgClosed L] in
private theorem eigenspaceProj_mem (p : ℕ) [NeZero p] (φ : M ≃ₙₐ[L] M)
    {ζ : L} (hζp : ζ ^ p = 1) (hφp : φ ^ p = 1) (i : ZMod p) (x : M) :
    eigenspaceProj p φ ζ i x ∈ autEigenspace p φ ζ i := by
  rw [mem_autEigenspace_iff]
  have hζ_ne : ζ ≠ 0 := fun h0 ↦
    zero_ne_one (by rw [h0, zero_pow (NeZero.ne p)] at hζp; exact hζp)
  have hφp_apply : (autLinearMap φ ^ p) x = x := by
    have : ∀ k : ℕ, (autLinearMap φ ^ k) x = (φ ^ k) x := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih]
        change φ ((φ ^ k) x) = (φ ^ (k + 1)) x
        rw [← NonUnitalAlgEquiv.mul_apply, ← pow_succ']
    rw [this p, hφp]; rfl
  have hφ_pow_succ : ∀ k : ℕ, φ ((autLinearMap φ ^ k) x) = (autLinearMap φ ^ (k + 1)) x :=
    fun k ↦ by rw [pow_succ']; rfl
  simp only [eigenspaceProj, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
    map_sum, hφ_pow_succ]
  rw [smul_comm]
  congr 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  rw [Finset.sum_range_succ, Finset.sum_range_succ', hφp_apply, pow_zero, one_apply_eq_self]
  have hterm_last : (ζ ^ (i.val * m))⁻¹ • x = ζ ^ i.val • ((ζ ^ (i.val * 0))⁻¹ • x) := by
    simp only [mul_zero, pow_zero, inv_one, one_smul]
    have hpow : ζ ^ (i.val * m) * ζ ^ i.val = 1 := by
      calc ζ ^ (i.val * m) * ζ ^ i.val = ζ ^ (i.val * (m + 1)) := by rw [← pow_add]; ring_nf
        _ = (ζ ^ (m + 1)) ^ i.val := pow_mul' ζ i.val (m + 1)
        _ = 1 := by rw [hζp, one_pow]
    exact congrArg (· • x) (inv_eq_of_mul_eq_one_right hpow)
  rw [hterm_last, smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul]; congr 1
  have hsplit : ζ ^ (i.val * k) * ζ ^ i.val = ζ ^ (i.val * (k + 1)) := by
    rw [← pow_add]; ring_nf
  rw [← hsplit, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hζ_ne), one_mul]

omit [IsAlgClosed L] in
private theorem sum_eigenspaceProj (p : ℕ) [NeZero p] (φ : M ≃ₙₐ[L] M)
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (hpL : (p : L) ≠ 0) (x : M) :
    ∑ i : ZMod p, eigenspaceProj p φ ζ i x = x := by
  simp only [eigenspaceProj, LinearMap.smul_apply, LinearMap.sum_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  rw [Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp only [zero_add, mul_zero, pow_zero, inv_one, one_smul, Finset.sum_const,
      Finset.card_univ, ZMod.card, one_apply_eq_self]
    rw [← Nat.cast_smul_eq_nsmul L, smul_smul, inv_mul_cancel₀ hpL, one_smul]
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [← Finset.sum_smul]
    have hsum_zero : ∑ i : ZMod m.succ, (ζ ^ (i.val * (k + 1)))⁻¹ = 0 := by
      let r : L := (ζ ^ (k + 1))⁻¹
      have hrp : r ^ m.succ = 1 := by
        dsimp [r]; rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
      have hr1 : r ≠ 1 := fun h1 ↦ Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k)
        (Nat.succ_lt_succ hk) (hζ.dvd_of_pow_eq_one (k + 1) (inv_eq_one.mp h1))
      have hreindex : ∑ i : ZMod m.succ, (ζ ^ (i.val * (k + 1)))⁻¹ =
          ∑ j ∈ Finset.range m.succ, r ^ j := by
        refine Finset.sum_nbij (fun i : ZMod m.succ ↦ i.val)
          (fun i _ ↦ Finset.mem_range.mpr (ZMod.val_lt i))
          (fun _ _ _ _ h ↦ ZMod.val_injective m.succ h)
          (fun j hj ↦ ⟨(j : ZMod m.succ), Finset.mem_univ _,
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
          (fun i _ ↦ by dsimp [r]; rw [inv_pow, ← pow_mul, mul_comm])
      rw [hreindex]
      have hg := geom_sum_mul r m.succ
      rw [hrp, sub_self] at hg
      exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hr1)
    rw [hsum_zero, zero_smul]

omit [IsAlgClosed L] in
private theorem eigenspaceProj_of_mem (p : ℕ) [NeZero p] (φ : M ≃ₙₐ[L] M)
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (hpL : (p : L) ≠ 0) {i j : ZMod p}
    {y : M} (hy : y ∈ autEigenspace p φ ζ j) :
    eigenspaceProj p φ ζ i y = if i = j then y else 0 := by
  rw [mem_autEigenspace_iff] at hy
  have hpow_y : ∀ k : ℕ, (autLinearMap φ ^ k) y = (ζ ^ (j.val * k)) • y := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      change φ ((ζ ^ (j.val * k)) • y) = (ζ ^ (j.val * (k + 1))) • y
      rw [map_smul, hy, smul_smul, ← pow_add]; congr 1
  simp only [eigenspaceProj, LinearMap.smul_apply, LinearMap.sum_apply, hpow_y, smul_smul]
  rw [← Finset.sum_smul, smul_smul]
  split_ifs with hij
  · subst hij
    have h1 : ∀ k ∈ Finset.range p, (ζ ^ (i.val * k))⁻¹ * ζ ^ (i.val * k) = 1 :=
      fun k _ ↦ inv_mul_cancel₀ (pow_ne_zero _ (hζ.ne_zero (NeZero.ne p)))
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hpL, one_smul]
  · let r : L := (ζ ^ i.val)⁻¹ * ζ ^ j.val
    have hrp : r ^ p = 1 := by
      calc r ^ p = ((ζ ^ p) ^ i.val)⁻¹ * (ζ ^ p) ^ j.val := by
            dsimp [r]
            rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm i.val p, mul_comm j.val p,
              pow_mul, pow_mul]
        _ = 1 := by simp only [hζ.pow_eq_one, one_pow, inv_one, one_mul]
    have hr1 : r ≠ 1 := by
      intro h1
      have heq : ζ ^ j.val = ζ ^ i.val := by
        have := congrArg (ζ ^ i.val * ·) h1
        dsimp [r] at this
        rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hζ.ne_zero (NeZero.ne p))),
          one_mul, mul_one] at this
      exact hij (ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt j) (ZMod.val_lt i) heq).symm)
    have hsum : ∑ k ∈ Finset.range p, (ζ ^ (i.val * k))⁻¹ * ζ ^ (j.val * k) =
        ∑ k ∈ Finset.range p, r ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp [r]; rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul]
    rw [hsum]
    have hg := geom_sum_mul r p
    rw [hrp, sub_self] at hg
    rw [(mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hr1), mul_zero, zero_smul]

private theorem isSolvable_of_prime_cyclic_aut {p : ℕ} (hp : p.Prime) (hpL : (p : L) ≠ 0)
    {G : Type*} [Group G] (ρ : G →* (M ≃ₙₐ[L] M)) (g₀ : G)
    (hgen : Subgroup.zpowers g₀ = ⊤) (hord : orderOf g₀ = p)
    (hfix : NonAssocAlgebra.IsSolvable L (fixedSubalgebra L ρ)) :
    NonAssocAlgebra.IsSolvable L M := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_prime (L := L) hp hpL
  let φ := ρ g₀
  have hφp : φ ^ p = 1 := by
    dsimp [φ]; rw [← map_pow, ← hord, pow_orderOf_eq_one, map_one]
  have : SetLike.GradedMul (autEigenspace p φ ζ) :=
    { mul_mem := fun {_ _ _ _} hx hy ↦ autEigenspace_mul_mem p φ hζ.pow_eq_one hx hy }
  let proj : ∀ i : ZMod p, M →ₗ[L] autEigenspace p φ ζ i := fun i ↦
    { toFun := fun y ↦ ⟨eigenspaceProj p φ ζ i y, eigenspaceProj_mem p φ hζ.pow_eq_one hφp i y⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (eigenspaceProj p φ ζ i) x y)
      map_smul' := fun r x ↦ Subtype.ext (map_smul (eigenspaceProj p φ ζ i) r x) }
  let dec : M →ₗ[L] DirectSum (ZMod p) (fun i ↦ autEigenspace p φ ζ i) :=
    ∑ i : ZMod p, (DirectSum.lof L (ZMod p) (fun j ↦ autEigenspace p φ ζ j) i).comp (proj i)
  let instDec : DirectSum.Decomposition (autEigenspace p φ ζ) :=
    DirectSum.Decomposition.ofLinearMap (autEigenspace p φ ζ) dec
      (LinearMap.ext fun x ↦ by
        simp only [dec, proj, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
        have hterm : ∀ i : ZMod p,
            (DirectSum.coeLinearMap (autEigenspace p φ ζ))
              ((DirectSum.lof L (ZMod p) (fun j ↦ autEigenspace p φ ζ j) i)
                ⟨eigenspaceProj p φ ζ i x, eigenspaceProj_mem p φ hζ.pow_eq_one hφp i x⟩) =
              eigenspaceProj p φ ζ i x := fun i ↦ DirectSum.coeLinearMap_of _ _ _
        simp only [hterm]; exact sum_eigenspaceProj p φ hζ hpL x)
      (DirectSum.linearMap_ext (R := L) fun j ↦ LinearMap.ext fun ⟨y, hy⟩ ↦ by
        simp only [dec, proj, LinearMap.comp_apply, LinearMap.sum_apply,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
        rw [Finset.sum_eq_single j]
        · simp only [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
          apply congrArg (DirectSum.of (fun k ↦ autEigenspace p φ ζ k) j) (Subtype.ext ?_)
          simpa using eigenspaceProj_of_mem p φ hζ hpL (i := j) hy
        · intro i _ hij
          simp only [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
          have hproj := eigenspaceProj_of_mem p φ hζ hpL (i := i) hy
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))] at hproj
          have hsub0 : (⟨eigenspaceProj p φ ζ i y, eigenspaceProj_mem p φ hζ.pow_eq_one hφp i y⟩ :
              autEigenspace p φ ζ i) = 0 := Subtype.ext hproj
          rw [hsub0, map_zero]
        · intro hj; exact False.elim (hj (Finset.mem_univ j)))
  have := instDec
  have h0_eq : zeroSubalgebra L (autEigenspace p φ ζ) = fixedSubalgebra L ρ := by
    ext x
    rw [mem_zeroSubalgebra_iff, mem_autEigenspace_iff, mem_fixedSubalgebra_iff,
      ZMod.val_zero, pow_zero, one_smul]
    refine ⟨fun hφx g ↦ ?_, fun hx ↦ hx g₀⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top g)
    change (ρ (g₀ ^ k)) x = x; rw [map_zpow]
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm, zpow_add, zpow_one, NonUnitalAlgEquiv.mul_apply, ih]; exact hφx
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, NonUnitalAlgEquiv.mul_apply, ih]
      exact (ρ g₀).symm_apply_eq.mpr hφx.symm
  exact isSolvable_of_zmod_graded (autEigenspace p φ ζ) (h0_eq ▸ hfix) hpL

end PrimeOrderEigenspace

/-! ### 2. Corollary 5 and Theorem 3: Finite Abelian and Solvable Automorphism Groups -/

section MainAutomorphismTheorems

private theorem isSolvable_of_subsingleton_aut
    {K N : Type*} [Field K] [LeftNovikovRing N] [LeftNovikovAlgebra K N]
    {G : Type*} [Group G] [Subsingleton G]
    (ρ : G →* (N ≃ₙₐ[K] N))
    (hfix : NonAssocAlgebra.IsSolvable K (fixedSubalgebra K ρ)) :
    NonAssocAlgebra.IsSolvable K N := by
  have htop : fixedSubalgebra K ρ = ⊤ := by
    ext x; simp only [mem_fixedSubalgebra_iff]
    refine iff_true_intro fun g ↦ ?_
    rw [Subsingleton.elim g 1, map_one]; rfl
  let eqTop : fixedSubalgebra K ρ →ₙₐ[K] N :=
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact hfix.map_surjective (f := eqTop) fun x ↦ ⟨⟨x, by rw [htop]; trivial⟩, rfl⟩

private theorem isSolvable_of_quotientAction_solvable
    {K N : Type*} [Field K] [LeftNovikovRing N] [LeftNovikovAlgebra K N]
    {G : Type*} [Group G] (ρ : G →* (N ≃ₙₐ[K] N))
    (H : Subgroup G) [H.Normal]
    (hfix : NonAssocAlgebra.IsSolvable K (fixedSubalgebra K ρ)) :
    NonAssocAlgebra.IsSolvable K
      (fixedSubalgebra K (fixedSubalgebra_quotientAction K ρ H)) :=
  hfix.map_surjective (f := (fixedSubalgebraQuotientEquiv K ρ H).symm.toNonUnitalAlgHom)
    (fixedSubalgebraQuotientEquiv K ρ H).symm.surjective

/-- **Corollary 5** (``, `main.tex:700-721`): let `N` be a left Novikov algebra over a
field `K` and let `G` be a finite abelian group of automorphisms of `N`. If the fixed-point
subalgebra `N^G` is solvable and `char K ∤ |G|`, then `N` is solvable. -/
theorem isSolvable_of_finite_abelian_aut
    {K N : Type*} [Field K] [LeftNovikovRing N] [LeftNovikovAlgebra K N]
    {G : Type*} [CommGroup G] [Finite G]
    (ρ : G →* (N ≃ₙₐ[K] N))
    (hfix : NonAssocAlgebra.IsSolvable K (fixedSubalgebra K ρ))
    (hchar : (Nat.card G : K) ≠ 0) :
    NonAssocAlgebra.IsSolvable K N := by
  suffices h : ∀ (s : ℕ) (M : Type _) [LeftNovikovRing M] [LeftNovikovAlgebra K M]
      (H : Type _) [CommGroup H] [Finite H]
      (σ : H →* (M ≃ₙₐ[K] M)),
      Nat.card H = s → NonAssocAlgebra.IsSolvable K (fixedSubalgebra K σ) →
      ((Nat.card H : K) ≠ 0) → NonAssocAlgebra.IsSolvable K M from
    h (Nat.card G) N G ρ rfl hfix hchar
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro M _ _ H _ _ σ hcard hfixH hcharH
    by_cases hs1 : s ≤ 1
    · have : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp (hcard ▸ hs1)
      exact isSolvable_of_subsingleton_aut σ hfixH
    · obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : s ≠ 1)
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨g₀, hg₀⟩ := exists_prime_orderOf_dvd_card' p (hcard ▸ hp_dvd)
      let P := Subgroup.zpowers g₀
      have hP_card : Nat.card P = p := by rw [Nat.card_zpowers, hg₀]
      have hpK : (p : K) ≠ 0 := by
        intro hp0; rcases hp_dvd with ⟨c, rfl⟩
        rw [hcard, Nat.cast_mul, hp0, zero_mul] at hcharH; exact hcharH rfl
      by_cases hP_top : P = ⊤
      · let L := AlgebraicClosure K
        let σExt := scalarExtAction (L := L) σ
        have hfixExt : NonAssocAlgebra.IsSolvable L (fixedSubalgebra L σExt) :=
          isSolvable_scalarExt_fixedSubalgebra (L := L) σ hfixH
        have hpL : (p : L) ≠ 0 := by
          rw [← map_natCast (algebraMap K L)]
          exact map_ne_zero_of_mem_nonZeroDivisors (algebraMap K L)
            (RingHom.injective (algebraMap K L)) (mem_nonZeroDivisors_of_ne_zero hpK)
        have hExt_solv : NonAssocAlgebra.IsSolvable L (L ⊗[K] M) :=
          isSolvable_of_prime_cyclic_aut (L := L) (M := L ⊗[K] M)
            hp hpL σExt g₀ hP_top hg₀ hfixExt
        exact isSolvable_of_scalarExt_isSolvable (L := L) hExt_solv
      · let Q := H ⧸ P
        have hQ_gt1 : 1 < Nat.card Q :=
          Finite.one_lt_card_iff_nontrivial.mpr (QuotientGroup.nontrivial_iff.mpr hP_top)
        have hlagr : Nat.card H = Nat.card Q * Nat.card P :=
          Subgroup.card_eq_card_quotient_mul_card_subgroup P
        have hP_ge2 : 2 ≤ Nat.card P := hP_card ▸ hp.two_le
        have hQ_lt : Nat.card Q < s := by rw [← hcard, hlagr]; nlinarith
        have hP_lt_s : Nat.card P < s := by rw [← hcard, hlagr]; nlinarith
        have hprod_ne : ((Nat.card Q : K) * (Nat.card P : K)) ≠ 0 := by
          rw [← Nat.cast_mul, ← hlagr]; exact hcharH
        let A := fixedSubalgebra K (σ.comp P.subtype)
        let σQ := fixedSubalgebra_quotientAction K σ P
        have hA_solv : NonAssocAlgebra.IsSolvable K A :=
          ih (Nat.card Q) hQ_lt A Q σQ rfl (isSolvable_of_quotientAction_solvable σ P hfixH)
            (left_ne_zero_of_mul hprod_ne)
        exact ih (Nat.card P) hP_lt_s M P (σ.comp P.subtype) rfl hA_solv
          (right_ne_zero_of_mul hprod_ne)

private def CommutatorQuotient (H : Type*) [Group H] : Type _ := H ⧸ commutator H

private instance instFiniteCommutatorQuotient (H : Type*) [Group H] [Finite H] :
    Finite (CommutatorQuotient H) :=
  Quotient.finite _

private instance instCommGroupCommutatorQuotient (H : Type*) [Group H] :
    CommGroup (CommutatorQuotient H) :=
  { (inferInstance : Group (H ⧸ commutator H)) with
    mul_comm := fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ by
      apply QuotientGroup.eq.mpr
      have hcomm : (x * y)⁻¹ * (y * x) = y⁻¹ * x⁻¹ * (y⁻¹)⁻¹ * (x⁻¹)⁻¹ := by group
      rw [hcomm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y⁻¹) (Subgroup.mem_top x⁻¹) }

private def commutatorQuotientAction {R A H : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [Group H] (σ : H →* (A ≃ₙₐ[R] A)) :
    CommutatorQuotient H →*
      (fixedSubalgebra R (σ.comp (commutator H).subtype) ≃ₙₐ[R]
        fixedSubalgebra R (σ.comp (commutator H).subtype)) where
  toFun q := fixedSubalgebra_quotientAction R σ (commutator H) q
  map_one' := map_one (fixedSubalgebra_quotientAction R σ (commutator H))
  map_mul' q₁ q₂ := map_mul (fixedSubalgebra_quotientAction R σ (commutator H)) q₁ q₂

/-- **Theorem 3** (``, `main.tex:725-737`): let `N` be a left Novikov algebra over a
field `K` and let `G` be a finite solvable group of automorphisms of `N`. If the fixed-point
subalgebra `N^G` is solvable and `char K ∤ |G|`, then `N` is solvable. -/
theorem isSolvable_of_finite_solvable_aut
    {K N : Type*} [Field K] [LeftNovikovRing N] [LeftNovikovAlgebra K N]
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (ρ : G →* (N ≃ₙₐ[K] N))
    (hfix : NonAssocAlgebra.IsSolvable K (fixedSubalgebra K ρ))
    (hchar : (Nat.card G : K) ≠ 0) :
    NonAssocAlgebra.IsSolvable K N := by
  suffices h : ∀ (s : ℕ) (M : Type _) [LeftNovikovRing M] [LeftNovikovAlgebra K M]
      (H : Type _) [Group H] [Finite H] [Group.IsSolvable H]
      (σ : H →* (M ≃ₙₐ[K] M)),
      Nat.card H = s → NonAssocAlgebra.IsSolvable K (fixedSubalgebra K σ) →
      ((Nat.card H : K) ≠ 0) → NonAssocAlgebra.IsSolvable K M from
    h (Nat.card G) N G ρ rfl hfix hchar
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro M _ _ H _ _ _ σ hcard hfixH hcharH
    by_cases hs1 : s ≤ 1
    · have : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp (hcard ▸ hs1)
      exact isSolvable_of_subsingleton_aut σ hfixH
    · have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      let H' := commutator H
      have hH'_lt : H' < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial H
      let Q := CommutatorQuotient H
      have hQ_gt1 : 1 < Nat.card Q :=
        Finite.one_lt_card_iff_nontrivial.mpr (QuotientGroup.nontrivial_iff.mpr (ne_of_lt hH'_lt))
      have hlagr : Nat.card H = Nat.card Q * Nat.card H' :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup H'
      have hH'_pos : 0 < Nat.card H' := Nat.card_pos
      have hH'_lt_s : Nat.card H' < s := by rw [← hcard, hlagr]; nlinarith
      have hprod_ne : ((Nat.card Q : K) * (Nat.card H' : K)) ≠ 0 := by
        rw [← Nat.cast_mul, ← hlagr]; exact hcharH
      let A := fixedSubalgebra K (σ.comp H'.subtype)
      let σQ := commutatorQuotientAction (R := K) σ
      have hA_solv : NonAssocAlgebra.IsSolvable K A :=
        isSolvable_of_finite_abelian_aut (G := Q) σQ
          (isSolvable_of_quotientAction_solvable σ H' hfixH) (left_ne_zero_of_mul hprod_ne)
      exact ih (Nat.card H') hH'_lt_s M H' (σ.comp H'.subtype) rfl hA_solv
        (right_ne_zero_of_mul hprod_ne)

end MainAutomorphismTheorems

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Witness -/

section Witness

/-- Local left Novikov ring instance on the 2-dimensional algebra `a * b = b`,
`a^2 = b^2 = b * a = 0` (`LinearMap.nonAssocLeftSymmMul F`). -/
local instance instWitnessLeftNovikovRing (F : Type*) [Field F] :
    LeftNovikovRing (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul F)) where
  __ := LinearMap.BilinAlg.leftPreLieRing (LinearMap.isLeftSymmetric_nonAssocLeftSymmMul F)
  mul_right_comm' _ _ z := LinearMap.BilinAlg.ext <| Prod.ext rfl (by
    change (0 : F) * z.val.2 = (0 : F) * _
    rw [zero_mul, zero_mul])

/-- Local left Novikov `F`-algebra instance on the 2-dimensional algebra `a * b = b`,
`a^2 = b^2 = b * a = 0` (`LinearMap.nonAssocLeftSymmMul F`). -/
local instance instWitnessLeftNovikovAlgebra (F : Type*) [Field F] :
    LeftNovikovAlgebra F (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul F)) :=
  let _ := instWitnessLeftNovikovRing F
  { smul_assoc := fun r x y ↦ LinearMap.BilinAlg.ext <| Prod.ext (smul_zero r).symm (by
      change (r * x.val.1) * y.val.2 = r * (x.val.1 * y.val.2)
      exact mul_assoc r x.val.1 y.val.2)
    smul_comm := fun r x y ↦ LinearMap.BilinAlg.ext <| Prod.ext (smul_zero r) (by
      change r * (x.val.1 * y.val.2) = x.val.1 * (r * y.val.2)
      exact mul_left_comm r x.val.1 y.val.2) }

private abbrev WitnessAlg := LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul ℚ)

private def signRat (σ : Equiv.Perm (Fin 3)) : ℚ := ((Equiv.Perm.sign σ : ℤ) : ℚ)

private theorem signRat_mul (σ τ : Equiv.Perm (Fin 3)) :
    signRat (σ * τ) = signRat σ * signRat τ := by
  simp [signRat, map_mul, Units.val_mul, Int.cast_mul]

private theorem signRat_mul_self (σ : Equiv.Perm (Fin 3)) : signRat σ * signRat σ = 1 := by
  rw [← signRat_mul, ← sq]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [signRat, h]

private def witnessSignAut (σ : Equiv.Perm (Fin 3)) : WitnessAlg ≃ₙₐ[ℚ] WitnessAlg where
  toFun x := LinearMap.toBilinAlg _ (x.val.1, signRat σ * x.val.2)
  invFun x := LinearMap.toBilinAlg _ (x.val.1, signRat σ * x.val.2)
  left_inv x := LinearMap.BilinAlg.ext <| Prod.ext rfl (by
    change signRat σ * (signRat σ * x.val.2) = x.val.2; rw [← mul_assoc, signRat_mul_self, one_mul])
  right_inv x := LinearMap.BilinAlg.ext <| Prod.ext rfl (by
    change signRat σ * (signRat σ * x.val.2) = x.val.2; rw [← mul_assoc, signRat_mul_self, one_mul])
  map_mul' x y := LinearMap.BilinAlg.ext <| Prod.ext rfl (mul_left_comm (signRat σ) x.val.1 y.val.2)
  map_add' x y := LinearMap.BilinAlg.ext <| Prod.ext rfl (mul_add (signRat σ) x.val.2 y.val.2)
  map_smul' r x := LinearMap.BilinAlg.ext <| Prod.ext rfl (mul_left_comm (signRat σ) r x.val.2)

private def witnessAction : Equiv.Perm (Fin 3) →* (WitnessAlg ≃ₙₐ[ℚ] WitnessAlg) where
  toFun := witnessSignAut
  map_one' := NonUnitalAlgEquiv.ext fun x ↦ LinearMap.BilinAlg.ext <| Prod.ext rfl (by
    change signRat 1 * x.val.2 = x.val.2; simp [signRat])
  map_mul' σ τ := NonUnitalAlgEquiv.ext fun x ↦ LinearMap.BilinAlg.ext <| Prod.ext rfl (by
    change signRat (σ * τ) * x.val.2 = signRat σ * (signRat τ * x.val.2)
    rw [signRat_mul, mul_assoc])

private theorem witness_isSolvable_fixed {K : Type*} [Group K]
    (φ : K →* (WitnessAlg ≃ₙₐ[ℚ] WitnessAlg))
    (hk : ∃ k : K, φ k = witnessAction (Equiv.swap (0 : Fin 3) 1)) :
    NonAssocAlgebra.IsSolvable ℚ (fixedSubalgebra ℚ φ) := by
  have hsign01 : signRat (Equiv.swap (0 : Fin 3) 1) = -1 := by
    simp [signRat, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
  refine ⟨1, le_bot_iff.mp ?_⟩
  rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.derivedSeries_zero, mulSubmodule_le_iff]
  intro x _ y _
  rw [Submodule.mem_bot]
  apply Subtype.ext; apply LinearMap.BilinAlg.ext; apply Prod.ext
  · rfl
  · change x.1.val.1 * y.1.val.2 = 0
    obtain ⟨k, hfk⟩ := hk
    have h0 := congrArg (fun z : WitnessAlg ↦ z.val.2) (hfk ▸ y.2 k)
    change signRat (Equiv.swap (0 : Fin 3) 1) * y.1.val.2 = y.1.val.2 at h0
    rw [hsign01] at h0; have hy2 : y.1.val.2 = 0 := by linarith
    rw [hy2, mul_zero]

/-- Unconditional non-degenerate joint-hypothesis witness for **Corollary 5**
(`isSolvable_of_finite_abelian_aut`): for the non-trivial finite abelian subgroup
`H = Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)` of order `2` acting by sign-twisting on the
non-commutative 2-dimensional left Novikov `ℚ`-algebra
`N = LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul ℚ)`, the fixed-point subalgebra `N^H`
is solvable and `N` is solvable by Corollary 5. -/
theorem witness_corollary5_isSolvable_of_finite_abelian_aut :
    let N := LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul ℚ)
    let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    ∃ ρH : H →* (N ≃ₙₐ[ℚ] N),
      Nat.card H = 2 ∧ (Nat.card H : ℚ) ≠ 0 ∧
      (∃ x y : N, x * y ≠ y * x) ∧ (∃ h : H, ρH h ≠ 1) ∧
      NonAssocAlgebra.IsSolvable ℚ (fixedSubalgebra ℚ ρH) ∧
      NonAssocAlgebra.IsSolvable ℚ N := by
  intro N H
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  let instCommH : CommGroup H :=
    { (inferInstance : Group H) with
      mul_comm := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (by
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
        exact zpow_mul_comm s01 m n) }
  let ρH := witnessAction.comp H.subtype
  refine ⟨ρH, ?_⟩
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  have hcardH : Nat.card H = 2 := by
    rw [Nat.card_zpowers, orderOf_eq_prime (by decide : s01 ^ 2 = 1) (by decide : s01 ≠ 1)]
  have hcharH : (Nat.card H : ℚ) ≠ 0 := by rw [hcardH]; norm_num
  have hnoncommN : ∃ x y : N, x * y ≠ y * x := by
    refine ⟨LinearMap.toBilinAlg _ (1, 0), LinearMap.toBilinAlg _ (0, 1), fun h ↦ ?_⟩
    have h0 := congrArg (fun z : N ↦ z.val.2) h
    change (1 : ℚ) * 1 = 0 * 0 at h0; norm_num at h0
  have hsign01 : signRat s01 = -1 := by
    simp [signRat, s01, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
  have hact_nontriv : ∃ h : H, ρH h ≠ 1 := by
    refine ⟨⟨s01, Subgroup.mem_zpowers s01⟩, fun h ↦ ?_⟩
    have hb := congrArg (fun φ : N ≃ₙₐ[ℚ] N ↦ (φ (LinearMap.toBilinAlg _ (0, 1))).val.2) h
    change signRat s01 * (1 : ℚ) = 1 at hb; rw [hsign01] at hb; norm_num at hb
  have hfixH : NonAssocAlgebra.IsSolvable ℚ (fixedSubalgebra ℚ ρH) :=
    witness_isSolvable_fixed ρH ⟨⟨s01, Subgroup.mem_zpowers s01⟩, rfl⟩
  have hsolvN : NonAssocAlgebra.IsSolvable ℚ N :=
    @isSolvable_of_finite_abelian_aut ℚ N _ _ _ H instCommH _ ρH hfixH hcharH
  exact ⟨hcardH, hcharH, hnoncommN, hact_nontriv, hfixH, hsolvN⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 3**
(`isSolvable_of_finite_solvable_aut`): for the non-abelian finite solvable group
`G = Equiv.Perm (Fin 3)` (`|G| = 6`, `char ℚ ∤ 6`), the non-commutative 2-dimensional left
Novikov `ℚ`-algebra `N = LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul ℚ)` (`a * b = b`,
`a^2 = b^2 = b * a = 0`), and the non-trivial sign-twisting action `ρ : G →* (N ≃ₙₐ[ℚ] N)`
sending `(x a + y b)` to `x a + (Equiv.Perm.sign σ : ℚ) * y b`, the fixed-point subalgebra
`N^G` is solvable (of square `⊥`) and `N` is solvable by Theorem 3. -/
theorem witness_theorem3_isSolvable_of_finite_solvable_aut :
    let G := Equiv.Perm (Fin 3)
    let N := LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul ℚ)
    ∃ ρ : G →* (N ≃ₙₐ[ℚ] N),
      Nat.card G = 6 ∧ (Nat.card G : ℚ) ≠ 0 ∧ Group.IsSolvable G ∧
      (∃ g h : G, g * h ≠ h * g) ∧ (∃ x y : N, x * y ≠ y * x) ∧ (∃ g : G, ρ g ≠ 1) ∧
      NonAssocAlgebra.IsSolvable ℚ (fixedSubalgebra ℚ ρ) ∧ NonAssocAlgebra.IsSolvable ℚ N := by
  intro G N
  refine ⟨witnessAction, ?_⟩
  have hcardG : Nat.card G = 6 := by simp only [G, Nat.card_eq_fintype_card]; decide
  have hcharG : (Nat.card G : ℚ) ≠ 0 := by rw [hcardG]; norm_num
  have hsolvG : Group.IsSolvable G := Equiv.Perm.isSolvable (by simp)
  have hnoncommN : ∃ x y : N, x * y ≠ y * x := by
    refine ⟨LinearMap.toBilinAlg _ (1, 0), LinearMap.toBilinAlg _ (0, 1), fun h ↦ ?_⟩
    have h0 := congrArg (fun z : N ↦ z.val.2) h
    change (1 : ℚ) * 1 = 0 * 0 at h0; norm_num at h0
  let s01 : G := Equiv.swap (0 : Fin 3) 1
  have hsign01 : signRat s01 = -1 := by
    simp [signRat, s01, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
  have hact_nontriv : ∃ g : G, witnessAction g ≠ 1 := by
    refine ⟨s01, fun h ↦ ?_⟩
    have hb := congrArg (fun φ : N ≃ₙₐ[ℚ] N ↦ (φ (LinearMap.toBilinAlg _ (0, 1))).val.2) h
    change signRat s01 * (1 : ℚ) = 1 at hb; rw [hsign01] at hb; norm_num at hb
  have hfix : NonAssocAlgebra.IsSolvable ℚ (fixedSubalgebra ℚ witnessAction) :=
    witness_isSolvable_fixed witnessAction ⟨s01, rfl⟩
  have hsolvN : NonAssocAlgebra.IsSolvable ℚ N :=
    isSolvable_of_finite_solvable_aut witnessAction hfix hcharG
  exact ⟨hcardG, hcharG, hsolvG, ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩,
    hnoncommN, hact_nontriv, hfix, hsolvN⟩

end Witness

end Papers.arxiv_2103_07464

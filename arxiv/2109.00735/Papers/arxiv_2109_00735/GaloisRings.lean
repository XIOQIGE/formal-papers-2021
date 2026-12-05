module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lance Tan, Virgilio Sison,
   "Quaternions over Galois rings and their codes", arXiv:2109.00735 (v1),
   https://arxiv.org/abs/2109.00735. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import PaperLib.RingTheory.WittVector.GaloisRing.Categoricity
public import PaperLib.RingTheory.WittVector.GaloisRing.PolynomialQuotient

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Galois Rings `GR(p^r, m)`

Formalization of Section 2.1 and Equation (2) of Pierre Lance A. Tan and Virgilio P. Sison,
*Quaternions over Galois rings and their codes* (`arXiv:2109.00735v1`), in Lean with standard Lean
axioms: basic irreducible polynomials, existence and uniqueness up to `ZMod (p ^ r)`-algebra
isomorphism of Galois rings `GR(p^r, m)` (`GaloisRing`), power bases `{1, ω, ..., ω^(m-1)}`,
and the principal ideal chain `(0) ⊂ (p^(r-1)) ⊂ ... ⊂ (p) ⊂ GR(p^r, m)`.
-/
public section
namespace Papers.arxiv_2109_00735
open Polynomial
/-! ### Section 2.1: Galois rings `GR(p^r, m)` -/
/-- A polynomial `h` over `ZMod (p ^ r)` is basic irreducible of degree `m` if `r > 0`, `h` is monic
of degree `m`, and its reduction modulo `p` is irreducible in `(ZMod p)[X]`. -/
structure IsBasicIrreducible {p r : ℕ} (m : ℕ) (h : Polynomial (ZMod (p ^ r))) : Prop where
  /-- The characteristic exponent `r` is positive. -/ r_pos : 0 < r
  /-- The defining polynomial `h` is monic. -/ monic : h.Monic
  /-- The degree of `h` equals `m`. -/ natDegree_eq : h.natDegree = m
  /-- The reduction of `h` modulo `p` is irreducible over `ZMod p`. -/
  irreducible_mod_p : Irreducible (h.map (ZMod.castHom (dvd_pow_self p r_pos.ne') (ZMod p)))

/-- Bridge between the local degree-indexed `IsBasicIrreducible m h` predicate and the canonical
`Polynomial.IsBasicIrreducible p r h` predicate in `PaperLib`. -/
theorem isBasicIrreducible_iff_polynomial {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))} :
    IsBasicIrreducible m h ↔ h.natDegree = m ∧ PaperLib.Polynomial.IsBasicIrreducible p r h :=
  ⟨fun hh ↦ ⟨hh.natDegree_eq,
      PaperLib.Polynomial.IsBasicIrreducible.of_monic_irreducible hh.r_pos hh.monic
        hh.irreducible_mod_p⟩,
    fun ⟨hdeg, hh⟩ ↦ ⟨hh.one_le, hh.monic, hdeg, hh.irreducible_map⟩⟩

/-- The degree `m` of a basic irreducible polynomial over `ZMod (p ^ r)` is positive. -/
theorem IsBasicIrreducible.m_pos {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))} (hh :
    IsBasicIrreducible m h) : 0 < m := by
  have hpos := hh.irreducible_mod_p.natDegree_pos
  have hle : (h.map (ZMod.castHom (dvd_pow_self p hh.r_pos.ne') (ZMod p))).natDegree ≤
      h.natDegree := Polynomial.natDegree_map_le; have hdeg := hh.natDegree_eq; omega
private lemma exists_monic_lift_zmod {p r : ℕ} [Fact p.Prime] (hr : 0 < r) (f : Polynomial (ZMod p))
    (hf : f.Monic) (hd : 0 < f.natDegree) : ∃ g : Polynomial (ZMod (p ^ r)), g.Monic ∧ g.natDegree =
    f.natDegree ∧ g.map (ZMod.castHom (dvd_pow_self p hr.ne') (ZMod p)) = f := by
  have : Fact (1 < p ^ r) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt hr.ne'⟩
  let ψ := ZMod.castHom (dvd_pow_self p hr.ne') (ZMod p); set d := f.natDegree
  let tail : Polynomial (ZMod (p ^ r)) :=
    ∑ i ∈ Finset.range d, Polynomial.C ((f.coeff i).val : ZMod (p ^ r)) * Polynomial.X ^ i
  have htail : tail.natDegree < d := by
    have hle : tail.natDegree ≤ d - 1 := Polynomial.natDegree_sum_le_of_forall_le (n := d - 1) _ _
      fun i hi ↦ Nat.le_pred_of_lt (lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _)
        (Finset.mem_range.mp hi))
    omega
  refine ⟨Polynomial.X ^ d + tail, (Polynomial.monic_X_pow d).add_of_left
    (Polynomial.degree_lt_degree (by simpa [Polynomial.natDegree_X_pow] using htail)),
    by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by simpa [Polynomial.natDegree_X_pow] using htail), Polynomial.natDegree_X_pow], ?_⟩
  have hsum : tail.map ψ = ∑ i ∈ Finset.range d, Polynomial.monomial i (f.coeff i) := by
    rw [Polynomial.map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_natCast,
        ZMod.natCast_zmod_val, Polynomial.C_mul_X_pow_eq_monomial]
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, hsum]
  conv_rhs => rw [Polynomial.as_sum_range' f (d + 1) (Nat.lt_succ_self d), Finset.sum_range_succ,
    hf.coeff_natDegree, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, add_comm]
/-- For every prime `p` and positive integers `r, m > 0`, there exists a basic irreducible
polynomial of degree `m` over `ZMod (p ^ r)`. -/
theorem exists_isBasicIrreducible (p r m : ℕ) [Fact p.Prime] (hr : 0 < r) (hm : 0 < m) :
    ∃ h : Polynomial (ZMod (p ^ r)), IsBasicIrreducible m h := by
  classical
  let k := GaloisField p m; have : Fintype k := Fintype.ofFinite k
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := kˣ); let α : k := u
  have hα_int : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  let f : Polynomial (ZMod p) := minpoly (ZMod p) α
  have hf_monic : f.Monic := minpoly.monic hα_int
  have hf_irr : Irreducible f := minpoly.irreducible hα_int
  have hf_pos : 0 < f.natDegree := minpoly.natDegree_pos hα_int
  have : Fact (Irreducible f) := ⟨hf_irr⟩; let π : AdjoinRoot f →+* k :=
    AdjoinRoot.lift (algebraMap (ZMod p) k) α (by rw [← Polynomial.aeval_def, minpoly.aeval])
  have hπ_surj : Function.Surjective π := fun y ↦ by
    by_cases hy : y = 0
    · exact ⟨0, by rw [hy, map_zero]⟩
    · obtain ⟨n, hn⟩ := hu (Units.mk0 y hy); dsimp only at hn
      let t : ℕ := (n % (orderOf u : ℤ)).toNat
      have hu_t : u ^ t = Units.mk0 y hy := by
        have hpos : (0 : ℤ) < (orderOf u : ℤ) := Nat.cast_pos.mpr (orderOf_pos u)
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n hpos.ne'), ← hn,
          show u ^ n = u ^ ((orderOf u : ℤ) * (n / (orderOf u : ℤ)) + n % (orderOf u : ℤ)) by
            rw [Int.mul_ediv_add_emod],
          zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one u, one_zpow, one_mul]
      exact ⟨(AdjoinRoot.root f) ^ t,
        by rw [map_pow, AdjoinRoot.lift_root]; exact congrArg Units.val hu_t⟩
  let pb : PowerBasis (ZMod p) (AdjoinRoot f) := AdjoinRoot.powerBasis' hf_monic
  have hcard_adj : Nat.card (AdjoinRoot f) = p ^ f.natDegree := by
    rw [Nat.card_congr pb.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
      AdjoinRoot.powerBasis'_dim]
  have hdeg : f.natDegree = m := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt; dsimp only
    rw [← hcard_adj, ← GaloisField.card p m hm.ne',
      Nat.card_congr (Equiv.ofBijective π ⟨π.injective, hπ_surj⟩)]
  obtain ⟨g, hg_monic, hg_deg, hg_map⟩ := exists_monic_lift_zmod hr f hf_monic hf_pos
  exact ⟨g, ⟨hr, hg_monic, hg_deg.trans hdeg, hg_map.symm ▸ hf_irr⟩⟩
/-- The Galois ring `GR(p^r, m)` associated to a basic irreducible polynomial `h` over `ZMod (p ^
r)`, defined as the quotient ring `(ZMod (p ^ r))[X] / (h(X))` (`AdjoinRoot h`). -/
abbrev GaloisRing {p r : ℕ} (h : Polynomial (ZMod (p ^ r))) : Type := AdjoinRoot h
/-- The canonical root `ω` of `h(X)` in `GaloisRing h`. -/
noncomputable def galoisRingOmega {p r : ℕ} (h : Polynomial (ZMod (p ^ r))) : GaloisRing h :=
  AdjoinRoot.root h

/-- Canonical `ZMod (p ^ r)`-algebra isomorphism between the polynomial quotient
`(ZMod (p ^ r))[X] / (h)` and `GaloisRing h` (`AdjoinRoot h`). -/
noncomputable def galoisRingQuotientAlgEquiv {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))}
    (_hh : IsBasicIrreducible m h) :
    (Polynomial (ZMod (p ^ r)) ⧸ Ideal.span {h}) ≃ₐ[ZMod (p ^ r)] GaloisRing h :=
  let fwd : (Polynomial (ZMod (p ^ r)) ⧸ Ideal.span {h}) →ₐ[ZMod (p ^ r)] GaloisRing h :=
    Ideal.Quotient.liftₐ (Ideal.span {h}) (AdjoinRoot.mkₐ h) fun g hg ↦ by
      rcases Ideal.mem_span_singleton.mp hg with ⟨q, rfl⟩
      simp [AdjoinRoot.mk_self]
  let bwd : GaloisRing h →ₐ[ZMod (p ^ r)] (Polynomial (ZMod (p ^ r)) ⧸ Ideal.span {h}) :=
    AdjoinRoot.liftAlgHom h (Algebra.ofId (ZMod (p ^ r)) _)
      (Ideal.Quotient.mkₐ (ZMod (p ^ r)) (Ideal.span {h}) Polynomial.X)
      (by
        change Polynomial.aeval
          (Ideal.Quotient.mkₐ (ZMod (p ^ r)) (Ideal.span {h}) Polynomial.X) h = 0
        rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left_apply]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton h)))
  AlgEquiv.ofAlgHom fwd bwd
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, bwd,
        AdjoinRoot.liftAlgHom_root, fwd, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.liftₐ_apply]
      rfl))
    (Ideal.Quotient.algHom_ext _ (Polynomial.algHom_ext (by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk,
        fwd, Ideal.Quotient.liftₐ_apply]
      change bwd (AdjoinRoot.root h) = Ideal.Quotient.mk (Ideal.span {h}) Polynomial.X
      simp only [bwd, AdjoinRoot.liftAlgHom_root, Ideal.Quotient.mkₐ_eq_mk])))

/-- The power basis `{1, ω, ..., ω^(m-1)}` of `GaloisRing h` over `ZMod (p ^ r)`. -/
noncomputable def galoisRingPowerBasis {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) : PowerBasis (ZMod (p ^ r)) (GaloisRing h) :=
  AdjoinRoot.powerBasis' hh.monic
/-- The `Fin m`-indexed basis `{1, ω, ..., ω^(m-1)}` of `GaloisRing h` over `ZMod (p ^ r)`. -/
noncomputable def galoisRingBasis {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) : Module.Basis (Fin m) (ZMod (p ^ r)) (GaloisRing h) :=
  (galoisRingPowerBasis hh).basis.reindex
    (finCongr (by rw [galoisRingPowerBasis, AdjoinRoot.powerBasis'_dim, hh.natDegree_eq]))
@[simp, grind =] theorem galoisRingBasis_apply {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) (i : Fin m) :
    galoisRingBasis hh i = (galoisRingOmega h) ^ (i : ℕ) := by
  rw [galoisRingBasis, Module.Basis.reindex_apply, (galoisRingPowerBasis hh).basis_eq_pow]; rfl
/-- The unique coefficient vector `(b_0, ..., b_{m-1}) : Fin m → ZMod (p ^ r)` representing `x ∈
GaloisRing h` in the basis `{1, ω, ..., ω^(m-1)}`. -/
noncomputable def galoisRingCoeff {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) (x : GaloisRing h) : Fin m → ZMod (p ^ r) :=
  (galoisRingBasis hh).repr x
@[simp, grind =] theorem galoisRingCoeff_zero {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) (i : Fin m) : galoisRingCoeff hh 0 i = 0 := by
  simp [galoisRingCoeff]
@[simp, grind =] theorem galoisRingCoeff_add {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) (x y : GaloisRing h) (i : Fin m) :
    galoisRingCoeff hh (x + y) i = galoisRingCoeff hh x i + galoisRingCoeff hh y i := by
  simp [galoisRingCoeff]
@[simp, grind =] theorem galoisRingCoeff_smul {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) (c : ZMod (p ^ r)) (x : GaloisRing h) (i : Fin m) :
    galoisRingCoeff hh (c • x) i = c * galoisRingCoeff hh x i := by simp [galoisRingCoeff]
@[simp] theorem galoisRingCoeff_sum {ι : Type*} (s : Finset ι) {p r m : ℕ}
    {h : Polynomial (ZMod (p ^ r))} (hh : IsBasicIrreducible m h)
    (f : ι → GaloisRing h) (i : Fin m) :
    galoisRingCoeff hh (∑ j ∈ s, f j) i = ∑ j ∈ s, galoisRingCoeff hh (f j) i := by
  simp [galoisRingCoeff]
@[grind =] theorem galoisRingCoeff_basisElem {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) (i j : Fin m) :
    galoisRingCoeff hh (galoisRingBasis hh i) j = if i = j then 1 else 0 := by
  rw [galoisRingCoeff, Module.Basis.repr_self, Finsupp.single_apply]
@[simp, grind =] theorem galoisRingCoeff_basis {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) (i j : Fin m) :
    galoisRingCoeff hh ((galoisRingOmega h) ^ (i : ℕ)) j = if i = j then 1 else 0 := by
  rw [← galoisRingBasis_apply hh i, galoisRingCoeff_basisElem]
theorem galoisRingCoeff_sum_pow {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) (c : Fin m → ZMod (p ^ r)) (i : Fin m) :
    galoisRingCoeff hh (∑ j : Fin m, c j • (galoisRingOmega h) ^ (j : ℕ)) i = c i := by
  have h1 : (∑ j : Fin m, c j • (galoisRingOmega h) ^ (j : ℕ)) =
      ∑ j : Fin m, c j • galoisRingBasis hh j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [galoisRingBasis_apply]
  rw [h1, galoisRingCoeff, Module.Basis.repr_sum_self]
/-- Every element `x` of `GaloisRing h` expands as `∑_{i=0}^{m-1} b_i ω^i`. -/
theorem galoisRing_eq_sum_coeff {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) (x : GaloisRing h) :
    x = ∑ i : Fin m, galoisRingCoeff hh x i • (galoisRingOmega h) ^ (i : ℕ) := by
  conv_lhs => rw [← (galoisRingBasis hh).sum_repr x]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [galoisRingBasis_apply, galoisRingCoeff]
/-- Unique additive representation in `GaloisRing h`: every `x ∈ GaloisRing h` has a unique tuple
`b : Fin m → ZMod (p ^ r)` such that `x = ∑_{i=0}^{m-1} b_i ω^i`. -/
theorem existsUnique_galoisRing_repr {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) (x : GaloisRing h) :
    ∃! b : Fin m → ZMod (p ^ r), x = ∑ i : Fin m, b i • (galoisRingOmega h) ^ (i : ℕ) := by
  refine ⟨galoisRingCoeff hh x, galoisRing_eq_sum_coeff hh x, fun b hb ↦ ?_⟩
  ext i; simpa using (congrArg (fun z ↦ galoisRingCoeff hh z i) hb).symm
/-- `GaloisRing h` is a free module over `ZMod (p ^ r)`. -/
theorem moduleFree_galoisRing {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) : Module.Free (ZMod (p ^ r)) (GaloisRing h) :=
  Module.Free.of_basis (galoisRingBasis hh)
/-- `GaloisRing h` is a finitely generated module over `ZMod (p ^ r)`. -/
theorem moduleFinite_galoisRing {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) : Module.Finite (ZMod (p ^ r)) (GaloisRing h) :=
  Module.Finite.of_basis (galoisRingBasis hh)
/-- The rank (`finrank`) of `GaloisRing h` over `ZMod (p ^ r)` equals `m`. -/
theorem finrank_galoisRing {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) : Module.finrank (ZMod (p ^ r)) (GaloisRing h) = m := by
  have : Fact (1 < p ^ r) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt hh.r_pos.ne'⟩
  rw [Module.finrank_eq_card_basis (galoisRingBasis hh), Fintype.card_fin]
/-- Invariant dimension property of `GaloisRing h` over `ZMod (p ^ r)`: any basis of `GaloisRing h`
over `ZMod (p ^ r)` is finite and has exactly `m` elements. -/
theorem card_basis_galoisRing {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) {ι : Type*} (b : Module.Basis ι (ZMod (p ^ r)) (GaloisRing h)) :
    Nat.card ι = m := by
  have : Fact (1 < p ^ r) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt hh.r_pos.ne'⟩
  rw [← Module.finrank_eq_nat_card_basis b, finrank_galoisRing hh]
/-- Invariant dimension property of `GaloisRing h` for `Fintype`-indexed bases. -/
theorem fintype_card_basis_galoisRing {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (ZMod (p ^ r)) (GaloisRing h)) : Fintype.card ι = m := by
  rw [← Nat.card_eq_fintype_card, card_basis_galoisRing hh b]
/-- `GaloisRing h` is finite when `h` is basic irreducible over `ZMod (p ^ r)`. -/
theorem finite_galoisRing {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) : Finite (GaloisRing h) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  exact Finite.of_equiv (Fin m → ZMod (p ^ r)) (galoisRingBasis hh).equivFun.symm.toEquiv
/-- The cardinality of `GaloisRing h` is `p ^ (r * m)`. -/
theorem card_galoisRing {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) : Nat.card (GaloisRing h) = p ^ (r * m) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_congr (galoisRingBasis hh).equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
    Nat.card_fin, ← pow_mul]
/-- The structure map `ZMod (p ^ r) →+* GaloisRing h` is injective. -/
theorem algebraMap_galoisRing_injective {p r m : ℕ} [Fact p.Prime]
    {h : Polynomial (ZMod (p ^ r))} (hh : IsBasicIrreducible m h) :
    Function.Injective (algebraMap (ZMod (p ^ r)) (GaloisRing h)) := fun a b hab ↦ by
  let i0 : Fin m := ⟨0, hh.m_pos⟩; have h0 : (a - b) • galoisRingBasis hh i0 = 0 := by
    rw [Algebra.smul_def, map_sub, sub_eq_zero.mpr hab, zero_mul]
  have hc := congrArg (fun z ↦ galoisRingCoeff hh z i0) h0
  simp only [galoisRingCoeff_smul, galoisRingCoeff_zero, galoisRingCoeff_basisElem,
    ↓reduceIte, mul_one] at hc; exact sub_eq_zero.mp hc
/-- The characteristic of `GaloisRing h` is `p ^ r`. -/
theorem charP_galoisRing {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) : CharP (GaloisRing h) (p ^ r) :=
  charP_of_injective_ringHom (algebraMap_galoisRing_injective hh) (p ^ r)
/-- When `m = 1`, the Galois ring `GR(p^r, 1)` is isomorphic to `ZMod (p ^ r)`. -/
noncomputable def galoisRingEquivZMod {p r : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible 1 h) : GaloisRing h ≃+* ZMod (p ^ r) :=
  (RingEquiv.ofBijective (algebraMap (ZMod (p ^ r)) (GaloisRing h))
    ⟨algebraMap_galoisRing_injective hh, fun x ↦ ⟨galoisRingCoeff hh x 0, by
        conv_rhs => rw [galoisRing_eq_sum_coeff hh x]
        rw [Fin.sum_univ_one]; simp [Algebra.smul_def]⟩⟩).symm
/-- When `r = 1`, a basic irreducible polynomial `h` over `ZMod (p ^ r)` is irreducible. -/
theorem IsBasicIrreducible.irreducible_of_r_eq_one {p r m : ℕ} [Fact p.Prime]
    {h : Polynomial (ZMod (p ^ r))} (hh : IsBasicIrreducible m h) (hr1 : r = 1) :
    Irreducible h := by
  subst hr1; let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  have he : ZMod.castHom (dvd_pow_self p hh.r_pos.ne') (ZMod p) = e.toRingHom :=
    Subsingleton.elim _ _; have hirr := hh.irreducible_mod_p; rw [he] at hirr
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e).toMulEquiv).mp hirr
/-- When `r = 1`, the Galois ring `GR(p, m)` is a field (`𝔽_{p^m}`). -/
theorem isField_galoisRing {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))} (hh :
    IsBasicIrreducible m h) (hr1 : r = 1) : IsField (GaloisRing h) := by
  have : Fact (p ^ r).Prime := ⟨by simpa [hr1] using (Fact.out : p.Prime)⟩
  exact AdjoinRoot.isField_iff_irreducible.mpr (hh.irreducible_of_r_eq_one hr1)
/-- When `r = 1`, `GaloisRing h` carries a canonical `Field` structure. -/
@[instance_reducible] noncomputable def galoisRingField {p r m : ℕ} [Fact p.Prime]
    {h : Polynomial (ZMod (p ^ r))} (hh : IsBasicIrreducible m h) (hr1 : r = 1) :
    Field (GaloisRing h) := (isField_galoisRing hh hr1).toField

/-- When `r = 1`, `GaloisRing h` is isomorphic as a `ZMod p`-algebra to `GaloisField p m`. -/
theorem nonempty_galoisRing_algEquiv_galoisField {p r m : ℕ} [Fact p.Prime]
    {h : Polynomial (ZMod (p ^ r))} [Algebra (ZMod p) (GaloisRing h)]
    (hh : IsBasicIrreducible m h) (hr1 : r = 1) :
    Nonempty (GaloisRing h ≃ₐ[ZMod p] GaloisField p m) := by
  let _ := galoisRingField hh hr1
  have : Finite (GaloisRing h) := finite_galoisRing hh
  let _ : Fintype (GaloisRing h) := Fintype.ofFinite (GaloisRing h)
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  refine ⟨FiniteField.algEquivOfCardEq p ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_galoisRing hh, hr1, one_mul,
    GaloisField.card p m hh.m_pos.ne']

/-- The canonical mod-`p` reduction ring homomorphism from `GaloisRing h` onto the finite field
`AdjoinRoot (h.map (ZMod.castHom ... (ZMod p)))`. -/
noncomputable def galoisRingModPHom {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))} (hh :
    IsBasicIrreducible m h) : GaloisRing h →+* AdjoinRoot (h.map (ZMod.castHom (dvd_pow_self p
    hh.r_pos.ne') (ZMod p))) :=
  AdjoinRoot.map (ZMod.castHom (dvd_pow_self p hh.r_pos.ne') (ZMod p)) h
    (h.map (ZMod.castHom (dvd_pow_self p hh.r_pos.ne') (ZMod p))) dvd_rfl
private noncomputable def galoisRingModPBasis {p r m : ℕ} [Fact p.Prime]
    {h : Polynomial (ZMod (p ^ r))} (hh : IsBasicIrreducible m h) : Module.Basis (Fin m) (ZMod p)
    (AdjoinRoot (h.map (ZMod.castHom (dvd_pow_self p hh.r_pos.ne') (ZMod p)))) :=
  (AdjoinRoot.powerBasis' (hh.monic.map _)).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, hh.monic.natDegree_map, hh.natDegree_eq]))
private lemma galoisRingModPBasis_apply {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) (i : Fin m) : galoisRingModPBasis hh i = (AdjoinRoot.root (h.map
    (ZMod.castHom (dvd_pow_self p hh.r_pos.ne') (ZMod p)))) ^ (i : ℕ) := by
  rw [galoisRingModPBasis, Module.Basis.reindex_apply, (AdjoinRoot.powerBasis' _).basis_eq_pow]; rfl
private lemma galoisRingModPBasis_repr_modPHom {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^
    r))} (hh : IsBasicIrreducible m h) (x : GaloisRing h) (i : Fin m) : (galoisRingModPBasis
    hh).repr (galoisRingModPHom hh x) i = ZMod.castHom (dvd_pow_self p hh.r_pos.ne') (ZMod p)
    (galoisRingCoeff hh x i) := by
  have hx : galoisRingModPHom hh x = ∑ j : Fin m, (ZMod.castHom (dvd_pow_self p hh.r_pos.ne') (ZMod
    p) (galoisRingCoeff hh x j)) • galoisRingModPBasis hh j := by
    conv_lhs => rw [galoisRing_eq_sum_coeff hh x]; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, galoisRingModPHom,
      AdjoinRoot.algebraMap_eq, AdjoinRoot.map_of, galoisRingOmega, AdjoinRoot.map_root,
      galoisRingModPBasis_apply, AdjoinRoot.algebraMap_eq]
  rw [hx, Module.Basis.repr_sum_self]
/-- The mod-`p` reduction `galoisRingModPHom hh` is surjective onto the residue field. -/
theorem galoisRingModPHom_surjective {p r m : ℕ} [Fact p.Prime]
    {h : Polynomial (ZMod (p ^ r))} (hh : IsBasicIrreducible m h) :
    Function.Surjective (galoisRingModPHom hh) := fun y ↦ by
  let x : GaloisRing h := ∑ i : Fin m, (((galoisRingModPBasis hh).repr y i).val : ZMod (p ^ r)) •
      (galoisRingOmega h) ^ (i : ℕ)
  refine ⟨x, (galoisRingModPBasis hh).ext_elem fun i ↦ ?_⟩
  rw [galoisRingModPBasis_repr_modPHom, galoisRingCoeff_sum_pow hh, map_natCast,
    ZMod.natCast_zmod_val]
theorem galoisRingCoeff_natCast_mul {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))} (hh :
    IsBasicIrreducible m h) (n : ℕ) (x : GaloisRing h) (i : Fin m) : galoisRingCoeff hh ((n :
    GaloisRing h) * x) i = (n : ZMod (p ^ r)) * galoisRingCoeff hh x i := by
  rw [show (n : GaloisRing h) * x = (n : ZMod (p ^ r)) • x by rw [Algebra.smul_def, map_natCast],
    galoisRingCoeff_smul]
/-- An element `x ∈ GaloisRing h` belongs to the principal ideal `((p : GaloisRing h) ^ k)` if and
only if `((p : ZMod (p ^ r)) ^ k)` divides every basis coefficient `galoisRingCoeff hh x i`. -/
theorem mem_span_p_pow_iff_forall_dvd_coeff {p r m : ℕ} {h : Polynomial (ZMod (p ^ r))} (hh :
    IsBasicIrreducible m h) (k : ℕ) (x : GaloisRing h) : x ∈ Ideal.span {((p : GaloisRing h) ^ k)} ↔
    ∀ i : Fin m, ((p : ZMod (p ^ r)) ^ k) ∣ galoisRingCoeff hh x i := by
  rw [Ideal.mem_span_singleton]; refine ⟨?_, fun hdvd ↦ ?_⟩
  · rintro ⟨y, rfl⟩ i; exact ⟨galoisRingCoeff hh y i,
      by rw [← Nat.cast_pow, galoisRingCoeff_natCast_mul, Nat.cast_pow]⟩
  · choose c hc using hdvd; refine ⟨∑ i : Fin m, c i • (galoisRingOmega h) ^ (i : ℕ), ?_⟩
    conv_lhs => rw [galoisRing_eq_sum_coeff hh x]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hc i, mul_smul, Algebra.smul_def, map_pow, map_natCast]
/-- An element `x ∈ GaloisRing h` lies in the kernel of `galoisRingModPHom hh` if and only if `x ∈
Ideal.span {(p : GaloisRing h)}`. -/
theorem galoisRingModPHom_eq_zero_iff {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))} (hh
    : IsBasicIrreducible m h) (x : GaloisRing h) : galoisRingModPHom hh x = 0 ↔ x ∈ Ideal.span {(p :
    GaloisRing h)} := by
  let ψ := ZMod.castHom (dvd_pow_self p hh.r_pos.ne') (ZMod p)
  rw [show (p : GaloisRing h) = (p : GaloisRing h) ^ 1 by rw [pow_one],
    mem_span_p_pow_iff_forall_dvd_coeff hh, pow_one]
  refine ⟨fun hx0 i ↦ ?_, fun hdvd ↦ (galoisRingModPBasis hh).ext_elem fun i ↦ ?_⟩
  · have hi : ψ (galoisRingCoeff hh x i) = 0 := by
      rw [← galoisRingModPBasis_repr_modPHom, hx0, map_zero, Finsupp.zero_apply]
    have hval : ((galoisRingCoeff hh x i).val : ZMod p) = 0 := by
      rwa [← ZMod.natCast_zmod_val (galoisRingCoeff hh x i), map_natCast] at hi
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ p).mp hval
    exact ⟨(c : ZMod (p ^ r)), by rw [← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]⟩
  · rw [galoisRingModPBasis_repr_modPHom, map_zero, Finsupp.zero_apply]; obtain ⟨c, hc⟩ := hdvd i
    rw [hc, map_mul, map_natCast, CharP.cast_eq_zero (ZMod p) p, zero_mul]
/-- In `GaloisRing h`, `(p : GaloisRing h) ^ r = 0`. -/
theorem p_pow_r_eq_zero_galoisRing {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))} (hh :
    IsBasicIrreducible m h) : ((p : GaloisRing h) ^ r) = 0 := by
  have := charP_galoisRing hh; rw [← Nat.cast_pow, CharP.cast_eq_zero (GaloisRing h) (p ^ r)]
/-- An element of `GaloisRing h` belongs to `(p)` if and only if it is nilpotent. -/
theorem mem_span_p_iff_isNilpotent {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))} (hh :
    IsBasicIrreducible m h) (x : GaloisRing h) : x ∈ Ideal.span {(p : GaloisRing h)} ↔ IsNilpotent x
    := by
  have : Fact (Irreducible (h.map (ZMod.castHom (dvd_pow_self p hh.r_pos.ne') (ZMod p)))) :=
    ⟨hh.irreducible_mod_p⟩
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases Ideal.mem_span_singleton.mp hx with ⟨y, rfl⟩
    exact ⟨r, by rw [mul_pow, p_pow_r_eq_zero_galoisRing hh, zero_mul]⟩
  · rintro ⟨k, hxk⟩; rw [← galoisRingModPHom_eq_zero_iff hh]
    exact IsNilpotent.eq_zero ⟨k, by rw [← map_pow, hxk, map_zero]⟩
/-- `GaloisRing h` is a nontrivial commutative ring. -/
theorem nontrivial_galoisRing {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))} (hh :
    IsBasicIrreducible m h) : Nontrivial (GaloisRing h) := by
  have : Fact (Irreducible (h.map (ZMod.castHom (dvd_pow_self p hh.r_pos.ne') (ZMod p)))) :=
    ⟨hh.irreducible_mod_p⟩
  refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
  have h01' : galoisRingModPHom hh 0 = galoisRingModPHom hh 1 := congrArg (galoisRingModPHom hh) h01
  rw [map_zero, map_one] at h01'; exact zero_ne_one h01'
/-- An element of `GaloisRing h` belongs to `(p)` if and only if it is not a unit. -/
theorem mem_span_p_iff_not_isUnit {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))} (hh :
    IsBasicIrreducible m h) (x : GaloisRing h) : x ∈ Ideal.span {(p : GaloisRing h)} ↔ ¬ IsUnit x :=
    by
  have := nontrivial_galoisRing hh
  have : Fact (Irreducible (h.map (ZMod.castHom (dvd_pow_self p hh.r_pos.ne') (ZMod p)))) :=
    ⟨hh.irreducible_mod_p⟩
  refine ⟨fun hx hu ↦ ((mem_span_p_iff_isNilpotent hh x).mp hx).not_isUnit hu, fun hnu ↦ ?_⟩
  by_contra hx
  have hnz : galoisRingModPHom hh x ≠ 0 := by rwa [Ne, galoisRingModPHom_eq_zero_iff hh]
  obtain ⟨z, hz⟩ := galoisRingModPHom_surjective hh (galoisRingModPHom hh x)⁻¹
  have hnil : IsNilpotent (1 - x * z) := by
    rw [← mem_span_p_iff_isNilpotent hh, ← galoisRingModPHom_eq_zero_iff hh,
      map_sub, map_one, map_mul, hz, mul_inv_cancel₀ hnz, sub_self]
  exact hnu (isUnit_of_mul_isUnit_left (by simpa [sub_sub_cancel] using hnil.isUnit_one_sub))
/-- Every Galois ring `GaloisRing h` is a local ring. -/
theorem isLocalRing_galoisRing {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))} (hh :
    IsBasicIrreducible m h) : IsLocalRing (GaloisRing h) := by
  have := nontrivial_galoisRing hh; refine IsLocalRing.of_nonunits_add fun a b ha hb ↦ ?_
  rw [mem_nonunits_iff, ← mem_span_p_iff_not_isUnit hh] at ha hb ⊢; exact Ideal.add_mem _ ha hb
/-- The unique maximal ideal of `GaloisRing h` is `(p)`. -/
theorem maximalIdeal_galoisRing {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))} (hh :
    IsBasicIrreducible m h) : @IsLocalRing.maximalIdeal (GaloisRing h) _ (isLocalRing_galoisRing hh)
    = Ideal.span {(p : GaloisRing h)} := by
  let _ : IsLocalRing (GaloisRing h) := isLocalRing_galoisRing hh
  ext x; rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_span_p_iff_not_isUnit hh]
/-- If `k₁ ≤ k₂`, then `((p : GaloisRing h) ^ k₂) ≤ ((p : GaloisRing h) ^ k₁)`. -/
theorem span_p_pow_antitone {p r : ℕ} {h : Polynomial (ZMod (p ^ r))} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    Ideal.span {((p : GaloisRing h) ^ k₂)} ≤ Ideal.span {((p : GaloisRing h) ^ k₁)} :=
  Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (p : GaloisRing h) hk)
/-- If `x ∈ ((p : GaloisRing h) ^ k)` and `x ∉ ((p : GaloisRing h) ^ (k + 1))`, then `x` differs
from `(p : GaloisRing h) ^ k` by a unit and generates `((p : GaloisRing h) ^ k)`. -/
theorem exists_unit_mul_p_pow_of_mem_not_mem {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^
    r))} (hh : IsBasicIrreducible m h) {k : ℕ} {x : GaloisRing h} (hmem : x ∈ Ideal.span {((p :
    GaloisRing h) ^ k)}) (hnot : x ∉ Ideal.span {((p : GaloisRing h) ^ (k + 1))}) : (∃ u :
    (GaloisRing h)ˣ, x = (u : GaloisRing h) * (p : GaloisRing h) ^ k) ∧ Ideal.span {x} = Ideal.span
    {((p : GaloisRing h) ^ k)} := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hmem; have hy_unit : IsUnit y := by
    by_contra hnu
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp ((mem_span_p_iff_not_isUnit hh y).mpr hnu)
    exact hnot (Ideal.mem_span_singleton.mpr ⟨z, by rw [pow_succ, mul_assoc]⟩)
  refine ⟨⟨hy_unit.unit, by rw [IsUnit.unit_spec, mul_comm]⟩, le_antisymm
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (Ideal.mem_span_singleton.mpr ⟨y, rfl⟩)) ?_⟩
  rw [Submodule.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  exact ⟨↑hy_unit.unit⁻¹, by rw [mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
/-- Every element `x ∈ GaloisRing h` can be written as `u * p ^ k` for some unit `u` and `k ≤ r`, so
`Ideal.span {x} = Ideal.span {((p : GaloisRing h) ^ k)}`. -/
theorem exists_le_r_span_singleton_eq_span_p_pow {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p
    ^ r))} (hh : IsBasicIrreducible m h) (x : GaloisRing h) : ∃ k ≤ r, (∃ u : (GaloisRing h)ˣ, x =
    (u : GaloisRing h) * (p : GaloisRing h) ^ k) ∧ Ideal.span {x} = Ideal.span {((p : GaloisRing h)
    ^ k)} := by
  classical
  by_cases hx : x = 0
  · exact ⟨r, le_rfl, ⟨1, by simp [hx, p_pow_r_eq_zero_galoisRing hh]⟩,
      by simp [hx, p_pow_r_eq_zero_galoisRing hh]⟩
  · have hex : ∃ t : ℕ, x ∉ Ideal.span {((p : GaloisRing h) ^ t)} :=
      ⟨r, by simp [p_pow_r_eq_zero_galoisRing hh, hx]⟩; let t := Nat.find hex
    have ht_spec : x ∉ Ideal.span {((p : GaloisRing h) ^ t)} := Nat.find_spec hex
    have ht_le : t ≤ r := Nat.find_min' hex (by simp [p_pow_r_eq_zero_galoisRing hh, hx])
    have ht_pos : 0 < t := Nat.pos_of_ne_zero fun ht0 ↦ ht_spec <| by
      rw [ht0, pow_zero, Ideal.span_singleton_one]; exact Submodule.mem_top
    let k := t - 1; have hkt : k + 1 = t := Nat.sub_add_cancel ht_pos
    have hmem : x ∈ Ideal.span {((p : GaloisRing h) ^ k)} :=
      Classical.not_not.mp (Nat.find_min hex (by omega))
    exact ⟨k, by omega, exists_unit_mul_p_pow_of_mem_not_mem hh hmem (hkt ▸ ht_spec)⟩
/-- The cardinality of the ideal `((p : GaloisRing h) ^ k)` for `k ≤ r` is `p ^ (m * (r - k))`. -/
theorem card_span_p_pow_galoisRing {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))} (hh :
    IsBasicIrreducible m h) {k : ℕ} (hk : k ≤ r) : Nat.card (Ideal.span {((p : GaloisRing h) ^ k)})
    = p ^ (m * (r - k)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p ^ (r - k)) := ⟨pow_ne_zero (r - k) (Fact.out : p.Prime).ne_zero⟩
  have hpow_mul : p ^ k * p ^ (r - k) = p ^ r := by rw [← pow_add, Nat.add_sub_of_le hk]
  let φ : (Fin m → ZMod (p ^ (r - k))) → Ideal.span {((p : GaloisRing h) ^ k)} := fun c ↦
    ⟨∑ i : Fin m, ((p ^ k * (c i).val : ℕ) : ZMod (p ^ r)) • (galoisRingOmega h) ^ (i : ℕ), by
      rw [mem_span_p_pow_iff_forall_dvd_coeff hh]; intro i
      rw [galoisRingCoeff_sum_pow hh, Nat.cast_mul, Nat.cast_pow]; exact dvd_mul_right _ _⟩
  have hφ_inj : Function.Injective φ := fun c₁ c₂ hc ↦ by
    ext i; have hce := congrArg (fun z : Ideal.span {((p : GaloisRing h) ^ k)} ↦
      galoisRingCoeff hh z.1 i) hc
    dsimp only [φ] at hce; rw [galoisRingCoeff_sum_pow hh, galoisRingCoeff_sum_pow hh] at hce
    have hv1 : p ^ k * (c₁ i).val < p ^ r :=
      hpow_mul ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (c₁ i)) (pow_pos hp_pos k)
    have hv2 : p ^ k * (c₂ i).val < p ^ r :=
      hpow_mul ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (c₂ i)) (pow_pos hp_pos k)
    have hval := congrArg ZMod.val hce
    rw [ZMod.val_natCast_of_lt hv1, ZMod.val_natCast_of_lt hv2] at hval
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos k) hval)
  have hφ_surj : Function.Surjective φ := fun ⟨x, hx⟩ ↦ by
    choose b hb using (mem_span_p_pow_iff_forall_dvd_coeff hh k x).mp hx
    let c : Fin m → ZMod (p ^ (r - k)) := fun i ↦ ((b i).val : ZMod (p ^ (r - k)))
    refine ⟨c, Subtype.ext ?_⟩; dsimp only [φ]
    conv_rhs => rw [galoisRing_eq_sum_coeff hh x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    rw [hb i, Nat.cast_mul, Nat.cast_pow]
    have hmod : (c i).val = (b i).val % p ^ (r - k) := ZMod.val_natCast (n := p ^ (r - k)) (b i).val
    conv_rhs =>
      rw [← ZMod.natCast_zmod_val (b i), (Nat.div_add_mod (b i).val (p ^ (r - k))).symm]
    push_cast; have hzero : ((p : ZMod (p ^ r)) ^ k) *
        (((p : ZMod (p ^ r)) ^ (r - k)) * (((b i).val / p ^ (r - k) : ℕ) : ZMod (p ^ r))) = 0 := by
      rw [← mul_assoc, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, hpow_mul,
        ZMod.natCast_self, zero_mul]
    rw [mul_add, hzero, zero_add, hmod]
  rw [← Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩), Nat.card_fun,
    Nat.card_zmod, Nat.card_fin, ← pow_mul, mul_comm (r - k) m]

/-- The principal ideals `((p : GaloisRing h) ^ k)` for `k : Fin (r + 1)` form a strictly
descending chain `(0) = (p^r) ⊂ (p^(r-1)) ⊂ ... ⊂ (p) ⊂ (1)` of length `r`. -/
theorem strictAnti_span_p_pow {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) :
    StrictAnti (fun k : Fin (r + 1) ↦ Ideal.span {((p : GaloisRing h) ^ (k : ℕ))}) := by
  intro a b hab
  refine lt_of_le_of_ne (span_p_pow_antitone (Nat.le_of_lt hab)) fun heq ↦ ?_
  dsimp only at heq
  have hcard : Nat.card (Ideal.span {((p : GaloisRing h) ^ (b : ℕ))}) =
      Nat.card (Ideal.span {((p : GaloisRing h) ^ (a : ℕ))}) :=
    congrArg (fun I : Ideal (GaloisRing h) ↦ Nat.card I) heq
  rw [card_span_p_pow_galoisRing hh (Nat.lt_succ_iff.mp b.2),
    card_span_p_pow_galoisRing hh (by omega : (a : ℕ) ≤ r)] at hcard
  have hsub := Nat.eq_of_mul_eq_mul_left hh.m_pos
    (Nat.pow_right_injective (Fact.out : p.Prime).one_lt hcard)
  have ha : (a : ℕ) < (b : ℕ) := hab
  have hb : (b : ℕ) ≤ r := Nat.lt_succ_iff.mp b.2
  omega

private lemma pow_add_sq {R : Type*} [CommRing R] (x d : R) :
    ∀ m : ℕ, ∃ q : R, (x + d) ^ m = x ^ m + d * (m : R) * x ^ (m - 1) + d ^ 2 * q
  | 0 => ⟨0, by simp⟩
  | 1 => ⟨0, by simp⟩
  | k + 2 => by
    obtain ⟨q, hq⟩ := pow_add_sq x d (k + 1)
    refine ⟨((k + 1 : ℕ) : R) * x ^ k + x * q + d * q, ?_⟩
    calc (x + d) ^ (k + 2) = (x + d) ^ (k + 1) * (x + d) := by ring
      _ = (x ^ (k + 1) + d * ((k + 1 : ℕ) : R) * x ^ k + d ^ 2 * q) * (x + d) := by rw [hq]; simp
      _ = x ^ (k + 2) + d * ((k + 2 : ℕ) : R) * x ^ (k + 1) +
            d ^ 2 * (((k + 1 : ℕ) : R) * x ^ k + x * q + d * q) := by push_cast; ring
private lemma polynomial_eval_add_sq {R : Type*} [CommRing R] (P : Polynomial R) (x d : R) :
    ∃ q : R, P.eval (x + d) = P.eval x + d * P.derivative.eval x + d ^ 2 * q := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    obtain ⟨q₁, hq₁⟩ := ihP; obtain ⟨q₂, hq₂⟩ := ihQ
    exact ⟨q₁ + q₂, by simp only [Polynomial.eval_add, Polynomial.derivative_add, hq₁, hq₂]; ring⟩
  | monomial n c =>
    obtain ⟨q, hq⟩ := pow_add_sq x d n
    exact ⟨c * q, by simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial, hq]; ring⟩
/-- Uniqueness of Galois rings up to isomorphism: any two Galois rings `GR(p^r, m)` defined by basic
irreducible polynomials `h₁, h₂` of the same degree `m` over `ZMod (p ^ r)` are isomorphic as
`ZMod (p ^ r)`-algebras. -/
theorem nonempty_galoisRing_algEquiv {p r m : ℕ} [Fact p.Prime] {h₁ h₂ : Polynomial (ZMod (p ^ r))}
    (hh₁ : IsBasicIrreducible m h₁) (hh₂ : IsBasicIrreducible m h₂) :
    Nonempty (GaloisRing h₁ ≃ₐ[ZMod (p ^ r)] GaloisRing h₂) := by
  let ψ := ZMod.castHom (dvd_pow_self p hh₁.r_pos.ne') (ZMod p)
  have : Fact (Irreducible (h₁.map ψ)) := ⟨hh₁.irreducible_mod_p⟩
  have : Fact (Irreducible (h₂.map ψ)) := ⟨hh₂.irreducible_mod_p⟩
  let F₁ := AdjoinRoot (h₁.map ψ); let F₂ := AdjoinRoot (h₂.map ψ)
  have : Finite F₁ := Finite.of_equiv _ (galoisRingModPBasis hh₁).equivFun.symm.toEquiv
  have : Finite F₂ := Finite.of_equiv _ (galoisRingModPBasis hh₂).equivFun.symm.toEquiv
  let _ : Fintype F₁ := Fintype.ofFinite F₁; let _ : Fintype F₂ := Fintype.ofFinite F₂
  have hcardF : Fintype.card F₁ = Fintype.card F₂ := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_congr (galoisRingModPBasis hh₁).equivFun.toEquiv,
      Nat.card_congr (galoisRingModPBasis hh₂).equivFun.toEquiv]
  let eF : F₁ ≃ₐ[ZMod p] F₂ := FiniteField.algEquivOfCardEq p hcardF
  let α₀ : F₂ := eF (AdjoinRoot.root (h₁.map ψ))
  have haeval_α₀ : Polynomial.aeval α₀ (h₁.map ψ) = 0 := by
    dsimp [α₀]; rw [Polynomial.aeval_algEquiv, AlgHom.coe_comp, Function.comp_apply,
      AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hderiv_α₀ : Polynomial.aeval α₀ (h₁.map ψ).derivative ≠ 0 := by
    obtain ⟨u, v, huv⟩ := PerfectField.separable_iff_squarefree.mpr hh₁.irreducible_mod_p.squarefree
    intro h0; have h1 := congrArg (Polynomial.aeval α₀) huv
    rw [map_add, map_mul, map_mul, map_one, haeval_α₀, h0, mul_zero, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  let π₂ := galoisRingModPHom hh₂
  have hπ₂_aeval : ∀ (P : Polynomial (ZMod (p ^ r))) (x : GaloisRing h₂),
      π₂ (Polynomial.aeval x P) = Polynomial.aeval (π₂ x) (P.map ψ) := fun P x ↦ by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    congr 1; ext c; simp [π₂, galoisRingModPHom, AdjoinRoot.algebraMap_eq, AdjoinRoot.map_of, ψ]
  obtain ⟨x₀, hx₀⟩ := galoisRingModPHom_surjective hh₂ α₀
  have hderiv_unit : IsUnit (Polynomial.aeval x₀ h₁.derivative) := by
    by_contra hnu; exact hderiv_α₀ <| by
      rw [Polynomial.derivative_map, ← hx₀, ← hπ₂_aeval, galoisRingModPHom_eq_zero_iff hh₂]
      exact (mem_span_p_iff_not_isUnit hh₂ _).mpr hnu
  have hu : (↑hderiv_unit.unit⁻¹ : GaloisRing h₂) * Polynomial.aeval x₀ h₁.derivative = 1 :=
    IsUnit.val_inv_mul hderiv_unit
  have hhensel : ∀ k : ℕ, ∃ x : GaloisRing h₂,
      Polynomial.aeval x h₁ ∈ Ideal.span {((p : GaloisRing h₂) ^ (k + 1))} ∧ π₂ x = α₀ := by
    intro k; induction k with
    | zero =>
      refine ⟨x₀, ?_, hx₀⟩
      rw [pow_one, ← galoisRingModPHom_eq_zero_iff hh₂, hπ₂_aeval, hx₀, haeval_α₀]
    | succ k ih =>
      obtain ⟨x, hx_mem, hx_mod⟩ := ih
      let d := -(Polynomial.aeval x h₁ * (↑hderiv_unit.unit⁻¹ : GaloisRing h₂))
      have hd_mem : d ∈ Ideal.span {((p : GaloisRing h₂) ^ (k + 1))} :=
        Submodule.neg_mem _ (Ideal.mul_mem_right _ _ hx_mem)
      have hd_mod : π₂ d = 0 := by
        have hx1 : Polynomial.aeval x h₁ ∈ Ideal.span {(p : GaloisRing h₂)} := by
          simpa only [pow_one] using span_p_pow_antitone (Nat.succ_le_succ (Nat.zero_le k)) hx_mem
        rw [map_neg, map_mul, (galoisRingModPHom_eq_zero_iff hh₂ _).mpr hx1, zero_mul, neg_zero]
      have hderiv_diff : Polynomial.aeval x₀ h₁.derivative - Polynomial.aeval x h₁.derivative ∈
          Ideal.span {(p : GaloisRing h₂)} := by
        rw [← galoisRingModPHom_eq_zero_iff hh₂, map_sub, hπ₂_aeval, hπ₂_aeval, hx_mod, hx₀,
          sub_self]
      have hstep : Polynomial.aeval x h₁ + d * Polynomial.aeval x h₁.derivative ∈
          Ideal.span {((p : GaloisRing h₂) ^ (k + 2))} := by
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hx_mem
        obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hderiv_diff
        have hid : Polynomial.aeval x h₁ + d * Polynomial.aeval x h₁.derivative =
            Polynomial.aeval x h₁ * (↑hderiv_unit.unit⁻¹ : GaloisRing h₂) *
              (Polynomial.aeval x₀ h₁.derivative - Polynomial.aeval x h₁.derivative) := by
          dsimp [d]; linear_combination -Polynomial.aeval x h₁ * hu
        rw [hid, show k + 2 = (k + 1) + 1 by omega, pow_succ]
        exact Ideal.mem_span_singleton.mpr
          ⟨(↑hderiv_unit.unit⁻¹ : GaloisRing h₂) * a * b, by rw [ha, hb]; ring⟩
      obtain ⟨q, hq⟩ := polynomial_eval_add_sq
        (h₁.map (algebraMap (ZMod (p ^ r)) (GaloisRing h₂))) x d
      have hq' : Polynomial.aeval (x + d) h₁ =
          Polynomial.aeval x h₁ + d * Polynomial.aeval x h₁.derivative + d ^ 2 * q := by
        simpa only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
          Polynomial.derivative_map] using hq
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hd_mem
      have hd2 : d ^ 2 * q ∈ Ideal.span {((p : GaloisRing h₂) ^ (k + 2))} := by
        refine span_p_pow_antitone (by omega : k + 2 ≤ (k + 1) + (k + 1)) ?_
        rw [pow_add]; exact Ideal.mul_mem_right _ _
          (Ideal.mem_span_singleton.mpr ⟨c ^ 2, by rw [hc]; ring⟩)
      exact ⟨x + d, hq' ▸ Ideal.add_mem _ hstep hd2, by rw [map_add, hx_mod, hd_mod, add_zero]⟩
  obtain ⟨xr, hxr_mem, hxr_mod⟩ := hhensel (r - 1)
  have hxr_root : Polynomial.aeval xr h₁ = 0 := by
    rwa [Nat.sub_add_cancel hh₁.r_pos, p_pow_r_eq_zero_galoisRing hh₂, Ideal.span_singleton_zero,
      Submodule.mem_bot] at hxr_mem
  let φ : GaloisRing h₁ →ₐ[ZMod (p ^ r)] GaloisRing h₂ :=
    AdjoinRoot.liftAlgHom h₁ (Algebra.ofId (ZMod (p ^ r)) (GaloisRing h₂)) xr hxr_root
  have hφ_mod : ∀ y : GaloisRing h₁, π₂ (φ y) = eF (galoisRingModPHom hh₁ y) := fun y ↦ by
    conv_lhs => rw [galoisRing_eq_sum_coeff hh₁ y]
    conv_rhs => rw [galoisRing_eq_sum_coeff hh₁ y]
    simp only [map_sum, Algebra.smul_def, map_mul, map_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hω : π₂ (φ (galoisRingOmega h₁)) = eF (galoisRingModPHom hh₁ (galoisRingOmega h₁)) := by
      have hφω : φ (galoisRingOmega h₁) = xr :=
        AdjoinRoot.liftAlgHom_root h₁ (Algebra.ofId (ZMod (p ^ r)) (GaloisRing h₂)) xr hxr_root
      have hπ1 : galoisRingModPHom hh₁ (galoisRingOmega h₁) =
          AdjoinRoot.root (h₁.map (ZMod.castHom (dvd_pow_self p hh₁.r_pos.ne') (ZMod p))) :=
        AdjoinRoot.map_root _ _ _ _
      rw [hφω, hπ1]; exact hxr_mod
    have hc : π₂ (φ (algebraMap (ZMod (p ^ r)) (GaloisRing h₁) (galoisRingCoeff hh₁ y i))) =
        eF (galoisRingModPHom hh₁
          (algebraMap (ZMod (p ^ r)) (GaloisRing h₁) (galoisRingCoeff hh₁ y i))) := by
      rw [φ.commutes]
      simp only [π₂, galoisRingModPHom, AdjoinRoot.algebraMap_eq, AdjoinRoot.map_of]
      rw [← AdjoinRoot.algebraMap_eq, ← AdjoinRoot.algebraMap_eq]
      exact (eF.commutes (ψ (galoisRingCoeff hh₁ y i))).symm
    rw [hc, hω]
  have hφ_inj : Function.Injective φ := fun y₁ y₂ hy ↦ by
    rw [← sub_eq_zero] at hy ⊢; rw [← map_sub] at hy; set y := y₁ - y₂; by_contra hy0
    obtain ⟨k, hkr, ⟨uy, huy⟩, _⟩ := exists_le_r_span_singleton_eq_span_p_pow hh₁ y
    have hlt : k < r := lt_of_le_of_ne hkr fun hkeq ↦ hy0 <| by
      rw [huy, hkeq, p_pow_r_eq_zero_galoisRing hh₁, mul_zero]
    have huy_mod : galoisRingModPHom hh₁ (uy : GaloisRing h₁) ≠ 0 := by
      rw [Ne, galoisRingModPHom_eq_zero_iff hh₁, mem_span_p_iff_not_isUnit hh₁, not_not]
      exact uy.isUnit
    have hφu_unit : IsUnit (φ (uy : GaloisRing h₁)) := by
      by_contra hnu
      have h0 : galoisRingModPHom hh₂ (φ (uy : GaloisRing h₁)) = 0 :=
        (galoisRingModPHom_eq_zero_iff hh₂ _).mpr ((mem_span_p_iff_not_isUnit hh₂ _).mpr hnu)
      exact huy_mod (eF.injective (by rw [← hφ_mod, h0, map_zero]))
    have hpk0 : (p : GaloisRing h₂) ^ k = 0 := by
      have h0 : (φ (uy : GaloisRing h₁)) * (p : GaloisRing h₂) ^ k = 0 := by
        have := congrArg φ huy; rw [hy, map_mul, map_pow, map_natCast] at this; exact this.symm
      calc (p : GaloisRing h₂) ^ k
          = (↑hφu_unit.unit⁻¹ : GaloisRing h₂) *
              ((φ (uy : GaloisRing h₁)) * (p : GaloisRing h₂) ^ k) := by
            rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
        _ = 0 := by rw [h0, mul_zero]
    have hcard_pk := card_span_p_pow_galoisRing hh₂ hkr
    rw [hpk0, Ideal.span_singleton_zero, Nat.card_unique] at hcard_pk
    have hgt1 : 1 < p ^ (m * (r - k)) :=
      Nat.one_lt_pow (Nat.mul_ne_zero hh₁.m_pos.ne' (by omega)) (Fact.out : p.Prime).one_lt
    omega
  have : Finite (GaloisRing h₁) := finite_galoisRing hh₁
  have : Finite (GaloisRing h₂) := finite_galoisRing hh₂
  let _ : Fintype (GaloisRing h₁) := Fintype.ofFinite _
  let _ : Fintype (GaloisRing h₂) := Fintype.ofFinite _
  exact ⟨AlgEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
    simp only [← Nat.card_eq_fintype_card, card_galoisRing hh₁, card_galoisRing hh₂]⟩)⟩
/-- Every ideal `I` of `GaloisRing h` equals `((p : GaloisRing h) ^ k)` for a unique `k ≤ r`. -/
theorem existsUnique_ideal_galoisRing_eq_span_pow {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod
    (p ^ r))} (hh : IsBasicIrreducible m h) (I : Ideal (GaloisRing h)) : ∃! k : ℕ, k ≤ r ∧ I =
    Ideal.span {((p : GaloisRing h) ^ k)} := by
  classical
  have hex : ∃ k : ℕ, k ≤ r ∧ Ideal.span {((p : GaloisRing h) ^ k)} ≤ I :=
    ⟨r, le_rfl, by simp [p_pow_r_eq_zero_galoisRing hh]⟩
  let k := Nat.find hex; obtain ⟨hk_le, hk_sub⟩ := Nat.find_spec hex
  have hI_eq : I = Ideal.span {((p : GaloisRing h) ^ k)} := by
    refine le_antisymm (fun x hx ↦ ?_) hk_sub
    obtain ⟨j, hj_le, _, hj_eq⟩ := exists_le_r_span_singleton_eq_span_p_pow hh x
    exact span_p_pow_antitone (Nat.find_min' hex
      ⟨hj_le, by rw [← hj_eq, Submodule.span_singleton_le_iff_mem]; exact hx⟩)
      (by rw [← hj_eq]; exact Ideal.subset_span (Set.mem_singleton x))
  refine ⟨k, ⟨hk_le, hI_eq⟩, fun j ⟨hj_le, hj_eq⟩ ↦ ?_⟩
  have hcard : Nat.card (Ideal.span {((p : GaloisRing h) ^ j)}) =
      Nat.card (Ideal.span {((p : GaloisRing h) ^ k)}) := by rw [← hj_eq, ← hI_eq]
  rw [card_span_p_pow_galoisRing hh hj_le, card_span_p_pow_galoisRing hh hk_le] at hcard
  have hsub := Nat.eq_of_mul_eq_mul_left hh.m_pos
    (Nat.pow_right_injective (Fact.out : p.Prime).one_lt hcard); omega
/-- Every Galois ring `GaloisRing h` is a principal ideal ring. -/
theorem isPrincipalIdealRing_galoisRing {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) : IsPrincipalIdealRing (GaloisRing h) :=
  ⟨fun I ↦ let ⟨k, ⟨_, hI⟩, _⟩ := existsUnique_ideal_galoisRing_eq_span_pow hh I
    ⟨(p : GaloisRing h) ^ k, hI⟩⟩
/-- `((p : GaloisRing h) ^ (r - 1))` is the unique minimal nonzero ideal of `GaloisRing h`. -/
theorem minimal_ideal_galoisRing {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))} (hh :
    IsBasicIrreducible m h) : Ideal.span {((p : GaloisRing h) ^ (r - 1))} ≠ ⊥ ∧ Nat.card (Ideal.span
    {((p : GaloisRing h) ^ (r - 1))}) = p ^ m ∧ ∀ I : Ideal (GaloisRing h), I ≠ ⊥ → Ideal.span {((p
    : GaloisRing h) ^ (r - 1))} ≤ I := by
  have hr_sub : r - (r - 1) = 1 := by have := hh.r_pos; omega
  have hcard : Nat.card (Ideal.span {((p : GaloisRing h) ^ (r - 1))}) = p ^ m := by
    rw [card_span_p_pow_galoisRing hh (Nat.sub_le r 1), hr_sub, mul_one]
  refine ⟨fun hbot ↦ ?_, hcard, fun I hI ↦ ?_⟩
  · have hc0 : Nat.card (Ideal.span {((p : GaloisRing h) ^ (r - 1))}) = 1 := by
      rw [hbot]; exact Nat.card_unique
    have hgt : 1 < p ^ m := one_lt_pow₀ (Fact.out : p.Prime).one_lt hh.m_pos.ne'; omega
  · obtain ⟨k, ⟨hk_le, rfl⟩, _⟩ := existsUnique_ideal_galoisRing_eq_span_pow hh I
    have hk_ne : k ≠ r := fun hkr ↦ hI (by simp [hkr, p_pow_r_eq_zero_galoisRing hh])
    exact span_p_pow_antitone (by omega)

/-- Every polynomial quotient `GaloisRing h` satisfies the canonical `IsGaloisRing` interface from
`PaperLib.RingTheory.GaloisRing.Categoricity`. -/
theorem isGaloisRing_galoisRing {p r m : ℕ} [Fact p.Prime] {h : Polynomial (ZMod (p ^ r))}
    (hh : IsBasicIrreducible m h) : PaperLib.IsGaloisRing (GaloisRing h) p r m :=
  (PaperLib.isGaloisRing_def (GaloisRing h) p r m).mpr
    ⟨inferInstance, hh.r_pos, hh.m_pos, finite_galoisRing hh, charP_galoisRing hh,
      card_galoisRing hh, isLocalRing_galoisRing hh, maximalIdeal_galoisRing hh⟩

/-- Every polynomial quotient `GaloisRing h` is isomorphic as a ring to the canonical Witt-vector
Galois ring `_root_.GaloisRing p r m`. -/
theorem nonempty_galoisRing_ringEquiv_canonical {p r m : ℕ} [Fact p.Prime]
    {h : Polynomial (ZMod (p ^ r))} (hh : IsBasicIrreducible m h) :
    Nonempty (GaloisRing h ≃+* PaperLib.GaloisRing p r m) :=
  let _ : PaperLib.IsGaloisRing (GaloisRing h) p r m := isGaloisRing_galoisRing hh
  PaperLib.IsGaloisRing.nonempty_ringEquiv_galoisRing

end Papers.arxiv_2109_00735

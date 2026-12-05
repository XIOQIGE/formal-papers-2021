module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Dokchitser and Vladimir Dokchitser,
   "Character formula for conjugacy classes in a coset", arXiv:2105.07247v2,
   https://arxiv.org/abs/2105.07247 (also published in Arithmetic of L-Functions, Proceedings
   of an International Conference held at ICMAT, Madrid, May 2023, EMS Congress Reports, 2024,
   doi:10.4171/ECR/20). Original paper copyright (c) 2021-2024 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Semisimple
public import Papers.arxiv_2105_07247.InversionFormula
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ConjugacyClasses
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Complement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Linear-group and quaternion examples for coset character theory

This module formalizes Example 8 (`SL₂(𝔽_p) ⊴ GL₂(𝔽_p)`) and Remark 3 (`C₂ = Z(Q₈) ⊴ Q₈`) from
Tim Dokchitser and Vladimir Dokchitser, *Character formula for conjugacy classes in a coset*
(`arXiv:2105.07247v2`):

1. **Example 8 (`SL₂(𝔽_p) ⊴ GL₂(𝔽_p)` for prime `p > 2`)**: when `q ∈ GL₂(𝔽_p)` has determinant
   generating `𝔽_pˣ`, every element of `q SL₂(𝔽_p)` is non-scalar and semisimple, the coset
   conjugacy classes `J_q` are classified by trace (`J_q ≃ 𝔽_p`), and by Corollary 6 there are
   exactly `p` irreducible characters of `SL₂(𝔽_p)` extending to `GL₂(𝔽_p)`.
2. **Remark 3 (`N = C₂ ⊴ G = Q₈`)**: `C₂ = Z(Q₈)` has no complement in `Q₈` and its nontrivial
   character has inertia group `Q₈` yet does not extend to any character of `Q₈`, witnessing that
   Theorem 1 applies without Clifford-Fischer splitting or extension hypotheses.

## Source correspondence

* Remark 3 (`clifford.tex`, lines 278–286) and Example 8 (`clifford.tex`, lines 377–382) in
  `clifford.tex` (`arXiv:2105.07247v2`).
-/

public section

namespace Papers.arxiv_2105_07247

open scoped Pointwise Matrix

/-! ### Example 8: `N = SL₂(𝔽_p) ⊴ G = GL₂(𝔽_p)` for prime `p > 2` -/

section ExampleTwo

/-- The general linear group `GL₂(𝔽_p)`. -/
abbrev GL2 (p : ℕ) [Fact (Nat.Prime p)] : Type := GL (Fin 2) (ZMod p)

/-- The special linear subgroup `SL₂(𝔽_p) ⊴ GL₂(𝔽_p)`, realized as `ker det`. -/
def SL2Subgroup (p : ℕ) [Fact (Nat.Prime p)] : Subgroup (GL2 p) :=
  MonoidHom.ker (Matrix.GeneralLinearGroup.det : GL2 p →* (ZMod p)ˣ)

/-- Normality of `SL₂(𝔽_p)` inside `GL₂(𝔽_p)` as the kernel of the determinant homomorphism. -/
instance (p : ℕ) [Fact (Nat.Prime p)] : (SL2Subgroup p).Normal :=
  MonoidHom.normal_ker _

/-- Canonical isomorphism `SL2Subgroup p ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod p)`. -/
def sl2SubgroupEquiv (p : ℕ) [Fact (Nat.Prime p)] :
    SL2Subgroup p ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod p) where
  toFun g := ⟨(g.1 : Matrix (Fin 2) (Fin 2) (ZMod p)), by
    have hdet : Matrix.GeneralLinearGroup.det g.1 = 1 := MonoidHom.mem_ker.mp g.2
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val hdet⟩
  invFun s := ⟨Matrix.SpecialLinearGroup.toGL s, by
    change Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL s) = 1
    exact Units.ext (by simp)⟩
  left_inv g := Subtype.ext (Units.ext rfl)
  right_inv s := Subtype.ext rfl
  map_mul' g₁ g₂ := Subtype.ext rfl

private theorem isMulCommutative_quotient_SL2 (p : ℕ) [Fact (Nat.Prime p)] :
    IsMulCommutative (GL2 p ⧸ SL2Subgroup p) := by
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
  apply QuotientGroup.eq.mpr
  change Matrix.GeneralLinearGroup.det ((g₁ * g₂)⁻¹ * (g₂ * g₁)) = 1
  simp only [map_mul, map_inv]
  rw [mul_comm (Matrix.GeneralLinearGroup.det g₂) (Matrix.GeneralLinearGroup.det g₁),
    inv_mul_cancel]

/-- Existence of `q ∈ GL₂(𝔽_p)` whose determinant generates `𝔽_pˣ` and whose coset generates
`GL₂(𝔽_p) / SL₂(𝔽_p)`. -/
theorem exists_generator_det_GL2 (p : ℕ) [Fact (Nat.Prime p)] :
    ∃ q : GL2 p,
      Subgroup.zpowers (Matrix.GeneralLinearGroup.det q) = ⊤ ∧
        Subgroup.zpowers (QuotientGroup.mk q : GL2 p ⧸ SL2Subgroup p) = ⊤ := by
  obtain ⟨d, hd⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let q : GL2 p := TauCeti.companionGL (0 : ZMod p) d
  have hdet : Matrix.GeneralLinearGroup.det q = d := TauCeti.det_companionGL 0 d
  have hz_d : Subgroup.zpowers d = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact hd x
  refine ⟨q, hdet ▸ hz_d, ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hg_mem : Matrix.GeneralLinearGroup.det g ∈ Subgroup.zpowers d := hz_d ▸ Subgroup.mem_top _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg_mem
  refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
  rw [← QuotientGroup.mk_zpow]
  apply QuotientGroup.eq.mpr
  change Matrix.GeneralLinearGroup.det ((q ^ k)⁻¹ * g) = 1
  rw [map_mul, map_inv, map_zpow, hdet, hk, inv_mul_cancel]

private theorem generator_not_sq_of_prime_gt_two {p : ℕ} [Fact (Nat.Prime p)] (hp : 2 < p)
    {d : (ZMod p)ˣ} (hd : Subgroup.zpowers d = ⊤) (a : ZMod p) :
    (d : ZMod p) ≠ a ^ 2 := by
  intro ha
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at ha
    exact d.ne_zero ha
  let au : (ZMod p)ˣ := Units.mk0 a ha0
  have hd_eq : d = au ^ 2 := Units.ext (by simpa [au] using ha)
  have hp_odd : Odd p := Nat.Prime.odd_of_ne_two Fact.out (by omega)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have h2dvd : 2 ∣ p - 1 := by
    rcases hp_odd with ⟨m, hm⟩
    omega
  obtain ⟨m, hm⟩ := h2dvd
  have hm_pos : 0 < m := by omega
  have hm_lt : m < p - 1 := by omega
  have hdm : d ^ m = 1 := by
    rw [hd_eq, ← pow_mul, ← hm, ← hcard]
    exact pow_card_eq_one
  have hord : orderOf d = p - 1 := by
    rw [← Nat.card_zpowers, hd, Nat.card_congr Subgroup.topEquiv.toEquiv,
      Nat.card_eq_fintype_card, hcard]
  have hdvd : p - 1 ∣ m := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hdm
  exact absurd (Nat.le_of_dvd hm_pos hdvd) (not_le_of_gt hm_lt)

private theorem charpoly_fin_two_eq {F : Type*} [Field F] (M : Matrix (Fin 2) (Fin 2) F) :
    M.charpoly = Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X + Polynomial.C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, ite_true, ite_false,
    one_ne_zero, zero_ne_one, zero_sub, map_add, map_sub, map_mul]
  ring

/-- Every matrix in the generating coset `q SL₂(𝔽_p)` (`p > 2`) is non-scalar. -/
theorem notMem_range_scalar_of_mem_coset_GL2 {p : ℕ} [Fact (Nat.Prime p)] (hp : 2 < p)
    {q : GL2 p} (hq : Subgroup.zpowers (Matrix.GeneralLinearGroup.det q) = ⊤)
    {g : GL2 p} (hg : g ∈ q • (SL2Subgroup p : Set (GL2 p))) :
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)) ∉ Set.range (Matrix.scalar (Fin 2)) := by
  rintro ⟨a, ha⟩
  rcases Set.mem_smul_set.mp hg with ⟨n, hn, rfl⟩
  rw [smul_eq_mul] at ha
  have hdet : Matrix.GeneralLinearGroup.det (q * n) = Matrix.GeneralLinearGroup.det q := by
    rw [map_mul, MonoidHom.mem_ker.mp hn, mul_one]
  have hval : ((Matrix.GeneralLinearGroup.det q : (ZMod p)ˣ) : ZMod p) = a ^ 2 := by
    rw [← hdet, Matrix.GeneralLinearGroup.val_det_apply]
    change ((q * n : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)).det = a ^ 2
    rw [← ha, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin]
  exact generator_not_sq_of_prime_gt_two hp hq a hval

/-- Every matrix in the generating coset `q SL₂(𝔽_p)` (`p > 2`) has squarefree characteristic
polynomial and is therefore semisimple. -/
theorem isSemisimple_of_mem_coset_GL2 {p : ℕ} [Fact (Nat.Prime p)] (hp : 2 < p)
    {q : GL2 p} (hq : Subgroup.zpowers (Matrix.GeneralLinearGroup.det q) = ⊤)
    {g : GL2 p} (hg : g ∈ q • (SL2Subgroup p : Set (GL2 p))) :
    Module.End.IsSemisimple (Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  rcases Set.mem_smul_set.mp hg with ⟨n, hn, rfl⟩
  have hdet : Matrix.GeneralLinearGroup.det (q * n) = Matrix.GeneralLinearGroup.det q := by
    rw [map_mul, MonoidHom.mem_ker.mp hn, mul_one]
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := (q * n : GL2 p)
  have hsq : Squarefree M.charpoly := by
    have hmonic : M.charpoly.Monic := Matrix.charpoly_monic M
    rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hmonic.ne_zero]
    rintro f hf ⟨s, hs⟩
    have hdeg_char : M.charpoly.natDegree = 2 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hne0 : M.charpoly ≠ 0 := hmonic.ne_zero
    have hs0 : s ≠ 0 := fun h ↦ hne0 (by simp [hs, h])
    have hf0 : f ≠ 0 := hf.ne_zero
    have hdeg_mul : M.charpoly.natDegree = f.natDegree + f.natDegree + s.natDegree := by
      rw [hs, mul_assoc, Polynomial.natDegree_mul hf0 (mul_ne_zero hf0 hs0),
        Polynomial.natDegree_mul hf0 hs0]
      ring
    have hf_pos : 0 < f.natDegree := by
      by_contra h0
      have hdeg0 : f.natDegree = 0 := by omega
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
      have hc0 : c ≠ 0 := fun h ↦ hf0 (by simp [h])
      exact hf.not_isUnit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
    have hf_deg : f.natDegree = 1 := by omega
    have hs_deg : s.natDegree = 0 := by omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hs_deg
    let r : ZMod p := -f.coeff 0 / f.leadingCoeff
    have hf_eq : f = Polynomial.C f.leadingCoeff * (Polynomial.X - Polynomial.C r) := by
      have hlin := Polynomial.eq_X_add_C_of_degree_le_one
        (Polynomial.natDegree_le_iff_degree_le.mp hf_deg.le)
      have hlcf : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
      have h1 : f.coeff 1 = f.leadingCoeff := by
        rw [← hf_deg, Polynomial.coeff_natDegree]
      have hC : Polynomial.C (f.coeff 0) = -(Polynomial.C f.leadingCoeff * Polynomial.C r) := by
        rw [← Polynomial.C_mul, ← Polynomial.C_neg]
        congr 1
        simp only [r]
        rw [mul_div_cancel₀ (-f.coeff 0) hlcf, neg_neg]
      conv_lhs => rw [hlin, h1, hC]
      rw [mul_sub, ← sub_eq_add_neg]
    have hlead : M.charpoly.leadingCoeff = 1 := hmonic.leadingCoeff
    rw [hs, ← hc, hf_eq] at hlead
    have hprod_eq :
        Polynomial.C f.leadingCoeff * (Polynomial.X - Polynomial.C r) *
            (Polynomial.C f.leadingCoeff * (Polynomial.X - Polynomial.C r)) * Polynomial.C c =
          Polynomial.C (f.leadingCoeff ^ 2 * c) * (Polynomial.X - Polynomial.C r) ^ 2 := by
      rw [Polynomial.C_mul, Polynomial.C_pow]
      ring
    have hmon2 : ((Polynomial.X - Polynomial.C r) ^ 2).Monic :=
      (Polynomial.monic_X_sub_C r).pow 2
    have hc_eq : f.leadingCoeff ^ 2 * c = 1 := by
      rw [hprod_eq, Polynomial.leadingCoeff_mul_monic hmon2, Polynomial.leadingCoeff_C] at hlead
      exact hlead
    have hchar_eq : M.charpoly = (Polynomial.X - Polynomial.C r) ^ 2 := by
      rw [hs, ← hc, hf_eq, hprod_eq, hc_eq, map_one, one_mul]
    have hdet_sq : ((Matrix.GeneralLinearGroup.det q : (ZMod p)ˣ) : ZMod p) = r ^ 2 := by
      have h0 := congrArg (Polynomial.eval 0) hchar_eq
      rw [charpoly_fin_two_eq] at h0
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, sub_zero, zero_add, zero_sub, neg_sq] at h0
      rw [← hdet, Matrix.GeneralLinearGroup.val_det_apply]
      exact h0
    exact generator_not_sq_of_prime_gt_two hp hq r hdet_sq
  have haeval : Polynomial.aeval (Matrix.toLin' M) M.charpoly = 0 := by
    have hmat : Polynomial.aeval M M.charpoly = 0 := Matrix.aeval_self_charpoly M
    have hpow : ∀ k : ℕ, Matrix.toLin' (M ^ k) = (Matrix.toLin' M) ^ k := fun k ↦
      Matrix.toLin'_pow M k
    have hom :
        ∀ P : Polynomial (ZMod p),
          Matrix.toLin' (Polynomial.aeval M P) = Polynomial.aeval (Matrix.toLin' M) P := by
      intro P
      induction P using Polynomial.induction_on' with
      | add f g hf hg => simp [map_add, hf, hg]
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul, map_smul, hpow]
    rw [← hom M.charpoly, hmat, map_zero]
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq haeval

private def conjTraceGL2 {p : ℕ} [Fact (Nat.Prime p)] : ConjClasses (GL2 p) → ZMod p :=
  Quotient.lift (fun g : GL2 p ↦ (g : Matrix (Fin 2) (Fin 2) (ZMod p)).trace)
    fun _ _ h ↦ TauCeti.trace_val_eq_of_isConj h

private theorem conjTraceGL2_mk {p : ℕ} [Fact (Nat.Prime p)] (g : GL2 p) :
    conjTraceGL2 (ConjClasses.mk g) = (g : Matrix (Fin 2) (Fin 2) (ZMod p)).trace :=
  rfl

/-- Trace classification of coset conjugacy classes: when `p > 2` is prime and `det q` generates
`𝔽_pˣ`, `cosetConjClasses (SL₂(𝔽_p)) q` is in bijection with `𝔽_p`. -/
noncomputable def cosetConjClassesSL2Equiv {p : ℕ} [Fact (Nat.Prime p)] (hp : 2 < p)
    {q : GL2 p} (hq : Subgroup.zpowers (Matrix.GeneralLinearGroup.det q) = ⊤) :
    cosetConjClasses (SL2Subgroup p) q ≃ ZMod p where
  toFun C := conjTraceGL2 C.1
  invFun t :=
    ⟨ConjClasses.mk (TauCeti.companionGL t (Matrix.GeneralLinearGroup.det q)), by
      have : IsMulCommutative (GL2 p ⧸ SL2Subgroup p) := isMulCommutative_quotient_SL2 p
      rw [mk_mem_cosetConjClasses_iff]
      apply QuotientGroup.eq.mpr
      change Matrix.GeneralLinearGroup.det
        ((TauCeti.companionGL t (Matrix.GeneralLinearGroup.det q))⁻¹ * q) = 1
      rw [map_mul, map_inv, TauCeti.det_companionGL, inv_mul_cancel]⟩
  left_inv C := by
    have : IsMulCommutative (GL2 p ⧸ SL2Subgroup p) := isMulCommutative_quotient_SL2 p
    obtain ⟨g, hg⟩ := ConjClasses.exists_rep C.1
    apply Subtype.ext
    change ConjClasses.mk (TauCeti.companionGL (conjTraceGL2 C.1)
      (Matrix.GeneralLinearGroup.det q)) = C.1
    rw [← hg, conjTraceGL2_mk]
    have hg_mem : g ∈ q • (SL2Subgroup p : Set (GL2 p)) := by
      have hmem := C.2
      rw [mem_cosetConjClasses_iff_subset] at hmem
      exact hmem (hg ▸ ConjClasses.mem_carrier_mk)
    have hcomp_mem : TauCeti.companionGL (g : Matrix (Fin 2) (Fin 2) (ZMod p)).trace
        (Matrix.GeneralLinearGroup.det q) ∈ q • (SL2Subgroup p : Set (GL2 p)) := by
      refine Set.mem_smul_set.mpr ⟨q⁻¹ * TauCeti.companionGL
        (g : Matrix (Fin 2) (Fin 2) (ZMod p)).trace (Matrix.GeneralLinearGroup.det q), ?_, ?_⟩
      · change Matrix.GeneralLinearGroup.det (q⁻¹ * TauCeti.companionGL _ _) = 1
        rw [map_mul, map_inv, TauCeti.det_companionGL, inv_mul_cancel]
      · simp [smul_eq_mul]
    rw [ConjClasses.mk_eq_mk_iff_isConj]
    refine (TauCeti.isConj_iff_of_notMem_range_scalar
      (notMem_range_scalar_of_mem_coset_GL2 hp hq hcomp_mem)
      (notMem_range_scalar_of_mem_coset_GL2 hp hq hg_mem)).mpr ⟨?_, ?_⟩
    · simp [TauCeti.trace_companionFinTwo]
    · rcases Set.mem_smul_set.mp hg_mem with ⟨n, hn, rfl⟩
      have hdet_n : Matrix.GeneralLinearGroup.det (q * n) = Matrix.GeneralLinearGroup.det q := by
        rw [map_mul, MonoidHom.mem_ker.mp hn, mul_one]
      rw [smul_eq_mul, ← Matrix.GeneralLinearGroup.val_det_apply,
        ← Matrix.GeneralLinearGroup.val_det_apply, TauCeti.det_companionGL, hdet_n]
  right_inv t := by
    change conjTraceGL2
      (ConjClasses.mk (TauCeti.companionGL t (Matrix.GeneralLinearGroup.det q))) = t
    rw [conjTraceGL2_mk, TauCeti.coe_companionGL, TauCeti.trace_companionFinTwo]

/-- Coset conjugacy-class count: for prime `p > 2` and `det q` generating `𝔽_pˣ`, there are `p`
conjugacy classes in the generating coset `q SL₂(𝔽_p)`. -/
theorem card_cosetConjClasses_SL2 {p : ℕ} [Fact (Nat.Prime p)] (hp : 2 < p)
    {q : GL2 p} (hq : Subgroup.zpowers (Matrix.GeneralLinearGroup.det q) = ⊤) :
    Nat.card (cosetConjClasses (SL2Subgroup p) q) = p := by
  rw [Nat.card_congr (cosetConjClassesSL2Equiv hp hq), Nat.card_zmod]

/-- Extending irreducible characters of `SL₂(𝔽_p)` to `GL₂(𝔽_p)`: for prime `p > 2`, there are
exactly `p` irreducible characters of `SL₂(𝔽_p)` that extend to a character of `GL₂(𝔽_p)`. -/
theorem card_extending_irreps_SL2 {p : ℕ} [Fact (Nat.Prime p)] (hp : 2 < p) :
    Nat.card {τ : TauCeti.irreducibleCharacters ℂ (SL2Subgroup p) //
      ∃ Θ : FDRep ℂ (GL2 p), ∀ n : SL2Subgroup p, Θ.character n = τ.1 n} = p := by
  classical
  obtain ⟨q, hq_det, hq_quot⟩ := exists_generator_det_GL2 p
  rw [card_extending_irreps_eq_card_cosetConjClasses hq_quot,
    card_cosetConjClasses_SL2 hp hq_det]

private theorem mapChar_isIrreducible {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {τ : H → ℂ} (hτ : τ ∈ TauCeti.irreducibleCharacters ℂ H) :
    (τ ∘ e) ∈ TauCeti.irreducibleCharacters ℂ G := by
  obtain ⟨n, r, hr, hchar⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hτ
  let r' : Representation ℂ G (Fin n → ℂ) := r.comp e.toMonoidHom
  have hr' : r'.IsIrreducible := by
    refine { exists_pair_ne := ?_, eq_bot_or_eq_top := fun W ↦ ?_ }
    · have := hr.nontrivial
      obtain ⟨v, hv⟩ := exists_ne (0 : Fin n → ℂ)
      refine ⟨⊥, ⊤, fun h ↦ hv ?_⟩
      have hv' : v ∈ (⊤ : Subrepresentation r').toSubmodule := by
        rw [Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
      rwa [← h, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hv'
    · let W' : Subrepresentation r :=
        ⟨W.toSubmodule, fun s _ hv ↦ by
          simpa [r', e.apply_symm_apply] using W.apply_mem_toSubmodule (e.symm s) hv⟩
      rcases hr.eq_bot_or_eq_top W' with hW | hW
      · exact Or.inl (Subrepresentation.toSubmodule_injective
          (by simpa [W'] using congrArg Subrepresentation.toSubmodule hW))
      · exact Or.inr (Subrepresentation.toSubmodule_injective
          (by simpa [W'] using congrArg Subrepresentation.toSubmodule hW))
  have heq : r'.character = τ ∘ e := funext fun g ↦ by
    change LinearMap.trace ℂ (Fin n → ℂ) (r (e g)) = τ (e g)
    exact congrFun hchar (e g)
  exact heq ▸ TauCeti.character_mem_irreducibleCharacters r'

/-- Extending irreducible characters of bundled `Matrix.SpecialLinearGroup`: for prime `p > 2`,
there are exactly `p` irreducible characters of `Matrix.SpecialLinearGroup (Fin 2) (ZMod p)`
extending to `GL (Fin 2) (ZMod p)` along `Matrix.SpecialLinearGroup.toGL`. -/
theorem card_extending_irreps_SpecialLinearGroup {p : ℕ} [Fact (Nat.Prime p)] (hp : 2 < p) :
    Nat.card {τ : TauCeti.irreducibleCharacters ℂ (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) //
      ∃ Θ : FDRep ℂ (GL2 p),
        ∀ s : Matrix.SpecialLinearGroup (Fin 2) (ZMod p),
          Θ.character (Matrix.SpecialLinearGroup.toGL s) = τ.1 s} = p := by
  classical
  let e := sl2SubgroupEquiv p
  let mapChar :
      TauCeti.irreducibleCharacters ℂ (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) →
        TauCeti.irreducibleCharacters ℂ (SL2Subgroup p) := fun τ ↦
    ⟨τ.1 ∘ e, mapChar_isIrreducible e τ.2⟩
  have hbij : Function.Bijective mapChar := by
    refine ⟨fun τ₁ τ₂ h ↦ Subtype.ext (funext fun s ↦ ?_), fun σ ↦ ?_⟩
    · have := congrFun (congrArg Subtype.val h) (e.symm s)
      simpa [mapChar] using this
    · refine ⟨⟨σ.1 ∘ e.symm, mapChar_isIrreducible e.symm σ.2⟩,
        Subtype.ext (funext fun g ↦ by simp [mapChar])⟩
  let eqv :
      {τ : TauCeti.irreducibleCharacters ℂ (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) //
        ∃ Θ : FDRep ℂ (GL2 p),
          ∀ s : Matrix.SpecialLinearGroup (Fin 2) (ZMod p),
            Θ.character (Matrix.SpecialLinearGroup.toGL s) = τ.1 s} ≃
      {τ : TauCeti.irreducibleCharacters ℂ (SL2Subgroup p) //
        ∃ Θ : FDRep ℂ (GL2 p), ∀ n : SL2Subgroup p, Θ.character n = τ.1 n} :=
    { toFun := fun x ↦ ⟨mapChar x.1, x.2.elim fun Θ hΘ ↦ ⟨Θ, fun n ↦ by
        have h1 : (n : GL2 p) = Matrix.SpecialLinearGroup.toGL (e n) := Units.ext rfl
        rw [h1]
        exact hΘ (e n)⟩⟩
      invFun := fun y ↦ ⟨(Equiv.ofBijective mapChar hbij).symm y.1, y.2.elim fun Θ hΘ ↦
        ⟨Θ, fun s ↦ by
          have hinv := (Equiv.ofBijective mapChar hbij).apply_symm_apply y.1
          have hval := congrFun (congrArg Subtype.val hinv) (e.symm s)
          have htoGL : (e.symm s).1 = Matrix.SpecialLinearGroup.toGL s := Units.ext rfl
          rw [← htoGL, hΘ (e.symm s)]
          change y.1.1 (e.symm s) = ((Equiv.ofBijective mapChar hbij).symm y.1).1 s
          exact hval.symm⟩⟩
      left_inv := fun x ↦ Subtype.ext ((Equiv.ofBijective mapChar hbij).symm_apply_apply x.1)
      right_inv := fun y ↦
        Subtype.ext ((Equiv.ofBijective mapChar hbij).apply_symm_apply y.1) }
  rw [Nat.card_congr eqv, card_extending_irreps_SL2 hp]

end ExampleTwo

/-! ### Remark 3: Non-splitting and non-extension in `N = C₂ ⊴ G = Q₈` -/

section RemarkOne

/-- The quaternion group `Q₈` of order `8`. -/
abbrev Q8 : Type := QuaternionGroup 2

/-- The central subgroup `C₂ = Z(Q₈)` of order `2`. -/
abbrev C2Center : Subgroup Q8 := Subgroup.center Q8

private theorem mem_C2Center_iff (x : Q8) :
    x ∈ C2Center ↔ x = QuaternionGroup.a 0 ∨ x = QuaternionGroup.a 2 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hx
    have hxa := hx (QuaternionGroup.xa 0)
    have ha1 := hx (QuaternionGroup.a 1)
    rcases x with i | i
    · have h1 : (QuaternionGroup.xa (0 + i) : Q8) = QuaternionGroup.xa (0 - i) := by
        simpa only [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a] using hxa
      injection h1 with h1'
      have hi : i = -i := by simpa [sub_eq_add_neg] using h1'
      have hcases : ∀ k : ZMod (2 * 2), k = -k → k = 0 ∨ k = 2 := by decide
      rcases hcases i hi with rfl | rfl <;> simp
    · exfalso
      have h1 : (QuaternionGroup.xa (i - 1) : Q8) = QuaternionGroup.xa (i + 1) := by
        simpa [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a] using ha1
      have h2 : i - 1 = i + 1 := by
        injection h1
      have hf : ∀ k : ZMod (2 * 2), k - 1 = k + 1 → False := by decide
      exact hf i h2
  · rintro (rfl | rfl) g
    · simp
    · rcases g with i | i
      · simp [QuaternionGroup.a_mul_a, add_comm]
      · simp only [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]
        have h2 : ∀ k : ZMod (2 * 2), k - 2 = k + 2 := by decide
        rw [h2 i]

private theorem sq_eq_a2_of_notMem_C2Center {x : Q8} (hx : x ∉ C2Center) :
    x ^ 2 = QuaternionGroup.a 2 := by
  rw [mem_C2Center_iff] at hx
  rcases x with i | i
  · have h13 : i = 1 ∨ i = 3 := by
      have h' : ∀ k : ZMod (2 * 2),
          ¬((QuaternionGroup.a k : Q8) = QuaternionGroup.a 0 ∨
            (QuaternionGroup.a k : Q8) = QuaternionGroup.a 2) → k = 1 ∨ k = 3 := by
        decide
      exact h' i hx
    rcases h13 with rfl | rfl <;> decide
  · simp [QuaternionGroup.xa_sq]

/-- The central subgroup `C₂ = Z(Q₈)` has order `2`. -/
theorem card_C2Center : Nat.card C2Center = 2 := by
  let S : Finset Q8 := {QuaternionGroup.a 0, QuaternionGroup.a 2}
  have hne : (QuaternionGroup.a 0 : Q8) ≠ QuaternionGroup.a 2 := by decide
  have hS : (S : Set Q8) = (C2Center : Set Q8) := by
    ext x; simp [S, mem_C2Center_iff]
  have hS_card : Nat.card (S : Set Q8) = 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hne]
  change Nat.card (C2Center : Set Q8) = 2
  rw [← hS, hS_card]

/-- The quotient `Q₈ ⧸ Z(Q₈)` is commutative. -/
theorem isMulCommutative_quotient_C2Center : IsMulCommutative (Q8 ⧸ C2Center) := by
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
  apply QuotientGroup.eq.mpr
  rw [mem_C2Center_iff]
  revert g₁ g₂
  decide

/-- Non-splitting of `Z(Q₈)` in `Q₈`: `C₂ = Z(Q₈)` has no subgroup complement in `Q₈`. -/
theorem not_exists_isComplement_C2Center :
    ¬ ∃ H : Subgroup Q8, C2Center.IsComplement' H := by
  rintro ⟨H, hH⟩
  have hcard_mul := hH.card_mul_card
  have hQ8 : Nat.card Q8 = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  rw [card_C2Center, hQ8] at hcard_mul
  have hH_card : Nat.card H = 4 := by omega
  have hH_ne : H ≠ ⊥ := by
    intro hbot
    rw [hbot, Nat.card_unique] at hH_card
    norm_num at hH_card
  rw [Subgroup.ne_bot_iff_exists_ne_one] at hH_ne
  obtain ⟨⟨x, hxH⟩, hx1⟩ := hH_ne
  have hx1' : x ≠ 1 := fun h ↦ hx1 (Subtype.ext h)
  have hx_not : x ∉ C2Center := fun hxC ↦
    hx1' ((Subgroup.mem_bot.mp (hH.disjoint.le_bot (Subgroup.mem_inf.mpr ⟨hxC, hxH⟩))))
  have ha2_H : (QuaternionGroup.a 2 : Q8) ∈ H := by
    rw [← sq_eq_a2_of_notMem_C2Center hx_not]
    exact H.pow_mem hxH 2
  have ha2_C : (QuaternionGroup.a 2 : Q8) ∈ C2Center :=
    (mem_C2Center_iff _).mpr (Or.inr rfl)
  have ha2_bot : (QuaternionGroup.a 2 : Q8) = (1 : Q8) :=
    Subgroup.mem_bot.mp (hH.disjoint.le_bot (Subgroup.mem_inf.mpr ⟨ha2_C, ha2_H⟩))
  have hne : (QuaternionGroup.a 2 : Q8) ≠ 1 := by decide
  exact hne ha2_bot

private noncomputable def nontrivialHomC2CenterFun (n : C2Center) : ℂˣ :=
  let _ := Classical.propDecidable (n.1 = QuaternionGroup.a 0)
  if n.1 = QuaternionGroup.a 0 then 1 else -1

private theorem nontrivialHomC2CenterFun_of_eq {n : C2Center}
    (hn : n.1 = QuaternionGroup.a 0) : nontrivialHomC2CenterFun n = 1 := by
  dsimp only [nontrivialHomC2CenterFun]
  exact ite_eq_left hn

private theorem nontrivialHomC2CenterFun_of_ne {n : C2Center}
    (hn : n.1 ≠ QuaternionGroup.a 0) : nontrivialHomC2CenterFun n = -1 := by
  dsimp only [nontrivialHomC2CenterFun]
  exact ite_eq_right hn

private noncomputable def nontrivialHomC2Center : C2Center →* ℂˣ where
  toFun := nontrivialHomC2CenterFun
  map_one' := nontrivialHomC2CenterFun_of_eq rfl
  map_mul' n₁ n₂ := by
    have h1 := (mem_C2Center_iff n₁.1).mp n₁.2
    have h2 := (mem_C2Center_iff n₂.1).mp n₂.2
    have hne : (QuaternionGroup.a 2 : Q8) ≠ QuaternionGroup.a 0 := by decide
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have hm : (n₁ * n₂).1 = QuaternionGroup.a 0 := by
        change n₁.1 * n₂.1 = QuaternionGroup.a 0
        rw [h1, h2]; decide
      rw [nontrivialHomC2CenterFun_of_eq hm, nontrivialHomC2CenterFun_of_eq h1,
        nontrivialHomC2CenterFun_of_eq h2, one_mul]
    · have hm : (n₁ * n₂).1 = QuaternionGroup.a 2 := by
        change n₁.1 * n₂.1 = QuaternionGroup.a 2
        rw [h1, h2]; decide
      rw [nontrivialHomC2CenterFun_of_ne (hm ▸ hne), nontrivialHomC2CenterFun_of_eq h1,
        nontrivialHomC2CenterFun_of_ne (h2 ▸ hne), one_mul]
    · have hm : (n₁ * n₂).1 = QuaternionGroup.a 2 := by
        change n₁.1 * n₂.1 = QuaternionGroup.a 2
        rw [h1, h2]; decide
      rw [nontrivialHomC2CenterFun_of_ne (hm ▸ hne), nontrivialHomC2CenterFun_of_ne (h1 ▸ hne),
        nontrivialHomC2CenterFun_of_eq h2, mul_one]
    · have hm : (n₁ * n₂).1 = QuaternionGroup.a 0 := by
        change n₁.1 * n₂.1 = QuaternionGroup.a 0
        rw [h1, h2]; decide
      rw [nontrivialHomC2CenterFun_of_eq hm, nontrivialHomC2CenterFun_of_ne (h1 ▸ hne),
        nontrivialHomC2CenterFun_of_ne (h2 ▸ hne)]
      simp

/-- The nontrivial irreducible character of `C₂ = Z(Q₈)`. -/
noncomputable def nontrivialCharC2Center : TauCeti.irreducibleCharacters ℂ C2Center :=
  ⟨fun n ↦ (nontrivialHomC2Center n : ℂ), by
    have hchar : (FDRep.ofLinearCharacter (k := ℂ) nontrivialHomC2Center).character =
        fun n ↦ (nontrivialHomC2Center n : ℂ) :=
      funext fun n ↦ FDRep.char_ofLinearCharacter _ n
    rw [← hchar]
    exact FDRep.character_mem_irreducibleCharacters _⟩

/-- Non-extension despite full inertia group: the nontrivial irreducible character of
`C₂ = Z(Q₈)` is `Q₈`-invariant (has inertia group `Q₈`), yet does not extend to any character
of `Q₈`. -/
theorem nontrivialCharC2Center_invariant_and_not_extends :
    (∀ (g : Q8) (n : C2Center),
      nontrivialCharC2Center.1 ⟨g * n.1 * g⁻¹,
        (inferInstance : C2Center.Normal).conj_mem _ n.2 g⟩ =
        nontrivialCharC2Center.1 n) ∧
      ¬ ∃ Θ : FDRep ℂ Q8, ∀ n : C2Center, Θ.character n = nontrivialCharC2Center.1 n := by
  constructor
  · intro g n
    have hconj : g * n.1 * g⁻¹ = n.1 := by
      rw [Subgroup.mem_center_iff.mp n.2 g, mul_inv_cancel_right]
    exact congrArg nontrivialCharC2Center.1 (Subtype.ext hconj)
  · rintro ⟨Θ, hΘ⟩
    have hdim1 : (Module.finrank ℂ Θ.V : ℂ) = 1 := by
      have h1 := hΘ 1
      have hchar1 : Θ.character 1 = (Module.finrank ℂ Θ.V : ℂ) := by
        change LinearMap.trace ℂ Θ.V (Θ.ρ 1) = _
        rw [map_one, Module.End.one_eq_id, LinearMap.trace_id]
      rw [← hchar1]
      have htau1 : nontrivialCharC2Center.1 1 = 1 := by
        change ((nontrivialHomC2Center 1 : ℂˣ) : ℂ) = 1
        rw [map_one, Units.val_one]
      exact h1.trans htau1
    have hfin1 : Module.finrank ℂ Θ.V = 1 := by exact_mod_cast hdim1
    have hcomm : ∀ A B : Module.End ℂ Θ.V, Commute A B := fun A B ↦ by
      have hne_v : Nontrivial Θ.V := Module.nontrivial_of_finrank_eq_succ hfin1
      obtain ⟨v, hv⟩ := exists_ne (0 : Θ.V)
      have hspan := (finrank_eq_one_iff_of_ne_zero' v hv).mp hfin1
      have hA : ∃ a : ℂ, A = a • LinearMap.id := by
        obtain ⟨a, ha⟩ := hspan (A v)
        refine ⟨a, LinearMap.ext fun w ↦ ?_⟩
        obtain ⟨c, rfl⟩ := hspan w
        rw [map_smul, LinearMap.smul_apply, map_smul, ← ha, LinearMap.id_apply, smul_comm]
      have hB : ∃ b : ℂ, B = b • LinearMap.id := by
        obtain ⟨b, hb⟩ := hspan (B v)
        refine ⟨b, LinearMap.ext fun w ↦ ?_⟩
        obtain ⟨c, rfl⟩ := hspan w
        rw [map_smul, LinearMap.smul_apply, map_smul, ← hb, LinearMap.id_apply, smul_comm]
      rcases hA with ⟨a, rfl⟩
      rcases hB with ⟨b, rfl⟩
      ext w
      simp [mul_apply_eq_comp, smul_comm a b]
    let a2C : C2Center := ⟨QuaternionGroup.a 2, (mem_C2Center_iff _).mpr (Or.inr rfl)⟩
    have ha2_comm : a2C.1 = (QuaternionGroup.xa 0 : Q8) * QuaternionGroup.a 1 *
        (QuaternionGroup.xa 0 : Q8)⁻¹ * (QuaternionGroup.a 1 : Q8)⁻¹ := by
      decide
    have hρ_a2 : Θ.ρ a2C.1 = 1 := by
      rw [ha2_comm, map_mul, map_mul, map_mul]
      rw [(hcomm (Θ.ρ (QuaternionGroup.xa 0)) (Θ.ρ (QuaternionGroup.a 1))).eq,
        mul_assoc (Θ.ρ (QuaternionGroup.a 1)) (Θ.ρ (QuaternionGroup.xa 0)),
        mul_assoc (Θ.ρ (QuaternionGroup.a 1)),
        ← map_mul Θ.ρ (QuaternionGroup.xa 0) (QuaternionGroup.xa 0)⁻¹,
        mul_inv_cancel, map_one, one_mul,
        ← map_mul Θ.ρ (QuaternionGroup.a 1) (QuaternionGroup.a 1)⁻¹,
        mul_inv_cancel, map_one]
    have hchar_a2 : Θ.character a2C = 1 := by
      change LinearMap.trace ℂ Θ.V (Θ.ρ a2C.1) = 1
      rw [hρ_a2, Module.End.one_eq_id, LinearMap.trace_id, hfin1, Nat.cast_one]
    have htau_a2 : nontrivialCharC2Center.1 a2C = -1 := by
      have hne : (QuaternionGroup.a 2 : Q8) ≠ QuaternionGroup.a 0 := by decide
      change ((nontrivialHomC2CenterFun a2C : ℂˣ) : ℂ) = -1
      rw [nontrivialHomC2CenterFun_of_ne (show a2C.1 ≠ QuaternionGroup.a 0 from hne)]
      simp
    have hcontr := hΘ a2C
    rw [hchar_a2, htau_a2] at hcontr
    norm_num at hcontr

end RemarkOne

end Papers.arxiv_2105_07247

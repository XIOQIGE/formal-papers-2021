module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farrokh Labib, "Stabilizer rank and
   higher-order Fourier analysis", arXiv:2107.10551, https://arxiv.org/abs/2107.10551, DOI:
   https://doi.org/10.22331/q-2022-02-09-645. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2107_10551.Defs
public import Papers.arxiv_2107_10551.NonclassicalPoly

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structure of Stabilizer States as Quadratic Forms on Affine Subspaces (Section 3.1)

This module proves Theorems 3.2 and 3.3 of Farrokh Labib,
*Stabilizer rank and higher-order Fourier analysis* (`arXiv:2107.10551`, Section 3.1),
characterizing `n`-qudit Pauli / Weyl–Heisenberg stabilizer states over any prime dimension `p` as
quadratic forms on affine subspaces of `𝔽_p^n`.

## Main results

* `dotOrth`, `finrank_dotOrth_add`, `natCard_affineSubspace`, `affinePhaseSum_ofLp`,
  `norm_affinePhaseSum_eq_one`: orthogonal-complement dimension and affine-support phase sum API.
* `stabilizerState_structure`: unified Weyl–Heisenberg structure theorem for all primes `p`.
* `stabilizerState_qubit_representation`: Theorem 3.2 (`thm:bravyi2016`) for Pauli stabilizer
  states (`p = 2`, quadratic form `Q : H → ZMod 8`).
* `stabilizerState_odd_prime_representation`: Theorem 3.3 (`thm:stabstates_quadraticPolys`,
  Hostens–Dehaene–De Moor / Gross) for odd primes `p`.
* `isStabilizerState_ket`, `exists_stabilizer_decomp`, `stabilizerRank_pos_of_ne_zero`:
  computational basis states are stabilizer states, so `stabilizerRank` is always attained and
  positive for nonzero states.
-/

public section

namespace Papers.arxiv_2107_10551

/-! ### Helper Lemmas on Weyl–Heisenberg Powers, Orthocomplements, and Affine Phase Sums -/

section Helpers

variable {p n : ℕ} [hp : Fact p.Prime]

private theorem wh_pow_x (g : WeylHeisenbergGroup p n) (m : ℕ) :
    (g ^ m).x = m • g.x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, WeylHeisenbergGroup.mul_x, ih, add_nsmul, one_nsmul]

private theorem wh_pow_z (g : WeylHeisenbergGroup p n) (m : ℕ) :
    (g ^ m).z = m • g.z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, WeylHeisenbergGroup.mul_z, ih, add_nsmul, one_nsmul]

private theorem wh_pow_phase_of_x_eq_zero {g : WeylHeisenbergGroup p n} (hx : g.x = 0) (m : ℕ) :
    (g ^ m).phase = m • g.phase := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, WeylHeisenbergGroup.mul_phase, ih, hx, dotProduct_zero, map_zero, add_zero,
      add_nsmul, one_nsmul]

private theorem exists_phaseEmbed_of_p_nsmul_eq_zero {t : ZMod (phaseMod p)}
    (ht : p • t = 0) : ∃ c : ZMod p, phaseEmbed p c = t := by
  have hcir : p • ZMod.toAddCircle t = 0 := by
    rw [← map_nsmul, ht, map_zero]
  rcases exists_toAddCircle_of_nsmul_eq_zero (p := p) hcir with ⟨c, hc⟩
  refine ⟨c, ZMod.toAddCircle_injective (phaseMod p) ?_⟩
  rw [toAddCircle_phaseEmbed, hc]

/-- Orthogonal complement with respect to the standard dot product on `𝔽_p^n`. -/
def dotOrth (V : Submodule (ZMod p) (Fin n → ZMod p)) :
    Submodule (ZMod p) (Fin n → ZMod p) where
  carrier := { v | ∀ w ∈ V, w ⬝ᵥ v = 0 }
  zero_mem' := fun w _ ↦ dotProduct_zero w
  add_mem' := fun hu hv w hw ↦ by rw [dotProduct_add, hu w hw, hv w hw, add_zero]
  smul_mem' := fun c _ hv w hw ↦ by rw [dotProduct_smul, hv w hw, smul_zero]

theorem mem_dotOrth_iff {V : Submodule (ZMod p) (Fin n → ZMod p)} {v : Fin n → ZMod p} :
    v ∈ dotOrth V ↔ ∀ w ∈ V, w ⬝ᵥ v = 0 := Iff.rfl

theorem finrank_dotOrth_add (V : Submodule (ZMod p) (Fin n → ZMod p)) :
    Module.finrank (ZMod p) (dotOrth V) + Module.finrank (ZMod p) V = n := by
  let dotMap : (Fin n → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) (Fin n → ZMod p) :=
    { toFun := fun v ↦
        { toFun := fun u ↦ u ⬝ᵥ v
          map_add' := fun u₁ u₂ ↦ add_dotProduct u₁ u₂ v
          map_smul' := fun c u ↦ by simp [smul_dotProduct] }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun u ↦ dotProduct_add u v₁ v₂
      map_smul' := fun c v ↦ LinearMap.ext fun u ↦ by simp [dotProduct_smul] }
  have hdot_inj : Function.Injective dotMap := by
    intro v₁ v₂ h12
    ext i
    have hi := LinearMap.congr_fun h12 (Pi.single i (1 : ZMod p))
    simpa [dotMap] using hi
  have hdot_surj : Function.Surjective dotMap := by
    have : Finite (Module.Dual (ZMod p) (Fin n → ZMod p)) :=
      Finite.of_injective DFunLike.coe DFunLike.coe_injective
    let _ : Fintype (Module.Dual (ZMod p) (Fin n → ZMod p)) := Fintype.ofFinite _
    have hcard : Fintype.card (Fin n → ZMod p) =
        Fintype.card (Module.Dual (ZMod p) (Fin n → ZMod p)) := by
      rw [Module.card_eq_pow_finrank (K := ZMod p) (V := Fin n → ZMod p),
        Module.card_eq_pow_finrank (K := ZMod p) (V := Module.Dual (ZMod p) (Fin n → ZMod p)),
        Subspace.dual_finrank_eq]
    exact ((Fintype.bijective_iff_injective_and_card dotMap).mpr ⟨hdot_inj, hcard⟩).2
  let Ψ : (Fin n → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) V :=
    { toFun := fun v ↦ (dotMap v).comp V.subtype
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun w ↦ by simp [map_add]
      map_smul' := fun c v ↦ LinearMap.ext fun w ↦ by simp [map_smul] }
  have hΨ_surj : Function.Surjective Ψ := by
    have hker : LinearMap.ker V.subtype = ⊥ := Submodule.ker_subtype V
    rcases LinearMap.exists_leftInverse_of_injective V.subtype hker with ⟨π, hπ⟩
    intro f
    rcases hdot_surj (f.comp π) with ⟨v, hv⟩
    refine ⟨v, LinearMap.ext fun w ↦ ?_⟩
    change (dotMap v) (V.subtype w) = f w
    rw [hv]
    have hw : π (V.subtype w) = w := LinearMap.congr_fun hπ w
    change f (π (V.subtype w)) = f w
    rw [hw]
  have hker_eq : LinearMap.ker Ψ = dotOrth V := by
    ext v
    rw [LinearMap.mem_ker, mem_dotOrth_iff]
    constructor
    · intro hv w hw
      exact LinearMap.congr_fun hv ⟨w, hw⟩
    · intro hv
      exact LinearMap.ext fun w ↦ hv w.1 w.2
  have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
  have hrange : LinearMap.range Ψ = ⊤ := LinearMap.range_eq_top.mpr hΨ_surj
  rw [hrange, finrank_top, Subspace.dual_finrank_eq, hker_eq] at hrn
  simp only [Module.finrank_pi, Fintype.card_fin] at hrn
  omega

theorem natCard_affineSubspace {H : AffineSubspace (ZMod p) (Fin n → ZMod p)}
    (hne : (H : Set (Fin n → ZMod p)).Nonempty) :
    Nat.card H = p ^ Module.finrank (ZMod p) H.direction := by
  rcases hne with ⟨x₀, hx₀⟩
  let e : H.direction ≃ H :=
    { toFun := fun v ↦ ⟨x₀ + v.1, by
        have hm : v.1 +ᵥ x₀ ∈ H := AffineSubspace.vadd_mem_of_mem_direction v.2 hx₀
        simpa [vadd_eq_add, add_comm] using hm⟩
      invFun := fun x ↦ ⟨x.1 - x₀, by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction x.2 hx₀⟩
      left_inv := fun v ↦ by ext; simp
      right_inv := fun x ↦ by ext; simp }
  rw [← Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod p) (V := H.direction),
    Nat.card_zmod]

private theorem affinePhaseSum_ofLp {H : AffineSubspace (ZMod p) (Fin n → ZMod p)}
    [DecidablePred (· ∈ H)] (γ : ℂ) (Q : H → UnitAddCircle) (y : Fin n → ZMod p) :
    (γ • (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ •
      ∑ᶠ x : H, phase (Q x) • Cslib.Quantum.ket (x : Fin n → ZMod p)).ofLp y =
      if hy : y ∈ H then
        γ * (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ *
          phase (Q ⟨y, hy⟩)
      else 0 := by
  have hsum :
      (∑ᶠ x : H, phase (Q x) • Cslib.Quantum.ket (x : Fin n → ZMod p)).ofLp y =
        if hy : y ∈ H then phase (Q ⟨y, hy⟩) else 0 := by
    rw [finsum_eq_sum_of_fintype]
    have hofLp :
        (∑ x : H, phase (Q x) • Cslib.Quantum.ket (x : Fin n → ZMod p)).ofLp y =
          ∑ x : H, phase (Q x) * (Cslib.Quantum.ket (x : Fin n → ZMod p)).ofLp y := by
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
    rw [hofLp]
    split_ifs with hy
    · rw [Finset.sum_eq_single ⟨y, hy⟩]
      · simp [Cslib.Quantum.ket_apply]
      · intro x _ hxy
        have hne : y ≠ (x : Fin n → ZMod p) := fun h ↦ hxy (Subtype.ext h.symm)
        simp [Cslib.Quantum.ket_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hne : y ≠ (x : Fin n → ZMod p) := fun h ↦ hy (h ▸ x.2)
      simp [Cslib.Quantum.ket_apply, hne]
  change γ * ((((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ *
      (∑ᶠ x : H, phase (Q x) • Cslib.Quantum.ket (x : Fin n → ZMod p)).ofLp y) = _
  rw [hsum]
  split_ifs
  · ring
  · simp

/-- Coordinate evaluation of a scaled affine-support phase sum inside `H`. -/
theorem affinePhaseSum_ofLp_mem {H : AffineSubspace (ZMod p) (Fin n → ZMod p)}
    (γ : ℂ) (Q : H → UnitAddCircle) {y : Fin n → ZMod p} (hy : y ∈ H) :
    (γ • (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ •
      ∑ᶠ x : H, phase (Q x) • Cslib.Quantum.ket (x : Fin n → ZMod p)).ofLp y =
      γ * (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ *
        phase (Q ⟨y, hy⟩) := by
  classical
  rw [affinePhaseSum_ofLp]
  simp only [hy, ↓reduceDIte]

/-- Coordinate evaluation of a scaled affine-support phase sum outside `H`. -/
theorem affinePhaseSum_ofLp_notMem {H : AffineSubspace (ZMod p) (Fin n → ZMod p)}
    (γ : ℂ) (Q : H → UnitAddCircle) {y : Fin n → ZMod p} (hy : y ∉ H) :
    (γ • (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ •
      ∑ᶠ x : H, phase (Q x) • Cslib.Quantum.ket (x : Fin n → ZMod p)).ofLp y = 0 := by
  classical
  rw [affinePhaseSum_ofLp]
  simp only [hy, ↓reduceDIte]

/-- Any normalized affine-support phase state has Euclidean norm `1`. -/
theorem norm_affinePhaseSum_eq_one {H : AffineSubspace (ZMod p) (Fin n → ZMod p)}
    (hne : (H : Set (Fin n → ZMod p)).Nonempty) {γ : ℂ} (hγ : ‖γ‖ = 1)
    (Q : H → UnitAddCircle) :
    ‖γ • (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ •
      ∑ᶠ x : H, phase (Q x) • Cslib.Quantum.ket (x : Fin n → ZMod p)‖ = 1 := by
  classical
  set ψ : EuclideanSpace ℂ (Fin n → ZMod p) :=
    γ • (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ •
      ∑ᶠ x : H, phase (Q x) • Cslib.Quantum.ket (x : Fin n → ZMod p)
  have hsq : ‖ψ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ y : Fin n → ZMod p, ‖ψ.ofLp y‖ ^ 2 =
        if y ∈ H then ((p : ℝ) ^ Module.finrank (ZMod p) H.direction)⁻¹ else 0 := by
      intro y
      rw [affinePhaseSum_ofLp]
      split_ifs with hy
      · simp only [norm_mul, hγ, one_mul, norm_phase, mul_one, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]
        rw [inv_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
      · simp
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun y : Fin n → ZMod p ↦ y ∈ H)).card =
        p ^ Module.finrank (ZMod p) H.direction := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact natCard_affineSubspace hne
    rw [hcard, Nat.cast_pow]
    have hp0 : (p : ℝ) ^ Module.finrank (ZMod p) H.direction ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    exact mul_inv_cancel₀ hp0
  have hres : ‖ψ‖ = 1 := by nlinarith [norm_nonneg ψ, hsq]
  exact hres

end Helpers

/-! ### Unified Structure Theorem for All Prime Dimensions `p` -/

section UnifiedStabilizer

variable {p n : ℕ} [hp : Fact p.Prime]

/-- Unified structure theorem for `n`-qudit Pauli / Weyl–Heisenberg stabilizer states over any
prime `p`: every stabilizer state `φ` has a unique nonempty affine support `H ⊆ 𝔽_p^n`, a unit
global phase `γ`, and a `ZMod (phaseMod p)`-valued quadratic form `Q : H → ZMod (phaseMod p)`
representing its amplitudes. -/
theorem stabilizerState_structure {φ : EuclideanSpace ℂ (Fin n → ZMod p)}
    (hφ : IsStabilizerState p n φ) :
    ∃ (H : AffineSubspace (ZMod p) (Fin n → ZMod p)),
      (H : Set (Fin n → ZMod p)).Nonempty ∧
      (∀ x : Fin n → ZMod p, x ∈ H ↔ φ.ofLp x ≠ 0) ∧
      ∃ (γ : ℂ) (Q : H → ZMod (phaseMod p)),
        ‖γ‖ = 1 ∧ IsQuadraticFormOn H Q ∧
        φ = γ • (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ •
          ∑ᶠ x : H, phase (ZMod.toAddCircle (Q x)) • Cslib.Quantum.ket (x : Fin n → ZMod p) := by
  classical
  rcases (isStabilizerState_iff p n φ).mp hφ with ⟨hnorm, S, hS, hfix⟩
  rcases (isStabilizerSubgroup_iff S).mp hS with ⟨hcomm, hscalar, hcardS⟩
  let projX : S →* Multiplicative (Fin n → ZMod p) :=
    { toFun := fun g ↦ Multiplicative.ofAdd g.1.x
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let V_X : Submodule (ZMod p) (Fin n → ZMod p) :=
    { carrier := { v | ∃ g ∈ S, g.x = v }
      zero_mem' := ⟨1, S.one_mem, rfl⟩
      add_mem' := fun ⟨g, hg, hgx⟩ ⟨h, hh, hhx⟩ ↦
        ⟨g * h, S.mul_mem hg hh, by rw [WeylHeisenbergGroup.mul_x, hgx, hhx]⟩
      smul_mem' := fun c _ ⟨g, hg, hgx⟩ ↦
        ⟨g ^ c.val, S.pow_mem hg c.val, by
          rw [wh_pow_x, hgx]
          ext i
          simp [nsmul_eq_mul]⟩ }
  let V_Z : Submodule (ZMod p) (Fin n → ZMod p) :=
    { carrier := { w | ∃ g ∈ S, g.x = 0 ∧ g.z = w }
      zero_mem' := ⟨1, S.one_mem, rfl, rfl⟩
      add_mem' := fun ⟨g, hg, hgx, hgz⟩ ⟨h, hh, hhx, hhz⟩ ↦
        ⟨g * h, S.mul_mem hg hh, by simp [hgx, hhx], by simp [hgz, hhz]⟩
      smul_mem' := fun c _ ⟨g, hg, hgx, hgz⟩ ↦
        ⟨g ^ c.val, S.pow_mem hg c.val, by rw [wh_pow_x, hgx, smul_zero], by
          rw [wh_pow_z, hgz]
          ext i
          simp [nsmul_eq_mul]⟩ }
  let eX : projX.range ≃ V_X :=
    { toFun := fun y ↦ ⟨Multiplicative.toAdd y.1, by
        rcases y.2 with ⟨g, hg⟩
        exact ⟨g.1, g.2, by simpa [projX] using congrArg Multiplicative.toAdd hg⟩⟩
      invFun := fun v ↦ ⟨Multiplicative.ofAdd v.1, by
        rcases v.2 with ⟨g, hg, hgx⟩
        exact ⟨⟨g, hg⟩, by simpa [projX] using congrArg Multiplicative.ofAdd hgx⟩⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hker_inj : ∀ g₁ g₂ : projX.ker, g₁.1.1.z = g₂.1.1.z → g₁ = g₂ := by
    intro g₁ g₂ hz
    have hx₁ : g₁.1.1.x = 0 := congrArg Multiplicative.toAdd g₁.2
    have hx₂ : g₂.1.1.x = 0 := congrArg Multiplicative.toAdd g₂.2
    have hmul_x : (g₁.1.1 * g₂.1.1⁻¹).x = 0 := by simp [hx₁, hx₂]
    have hmul_z : (g₁.1.1 * g₂.1.1⁻¹).z = 0 := by simp [hz]
    have hmul_ph : (g₁.1.1 * g₂.1.1⁻¹).phase = 0 :=
      hscalar _ (S.mul_mem g₁.1.2 (S.inv_mem g₂.1.2)) hmul_x hmul_z
    have h1 : g₁.1.1 * g₂.1.1⁻¹ = 1 :=
      WeylHeisenbergGroup.ext hmul_ph hmul_x hmul_z
    exact Subtype.ext (Subtype.ext (mul_inv_eq_one.mp h1))
  let eZ : projX.ker ≃ V_Z :=
    Equiv.ofBijective (fun g ↦ ⟨g.1.1.z, ⟨g.1.1, g.1.2,
        congrArg Multiplicative.toAdd g.2, rfl⟩⟩)
      ⟨fun g₁ g₂ h ↦ hker_inj g₁ g₂ (congrArg Subtype.val h),
       fun ⟨w, g, hg, hgx, hgz⟩ ↦
        ⟨⟨⟨g, hg⟩, by change Multiplicative.ofAdd g.x = 1; rw [hgx]; rfl⟩, Subtype.ext hgz⟩⟩
  have hcard_split : Nat.card S = Nat.card V_X * Nat.card V_Z := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup projX.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange projX).toEquiv,
      Nat.card_congr eX, Nat.card_congr eZ]
  have hdim_sum : Module.finrank (ZMod p) V_X + Module.finrank (ZMod p) V_Z = n := by
    rw [hcardS, Module.natCard_eq_pow_finrank (K := ZMod p) (V := V_X),
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := V_Z), Nat.card_zmod, ← pow_add]
      at hcard_split
    exact (Nat.pow_right_injective hp.out.two_le hcard_split).symm
  have hVX_le : V_X ≤ dotOrth V_Z := by
    rintro v ⟨g, hg, rfl⟩ w ⟨h, hh, hhx, rfl⟩
    have hc := congrArg WeylHeisenbergGroup.phase (hcomm g hg h hh)
    simp only [WeylHeisenbergGroup.mul_phase, hhx, dotProduct_zero, map_zero, add_zero] at hc
    have hpe : phaseEmbed p (h.z ⬝ᵥ g.x) = 0 := by
      have : g.phase + h.phase + 0 = g.phase + h.phase + phaseEmbed p (h.z ⬝ᵥ g.x) := by
        simpa [add_comm] using hc
      exact (add_left_cancel this).symm
    exact phaseEmbed_injective p (hpe.trans (map_zero (phaseEmbed p)).symm)
  have hVX_eq : V_X = dotOrth V_Z := by
    apply Submodule.eq_of_le_of_finrank_eq hVX_le
    have horth := finrank_dotOrth_add V_Z
    omega
  have hnz : ∃ x₀ : Fin n → ZMod p, φ.ofLp x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hφ0 : φ = 0 := by ext x; exact hall x
    rw [hφ0, norm_zero] at hnorm
    norm_num at hnorm
  rcases hnz with ⟨x₀, hx₀⟩
  let H : AffineSubspace (ZMod p) (Fin n → ZMod p) := AffineSubspace.mk' x₀ (dotOrth V_Z)
  have hH_dir : H.direction = dotOrth V_Z := AffineSubspace.direction_mk' x₀ (dotOrth V_Z)
  have hx₀H : x₀ ∈ H := AffineSubspace.self_mem_mk' x₀ (dotOrth V_Z)
  have hdiag_vanish : ∀ (g : WeylHeisenbergGroup p n), g ∈ S → g.x = 0 →
      ∀ x : Fin n → ZMod p, φ.ofLp x ≠ 0 →
        g.phase + phaseEmbed p (g.z ⬝ᵥ x) = 0 := by
    intro g hg hgx x hφx
    have hfx := congrFun (congrArg WithLp.ofLp (hfix g hg)) x
    simp only [WeylHeisenbergGroup.applyVec_ofLp, hgx, sub_zero] at hfx
    have h1 : phase (ZMod.toAddCircle (g.phase + phaseEmbed p (g.z ⬝ᵥ x))) * φ.ofLp x =
        1 * φ.ofLp x := by
      rw [map_add, phase_add, toAddCircle_phaseEmbed, one_mul]
      exact hfx
    have hph1 : phase (ZMod.toAddCircle (g.phase + phaseEmbed p (g.z ⬝ᵥ x))) =
        phase (ZMod.toAddCircle (0 : ZMod (phaseMod p))) := by
      rw [map_zero, phase_zero]
      exact mul_right_cancel₀ hφx h1
    exact ZMod.toAddCircle_injective (phaseMod p) (phase_injective hph1)
  have hex_shift : ∀ h : H.direction, ∃ g ∈ S, g.x = h.1 := by
    intro h
    have hm : h.1 ∈ V_X := by rw [hVX_eq, ← hH_dir]; exact h.2
    exact hm
  choose gS hgS_mem hgS_x using hex_shift
  have hshift_φ : ∀ (h : H.direction) (x : Fin n → ZMod p),
      φ.ofLp (x + h.1) =
        phase (ZMod.toAddCircle (gS h).phase) *
          phase (ZMod.toAddCircle ((gS h).z ⬝ᵥ x)) * φ.ofLp x := by
    intro h x
    have hfx := congrFun (congrArg WithLp.ofLp (hfix (gS h) (hgS_mem h))) (x + h.1)
    simp only [WeylHeisenbergGroup.applyVec_ofLp, hgS_x h, add_sub_cancel_right] at hfx
    exact hfx.symm
  have hsupp : ∀ x : Fin n → ZMod p, x ∈ H ↔ φ.ofLp x ≠ 0 := by
    intro x
    constructor
    · intro hxH
      have hdir : x - x₀ ∈ H.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxH hx₀H
      have hval := hshift_φ ⟨x - x₀, hdir⟩ x₀
      rw [add_sub_cancel] at hval
      rw [hval]
      exact mul_ne_zero (mul_ne_zero (phase_ne_zero _) (phase_ne_zero _)) hx₀
    · intro hφx
      change x -ᵥ x₀ ∈ dotOrth V_Z
      rw [vsub_eq_sub]
      rintro w ⟨g, hg, hgx, rfl⟩
      have h1 := hdiag_vanish g hg hgx x hφx
      have h0 := hdiag_vanish g hg hgx x₀ hx₀
      have hdiff : phaseEmbed p (g.z ⬝ᵥ (x - x₀)) = 0 := by
        rw [dotProduct_sub, map_sub]
        have := congrArg₂ (· - ·) h1 h0
        simpa using this
      exact phaseEmbed_injective p (hdiff.trans (map_zero (phaseEmbed p)).symm)
  have hnorm_const : ∀ x : Fin n → ZMod p, x ∈ H → ‖φ.ofLp x‖ = ‖φ.ofLp x₀‖ := by
    intro x hxH
    have hdir : x - x₀ ∈ H.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxH hx₀H
    have hval := hshift_φ ⟨x - x₀, hdir⟩ x₀
    rw [add_sub_cancel] at hval
    rw [hval, norm_mul, norm_mul, norm_phase, norm_phase, one_mul, one_mul]
  have hnorm_x₀ : ‖φ.ofLp x₀‖ = ((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction)⁻¹ := by
    have hsq : ‖φ.ofLp x₀‖ ^ 2 = ((p : ℝ) ^ Module.finrank (ZMod p) H.direction)⁻¹ := by
      have h1 : (1 : ℝ) = ∑ x : Fin n → ZMod p, ‖φ.ofLp x‖ ^ 2 := by
        rw [← PiLp.norm_sq_eq_of_L2, hnorm, one_pow]
      have h2 : ∑ x : Fin n → ZMod p, ‖φ.ofLp x‖ ^ 2 =
          ((p : ℝ) ^ Module.finrank (ZMod p) H.direction) * ‖φ.ofLp x₀‖ ^ 2 := by
        have hterm : ∀ x : Fin n → ZMod p,
            ‖φ.ofLp x‖ ^ 2 = if x ∈ H then ‖φ.ofLp x₀‖ ^ 2 else 0 := by
          intro x
          split_ifs with hx
          · rw [hnorm_const x hx]
          · have h0 : φ.ofLp x = 0 := not_not.mp ((not_congr (hsupp x)).mp hx)
            rw [h0, norm_zero, zero_pow (by decide)]
        rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun x : Fin n → ZMod p ↦ x ∈ H)).card =
            p ^ Module.finrank (ZMod p) H.direction := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          exact natCard_affineSubspace ⟨x₀, hx₀H⟩
        rw [hcard, Nat.cast_pow]
      rw [h2] at h1
      exact eq_inv_of_mul_eq_one_right h1.symm
    have hnn : 0 ≤ ((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction)⁻¹ := by
      positivity
    have hsq_rhs : (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction)⁻¹) ^ 2 =
        ((p : ℝ) ^ Module.finrank (ZMod p) H.direction)⁻¹ := by
      rw [inv_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
    nlinarith [norm_nonneg (φ.ofLp x₀), hnn, hsq, hsq_rhs]
  let γ : ℂ := φ.ofLp x₀ / (‖φ.ofLp x₀‖ : ℂ)
  have hγ_norm : ‖γ‖ = 1 := by
    have hpos : ‖φ.ofLp x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
    dsimp only [γ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hpos]
  have hφx₀_eq : φ.ofLp x₀ =
      γ * (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ := by
    have hpos : (‖φ.ofLp x₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx₀)
    dsimp only [γ]
    rw [div_mul_eq_mul_div, ← Complex.ofReal_inv, ← hnorm_x₀, mul_div_cancel_right₀ _ hpos]
  let Q : H → ZMod (phaseMod p) := fun x ↦
    let h : H.direction := ⟨x.1 - x₀, by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction x.2 hx₀H⟩
    (gS h).phase + phaseEmbed p ((gS h).z ⬝ᵥ x₀)
  have hφ_repr : φ = γ • (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ •
      ∑ᶠ x : H, phase (ZMod.toAddCircle (Q x)) • Cslib.Quantum.ket (x : Fin n → ZMod p) := by
    ext y
    rw [affinePhaseSum_ofLp]
    split_ifs with hy
    · have hdir : y - x₀ ∈ H.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hy hx₀H
      have hval := hshift_φ ⟨y - x₀, hdir⟩ x₀
      rw [add_sub_cancel, hφx₀_eq] at hval
      rw [hval]
      simp only [Q, map_add, phase_add, toAddCircle_phaseEmbed]
      ring
    · exact not_not.mp ((not_congr (hsupp y)).mp hy)
  have hQ_quad : IsQuadraticFormOn H Q := by
    have hfirst : ∀ (h₁ : H.direction) (x : H),
        affineAddDeriv h₁ Q x = (gS h₁).phase + phaseEmbed p ((gS h₁).z ⬝ᵥ x.1) := by
      intro h₁ x
      have hx_mem : x.1 + h₁.1 ∈ H := by
        have hm : h₁.1 +ᵥ x.1 ∈ H := AffineSubspace.vadd_mem_of_mem_direction h₁.2 x.2
        simpa [vadd_eq_add, add_comm] using hm
      have hlhs := hshift_φ h₁ x.1
      have h1 : φ.ofLp (x.1 + h₁.1) =
          γ * (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ *
            phase (ZMod.toAddCircle (Q ⟨x.1 + h₁.1, hx_mem⟩)) := by
        rw [hφ_repr, affinePhaseSum_ofLp]; simp only [hx_mem, ↓reduceDIte]
      have h2 : φ.ofLp x.1 =
          γ * (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ *
            phase (ZMod.toAddCircle (Q x)) := by
        rw [hφ_repr, affinePhaseSum_ofLp]; simp only [x.2, ↓reduceDIte]
      rw [h1, h2] at hlhs
      have hscale_ne :
          γ * (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ ≠ 0 := by
        refine mul_ne_zero ?_ ?_
        · intro h0; rw [h0, norm_zero] at hγ_norm; norm_num at hγ_norm
        · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
            (pow_ne_zero _ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp.out.pos))))
      have hph_eq :
          phase (ZMod.toAddCircle (Q ⟨x.1 + h₁.1, hx_mem⟩)) =
            phase (ZMod.toAddCircle ((gS h₁).phase + phaseEmbed p ((gS h₁).z ⬝ᵥ x.1))) *
              phase (ZMod.toAddCircle (Q x)) := by
        apply mul_left_cancel₀ hscale_ne
        calc
          γ * (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ *
              phase (ZMod.toAddCircle (Q ⟨x.1 + h₁.1, hx_mem⟩))
            = phase (ZMod.toAddCircle (gS h₁).phase) *
                phase (ZMod.toAddCircle ((gS h₁).z ⬝ᵥ x.1)) *
                (γ * (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ *
                  phase (ZMod.toAddCircle (Q x))) := hlhs
          _ = γ * (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ *
                (phase (ZMod.toAddCircle ((gS h₁).phase + phaseEmbed p ((gS h₁).z ⬝ᵥ x.1))) *
                  phase (ZMod.toAddCircle (Q x))) := by
              conv_rhs => rw [map_add, phase_add, toAddCircle_phaseEmbed]
              ring
      have hsub_ph :
          phase (ZMod.toAddCircle (Q ⟨x.1 + h₁.1, hx_mem⟩ - Q x)) =
            phase (ZMod.toAddCircle ((gS h₁).phase + phaseEmbed p ((gS h₁).z ⬝ᵥ x.1))) := by
        rw [map_sub, phase_sub, hph_eq, mul_assoc, phase_mul_star_self, mul_one]
      rw [affineAddDeriv_apply h₁ Q x hx_mem]
      exact ZMod.toAddCircle_injective (phaseMod p) (phase_injective hsub_ph)
    rw [isQuadraticFormOn_iff]
    intro h₁ h₂ x y
    have hx_mem : x.1 + h₁.1 ∈ H := by
      have hm : h₁.1 +ᵥ x.1 ∈ H := AffineSubspace.vadd_mem_of_mem_direction h₁.2 x.2
      simpa [vadd_eq_add, add_comm] using hm
    have hy_mem : y.1 + h₁.1 ∈ H := by
      have hm : h₁.1 +ᵥ y.1 ∈ H := AffineSubspace.vadd_mem_of_mem_direction h₁.2 y.2
      simpa [vadd_eq_add, add_comm] using hm
    rw [affineAddDeriv_apply h₁ (affineAddDeriv h₂ Q) x hx_mem,
      affineAddDeriv_apply h₁ (affineAddDeriv h₂ Q) y hy_mem,
      hfirst h₂ ⟨x.1 + h₁.1, hx_mem⟩, hfirst h₂ x,
      hfirst h₂ ⟨y.1 + h₁.1, hy_mem⟩, hfirst h₂ y]
    simp only [dotProduct_add, map_add]
    abel
  exact ⟨H, ⟨x₀, hx₀H⟩, hsupp, γ, Q, hγ_norm, hQ_quad, hφ_repr⟩

end UnifiedStabilizer

/-! ### Theorem 3.2 (Qubit Stabilizer States, `p = 2`) and Theorem 3.3 (Odd Prime `p`) -/

section Theorems32And33

/-- The canonical doubling homomorphism `ZMod 4 →+ ZMod 8` (`a ↦ 2 a`), preserving
`ZMod.toAddCircle`. -/
def zmod4ToZMod8 : ZMod 4 →+ ZMod 8 where
  toFun a := (2 * a.val : ℕ)
  map_zero' := by simp
  map_add' a b := by
    apply ZMod.toAddCircle_injective 8
    have haux : ∀ c : ZMod 4,
        ZMod.toAddCircle ((2 * c.val : ℕ) : ZMod 8) = ZMod.toAddCircle c := by
      intro c
      rw [ZMod.toAddCircle_natCast, ZMod.toAddCircle_apply]
      congr 1; push_cast; ring
    rw [map_add, haux, haux, haux, map_add]

theorem toAddCircle_zmod4ToZMod8 (a : ZMod 4) :
    ZMod.toAddCircle (zmod4ToZMod8 a) = ZMod.toAddCircle a := by
  change ZMod.toAddCircle ((2 * a.val : ℕ) : ZMod 8) = ZMod.toAddCircle a
  rw [ZMod.toAddCircle_natCast, ZMod.toAddCircle_apply]
  congr 1; push_cast; ring

/-- Theorem 3.2 (`thm:bravyi2016`, Bravyi–Gosset 2016) for Pauli stabilizer states (`p = 2`):
every `n`-qubit stabilizer state has a unique nonempty affine subspace `H ⊆ 𝔽_2^n`, a unit global
phase `γ`, and a `ZMod 8`-valued quadratic form `Q : H → ZMod 8` such that
`φ = γ • 2^{-dim(H)/2} ∑ᶠ_{x ∈ H} e(Q(x)) |x⟩`. -/
theorem stabilizerState_qubit_representation {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n → ZMod 2)} (hφ : IsStabilizerState 2 n φ) :
    ∃! H : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      (H : Set (Fin n → ZMod 2)).Nonempty ∧
      ∃ (γ : ℂ) (Q : H → ZMod 8),
        ‖γ‖ = 1 ∧ IsQuadraticFormOn H Q ∧
        φ = γ • (((Real.sqrt 2 : ℝ) ^ Module.finrank (ZMod 2) H.direction : ℝ) : ℂ)⁻¹ •
          ∑ᶠ x : H, phase (ZMod.toAddCircle (Q x)) • Cslib.Quantum.ket (x : Fin n → ZMod 2) := by
  classical
  rcases stabilizerState_structure hφ with ⟨H, hHne, hsupp, γ, Q₄, hγ, hQ₄, hrepr⟩
  let embed : ZMod (phaseMod 2) →+ ZMod 8 := zmod4ToZMod8
  let Q₈ : H → ZMod 8 := fun x ↦ embed (Q₄ x)
  have hQ₈ : IsQuadraticFormOn H Q₈ := by
    rw [isQuadraticFormOn_iff] at hQ₄ ⊢
    intro h₁ h₂ x y
    have hmap : ∀ (u : H.direction) (F : H → ZMod (phaseMod 2)) (z : H),
        affineAddDeriv u (embed ∘ F) z = embed (affineAddDeriv u F z) := by
      intro u F z
      have hz : z.1 + u.1 ∈ H := by
        have hm : u.1 +ᵥ z.1 ∈ H := AffineSubspace.vadd_mem_of_mem_direction u.2 z.2
        simpa [vadd_eq_add, add_comm] using hm
      rw [affineAddDeriv_apply u (embed ∘ F) z hz, affineAddDeriv_apply u F z hz,
        Function.comp_apply, Function.comp_apply, map_sub]
    have hcomp1 : affineAddDeriv h₂ Q₈ = embed ∘ affineAddDeriv h₂ Q₄ :=
      funext fun z ↦ hmap h₂ Q₄ z
    rw [hcomp1, hmap h₁ (affineAddDeriv h₂ Q₄) x, hmap h₁ (affineAddDeriv h₂ Q₄) y,
      hQ₄ h₁ h₂ x y]
  refine ⟨H, ⟨hHne, γ, Q₈, hγ, hQ₈, ?_⟩, ?_⟩
  · rw [hrepr]
    congr 2
    refine finsum_congr fun x ↦ ?_
    congr 2
    exact (toAddCircle_zmod4ToZMod8 (Q₄ x)).symm
  · rintro H' ⟨_, γ', Q', hγ', _, hrepr'⟩
    ext y
    have hsupp' : y ∈ H' ↔ φ.ofLp y ≠ 0 := by
      have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [hrepr', h2, affinePhaseSum_ofLp]
      split_ifs with hy
      · refine ⟨fun _ ↦ ?_, fun _ ↦ hy⟩
        refine mul_ne_zero (mul_ne_zero ?_ ?_) (phase_ne_zero _)
        · intro h0; rw [h0, norm_zero] at hγ'; norm_num at hγ'
        · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
            (pow_ne_zero _ (Real.sqrt_ne_zero'.mpr (by positivity))))
      · simp [hy]
    exact hsupp'.trans (hsupp y).symm

/-- Theorem 3.3 (`thm:stabstates_quadraticPolys`, Hostens–Dehaene–De Moor 2005 / Gross 2006):
for any odd prime `p` and `n`-qudit stabilizer state `φ`, there exist a unique nonempty affine
subspace `H ⊆ 𝔽_p^n`, a unit global phase `γ`, and a quadratic polynomial `Q : H → 𝔽_p` such that
`φ = γ • p^{-dim(H)/2} ∑ᶠ_{x ∈ H} ω_p^{Q(x)} |x⟩`. -/
theorem stabilizerState_odd_prime_representation {p n : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {φ : EuclideanSpace ℂ (Fin n → ZMod p)} (hφ : IsStabilizerState p n φ) :
    ∃! H : AffineSubspace (ZMod p) (Fin n → ZMod p),
      (H : Set (Fin n → ZMod p)).Nonempty ∧
      ∃ (γ : ℂ) (Q : H → ZMod p),
        ‖γ‖ = 1 ∧ IsQuadraticFormOn H Q ∧
        φ = γ • (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H.direction : ℝ) : ℂ)⁻¹ •
          ∑ᶠ x : H, omega p ^ (Q x).val • Cslib.Quantum.ket (x : Fin n → ZMod p) := by
  classical
  rcases stabilizerState_structure hφ with ⟨H, hHne, hsupp, γ, Qm, hγ, hQm, hrepr⟩
  have hpm : phaseMod p = p := phaseMod_of_ne_two hp2
  let castEquiv : ZMod (phaseMod p) ≃+ ZMod p := (ZMod.ringEquivCongr hpm).toAddEquiv
  let Q : H → ZMod p := fun x ↦ castEquiv (Qm x)
  have hQ_toAdd : ∀ x : H, ZMod.toAddCircle (Q x) = ZMod.toAddCircle (Qm x) := by
    intro x
    have hnat : Q x = ((Qm x).val : ZMod p) := by
      dsimp only [Q, castEquiv]
      conv_lhs => rw [← ZMod.natCast_zmod_val (Qm x)]
      exact map_natCast (ZMod.ringEquivCongr hpm) (Qm x).val
    rw [hnat, ZMod.toAddCircle_natCast, ZMod.toAddCircle_apply]
    congr 1; congr 1
    exact congrArg (Nat.cast (R := ℝ)) hpm.symm
  have hQ : IsQuadraticFormOn H Q := by
    rw [isQuadraticFormOn_iff] at hQm ⊢
    intro h₁ h₂ x y
    have hmap : ∀ (u : H.direction) (F : H → ZMod (phaseMod p)) (z : H),
        affineAddDeriv u (castEquiv ∘ F) z = castEquiv (affineAddDeriv u F z) := by
      intro u F z
      have hz : z.1 + u.1 ∈ H := by
        have hm : u.1 +ᵥ z.1 ∈ H := AffineSubspace.vadd_mem_of_mem_direction u.2 z.2
        simpa [vadd_eq_add, add_comm] using hm
      rw [affineAddDeriv_apply u (castEquiv ∘ F) z hz, affineAddDeriv_apply u F z hz,
        Function.comp_apply, Function.comp_apply, map_sub]
    have hcomp1 : affineAddDeriv h₂ Q = castEquiv ∘ affineAddDeriv h₂ Qm :=
      funext fun z ↦ hmap h₂ Qm z
    rw [hcomp1, hmap h₁ (affineAddDeriv h₂ Qm) x, hmap h₁ (affineAddDeriv h₂ Qm) y,
      hQm h₁ h₂ x y]
  refine ⟨H, ⟨hHne, γ, Q, hγ, hQ, ?_⟩, ?_⟩
  · rw [hrepr]
    congr 2
    refine finsum_congr fun x ↦ ?_
    rw [omega_pow_val, hQ_toAdd x]
  · rintro H' ⟨_, γ', Q', hγ', _, hrepr'⟩
    ext y
    have hsupp' : y ∈ H' ↔ φ.ofLp y ≠ 0 := by
      have hrew : φ = γ' •
          (((Real.sqrt (p : ℝ)) ^ Module.finrank (ZMod p) H'.direction : ℝ) : ℂ)⁻¹ •
          ∑ᶠ x : H', phase (ZMod.toAddCircle (Q' x)) • Cslib.Quantum.ket (x : Fin n → ZMod p) := by
        rw [hrepr']
        congr 2
        refine finsum_congr fun x ↦ by rw [omega_pow_val]
      rw [hrew, affinePhaseSum_ofLp]
      split_ifs with hy
      · refine ⟨fun _ ↦ ?_, fun _ ↦ hy⟩
        refine mul_ne_zero (mul_ne_zero ?_ ?_) (phase_ne_zero _)
        · intro h0; rw [h0, norm_zero] at hγ'; norm_num at hγ'
        · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
            (pow_ne_zero _ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp.out.pos))))
      · simp [hy]
    exact hsupp'.trans (hsupp y).symm

end Theorems32And33

/-! ### Computational Basis States and Stabilizer Rank Attainment -/

section ComputationalBasisAndRank

variable {p n : ℕ} [hp : Fact p.Prime]

/-- Every computational basis state `|x⟩` is an `n`-qudit stabilizer state. -/
theorem isStabilizerState_ket (x : Fin n → ZMod p) :
    IsStabilizerState p n (Cslib.Quantum.ket x) := by
  classical
  let S : Subgroup (WeylHeisenbergGroup p n) :=
    { carrier := { g | g.x = 0 ∧ g.phase = -phaseEmbed p (g.z ⬝ᵥ x) }
      one_mem' := by simp
      mul_mem' := fun {a b} ⟨hax, haph⟩ ⟨hbx, hbph⟩ ↦ by
        refine ⟨by simp [hax, hbx], ?_⟩
        simp only [WeylHeisenbergGroup.mul_phase, hbx, dotProduct_zero, map_zero, add_zero,
          WeylHeisenbergGroup.mul_z, add_dotProduct, map_add, haph, hbph]
        abel
      inv_mem' := fun {a} ⟨hax, haph⟩ ↦ by
        refine ⟨by simp [hax], ?_⟩
        simp only [WeylHeisenbergGroup.inv_phase, hax, dotProduct_zero, map_zero, add_zero,
          WeylHeisenbergGroup.inv_z, neg_dotProduct, map_neg, haph, neg_neg] }
  have hcomm : ∀ g ∈ S, ∀ h ∈ S, g * h = h * g := by
    rintro g ⟨hgx, _⟩ h ⟨hhx, _⟩
    apply WeylHeisenbergGroup.ext
    · simp only [WeylHeisenbergGroup.mul_phase, hgx, hhx, dotProduct_zero, map_zero, add_zero]
      abel
    · simp [hgx, hhx]
    · simp only [WeylHeisenbergGroup.mul_z]; abel
  have hscalar : ∀ g ∈ S, g.x = 0 → g.z = 0 → g.phase = 0 := by
    rintro g ⟨_, hgph⟩ _ hgz
    rw [hgph, hgz, zero_dotProduct, map_zero, neg_zero]
  let e : S ≃ (Fin n → ZMod p) :=
    { toFun := fun g ↦ g.1.z
      invFun := fun z ↦ ⟨⟨-phaseEmbed p (z ⬝ᵥ x), 0, z⟩, rfl, rfl⟩
      left_inv := fun ⟨g, hgx, hgph⟩ ↦ Subtype.ext (WeylHeisenbergGroup.ext hgph.symm hgx.symm rfl)
      right_inv := fun _ ↦ rfl }
  have hcard : Nat.card S = p ^ n := by
    rw [Nat.card_congr e, Nat.card_pi]
    simp
  have hfix : ∀ g ∈ S, g.applyVec (Cslib.Quantum.ket x) = Cslib.Quantum.ket x := by
    rintro g ⟨hgx, hgph⟩
    ext y
    rw [WeylHeisenbergGroup.applyVec_ofLp, hgx, sub_zero]
    simp only [Cslib.Quantum.ket_apply]
    split_ifs with hxy
    · subst hxy
      rw [hgph, map_neg, toAddCircle_phaseEmbed, phase_neg, star_phase_mul_self, one_mul]
    · simp
  exact (isStabilizerState_iff p n _).mpr
    ⟨Cslib.Quantum.norm_ket x, S, (isStabilizerSubgroup_iff S).mpr ⟨hcomm, hscalar, hcard⟩, hfix⟩

/-- Every `n`-qudit state admits a stabilizer decomposition attaining `stabilizerRank p n ψ`. -/
theorem exists_stabilizer_decomp (ψ : EuclideanSpace ℂ (Fin n → ZMod p)) :
    ∃ (c : Fin (stabilizerRank p n ψ) → ℂ)
      (φ : Fin (stabilizerRank p n ψ) → EuclideanSpace ℂ (Fin n → ZMod p)),
      (∀ i, IsStabilizerState p n (φ i)) ∧ ψ = ∑ i, c i • φ i := by
  classical
  have hne : { r : ℕ | ∃ (c : Fin r → ℂ) (φ : Fin r → EuclideanSpace ℂ (Fin n → ZMod p)),
      (∀ i, IsStabilizerState p n (φ i)) ∧ ψ = ∑ i, c i • φ i }.Nonempty := by
    let e : (Fin n → ZMod p) ≃ Fin (p ^ n) :=
      Fintype.equivFinOfCardEq (by simp [ZMod.card])
    refine ⟨p ^ n, fun i ↦ ψ.ofLp (e.symm i), fun i ↦ Cslib.Quantum.ket (e.symm i),
      fun i ↦ isStabilizerState_ket (e.symm i), ?_⟩
    rw [← Fintype.sum_equiv e (fun x ↦ ψ.ofLp x • Cslib.Quantum.ket x) _ (fun x ↦ by simp)]
    exact (Cslib.Quantum.sum_smul_ket ψ).symm
  rw [stabilizerRank_eq_sInf]
  exact Nat.sInf_mem hne

/-- Any nonzero `n`-qudit state has stabilizer rank at least `1`. -/
theorem stabilizerRank_pos_of_ne_zero {ψ : EuclideanSpace ℂ (Fin n → ZMod p)} (hψ : ψ ≠ 0) :
    1 ≤ stabilizerRank p n ψ := by
  by_contra h0
  have hr0 : stabilizerRank p n ψ = 0 := by omega
  rcases exists_stabilizer_decomp (p := p) ψ with ⟨c, φ, _, hdecomp⟩
  have : IsEmpty (Fin (stabilizerRank p n ψ)) := ⟨fun i ↦ by have hi := i.isLt; omega⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hdecomp
  exact hψ hdecomp

end ComputationalBasisAndRank

end Papers.arxiv_2107_10551

end

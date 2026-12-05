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

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2107_10551.NonclassicalPoly
import Papers.arxiv_2107_10551.QubitClifford
import Papers.arxiv_2107_10551.StabilizerStates

/-!
# Converse of Theorem 3.2 and Comparison of Qubit Stabilizer Ranks (`p = 2`)

This module proves the converse direction of Theorem 3.2 (`thm:bravyi2016`) — that every
`ZMod 8`-quadratic affine phase state is a Pauli stabilizer state (`IsStabilizerState 2 n`) —
and deduces that every qubit Clifford-circuit stabilizer state is a Pauli stabilizer state,
giving `stabilizerRank 2 n ψ ≤ qubitCliffordStabilizerRank n ψ`.

## Main results

* `isStabilizerState_of_quadraticForm_qubit`: converse of Theorem 3.2 for `p = 2`.
* `isStabilizerState_of_isQubitCliffordStabilizerState`: every `n`-qubit Clifford-circuit
  stabilizer state is a Pauli stabilizer state.
* `stabilizerRank_le_qubitCliffordStabilizerRank`: `stabilizerRank 2 n ψ ≤
  qubitCliffordStabilizerRank n ψ` for every `n`-qubit state `ψ`.
-/

public section

namespace Papers.arxiv_2107_10551

section ConverseAndComparison

private theorem zmod2_eq_zero_or_one' (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod4ToZMod8_eq' (a : ZMod 4) :
    zmod4ToZMod8 a = ((2 * a.val : ℕ) : ZMod 8) := by
  apply ZMod.toAddCircle_injective 8
  rw [toAddCircle_zmod4ToZMod8, ZMod.toAddCircle_natCast, ZMod.toAddCircle_apply]
  congr 1; push_cast; ring

private theorem phase_zmod8_four' : phase (ZMod.toAddCircle (4 : ZMod 8)) = -1 := by
  rw [phase_toAddCircle_eq_exp]
  have hval : (4 : ZMod 8).val = 4 := rfl
  rw [hval]
  have harg : (2 * Real.pi * Complex.I * ((((4 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) : ℂ)) =
      (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

private theorem phase_zmod2_val' (a : ZMod 2) :
    phase (ZMod.toAddCircle a) = phase (ZMod.toAddCircle ((4 : ZMod 8) * (a.val : ZMod 8))) := by
  rcases zmod2_eq_zero_or_one' a with rfl | rfl
  · simp
  · change phase (ZMod.toAddCircle (1 : ZMod 2)) = phase (ZMod.toAddCircle ((4 : ZMod 8) * 1))
    rw [mul_one, phase_zmod8_four', phase_toAddCircle_eq_exp]
    have hval : (1 : ZMod 2).val = 1 := rfl
    rw [hval]
    have harg : (2 * Real.pi * Complex.I * ((((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) : ℂ)) =
        (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]

private theorem affinePhaseSum_ofLp_two {n : ℕ}
    {H : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} [DecidablePred (· ∈ H)] (γ : ℂ)
    (Q : H → UnitAddCircle) (y : Fin n → ZMod 2) :
    (γ • (((Real.sqrt 2 : ℝ) ^ Module.finrank (ZMod 2) H.direction : ℝ) : ℂ)⁻¹ •
      ∑ᶠ x : H, phase (Q x) • Cslib.Quantum.ket (x : Fin n → ZMod 2)).ofLp y =
      if hy : y ∈ H then
        γ * (((Real.sqrt 2 : ℝ) ^ Module.finrank (ZMod 2) H.direction : ℝ) : ℂ)⁻¹ *
          phase (Q ⟨y, hy⟩)
      else 0 := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  by_cases hy : y ∈ H
  · simp only [hy, ↓reduceDIte]
    simpa only [h2] using affinePhaseSum_ofLp_mem (p := 2) (H := H) γ Q hy
  · simp only [hy, ↓reduceDIte]
    simpa only [h2] using affinePhaseSum_ofLp_notMem (p := 2) (H := H) γ Q hy

/-- Converse of Theorem 3.2 for `p = 2`: every state of the form
`γ • 2^{-dim(H)/2} ∑ᶠ_{x ∈ H} e(Q(x)) |x⟩` with nonempty affine `H ⊆ 𝔽_2^n`, unit `γ`, and
`ZMod 8`-valued quadratic form `Q : H → ZMod 8` is a Pauli stabilizer state
(`IsStabilizerState 2 n`). -/
theorem isStabilizerState_of_quadraticForm_qubit {n : ℕ}
    {H : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hHne : (H : Set (Fin n → ZMod 2)).Nonempty) {γ : ℂ} (hγ : ‖γ‖ = 1)
    {Q : H → ZMod 8} (hQ : IsQuadraticFormOn H Q) :
    IsStabilizerState 2 n
      (γ • (((Real.sqrt 2 : ℝ) ^ Module.finrank (ZMod 2) H.direction : ℝ) : ℂ)⁻¹ •
        ∑ᶠ x : H, phase (ZMod.toAddCircle (Q x)) • Cslib.Quantum.ket (x : Fin n → ZMod 2)) := by
  classical
  set φ : EuclideanSpace ℂ (Fin n → ZMod 2) :=
    γ • (((Real.sqrt 2 : ℝ) ^ Module.finrank (ZMod 2) H.direction : ℝ) : ℂ)⁻¹ •
      ∑ᶠ x : H, phase (ZMod.toAddCircle (Q x)) • Cslib.Quantum.ket (x : Fin n → ZMod 2)
  have hnorm : ‖φ‖ = 1 := by
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    simpa only [φ, h2] using
      norm_affinePhaseSum_eq_one (p := 2) hHne hγ (fun x ↦ ZMod.toAddCircle (Q x))
  rcases hHne with ⟨x₀, hx₀⟩
  let S : Subgroup (WeylHeisenbergGroup 2 n) :=
    { carrier := { g | g.applyVec φ = φ }
      one_mem' := WeylHeisenbergGroup.applyVec_one φ
      mul_mem' := fun {a b} ha hb ↦ by
        change (a * b).applyVec φ = φ
        rw [WeylHeisenbergGroup.applyVec_mul, hb, ha]
      inv_mem' := fun {a} ha ↦ by
        change a⁻¹.applyVec φ = φ
        have h1 := congrArg (WeylHeisenbergGroup.applyVec a⁻¹) ha
        rw [← WeylHeisenbergGroup.applyVec_mul, inv_mul_cancel, WeylHeisenbergGroup.applyVec_one]
          at h1
        exact h1.symm }
  have hsupp : ∀ y : Fin n → ZMod 2, y ∈ H ↔ φ.ofLp y ≠ 0 := by
    intro y
    rw [show φ.ofLp y = _ from
      affinePhaseSum_ofLp_two (H := H) γ (fun x ↦ ZMod.toAddCircle (Q x)) y]
    split_ifs with hy
    · refine ⟨fun _ ↦ ?_, fun _ ↦ hy⟩
      refine mul_ne_zero (mul_ne_zero ?_ ?_) (phase_ne_zero _)
      · intro h0; rw [h0, norm_zero] at hγ; norm_num at hγ
      · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
          (pow_ne_zero _ (Real.sqrt_ne_zero'.mpr (by positivity))))
    · simp [hy]
  have hscalar : ∀ g ∈ S, g.x = 0 → g.z = 0 → g.phase = 0 := by
    intro g hg hgx hgz
    have hfix := congrFun (congrArg WithLp.ofLp hg) x₀
    simp only [WeylHeisenbergGroup.applyVec_ofLp, hgx, hgz, zero_dotProduct, map_zero, phase_zero,
      mul_one, sub_zero] at hfix
    have hph1 : phase (ZMod.toAddCircle g.phase) = phase (ZMod.toAddCircle (0 : ZMod 4)) := by
      rw [map_zero, phase_zero]
      exact mul_right_cancel₀ ((hsupp x₀).mp hx₀) (by simpa using hfix)
    exact ZMod.toAddCircle_injective 4 (phase_injective hph1)
  have hcomm : ∀ g ∈ S, ∀ h ∈ S, g * h = h * g := by
    intro g hg h hh
    have hcom_mem : g * h * g⁻¹ * h⁻¹ ∈ S :=
      S.mul_mem (S.mul_mem (S.mul_mem hg hh) (S.inv_mem hg)) (S.inv_mem hh)
    have hcx : (g * h * g⁻¹ * h⁻¹).x = 0 := by simp
    have hcz : (g * h * g⁻¹ * h⁻¹).z = 0 := by simp
    have hcph : (g * h * g⁻¹ * h⁻¹).phase = 0 := hscalar _ hcom_mem hcx hcz
    have hc1 : g * h * g⁻¹ * h⁻¹ = 1 := WeylHeisenbergGroup.ext hcph hcx hcz
    exact eq_mul_of_mul_inv_eq (mul_inv_eq_one.mp hc1)
  let projX : S →* Multiplicative (Fin n → ZMod 2) :=
    { toFun := fun g ↦ Multiplicative.ofAdd g.1.x
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hgx_mem : ∀ g ∈ S, g.x ∈ H.direction := by
    intro g hg
    have hfx := congrFun (congrArg WithLp.ofLp hg) (x₀ + g.x)
    simp only [WeylHeisenbergGroup.applyVec_ofLp, add_sub_cancel_right] at hfx
    have hnz : φ.ofLp (x₀ + g.x) ≠ 0 := by
      rw [← hfx]
      exact mul_ne_zero (mul_ne_zero (phase_ne_zero _) (phase_ne_zero _)) ((hsupp x₀).mp hx₀)
    have hm : x₀ + g.x ∈ H := (hsupp (x₀ + g.x)).mpr hnz
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hm hx₀
  have hex_shift : ∀ h : H.direction, ∃ g ∈ S, g.x = h.1 := by
    intro h
    have h2 : ∀ v : Fin n → ZMod 2, v + v = 0 := by
      intro v; ext i; simp only [Pi.add_apply, Pi.zero_apply]
      rcases zmod2_eq_zero_or_one' (v i) with hw | hw <;> rw [hw] <;> decide
    have hD_diff_4 : ∀ (x : H),
        2 * (affineAddDeriv h Q x - affineAddDeriv h Q ⟨x₀, hx₀⟩) = 0 := by
      intro x
      have hv : x.1 - x₀ ∈ H.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction x.2 hx₀
      let d : H.direction := ⟨x.1 - x₀, hv⟩
      have hd_add : x₀ + d.1 = x.1 := add_sub_cancel x₀ x.1
      have hx1 : x₀ + d.1 ∈ H := by rw [hd_add]; exact x.2
      have hdd : (x₀ + d.1) + d.1 = x₀ := by rw [add_assoc, h2 d.1, add_zero]
      have hx2 : (x₀ + d.1) + d.1 ∈ H := by rw [hdd]; exact hx₀
      have hconst := (isQuadraticFormOn_iff H Q).mp hQ d h ⟨x₀ + d.1, hx1⟩ ⟨x₀, hx₀⟩
      rw [affineAddDeriv_apply d _ ⟨x₀ + d.1, hx1⟩ hx2,
        affineAddDeriv_apply d _ ⟨x₀, hx₀⟩ hx1] at hconst
      have heq2 : (⟨(⟨x₀ + d.1, hx1⟩ : H).1 + d.1, hx2⟩ : H) = ⟨x₀, hx₀⟩ := Subtype.ext hdd
      have heq1 : (⟨x₀ + d.1, hx1⟩ : H) = x := Subtype.ext hd_add
      rw [heq2, heq1] at hconst
      linear_combination -hconst
    have hex_bit : ∀ v : H.direction, ∃ b : ZMod 2,
        affineAddDeriv h Q ⟨x₀ + v.1, by
          simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction v.2 hx₀⟩ -
        affineAddDeriv h Q ⟨x₀, hx₀⟩ = (4 : ZMod 8) * (b.val : ZMod 8) := by
      intro v
      have hm : x₀ + v.1 ∈ H := by
        simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction v.2 hx₀
      have h2z := hD_diff_4 ⟨x₀ + v.1, hm⟩
      generalize hz : affineAddDeriv h Q ⟨x₀ + v.1, hm⟩ - affineAddDeriv h Q ⟨x₀, hx₀⟩ = z at h2z
      have hlt := ZMod.val_lt z
      interval_cases hv : z.val
      · exact ⟨0, by rw [← ZMod.natCast_zmod_val z, hv]; decide⟩
      · exfalso; have : z = 1 := by rw [← ZMod.natCast_zmod_val z, hv]; rfl
        rw [this] at h2z; exact absurd h2z (by decide)
      · exfalso; have : z = 2 := by rw [← ZMod.natCast_zmod_val z, hv]; rfl
        rw [this] at h2z; exact absurd h2z (by decide)
      · exfalso; have : z = 3 := by rw [← ZMod.natCast_zmod_val z, hv]; rfl
        rw [this] at h2z; exact absurd h2z (by decide)
      · exact ⟨1, by rw [← ZMod.natCast_zmod_val z, hv]; decide⟩
      · exfalso; have : z = 5 := by rw [← ZMod.natCast_zmod_val z, hv]; rfl
        rw [this] at h2z; exact absurd h2z (by decide)
      · exfalso; have : z = 6 := by rw [← ZMod.natCast_zmod_val z, hv]; rfl
        rw [this] at h2z; exact absurd h2z (by decide)
      · exfalso; have : z = 7 := by rw [← ZMod.natCast_zmod_val z, hv]; rfl
        rw [this] at h2z; exact absurd h2z (by decide)
    choose b hb using hex_bit
    have h4inj : ∀ a c : ZMod 2,
        (4 : ZMod 8) * (a.val : ZMod 8) = 4 * (c.val : ZMod 8) → a = c := by
      intro a c hac
      rcases zmod2_eq_zero_or_one' a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one' c with rfl | rfl <;>
        first | rfl | exact absurd hac (by decide)
    have h4add : ∀ a c : ZMod 2,
        (4 : ZMod 8) * ((a + c).val : ZMod 8) =
          4 * (a.val : ZMod 8) + 4 * (c.val : ZMod 8) := by
      intro a c; fin_cases a <;> fin_cases c <;> decide
    let Lh : H.direction →ₗ[ZMod 2] ZMod 2 :=
      { toFun := b
        map_add' := fun u v ↦ by
          apply h4inj
          rw [h4add, ← hb (u + v), ← hb u, ← hb v]
          have hm_u : x₀ + u.1 ∈ H := by
            simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction u.2 hx₀
          have hm_v : x₀ + v.1 ∈ H := by
            simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction v.2 hx₀
          have hm_uv : (x₀ + u.1) + v.1 ∈ H := by
            simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction v.2 hm_u
          have hc := (isQuadraticFormOn_iff H Q).mp hQ v h ⟨x₀ + u.1, hm_u⟩ ⟨x₀, hx₀⟩
          rw [affineAddDeriv_apply v _ ⟨x₀ + u.1, hm_u⟩ hm_uv,
            affineAddDeriv_apply v _ ⟨x₀, hx₀⟩ hm_v] at hc
          have heq : (⟨(x₀ + u.1) + v.1, hm_uv⟩ : H) =
              ⟨x₀ + (u + v).1, by
                simpa [vadd_eq_add, add_comm] using
                  AffineSubspace.vadd_mem_of_mem_direction (u + v).2 hx₀⟩ :=
            Subtype.ext (add_assoc _ _ _)
          rw [heq] at hc
          linear_combination hc
        map_smul' := fun c u ↦ by
          rcases zmod2_eq_zero_or_one' c with rfl | rfl
          · simp only [zero_smul, RingHom.id_apply]
            apply h4inj
            have h0 := hb 0
            have heq : (⟨x₀ + (0 : H.direction).1, by
                simpa [vadd_eq_add, add_comm] using
                  AffineSubspace.vadd_mem_of_mem_direction (0 : H.direction).2 hx₀⟩ : H) =
                ⟨x₀, hx₀⟩ := Subtype.ext (add_zero _)
            rw [heq, sub_self] at h0
            rw [← h0]; decide
          · simp }
    rcases LinearMap.exists_leftInverse_of_injective H.direction.subtype
      (Submodule.ker_subtype H.direction) with ⟨ret, hret⟩
    let extL : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := Lh.comp ret
    let zh : Fin n → ZMod 2 := fun i ↦ extL (Pi.single i 1)
    have hzh_dot : ∀ v : H.direction, zh ⬝ᵥ v.1 = b v := by
      intro v
      have hdecomp : v.1 = ∑ i : Fin n, (v.1 i) • Pi.single i (1 : ZMod 2) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp [Pi.single_eq_same]
        · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hretv : ret v.1 = v := LinearMap.congr_fun hret v
      have heval : extL v.1 = zh ⬝ᵥ v.1 := by
        conv_lhs => rw [hdecomp]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, dotProduct, zh, mul_comm]
      rw [← heval]
      change Lh (ret v.1) = b v
      rw [hretv]; rfl
    have hx₀h : x₀ + h.1 ∈ H := by
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction h.2 hx₀
    rcases quadraticForm_zmod8_range_shifted hQ ⟨x₀, hx₀⟩ ⟨x₀ + h.1, hx₀h⟩ with ⟨a₀, ha₀⟩
    let a₀' : ZMod (phaseMod 2) := a₀
    let ch : ZMod (phaseMod 2) := a₀' - phaseEmbed 2 (zh ⬝ᵥ x₀)
    refine ⟨⟨ch, h.1, zh⟩, ?_, rfl⟩
    change (⟨ch, h.1, zh⟩ : WeylHeisenbergGroup 2 n).applyVec φ = φ
    ext y
    rw [WeylHeisenbergGroup.applyVec_ofLp]
    dsimp only [φ]
    rw [affinePhaseSum_ofLp_two, affinePhaseSum_ofLp_two]
    have hmem_iff : y - h.1 ∈ H ↔ y ∈ H := by
      have hsub : y - h.1 = y + h.1 := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply]
        rcases zmod2_eq_zero_or_one' (h.1 i) with hw | hw <;>
          rcases zmod2_eq_zero_or_one' (y i) with hyi | hyi <;> rw [hw, hyi] <;> decide
      rw [hsub]
      constructor
      · intro hm
        have h1 : (y + h.1) + h.1 ∈ H := by
          simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction h.2 hm
        rwa [add_assoc, h2 h.1, add_zero] at h1
      · intro hm
        simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction h.2 hm
    by_cases hyH : y ∈ H
    · have hym : y - h.1 ∈ H := hmem_iff.mpr hyH
      simp only [hym, hyH, ↓reduceDIte]
      have hsub_add : (y - h.1) + h.1 = y := sub_add_cancel y h.1
      have hdir_v : (y - h.1) - x₀ ∈ H.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hym hx₀
      let v : H.direction := ⟨(y - h.1) - x₀, hdir_v⟩
      have hv_eq : x₀ + v.1 = y - h.1 := add_sub_cancel x₀ (y - h.1)
      have hD_y : Q ⟨y, hyH⟩ - Q ⟨y - h.1, hym⟩ =
          affineAddDeriv h Q ⟨x₀, hx₀⟩ + (4 : ZMod 8) * ((b v).val : ZMod 8) := by
        have h1 := hb v
        have hm' : x₀ + v.1 ∈ H := by rw [hv_eq]; exact hym
        have heq : (⟨x₀ + v.1, hm'⟩ : H) = ⟨y - h.1, hym⟩ := Subtype.ext hv_eq
        rw [heq] at h1
        have hm2 : (y - h.1) + h.1 ∈ H := by rw [hsub_add]; exact hyH
        have hd := affineAddDeriv_apply h Q ⟨y - h.1, hym⟩ hm2
        have heq2 : (⟨(y - h.1) + h.1, hm2⟩ : H) = ⟨y, hyH⟩ := Subtype.ext hsub_add
        rw [heq2] at hd
        linear_combination h1 - hd
      have htoAdd_ch : ZMod.toAddCircle ch + ZMod.toAddCircle (zh ⬝ᵥ (y - h.1)) =
          ZMod.toAddCircle (Q ⟨y, hyH⟩) - ZMod.toAddCircle (Q ⟨y - h.1, hym⟩) := by
        have hdot_split : zh ⬝ᵥ (y - h.1) = zh ⬝ᵥ x₀ + b v := by
          rw [← hv_eq, dotProduct_add, hzh_dot v]
        rw [hdot_split, map_add]
        have hch_eq : ZMod.toAddCircle ch =
            ZMod.toAddCircle a₀ - ZMod.toAddCircle (zh ⬝ᵥ x₀) := by
          rw [show ch = a₀' - phaseEmbed 2 (zh ⬝ᵥ x₀) from rfl, map_sub, toAddCircle_phaseEmbed]
          rfl
        have ha₀_eq : ZMod.toAddCircle a₀ = ZMod.toAddCircle (affineAddDeriv h Q ⟨x₀, hx₀⟩) := by
          rw [ha₀, affineAddDeriv_apply h Q ⟨x₀, hx₀⟩ hx₀h, map_sub]
        have h4b : ZMod.toAddCircle (b v) =
            ZMod.toAddCircle ((4 : ZMod 8) * ((b v).val : ZMod 8)) :=
          phase_injective (phase_zmod2_val' (b v))
        rw [hch_eq, ha₀_eq, h4b, ← map_sub, hD_y, map_add]
        abel
      have hph : phase (ZMod.toAddCircle ch) * phase (ZMod.toAddCircle (zh ⬝ᵥ (y - h.1))) *
          phase (ZMod.toAddCircle (Q ⟨y - h.1, hym⟩)) = phase (ZMod.toAddCircle (Q ⟨y, hyH⟩)) := by
        rw [← phase_add, htoAdd_ch, ← phase_add, sub_add_cancel]
      calc
        phase (ZMod.toAddCircle ch) * phase (ZMod.toAddCircle (zh ⬝ᵥ (y - h.1))) *
            (γ * (((Real.sqrt 2 : ℝ) ^ Module.finrank (ZMod 2) H.direction : ℝ) : ℂ)⁻¹ *
              phase (ZMod.toAddCircle (Q ⟨y - h.1, hym⟩)))
          = γ * (((Real.sqrt 2 : ℝ) ^ Module.finrank (ZMod 2) H.direction : ℝ) : ℂ)⁻¹ *
              (phase (ZMod.toAddCircle ch) * phase (ZMod.toAddCircle (zh ⬝ᵥ (y - h.1))) *
                phase (ZMod.toAddCircle (Q ⟨y - h.1, hym⟩))) := by ring
        _ = _ := by rw [hph]
    · have hym : y - h.1 ∉ H := fun hm ↦ hyH (hmem_iff.mp hm)
      simp [hym, hyH]
  have hker_iff : ∀ g : projX.ker, g.1.1.z ∈ dotOrth H.direction := by
    intro g
    rw [mem_dotOrth_iff]
    intro v hv
    have hgx : g.1.1.x = 0 := congrArg Multiplicative.toAdd g.2
    have hfx₀ := congrFun (congrArg WithLp.ofLp g.1.2) x₀
    have hm : x₀ + v ∈ H := by
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hv hx₀
    have hfx1 := congrFun (congrArg WithLp.ofLp g.1.2) (x₀ + v)
    simp only [WeylHeisenbergGroup.applyVec_ofLp, hgx, sub_zero] at hfx₀ hfx1
    have hph0 : phase (ZMod.toAddCircle (g.1.1.phase + phaseEmbed 2 (g.1.1.z ⬝ᵥ x₀))) = 1 := by
      apply mul_right_cancel₀ ((hsupp x₀).mp hx₀)
      rw [map_add, phase_add, toAddCircle_phaseEmbed, one_mul]; exact hfx₀
    have hph1 :
        phase (ZMod.toAddCircle (g.1.1.phase + phaseEmbed 2 (g.1.1.z ⬝ᵥ (x₀ + v)))) = 1 := by
      apply mul_right_cancel₀ ((hsupp (x₀ + v)).mp hm)
      rw [map_add, phase_add, toAddCircle_phaseEmbed, one_mul]; exact hfx1
    have heq : g.1.1.phase + phaseEmbed 2 (g.1.1.z ⬝ᵥ (x₀ + v)) =
        g.1.1.phase + phaseEmbed 2 (g.1.1.z ⬝ᵥ x₀) :=
      ZMod.toAddCircle_injective 4 (phase_injective (hph1.trans hph0.symm))
    have hdot0 : g.1.1.z ⬝ᵥ v = 0 := by
      have h1 := add_left_cancel heq
      rw [dotProduct_add, map_add] at h1
      have h0 : phaseEmbed 2 (g.1.1.z ⬝ᵥ v) = 0 :=
        add_left_cancel (a := phaseEmbed 2 (g.1.1.z ⬝ᵥ x₀)) (by simpa using h1)
      exact phaseEmbed_injective 2 (h0.trans (map_zero (phaseEmbed 2)).symm)
    rw [dotProduct_comm]; exact hdot0
  have hker_surj : ∀ z : dotOrth H.direction, ∃ g : projX.ker, g.1.1.z = z.1 := by
    intro z
    let g : WeylHeisenbergGroup 2 n := ⟨phaseEmbed 2 (z.1 ⬝ᵥ x₀), 0, z.1⟩
    have hgS : g ∈ S := by
      change g.applyVec φ = φ
      ext y
      rw [WeylHeisenbergGroup.applyVec_ofLp]
      dsimp only [φ]
      rw [affinePhaseSum_ofLp_two, affinePhaseSum_ofLp_two]
      simp only [g, sub_zero]
      split_ifs with hy
      · have hdir : y - x₀ ∈ H.direction := by
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hy hx₀
        have hdot : z.1 ⬝ᵥ (y - x₀) = 0 := by
          rw [dotProduct_comm]; exact (mem_dotOrth_iff.mp z.2) (y - x₀) hdir
        have hzy : z.1 ⬝ᵥ y = z.1 ⬝ᵥ x₀ := by
          have := dotProduct_sub z.1 y x₀
          rw [hdot] at this; exact sub_eq_zero.mp this.symm
        rw [hzy, ← phase_add, toAddCircle_phaseEmbed (p := 2) (z.1 ⬝ᵥ x₀), ← map_add]
        have h2' : z.1 ⬝ᵥ x₀ + z.1 ⬝ᵥ x₀ = 0 := by
          rcases zmod2_eq_zero_or_one' (z.1 ⬝ᵥ x₀) with hw | hw <;> rw [hw] <;> decide
        rw [h2', map_zero, phase_zero, one_mul]
      · simp
    exact ⟨⟨⟨g, hgS⟩, rfl⟩, rfl⟩
  have hker_inj : ∀ g₁ g₂ : projX.ker, g₁.1.1.z = g₂.1.1.z → g₁ = g₂ := by
    intro g₁ g₂ hz
    have hx₁ : g₁.1.1.x = 0 := congrArg Multiplicative.toAdd g₁.2
    have hx₂ : g₂.1.1.x = 0 := congrArg Multiplicative.toAdd g₂.2
    have hmul_x : (g₁.1.1 * g₂.1.1⁻¹).x = 0 := by simp [hx₁, hx₂]
    have hmul_z : (g₁.1.1 * g₂.1.1⁻¹).z = 0 := by simp [hz]
    have hmul_ph : (g₁.1.1 * g₂.1.1⁻¹).phase = 0 :=
      hscalar _ (S.mul_mem g₁.1.2 (S.inv_mem g₂.1.2)) hmul_x hmul_z
    exact Subtype.ext (Subtype.ext (mul_inv_eq_one.mp
      (WeylHeisenbergGroup.ext hmul_ph hmul_x hmul_z)))
  let eX : projX.range ≃ H.direction :=
    { toFun := fun y ↦ ⟨Multiplicative.toAdd y.1, by
        rcases y.2 with ⟨g, hg⟩
        have hgx : g.1.x = Multiplicative.toAdd y.1 := congrArg Multiplicative.toAdd hg
        rw [← hgx]; exact hgx_mem g.1 g.2⟩
      invFun := fun h ↦ ⟨Multiplicative.ofAdd h.1, by
        rcases hex_shift h with ⟨g, hg, hgx⟩
        exact ⟨⟨g, hg⟩, by simpa [projX] using congrArg Multiplicative.ofAdd hgx⟩⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  let eZ : projX.ker ≃ dotOrth H.direction :=
    Equiv.ofBijective (fun g ↦ ⟨g.1.1.z, hker_iff g⟩)
      ⟨fun g₁ g₂ h ↦ hker_inj g₁ g₂ (congrArg Subtype.val h),
       fun z ↦ by rcases hker_surj z with ⟨g, hg⟩; exact ⟨g, Subtype.ext hg⟩⟩
  have hcardS : Nat.card S = 2 ^ n := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup projX.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange projX).toEquiv,
      Nat.card_congr eX, Nat.card_congr eZ,
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := H.direction),
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := dotOrth H.direction),
      Nat.card_zmod, ← pow_add, add_comm, finrank_dotOrth_add]
  exact (isStabilizerState_iff 2 n φ).mpr
    ⟨hnorm, S, (isStabilizerSubgroup_iff S).mpr ⟨hcomm, hscalar, hcardS⟩, fun g hg ↦ hg⟩

/-- Every `n`-qubit Clifford-circuit stabilizer state is a Pauli stabilizer state. -/
theorem isStabilizerState_of_isQubitCliffordStabilizerState {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n → ZMod 2)} (hφ : IsQubitCliffordStabilizerState n φ) :
    IsStabilizerState 2 n φ := by
  rcases qubitCliffordStabilizerState_representation hφ with ⟨H, ⟨hHne, Q, ⟨hQ, hrepr⟩, _⟩, _⟩
  rw [hrepr]
  simpa only [one_smul] using
    isStabilizerState_of_quadraticForm_qubit hHne (γ := 1) (by simp) hQ

/-- Pauli stabilizer rank is bounded above by Clifford-circuit stabilizer rank for `p = 2`. -/
theorem stabilizerRank_le_qubitCliffordStabilizerRank {n : ℕ}
    (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) :
    stabilizerRank 2 n ψ ≤ qubitCliffordStabilizerRank n ψ := by
  rw [stabilizerRank_eq_sInf, qubitCliffordStabilizerRank_eq_sInf]
  have hne : { r : ℕ | ∃ (c : Fin r → ℂ) (φ : Fin r → EuclideanSpace ℂ (Fin n → ZMod 2)),
      (∀ i, IsQubitCliffordStabilizerState n (φ i)) ∧ ψ = ∑ i, c i • φ i }.Nonempty := by
    have hX : ∀ (j : Fin n) (χ : EuclideanSpace ℂ (Fin n → ZMod 2)),
        qubitHadamard n j (qubitPhaseS n j (qubitPhaseS n j (qubitHadamard n j χ))) =
          WithLp.toLp 2 fun y ↦ χ.ofLp (Function.update y j (1 + y j)) := by
      intro j χ
      ext y
      simp only [qubitHadamard_ofLp, qubitPhaseS_ofLp, Function.update_self, Function.update_idem]
      have h0 : phase (ZMod.toAddCircle ((0 : ZMod 2).val : ZMod 4)) = 1 := by simp
      have h1 : phase (ZMod.toAddCircle ((1 : ZMod 2).val : ZMod 4)) *
          phase (ZMod.toAddCircle ((1 : ZMod 2).val : ZMod 4)) = -1 := by
        rw [← phase_add, ← map_add]
        have h2 : (((1 : ZMod 2).val : ZMod 4) + ((1 : ZMod 2).val : ZMod 4)) = 2 := by decide
        rw [h2, ← toAddCircle_zmod4ToZMod8, zmod4ToZMod8_eq']
        have h4 : ((2 * (2 : ZMod 4).val : ℕ) : ZMod 8) = 4 := by decide
        rw [h4]
        exact phase_zmod8_four'
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; norm_num
      have hph1 : phase (ZMod.toAddCircle (1 : ZMod 2)) = -1 := by
        rw [phase_zmod2_val' 1]; exact phase_zmod8_four'
      rcases zmod2_eq_zero_or_one' (y j) with hv | hv <;> rw [hv]
      · simp only [map_zero, phase_zero, h0, one_mul, hph1, add_zero]
        have hstep : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                (χ.ofLp (Function.update y j 0) + χ.ofLp (Function.update y j 1)) +
              phase (ZMod.toAddCircle ((1 : ZMod 2).val : ZMod 4)) *
                (phase (ZMod.toAddCircle ((1 : ZMod 2).val : ZMod 4)) *
                  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                    (χ.ofLp (Function.update y j 0) + -1 * χ.ofLp (Function.update y j 1))))) =
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              ((1 + phase (ZMod.toAddCircle ((1 : ZMod 2).val : ZMod 4)) *
                  phase (ZMod.toAddCircle ((1 : ZMod 2).val : ZMod 4))) *
                  χ.ofLp (Function.update y j 0) +
                (1 - phase (ZMod.toAddCircle ((1 : ZMod 2).val : ZMod 4)) *
                  phase (ZMod.toAddCircle ((1 : ZMod 2).val : ZMod 4))) *
                  χ.ofLp (Function.update y j 1)) := by ring
        rw [hstep, hsq, h1]; ring
      · simp only [hph1, h0, one_mul, show (1 : ZMod 2) + 1 = 0 by decide]
        have hstep : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                (χ.ofLp (Function.update y j 0) +
                  phase (ZMod.toAddCircle (0 : ZMod 2)) * χ.ofLp (Function.update y j 1)) +
              -1 * (phase (ZMod.toAddCircle ((1 : ZMod 2).val : ZMod 4)) *
                (phase (ZMod.toAddCircle ((1 : ZMod 2).val : ZMod 4)) *
                  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                    (χ.ofLp (Function.update y j 0) + -1 * χ.ofLp (Function.update y j 1)))))) =
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              ((1 - phase (ZMod.toAddCircle ((1 : ZMod 2).val : ZMod 4)) *
                  phase (ZMod.toAddCircle ((1 : ZMod 2).val : ZMod 4))) *
                  χ.ofLp (Function.update y j 0) +
                (1 + phase (ZMod.toAddCircle ((1 : ZMod 2).val : ZMod 4)) *
                  phase (ZMod.toAddCircle ((1 : ZMod 2).val : ZMod 4))) *
                  χ.ofLp (Function.update y j 1)) := by
          simp only [map_zero, phase_zero, one_mul]; ring
        rw [hstep, hsq, h1]; ring
    have hket : ∀ x : Fin n → ZMod 2, IsQubitCliffordStabilizerState n (Cslib.Quantum.ket x) := by
      intro x
      have hind : ∀ s : Finset (Fin n),
          IsQubitCliffordStabilizerState n
            (Cslib.Quantum.ket (fun i ↦ if i ∈ s then x i else 0)) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          have h0 : (fun _ : Fin n ↦ (0 : ZMod 2)) = 0 := rfl
          simpa [h0] using IsQubitCliffordStabilizerState.zero (n := n)
        | insert a s ha ih =>
          rcases zmod2_eq_zero_or_one' (x a) with hxa0 | hxa1
          · have heq : (fun i ↦ if i ∈ insert a s then x i else 0) =
                (fun i ↦ if i ∈ s then x i else 0) := by
              ext i
              by_cases hia : i = a
              · subst hia; simp [ha, hxa0]
              · simp [hia]
            rw [heq]; exact ih
          · have hfl : qubitHadamard n a (qubitPhaseS n a (qubitPhaseS n a (qubitHadamard n a
                (Cslib.Quantum.ket (fun i ↦ if i ∈ s then x i else 0))))) =
                Cslib.Quantum.ket (fun i ↦ if i ∈ insert a s then x i else 0) := by
              rw [hX]
              ext y
              simp only [Cslib.Quantum.ket_apply]
              have hiff : Function.update y a (1 + y a) = (fun i ↦ if i ∈ s then x i else 0) ↔
                  y = (fun i ↦ if i ∈ insert a s then x i else 0) := by
                constructor <;> intro heq <;> ext i
                · by_cases hia : i = a
                  · subst hia
                    have h := congrFun heq i
                    simp only [ha, ↓reduceIte, Function.update_self] at h
                    simp only [Finset.mem_insert_self, ↓reduceIte, hxa1]
                    rcases zmod2_eq_zero_or_one' (y i) with hv | hv
                    · rw [hv] at h; exact absurd h (by decide)
                    · exact hv
                  · have h := congrFun heq i
                    simp only [Finset.mem_insert, hia, false_or]
                    simpa [Function.update_of_ne hia] using h
                · by_cases hia : i = a
                  · subst hia
                    have h := congrFun heq i
                    simp only [Finset.mem_insert_self, ↓reduceIte, hxa1] at h
                    simp only [ha, ↓reduceIte, Function.update_self, h]; decide
                  · have h := congrFun heq i
                    simp only [Finset.mem_insert, hia, false_or] at h
                    simpa [Function.update_of_ne hia] using h
              by_cases h1 : Function.update y a (1 + y a) = (fun i ↦ if i ∈ s then x i else 0)
              · have h2 : y = (fun i ↦ if i ∈ insert a s then x i else 0) := hiff.mp h1
                rw [ite_eq_left h1, ite_eq_left h2]
              · have h2 : y ≠ (fun i ↦ if i ∈ insert a s then x i else 0) :=
                  fun h ↦ h1 (hiff.mpr h)
                rw [ite_eq_right h1, ite_eq_right h2]
            rw [← hfl]
            exact .hadamard a (.phaseS a (.phaseS a (.hadamard a ih)))
      simpa using hind Finset.univ
    let e : (Fin n → ZMod 2) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp [ZMod.card])
    refine ⟨2 ^ n, fun i ↦ ψ.ofLp (e.symm i), fun i ↦ Cslib.Quantum.ket (e.symm i),
      fun i ↦ hket (e.symm i), ?_⟩
    rw [← Fintype.sum_equiv e (fun x ↦ ψ.ofLp x • Cslib.Quantum.ket x) _ (fun x ↦ by simp)]
    exact (Cslib.Quantum.sum_smul_ket ψ).symm
  exact csInf_le_csInf (OrderBot.bddBelow _) hne (fun r ⟨c, φ, hφ, hψ⟩ ↦
    ⟨c, φ, fun i ↦ isStabilizerState_of_isQubitCliffordStabilizerState (hφ i), hψ⟩)

end ConverseAndComparison

end Papers.arxiv_2107_10551

end

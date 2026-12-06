module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Gavorová, "Topologically-driven
   impossibility of superposing unknown states", arXiv:2111.02391v1,
   https://arxiv.org/abs/2111.02391v1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02391.Defs
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
import Papers.arxiv_2111_02391.SuperpositionImpossibility

/-!
# Superposition Impossibility via No-Section (`arXiv:2111.02391v1`, Appendix A)

Formalizes Appendix A (`sec_alt_proof`) of Zuzana Gavorová, *Topologically-driven impossibility
of superposing unknown states* (`arXiv:2111.02391v1`, `main.tex`):

* `Papers.arxiv_2111_02391.pureStatesHomeomorphCP`: Claim 1 (`claim_complex-projective`),
  the homeomorphism `CP^m ≃ₜ D_pure(ℂ^{m+1})` (i.e., `CP^{n-1} ≃ₜ D_pure(ℂ^n)` for `n = m + 1`).
* `Papers.arxiv_2111_02391.not_exists_continuous_section_cp`: Claim 2 (`claim_alg-top`),
  nonexistence of a continuous section of `p : S^{2m+1} → CP^m` for `m ≥ 1` (`n = m + 1 ≥ 2`).
* `Papers.arxiv_2111_02391.not_exists_continuous_section_pureStates`: Lemma 2 (`thm_alg-top`),
  nonexistence of a continuous section of `π : S^{2m+1} → D_pure(ℂ^{m+1})` for `m ≥ 1`.
* `Papers.arxiv_2111_02391.not_exists_continuous_exact_superposition_via_no_section`:
  exact-case proof of Theorem 1 for `d = m + 2 ≥ 3` (`main.tex:599-614`) via Lemma 2.
-/

public section

namespace Papers.arxiv_2111_02391

open Matrix Metric
open TauCeti

/-! ### Claim 1 (`claim_complex-projective`): `D_pure(ℂ^n) ≃ₜ CP^{n-1}` -/

section Claim1

/-- The canonical map `t : CP^m → D_pure(ℂ^{m+1})` descending from `u ↦ |u⟩⟨u|` (`main.tex:630`). -/
private noncomputable def cpToPureStatesFun (m : ℕ) :
    ComplexProjectiveSpace m → pureStates (Fin (m + 1)) :=
  ComplexProjectiveSpace.lift m pureStateOfSphere fun c u ↦ by
    apply Subtype.ext
    rw [pureStateOfSphere_val, pureStateOfSphere_val]
    exact Cslib.Quantum.pureState_smul_of_norm_eq_one c.1 (by simp) u.1

private theorem cpToPureStatesFun_mk (m : ℕ) (u : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :
    cpToPureStatesFun m (ComplexProjectiveSpace.mk m u) = pureStateOfSphere u :=
  ComplexProjectiveSpace.lift_mk m _ _ u

private theorem continuous_cpToPureStatesFun (m : ℕ) : Continuous (cpToPureStatesFun m) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨u, rfl⟩ := ComplexProjectiveSpace.mk_surjective m p
  exact ComplexProjectiveSpace.continuousAt_lift m _ continuous_pureStateOfSphere.continuousAt

private theorem bijective_cpToPureStatesFun (m : ℕ) :
    Function.Bijective (cpToPureStatesFun m) := by
  constructor
  · intro p q hpq
    obtain ⟨u, rfl⟩ := ComplexProjectiveSpace.mk_surjective m p
    obtain ⟨v, rfl⟩ := ComplexProjectiveSpace.mk_surjective m q
    rw [cpToPureStatesFun_mk, cpToPureStatesFun_mk] at hpq
    have hval : Cslib.Quantum.pureState u.1 = Cslib.Quantum.pureState v.1 := by
      have h := congrArg Subtype.val hpq
      simpa only [pureStateOfSphere_val] using h
    have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    obtain ⟨c, hc⟩ := (pureState_eq_pureState_iff hu).mp hval
    rw [ComplexProjectiveSpace.mk_eq_mk_iff]
    exact ⟨c, Subtype.ext hc⟩
  · intro ρ
    obtain ⟨u, rfl⟩ := pureStateOfSphere_surjective ρ
    exact ⟨ComplexProjectiveSpace.mk m u, cpToPureStatesFun_mk m u⟩

/-- **Claim 1 (`claim_complex-projective`, `main.tex:618-620`)**: Complex projective space `CP^m` is
homeomorphic to the space `D_pure(ℂ^{m+1})` of pure density matrices (`n = m + 1 ≥ 1`). -/
noncomputable def pureStatesHomeomorphCP (m : ℕ) :
    ComplexProjectiveSpace m ≃ₜ pureStates (Fin (m + 1)) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (cpToPureStatesFun m) (bijective_cpToPureStatesFun m))
    (continuous_cpToPureStatesFun m)

@[simp]
theorem pureStatesHomeomorphCP_mk (m : ℕ) (u : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :
    pureStatesHomeomorphCP m (ComplexProjectiveSpace.mk m u) = pureStateOfSphere u :=
  cpToPureStatesFun_mk m u

end Claim1

/-! ### Claim 2 (`claim_alg-top`) and Lemma 2 (`thm_alg-top`) -/

section NoSection

/-- **Claim 2 (`claim_alg-top`, `main.tex:624-626`)**: For `m ≥ 1` (`n = m + 1 ≥ 2`), the quotient
map `p : S^{2m+1} → CP^m` has no continuous section `s : CP^m → S^{2m+1}` with `p ∘ s = id`. -/
theorem not_exists_continuous_section_cp {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ s : ComplexProjectiveSpace m → sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1,
      Continuous s ∧ ∀ x, ComplexProjectiveSpace.mk m (s x) = x := by
  rintro ⟨s, hs_cont, hsec⟩
  -- A continuous section `s` induces a continuous `1`-homogeneous map
  -- `u ↦ ⟨s([u]), u⟩ : S^{2m+1} → S¹`.
  have hnorm_inner : ∀ u : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1,
      ‖inner ℂ (s (ComplexProjectiveSpace.mk m u)).1 u.1‖ = 1 := by
    intro u
    have hmk : ComplexProjectiveSpace.mk m (s (ComplexProjectiveSpace.mk m u)) =
        ComplexProjectiveSpace.mk m u := hsec (ComplexProjectiveSpace.mk m u)
    obtain ⟨c, hc⟩ := (ComplexProjectiveSpace.mk_eq_mk_iff m _ _).mp hmk
    have hval : (s (ComplexProjectiveSpace.mk m u)).1 = (c : ℂ) • u.1 :=
      (congrArg Subtype.val hc).symm
    have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hc1 : ‖(c : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp c.2
    rw [hval, inner_smul_left, inner_self_eq_norm_sq_to_K, hu1]
    simp [hc1]
  let g : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1 → Circle := fun u ↦
    ⟨inner ℂ (s (ComplexProjectiveSpace.mk m u)).1 u.1,
      mem_sphere_zero_iff_norm.mpr (hnorm_inner u)⟩
  have hg_cont : Continuous g := by
    have hc : Continuous (fun u : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1 ↦
        inner ℂ (s (ComplexProjectiveSpace.mk m u)).1 u.1) :=
      Continuous.inner
        (continuous_subtype_val.comp (hs_cont.comp (ComplexProjectiveSpace.continuous_mk m)))
        continuous_subtype_val
    exact hc.subtype_mk _
  have hg_hom : IsHomogeneousOnSphere 1 g := by
    intro c u
    apply Subtype.ext
    change inner ℂ (s (ComplexProjectiveSpace.mk m (circleSmulSphere c u))).1
        (circleSmulSphere c u).1 =
      (c : ℂ) ^ (1 : ℤ) * inner ℂ (s (ComplexProjectiveSpace.mk m u)).1 u.1
    let cS : sphere (0 : ℂ) 1 := ⟨c.1, by rw [mem_sphere_zero_iff_norm]; exact Circle.norm_coe c⟩
    have hmk : ComplexProjectiveSpace.mk m (circleSmulSphere c u) =
        ComplexProjectiveSpace.mk m u := by
      have heq : circleSmulSphere c u = cS • u := Subtype.ext (circleSmulSphere_val c u)
      rw [heq, ComplexProjectiveSpace.mk_smul]
    rw [hmk, circleSmulSphere_val, inner_smul_right, zpow_one]
  exact not_exists_continuous_homogeneous_sphere hm (by decide) ⟨g, hg_cont, hg_hom⟩

/-- **Lemma 2 (`thm_alg-top`, `main.tex:593-595`)**: For `m ≥ 1` (`n = m + 1 ≥ 2`), the outer
product map `π : S^{2m+1} → D_pure(ℂ^{m+1})` (`|u⟩ ↦ |u⟩⟨u|`) has no continuous section. -/
theorem not_exists_continuous_section_pureStates {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ s : pureStates (Fin (m + 1)) → sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1,
      Continuous s ∧ ∀ ρ, pureStateOfSphere (s ρ) = ρ := by
  rintro ⟨s, hs_cont, hsec⟩
  let t := pureStatesHomeomorphCP m
  refine not_exists_continuous_section_cp hm ⟨s ∘ t, hs_cont.comp t.continuous, fun x ↦ ?_⟩
  apply t.injective
  rw [pureStatesHomeomorphCP_mk, Function.comp_apply, hsec]

end NoSection

/-! ### Exact-case Theorem 1 (`d ≥ 3`) via Lemma 2 (`main.tex:599-614`) -/

section ExactCase

/-- Isometric embedding `ℂ^{m+1} ↪ ℂ^{m+2}` onto the subspace orthogonal to `|0⟩ = e_0`
(`main.tex:605`). -/
private noncomputable def embedOrthZero (m : ℕ) (u : EuclideanSpace ℂ (Fin (m + 1))) :
    EuclideanSpace ℂ (Fin (m + 2)) :=
  WithLp.toLp 2 (Fin.cons (0 : ℂ) u.ofLp)

private theorem embedOrthZero_norm (m : ℕ) (u : EuclideanSpace ℂ (Fin (m + 1))) :
    ‖embedOrthZero m u‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [embedOrthZero, Fin.sum_univ_succ]

private theorem inner_embedOrthZero_single_zero (m : ℕ) (u : EuclideanSpace ℂ (Fin (m + 1))) :
    inner ℂ (embedOrthZero m u) (EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)) = 0 := by
  rw [EuclideanSpace.inner_single_right]
  simp [embedOrthZero]

private theorem continuous_embedOrthZero (m : ℕ) : Continuous (embedOrthZero m) := by
  have hpi : Continuous (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦
      Fin.cons (α := fun _ ↦ ℂ) (0 : ℂ) u.ofLp) := by
    rw [continuous_pi_iff]
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa using (continuous_const : Continuous (fun _ : EuclideanSpace ℂ (Fin (m + 1)) ↦ (0 : ℂ)))
    · intro j
      simpa using PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℂ) j
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (m + 2) ↦ ℂ)).comp hpi

/-- Embedding of `D_pure(ℂ^{m+1})` into `D_pure(ℂ^{m+2})` orthogonal to `|0⟩`. -/
private noncomputable def embedPureState (m : ℕ) (ρ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  Matrix.of fun i j ↦
    Fin.cases (motive := fun _ ↦ ℂ) (0 : ℂ)
      (fun i' ↦ Fin.cases (motive := fun _ ↦ ℂ) (0 : ℂ) (fun j' ↦ ρ i' j') j) i

private theorem embedPureState_pureState (m : ℕ) (u : EuclideanSpace ℂ (Fin (m + 1))) :
    embedPureState m (Cslib.Quantum.pureState u) =
      Cslib.Quantum.pureState (embedOrthZero m u) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [embedPureState, embedOrthZero, Cslib.Quantum.pureState_apply]

private theorem continuous_embedPureState (m : ℕ) : Continuous (embedPureState m) := by
  have h : Continuous (fun ρ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ ↦
      fun i j : Fin (m + 2) ↦
        Fin.cases (motive := fun _ ↦ ℂ) (0 : ℂ)
          (fun i' ↦ Fin.cases (motive := fun _ ↦ ℂ) (0 : ℂ) (fun j' ↦ ρ i' j') j) i) := by
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · exact continuous_const
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · exact continuous_const
      · exact (continuous_apply j').comp (continuous_apply i')
  exact h

/-- **Exact superposition impossibility for `d ≥ 3` via Lemma 2 (`main.tex:599-614`)**: For
`m ≥ 1` (`d = m + 2 ≥ 3`) and `α, β ∈ ℂ \ {0}`, no continuous
`A : D_pure(ℂ^d) × D_pure(ℂ^d) → D_+(ℂ^d)` prepares an exact superposition
`α e^{iφ(|u⟩,|v⟩)} |u⟩ + β |v⟩` on all orthogonal pairs `(|u⟩, |v⟩)`. -/
theorem not_exists_continuous_exact_superposition_via_no_section {m : ℕ} (hm : 1 ≤ m)
    {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ¬ ∃ (A : pureStates (Fin (m + 2)) × pureStates (Fin (m + 2)) → nonzeroPosSemidef (Fin (m + 2)))
        (φ : sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1 →
          sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1 → ℝ),
      Continuous A ∧
      ∀ (u v : sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1), inner ℂ u.1 v.1 = 0 →
        Cslib.Quantum.normalizeDensity (A (pureStateOfSphere u, pureStateOfSphere v)).1 =
          superposState α β (φ u v) u.1 v.1 := by
  rintro ⟨A, φ, hA_cont, hexact⟩
  let e0 : sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1 :=
    ⟨EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ), by simp⟩
  let embS : pureStates (Fin (m + 1)) → pureStates (Fin (m + 2)) := fun ρ ↦
    ⟨embedPureState m ρ.1, by
      obtain ⟨u, hu, hρ⟩ := mem_pureStates_iff.mp ρ.2
      rw [← hρ, embedPureState_pureState]
      exact pureState_mem_pureStates (by rw [embedOrthZero_norm, hu])⟩
  have hembS_cont : Continuous embS :=
    ((continuous_embedPureState m).comp continuous_subtype_val).subtype_mk _
  let c : ℂ := ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) / (α * star β)
  -- `h(ρ) = ((|α|² + |β|²) / (α β*)) · ρ · (A(ρ, |0⟩⟨0|) / tr A) · |0⟩` on `K ≅ ℂ^{m+1}`.
  let hVec : pureStates (Fin (m + 1)) → EuclideanSpace ℂ (Fin (m + 1)) := fun ρ ↦
    let M := Cslib.Quantum.normalizeDensity (A (embS ρ, pureStateOfSphere e0)).1
    let v : EuclideanSpace ℂ (Fin (m + 2)) :=
      c • ((embS ρ).1 * M).toEuclideanLin e0.1
    WithLp.toLp 2 fun j : Fin (m + 1) ↦ v.ofLp j.succ
  have hVec_cont : Continuous hVec := by
    have hM : Continuous (fun ρ : pureStates (Fin (m + 1)) ↦
        Cslib.Quantum.normalizeDensity (A (embS ρ, pureStateOfSphere e0)).1) :=
      continuous_normalizeDensityOn.comp
        (hA_cont.comp (hembS_cont.prodMk continuous_const))
    have hpi : Continuous (fun ρ : pureStates (Fin (m + 1)) ↦
        fun j : Fin (m + 1) ↦
          c * ∑ k : Fin (m + 2), ((embS ρ).1 *
            Cslib.Quantum.normalizeDensity (A (embS ρ, pureStateOfSphere e0)).1) j.succ k *
            e0.1.ofLp k) := by
      rw [continuous_pi_iff]
      intro j
      have hterm : ∀ k : Fin (m + 2), Continuous (fun ρ : pureStates (Fin (m + 1)) ↦
          ((embS ρ).1 *
            Cslib.Quantum.normalizeDensity (A (embS ρ, pureStateOfSphere e0)).1) j.succ k *
            e0.1.ofLp k) := fun k ↦ by
        have hent : Continuous (fun ρ : pureStates (Fin (m + 1)) ↦
            ∑ l : Fin (m + 2), (embS ρ).1 j.succ l *
              (Cslib.Quantum.normalizeDensity (A (embS ρ, pureStateOfSphere e0)).1) l k) := by
          have hl : ∀ l : Fin (m + 2), Continuous (fun ρ : pureStates (Fin (m + 1)) ↦
              (embS ρ).1 j.succ l *
                (Cslib.Quantum.normalizeDensity (A (embS ρ, pureStateOfSphere e0)).1) l k) :=
            fun l ↦ by
              have h1 : Continuous (fun ρ : pureStates (Fin (m + 1)) ↦ (embS ρ).1 j.succ l) :=
                (continuous_apply l).comp
                  ((continuous_apply j.succ).comp
                    ((continuous_embedPureState m).comp continuous_subtype_val))
              have h2 : Continuous (fun ρ : pureStates (Fin (m + 1)) ↦
                  (Cslib.Quantum.normalizeDensity
                    (A (embS ρ, pureStateOfSphere e0)).1) l k) :=
                (continuous_apply k).comp ((continuous_apply l).comp hM)
              exact h1.mul h2
          fun_prop
        exact hent.mul continuous_const
      fun_prop
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℂ)).comp hpi
  -- Evaluate `hVec (|u⟩⟨u|) = e^{iφ} |u⟩` (`main.tex:611`).
  have hVec_eq : ∀ u : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1,
      hVec (pureStateOfSphere u) =
        Complex.exp (Complex.I * (φ ⟨embedOrthZero m u.1, by
          rw [mem_sphere_zero_iff_norm, embedOrthZero_norm, mem_sphere_zero_iff_norm.mp u.2]⟩ e0 :
          ℂ)) • u.1 := by
    intro u
    let uBig : sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1 :=
      ⟨embedOrthZero m u.1, by
        rw [mem_sphere_zero_iff_norm, embedOrthZero_norm, mem_sphere_zero_iff_norm.mp u.2]⟩
    have huBig_norm : ‖uBig.1‖ = 1 := mem_sphere_zero_iff_norm.mp uBig.2
    have he0_norm : ‖e0.1‖ = 1 := mem_sphere_zero_iff_norm.mp e0.2
    have horth : inner ℂ uBig.1 e0.1 = 0 := inner_embedOrthZero_single_zero m u.1
    have hemb_eq : embS (pureStateOfSphere u) = pureStateOfSphere uBig := by
      apply Subtype.ext
      simp only [embS, pureStateOfSphere_val]
      exact embedPureState_pureState m u.1
    have hM_eq : Cslib.Quantum.normalizeDensity (A (embS (pureStateOfSphere u),
        pureStateOfSphere e0)).1 = superposState α β (φ uBig e0) uBig.1 e0.1 := by
      rw [hemb_eq]
      exact hexact uBig e0 horth
    let ψ := superposVec α β (φ uBig e0) uBig.1 e0.1
    have hnormS : superposState α β (φ uBig e0) uBig.1 e0.1 =
        ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ)⁻¹ : ℂ) • Cslib.Quantum.pureState ψ :=
      superposState_eq_smul_pureState_of_orth α β _ huBig_norm he0_norm horth
    have hψ_e0 : inner ℂ ψ e0.1 = star β :=
      inner_superposVec_right_of_orth α β _ he0_norm horth
    have hu_ψ : inner ℂ uBig.1 ψ = α * Complex.exp (Complex.I * (φ uBig e0 : ℂ)) :=
      inner_left_superposVec_of_orth α β _ huBig_norm horth
    have hlin_pure : ∀ (a b : EuclideanSpace ℂ (Fin (m + 2))),
        (Cslib.Quantum.pureState a).toEuclideanLin b = (inner ℂ a b) • a := by
      intro a b
      ext i
      change (Cslib.Quantum.pureState a *ᵥ b.ofLp) i = (inner ℂ a b) * a.ofLp i
      rw [mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Cslib.Quantum.pureState_apply, Pi.star_apply]
      ring
    have hv_eq : c • ((embS (pureStateOfSphere u)).1 *
        Cslib.Quantum.normalizeDensity (A (embS (pureStateOfSphere u),
          pureStateOfSphere e0)).1).toEuclideanLin e0.1 =
        Complex.exp (Complex.I * (φ uBig e0 : ℂ)) • uBig.1 := by
      rw [hM_eq, hemb_eq, pureStateOfSphere_val, hnormS, Matrix.mul_smul, map_smul,
        LinearMap.smul_apply]
      have hmul : (Cslib.Quantum.pureState uBig.1 * Cslib.Quantum.pureState ψ).toEuclideanLin e0.1 =
          (Cslib.Quantum.pureState uBig.1).toEuclideanLin
            ((Cslib.Quantum.pureState ψ).toEuclideanLin e0.1) := by
        change Matrix.toLpLin 2 2
          (Cslib.Quantum.pureState uBig.1 * Cslib.Quantum.pureState ψ) e0.1 = _
        rw [Matrix.toLpLin_mul_same]
        rfl
      rw [hmul, hlin_pure ψ e0.1, map_smul, hlin_pure uBig.1 ψ, hψ_e0, hu_ψ, smul_smul, smul_smul,
        smul_smul]
      congr 1
      have hβs : star β ≠ 0 := star_ne_zero.mpr hβ
      have hden : ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      dsimp only [c]
      push_cast at hden ⊢
      field_simp [hα, hβs, hden]
    ext j
    change (c • ((embS (pureStateOfSphere u)).1 *
      Cslib.Quantum.normalizeDensity (A (embS (pureStateOfSphere u),
        pureStateOfSphere e0)).1).toEuclideanLin e0.1).ofLp j.succ = _
    rw [hv_eq]
    simp [uBig, embedOrthZero]
  -- `hVec` lands on the unit sphere `S^{2m+1}` and defines a continuous section of `π`.
  let s : pureStates (Fin (m + 1)) → sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1 := fun ρ ↦
    ⟨hVec ρ, by
      obtain ⟨u, rfl⟩ := pureStateOfSphere_surjective ρ
      rw [hVec_eq u, mem_sphere_zero_iff_norm, norm_smul, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, one_mul, mem_sphere_zero_iff_norm.mp u.2]⟩
  have hs_cont : Continuous s := hVec_cont.subtype_mk _
  refine not_exists_continuous_section_pureStates hm ⟨s, hs_cont, fun ρ ↦ ?_⟩
  obtain ⟨u, rfl⟩ := pureStateOfSphere_surjective ρ
  apply Subtype.ext
  rw [pureStateOfSphere_val, pureStateOfSphere_val]
  change Cslib.Quantum.pureState (hVec (pureStateOfSphere u)) = Cslib.Quantum.pureState u.1
  rw [hVec_eq u]
  exact Cslib.Quantum.pureState_smul_of_norm_eq_one _
    (by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _) u.1

/-- **Exact superposition impossibility for all input pairs (`d ≥ 3`, `main.tex:600-605`)**:
corollary of `not_exists_continuous_exact_superposition_via_no_section` without restricting to
orthogonal pairs. -/
theorem not_exists_continuous_exact_superposition_all_via_no_section {m : ℕ} (hm : 1 ≤ m)
    {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ¬ ∃ (A : pureStates (Fin (m + 2)) × pureStates (Fin (m + 2)) → nonzeroPosSemidef (Fin (m + 2)))
        (φ : sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1 →
          sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1 → ℝ),
      Continuous A ∧
      ∀ u v : sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1,
        Cslib.Quantum.normalizeDensity (A (pureStateOfSphere u, pureStateOfSphere v)).1 =
          superposState α β (φ u v) u.1 v.1 := by
  rintro ⟨A, φ, hcont, hexact⟩
  exact not_exists_continuous_exact_superposition_via_no_section hm hα hβ
    ⟨A, φ, hcont, fun u v _ ↦ hexact u v⟩

end ExactCase

end Papers.arxiv_2111_02391

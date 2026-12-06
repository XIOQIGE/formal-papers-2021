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

public import Papers.arxiv_2111_02391.ExplicitTomography
public import Papers.arxiv_2111_02391.HouseholderBounds
import Papers.arxiv_2111_02391.SuperpositionImpossibility

/-!
# Random Superposition Possibility and Multi-Outcome Separation
(`arXiv:2111.02391v1`, §1.2 Table 1, Appendix B.2, Appendix B.3)

Formalizes:

* `Papers.arxiv_2111_02391.exists_randomSuperposition_circuit_uniform` and
  `Papers.arxiv_2111_02391.exists_randomSuperposition_circuit`: Theorem 4
  (`thm_random_possible`, `main.tex:841-852`) — fixed target phase functions `φ_r` independent
  of `ε` and deferred-measurement unitary circuits with `d²` success outcomes, `Π_fail = 0`, and
  `p_succ = 1` approximating random superpositions within total trace-norm error `≤ ε` for all
  pure input pairs.
* `Papers.arxiv_2111_02391.AchievesKSuperposition`: Definition 4 (`def_approxrandsup`,
  `main.tex:1014-1029`).
* `Papers.arxiv_2111_02391.not_achievesKSuperposition_of_one_left`,
  `Papers.arxiv_2111_02391.not_achievesKSuperposition_of_one_right`, and
  `Papers.arxiv_2111_02391.achievesKSuperposition_sq`: the Table 1 separation
  (`table_det-random`, `main.tex:153-166, 1032`).
-/

public section

namespace Papers.arxiv_2111_02391

open Matrix Finset Metric Filter Topology
open scoped Kronecker ComplexOrder

universe u

/-! ### Theorem 4 (`thm_random_possible`): Deferred-Measurement Random Superposition Circuit -/

section RandomSuperpositionTheorem

/-- Explicit equivalence `Fin d × Fin d ≃ Fin (d ^ 2)`. -/
private noncomputable def pairEquivSq (d : ℕ) : Fin d × Fin d ≃ Fin (d ^ 2) :=
  finProdFinEquiv.trans (Fin.castOrderIso (sq d).symm).toEquiv

/-- Unshifted phase `φ₀(r, u, v)` aligning `α e^{iφ₀} |u⟩ + β |v⟩` with
`|α| vec_{r_x}(|u⟩⟨u|) + |β| vec_{r_y}(|v⟩⟨v|)`. -/
private noncomputable def randomSuperposPhase0 {d : ℕ} (hd : 0 < d) (α β : ℂ)
    (rp : Fin d × Fin d) (u v : sphere (0 : EuclideanSpace ℂ (Fin d)) 1) : ℝ :=
  Complex.arg (inner ℂ u.1 (vecAt hd rp.1 (pureStateOfSphere u))) -
    Complex.arg (inner ℂ v.1 (vecAt hd rp.2 (pureStateOfSphere v))) -
    Complex.arg α + Complex.arg β

/-- Global phase factor `θ_y - arg(β)` relating the chart superposition to `superposVec`. -/
private noncomputable def randomSuperposGlobalPhase {d : ℕ} (hd : 0 < d) (β : ℂ)
    (j : Fin d) (v : sphere (0 : EuclideanSpace ℂ (Fin d)) 1) : ℝ :=
  Complex.arg (inner ℂ v.1 (vecAt hd j (pureStateOfSphere v))) - Complex.arg β

/-- Phase `φ r u v` realizing `|α| vec_{r_x}(|u⟩⟨u|) + |β| vec_{r_y}(|v⟩⟨v|)` whenever it is
nonzero, and falling back to `+ π` on the zero-cancellation locus so `superposVec ≠ 0`
everywhere. -/
private noncomputable def randomSuperposPhase {d : ℕ} (hd : 0 < d) (α β : ℂ)
    (r : Fin (d ^ 2)) (u v : sphere (0 : EuclideanSpace ℂ (Fin d)) 1) : ℝ :=
  let rp := (pairEquivSq d).symm r
  let φ0 := randomSuperposPhase0 hd α β rp u v
  if ((‖α‖ : ℝ) : ℂ) • vecAt hd rp.1 (pureStateOfSphere u) +
      ((‖β‖ : ℝ) : ℂ) • vecAt hd rp.2 (pureStateOfSphere v) ≠ 0 then
    φ0
  else
    φ0 + Real.pi

private theorem vecAt_eq_exp_arg_smul {d : ℕ} (hd : 0 < d) (i : Fin d)
    (u : sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    vecAt hd i (pureStateOfSphere u) =
      Complex.exp (Complex.I * (Complex.arg (inner ℂ u.1 (vecAt hd i (pureStateOfSphere u))) : ℂ)) •
        u.1 := by
  obtain ⟨γ, hγ⟩ := (isVecMap_iff_exists_phase (vecAt hd i)).mp (isVecMap_vecAt hd i)
  have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hinner : inner ℂ u.1 (vecAt hd i (pureStateOfSphere u)) =
      Complex.exp (Complex.I * (γ u : ℂ)) := by
    rw [hγ u, inner_smul_right, inner_self_eq_norm_sq_to_K, hu1]
    simp
  have hnorm : ‖inner ℂ u.1 (vecAt hd i (pureStateOfSphere u))‖ = 1 := by
    rw [hinner, mul_comm]
    exact Complex.norm_exp_ofReal_mul_I (γ u)
  have hpolar := Complex.norm_mul_exp_arg_mul_I (inner ℂ u.1 (vecAt hd i (pureStateOfSphere u)))
  rw [hnorm, Complex.ofReal_one, one_mul, mul_comm _ Complex.I] at hpolar
  conv_lhs => rw [hγ u, ← hinner, ← hpolar]

private theorem targetVec_eq_exp_smul_superposVec {d : ℕ} (hd : 0 < d) (α β : ℂ)
    (rp : Fin d × Fin d) (u v : sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    ((‖α‖ : ℝ) : ℂ) • vecAt hd rp.1 (pureStateOfSphere u) +
        ((‖β‖ : ℝ) : ℂ) • vecAt hd rp.2 (pureStateOfSphere v) =
      Complex.exp (Complex.I * (randomSuperposGlobalPhase hd β rp.2 v : ℂ)) •
        superposVec α β (randomSuperposPhase0 hd α β rp u v) u.1 v.1 := by
  rw [superposVec_eq, smul_add, smul_smul, smul_smul]
  conv_lhs =>
    rw [vecAt_eq_exp_arg_smul hd rp.1 u, vecAt_eq_exp_arg_smul hd rp.2 v, smul_smul, smul_smul]
  congr 1
  · congr 1
    have hα_pol : ((‖α‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (Complex.arg α : ℂ)) = α := by
      rw [mul_comm Complex.I]
      exact Complex.norm_mul_exp_arg_mul_I α
    calc
      ((‖α‖ : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            (Complex.arg (inner ℂ u.1 (vecAt hd rp.1 (pureStateOfSphere u))) : ℂ))
          = ((‖α‖ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (randomSuperposGlobalPhase hd β rp.2 v : ℂ) +
                (Complex.I * (Complex.arg α : ℂ) +
                  Complex.I * (randomSuperposPhase0 hd α β rp u v : ℂ))) := by
            congr 2
            unfold randomSuperposGlobalPhase randomSuperposPhase0
            push_cast
            ring
      _ = Complex.exp (Complex.I * (randomSuperposGlobalPhase hd β rp.2 v : ℂ)) *
            ((((‖α‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (Complex.arg α : ℂ))) *
              Complex.exp (Complex.I * (randomSuperposPhase0 hd α β rp u v : ℂ))) := by
            rw [Complex.exp_add, Complex.exp_add]
            ring
      _ = Complex.exp (Complex.I * (randomSuperposGlobalPhase hd β rp.2 v : ℂ)) *
            (α * Complex.exp (Complex.I * (randomSuperposPhase0 hd α β rp u v : ℂ))) := by
            rw [hα_pol]
  · congr 1
    have hβ_pol : ((‖β‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (Complex.arg β : ℂ)) = β := by
      rw [mul_comm Complex.I]
      exact Complex.norm_mul_exp_arg_mul_I β
    calc
      ((‖β‖ : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            (Complex.arg (inner ℂ v.1 (vecAt hd rp.2 (pureStateOfSphere v))) : ℂ))
          = ((‖β‖ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (randomSuperposGlobalPhase hd β rp.2 v : ℂ) +
                Complex.I * (Complex.arg β : ℂ)) := by
            congr 2
            unfold randomSuperposGlobalPhase
            push_cast
            ring
      _ = Complex.exp (Complex.I * (randomSuperposGlobalPhase hd β rp.2 v : ℂ)) *
            (((‖β‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (Complex.arg β : ℂ))) := by
            rw [Complex.exp_add]
            ring
      _ = Complex.exp (Complex.I * (randomSuperposGlobalPhase hd β rp.2 v : ℂ)) * β := by
            rw [hβ_pol]

private theorem randomSuperposPhase_ne_zero {d : ℕ} (hd : 0 < d) {α β : ℂ}
    (hβ : β ≠ 0) (r : Fin (d ^ 2))
    (u v : sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
    superposVec α β (randomSuperposPhase hd α β r u v) u.1 v.1 ≠ 0 := by
  let rp := (pairEquivSq d).symm r
  let φ0 := randomSuperposPhase0 hd α β rp u v
  have hrel := targetVec_eq_exp_smul_superposVec hd α β rp u v
  have hexp_ne : Complex.exp (Complex.I * (randomSuperposGlobalPhase hd β rp.2 v : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  unfold randomSuperposPhase
  dsimp only
  split_ifs with hne
  · intro h0
    apply hne
    rw [hrel, h0, smul_zero]
  · push Not at hne
    have h0 : superposVec α β φ0 u.1 v.1 = 0 := by
      have : Complex.exp (Complex.I * (randomSuperposGlobalPhase hd β rp.2 v : ℂ)) •
          superposVec α β φ0 u.1 v.1 = 0 := by
        rw [← hrel]; exact hne
      exact (smul_eq_zero.mp this).resolve_left hexp_ne
    have hpi : superposVec α β (φ0 + Real.pi) u.1 v.1 = (2 : ℂ) • (β • v.1) := by
      rw [superposVec_eq]
      have hexp_pi : Complex.exp (Complex.I * ((φ0 + Real.pi : ℝ) : ℂ)) =
          -Complex.exp (Complex.I * (φ0 : ℂ)) := by
        push_cast
        rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
        ring
      rw [hexp_pi, mul_neg, neg_smul]
      have hsub : (α * Complex.exp (Complex.I * (φ0 : ℂ))) • u.1 = -(β • v.1) := by
        have h0' := h0
        rw [superposVec_eq] at h0'
        exact eq_neg_of_add_eq_zero_left h0'
      rw [hsub, neg_neg, two_smul]
    rw [hpi]
    have hv_ne : v.1 ≠ 0 := by
      intro hv0
      have := mem_sphere_zero_iff_norm.mp v.2
      rw [hv0, norm_zero] at this
      norm_num at this
    exact smul_ne_zero (by norm_num) (smul_ne_zero hβ hv_ne)

private theorem superposState_randomSuperposPhase_of_ne_zero {d : ℕ} (hd : 0 < d) (α β : ℂ)
    (r : Fin (d ^ 2)) (u v : sphere (0 : EuclideanSpace ℂ (Fin d)) 1)
    (hne : ((‖α‖ : ℝ) : ℂ) • vecAt hd ((pairEquivSq d).symm r).1 (pureStateOfSphere u) +
      ((‖β‖ : ℝ) : ℂ) • vecAt hd ((pairEquivSq d).symm r).2 (pureStateOfSphere v) ≠ 0) :
    superposState α β (randomSuperposPhase hd α β r u v) u.1 v.1 =
      Cslib.Quantum.normalizeDensity (Cslib.Quantum.pureState
        (((‖α‖ : ℝ) : ℂ) • vecAt hd ((pairEquivSq d).symm r).1 (pureStateOfSphere u) +
          ((‖β‖ : ℝ) : ℂ) • vecAt hd ((pairEquivSq d).symm r).2 (pureStateOfSphere v))) := by
  let rp := (pairEquivSq d).symm r
  have hph : randomSuperposPhase hd α β r u v = randomSuperposPhase0 hd α β rp u v := by
    unfold randomSuperposPhase
    exact ite_eq_left hne
  rw [hph, superposState_eq_normalizeDensity]
  congr 1
  have hrel := targetVec_eq_exp_smul_superposVec hd α β rp u v
  have hnorm1 : ‖Complex.exp (Complex.I * (randomSuperposGlobalPhase hd β rp.2 v : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hrel, Cslib.Quantum.pureState_smul_of_norm_eq_one _ hnorm1]

/-- **Theorem 4 (`thm_random_possible`, `main.tex:841-852`, uniform phase variant)**: For every
dimension `d > 0` and nonzero amplitudes `α, β ∈ ℂ \ {0}`, there exist fixed target phase
functions `φ : Fin (d²) → S(ℂ^d) → S(ℂ^d) → ℝ` (independent of `ε`) such that for every
tolerance `ε > 0`, there exists a deferred-measurement unitary circuit with `d²` success outcomes,
`Π_fail = 0`, and `p_succ = 1` approximating random superpositions within total trace-norm error
`≤ ε` for all pure inputs `|u⟩⟨u|, |v⟩⟨v| ∈ D_pure(ℂ^d)`. -/
theorem exists_randomSuperposition_circuit_uniform {d : ℕ} (hd : 0 < d) {α β : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ φ : Fin (d ^ 2) → sphere (0 : EuclideanSpace ℂ (Fin d)) 1 →
        sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → ℝ,
      (∀ r u v, superposVec α β (φ r u v) u.1 v.1 ≠ 0) ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ C : MultiOutcomeCircuit (Fin d) (d ^ 2),
          C.projFail = 0 ∧
          (∀ u v : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
            C.succProb (d ^ 2) (pureStateOfSphere u).1 (pureStateOfSphere v).1 = 1) ∧
          (∀ u v : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
            (1 / C.succProb (d ^ 2) (pureStateOfSphere u).1 (pureStateOfSphere v).1) *
              ∑ r : Fin (d ^ 2),
                (C.branchOutput r (pureStateOfSphere u).1 (pureStateOfSphere v).1 -
                  ((C.branchOutput r (pureStateOfSphere u).1
                    (pureStateOfSphere v).1).trace.re : ℂ) •
                    superposState α β (φ r u v) u.1 v.1).traceNorm ≤ ε) := by
  let φ := randomSuperposPhase hd α β
  refine ⟨φ, fun r u v ↦ randomSuperposPhase_ne_zero hd hβ r u v, fun {ε} hε ↦ ?_⟩
  -- Step 1: Choose tomography precision `η_tr` and block count `K ≥ 1`.
  let cMin : ℝ := if ‖α‖ = ‖β‖ then ‖α‖ / (4 * (d : ℝ)) else |‖α‖ - ‖β‖|
  have hcMin_pos : 0 < cMin := by
    dsimp only [cMin]
    split_ifs with heq
    · have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
      positivity
    · exact abs_pos.mpr (sub_ne_zero.mpr heq)
  have hαβ_pos : 0 < ‖α‖ + ‖β‖ := add_pos (norm_pos_iff.mpr hα) (norm_pos_iff.mpr hβ)
  let L : ℝ := 2 * Real.sqrt (2 * (d : ℝ)) * (‖α‖ + ‖β‖)
  have hL_pos : 0 < L := by positivity
  let ηTr : ℝ := min (1 / (4 * (d : ℝ))) (min (cMin / (2 * L)) (cMin * ε / (8 * L)))
  have hηTr_pos : 0 < ηTr := by
    dsimp only [ηTr]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let η : ℝ := ηTr / (4 * (d : ℝ) ^ 2)
  have hη_pos : 0 < η := by positivity
  obtain ⟨K0, hK0⟩ := exists_nat_gt (2 * (d : ℝ) ^ 3 / (ε * η ^ 2))
  let K : ℕ := max K0 1
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right K0 1)
  have hK_tail : (d : ℝ) ^ 3 / (4 * (K : ℝ) * η ^ 2) ≤ ε / 8 := by
    have hK_gt : 2 * (d : ℝ) ^ 3 / (ε * η ^ 2) < (K : ℝ) :=
      hK0.trans_le (Nat.cast_le.mpr (le_max_left K0 1))
    have h1 : 2 * (d : ℝ) ^ 3 < (K : ℝ) * (ε * η ^ 2) := (div_lt_iff₀ (by positivity)).mp hK_gt
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Step 2: Build the explicit deferred-measurement `MultiOutcomeCircuit (Fin d) (d ^ 2)`.
  let N : ℕ := K * (d * d)
  let W := (Fin K × (Fin d × Fin d)) → Fin d
  let eW : (Fin N → Fin d) ≃ W :=
    Equiv.arrowCongr (tomoIndexEquiv d K).symm (Equiv.refl (Fin d))
  let e0 : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let rOf : W × W → Fin (d ^ 2) := fun ww ↦
    let x := tomoEstimate d hd K ww.1
    let y := tomoEstimate d hd K ww.2
    let rx := dominantIndex hd x
    let ry := if ‖α‖ = ‖β‖ then secondIndexRule hd x y else dominantIndex hd y
    pairEquivSq d (rx, ry)
  let vEst : W × W → EuclideanSpace ℂ (Fin d) := fun ww ↦
    let x := tomoEstimate d hd K ww.1
    let y := tomoEstimate d hd K ww.2
    let rx := dominantIndex hd x
    let ry := if ‖α‖ = ‖β‖ then secondIndexRule hd x y else dominantIndex hd y
    ((‖α‖ : ℝ) : ℂ) • vecAt hd rx x + ((‖β‖ : ℝ) : ℂ) • vecAt hd ry y
  have hvEst_ge : ∀ ww : W × W, cMin ≤ ‖vEst ww‖ := fun ww ↦
    norm_estimatedSuperpos_ge hd α β (tomoEstimate d hd K ww.1) (tomoEstimate d hd K ww.2)
  have hvEst_pos : ∀ ww : W × W, 0 < ‖vEst ww‖ := fun ww ↦ lt_of_lt_of_le hcMin_pos (hvEst_ge ww)
  let ψEst : W × W → EuclideanSpace ℂ (Fin d) := fun ww ↦ (‖vEst ww‖⁻¹ : ℝ) • vEst ww
  have hψEst_norm : ∀ ww : W × W, ‖ψEst ww‖ = 1 := fun ww ↦ by
    dsimp only [ψEst]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hvEst_pos ww)),
      inv_mul_cancel₀ (hvEst_pos ww).ne']
  let Uprep : W × W → Matrix (Fin d) (Fin d) ℂ := fun ww ↦ unitaryMappingZeroTo hd (ψEst ww)
  have hUprep : ∀ ww : W × W, Uprep ww ∈ unitaryGroup (Fin d) ℂ := fun ww ↦
    unitaryMappingZeroTo_mem_unitaryGroup hd (hψEst_norm ww)
  let V : Matrix (Fin d × (W × W)) (((Fin N → Fin d) × (Fin N → Fin d)) × Fin d) ℂ :=
    Matrix.of fun row col ↦
      Uprep row.2 row.1 col.2 *
        tomoProdUnitary d K row.2.1 (eW col.1.1) *
        tomoProdUnitary d K row.2.2 (eW col.1.2)
  have hV_left : Vᴴ * V = 1 := by
    ext ⟨⟨f₁, f₂⟩, a₁⟩ ⟨⟨g₁, g₂⟩, a₂⟩
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hfac : (∑ a : Fin d, ∑ ww : W × W,
        Vᴴ ((f₁, f₂), a₁) (a, ww) * V (a, ww) ((g₁, g₂), a₂)) =
        ∑ ww : W × W,
          ((∑ a : Fin d, (Uprep ww)ᴴ a₁ a * Uprep ww a a₂) *
            ((tomoProdUnitary d K)ᴴ (eW f₁) ww.1 * tomoProdUnitary d K ww.1 (eW g₁)) *
            ((tomoProdUnitary d K)ᴴ (eW f₂) ww.2 * tomoProdUnitary d K ww.2 (eW g₂))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ww _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [V, conjTranspose_apply, Matrix.of_apply, star_mul]
      ring
    rw [hfac]
    have hUinner : ∀ ww : W × W,
        (∑ a : Fin d, (Uprep ww)ᴴ a₁ a * Uprep ww a a₂) = if a₁ = a₂ then 1 else 0 := by
      intro ww
      have h := (Matrix.mem_unitaryGroup_iff').mp (hUprep ww)
      have hent := congrFun (congrFun h a₁) a₂
      simpa [Matrix.mul_apply, Matrix.one_apply] using hent
    simp_rw [hUinner]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceIte, one_mul, Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum]
      have hT1 : (∑ w₁ : W, (tomoProdUnitary d K)ᴴ (eW f₁) w₁ * tomoProdUnitary d K w₁ (eW g₁)) =
          if f₁ = g₁ then 1 else 0 := by
        have h := (Matrix.mem_unitaryGroup_iff').mp (tomoProdUnitary_mem_unitaryGroup d K)
        have hent := congrFun (congrFun h (eW f₁)) (eW g₁)
        have hent' :
            (∑ w₁ : W, (tomoProdUnitary d K)ᴴ (eW f₁) w₁ * tomoProdUnitary d K w₁ (eW g₁)) =
              if eW f₁ = eW g₁ then 1 else 0 := by
          simpa [Matrix.mul_apply, Matrix.one_apply] using hent
        rw [hent']
        by_cases hfg : f₁ = g₁
        · subst hfg; simp
        · have : eW f₁ ≠ eW g₁ := fun h' ↦ hfg (eW.injective h')
          simp [hfg, this]
      have hT2 : (∑ w₂ : W, (tomoProdUnitary d K)ᴴ (eW f₂) w₂ * tomoProdUnitary d K w₂ (eW g₂)) =
          if f₂ = g₂ then 1 else 0 := by
        have h := (Matrix.mem_unitaryGroup_iff').mp (tomoProdUnitary_mem_unitaryGroup d K)
        have hent := congrFun (congrFun h (eW f₂)) (eW g₂)
        have hent' :
            (∑ w₂ : W, (tomoProdUnitary d K)ᴴ (eW f₂) w₂ * tomoProdUnitary d K w₂ (eW g₂)) =
              if eW f₂ = eW g₂ then 1 else 0 := by
          simpa [Matrix.mul_apply, Matrix.one_apply] using hent
        rw [hent']
        by_cases hfg : f₂ = g₂
        · subst hfg; simp
        · have : eW f₂ ≠ eW g₂ := fun h' ↦ hfg (eW.injective h')
          simp [hfg, this]
      rw [hT1, hT2]
      by_cases h1 : f₁ = g₁ <;> by_cases h2 : f₂ = g₂ <;> simp [h1, h2]
    · simp [ha]
  have hV_right : V * Vᴴ = 1 := by
    ext ⟨a₁, ⟨w₁, w₂⟩⟩ ⟨a₂, ⟨v₁, v₂⟩⟩
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hfac : (∑ f₁ : Fin N → Fin d, ∑ f₂ : Fin N → Fin d, ∑ a : Fin d,
        V (a₁, (w₁, w₂)) ((f₁, f₂), a) * Vᴴ ((f₁, f₂), a) (a₂, (v₁, v₂))) =
        (∑ a : Fin d, Uprep (w₁, w₂) a₁ a * (Uprep (v₁, v₂))ᴴ a a₂) *
          (∑ f₁ : Fin N → Fin d,
            tomoProdUnitary d K w₁ (eW f₁) * (tomoProdUnitary d K)ᴴ (eW f₁) v₁) *
          (∑ f₂ : Fin N → Fin d,
            tomoProdUnitary d K w₂ (eW f₂) * (tomoProdUnitary d K)ᴴ (eW f₂) v₂) := by
      have hswap : (∑ f₁ : Fin N → Fin d, ∑ f₂ : Fin N → Fin d, ∑ a : Fin d,
          V (a₁, (w₁, w₂)) ((f₁, f₂), a) * Vᴴ ((f₁, f₂), a) (a₂, (v₁, v₂))) =
          ∑ a : Fin d, ∑ f₁ : Fin N → Fin d, ∑ f₂ : Fin N → Fin d,
            V (a₁, (w₁, w₂)) ((f₁, f₂), a) * Vᴴ ((f₁, f₂), a) (a₂, (v₁, v₂)) := by
        calc
          (∑ f₁ : Fin N → Fin d, ∑ f₂ : Fin N → Fin d, ∑ a : Fin d,
              V (a₁, (w₁, w₂)) ((f₁, f₂), a) * Vᴴ ((f₁, f₂), a) (a₂, (v₁, v₂)))
              = ∑ f₁ : Fin N → Fin d, ∑ a : Fin d, ∑ f₂ : Fin N → Fin d,
                  V (a₁, (w₁, w₂)) ((f₁, f₂), a) * Vᴴ ((f₁, f₂), a) (a₂, (v₁, v₂)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ a : Fin d, ∑ f₁ : Fin N → Fin d, ∑ f₂ : Fin N → Fin d,
                V (a₁, (w₁, w₂)) ((f₁, f₂), a) * Vᴴ ((f₁, f₂), a) (a₂, (v₁, v₂)) :=
            Finset.sum_comm
      rw [mul_assoc, hswap, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f₂ _ ↦ ?_
      simp only [V, conjTranspose_apply, Matrix.of_apply, star_mul]
      ring
    rw [hfac]
    have hT : ∀ w v : W,
        (∑ f : Fin N → Fin d, tomoProdUnitary d K w (eW f) * (tomoProdUnitary d K)ᴴ (eW f) v) =
          if w = v then 1 else 0 := by
      intro w v
      rw [eW.sum_comp (fun x ↦ tomoProdUnitary d K w x * (tomoProdUnitary d K)ᴴ x v)]
      have h := (Matrix.mem_unitaryGroup_iff).mp (tomoProdUnitary_mem_unitaryGroup d K)
      have hent := congrFun (congrFun h w) v
      simpa [Matrix.mul_apply, Matrix.one_apply] using hent
    rw [hT w₁ v₁, hT w₂ v₂]
    by_cases hw1 : w₁ = v₁
    · subst hw1
      by_cases hw2 : w₂ = v₂
      · subst hw2
        simp only [↓reduceIte, mul_one]
        have h := (Matrix.mem_unitaryGroup_iff).mp (hUprep (w₁, w₂))
        have hent := congrFun (congrFun h a₁) a₂
        have hent' :
            (∑ a : Fin d, Uprep (w₁, w₂) a₁ a * (Uprep (w₁, w₂))ᴴ a a₂) =
              if a₁ = a₂ then 1 else 0 := by
          simpa [Matrix.mul_apply, Matrix.one_apply] using hent
        rw [hent']
        by_cases ha : a₁ = a₂ <;> simp [ha]
      · simp [hw2]
    · simp [hw1]
  let projAnc : Fin (d ^ 2) → Matrix (W × W) (W × W) ℂ := fun r ↦
    Matrix.diagonal fun ww ↦ if rOf ww = r then (1 : ℂ) else 0
  let C : MultiOutcomeCircuit (Fin d) (d ^ 2) :=
    { copiesU := N
      copiesV := N
      Anc := Fin d
      fintypeAnc := inferInstance
      decEqAnc := inferInstance
      ancState := e0
      norm_ancState := he0
      Trash := W × W
      fintypeTrash := inferInstance
      decEqTrash := inferInstance
      unitary := V
      unitary_left := hV_left
      unitary_right := hV_right
      projAnc := projAnc
      projFail := 0
      projAnc_herm := fun r ↦ by
        rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
        congr 1; funext ww; by_cases h : rOf ww = r <;> simp [h]
      projAnc_idem := fun r ↦ by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext ww; by_cases h : rOf ww = r <;> simp [h]
      projFail_herm := Matrix.isHermitian_zero
      projFail_idem := Matrix.zero_mul 0
      projAnc_orth := fun r r' hrr' ↦ by
        rw [Matrix.diagonal_mul_diagonal]
        ext ww₁ ww₂
        simp only [Matrix.diagonal_apply, Matrix.zero_apply]
        by_cases h1 : ww₁ = ww₂
        · subst h1
          by_cases h2 : rOf ww₁ = r
          · simp [h2, hrr']
          · simp [h2]
        · simp [h1]
      projAnc_fail_orth := fun r ↦ Matrix.mul_zero _
      sum_proj := by
        rw [add_zero]
        ext ww₁ ww₂
        rw [Matrix.sum_apply, Matrix.one_apply]
        by_cases h : ww₁ = ww₂
        · subst h; simp [projAnc]
        · simp [projAnc, h] }
  -- Step 3: Exact branch output formula for `C`.
  have hbranch : ∀ (u v : sphere (0 : EuclideanSpace ℂ (Fin d)) 1) (r : Fin (d ^ 2)),
      C.branchOutput r (pureStateOfSphere u).1 (pureStateOfSphere v).1 =
        ∑ ww : W × W,
          if rOf ww = r then
            (((∏ p : Fin K × (Fin d × Fin d),
                tomoBasisProb p.2 (pureStateOfSphere u).1 (ww.1 p)) *
              (∏ p : Fin K × (Fin d × Fin d),
                tomoBasisProb p.2 (pureStateOfSphere v).1 (ww.2 p)) : ℝ) : ℂ) •
              Cslib.Quantum.pureState (ψEst ww)
          else 0 := by
    intro u v r
    let ρ := (pureStateOfSphere u).1
    let σ := (pureStateOfSphere v).1
    have hρD : Cslib.Quantum.IsDensityMatrix ρ :=
      isDensityMatrix_of_mem_pureStates (pureStateOfSphere u).2
    have hσD : Cslib.Quantum.IsDensityMatrix σ :=
      isDensityMatrix_of_mem_pureStates (pureStateOfSphere v).2
    let ρPow : Matrix W W ℂ := fun a b ↦ ∏ p, ρ (a p) (b p)
    let σPow : Matrix W W ℂ := fun a b ↦ ∏ p, σ (a p) (b p)
    have hreidx_ρ : ∀ f₁ f₂ : Fin N → Fin d, kronPow N ρ f₁ f₂ = ρPow (eW f₁) (eW f₂) := by
      intro f₁ f₂
      rw [kronPow_apply]
      dsimp only [ρPow, eW]
      rw [← (tomoIndexEquiv d K).prod_comp]
      rfl
    have hreidx_σ : ∀ f₁ f₂ : Fin N → Fin d, kronPow N σ f₁ f₂ = σPow (eW f₁) (eW f₂) := by
      intro f₁ f₂
      rw [kronPow_apply]
      dsimp only [σPow, eW]
      rw [← (tomoIndexEquiv d K).prod_comp]
      rfl
    have hdiag_real_ρ : ∀ w : W,
        (tomoProdUnitary d K * ρPow * (tomoProdUnitary d K)ᴴ) w w =
          ((∏ p : Fin K × (Fin d × Fin d), tomoBasisProb p.2 ρ (w p) : ℝ) : ℂ) := by
      intro w
      have hpsd : (tomoProdUnitary d K * ρPow * (tomoProdUnitary d K)ᴴ).PosSemidef := by
        have hρP : ρPow.PosSemidef := by
          have heq : ρPow = Matrix.reindex eW eW (kronPow N ρ) := by
            ext a b
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hreidx_ρ,
              Equiv.apply_symm_apply]
          rw [heq]
          exact (posSemidef_kronPow N hρD.posSemidef).submatrix _
        exact hρP.mul_mul_conjTranspose_same _
      have him := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := w))).2
      have hre := tomoProd_prob_eq_prod hρD w
      refine Complex.ext ?_ ?_
      · rw [Complex.ofReal_re]; exact hre
      · rw [Complex.ofReal_im]; exact him.symm
    have hdiag_real_σ : ∀ w : W,
        (tomoProdUnitary d K * σPow * (tomoProdUnitary d K)ᴴ) w w =
          ((∏ p : Fin K × (Fin d × Fin d), tomoBasisProb p.2 σ (w p) : ℝ) : ℂ) := by
      intro w
      have hpsd : (tomoProdUnitary d K * σPow * (tomoProdUnitary d K)ᴴ).PosSemidef := by
        have hσP : σPow.PosSemidef := by
          have heq : σPow = Matrix.reindex eW eW (kronPow N σ) := by
            ext a b
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hreidx_σ,
              Equiv.apply_symm_apply]
          rw [heq]
          exact (posSemidef_kronPow N hσD.posSemidef).submatrix _
        exact hσP.mul_mul_conjTranspose_same _
      have him := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := w))).2
      have hre := tomoProd_prob_eq_prod hσD w
      refine Complex.ext ?_ ?_
      · rw [Complex.ofReal_re]; exact hre
      · rw [Complex.ofReal_im]; exact him.symm
    ext i j
    rw [MultiOutcomeCircuit.branchOutput_eq, postselectionRawOutput_eq,
      Cslib.Quantum.partialTraceRight_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun ww _ ↦ ?_
    let P := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ projAnc r
    have hP_entry : ∀ a₁ a₂ : Fin d, ∀ ww₁ ww₂ : W × W,
        P (a₁, ww₁) (a₂, ww₂) =
          if a₁ = a₂ ∧ ww₁ = ww₂ ∧ rOf ww₁ = r then (1 : ℂ) else 0 := by
      intro a₁ a₂ ww₁ ww₂
      simp only [P, Matrix.kroneckerMap_apply, Matrix.one_apply, projAnc, Matrix.diagonal_apply]
      by_cases h1 : a₁ = a₂ <;> by_cases h2 : ww₁ = ww₂ <;> by_cases h3 : rOf ww₁ = r <;>
        simp [h1, h2, h3]
    -- Collapse the two outer multiplications by diagonal `P`.
    have hP_collapse : ∀ M : Matrix (Fin d × (W × W)) (Fin d × (W × W)) ℂ,
        (P * M * P) (i, ww) (j, ww) = if rOf ww = r then M (i, ww) (j, ww) else 0 := by
      intro M
      rw [Matrix.mul_apply, Finset.sum_eq_single (j, ww)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (i, ww)]
        · rw [hP_entry i i ww ww, hP_entry j j ww ww]
          by_cases hr : rOf ww = r <;> simp [hr]
        · intro x _ hx
          rw [hP_entry]
          have hfalse : ¬ (i = x.1 ∧ ww = x.2 ∧ rOf ww = r) := by
            rintro ⟨h1, h2, _⟩; exact hx (Prod.ext h1.symm h2.symm)
          simp [hfalse]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        rw [hP_entry]
        have hfalse : ¬ (x.1 = j ∧ x.2 = ww ∧ rOf x.2 = r) := by
          rintro ⟨h1, h2, _⟩; exact hx (Prod.ext h1 h2)
        simp [hfalse]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hP_collapse]
    by_cases hr : rOf ww = r
    · simp only [hr, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
      -- Factor `(V * ((kronPow N ρ ⊗ₖ kronPow N σ) ⊗ₖ pureState e0) * Vᴴ) (i, ww) (j, ww)`.
      let M0 : Matrix (((Fin N → Fin d) × (Fin N → Fin d)) × Fin d)
          (((Fin N → Fin d) × (Fin N → Fin d)) × Fin d) ℂ :=
        (kronPow N ρ ⊗ₖ kronPow N σ) ⊗ₖ Cslib.Quantum.pureState e0
      have hfactor : (V * M0 * Vᴴ) (i, ww) (j, ww) =
          (Uprep ww * Cslib.Quantum.pureState e0 * (Uprep ww)ᴴ) i j *
            (tomoProdUnitary d K * ρPow * (tomoProdUnitary d K)ᴴ) ww.1 ww.1 *
            (tomoProdUnitary d K * σPow * (tomoProdUnitary d K)ᴴ) ww.2 ww.2 := by
        -- Expand both sides as triple sums over `(a, a') × (w₁, w₁') × (w₂, w₂')`.
        have hLHS : (V * M0 * Vᴴ) (i, ww) (j, ww) =
            ∑ c₁ : ((Fin N → Fin d) × (Fin N → Fin d)) × Fin d,
              ∑ c₂ : ((Fin N → Fin d) × (Fin N → Fin d)) × Fin d,
                V (i, ww) c₁ * M0 c₁ c₂ * Vᴴ c₂ (j, ww) := by
          rw [Matrix.mul_apply]
          simp_rw [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hLHS]
        have hU_exp : (Uprep ww * Cslib.Quantum.pureState e0 * (Uprep ww)ᴴ) i j =
            ∑ a₁ : Fin d, ∑ a₂ : Fin d,
              Uprep ww i a₁ * Cslib.Quantum.pureState e0 a₁ a₂ * (Uprep ww)ᴴ a₂ j := by
          rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        have hρ_exp : (tomoProdUnitary d K * ρPow * (tomoProdUnitary d K)ᴴ) ww.1 ww.1 =
            ∑ f₁ : Fin N → Fin d, ∑ g₁ : Fin N → Fin d,
              tomoProdUnitary d K ww.1 (eW f₁) * ρPow (eW f₁) (eW g₁) *
                (tomoProdUnitary d K)ᴴ (eW g₁) ww.1 := by
          rw [Matrix.mul_apply]
          simp_rw [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm, ← eW.sum_comp]
          refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
          rw [← eW.sum_comp]
        have hσ_exp : (tomoProdUnitary d K * σPow * (tomoProdUnitary d K)ᴴ) ww.2 ww.2 =
            ∑ f₂ : Fin N → Fin d, ∑ g₂ : Fin N → Fin d,
              tomoProdUnitary d K ww.2 (eW f₂) * σPow (eW f₂) (eW g₂) *
                (tomoProdUnitary d K)ᴴ (eW g₂) ww.2 := by
          rw [Matrix.mul_apply]
          simp_rw [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm, ← eW.sum_comp]
          refine Finset.sum_congr rfl fun f₂ _ ↦ ?_
          rw [← eW.sum_comp]
        let A : Fin d → Fin d → ℂ := fun a₁ a₂ ↦
          Uprep ww i a₁ * Cslib.Quantum.pureState e0 a₁ a₂ * (Uprep ww)ᴴ a₂ j
        let B : (Fin N → Fin d) → (Fin N → Fin d) → ℂ := fun f₁ g₁ ↦
          tomoProdUnitary d K ww.1 (eW f₁) * ρPow (eW f₁) (eW g₁) *
            (tomoProdUnitary d K)ᴴ (eW g₁) ww.1
        let C' : (Fin N → Fin d) → (Fin N → Fin d) → ℂ := fun f₂ g₂ ↦
          tomoProdUnitary d K ww.2 (eW f₂) * σPow (eW f₂) (eW g₂) *
            (tomoProdUnitary d K)ᴴ (eW g₂) ww.2
        have hterm : ∀ c₁ c₂ : ((Fin N → Fin d) × (Fin N → Fin d)) × Fin d,
            V (i, ww) c₁ * M0 c₁ c₂ * Vᴴ c₂ (j, ww) =
              A c₁.2 c₂.2 * (B c₁.1.1 c₂.1.1 * C' c₁.1.2 c₂.1.2) := by
          intro ⟨⟨f₁, f₂⟩, a₁⟩ ⟨⟨g₁, g₂⟩, a₂⟩
          simp only [A, B, C', V, M0, Matrix.of_apply, conjTranspose_apply,
            Matrix.kroneckerMap_apply, hreidx_ρ, hreidx_σ, star_mul]
          ring
        simp_rw [hterm]
        have h1 :
            (∑ c₁ : ((Fin N → Fin d) × (Fin N → Fin d)) × Fin d,
              ∑ c₂ : ((Fin N → Fin d) × (Fin N → Fin d)) × Fin d,
                A c₁.2 c₂.2 * (B c₁.1.1 c₂.1.1 * C' c₁.1.2 c₂.1.2)) =
            ∑ p₁ : (Fin N → Fin d) × (Fin N → Fin d), ∑ a₁ : Fin d,
              ∑ p₂ : (Fin N → Fin d) × (Fin N → Fin d), ∑ a₂ : Fin d,
                A a₁ a₂ * (B p₁.1 p₂.1 * C' p₁.2 p₂.2) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
          exact Fintype.sum_prod_type _
        have hstepA :
            (∑ p₁ : (Fin N → Fin d) × (Fin N → Fin d), ∑ a₁ : Fin d,
              ∑ p₂ : (Fin N → Fin d) × (Fin N → Fin d), ∑ a₂ : Fin d,
                A a₁ a₂ * (B p₁.1 p₂.1 * C' p₁.2 p₂.2)) =
            (∑ a₁ : Fin d, ∑ a₂ : Fin d, A a₁ a₂) *
              (∑ p₁ : (Fin N → Fin d) × (Fin N → Fin d),
                ∑ p₂ : (Fin N → Fin d) × (Fin N → Fin d), B p₁.1 p₂.1 * C' p₁.2 p₂.2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
          simp_rw [← Finset.sum_mul]
        have hstepBC :
            (∑ p₁ : (Fin N → Fin d) × (Fin N → Fin d),
              ∑ p₂ : (Fin N → Fin d) × (Fin N → Fin d), B p₁.1 p₂.1 * C' p₁.2 p₂.2) =
            (∑ f₁ : Fin N → Fin d, ∑ g₁ : Fin N → Fin d, B f₁ g₁) *
              (∑ f₂ : Fin N → Fin d, ∑ g₂ : Fin N → Fin d, C' f₂ g₂) := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
          simp_rw [← Finset.mul_sum]
        rw [h1, hstepA, hstepBC, ← mul_assoc, ← hU_exp, ← hρ_exp, ← hσ_exp]
      change (V * M0 * Vᴴ) (i, ww) (j, ww) = _
      rw [hfactor, unitaryMappingZeroTo_conj_pureState_zero hd (hψEst_norm ww),
        hdiag_real_ρ ww.1, hdiag_real_σ ww.2]
      push_cast
      ring
    · simp [hr]
  -- Step 4: Verify `succProb = 1` and the trace-norm error bound `≤ ε`.
  have hsucc : ∀ u v : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
      C.succProb (d ^ 2) (pureStateOfSphere u).1 (pureStateOfSphere v).1 = 1 := by
    intro u v
    let ρ := (pureStateOfSphere u).1
    let σ := (pureStateOfSphere v).1
    have hρD : Cslib.Quantum.IsDensityMatrix ρ :=
      isDensityMatrix_of_mem_pureStates (pureStateOfSphere u).2
    have hσD : Cslib.Quantum.IsDensityMatrix σ :=
      isDensityMatrix_of_mem_pureStates (pureStateOfSphere v).2
    rw [MultiOutcomeCircuit.succProb_eq]
    have htr_branch : ∀ r : Fin (d ^ 2),
        (C.branchOutput r ρ σ).trace.re =
          ∑ ww : W × W,
            if rOf ww = r then
              (∏ p : Fin K × (Fin d × Fin d), tomoBasisProb p.2 ρ (ww.1 p)) *
              (∏ p : Fin K × (Fin d × Fin d), tomoBasisProb p.2 σ (ww.2 p))
            else 0 := by
      intro r
      rw [hbranch u v r, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun ww _ ↦ ?_
      split_ifs
      · rw [Matrix.trace_smul, Cslib.Quantum.trace_pureState, hψEst_norm ww]
        simp only [smul_eq_mul, one_pow, Complex.ofReal_one, mul_one, Complex.ofReal_re]
        rfl
      · simp
    have hmin_eq : min (d ^ 2) (d ^ 2) = d ^ 2 := min_self _
    have hsum_eq : (∑ r : Fin (min (d ^ 2) (d ^ 2)),
        (C.branchOutput (Fin.castLE (min_le_left (d ^ 2) (d ^ 2)) r) ρ σ).trace.re) =
        ∑ r : Fin (d ^ 2), (C.branchOutput r ρ σ).trace.re := by
      refine Finset.sum_bij (fun r _ ↦ Fin.castLE (min_le_left (d ^ 2) (d ^ 2)) r)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ _ a₂ _ h ↦ Fin.ext (congrArg (fun x : Fin (d ^ 2) ↦ x.1) h))
        (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
    rw [hsum_eq]
    simp_rw [htr_branch]
    rw [Finset.sum_comm]
    have hcollapse : (∑ ww : W × W, ∑ r : Fin (d ^ 2),
        if rOf ww = r then
          (∏ p : Fin K × (Fin d × Fin d), tomoBasisProb p.2 ρ (ww.1 p)) *
          (∏ p : Fin K × (Fin d × Fin d), tomoBasisProb p.2 σ (ww.2 p))
        else 0) =
        ∑ ww : W × W,
          (∏ p : Fin K × (Fin d × Fin d), tomoBasisProb p.2 ρ (ww.1 p)) *
          (∏ p : Fin K × (Fin d × Fin d), tomoBasisProb p.2 σ (ww.2 p)) :=
      Finset.sum_congr rfl fun ww _ ↦ by simp
    rw [hcollapse, Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    have hsum_ρ : (∑ w₁ : W, ∏ p : Fin K × (Fin d × Fin d), tomoBasisProb p.2 ρ (w₁ p)) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun p _ ↦ tomoBasisProb_sum_one p.2 hρD
    have hsum_σ : (∑ w₂ : W, ∏ p : Fin K × (Fin d × Fin d), tomoBasisProb p.2 σ (w₂ p)) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun p _ ↦ tomoBasisProb_sum_one p.2 hσD
    rw [hsum_ρ, hsum_σ, mul_one]
  refine ⟨C, rfl, hsucc, fun u v ↦ ?_⟩
  rw [hsucc u v, div_one, one_mul]
  let ρ := pureStateOfSphere u
  let σ := pureStateOfSphere v
  have hρD : Cslib.Quantum.IsDensityMatrix ρ.1 := isDensityMatrix_of_mem_pureStates ρ.2
  have hσD : Cslib.Quantum.IsDensityMatrix σ.1 := isDensityMatrix_of_mem_pureStates σ.2
  let Pρ : W → ℝ := fun w ↦ ∏ p : Fin K × (Fin d × Fin d), tomoBasisProb p.2 ρ.1 (w p)
  let Pσ : W → ℝ := fun w ↦ ∏ p : Fin K × (Fin d × Fin d), tomoBasisProb p.2 σ.1 (w p)
  have hPρ_nn : ∀ w, 0 ≤ Pρ w := fun w ↦
    Finset.prod_nonneg fun p _ ↦ tomoBasisProb_nonneg p.2 hρD (w p)
  have hPσ_nn : ∀ w, 0 ≤ Pσ w := fun w ↦
    Finset.prod_nonneg fun p _ ↦ tomoBasisProb_nonneg p.2 hσD (w p)
  have hPρ_sum : ∑ w : W, Pρ w = 1 := by
    dsimp only [Pρ]; rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun p _ ↦ tomoBasisProb_sum_one p.2 hρD
  have hPσ_sum : ∑ w : W, Pσ w = 1 := by
    dsimp only [Pσ]; rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun p _ ↦ tomoBasisProb_sum_one p.2 hσD
  -- Triangle inequality over `(r, ww)` (`main.tex:953-969`).
  have htri_all : (∑ r : Fin (d ^ 2),
      (C.branchOutput r ρ.1 σ.1 -
        ((C.branchOutput r ρ.1 σ.1).trace.re : ℂ) •
          superposState α β (φ r u v) u.1 v.1).traceNorm) ≤
      ∑ ww : W × W,
        (Pρ ww.1 * Pσ ww.2) *
          (Cslib.Quantum.pureState (ψEst ww) -
            superposState α β (φ (rOf ww) u v) u.1 v.1).traceNorm := by
    have hstep1 : ∀ r : Fin (d ^ 2),
        (C.branchOutput r ρ.1 σ.1 -
          ((C.branchOutput r ρ.1 σ.1).trace.re : ℂ) •
            superposState α β (φ r u v) u.1 v.1).traceNorm ≤
        ∑ ww : W × W,
          if rOf ww = r then
            (Pρ ww.1 * Pσ ww.2) *
              (Cslib.Quantum.pureState (ψEst ww) -
                superposState α β (φ r u v) u.1 v.1).traceNorm
          else 0 := by
      intro r
      have htr_r : (C.branchOutput r ρ.1 σ.1).trace.re =
          ∑ ww : W × W, if rOf ww = r then Pρ ww.1 * Pσ ww.2 else 0 := by
        rw [hbranch u v r, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun ww _ ↦ ?_
        split_ifs
        · rw [Matrix.trace_smul, Cslib.Quantum.trace_pureState, hψEst_norm ww]
          simp only [smul_eq_mul, one_pow, Complex.ofReal_one, mul_one, Complex.ofReal_re, Pρ, Pσ]
          rfl
        · simp
      have hdiff_eq : C.branchOutput r ρ.1 σ.1 -
            ((C.branchOutput r ρ.1 σ.1).trace.re : ℂ) •
              superposState α β (φ r u v) u.1 v.1 =
          ∑ ww : W × W,
            if rOf ww = r then
              ((Pρ ww.1 * Pσ ww.2 : ℝ) : ℂ) •
                (Cslib.Quantum.pureState (ψEst ww) - superposState α β (φ r u v) u.1 v.1)
            else 0 := by
        rw [htr_r, hbranch u v r, Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ww _ ↦ ?_
        split_ifs
        · simp only [Pρ, Pσ, smul_sub]
          rfl
        · simp
      rw [hdiff_eq]
      refine (traceNorm_finset_sum_le _ _).trans (Finset.sum_le_sum fun ww _ ↦ ?_)
      split_ifs
      · rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hPρ_nn ww.1) (hPσ_nn ww.2))]
      · rw [Matrix.traceNorm_zero]
    calc
      (∑ r : Fin (d ^ 2),
          (C.branchOutput r ρ.1 σ.1 -
            ((C.branchOutput r ρ.1 σ.1).trace.re : ℂ) •
              superposState α β (φ r u v) u.1 v.1).traceNorm)
          ≤ ∑ r : Fin (d ^ 2), ∑ ww : W × W,
              if rOf ww = r then
                (Pρ ww.1 * Pσ ww.2) *
                  (Cslib.Quantum.pureState (ψEst ww) -
                    superposState α β (φ r u v) u.1 v.1).traceNorm
              else 0 := Finset.sum_le_sum fun r _ ↦ hstep1 r
      _ = ∑ ww : W × W, ∑ r : Fin (d ^ 2),
            if rOf ww = r then
              (Pρ ww.1 * Pσ ww.2) *
                (Cslib.Quantum.pureState (ψEst ww) -
                  superposState α β (φ r u v) u.1 v.1).traceNorm
            else 0 := Finset.sum_comm
      _ = ∑ ww : W × W,
            (Pρ ww.1 * Pσ ww.2) *
              (Cslib.Quantum.pureState (ψEst ww) -
                superposState α β (φ (rOf ww) u v) u.1 v.1).traceNorm :=
        Finset.sum_congr rfl fun ww _ ↦ by simp
  -- Bound each term `(Pρ ww.1 * Pσ ww.2) * ‖pureState (ψEst ww) - S_{rOf ww}‖_tr`:
  -- `≤ ε/2` on good pairs, `≤ 2` on bad pairs.
  have hgood_bound : ∀ ww : W × W,
      ((tomoEstimate d hd K ww.1).1 - ρ.1).traceNorm ≤ ηTr →
      ((tomoEstimate d hd K ww.2).1 - σ.1).traceNorm ≤ ηTr →
      (Cslib.Quantum.pureState (ψEst ww) -
        superposState α β (φ (rOf ww) u v) u.1 v.1).traceNorm ≤ ε / 2 := by
    intro ww hgx hgy
    let x := tomoEstimate d hd K ww.1
    let y := tomoEstimate d hd K ww.2
    let rx := dominantIndex hd x
    let ry := if ‖α‖ = ‖β‖ then secondIndexRule hd x y else dominantIndex hd y
    have hpair : (pairEquivSq d).symm (rOf ww) = (rx, ry) := by
      dsimp only [rOf, x, y, rx, ry]
      exact (pairEquivSq d).symm_apply_apply _
    have hdiag_x : (1 : ℝ) / (2 * (d : ℝ)) ≤ (x.1 rx rx).re := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      exact (one_div_le_one_div_of_le hd_pos (by linarith)).trans (dominantIndex_spec hd x)
    have hdiag_y : (1 : ℝ) / (2 * (d : ℝ)) ≤ (y.1 ry ry).re := by
      dsimp only [ry]
      split_ifs
      · exact diag_ge_of_secondIndexRule hd x y
      · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        exact (one_div_le_one_div_of_le hd_pos (by linarith)).trans (dominantIndex_spec hd y)
    have hη_lt_sqrt : ηTr < 1 / Real.sqrt (2 * (d : ℝ)) := by
      have hle : ηTr ≤ 1 / (4 * (d : ℝ)) := min_le_left _ _
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hsq : Real.sqrt (2 * (d : ℝ)) < 4 * (d : ℝ) := by
        have h : Real.sqrt (2 * (d : ℝ)) ^ 2 < (4 * (d : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; nlinarith
        exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp h
      exact hle.trans_lt (one_div_lt_one_div_of_lt (by positivity) hsq)
    have hvx_err : ‖vecAt hd rx x - vecAt hd rx ρ‖ ≤ 2 * Real.sqrt (2 * (d : ℝ)) * ηTr :=
      (norm_vecAt_sub_le_of_diag_ge hd rx x ρ hdiag_x (hgx.trans_lt hη_lt_sqrt)).trans
        (mul_le_mul_of_nonneg_left hgx (by positivity))
    have hvy_err : ‖vecAt hd ry y - vecAt hd ry σ‖ ≤ 2 * Real.sqrt (2 * (d : ℝ)) * ηTr :=
      (norm_vecAt_sub_le_of_diag_ge hd ry y σ hdiag_y (hgy.trans_lt hη_lt_sqrt)).trans
        (mul_le_mul_of_nonneg_left hgy (by positivity))
    let a : EuclideanSpace ℂ (Fin d) := vEst ww
    let b : EuclideanSpace ℂ (Fin d) :=
      ((‖α‖ : ℝ) : ℂ) • vecAt hd rx ρ + ((‖β‖ : ℝ) : ℂ) • vecAt hd ry σ
    have hab_err : ‖a - b‖ ≤ L * ηTr := by
      have hsplit : a - b =
          ((‖α‖ : ℝ) : ℂ) • (vecAt hd rx x - vecAt hd rx ρ) +
            ((‖β‖ : ℝ) : ℂ) • (vecAt hd ry y - vecAt hd ry σ) := by
        dsimp only [a, b, vEst, x, y, rx, ry]
        rw [smul_sub, smul_sub]
        abel
      rw [hsplit]
      calc
        ‖((‖α‖ : ℝ) : ℂ) • (vecAt hd rx x - vecAt hd rx ρ) +
            ((‖β‖ : ℝ) : ℂ) • (vecAt hd ry y - vecAt hd ry σ)‖
            ≤ ‖((‖α‖ : ℝ) : ℂ) • (vecAt hd rx x - vecAt hd rx ρ)‖ +
              ‖((‖β‖ : ℝ) : ℂ) • (vecAt hd ry y - vecAt hd ry σ)‖ := norm_add_le _ _
        _ = ‖α‖ * ‖vecAt hd rx x - vecAt hd rx ρ‖ + ‖β‖ * ‖vecAt hd ry y - vecAt hd ry σ‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (norm_nonneg α), abs_of_nonneg (norm_nonneg β)]
        _ ≤ ‖α‖ * (2 * Real.sqrt (2 * (d : ℝ)) * ηTr) +
              ‖β‖ * (2 * Real.sqrt (2 * (d : ℝ)) * ηTr) :=
          add_le_add (mul_le_mul_of_nonneg_left hvx_err (norm_nonneg α))
            (mul_le_mul_of_nonneg_left hvy_err (norm_nonneg β))
        _ = L * ηTr := by dsimp only [L]; ring
    have hLη_half : L * ηTr ≤ cMin / 2 := by
      have hle : ηTr ≤ cMin / (2 * L) := (min_le_right _ _).trans (min_le_left _ _)
      have := mul_le_mul_of_nonneg_left hle hL_pos.le
      have hring : L * (cMin / (2 * L)) = cMin / 2 := by field_simp [hL_pos.ne']
      linarith
    have hLη_eps : L * ηTr ≤ cMin * ε / 8 := by
      have hle : ηTr ≤ cMin * ε / (8 * L) := (min_le_right _ _).trans (min_le_right _ _)
      have := mul_le_mul_of_nonneg_left hle hL_pos.le
      have hring : L * (cMin * ε / (8 * L)) = cMin * ε / 8 := by field_simp [hL_pos.ne']
      linarith
    have ha_ge : cMin ≤ ‖a‖ := hvEst_ge ww
    have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (hvEst_pos ww).ne'
    have hb_pos : 0 < ‖b‖ := by linarith [norm_sub_norm_le a b]
    have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp hb_pos.ne'
    have hS_eq : superposState α β (φ (rOf ww) u v) u.1 v.1 =
        Cslib.Quantum.normalizeDensity (Cslib.Quantum.pureState b) := by
      have hne' : ((‖α‖ : ℝ) : ℂ) • vecAt hd ((pairEquivSq d).symm (rOf ww)).1 ρ +
          ((‖β‖ : ℝ) : ℂ) • vecAt hd ((pairEquivSq d).symm (rOf ww)).2 σ ≠ 0 := by
        rw [hpair]
        exact hb_ne
      simpa [hpair, φ, b] using
        superposState_randomSuperposPhase_of_ne_zero hd α β (rOf ww) u v hne'
    have hψ_eq : Cslib.Quantum.pureState (ψEst ww) =
        Cslib.Quantum.normalizeDensity (Cslib.Quantum.pureState a) := by
      rw [Cslib.Quantum.normalizeDensity_apply, Cslib.Quantum.trace_pureState, Complex.ofReal_re]
      ext i j
      simp only [Matrix.smul_apply, Complex.real_smul, Cslib.Quantum.pureState_apply, ψEst, a,
        WithLp.ofLp_smul, Pi.smul_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
      push_cast
      ring
    rw [hψ_eq, hS_eq]
    have h4_le : 4 / ‖a‖ ≤ 4 / cMin :=
      div_le_div_of_nonneg_left (by norm_num) hcMin_pos ha_ge
    calc
      (Cslib.Quantum.normalizeDensity (Cslib.Quantum.pureState a) -
        Cslib.Quantum.normalizeDensity (Cslib.Quantum.pureState b)).traceNorm
          ≤ (4 / ‖a‖) * ‖a - b‖ := traceNorm_normalizeDensity_pureState_sub_le ha_ne hb_ne
      _ ≤ (4 / cMin) * (cMin * ε / 8) :=
        mul_le_mul h4_le (hab_err.trans hLη_eps) (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hcMin_pos.ne']; ring
  have htr_le_two : ∀ ww : W × W,
      (Cslib.Quantum.pureState (ψEst ww) -
        superposState α β (φ (rOf ww) u v) u.1 v.1).traceNorm ≤ 2 := by
    intro ww
    have hdm1 : Cslib.Quantum.IsDensityMatrix (Cslib.Quantum.pureState (ψEst ww)) :=
      Cslib.Quantum.isDensityMatrix_pureState (hψEst_norm ww)
    have hdm2 : Cslib.Quantum.IsDensityMatrix (superposState α β (φ (rOf ww) u v) u.1 v.1) := by
      rw [superposState_eq_normalizeDensity]
      exact Cslib.Quantum.isDensityMatrix_normalizeDensity
        (Cslib.Quantum.posSemidef_pureState _)
        (by
          rw [Cslib.Quantum.trace_pureState, Complex.ofReal_re]
          exact sq_pos_of_pos (norm_pos_iff.mpr (randomSuperposPhase_ne_zero hd hβ _ u v)))
    rw [sub_eq_add_neg]
    calc
      (Cslib.Quantum.pureState (ψEst ww) + -(superposState α β (φ (rOf ww) u v) u.1 v.1)).traceNorm
          ≤ (Cslib.Quantum.pureState (ψEst ww)).traceNorm +
              (-(superposState α β (φ (rOf ww) u v) u.1 v.1)).traceNorm :=
        Matrix.traceNorm_add_le _ _
      _ = 1 + 1 := by
        rw [Matrix.traceNorm_neg, traceNorm_of_isDensityMatrix hdm1,
          traceNorm_of_isDensityMatrix hdm2]
      _ = 2 := by norm_num
  -- Apply Chebyshev tail bounds on `w₁` and `w₂` (`tomoProd_chebyshev_bound`).
  have hη_eq : 4 * (d : ℝ) ^ 2 * η = ηTr := by
    dsimp only [η]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp [hd_ne]
  have hbad_ρ :
      (∑ w₁ : W, if ((tomoEstimate d hd K w₁).1 - ρ.1).traceNorm ≤ ηTr then 0 else Pρ w₁) ≤
        ε / 8 := by
    have hch := tomoProd_chebyshev_bound hd hK_pos hη_pos ρ
    rw [hη_eq] at hch
    have htot :
        (∑ w₁ : W, if ((tomoEstimate d hd K w₁).1 - ρ.1).traceNorm ≤ ηTr then Pρ w₁ else 0) +
        (∑ w₁ : W, if ((tomoEstimate d hd K w₁).1 - ρ.1).traceNorm ≤ ηTr then 0 else Pρ w₁) =
          1 := by
      rw [← Finset.sum_add_distrib]
      have : (∑ w₁ : W,
          ((if ((tomoEstimate d hd K w₁).1 - ρ.1).traceNorm ≤ ηTr then Pρ w₁ else 0) +
          (if ((tomoEstimate d hd K w₁).1 - ρ.1).traceNorm ≤ ηTr then 0 else Pρ w₁))) =
          ∑ w₁ : W, Pρ w₁ := Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
      rw [this, hPρ_sum]
    linarith
  have hbad_σ :
      (∑ w₂ : W, if ((tomoEstimate d hd K w₂).1 - σ.1).traceNorm ≤ ηTr then 0 else Pσ w₂) ≤
        ε / 8 := by
    have hch := tomoProd_chebyshev_bound hd hK_pos hη_pos σ
    rw [hη_eq] at hch
    have htot :
        (∑ w₂ : W, if ((tomoEstimate d hd K w₂).1 - σ.1).traceNorm ≤ ηTr then Pσ w₂ else 0) +
        (∑ w₂ : W, if ((tomoEstimate d hd K w₂).1 - σ.1).traceNorm ≤ ηTr then 0 else Pσ w₂) =
          1 := by
      rw [← Finset.sum_add_distrib]
      have : (∑ w₂ : W,
          ((if ((tomoEstimate d hd K w₂).1 - σ.1).traceNorm ≤ ηTr then Pσ w₂ else 0) +
          (if ((tomoEstimate d hd K w₂).1 - σ.1).traceNorm ≤ ηTr then 0 else Pσ w₂))) =
          ∑ w₂ : W, Pσ w₂ := Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
      rw [this, hPσ_sum]
    linarith
  have hpt : ∀ ww : W × W,
      (Pρ ww.1 * Pσ ww.2) *
        (Cslib.Quantum.pureState (ψEst ww) - superposState α β (φ (rOf ww) u v) u.1 v.1).traceNorm ≤
      (ε / 2) * (Pρ ww.1 * Pσ ww.2) +
        2 * (if ((tomoEstimate d hd K ww.1).1 - ρ.1).traceNorm ≤ ηTr then 0 else Pρ ww.1) *
          Pσ ww.2 +
        2 * Pρ ww.1 *
          (if ((tomoEstimate d hd K ww.2).1 - σ.1).traceNorm ≤ ηTr then 0 else Pσ ww.2) := by
    intro ww
    have hnn := mul_nonneg (hPρ_nn ww.1) (hPσ_nn ww.2)
    by_cases h1 : ((tomoEstimate d hd K ww.1).1 - ρ.1).traceNorm ≤ ηTr
    · by_cases h2 : ((tomoEstimate d hd K ww.2).1 - σ.1).traceNorm ≤ ηTr
      · simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul, add_zero]
        have := mul_le_mul_of_nonneg_left (hgood_bound ww h1 h2) hnn
        linarith
      · simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul, add_zero]
        have := mul_le_mul_of_nonneg_left (htr_le_two ww) hnn
        have hεp : 0 ≤ (ε / 2) * (Pρ ww.1 * Pσ ww.2) := by positivity
        linarith
    · simp only [h1, ↓reduceIte]
      have := mul_le_mul_of_nonneg_left (htr_le_two ww) hnn
      have hεp : 0 ≤ (ε / 2) * (Pρ ww.1 * Pσ ww.2) := by positivity
      have h2nn : 0 ≤ 2 * Pρ ww.1 *
          (if ((tomoEstimate d hd K ww.2).1 - σ.1).traceNorm ≤ ηTr then 0 else Pσ ww.2) := by
        split_ifs
        · simp
        · exact mul_nonneg (mul_nonneg (by norm_num) (hPρ_nn ww.1)) (hPσ_nn ww.2)
      linarith
  calc
    (∑ r : Fin (d ^ 2),
        (C.branchOutput r ρ.1 σ.1 -
          ((C.branchOutput r ρ.1 σ.1).trace.re : ℂ) •
            superposState α β (φ r u v) u.1 v.1).traceNorm)
        ≤ ∑ ww : W × W,
            (Pρ ww.1 * Pσ ww.2) *
              (Cslib.Quantum.pureState (ψEst ww) -
                superposState α β (φ (rOf ww) u v) u.1 v.1).traceNorm := htri_all
    _ ≤ ∑ ww : W × W,
          ((ε / 2) * (Pρ ww.1 * Pσ ww.2) +
            2 * (if ((tomoEstimate d hd K ww.1).1 - ρ.1).traceNorm ≤ ηTr then 0 else Pρ ww.1) *
              Pσ ww.2 +
            2 * Pρ ww.1 *
              (if ((tomoEstimate d hd K ww.2).1 - σ.1).traceNorm ≤ ηTr then 0 else Pσ ww.2)) :=
      Finset.sum_le_sum fun ww _ ↦ hpt ww
    _ = (ε / 2) * ((∑ w₁ : W, Pρ w₁) * (∑ w₂ : W, Pσ w₂)) +
          2 * (∑ w₁ : W, if ((tomoEstimate d hd K w₁).1 - ρ.1).traceNorm ≤ ηTr then 0 else Pρ w₁) *
            (∑ w₂ : W, Pσ w₂) +
          2 * (∑ w₁ : W, Pρ w₁) *
            (∑ w₂ : W,
              if ((tomoEstimate d hd K w₂).1 - σ.1).traceNorm ≤ ηTr then 0 else Pσ w₂) := by
      simp only [Finset.sum_add_distrib, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (ε / 2) * (1 * 1) + 2 * (ε / 8) * 1 + 2 * 1 * (ε / 8) := by
      rw [hPρ_sum, hPσ_sum]
      linarith
    _ = ε := by ring

/-- **Theorem 4 (`thm_random_possible`, `main.tex:841-852`)**: For every dimension `d > 0`,
nonzero amplitudes `α, β ∈ ℂ \ {0}`, and tolerance `ε > 0`, there exists a deferred-measurement
unitary circuit with `d²` success outcomes, `Π_fail = 0`, and `p_succ = 1` that approximates a
`d²`-outcome random superposition within total trace-norm error `≤ ε` for all pure inputs
`|u⟩⟨u|, |v⟩⟨v| ∈ D_pure(ℂ^d)`. -/
theorem exists_randomSuperposition_circuit {d : ℕ} (hd : 0 < d) {α β : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : MultiOutcomeCircuit (Fin d) (d ^ 2))
      (φ : Fin (d ^ 2) → sphere (0 : EuclideanSpace ℂ (Fin d)) 1 →
        sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → ℝ),
      C.projFail = 0 ∧
      (∀ u v : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
        C.succProb (d ^ 2) (pureStateOfSphere u).1 (pureStateOfSphere v).1 = 1) ∧
      (∀ r u v, superposVec α β (φ r u v) u.1 v.1 ≠ 0) ∧
      (∀ u v : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
        (1 / C.succProb (d ^ 2) (pureStateOfSphere u).1 (pureStateOfSphere v).1) *
          ∑ r : Fin (d ^ 2),
            (C.branchOutput r (pureStateOfSphere u).1 (pureStateOfSphere v).1 -
              ((C.branchOutput r (pureStateOfSphere u).1 (pureStateOfSphere v).1).trace.re : ℂ) •
                superposState α β (φ r u v) u.1 v.1).traceNorm ≤ ε) :=
  let ⟨φ, hφ, hcirc⟩ := exists_randomSuperposition_circuit_uniform hd hα hβ
  let ⟨C, hfail, hsucc, herr⟩ := hcirc hε
  ⟨C, φ, hfail, hsucc, hφ, herr⟩

end RandomSuperpositionTheorem

/-! ### Definition 4 (`def_approxrandsup`) and Table 1 (`table_det-random`) Separation -/

section MultiOutcomeSeparation

/-- **Definition 4 (`def_approxrandsup`, `main.tex:1014-1029`)**: An `m`-outcome quantum circuit
achieves a `k`-superposition for amplitudes `α, β` if for every `ε > 0` there exists a
`MultiOutcomeCircuit ι m` and phase functions `φ_r` (`0 ≤ r < min m k`) with strictly positive
success probability `p_succ` and normalized total trace-norm error at most `ε` on all pure input
pairs. -/
@[expose] def AchievesKSuperposition (ι : Type u) [Fintype ι] [DecidableEq ι]
    (α β : ℂ) (m k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (C : MultiOutcomeCircuit ι m)
      (φ : Fin (min m k) → sphere (0 : EuclideanSpace ℂ ι) 1 →
        sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ),
      (∀ u v : sphere (0 : EuclideanSpace ℂ ι) 1,
        0 < C.succProb k (pureStateOfSphere u).1 (pureStateOfSphere v).1) ∧
      (∀ u v : sphere (0 : EuclideanSpace ℂ ι) 1,
        (1 / C.succProb k (pureStateOfSphere u).1 (pureStateOfSphere v).1) *
          ∑ r : Fin (min m k),
            (C.branchOutput (Fin.castLE (min_le_left m k) r)
                (pureStateOfSphere u).1 (pureStateOfSphere v).1 -
              ((C.branchOutput (Fin.castLE (min_le_left m k) r)
                (pureStateOfSphere u).1 (pureStateOfSphere v).1).trace.re : ℂ) •
                superposState α β (φ r u v) u.1 v.1).traceNorm ≤ ε)

/-- If `min m k = 0`, `p_succ = 0` identically so `AchievesKSuperposition` is impossible whenever
`ι` is nonempty. -/
theorem not_achievesKSuperposition_of_min_eq_zero {ι : Type u} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {α β : ℂ} {m k : ℕ} (hmin : min m k = 0) :
    ¬ AchievesKSuperposition ι α β m k := by
  intro h
  obtain ⟨C, _, hpos, _⟩ := h 1 one_pos
  obtain ⟨u⟩ : Nonempty (sphere (0 : EuclideanSpace ℂ ι) 1) := by
    let i0 : ι := Classical.arbitrary ι
    exact ⟨⟨EuclideanSpace.single i0 (1 : ℂ), by simp⟩⟩
  have hgt := hpos u u
  rw [MultiOutcomeCircuit.succProb_eq] at hgt
  have hempty : IsEmpty (Fin (min m k)) := by rw [hmin]; infer_instance
  rw [Finset.sum_eq_zero (fun r _ ↦ hempty.elim r)] at hgt
  exact lt_irrefl 0 hgt

/-- **Table 1 (`table_det-random`, `main.tex:153-166, 1032`)**: Whenever `min m k = 1` (either
`m = 1, k ≥ 1` or `m ≥ 1, k = 1`), the sum in Definition 4 reduces to a single outcome and
Result 1 / Theorem 1 rules out `AchievesKSuperposition` for `dim H ≥ 2`. -/
theorem not_achievesKSuperposition_of_min_eq_one {ι : Type u} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {m k : ℕ} (hmin : min m k = 1) :
    ¬ AchievesKSuperposition ι α β m k := by
  intro hach
  let ε : ℝ := ‖α‖ * ‖β‖ / (2 * (‖α‖ ^ 2 + ‖β‖ ^ 2))
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨C, φ, hpos, herr⟩ := hach ε hε_pos
  let r0 : Fin (min m k) := ⟨0, by omega⟩
  let r0' : Fin m := Fin.castLE (min_le_left m k) r0
  have huniq : ∀ r : Fin (min m k), r = r0 := fun r ↦ Fin.ext (by omega)
  have hsucc_eq : ∀ ρ σ : Matrix ι ι ℂ,
      C.succProb k ρ σ = (C.branchOutput r0' ρ σ).trace.re := by
    intro ρ σ
    rw [MultiOutcomeCircuit.succProb_eq, Finset.sum_eq_single r0]
    · intro r _ hr; exact absurd (huniq r) hr
    · intro h; exact absurd (Finset.mem_univ r0) h
  let P : PostselectionCircuit ι :=
    { copiesU := C.copiesU
      copiesV := C.copiesV
      Anc := C.Anc
      fintypeAnc := C.fintypeAnc
      decEqAnc := C.decEqAnc
      ancState := C.ancState
      norm_ancState := C.norm_ancState
      Trash := C.Trash
      fintypeTrash := C.fintypeTrash
      decEqTrash := C.decEqTrash
      unitary := C.unitary
      unitary_left := C.unitary_left
      unitary_right := C.unitary_right
      projSucc := (1 : Matrix ι ι ℂ) ⊗ₖ C.projAnc r0'
      projSucc_herm := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          (C.projAnc_herm r0').eq]
      projSucc_idem := by
        dsimp only
        let := C.fintypeTrash
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, C.projAnc_idem r0']
      pos_trace := fun ρ σ ↦ by
        obtain ⟨u, rfl⟩ := pureStateOfSphere_surjective ρ
        obtain ⟨v, rfl⟩ := pureStateOfSphere_surjective σ
        have hgt := hpos u v
        rw [hsucc_eq] at hgt
        rwa [MultiOutcomeCircuit.branchOutput_eq] at hgt }
  refine not_exists_postselection_approx_superposition_all hcard hα hβ ⟨P, φ r0, fun u v ↦ ?_⟩
  have hA_eq : (P.output (pureStateOfSphere u, pureStateOfSphere v)).1 =
      C.branchOutput r0' (pureStateOfSphere u).1 (pureStateOfSphere v).1 := by
    rw [PostselectionCircuit.output_val, PostselectionCircuit.outputMatrix_eq,
      MultiOutcomeCircuit.branchOutput_eq]
  rw [hA_eq]
  let A := C.branchOutput r0' (pureStateOfSphere u).1 (pureStateOfSphere v).1
  have ht_pos : 0 < A.trace.re := by
    have := hpos u v
    rwa [hsucc_eq] at this
  have hnorm_eq : Cslib.Quantum.normalizeDensity A - superposState α β (φ r0 u v) u.1 v.1 =
      (((A.trace.re : ℝ)⁻¹ : ℝ) : ℂ) •
        (A - (A.trace.re : ℂ) • superposState α β (φ r0 u v) u.1 v.1) := by
    rw [Cslib.Quantum.normalizeDensity_apply, smul_sub, smul_smul]
    have hinv : (((A.trace.re : ℝ)⁻¹ : ℝ) : ℂ) * (A.trace.re : ℂ) = 1 := by
      have hne : (A.trace.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      push_cast
      exact inv_mul_cancel₀ hne
    rw [hinv, one_smul]
    rfl
  have hle_eps : (Cslib.Quantum.normalizeDensity A -
      superposState α β (φ r0 u v) u.1 v.1).traceNorm ≤ ε := by
    rw [hnorm_eq, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht_pos)]
    have herr_uv := herr u v
    rw [hsucc_eq, Finset.sum_eq_single r0] at herr_uv
    · simpa [one_div, A] using herr_uv
    · intro r _ hr; exact absurd (huniq r) hr
    · intro h; exact absurd (Finset.mem_univ r0) h
  have hlt : ε < ‖α‖ * ‖β‖ / (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
    dsimp only [ε]
    have hpos_rhs : 0 < ‖α‖ * ‖β‖ / (‖α‖ ^ 2 + ‖β‖ ^ 2) := by positivity
    have hden : ‖α‖ ^ 2 + ‖β‖ ^ 2 ≠ 0 := by positivity
    have hhalf : ‖α‖ * ‖β‖ / (2 * (‖α‖ ^ 2 + ‖β‖ ^ 2)) =
        (1 / 2) * (‖α‖ * ‖β‖ / (‖α‖ ^ 2 + ‖β‖ ^ 2)) := by
      field_simp [hden]
    linarith
  exact hle_eps.trans_lt hlt

/-- **Table 1 (`m = 1` row)**: A `1`-outcome (postselection) circuit cannot achieve a
`k`-superposition for any `k : ℕ` when `dim H ≥ 2`. -/
theorem not_achievesKSuperposition_of_one_left {ι : Type u} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (k : ℕ) :
    ¬ AchievesKSuperposition ι α β 1 k := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  cases k with
  | zero => exact not_achievesKSuperposition_of_min_eq_zero (by simp)
  | succ k' => exact not_achievesKSuperposition_of_min_eq_one hcard hα hβ (by omega)

/-- **Table 1 (`k = 1` column)**: No `m`-outcome quantum circuit can achieve a deterministic
`1`-superposition for any `m : ℕ` when `dim H ≥ 2`. -/
theorem not_achievesKSuperposition_of_one_right {ι : Type u} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (m : ℕ) :
    ¬ AchievesKSuperposition ι α β m 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  cases m with
  | zero => exact not_achievesKSuperposition_of_min_eq_zero (by simp)
  | succ m' => exact not_achievesKSuperposition_of_min_eq_one hcard hα hβ (by omega)

/-- **Table 1 (bottom-right cell)**: A `d²`-outcome circuit achieves a `d²`-superposition on `ℂ^d`
for every `d > 0` and nonzero `α, β ∈ ℂ \ {0}` (direct corollary of Theorem 4). -/
theorem achievesKSuperposition_sq {d : ℕ} (hd : 0 < d) {α β : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    AchievesKSuperposition (Fin d) α β (d ^ 2) (d ^ 2) := by
  intro ε hε
  obtain ⟨C, φ, _, hsucc, _, herr⟩ := exists_randomSuperposition_circuit hd hα hβ hε
  let eMin : Fin (min (d ^ 2) (d ^ 2)) ≃ Fin (d ^ 2) :=
    (Fin.castOrderIso (min_self (d ^ 2))).toEquiv
  refine ⟨C, fun r ↦ φ (eMin r), fun u v ↦ by rw [hsucc u v]; norm_num, fun u v ↦ ?_⟩
  have hsum : (∑ r : Fin (min (d ^ 2) (d ^ 2)),
      (C.branchOutput (Fin.castLE (min_le_left (d ^ 2) (d ^ 2)) r)
          (pureStateOfSphere u).1 (pureStateOfSphere v).1 -
        ((C.branchOutput (Fin.castLE (min_le_left (d ^ 2) (d ^ 2)) r)
          (pureStateOfSphere u).1 (pureStateOfSphere v).1).trace.re : ℂ) •
          superposState α β (φ (eMin r) u v) u.1 v.1).traceNorm) =
      ∑ r : Fin (d ^ 2),
        (C.branchOutput r (pureStateOfSphere u).1 (pureStateOfSphere v).1 -
          ((C.branchOutput r (pureStateOfSphere u).1 (pureStateOfSphere v).1).trace.re : ℂ) •
            superposState α β (φ r u v) u.1 v.1).traceNorm := by
    refine Finset.sum_bij (fun r _ ↦ eMin r) (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ eMin.injective h)
      (fun b _ ↦ ⟨eMin.symm b, Finset.mem_univ _, eMin.apply_symm_apply b⟩)
      (fun r _ ↦ ?_)
    have hidx : Fin.castLE (min_le_left (d ^ 2) (d ^ 2)) r = eMin r := Fin.ext rfl
    rw [hidx]
  rw [hsum]
  exact herr u v

/-- Non-vacuity witness on a `2`-dimensional Hilbert space: `4`-outcome random equal superposition
is achieved on `ℂ²`. -/
theorem achievesKSuperposition_fin_two_witness :
    AchievesKSuperposition (Fin 2) 1 1 4 4 :=
  achievesKSuperposition_sq (d := 2) (by norm_num) one_ne_zero one_ne_zero

end MultiOutcomeSeparation

end Papers.arxiv_2111_02391

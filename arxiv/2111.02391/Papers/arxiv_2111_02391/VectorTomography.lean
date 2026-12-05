module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Gavorová, "Topologically driven
   no-superposing theorem with a tight error bound", arXiv:2111.02391,
   https://arxiv.org/abs/2111.02391, DOI: https://doi.org/10.22331/q-2025-11-20-1916. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Papers.arxiv_2111_02391.Defs
import Papers.arxiv_2111_02391.SuperpositionImpossibility

/-!
# Vector Tomography Impossibility and Relaxed Vector Tomography
(`arXiv:2111.02391`, §1.2, §2.2, Appendix B.1)

Formalizes:

* Definition 2 (`def_sttom`, `main.tex:474-480`): `Papers.arxiv_2111_02391.VectorTomography`.
* Theorem 2 (`main.tex:484-486`) & Result 2 (`main.tex:145-147`):
  `Papers.arxiv_2111_02391.not_exists_vectorTomography` (state tomography yielding a single
  canonical vector map `vec` is impossible for `dim H ≥ 2`).
* Explicit chart family `vec_i` (`eq:vec_ex`, `main.tex:525-530`) and rule `r(x)` (`eq:rule`,
  `main.tex:532, 746`): `Papers.arxiv_2111_02391.vecAt` and
  `Papers.arxiv_2111_02391.dominantIndex`.
* Definition 3 (`def_sttom2`, `main.tex:535-541`):
  `Papers.arxiv_2111_02391.RelaxedVectorTomography`.
* Theorem 3 (`main.tex:700-702`) & inequality `eq:not_inf` (`main.tex:545-550`):
  `Papers.arxiv_2111_02391.TraceNormTomography.toRelaxedVectorTomography`.
-/

public section

namespace Papers.arxiv_2111_02391

open Matrix Finset Metric Filter Topology
open scoped Kronecker ComplexOrder

universe u

/-! ### Definition 2 (`def_sttom`), Theorem 2, and Result 2 -/

section VectorTomographyImpossibility

/-- **Definition 2 (`def_sttom`, `main.tex:474-480`)**: State tomography yielding a vector for a
fixed canonical vector lift `vec : D_pure(H) → H`. On input `ρ^{⊗ N}`, the quantum algorithm
performs a finite-outcome measurement `meas N` (subsuming any unitary + ancilla + Kraus/projective
measurement) outputting `x ∈ Ω_N ⊂ D_pure(H)` with probability `p_{N,ρ}(x)` such that
`Pr[‖vec(x) - vec(ρ)‖₂ ≤ ε_N] ≥ 1 - δ_N` with `ε_N → 0` and `δ_N → 0`. -/
structure VectorTomography (ι : Type u) [Fintype ι] [DecidableEq ι]
    (vec : pureStates ι → EuclideanSpace ℂ ι) where
  /-- Discrete finite outcome space `Ω_N` at sample size `N`. -/
  Outcome : ℕ → Type u
  /-- Finiteness of `Ω_N`. -/
  fintypeOutcome : ∀ N, Fintype (Outcome N)
  /-- Decidable equality on `Ω_N`. -/
  decEqOutcome : ∀ N, DecidableEq (Outcome N)
  /-- Classical pure-state estimate `x ∈ D_pure(H)` attached to each measurement outcome. -/
  estimate : ∀ N, Outcome N → pureStates ι
  /-- Quantum measurement (`POVM`) on the `N`-copy input space `H^{⊗ N}`. -/
  meas : ∀ N,
    let := fintypeOutcome N
    Cslib.Quantum.POVM (Outcome N) (Fin N → ι)
  /-- Precision sequence `ε_N`. -/
  eps : ℕ → ℝ
  /-- Failure probability sequence `δ_N`. -/
  delta : ℕ → ℝ
  /-- `lim_{N → ∞} ε_N = 0`. -/
  tendsto_eps : Tendsto eps atTop (𝓝 0)
  /-- `lim_{N → ∞} δ_N = 0`. -/
  tendsto_delta : Tendsto delta atTop (𝓝 0)
  /-- Worst-case vector estimation guarantee for all pure states `ρ ∈ D_pure(H)`. -/
  guarantee : ∀ (N : ℕ) (ρ : pureStates ι),
    let := fintypeOutcome N
    1 - delta N ≤
      ∑ x : Outcome N,
        if ‖vec (estimate N x) - vec ρ‖ ≤ eps N then
          (meas N).densityProb (kronPow N ρ.1) x
        else 0

/-- First stage of the proof of Theorem 2 (`eq:sttom` & `eq_stcont`, `main.tex:489-515`): if a
vector tomography algorithm of Definition 2 exists for a valid `vec` map, then `vec` is continuous
on `D_pure(H)`. -/
theorem VectorTomography.continuous_vec {ι : Type u} [Fintype ι] [DecidableEq ι]
    {vec : pureStates ι → EuclideanSpace ℂ ι} (hvec : IsVecMap vec)
    (T : VectorTomography ι vec) : Continuous vec := by
  -- For every `N` and `ρ, σ ∈ D_pure(H)`, derive `eq_stcont` (`main.tex:512-513`).
  have hbound : ∀ (N : ℕ) (ρ σ : pureStates ι),
      ‖vec ρ - vec σ‖ ≤
        (N : ℝ) * (ρ.1 - σ.1).traceNorm + 2 * max (T.eps N) 0 + 4 * max (T.delta N) 0 := by
    intro N ρ σ
    let := T.fintypeOutcome N
    let := T.decEqOutcome N
    let p : T.Outcome N → ℝ := fun x ↦ (T.meas N).densityProb (kronPow N ρ.1) x
    let q : T.Outcome N → ℝ := fun x ↦ (T.meas N).densityProb (kronPow N σ.1) x
    have hρN : Cslib.Quantum.IsDensityMatrix (kronPow N ρ.1) :=
      isDensityMatrix_kronPow N (isDensityMatrix_of_mem_pureStates ρ.2)
    have hσN : Cslib.Quantum.IsDensityMatrix (kronPow N σ.1) :=
      isDensityMatrix_kronPow N (isDensityMatrix_of_mem_pureStates σ.2)
    have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ (T.meas N).densityProb_nonneg hρN.posSemidef x
    have hq_nn : ∀ x, 0 ≤ q x := fun x ↦ (T.meas N).densityProb_nonneg hσN.posSemidef x
    have hp_sum : ∑ x : T.Outcome N, p x = 1 := by
      rw [(T.meas N).sum_densityProb, hρN.trace_eq_one, Complex.one_re]
    have hq_sum : ∑ x : T.Outcome N, q x = 1 := by
      rw [(T.meas N).sum_densityProb, hσN.trace_eq_one, Complex.one_re]
    -- Upper bound `Δ_{N, τ} = ∑_x p_{N,τ}(x) ‖vec(x) - vec(τ)‖ ≤ max ε_N 0 + 2 max δ_N 0`.
    have hDelta : ∀ τ : pureStates ι,
        ∑ x : T.Outcome N, (T.meas N).densityProb (kronPow N τ.1) x *
            ‖vec (T.estimate N x) - vec τ‖ ≤
          max (T.eps N) 0 + 2 * max (T.delta N) 0 := by
      intro τ
      have hτN : Cslib.Quantum.IsDensityMatrix (kronPow N τ.1) :=
        isDensityMatrix_kronPow N (isDensityMatrix_of_mem_pureStates τ.2)
      let r : T.Outcome N → ℝ := fun x ↦ (T.meas N).densityProb (kronPow N τ.1) x
      have hr_nn : ∀ x, 0 ≤ r x := fun x ↦ (T.meas N).densityProb_nonneg hτN.posSemidef x
      have hr_sum : ∑ x : T.Outcome N, r x = 1 := by
        rw [(T.meas N).sum_densityProb, hτN.trace_eq_one, Complex.one_re]
      have hgood : 1 - T.delta N ≤
          ∑ x : T.Outcome N, if ‖vec (T.estimate N x) - vec τ‖ ≤ T.eps N then r x else 0 :=
        T.guarantee N τ
      have hbad : (∑ x : T.Outcome N,
          if ‖vec (T.estimate N x) - vec τ‖ ≤ T.eps N then 0 else r x) ≤ T.delta N := by
        have htot : (∑ x : T.Outcome N,
            if ‖vec (T.estimate N x) - vec τ‖ ≤ T.eps N then r x else 0) +
            (∑ x : T.Outcome N,
              if ‖vec (T.estimate N x) - vec τ‖ ≤ T.eps N then 0 else r x) = 1 := by
          rw [← Finset.sum_add_distrib]
          have : (∑ x : T.Outcome N,
              ((if ‖vec (T.estimate N x) - vec τ‖ ≤ T.eps N then r x else 0) +
               (if ‖vec (T.estimate N x) - vec τ‖ ≤ T.eps N then 0 else r x))) =
              ∑ x : T.Outcome N, r x :=
            Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
          rw [this, hr_sum]
        linarith
      have hterm : ∀ x : T.Outcome N,
          r x * ‖vec (T.estimate N x) - vec τ‖ ≤
            (if ‖vec (T.estimate N x) - vec τ‖ ≤ T.eps N then r x else 0) * max (T.eps N) 0 +
            (if ‖vec (T.estimate N x) - vec τ‖ ≤ T.eps N then 0 else r x) * 2 := by
        intro x
        by_cases hx : ‖vec (T.estimate N x) - vec τ‖ ≤ T.eps N
        · simp only [hx, ↓reduceIte, zero_mul, add_zero]
          exact mul_le_mul_of_nonneg_left (hx.trans (le_max_left _ _)) (hr_nn x)
        · simp only [hx, ↓reduceIte, zero_mul, zero_add]
          have h2 : ‖vec (T.estimate N x) - vec τ‖ ≤ 2 := by
            calc
              ‖vec (T.estimate N x) - vec τ‖ ≤ ‖vec (T.estimate N x)‖ + ‖vec τ‖ :=
                norm_sub_le _ _
              _ = 1 + 1 := by rw [hvec.norm_eq_one, hvec.norm_eq_one]
              _ = 2 := by norm_num
          exact mul_le_mul_of_nonneg_left h2 (hr_nn x)
      calc
        ∑ x : T.Outcome N, r x * ‖vec (T.estimate N x) - vec τ‖
            ≤ ∑ x : T.Outcome N,
                ((if ‖vec (T.estimate N x) - vec τ‖ ≤ T.eps N then r x else 0) * max (T.eps N) 0 +
                 (if ‖vec (T.estimate N x) - vec τ‖ ≤ T.eps N then 0 else r x) * 2) :=
          Finset.sum_le_sum fun x _ ↦ hterm x
        _ = (∑ x : T.Outcome N,
              if ‖vec (T.estimate N x) - vec τ‖ ≤ T.eps N then r x else 0) * max (T.eps N) 0 +
            (∑ x : T.Outcome N,
              if ‖vec (T.estimate N x) - vec τ‖ ≤ T.eps N then 0 else r x) * 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ 1 * max (T.eps N) 0 + max (T.delta N) 0 * 2 := by
          have hle1 : (∑ x : T.Outcome N,
              if ‖vec (T.estimate N x) - vec τ‖ ≤ T.eps N then r x else 0) ≤ 1 := by
            rw [← hr_sum]
            refine Finset.sum_le_sum fun x _ ↦ ?_
            split_ifs
            · exact le_rfl
            · exact hr_nn x
          gcongr
          exact hbad.trans (le_max_left _ _)
        _ = max (T.eps N) 0 + 2 * max (T.delta N) 0 := by ring
    -- Triangle inequality (`eq:sttom`, `main.tex:492`).
    have hsplit : vec ρ - vec σ =
        (∑ x : T.Outcome N, p x • (vec ρ - vec (T.estimate N x))) +
        (∑ x : T.Outcome N, (p x - q x) • vec (T.estimate N x)) +
        (∑ x : T.Outcome N, q x • (vec (T.estimate N x) - vec σ)) := by
      have h1 : (∑ x : T.Outcome N, p x • (vec ρ - vec (T.estimate N x))) =
          vec ρ - ∑ x : T.Outcome N, p x • vec (T.estimate N x) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp_sum, one_smul]
      have h2 : (∑ x : T.Outcome N, (p x - q x) • vec (T.estimate N x)) =
          (∑ x : T.Outcome N, p x • vec (T.estimate N x)) -
            ∑ x : T.Outcome N, q x • vec (T.estimate N x) := by
        simp only [sub_smul, Finset.sum_sub_distrib]
      have h3 : (∑ x : T.Outcome N, q x • (vec (T.estimate N x) - vec σ)) =
          (∑ x : T.Outcome N, q x • vec (T.estimate N x)) - vec σ := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hq_sum, one_smul]
      rw [h1, h2, h3]
      abel
    have hterm1 : ‖∑ x : T.Outcome N, p x • (vec ρ - vec (T.estimate N x))‖ ≤
        ∑ x : T.Outcome N, p x * ‖vec (T.estimate N x) - vec ρ‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp_nn x), norm_sub_rev]
    have hterm2 : ‖∑ x : T.Outcome N, (p x - q x) • vec (T.estimate N x)‖ ≤
        ∑ x : T.Outcome N, |p x - q x| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, hvec.norm_eq_one, mul_one]
    have hterm3 : ‖∑ x : T.Outcome N, q x • (vec (T.estimate N x) - vec σ)‖ ≤
        ∑ x : T.Outcome N, q x * ‖vec (T.estimate N x) - vec σ‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq_nn x)]
    -- Middle term by POVM distinguishability + tensor-power subadditivity (`main.tex:496-509`).
    have htvd : ∑ x : T.Outcome N, |p x - q x| ≤ (N : ℝ) * (ρ.1 - σ.1).traceNorm := by
      have hpovm := (T.meas N).half_sum_abs_densityProb_sub_le_traceDistance
        (kronPow N ρ.1) (kronPow N σ.1)
      have h2 : ∑ x : T.Outcome N, |p x - q x| ≤ (kronPow N ρ.1 - kronPow N σ.1).traceNorm := by
        unfold Cslib.Quantum.traceDistance at hpovm
        linarith
      exact h2.trans (traceNorm_kronPow_sub_le N
        (isDensityMatrix_of_mem_pureStates ρ.2) (isDensityMatrix_of_mem_pureStates σ.2))
    have htri : ‖vec ρ - vec σ‖ ≤
        ‖∑ x : T.Outcome N, p x • (vec ρ - vec (T.estimate N x))‖ +
        ‖∑ x : T.Outcome N, (p x - q x) • vec (T.estimate N x)‖ +
        ‖∑ x : T.Outcome N, q x • (vec (T.estimate N x) - vec σ)‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith [htri, hterm1, hterm2, hterm3, htvd, hDelta ρ, hDelta σ]
  -- Deduce `Continuous vec` by `ε`-`δ` (`main.tex:515`).
  rw [continuous_iff_continuousAt]
  intro ρ
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ 2 * max (T.eps N) 0 + 4 * max (T.delta N) 0) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ max (T.eps N) 0) atTop (𝓝 0) := by
      simpa using T.tendsto_eps.max (tendsto_const_nhds (x := (0 : ℝ)))
    have h2 : Tendsto (fun N : ℕ ↦ max (T.delta N) 0) atTop (𝓝 0) := by
      simpa using T.tendsto_delta.max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using (tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)
  have hev : ∀ᶠ N : ℕ in atTop, 2 * max (T.eps N) 0 + 4 * max (T.delta N) 0 < ε / 2 :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := (Filter.eventually_atTop.mp hev)
  let N : ℕ := max N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_small : 2 * max (T.eps N) 0 + 4 * max (T.delta N) 0 < ε / 2 :=
    hN₀ N (le_max_left N₀ 1)
  have htr_cont : Continuous (fun σ : pureStates ι ↦ (ρ.1 - σ.1).traceNorm) :=
    continuous_traceNorm.comp (continuous_const.sub continuous_subtype_val)
  have htr_open : IsOpen {σ : pureStates ι | (ρ.1 - σ.1).traceNorm < ε / (2 * (N : ℝ))} :=
    isOpen_lt htr_cont continuous_const
  have htr_mem : {σ : pureStates ι | (ρ.1 - σ.1).traceNorm < ε / (2 * (N : ℝ))} ∈ 𝓝 ρ :=
    htr_open.mem_nhds (by
      change (ρ.1 - ρ.1).traceNorm < ε / (2 * (N : ℝ))
      rw [sub_self, Matrix.traceNorm_zero]
      positivity)
  refine Filter.mem_of_superset htr_mem fun σ hσ ↦ ?_
  change dist (vec σ) (vec ρ) < ε
  rw [dist_comm, dist_eq_norm]
  have hb := hbound N ρ σ
  have hNδ : (N : ℝ) * (ρ.1 - σ.1).traceNorm < ε / 2 := by
    have : (N : ℝ) * (ρ.1 - σ.1).traceNorm < (N : ℝ) * (ε / (2 * (N : ℝ))) :=
      mul_lt_mul_of_pos_left hσ hN_pos
    have hcancel : (N : ℝ) * (ε / (2 * (N : ℝ))) = ε / 2 := by
      field_simp [hN_pos.ne']
    linarith
  linarith

/-- **Theorem 2 (`main.tex:484-486`) & Result 2 (`main.tex:145-147`)**: For any finite-dimensional
Hilbert space with `dim H ≥ 2` and any canonical vector lift `vec` satisfying `eq_vec`, state
tomography yielding a vector (Definition 2) is impossible. -/
theorem not_exists_vectorTomography {ι : Type u} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {vec : pureStates ι → EuclideanSpace ℂ ι}
    (hvec : IsVecMap vec) : IsEmpty (VectorTomography ι vec) := by
  refine ⟨fun T ↦ ?_⟩
  have hcont : Continuous vec := T.continuous_vec hvec
  have he_nonempty : Nonempty (Fin 2 ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  obtain ⟨e⟩ := he_nonempty
  let uOf : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℂ ι) 1 :=
    fun x ↦ ⟨padEmbed e x.1, by
      rw [mem_sphere_zero_iff_norm, padEmbed_norm, mem_sphere_zero_iff_norm.mp x.2]⟩
  have huOf_cont : Continuous uOf :=
    ((continuous_padEmbed e).comp continuous_subtype_val).subtype_mk _
  -- `f(x) = ⟨vec(|u⟩⟨u|), |u⟩⟩²` is continuous, `2`-homogeneous, into `S¹` (`main.tex:517`).
  have hf_norm : ∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ‖(inner ℂ (vec (pureStateOfSphere (uOf x))) (uOf x).1) ^ 2‖ = 1 := by
    intro x
    obtain ⟨γ, hγ⟩ := (isVecMap_iff_exists_phase vec).mp hvec
    rw [hγ (uOf x), inner_smul_left, inner_self_eq_norm_sq_to_K,
      mem_sphere_zero_iff_norm.mp (uOf x).2]
    have hexp : ‖Complex.exp (Complex.I * (γ (uOf x) : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I _
    simp [norm_pow, hexp]
  let f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → Circle := fun x ↦
    ⟨(inner ℂ (vec (pureStateOfSphere (uOf x))) (uOf x).1) ^ 2,
      mem_sphere_zero_iff_norm.mpr (hf_norm x)⟩
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        (inner ℂ (vec (pureStateOfSphere (uOf x))) (uOf x).1) ^ 2) :=
      (Continuous.inner (hcont.comp (continuous_pureStateOfSphere.comp huOf_cont))
        (continuous_subtype_val.comp huOf_cont)).pow 2
    exact h1.subtype_mk _
  have hf_hom : IsHomogeneousOnSphere 2 f := by
    intro c x
    apply Subtype.ext
    change (inner ℂ (vec (pureStateOfSphere (uOf (circleSmulSphere c x))))
        (uOf (circleSmulSphere c x)).1) ^ 2 =
      (c : ℂ) ^ (2 : ℤ) * (inner ℂ (vec (pureStateOfSphere (uOf x))) (uOf x).1) ^ 2
    have hu_smul : (uOf (circleSmulSphere c x)).1 = (c : ℂ) • (uOf x).1 := by
      change padEmbed e (circleSmulSphere c x).1 = (c : ℂ) • padEmbed e x.1
      rw [circleSmulSphere_val, padEmbed_smul]
    have hpu_eq : pureStateOfSphere (uOf (circleSmulSphere c x)) = pureStateOfSphere (uOf x) := by
      apply Subtype.ext
      simp only [pureStateOfSphere_val, hu_smul]
      exact Cslib.Quantum.pureState_smul_of_norm_eq_one c.1 (Circle.norm_coe c) _
    rw [hpu_eq, hu_smul, inner_smul_right, mul_pow, zpow_two]
    ring
  exact not_exists_continuous_twoHomogeneous ⟨f, hf_cont, hf_hom⟩

end VectorTomographyImpossibility

/-! ### Explicit chart family `vec_i` (`eq:vec_ex`), rule `r(x)` (`eq:rule`), and Theorem 3 -/

section RelaxedTomography

/-- Every pure density matrix on `ℂ^d` (`d > 0`) has a diagonal entry at least `1 / d`. -/
theorem exists_diag_ge_inv_dim {d : ℕ} (hd : 0 < d) (ρ : pureStates (Fin d)) :
    ∃ i : Fin d, (1 : ℝ) / (d : ℝ) ≤ (ρ.1 i i).re := by
  by_contra hall
  push Not at hall
  have hsum_lt : (∑ i : Fin d, (ρ.1 i i).re) < ∑ _i : Fin d, (1 : ℝ) / (d : ℝ) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd))
      fun i _ ↦ hall i
  have htr : (∑ i : Fin d, (ρ.1 i i).re) = 1 := by
    have h1 := congrArg Complex.re (isDensityMatrix_of_mem_pureStates ρ.2).trace_eq_one
    simpa [Matrix.trace, Matrix.diag_apply] using h1
  have hrhs : (∑ _i : Fin d, (1 : ℝ) / (d : ℝ)) = 1 := by
    simp [Finset.sum_const, hd.ne']
  linarith

private theorem exists_nat_diag_ge {d : ℕ} (hd : 0 < d) (ρ : pureStates (Fin d)) :
    ∃ n : ℕ, ∃ hn : n < d, (1 : ℝ) / (d : ℝ) ≤ (ρ.1 ⟨n, hn⟩ ⟨n, hn⟩).re := by
  obtain ⟨i, hi⟩ := exists_diag_ge_inv_dim hd ρ
  exact ⟨i.1, i.2, hi⟩

/-- The `r`-rule (`eq:rule`, `main.tex:532, 746`):
`r(x) = min { i ∈ {0, ..., d - 1} : ⟨i | x | i⟩ ≥ 1 / d }`. -/
noncomputable def dominantIndex {d : ℕ} (hd : 0 < d) (ρ : pureStates (Fin d)) : Fin d := by
  classical
  exact ⟨Nat.find (exists_nat_diag_ge hd ρ), (Nat.find_spec (exists_nat_diag_ge hd ρ)).1⟩

/-- `⟨r(ρ) | ρ | r(ρ)⟩ ≥ 1 / d`. -/
theorem dominantIndex_spec {d : ℕ} (hd : 0 < d) (ρ : pureStates (Fin d)) :
    (1 : ℝ) / (d : ℝ) ≤ (ρ.1 (dominantIndex hd ρ) (dominantIndex hd ρ)).re := by
  classical
  exact (Nat.find_spec (exists_nat_diag_ge hd ρ)).2

/-- `r(ρ)` is the minimal index with diagonal entry `≥ 1 / d`. -/
theorem dominantIndex_le_of_diag_ge {d : ℕ} (hd : 0 < d) (ρ : pureStates (Fin d))
    {i : Fin d} (hi : (1 : ℝ) / (d : ℝ) ≤ (ρ.1 i i).re) :
    dominantIndex hd ρ ≤ i := by
  classical
  exact Nat.find_min' (exists_nat_diag_ge hd ρ) ⟨i.2, hi⟩

private theorem exists_cyclic_diag_pos {d : ℕ} (hd : 0 < d) (i : Fin d)
    (ρ : pureStates (Fin d)) :
    ∃ k : ℕ, 0 < (ρ.1 ⟨(i.1 + k) % d, Nat.mod_lt _ hd⟩
      ⟨(i.1 + k) % d, Nat.mod_lt _ hd⟩).re := by
  let r := dominantIndex hd ρ
  let k := (r.1 + d - i.1) % d
  refine ⟨k, ?_⟩
  have hmod : (i.1 + k) % d = r.1 := by
    have h1 : (i.1 + (r.1 + d - i.1)) % d = r.1 % d := by
      have : i.1 + (r.1 + d - i.1) = r.1 + d := by omega
      rw [this, Nat.add_mod_right]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.mod_eq_of_lt r.2]
  have hfin : (⟨(i.1 + k) % d, Nat.mod_lt _ hd⟩ : Fin d) = r := Fin.ext hmod
  rw [hfin]
  exact lt_of_lt_of_le (by positivity) (dominantIndex_spec hd ρ)

/-- The cyclic canonical vector chart `vec_i(ρ)` (`eq:vec_ex`, `main.tex:525-530, 741-745`):
returns `ρ |i⟩ / √⟨i | ρ | i⟩` if `⟨i | ρ | i⟩ > 0`, and otherwise recurses cyclically to
`i + 1 mod d`. -/
noncomputable def vecAt {d : ℕ} (hd : 0 < d) (i : Fin d) (ρ : pureStates (Fin d)) :
    EuclideanSpace ℂ (Fin d) := by
  classical
  let k := Nat.find (exists_cyclic_diag_pos hd i ρ)
  let j : Fin d := ⟨(i.1 + k) % d, Nat.mod_lt _ hd⟩
  exact ((Real.sqrt (ρ.1 j j).re)⁻¹ : ℝ) • (ρ.1.toEuclideanLin (EuclideanSpace.single j (1 : ℂ)))

/-- When `⟨i | ρ | i⟩ > 0`, `vec_i(ρ) = ρ |i⟩ / √⟨i | ρ | i⟩` (`eq:vec_ex`, first branch). -/
theorem vecAt_of_diag_pos {d : ℕ} (hd : 0 < d) (i : Fin d) (ρ : pureStates (Fin d))
    (hpos : 0 < (ρ.1 i i).re) :
    vecAt hd i ρ =
      ((Real.sqrt (ρ.1 i i).re)⁻¹ : ℝ) •
        (ρ.1.toEuclideanLin (EuclideanSpace.single i (1 : ℂ))) := by
  classical
  have hk0 : Nat.find (exists_cyclic_diag_pos hd i ρ) = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.find_min' (exists_cyclic_diag_pos hd i ρ) ?_)
    have hfin : (⟨(i.1 + 0) % d, Nat.mod_lt _ hd⟩ : Fin d) = i :=
      Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
    rwa [hfin]
  unfold vecAt
  have hfin : (⟨(i.1 + Nat.find (exists_cyclic_diag_pos hd i ρ)) % d, Nat.mod_lt _ hd⟩ : Fin d) =
      i := Fin.ext (by simp [hk0, Nat.mod_eq_of_lt i.2])
  simp only [hfin]

/-- When `⟨i | ρ | i⟩ = 0`, `vec_i(ρ) = vec_{(i+1) mod d}(ρ)` (`eq:vec_ex`, second branch). -/
theorem vecAt_of_diag_eq_zero {d : ℕ} (hd : 0 < d) (i : Fin d) (ρ : pureStates (Fin d))
    (hzero : (ρ.1 i i).re = 0) :
    vecAt hd i ρ = vecAt hd ⟨(i.1 + 1) % d, Nat.mod_lt _ hd⟩ ρ := by
  classical
  let i' : Fin d := ⟨(i.1 + 1) % d, Nat.mod_lt _ hd⟩
  let k := Nat.find (exists_cyclic_diag_pos hd i ρ)
  let k' := Nat.find (exists_cyclic_diag_pos hd i' ρ)
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hspec := Nat.find_spec (exists_cyclic_diag_pos hd i ρ)
    have hfin : (⟨(i.1 + k) % d, Nat.mod_lt _ hd⟩ : Fin d) = i :=
      Fin.ext (by simp [k, hk0, Nat.mod_eq_of_lt i.2])
    rw [hfin, hzero] at hspec
    exact lt_irrefl 0 hspec
  have hmod_step : ∀ m : ℕ, ((i.1 + 1) % d + m) % d = (i.1 + (m + 1)) % d := fun m ↦ by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 m]
  have hk_eq : k = k' + 1 := by
    apply le_antisymm
    · refine Nat.find_min' (exists_cyclic_diag_pos hd i ρ) ?_
      have hspec' := Nat.find_spec (exists_cyclic_diag_pos hd i' ρ)
      have hfin : (⟨(i.1 + (k' + 1)) % d, Nat.mod_lt _ hd⟩ : Fin d) =
          ⟨(i'.1 + k') % d, Nat.mod_lt _ hd⟩ := Fin.ext (hmod_step k').symm
      rwa [hfin]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk_ne
      have hle : k' ≤ k - 1 := by
        refine Nat.find_min' (exists_cyclic_diag_pos hd i' ρ) ?_
        have hspec := Nat.find_spec (exists_cyclic_diag_pos hd i ρ)
        have hfin : (⟨(i'.1 + (k - 1)) % d, Nat.mod_lt _ hd⟩ : Fin d) =
            ⟨(i.1 + k) % d, Nat.mod_lt _ hd⟩ :=
          Fin.ext (by dsimp only [i']; rw [hmod_step (k - 1), Nat.sub_add_cancel hk1])
        rwa [hfin]
      omega
  unfold vecAt
  have hfin : (⟨(i.1 + Nat.find (exists_cyclic_diag_pos hd i ρ)) % d, Nat.mod_lt _ hd⟩ : Fin d) =
      ⟨(i'.1 + Nat.find (exists_cyclic_diag_pos hd i' ρ)) % d, Nat.mod_lt _ hd⟩ :=
    Fin.ext (by change (i.1 + k) % d = ((i.1 + 1) % d + k') % d; rw [hk_eq, hmod_step])
  simp only [i', hfin]

/-- Explicit phase formula for `vec_i(|u⟩⟨u|)` when `u_i ≠ 0` (`main.tex:743`):
`vec_i(|u⟩⟨u|) = (u_i* / |u_i|) |u⟩ = (|u_i| / u_i) |u⟩`. -/
theorem vecAt_pureState_of_ne_zero {d : ℕ} (hd : 0 < d) (i : Fin d)
    {u : EuclideanSpace ℂ (Fin d)} (hu : ‖u‖ = 1) (hui : u.ofLp i ≠ 0) :
    vecAt hd i ⟨Cslib.Quantum.pureState u, pureState_mem_pureStates hu⟩ =
      ((‖u.ofLp i‖ : ℂ) / u.ofLp i) • u := by
  have hdiag : (Cslib.Quantum.pureState u i i).re = ‖u.ofLp i‖ ^ 2 := by
    rw [Cslib.Quantum.pureState_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hpos : 0 < (Cslib.Quantum.pureState u i i).re := by
    rw [hdiag]; exact sq_pos_of_pos (norm_pos_iff.mpr hui)
  rw [vecAt_of_diag_pos hd i _ hpos]
  have hsqrt : Real.sqrt (Cslib.Quantum.pureState u i i).re = ‖u.ofLp i‖ := by
    rw [hdiag, Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrt]
  have hmul : (Cslib.Quantum.pureState u).toEuclideanLin (EuclideanSpace.single i (1 : ℂ)) =
      star (u.ofLp i) • u := by
    ext j
    change (Cslib.Quantum.pureState u *ᵥ (EuclideanSpace.single i (1 : ℂ)).ofLp) j =
      star (u.ofLp i) * u.ofLp j
    rw [mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [Cslib.Quantum.pureState_apply, mul_comm]
    · intro k _ hk
      simp [EuclideanSpace.single, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmul, ← Complex.coe_smul, smul_smul]
  congr 1
  have hnorm_ne : (‖u.ofLp i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hui)
  have hcc : u.ofLp i * star (u.ofLp i) = ((‖u.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  field_simp [hui, hnorm_ne]
  rw [mul_assoc, mul_comm (star (u.ofLp i)) (u.ofLp i), hcc]
  push_cast
  field_simp [hnorm_ne]

/-- Every chart `vec_i` is a valid canonical vector lift (`eq_vec`). -/
theorem isVecMap_vecAt {d : ℕ} (hd : 0 < d) (i : Fin d) : IsVecMap (vecAt hd i) := by
  classical
  intro ρ
  obtain ⟨u, hu, hρu⟩ := mem_pureStates_iff.mp ρ.2
  let k := Nat.find (exists_cyclic_diag_pos hd i ρ)
  let j : Fin d := ⟨(i.1 + k) % d, Nat.mod_lt _ hd⟩
  have hj_pos : 0 < (ρ.1 j j).re := Nat.find_spec (exists_cyclic_diag_pos hd i ρ)
  have hj_ne : u.ofLp j ≠ 0 := by
    intro h0
    rw [← hρu, Cslib.Quantum.pureState_apply, h0, zero_mul, Complex.zero_re] at hj_pos
    exact lt_irrefl 0 hj_pos
  have hvec_eq : vecAt hd i ρ = ((‖u.ofLp j‖ : ℂ) / u.ofLp j) • u := by
    have h1 : vecAt hd i ρ = vecAt hd j ρ := by
      unfold vecAt
      have hkj0 : Nat.find (exists_cyclic_diag_pos hd j ρ) = 0 := by
        refine Nat.eq_zero_of_le_zero (Nat.find_min' (exists_cyclic_diag_pos hd j ρ) ?_)
        have hfin : (⟨(j.1 + 0) % d, Nat.mod_lt _ hd⟩ : Fin d) = j :=
          Fin.ext (by simp [Nat.mod_eq_of_lt j.2])
        rwa [hfin]
      have hfin : (⟨(j.1 + Nat.find (exists_cyclic_diag_pos hd j ρ)) % d, Nat.mod_lt _ hd⟩ :
          Fin d) = j := Fin.ext (by simp [hkj0, Nat.mod_eq_of_lt j.2])
      simp only [hfin]
      have hj_eq : (⟨(i.1 + Nat.find (exists_cyclic_diag_pos hd i ρ)) % d, Nat.mod_lt _ hd⟩ :
          Fin d) = j := rfl
      simp only [hj_eq]
    rw [h1]
    have hρ_eq : ρ = ⟨Cslib.Quantum.pureState u, pureState_mem_pureStates hu⟩ :=
      Subtype.ext hρu.symm
    rw [hρ_eq]
    exact vecAt_pureState_of_ne_zero hd j hu hj_ne
  rw [hvec_eq, ← hρu]
  refine Cslib.Quantum.pureState_smul_of_norm_eq_one _ ?_ u
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hj_ne),
    div_self (norm_ne_zero_iff.mpr hj_ne)]

/-- **Definition 3 (`def_sttom2`, `main.tex:535-541`)**: Relaxed state tomography yielding a vector
using a family of charts `{vec_r}` selected by a rule `r = r(x)` depending on the sampled pure
state `x`. -/
structure RelaxedVectorTomography (ι : Type u) [Fintype ι] [DecidableEq ι] (I : Type u)
    (vecFam : I → pureStates ι → EuclideanSpace ℂ ι) (rule : pureStates ι → I) where
  /-- Discrete finite outcome space `Ω_N`. -/
  Outcome : ℕ → Type u
  /-- Finiteness of `Ω_N`. -/
  fintypeOutcome : ∀ N, Fintype (Outcome N)
  /-- Decidable equality on `Ω_N`. -/
  decEqOutcome : ∀ N, DecidableEq (Outcome N)
  /-- Classical pure-state estimate `x ∈ D_pure(H)` for each outcome. -/
  estimate : ∀ N, Outcome N → pureStates ι
  /-- Quantum measurement (`POVM`) on `H^{⊗ N}`. -/
  meas : ∀ N,
    let := fintypeOutcome N
    Cslib.Quantum.POVM (Outcome N) (Fin N → ι)
  /-- Precision sequence `ε_N`. -/
  eps : ℕ → ℝ
  /-- Failure probability sequence `δ_N`. -/
  delta : ℕ → ℝ
  /-- `lim_{N → ∞} ε_N = 0`. -/
  tendsto_eps : Tendsto eps atTop (𝓝 0)
  /-- `lim_{N → ∞} δ_N = 0`. -/
  tendsto_delta : Tendsto delta atTop (𝓝 0)
  /-- Worst-case relaxed vector guarantee `Pr[‖vec_{r(x)}(x) - vec_{r(x)}(ρ)‖₂ ≤ ε_N] ≥ 1 - δ_N`. -/
  guarantee : ∀ (N : ℕ) (ρ : pureStates ι),
    let := fintypeOutcome N
    1 - delta N ≤
      ∑ x : Outcome N,
        if ‖vecFam (rule (estimate N x)) (estimate N x) -
            vecFam (rule (estimate N x)) ρ‖ ≤ eps N then
          (meas N).densityProb (kronPow N ρ.1) x
        else 0

/-- Trace-norm pure-state tomography (`eq:tom_tr`, `main.tex:696`): outputs pure-state estimates
`x ∈ Ω_N ⊂ D_pure(H)` with `Pr[‖x - ρ‖_tr ≤ ε_N^tr] ≥ 1 - δ_N^tr` and `ε_N^tr, δ_N^tr → 0`. -/
structure TraceNormTomography (ι : Type u) [Fintype ι] [DecidableEq ι] where
  /-- Discrete finite outcome space `Ω_N`. -/
  Outcome : ℕ → Type u
  /-- Finiteness of `Ω_N`. -/
  fintypeOutcome : ∀ N, Fintype (Outcome N)
  /-- Decidable equality on `Ω_N`. -/
  decEqOutcome : ∀ N, DecidableEq (Outcome N)
  /-- Pure-state estimate `x ∈ D_pure(H)` for each outcome. -/
  estimate : ∀ N, Outcome N → pureStates ι
  /-- Quantum measurement (`POVM`) on `H^{⊗ N}`. -/
  meas : ∀ N,
    let := fintypeOutcome N
    Cslib.Quantum.POVM (Outcome N) (Fin N → ι)
  /-- Trace-norm precision sequence `ε_N^tr`. -/
  epsTr : ℕ → ℝ
  /-- Failure probability sequence `δ_N^tr`. -/
  deltaTr : ℕ → ℝ
  /-- `lim_{N → ∞} ε_N^tr = 0`. -/
  tendsto_epsTr : Tendsto epsTr atTop (𝓝 0)
  /-- `lim_{N → ∞} δ_N^tr = 0`. -/
  tendsto_deltaTr : Tendsto deltaTr atTop (𝓝 0)
  /-- Worst-case trace-norm guarantee (`eq:tom_tr`, `main.tex:696`). -/
  guarantee : ∀ (N : ℕ) (ρ : pureStates ι),
    let := fintypeOutcome N
    1 - deltaTr N ≤
      ∑ x : Outcome N,
        if ((estimate N x).1 - ρ.1).traceNorm ≤ epsTr N then
          (meas N).densityProb (kronPow N ρ.1) x
        else 0

/-- Key deterministic error bound of Appendix B.1 (`eq:not_inf`, `eq:last_euc`,
`main.tex:545-550, 706-790`): for pure states `x, ρ ∈ D_pure(ℂ^d)` with `r = r(x)` and
`‖x - ρ‖_tr ≤ ε ≤ 1 / d`,
`‖vec_r(x) - vec_r(ρ)‖₂ ≤ (1 / √⟨r|x|r⟩ + 1/2) ε + (1/4) ε² ≤ (√d + 1/2) ε + (1/4) ε²`. -/
theorem norm_vecAt_sub_le {d : ℕ} (hd : 0 < d) (x ρ : pureStates (Fin d)) {ε : ℝ}
    (htr : (x.1 - ρ.1).traceNorm ≤ ε) (hε_le : ε ≤ 1 / (d : ℝ)) :
    let r := dominantIndex hd x
    ‖vecAt hd r x - vecAt hd r ρ‖ ≤
      (1 / Real.sqrt (x.1 r r).re + 1 / 2) * ε + (1 / 4) * ε ^ 2 ∧
    (1 / Real.sqrt (x.1 r r).re + 1 / 2) * ε + (1 / 4) * ε ^ 2 ≤
      (Real.sqrt (d : ℝ) + 1 / 2) * ε + (1 / 4) * ε ^ 2 := by
  intro r
  have hε_nn : 0 ≤ ε := (Matrix.traceNorm_nonneg _).trans htr
  obtain ⟨w, hw, hxw⟩ := mem_pureStates_iff.mp x.2
  obtain ⟨u, hu, hρu⟩ := mem_pureStates_iff.mp ρ.2
  have htr_uw : (Cslib.Quantum.pureState u - Cslib.Quantum.pureState w).traceNorm ≤ ε := by
    rw [← Matrix.traceNorm_neg, neg_sub, hxw, hρu]
    exact htr
  -- Equation `eq:close_to_1` (`main.tex:711-719`).
  have hpure_id : (Cslib.Quantum.pureState u - Cslib.Quantum.pureState w).traceNorm =
      2 * Real.sqrt (1 - ‖inner ℂ u w‖ ^ 2) := traceNorm_pureState_sub hu hw
  have hinner_le_one : ‖inner ℂ u w‖ ≤ 1 := by
    calc
      ‖inner ℂ u w‖ ≤ ‖u‖ * ‖w‖ := norm_inner_le_norm u w
      _ = 1 := by rw [hu, hw, mul_one]
  have h1_sub_sq : 1 - ‖inner ℂ u w‖ ^ 2 ≤ (1 / 4) * ε ^ 2 := by
    have hsqrt_le : Real.sqrt (1 - ‖inner ℂ u w‖ ^ 2) ≤ ε / 2 := by linarith [hpure_id, htr_uw]
    have hnn : 0 ≤ 1 - ‖inner ℂ u w‖ ^ 2 := by nlinarith [norm_nonneg (inner ℂ u w)]
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (1 - ‖inner ℂ u w‖ ^ 2)]) hsqrt_le
    rw [Real.sq_sqrt hnn] at hsq
    linarith
  have h1_sub_norm : 1 - ‖inner ℂ u w‖ ≤ (1 / 4) * ε ^ 2 := by
    have : 1 - ‖inner ℂ u w‖ ≤ 1 - ‖inner ℂ u w‖ ^ 2 := by
      nlinarith [norm_nonneg (inner ℂ u w)]
    linarith
  -- Equation `eq:euc_from_tr` (`main.tex:724-731`).
  have heuc : ‖w - (inner ℂ u w) • u‖ ≤ (1 / 2) * ε := by
    have hsq : ‖w - (inner ℂ u w) • u‖ ^ 2 = 1 - ‖inner ℂ u w‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      let c := inner ℂ u w
      have hwu : inner ℂ w u = starRingEnd ℂ c := by simp [c]
      have h1 : inner ℂ (w - c • u) (w - c • u) =
          (‖w‖ : ℂ) ^ 2 - c * starRingEnd ℂ c - starRingEnd ℂ c * c +
            (starRingEnd ℂ c * c) * (‖u‖ : ℂ) ^ 2 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
          inner_smul_right, inner_smul_left, inner_self_eq_norm_sq_to_K,
          inner_self_eq_norm_sq_to_K, hwu]
        change (‖w‖ : ℂ) ^ 2 - c * starRingEnd ℂ c -
            (starRingEnd ℂ c * c - c * (starRingEnd ℂ c * (‖u‖ : ℂ) ^ 2)) = _
        ring
      rw [h1, hu, hw]
      have hcc : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hcc' : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hcc]
      rw [hcc, hcc']
      have hsimp : (1 : ℂ) ^ 2 - ((‖c‖ ^ 2 : ℝ) : ℂ) - ((‖c‖ ^ 2 : ℝ) : ℂ) +
          ((‖c‖ ^ 2 : ℝ) : ℂ) * (1 : ℂ) ^ 2 = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      simp only [Complex.ofReal_one]
      rw [hsimp]
      exact Complex.ofReal_re (1 - ‖c‖ ^ 2)
    have hsq_le : ‖w - (inner ℂ u w) • u‖ ^ 2 ≤ ((1 / 2) * ε) ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
  -- Equation `eq:ineq_midstep` (`main.tex:735`): `|w_r - ⟨u|w⟩ u_r| ≤ ε / 2`.
  have hmid : ‖w.ofLp r - (inner ℂ u w) * u.ofLp r‖ ≤ (1 / 2) * ε := by
    have hcoord : ‖(w - (inner ℂ u w) • u).ofLp r‖ ≤ ‖w - (inner ℂ u w) • u‖ :=
      PiLp.norm_apply_le (w - (inner ℂ u w) • u) r
    simpa [WithLp.ofLp_sub, WithLp.ofLp_smul] using hcoord.trans heuc
  -- Lower bounds on `|w_r|`, `|u_r|`, and `|⟨u|w⟩|` so all divisions are well-defined.
  have hwr_sq : (x.1 r r).re = ‖w.ofLp r‖ ^ 2 := by
    rw [← hxw, Cslib.Quantum.pureState_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hwr_ge : 1 / Real.sqrt (d : ℝ) ≤ ‖w.ofLp r‖ := by
    have hge := dominantIndex_spec hd x
    change (1 : ℝ) / (d : ℝ) ≤ (x.1 r r).re at hge
    rw [hwr_sq] at hge
    have h1 : (1 / Real.sqrt (d : ℝ)) ^ 2 ≤ ‖w.ofLp r‖ ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      exact hge
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h1
  have hwr_pos : 0 < ‖w.ofLp r‖ := lt_of_lt_of_le (by positivity) hwr_ge
  have hwr_ne : w.ofLp r ≠ 0 := norm_ne_zero_iff.mp hwr_pos.ne'
  have hε_le_one : ε ≤ 1 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hd1
    linarith
  have hinner_pos : 0 < ‖inner ℂ u w‖ := by
    have : (3 / 4 : ℝ) ≤ ‖inner ℂ u w‖ ^ 2 := by nlinarith
    have hpos_sq : 0 < ‖inner ℂ u w‖ ^ 2 := by linarith
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 ↦ by rw [← h0] at hpos_sq; norm_num at hpos_sq)
  have hinner_ne : inner ℂ u w ≠ 0 := norm_ne_zero_iff.mp hinner_pos.ne'
  have hur_pos : 0 < ‖u.ofLp r‖ := by
    -- `‖w_r‖ - ‖⟨u|w⟩‖ ‖u_r‖ ≤ ‖w_r - ⟨u|w⟩ u_r‖ ≤ ε/2 ≤ 1/(2d) < 1/√d ≤ ‖w_r‖`.
    have h1 : ‖w.ofLp r‖ - ‖inner ℂ u w‖ * ‖u.ofLp r‖ ≤ (1 / 2) * ε := by
      have := norm_sub_norm_le (w.ofLp r) ((inner ℂ u w) * u.ofLp r)
      rw [norm_mul] at this
      exact this.trans hmid
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hhalf_lt : (1 / 2) * ε < 1 / Real.sqrt (d : ℝ) := by
      have hsqd : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
        have h : Real.sqrt (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg d)]
          nlinarith
        exact (sq_le_sq₀ (Real.sqrt_nonneg _) (Nat.cast_nonneg d)).mp h
      have hdiv : 1 / (d : ℝ) ≤ 1 / Real.sqrt (d : ℝ) :=
        one_div_le_one_div_of_le (by positivity) hsqd
      have hpos_d : (0 : ℝ) < 1 / (d : ℝ) := by positivity
      linarith
    have hprod_pos : 0 < ‖inner ℂ u w‖ * ‖u.ofLp r‖ := by linarith
    exact pos_of_mul_pos_right hprod_pos (norm_nonneg _)
  have hur_ne : u.ofLp r ≠ 0 := norm_ne_zero_iff.mp hur_pos.ne'
  -- Equation `eq:scalart_close_st` (`main.tex:756-775`).
  let a : ℂ := inner ℂ u w
  let b : ℂ := u.ofLp r
  let c : ℂ := w.ofLp r
  let target : ℂ := (((‖b‖ : ℝ) : ℂ) / ((‖c‖ : ℝ) : ℂ)) * (c / b)
  have hscalar : ‖a - target‖ ≤ (1 / 4) * ε ^ 2 + ε / ‖c‖ := by
    let t1 : ℂ := a / (‖a‖ : ℂ)
    let t2 : ℂ := a * (((‖b‖ : ℝ) : ℂ) / ((‖c‖ : ℝ) : ℂ))
    have hsplit : a - target = (a - t1) + (t1 - t2) + (t2 - target) := by ring
    have h1 : ‖a - t1‖ ≤ (1 / 4) * ε ^ 2 := by
      have ha_ne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hinner_pos.ne'
      have hfac : a - t1 = (a / (‖a‖ : ℂ)) * ((‖a‖ - 1 : ℝ) : ℂ) := by
        dsimp only [t1]
        push_cast
        field_simp [ha_ne]
      rw [hfac, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hinner_pos, div_self hinner_pos.ne', one_mul,
        abs_of_nonpos (by linarith : ‖a‖ - 1 ≤ 0)]
      linarith
    have h2 : ‖t1 - t2‖ ≤ (1 / 2) * ε / ‖c‖ := by
      have ha_ne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hinner_pos.ne'
      have hc_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwr_pos.ne'
      have hfac : t1 - t2 = (a / (‖a‖ : ℂ)) * (((‖c‖ - ‖a‖ * ‖b‖ : ℝ) : ℂ) / (‖c‖ : ℂ)) := by
        dsimp only [t1, t2]
        push_cast
        field_simp [ha_ne, hc_ne]
      rw [hfac, norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hinner_pos, abs_of_pos hwr_pos, div_self hinner_pos.ne', one_mul]
      have hnum : |‖c‖ - ‖a‖ * ‖b‖| ≤ (1 / 2) * ε := by
        rw [← norm_mul]
        exact (abs_norm_sub_norm_le c (a * b)).trans hmid
      exact div_le_div_of_nonneg_right hnum hwr_pos.le
    have h3 : ‖t2 - target‖ ≤ (1 / 2) * ε / ‖c‖ := by
      have hb_ne : b ≠ 0 := hur_ne
      have hc_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwr_pos.ne'
      have hfac : t2 - target = ((((‖b‖ : ℝ) : ℂ) / (‖c‖ : ℂ)) / b) * (a * b - c) := by
        dsimp only [t2, target]
        field_simp [hb_ne, hc_ne]
      rw [hfac, norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hur_pos, abs_of_pos hwr_pos,
        div_div, mul_comm ‖c‖ ‖b‖, ← div_div, div_self hur_pos.ne', one_div,
        norm_sub_rev]
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hmid hwr_pos.le
    rw [hsplit]
    calc
      ‖(a - t1) + (t1 - t2) + (t2 - target)‖
          ≤ ‖a - t1‖ + ‖t1 - t2‖ + ‖t2 - target‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (1 / 4) * ε ^ 2 + (1 / 2) * ε / ‖c‖ + (1 / 2) * ε / ‖c‖ := by linarith
      _ = (1 / 4) * ε ^ 2 + ε / ‖c‖ := by ring
  -- Equation `eq:last_euc` (`main.tex:779-789`).
  have hx_eq : x = ⟨Cslib.Quantum.pureState w, pureState_mem_pureStates hw⟩ := Subtype.ext hxw.symm
  have hρ_eq : ρ = ⟨Cslib.Quantum.pureState u, pureState_mem_pureStates hu⟩ := Subtype.ext hρu.symm
  have hvec_x : vecAt hd r x = ((‖c‖ : ℂ) / c) • w := by
    rw [hx_eq]; exact vecAt_pureState_of_ne_zero hd r hw hwr_ne
  have hvec_ρ : vecAt hd r ρ = ((‖b‖ : ℂ) / b) • u := by
    rw [hρ_eq]; exact vecAt_pureState_of_ne_zero hd r hu hur_ne
  have hphase_norm : ‖c / (‖c‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwr_pos, div_self hwr_pos.ne']
  have hrot : ‖vecAt hd r x - vecAt hd r ρ‖ = ‖w - target • u‖ := by
    rw [hvec_x, hvec_ρ]
    have hmul : (c / (‖c‖ : ℂ)) • (((‖c‖ : ℂ) / c) • w - ((‖b‖ : ℂ) / b) • u) =
        w - target • u := by
      rw [smul_sub, smul_smul, smul_smul]
      have h1 : (c / (‖c‖ : ℂ)) * ((‖c‖ : ℂ) / c) = 1 := by
        have hcr_ne : c ≠ 0 := hwr_ne
        have hc_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwr_pos.ne'
        field_simp [hcr_ne, hc_ne]
      have h2 : (c / (‖c‖ : ℂ)) * ((‖b‖ : ℂ) / b) = target := by
        dsimp only [target]
        ring
      rw [h1, one_smul, h2]
    rw [← hmul, norm_smul, hphase_norm, one_mul]
  have hsqrt_xr : Real.sqrt (x.1 r r).re = ‖c‖ := by
    rw [hwr_sq, Real.sqrt_sq (norm_nonneg _)]
  have hbound1 : ‖vecAt hd r x - vecAt hd r ρ‖ ≤
      (1 / Real.sqrt (x.1 r r).re + 1 / 2) * ε + (1 / 4) * ε ^ 2 := by
    rw [hrot, hsqrt_xr]
    have hsplit : w - target • u = (w - a • u) + (a - target) • u := by
      rw [sub_smul]; abel
    rw [hsplit]
    calc
      ‖(w - a • u) + (a - target) • u‖ ≤ ‖w - a • u‖ + ‖(a - target) • u‖ := norm_add_le _ _
      _ = ‖w - a • u‖ + ‖a - target‖ := by rw [norm_smul, hu, mul_one]
      _ ≤ (1 / 2) * ε + ((1 / 4) * ε ^ 2 + ε / ‖c‖) := add_le_add heuc hscalar
      _ = (1 / ‖c‖ + 1 / 2) * ε + (1 / 4) * ε ^ 2 := by ring
  refine ⟨hbound1, ?_⟩
  have hinv_le : 1 / Real.sqrt (x.1 r r).re ≤ Real.sqrt (d : ℝ) := by
    rw [hsqrt_xr]
    have h := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 / Real.sqrt (d : ℝ)) hwr_ge
    simpa [one_div_one_div] using h
  gcongr

/-- **Theorem 3 (`main.tex:700-702`)**: Any trace-norm pure-state tomography algorithm (`eq:tom_tr`)
satisfies relaxed vector tomography (`def_sttom2`) with the chart family `vecAt` and rule
`dominantIndex`, achieving the explicit error bound `eq:not_inf` (`main.tex:797-801`). -/
noncomputable def TraceNormTomography.toRelaxedVectorTomography {d : ℕ} (hd : 0 < d)
    (T : TraceNormTomography (Fin d)) :
    RelaxedVectorTomography (Fin d) (Fin d) (fun i ↦ vecAt hd i) (dominantIndex hd) := by
  classical
  have hev : ∀ᶠ N : ℕ in atTop, T.epsTr N ≤ 1 / (d : ℝ) :=
    T.tendsto_epsTr.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1 / (d : ℝ)))
  let N₀ : ℕ := (Filter.eventually_atTop.mp hev).choose
  have hN₀ : ∀ N ≥ N₀, T.epsTr N ≤ 1 / (d : ℝ) := (Filter.eventually_atTop.mp hev).choose_spec
  let epsVec : ℕ → ℝ := fun N ↦
    if N < N₀ then 2
    else (Real.sqrt (d : ℝ) + 1 / 2) * T.epsTr N + (1 / 4) * (T.epsTr N) ^ 2
  have htend_eps : Tendsto epsVec atTop (𝓝 0) := by
    have hpoly : Tendsto (fun N ↦ (Real.sqrt (d : ℝ) + 1 / 2) * T.epsTr N +
        (1 / 4) * (T.epsTr N) ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun N ↦ (T.epsTr N) ^ 2) atTop (𝓝 0) := by
        simpa using T.tendsto_epsTr.pow 2
      simpa using (tendsto_const_nhds.mul T.tendsto_epsTr).add (tendsto_const_nhds.mul hsq)
    refine hpoly.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    simp [epsVec, not_lt.mpr hN]
  refine {
    Outcome := T.Outcome
    fintypeOutcome := T.fintypeOutcome
    decEqOutcome := T.decEqOutcome
    estimate := T.estimate
    meas := T.meas
    eps := epsVec
    delta := T.deltaTr
    tendsto_eps := htend_eps
    tendsto_delta := T.tendsto_deltaTr
    guarantee := fun N ρ ↦ ?_
  }
  let := T.fintypeOutcome N
  have hρN : Cslib.Quantum.IsDensityMatrix (kronPow N ρ.1) :=
    isDensityMatrix_kronPow N (isDensityMatrix_of_mem_pureStates ρ.2)
  have hp_nn : ∀ x : T.Outcome N, 0 ≤ (T.meas N).densityProb (kronPow N ρ.1) x :=
    fun x ↦ (T.meas N).densityProb_nonneg hρN.posSemidef x
  refine (T.guarantee N ρ).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  by_cases hgood : ((T.estimate N x).1 - ρ.1).traceNorm ≤ T.epsTr N
  · simp only [hgood, ↓reduceIte]
    have hvec_le : ‖vecAt hd (dominantIndex hd (T.estimate N x)) (T.estimate N x) -
        vecAt hd (dominantIndex hd (T.estimate N x)) ρ‖ ≤ epsVec N := by
      by_cases hlt : N < N₀
      · simp only [epsVec, hlt, ↓reduceIte]
        calc
          ‖vecAt hd _ (T.estimate N x) - vecAt hd _ ρ‖
              ≤ ‖vecAt hd _ (T.estimate N x)‖ + ‖vecAt hd _ ρ‖ := norm_sub_le _ _
          _ = 1 + 1 := by
            rw [(isVecMap_vecAt hd _).norm_eq_one, (isVecMap_vecAt hd _).norm_eq_one]
          _ = 2 := by norm_num
      · simp only [epsVec, hlt, ↓reduceIte]
        have h := norm_vecAt_sub_le hd (T.estimate N x) ρ hgood (hN₀ N (not_lt.mp hlt))
        exact h.1.trans h.2
    simp only [hvec_le, ↓reduceIte, le_refl]
  · simp only [hgood, ↓reduceIte]
    split_ifs
    · exact hp_nn x
    · exact le_rfl

end RelaxedTomography

end Papers.arxiv_2111_02391

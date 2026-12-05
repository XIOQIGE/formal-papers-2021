module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyal Amir Awan, Renato L. G. Cavalcante,
   Zoran Utkovski, Slawomir Stanczak, "Set-Theoretic Learning for Detection in Cell-Less C-RAN
   Systems", arXiv:2103.11456 (v1), https://arxiv.org/abs/2103.11456. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cell-Less C-RAN Uplink System Model and Detect-and-Forward Decision Rule

Formalizes the real-valued multi-antenna uplink signal model and the central-unit maximum
likelihood (ML) log-likelihood-ratio decision rule for binary phase-shift keying (BPSK) in a
cell-less cloud radio access network (C-RAN) with $R$ remote radio heads (RRHs), $M$ receive
antennas per RRH, and $K$ single-antenna user devices.

## Main declarations

- `Papers.arxiv_2103_11456.IsBpskSymbol`: predicate asserting that a real modulation symbol lies
  in $\{+1, -1\}$.
- `Papers.arxiv_2103_11456.bpskSgn`: threshold sign decision function returning `+1` on `[0, ∞)`
  and `-1` on `(-∞, 0)`.
- `Papers.arxiv_2103_11456.complexVecToRealVec` and
  `Papers.arxiv_2103_11456.complexVecToRealVec_norm`: `ℝ`-linear isometric equivalence between
  `EuclideanSpace ℂ (Fin M)` and `EuclideanSpace ℝ (Fin (2 * M))` splitting real and imaginary
  components.
- `Papers.arxiv_2103_11456.uplinkReceivedSignal`: real-valued `2M`-dimensional received vector
  `\mathbf{r}^l(t) = \sum_{k=1}^K \sqrt{p_k}\, b_k(t)\, \mathbf{s}_k^l(t) + \mathbf{n}^l(t)` at
  RRH `l`.
- `Papers.arxiv_2103_11456.uplinkReceivedSignal_eq_desired_add_interference_add_noise`:
  decomposition of `\mathbf{r}^l(t)` into desired device signal, multi-user interference, and
  additive noise.
- `Papers.arxiv_2103_11456.trainingFilterResponses` and
  `Papers.arxiv_2103_11456.mem_trainingFilterResponses_iff`: finite set of trained filter
  responses `\{f(\mathbf{r}(t)) \mid b(t) = \mathrm{sym},\, 0 \le t < T_t\}` extracted over the
  training window.
- `Papers.arxiv_2103_11456.localLikelihoodPos`, `Papers.arxiv_2103_11456.localLikelihoodNeg`:
  local posterior likelihood evaluations `\mathcal{L}_l(\pm 1; \mathbf{r}^l(t))` produced by
  applying a detection filter `f_l : \mathbb{R}^{2M} \to \mathbb{R}` and likelihood estimators
  `\varphi^l(\cdot \mid \pm 1)`.
- `Papers.arxiv_2103_11456.centralUnitLogLikelihoodRatio`: aggregate log-likelihood ratio
  `\sum_{l=1}^R \log(\mathcal{L}_l(+1; \mathbf{r}^l(t)) / \mathcal{L}_l(-1; \mathbf{r}^l(t)))`.
- `Papers.arxiv_2103_11456.centralUnitMlDecision`: central-unit ML symbol estimate
  `\hat{b}(t) = \mathrm{sgn}(\sum_{l=1}^R \log(\mathcal{L}_l(+1; \mathbf{r}^l(t)) /
  \mathcal{L}_l(-1; \mathbf{r}^l(t))))`.
- `Papers.arxiv_2103_11456.centralUnitMlDecision_eq_one_iff_prod_ge` and
  `Papers.arxiv_2103_11456.centralUnitMlDecision_eq_neg_one_iff_prod_lt`: equivalence between
  the summed log-likelihood ratio threshold test and direct product-of-likelihoods comparison
  when all local likelihoods are strictly positive.
- `Papers.arxiv_2103_11456.centralUnitMlDecision_single_rrh_eq_one_iff`: specialization to a
  single RRH (`R = 1`) with normalized posterior likelihoods
  `\mathcal{L}_0(+1; \mathbf{r}^0) + \mathcal{L}_0(-1; \mathbf{r}^0) = 1`, showing
  `\hat{b} = +1 \iff \mathcal{L}_0(+1; \mathbf{r}^0) \ge 1/2`.
- `Papers.arxiv_2103_11456.exists_systemModel_mlDecision_witness`: concrete non-degenerate
  multi-RRH (`R = 2`, `M = 2`, `K = 2`, `T_t = 2`) C-RAN uplink and central-unit ML decision
  witness with positive transmit powers, full BPSK symbol alphabet coverage, nonzero channel
  signatures and noise, nonempty training filter response sets, strictly positive local likelihoods,
  and `+1` central-unit decision.

## Source correspondence

Anchored to `daniyal_globalSip_two.tex` (`arXiv:2103.11456v1`):

- ``, ``:
  `Papers.arxiv_2103_11456.IsBpskSymbol`,
  `Papers.arxiv_2103_11456.complexVecToRealVec`,
  `Papers.arxiv_2103_11456.complexVecToRealVec_norm`,
  `Papers.arxiv_2103_11456.uplinkReceivedSignal`,
  `Papers.arxiv_2103_11456.uplinkReceivedSignal_eq_desired_add_interference_add_noise`.
- ``, ``,
  ``:
  `Papers.arxiv_2103_11456.bpskSgn`,
  `Papers.arxiv_2103_11456.trainingFilterResponses`,
  `Papers.arxiv_2103_11456.mem_trainingFilterResponses_iff`,
  `Papers.arxiv_2103_11456.localLikelihoodPos`,
  `Papers.arxiv_2103_11456.localLikelihoodNeg`,
  `Papers.arxiv_2103_11456.centralUnitLogLikelihoodRatio`,
  `Papers.arxiv_2103_11456.centralUnitMlDecision`,
  `Papers.arxiv_2103_11456.centralUnitMlDecision_eq_one_iff_prod_ge`,
  `Papers.arxiv_2103_11456.centralUnitMlDecision_eq_neg_one_iff_prod_lt`,
  `Papers.arxiv_2103_11456.centralUnitMlDecision_single_rrh_eq_one_iff`,
  `Papers.arxiv_2103_11456.exists_systemModel_mlDecision_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_11456

open Real

/-! ### BPSK Symbols and Threshold Sign Convention -/

/-- A real number `b : ℝ` is a valid BPSK modulation symbol if `b = 1` or `b = -1`. -/
def IsBpskSymbol (b : ℝ) : Prop :=
  b = 1 ∨ b = -1

/-- Definitional unfolding for `IsBpskSymbol`. -/
theorem isBpskSymbol_def (b : ℝ) : IsBpskSymbol b = (b = 1 ∨ b = -1) :=
  rfl

/-- Characterization of `IsBpskSymbol`. -/
@[simp, grind =]
theorem isBpskSymbol_iff {b : ℝ} : IsBpskSymbol b ↔ b = 1 ∨ b = -1 :=
  Iff.rfl

/-- Squaring a BPSK symbol yields `1`. -/
theorem IsBpskSymbol.sq_eq_one {b : ℝ} (hb : IsBpskSymbol b) : b ^ 2 = 1 := by
  rcases hb with rfl | rfl <;> norm_num

/-- Threshold sign decision function taking `+1` when `0 ≤ x` and `-1` when `x < 0`. -/
noncomputable def bpskSgn (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

/-- Definitional unfolding for `bpskSgn`. -/
theorem bpskSgn_def (x : ℝ) : bpskSgn x = if 0 ≤ x then 1 else -1 :=
  rfl

/-- `bpskSgn x = 1` whenever `0 ≤ x`. -/
@[simp]
theorem bpskSgn_of_nonneg {x : ℝ} (hx : 0 ≤ x) : bpskSgn x = 1 :=
  ite_eq_left hx

/-- `bpskSgn x = -1` whenever `x < 0`. -/
@[simp]
theorem bpskSgn_of_neg {x : ℝ} (hx : x < 0) : bpskSgn x = -1 :=
  ite_eq_right (not_le.mpr hx)

/-- Every output of `bpskSgn` is a valid BPSK symbol in `{+1, -1}`. -/
theorem isBpskSymbol_bpskSgn (x : ℝ) : IsBpskSymbol (bpskSgn x) := by
  by_cases hx : 0 ≤ x
  · exact Or.inl (bpskSgn_of_nonneg hx)
  · exact Or.inr (bpskSgn_of_neg (not_le.mp hx))

/-- `bpskSgn x = 1` if and only if `0 ≤ x`. -/
@[simp, grind =]
theorem bpskSgn_eq_one_iff {x : ℝ} : bpskSgn x = 1 ↔ 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · simp [hx]
  · have hlt : x < 0 := not_le.mp hx
    simp only [bpskSgn_of_neg hlt, hx, iff_false]
    norm_num

/-- `bpskSgn x = -1` if and only if `x < 0`. -/
@[simp, grind =]
theorem bpskSgn_eq_neg_one_iff {x : ℝ} : bpskSgn x = -1 ↔ x < 0 := by
  by_cases hx : 0 ≤ x
  · have hnotlt : ¬x < 0 := not_lt.mpr hx
    simp only [bpskSgn_of_nonneg hx, hnotlt, iff_false]
    norm_num
  · have hlt : x < 0 := not_le.mp hx
    simp [hlt]

/-! ### Complex-to-Real Vector Isometric Bijection -/

/-- Canonical `ℝ`-linear isometric equivalence between `EuclideanSpace ℂ (Fin M)` and
`EuclideanSpace ℝ (Fin (2 * M))` stacking real parts followed by imaginary parts. -/
noncomputable def complexVecToRealVec (M : ℕ) :
    EuclideanSpace ℂ (Fin M) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * M)) where
  toFun z := WithLp.toLp 2
    (Fin.append (fun i ↦ (z i).re) (fun i ↦ (z i).im) ∘ finCongr (two_mul M))
  invFun v := WithLp.toLp 2 fun i ↦
    ⟨v (finCongr (two_mul M).symm (Fin.castAdd M i)),
      v (finCongr (two_mul M).symm (Fin.natAdd M i))⟩
  left_inv z := by
    ext i
    simp [-Fin.natAdd_eq_addNat]
  right_inv v := by
    ext k
    simp only [Function.comp_apply]
    obtain ⟨j, rfl⟩ := (finCongr (two_mul M)).symm.surjective k
    simp only [Equiv.apply_symm_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j <;> simp [-Fin.natAdd_eq_addNat]
  map_add' x y := by
    ext k
    simp only [Function.comp_apply]
    obtain ⟨j, rfl⟩ := (finCongr (two_mul M)).symm.surjective k
    simp only [Equiv.apply_symm_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j <;> simp [-Fin.natAdd_eq_addNat]
  map_smul' c x := by
    ext k
    simp only [RingHom.id_apply, Function.comp_apply]
    obtain ⟨j, rfl⟩ := (finCongr (two_mul M)).symm.surjective k
    simp only [Equiv.apply_symm_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j <;> simp [-Fin.natAdd_eq_addNat]
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Function.comp_apply]
    rw [Fintype.sum_equiv (finCongr (two_mul M)) _
      (fun j ↦ ‖Fin.append (fun i ↦ (z i).re) (fun i ↦ (z i).im) j‖ ^ 2) fun _ ↦ rfl,
      Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Real.norm_eq_abs, sq_abs,
      Complex.sq_norm, Complex.normSq_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Evaluation of `complexVecToRealVec` on the first `M` (real-part) coordinates. -/
@[simp]
theorem complexVecToRealVec_apply_castAdd (M : ℕ) (z : EuclideanSpace ℂ (Fin M)) (i : Fin M) :
    complexVecToRealVec M z (finCongr (two_mul M).symm (Fin.castAdd M i)) = (z i).re := by
  simp [complexVecToRealVec]

/-- Evaluation of `complexVecToRealVec` on the last `M` (imaginary-part) coordinates. -/
@[simp]
theorem complexVecToRealVec_apply_natAdd (M : ℕ) (z : EuclideanSpace ℂ (Fin M)) (i : Fin M) :
    complexVecToRealVec M z (finCongr (two_mul M).symm (Fin.natAdd M i)) = (z i).im := by
  simp [complexVecToRealVec, -Fin.natAdd_eq_addNat]

/-- Coordinate formula for the inverse of `complexVecToRealVec`. -/
@[simp]
theorem complexVecToRealVec_symm_apply (M : ℕ) (v : EuclideanSpace ℝ (Fin (2 * M))) (i : Fin M) :
    (complexVecToRealVec M).symm v i =
      ⟨v (finCongr (two_mul M).symm (Fin.castAdd M i)),
        v (finCongr (two_mul M).symm (Fin.natAdd M i))⟩ :=
  rfl

/-- `complexVecToRealVec` preserves Euclidean norms. -/
theorem complexVecToRealVec_norm (M : ℕ) (z : EuclideanSpace ℂ (Fin M)) :
    ‖complexVecToRealVec M z‖ = ‖z‖ :=
  (complexVecToRealVec M).norm_map z

/-! ### Real-Valued Uplink Signal Model and Training Sample Extraction -/

/-- Real-valued uplink received signal vector in `ℝ^{2M}` at RRH `l` and symbol time `t`,
modeled as `∑ k, √(p k) * b k t • s l k t + n l t`. -/
noncomputable def uplinkReceivedSignal {R M K : ℕ}
    (p : Fin K → ℝ) (b : Fin K → ℕ → ℝ)
    (s : Fin R → Fin K → ℕ → EuclideanSpace ℝ (Fin (2 * M)))
    (n : Fin R → ℕ → EuclideanSpace ℝ (Fin (2 * M)))
    (l : Fin R) (t : ℕ) : EuclideanSpace ℝ (Fin (2 * M)) :=
  ∑ k : Fin K, (Real.sqrt (p k) * b k t) • s l k t + n l t

/-- Definitional unfolding for `uplinkReceivedSignal`. -/
theorem uplinkReceivedSignal_def {R M K : ℕ}
    (p : Fin K → ℝ) (b : Fin K → ℕ → ℝ)
    (s : Fin R → Fin K → ℕ → EuclideanSpace ℝ (Fin (2 * M)))
    (n : Fin R → ℕ → EuclideanSpace ℝ (Fin (2 * M)))
    (l : Fin R) (t : ℕ) :
    uplinkReceivedSignal p b s n l t =
      ∑ k : Fin K, (Real.sqrt (p k) * b k t) • s l k t + n l t :=
  rfl

/-- Signal-plus-interference-plus-noise decomposition of `uplinkReceivedSignal` isolating a
target device `k₀ : Fin K` from the remaining `K - 1` interfering devices. -/
theorem uplinkReceivedSignal_eq_desired_add_interference_add_noise {R M K : ℕ}
    (p : Fin K → ℝ) (b : Fin K → ℕ → ℝ)
    (s : Fin R → Fin K → ℕ → EuclideanSpace ℝ (Fin (2 * M)))
    (n : Fin R → ℕ → EuclideanSpace ℝ (Fin (2 * M)))
    (l : Fin R) (t : ℕ) (k₀ : Fin K) :
    uplinkReceivedSignal p b s n l t =
      (Real.sqrt (p k₀) * b k₀ t) • s l k₀ t +
        (∑ k ∈ Finset.univ.erase k₀, (Real.sqrt (p k) * b k t) • s l k t) + n l t := by
  rw [uplinkReceivedSignal_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]

/-- When all devices have zero transmit power, `uplinkReceivedSignal` reduces to additive noise. -/
theorem uplinkReceivedSignal_of_zero_power {R M K : ℕ}
    (b : Fin K → ℕ → ℝ)
    (s : Fin R → Fin K → ℕ → EuclideanSpace ℝ (Fin (2 * M)))
    (n : Fin R → ℕ → EuclideanSpace ℝ (Fin (2 * M)))
    (l : Fin R) (t : ℕ) :
    uplinkReceivedSignal (fun _ ↦ 0) b s n l t = n l t := by
  simp [uplinkReceivedSignal_def]

/-- Finite sample set `𝒟_X := {f(r(t)) | b(t) = sym, t ∈ {0, ..., Tt - 1}}` of filter responses
corresponding to training symbol `sym` over a training window of length `Tt`. -/
noncomputable def trainingFilterResponses {M : ℕ} (Tt : ℕ)
    (f : EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (r : ℕ → EuclideanSpace ℝ (Fin (2 * M)))
    (b : ℕ → ℝ) (sym : ℝ) : Finset ℝ :=
  by classical exact
  ((Finset.range Tt).filter fun t ↦ b t = sym).image fun t ↦ f (r t)

/-- Membership characterization for `trainingFilterResponses`. -/
@[simp]
theorem mem_trainingFilterResponses_iff {M : ℕ} {Tt : ℕ}
    {f : EuclideanSpace ℝ (Fin (2 * M)) → ℝ}
    {r : ℕ → EuclideanSpace ℝ (Fin (2 * M))}
    {b : ℕ → ℝ} {sym y : ℝ} :
    y ∈ trainingFilterResponses Tt f r b sym ↔
      ∃ t < Tt, b t = sym ∧ f (r t) = y := by
  simp [trainingFilterResponses, and_assoc]

/-! ### Detect-and-Forward Likelihood Evaluation and Central Unit ML Rule -/

/-- Local positive-hypothesis likelihood value `ℒ_l(+1; r^l(t)) := φ^l(f_l(r^l(t)) | +1)`
computed at RRH `l` from filter `f_l` and positive-symbol likelihood function `φPos l`. -/
def localLikelihoodPos {M : ℕ}
    (f : EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (φPos : ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin (2 * M))) : ℝ :=
  φPos (f r)

/-- Definitional unfolding for `localLikelihoodPos`. -/
theorem localLikelihoodPos_def {M : ℕ}
    (f : EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (φPos : ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin (2 * M))) :
    localLikelihoodPos f φPos r = φPos (f r) :=
  rfl

/-- Local negative-hypothesis likelihood value `ℒ_l(-1; r^l(t)) := φ^l(f_l(r^l(t)) | -1)`
computed at RRH `l` from filter `f_l` and negative-symbol likelihood function `φNeg l`. -/
def localLikelihoodNeg {M : ℕ}
    (f : EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (φNeg : ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin (2 * M))) : ℝ :=
  φNeg (f r)

/-- Definitional unfolding for `localLikelihoodNeg`. -/
theorem localLikelihoodNeg_def {M : ℕ}
    (f : EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (φNeg : ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin (2 * M))) :
    localLikelihoodNeg f φNeg r = φNeg (f r) :=
  rfl

/-- Aggregate central-unit log-likelihood ratio
`∑_{l : Fin R} log (ℒ_l(+1; r^l(t)) / ℒ_l(-1; r^l(t)))` summed across all `R` RRHs. -/
noncomputable def centralUnitLogLikelihoodRatio {R M : ℕ}
    (f : Fin R → EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (φPos φNeg : Fin R → ℝ → ℝ)
    (r : Fin R → EuclideanSpace ℝ (Fin (2 * M))) : ℝ :=
  ∑ l : Fin R, Real.log
    (localLikelihoodPos (f l) (φPos l) (r l) / localLikelihoodNeg (f l) (φNeg l) (r l))

/-- Definitional unfolding for `centralUnitLogLikelihoodRatio`. -/
theorem centralUnitLogLikelihoodRatio_def {R M : ℕ}
    (f : Fin R → EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (φPos φNeg : Fin R → ℝ → ℝ)
    (r : Fin R → EuclideanSpace ℝ (Fin (2 * M))) :
    centralUnitLogLikelihoodRatio f φPos φNeg r =
      ∑ l : Fin R, Real.log
        (localLikelihoodPos (f l) (φPos l) (r l) / localLikelihoodNeg (f l) (φNeg l) (r l)) :=
  rfl

/-- Central-unit maximum likelihood BPSK symbol estimate
`b̂(t) = sgn(∑_{l : Fin R} log (ℒ_l(+1; r^l(t)) / ℒ_l(-1; r^l(t))))`. -/
noncomputable def centralUnitMlDecision {R M : ℕ}
    (f : Fin R → EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (φPos φNeg : Fin R → ℝ → ℝ)
    (r : Fin R → EuclideanSpace ℝ (Fin (2 * M))) : ℝ :=
  bpskSgn (centralUnitLogLikelihoodRatio f φPos φNeg r)

/-- Definitional unfolding for `centralUnitMlDecision`. -/
theorem centralUnitMlDecision_def {R M : ℕ}
    (f : Fin R → EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (φPos φNeg : Fin R → ℝ → ℝ)
    (r : Fin R → EuclideanSpace ℝ (Fin (2 * M))) :
    centralUnitMlDecision f φPos φNeg r =
      bpskSgn (centralUnitLogLikelihoodRatio f φPos φNeg r) :=
  rfl

/-- Every output of `centralUnitMlDecision` lies in `{+1, -1}`. -/
theorem isBpskSymbol_centralUnitMlDecision {R M : ℕ}
    (f : Fin R → EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (φPos φNeg : Fin R → ℝ → ℝ)
    (r : Fin R → EuclideanSpace ℝ (Fin (2 * M))) :
    IsBpskSymbol (centralUnitMlDecision f φPos φNeg r) :=
  isBpskSymbol_bpskSgn _

/-- When all local likelihood values `ℒ_l(+1; r^l)` and `ℒ_l(-1; r^l)` are strictly positive,
the central-unit log-likelihood ratio equals the logarithm of the ratio of joint likelihood
products across all `R` RRHs. -/
theorem centralUnitLogLikelihoodRatio_eq_log_prod_div_prod {R M : ℕ}
    (f : Fin R → EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (φPos φNeg : Fin R → ℝ → ℝ)
    (r : Fin R → EuclideanSpace ℝ (Fin (2 * M)))
    (hPos : ∀ l : Fin R, 0 < localLikelihoodPos (f l) (φPos l) (r l))
    (hNeg : ∀ l : Fin R, 0 < localLikelihoodNeg (f l) (φNeg l) (r l)) :
    centralUnitLogLikelihoodRatio f φPos φNeg r =
      Real.log
        ((∏ l : Fin R, localLikelihoodPos (f l) (φPos l) (r l)) /
          (∏ l : Fin R, localLikelihoodNeg (f l) (φNeg l) (r l))) := by
  rw [centralUnitLogLikelihoodRatio_def]
  have h1 :
      ∑ l : Fin R, Real.log
        (localLikelihoodPos (f l) (φPos l) (r l) / localLikelihoodNeg (f l) (φNeg l) (r l)) =
      ∑ l : Fin R,
        (Real.log (localLikelihoodPos (f l) (φPos l) (r l)) -
          Real.log (localLikelihoodNeg (f l) (φNeg l) (r l))) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact Real.log_div (hPos l).ne' (hNeg l).ne'
  have hprodPos : 0 < ∏ l : Fin R, localLikelihoodPos (f l) (φPos l) (r l) :=
    Finset.prod_pos fun l _ ↦ hPos l
  have hprodNeg : 0 < ∏ l : Fin R, localLikelihoodNeg (f l) (φNeg l) (r l) :=
    Finset.prod_pos fun l _ ↦ hNeg l
  rw [h1, Finset.sum_sub_distrib,
    ← Real.log_prod fun l _ ↦ (hPos l).ne',
    ← Real.log_prod fun l _ ↦ (hNeg l).ne',
    ← Real.log_div hprodPos.ne' hprodNeg.ne']

/-- Under strictly positive local likelihoods across all `R` RRHs, `centralUnitMlDecision` selects
`+1` if and only if the joint positive likelihood product `∏ l, ℒ_l(+1; r^l)` is at least the
joint negative likelihood product `∏ l, ℒ_l(-1; r^l)`. -/
theorem centralUnitMlDecision_eq_one_iff_prod_ge {R M : ℕ}
    (f : Fin R → EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (φPos φNeg : Fin R → ℝ → ℝ)
    (r : Fin R → EuclideanSpace ℝ (Fin (2 * M)))
    (hPos : ∀ l : Fin R, 0 < localLikelihoodPos (f l) (φPos l) (r l))
    (hNeg : ∀ l : Fin R, 0 < localLikelihoodNeg (f l) (φNeg l) (r l)) :
    centralUnitMlDecision f φPos φNeg r = 1 ↔
      ∏ l : Fin R, localLikelihoodNeg (f l) (φNeg l) (r l) ≤
        ∏ l : Fin R, localLikelihoodPos (f l) (φPos l) (r l) := by
  have hprodPos : 0 < ∏ l : Fin R, localLikelihoodPos (f l) (φPos l) (r l) :=
    Finset.prod_pos fun l _ ↦ hPos l
  have hprodNeg : 0 < ∏ l : Fin R, localLikelihoodNeg (f l) (φNeg l) (r l) :=
    Finset.prod_pos fun l _ ↦ hNeg l
  rw [centralUnitMlDecision_def, bpskSgn_eq_one_iff,
    centralUnitLogLikelihoodRatio_eq_log_prod_div_prod f φPos φNeg r hPos hNeg,
    Real.log_nonneg_iff (div_pos hprodPos hprodNeg), one_le_div hprodNeg]

/-- Under strictly positive local likelihoods across all `R` RRHs, `centralUnitMlDecision` selects
`-1` if and only if `∏ l, ℒ_l(+1; r^l) < ∏ l, ℒ_l(-1; r^l)`. -/
theorem centralUnitMlDecision_eq_neg_one_iff_prod_lt {R M : ℕ}
    (f : Fin R → EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (φPos φNeg : Fin R → ℝ → ℝ)
    (r : Fin R → EuclideanSpace ℝ (Fin (2 * M)))
    (hPos : ∀ l : Fin R, 0 < localLikelihoodPos (f l) (φPos l) (r l))
    (hNeg : ∀ l : Fin R, 0 < localLikelihoodNeg (f l) (φNeg l) (r l)) :
    centralUnitMlDecision f φPos φNeg r = -1 ↔
      ∏ l : Fin R, localLikelihoodPos (f l) (φPos l) (r l) <
        ∏ l : Fin R, localLikelihoodNeg (f l) (φNeg l) (r l) := by
  have hprodPos : 0 < ∏ l : Fin R, localLikelihoodPos (f l) (φPos l) (r l) :=
    Finset.prod_pos fun l _ ↦ hPos l
  have hprodNeg : 0 < ∏ l : Fin R, localLikelihoodNeg (f l) (φNeg l) (r l) :=
    Finset.prod_pos fun l _ ↦ hNeg l
  rw [centralUnitMlDecision_def, bpskSgn_eq_neg_one_iff,
    centralUnitLogLikelihoodRatio_eq_log_prod_div_prod f φPos φNeg r hPos hNeg,
    Real.log_neg_iff (div_pos hprodPos hprodNeg), div_lt_one hprodNeg]

/-- In the single-RRH case (`R = 1`) with normalized posterior likelihoods
`ℒ_0(+1; r^0) + ℒ_0(-1; r^0) = 1`, the central-unit ML rule outputs `+1` if and only if
`1 / 2 ≤ ℒ_0(+1; r^0)`. -/
theorem centralUnitMlDecision_single_rrh_eq_one_iff {M : ℕ}
    (f : Fin 1 → EuclideanSpace ℝ (Fin (2 * M)) → ℝ)
    (φPos φNeg : Fin 1 → ℝ → ℝ)
    (r : Fin 1 → EuclideanSpace ℝ (Fin (2 * M)))
    (hPos : 0 < localLikelihoodPos (f 0) (φPos 0) (r 0))
    (hNeg : 0 < localLikelihoodNeg (f 0) (φNeg 0) (r 0))
    (hSum : localLikelihoodPos (f 0) (φPos 0) (r 0) +
      localLikelihoodNeg (f 0) (φNeg 0) (r 0) = 1) :
    centralUnitMlDecision f φPos φNeg r = 1 ↔
      (1 / 2 : ℝ) ≤ localLikelihoodPos (f 0) (φPos 0) (r 0) := by
  rw [centralUnitMlDecision_eq_one_iff_prod_ge f φPos φNeg r
    (Fin.forall_fin_one.mpr hPos) (Fin.forall_fin_one.mpr hNeg)]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  constructor <;> intro h <;> linarith

/-! ### Joint Non-Vacuity Witness for Uplink Model and ML Decision Rule -/

/-- Joint non-vacuity witness for the multi-RRH C-RAN uplink signal model, training filter response
sets, local likelihood evaluations, and central-unit ML decision rule (`R = 2`, `M = 2`, `K = 2`,
`Tt = 2`). -/
theorem exists_systemModel_mlDecision_witness :
    ∃ (p : Fin 2 → ℝ) (b : Fin 2 → ℕ → ℝ)
      (s : Fin 2 → Fin 2 → ℕ → EuclideanSpace ℝ (Fin (2 * 2)))
      (n : Fin 2 → ℕ → EuclideanSpace ℝ (Fin (2 * 2)))
      (f : Fin 2 → EuclideanSpace ℝ (Fin (2 * 2)) → ℝ)
      (φPos φNeg : Fin 2 → ℝ → ℝ)
      (r : Fin 2 → EuclideanSpace ℝ (Fin (2 * 2))),
      p 0 = 1 ∧
      p 1 = 2 ∧
      (∀ k : Fin 2, ∀ t : ℕ, IsBpskSymbol (b k t)) ∧
      (∃ k t, b k t = 1) ∧
      (∃ k t, b k t = -1) ∧
      (∀ (l : Fin 2) (k : Fin 2) (t : ℕ), s l k t ≠ 0) ∧
      (∀ (l : Fin 2) (t : ℕ), n l t ≠ 0) ∧
      (∀ l : Fin 2, r l = uplinkReceivedSignal p b s n l 0) ∧
      (∀ (l : Fin 2) (sym : ℝ), IsBpskSymbol sym →
        (trainingFilterResponses 2 (f l) (uplinkReceivedSignal p b s n l) (b 0) sym).Nonempty) ∧
      (∀ l : Fin 2, 0 < localLikelihoodPos (f l) (φPos l) (r l)) ∧
      (∀ l : Fin 2, 0 < localLikelihoodNeg (f l) (φNeg l) (r l)) ∧
      centralUnitMlDecision f φPos φNeg r = 1 := by
  let p : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 2
  let b : Fin 2 → ℕ → ℝ := fun k t ↦ if (t + k.val) % 2 = 0 then 1 else -1
  let s : Fin 2 → Fin 2 → ℕ → EuclideanSpace ℝ (Fin (2 * 2)) :=
    fun l k _ ↦ WithLp.toLp 2 fun i : Fin (2 * 2) ↦
      if i.val = 2 * l.val + k.val then 1 else 0
  let n : Fin 2 → ℕ → EuclideanSpace ℝ (Fin (2 * 2)) :=
    fun l _ ↦ WithLp.toLp 2 fun i : Fin (2 * 2) ↦
      if i.val = 2 * l.val + 1 then 1 else 0
  let f : Fin 2 → EuclideanSpace ℝ (Fin (2 * 2)) → ℝ :=
    fun l v ↦ v ⟨2 * l.val, by omega⟩
  let φPos : Fin 2 → ℝ → ℝ := fun _ y ↦ if 0 ≤ y then (3 / 4 : ℝ) else (1 / 4 : ℝ)
  let φNeg : Fin 2 → ℝ → ℝ := fun _ y ↦ if 0 ≤ y then (1 / 4 : ℝ) else (3 / 4 : ℝ)
  let r : Fin 2 → EuclideanSpace ℝ (Fin (2 * 2)) :=
    fun l ↦ uplinkReceivedSignal p b s n l 0
  have hf_eval : ∀ (l : Fin 2) (t : ℕ),
      f l (uplinkReceivedSignal p b s n l t) = b 0 t := by
    intro l t
    simp only [f, uplinkReceivedSignal_def, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    dsimp only [p, s, n]
    have h1 : ¬((1 : Fin 2) = 0) := by decide
    have hc1 : ¬(2 * l.val = 2 * l.val + (1 : Fin 2).val) := by
      change ¬(2 * l.val = 2 * l.val + 1)
      omega
    have hcn : ¬(2 * l.val = 2 * l.val + 1) := by omega
    simp only [h1, hc1, hcn, Fin.val_zero, add_zero, ↓reduceIte, Real.sqrt_one, one_mul, mul_one,
      mul_zero]
  have hs_ne : ∀ (l : Fin 2) (k : Fin 2) (t : ℕ), s l k t ≠ 0 := by
    intro l k t h
    have hidx :
        (s l k t).ofLp ⟨2 * l.val + k.val, by omega⟩ =
          (0 : EuclideanSpace ℝ (Fin (2 * 2))).ofLp ⟨2 * l.val + k.val, by omega⟩ := by
      rw [h]
    dsimp only [s] at hidx
    rw [PiLp.toLp_apply, PiLp.zero_apply] at hidx
    simp only [↓reduceIte, one_ne_zero] at hidx
  have hn_ne : ∀ (l : Fin 2) (t : ℕ), n l t ≠ 0 := by
    intro l t h
    have hidx :
        (n l t).ofLp ⟨2 * l.val + 1, by omega⟩ =
          (0 : EuclideanSpace ℝ (Fin (2 * 2))).ofLp ⟨2 * l.val + 1, by omega⟩ := by
      rw [h]
    dsimp only [n] at hidx
    rw [PiLp.toLp_apply, PiLp.zero_apply] at hidx
    simp only [↓reduceIte, one_ne_zero] at hidx
  have hb_bpsk : ∀ (k : Fin 2) (t : ℕ), IsBpskSymbol (b k t) := by
    intro k t
    dsimp only [b]
    split_ifs <;> simp
  have hb00 : b 0 0 = 1 := by simp [b]
  have hb01 : b 0 1 = -1 := by simp [b]
  have htrain : ∀ (l : Fin 2) (sym : ℝ), IsBpskSymbol sym →
      (trainingFilterResponses 2 (f l) (uplinkReceivedSignal p b s n l) (b 0) sym).Nonempty := by
    intro l sym hsym
    rcases isBpskSymbol_iff.mp hsym with rfl | rfl
    · refine ⟨1, mem_trainingFilterResponses_iff.mpr ⟨0, by norm_num, hb00, ?_⟩⟩
      rw [hf_eval l 0, hb00]
    · refine ⟨-1, mem_trainingFilterResponses_iff.mpr ⟨1, by norm_num, hb01, ?_⟩⟩
      rw [hf_eval l 1, hb01]
  have hPos : ∀ l : Fin 2, 0 < localLikelihoodPos (f l) (φPos l) (r l) := by
    intro l
    have hfr : f l (r l) = 1 := by simpa [r] using (hf_eval l 0).trans hb00
    simp only [localLikelihoodPos_def, φPos, hfr]
    norm_num
  have hNeg : ∀ l : Fin 2, 0 < localLikelihoodNeg (f l) (φNeg l) (r l) := by
    intro l
    have hfr : f l (r l) = 1 := by simpa [r] using (hf_eval l 0).trans hb00
    simp only [localLikelihoodNeg_def, φNeg, hfr]
    norm_num
  have hDec : centralUnitMlDecision f φPos φNeg r = 1 := by
    rw [centralUnitMlDecision_eq_one_iff_prod_ge f φPos φNeg r hPos hNeg]
    have hPosVal : ∀ l : Fin 2, localLikelihoodPos (f l) (φPos l) (r l) = 3 / 4 := by
      intro l
      have hfr : f l (r l) = 1 := by simpa [r] using (hf_eval l 0).trans hb00
      simp only [localLikelihoodPos_def, φPos, hfr]
      norm_num
    have hNegVal : ∀ l : Fin 2, localLikelihoodNeg (f l) (φNeg l) (r l) = 1 / 4 := by
      intro l
      have hfr : f l (r l) = 1 := by simpa [r] using (hf_eval l 0).trans hb00
      simp only [localLikelihoodNeg_def, φNeg, hfr]
      norm_num
    simp only [Fin.prod_univ_two, hPosVal, hNegVal]
    norm_num
  exact ⟨p, b, s, n, f, φPos, φNeg, r,
    rfl, rfl, hb_bpsk, ⟨0, 0, hb00⟩, ⟨0, 1, hb01⟩, hs_ne, hn_ne, fun _ ↦ rfl,
    htrain, hPos, hNeg, hDec⟩

end Papers.arxiv_2103_11456

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Silun Zhang, Thomas Ohlson Timoudas,
and Munther Dahleh, "Network Consensus with Privacy: A Secret Sharing Method",
arXiv:2103.03432 (v1), https://arxiv.org/abs/2103.03432.
Original paper copyright (c) 2021 Silun Zhang, Thomas Ohlson Timoudas, Munther Dahleh,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03432.SyncUpdate
public import Papers.arxiv_2103_03432.StochasticInvariance

/-!
# Common Privacy Degree Average Consensus

Formalizes the convergence analysis and average-consensus theorems for networks with an identical
privacy degree $p_0 \in \mathbb{N}$ from Silun Zhang, Thomas Ohlson Timoudas, and Munther Dahleh,
*"Network Consensus with Privacy: A Secret Sharing Method"* (`arXiv:2103.03432v1`), proved under
standard Lean axioms.

## Main declarations

* `kronecker_one_mulVec_apply`, `sum_sq_projEncodedMatrix_kronecker_one_mulVec_le`,
  `commonStepMatrix`, `commonStepLinearMap`, `stackedEncoded_syncEncoded_common_succ`:
  Kronecker action, norm contraction of $\overline{T}_0 \otimes I_N$, and stacked dynamics.
* `channelAvgEncoded`, `avgEncodingCoeff`, `channelAvgEncoded_encodeState`,
  `channelAvgEncoded_syncEncoded_common_succ`,
  `projEncodedMatrix_mulVec_channelAvgEncoded_syncEncoded_zero`,
  `channelAvgEncoded_syncEncoded_common_eq_zero`: channel-wise agent average $\overline{r}(t)$,
  averaged encoding polynomial $f_\infty(\theta)$, and conservation $\overline{r}(t) =
  \overline{r}(0)$.
* `zeroSumChannelSubspace`, `initialCommonDisagreement`, `commonDisagreement`,
  `commonDisagreement_mem_zeroSumChannelSubspace`, `commonStepMatrix_mem_zeroSumChannelSubspace`,
  `commonDisagreement_succ`, `commonDisagreement_eq_linearStochTrajectory`: disagreement subspace
  $\mathcal{S}$ and linear stochastic evolution of $\delta(t)$.
* `expectation_sum_sq_commonStepMatrix_le`,
  `integral_sum_sq_linearStochTrajectory_commonStep_succ_le`,
  `ae_forall_zeroSumChannelSubspace_tendsto_zero`, `ae_tendsto_infDist_commonDisagreement_zero`:
  one-step Lyapunov contraction, Markov Fubini decay, simultaneous subspace vanishing, and
  distance convergence to $\mathcal{M} = \{0\}$.
* `prop_r_converge_to_average_general`, `prop_r_converge_to_average`, `thm_common_degree_general`,
  `thm_common_degree`, `thm_common_degree_ae_tendsto`, `thm_common_degree_multiDim`: almost-sure
  encoded-share convergence and privacy-preserving average consensus with exact privacy degree
  $p = p_0 \mathbf{1}_N$, plus the $d$-dimensional state extension.

## Source correspondence

* Theorem 6 (eq. (12), lines 864–876 of `privacy.tex`), Remark 4 (lines 879–882), and
  Proof of Theorem 6 (lines 1112–1132): `avgEncodingCoeff`, `channelAvgEncoded_encodeState`,
  `tendsto_syncState_of_tendsto_syncEncoded_avg`, `thm_common_degree_general`,
  `thm_common_degree`, `thm_common_degree_ae_tendsto`.
* Section V.A, eq. (17) (lines 990–1009):
  `commonStepMatrix`, `stackedEncoded_syncEncoded_common_succ`,
  `transpose_projEncodedMatrix_kronecker_one`, `projEncodedMatrix_kronecker_one_mul_self`.
* Proposition 9 (lines 1020–1106), channel-average conservation (lines 1030–1042), eqs. (20)–(22)
  (lines 1044–1062), and eqs. (23)–(24) (lines 1063–1105): `channelAvgEncoded`,
  `channelAvgEncoded_syncEncoded_common_succ`, `channelAvgEncoded_syncEncoded_common_eq_zero`,
  `zeroSumChannelSubspace`, `commonDisagreement`, `commonDisagreement_succ`,
  `expectation_sum_sq_commonStepMatrix_le`, `prop_r_converge_to_average_general`,
  `prop_r_converge_to_average`.
* Remark 7 (lines 1356–1358): `thm_common_degree_multiDim`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_03432

open Filter Finset Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators Kronecker Topology ProbabilityTheory

section CommonStepOperator
variable {N M : ℕ}

/-- Action of $A \otimes I_N$ on a channel-major stacked vector $w \in \mathbb{R}^{MN}$. -/
theorem kronecker_one_mulVec_apply (A : Matrix (Fin M) (Fin M) ℝ)
    (w : Fin M × Fin N → ℝ) (k : Fin M) (i : Fin N) :
    ((A ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ w) (k, i) = (A.mulVec (fun k' ↦ w (k', i))) k := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · exact fun h ↦ False.elim (h (Finset.mem_univ i))

/-- Symmetry of the stacked projection matrix $\overline{T}_0 \otimes I_N$. -/
theorem transpose_projEncodedMatrix_kronecker_one (s : Fin M → ℝ) (p₀ : ℕ) :
    (projEncodedMatrix s p₀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))ᵀ =
      projEncodedMatrix s p₀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [Matrix.transpose_kronecker, transpose_projEncodedMatrix, transpose_one]

/-- Idempotence of $\overline{T}_0 \otimes I_N$ for distinct channel keys and $p_0 + 1 \le M$. -/
theorem projEncodedMatrix_kronecker_one_mul_self {s : Fin M → ℝ} (hs : Function.Injective s)
    {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M) :
    (projEncodedMatrix s p₀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *
        (projEncodedMatrix s p₀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) =
      projEncodedMatrix s p₀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [← Matrix.mul_kronecker_mul, projEncodedMatrix_mul_self hs hp₀, Matrix.mul_one]

/-- Euclidean norm contraction $\|(\overline{T}_0 \otimes I_N) w\|_2^2 \le \|w\|_2^2$. -/
theorem sum_sq_projEncodedMatrix_kronecker_one_mulVec_le {s : Fin M → ℝ}
    (hs : Function.Injective s) {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M) (w : Fin M × Fin N → ℝ) :
    (∑ ki : Fin M × Fin N,
        (((projEncodedMatrix s p₀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ w) ki) ^ 2) ≤
      ∑ ki : Fin M × Fin N, (w ki) ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp_rw [kronecker_one_mulVec_apply]
  exact sum_sq_projEncodedMatrix_mulVec_le hs hp₀ (fun k' ↦ w (k', i))

/-- Single-step stacked transition matrix $(\overline{T}_0 \otimes I_N) (I_{MN} - \gamma
\overline{L})$ for common privacy degree $p_0$. -/
noncomputable def commonStepMatrix (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p₀ : ℕ) (γ : ℝ) (c : G.EdgeLabeling (Fin M)) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ :=
  (projEncodedMatrix s p₀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * (1 - γ • blockChannelLapMatrix G c)
theorem commonStepMatrix_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p₀ : ℕ) (γ : ℝ) (c : G.EdgeLabeling (Fin M)) :
    commonStepMatrix G s p₀ γ c =
      (projEncodedMatrix s p₀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *
        (1 - γ • blockChannelLapMatrix G c) := by rfl
@[simp, grind =] theorem commonStepMatrix_mulVec_apply (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : Fin M → ℝ) (p₀ : ℕ) (γ : ℝ) (c : G.EdgeLabeling (Fin M))
    (z : Fin M × Fin N → ℝ) (k : Fin M) (i : Fin N) :
    (commonStepMatrix G s p₀ γ c *ᵥ z) (k, i) =
      ((projEncodedMatrix s p₀).mulVec
        (fun k' ↦ ((1 - γ • channelLapMatrix G c k') *ᵥ (fun j ↦ z (k', j))) i)) k := by
  rw [commonStepMatrix_def, ← mulVec_mulVec, kronecker_one_mulVec_apply]
  congr 2; ext k'; exact one_sub_smul_blockChannelLapMatrix_mulVec_apply G c γ z k' i

/-- Linear endomorphism of $\mathbb{R}^{MN}$ induced by `commonStepMatrix`. -/
noncomputable def commonStepLinearMap (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p₀ : ℕ) (γ : ℝ) (c : G.EdgeLabeling (Fin M)) :
    (Fin M × Fin N → ℝ) →ₗ[ℝ] (Fin M × Fin N → ℝ) :=
  Matrix.toLin' (commonStepMatrix G s p₀ γ c)
theorem commonStepLinearMap_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p₀ : ℕ) (γ : ℝ) (c : G.EdgeLabeling (Fin M)) :
    commonStepLinearMap G s p₀ γ c = Matrix.toLin' (commonStepMatrix G s p₀ γ c) := by rfl
@[simp, grind =] theorem commonStepLinearMap_apply (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p₀ : ℕ) (γ : ℝ) (c : G.EdgeLabeling (Fin M)) (z : Fin M × Fin N → ℝ) :
    commonStepLinearMap G s p₀ γ c z = commonStepMatrix G s p₀ γ c *ᵥ z := by rfl

/-- Stacked recurrence $r(t+1) = (\overline{T}_0 \otimes I_N)(I_{MN} - \gamma \overline{L}(t))
r(t)$ for common privacy degree $p_0$. -/
theorem stackedEncoded_syncEncoded_common_succ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p₀ : ℕ) (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) :
    stackedEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c (t + 1)) =
      commonStepMatrix G s p₀ γ (c t) *ᵥ
        stackedEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c t) := by
  ext ⟨k, i⟩; rw [stackedEncoded_apply, syncEncoded_succ, commonStepMatrix_mulVec_apply]
  congr 2; ext k'; simp only [intermediateEncodedStep_eq_channelLapMatrix, stackedEncoded_apply]

/-- Action of `commonStepMatrix` on any agent-constant stacked vector $v \otimes \mathbf{1}_N$. -/
theorem commonStepMatrix_mulVec_kronecker_one (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p₀ : ℕ) (γ : ℝ) (c : G.EdgeLabeling (Fin M)) (v : Fin M → ℝ) :
    commonStepMatrix G s p₀ γ c *ᵥ (fun ki : Fin M × Fin N ↦ v ki.1) =
      fun ki ↦ ((projEncodedMatrix s p₀).mulVec v) ki.1 := by
  have hlap : (1 - γ • blockChannelLapMatrix G c) *ᵥ (fun ki : Fin M × Fin N ↦ v ki.1) =
      fun ki ↦ v ki.1 := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, blockChannelLapMatrix_mulVec_kronecker_one,
      smul_zero, sub_zero]
  rw [commonStepMatrix_def, ← mulVec_mulVec, hlap]; ext ⟨k, i⟩
  exact kronecker_one_mulVec_apply (projEncodedMatrix s p₀) (fun ki ↦ v ki.1) k i

/-- Left Kronecker summation identity $(I_M \otimes \mathbf{1}_N^T) (\overline{T}_0 \otimes I_N)
(I_{MN} - \gamma \overline{L}) = \overline{T}_0 \otimes \mathbf{1}_N^T$. -/
theorem kronecker_one_transpose_mul_commonStepMatrix (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : Fin M → ℝ) (p₀ : ℕ) (γ : ℝ) (c : G.EdgeLabeling (Fin M)) :
    ((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ Matrix.of (fun (_ : Fin 1) (_ : Fin N) ↦ (1 : ℝ))) *
        commonStepMatrix G s p₀ γ c =
      projEncodedMatrix s p₀ ⊗ₖ Matrix.of (fun (_ : Fin 1) (_ : Fin N) ↦ (1 : ℝ)) := by
  let onesRow : Matrix (Fin 1) (Fin N) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hkron : ((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ onesRow) *
      (projEncodedMatrix s p₀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) =
      projEncodedMatrix s p₀ ⊗ₖ onesRow := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [commonStepMatrix_def, ← Matrix.mul_assoc, hkron, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, kronecker_one_transpose_mul_blockChannelLapMatrix, smul_zero, sub_zero]

/-- Summing `commonStepMatrix G s p₀ γ c *ᵥ z` across agents $i \in [N]$ applies $\overline{T}_0$
to the vector of channel sums $k' \mapsto \sum_{i=1}^N z(k', i)$. -/
theorem sum_commonStepMatrix_mulVec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p₀ : ℕ) (γ : ℝ) (c : G.EdgeLabeling (Fin M))
    (z : Fin M × Fin N → ℝ) (k : Fin M) :
    (∑ i : Fin N, (commonStepMatrix G s p₀ γ c *ᵥ z) (k, i)) =
      ((projEncodedMatrix s p₀).mulVec (fun k' ↦ ∑ i : Fin N, z (k', i))) k := by
  let onesRow : Matrix (Fin 1) (Fin N) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hleft : (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ onesRow) *ᵥ
      (commonStepMatrix G s p₀ γ c *ᵥ z)) (k, 0) =
      ∑ i : Fin N, (commonStepMatrix G s p₀ γ c *ᵥ z) (k, i) := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
      onesRow, of_apply, mul_one, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hkk'; simp [Ne.symm hkk']
    · exact fun h ↦ False.elim (h (Finset.mem_univ k))
  have hright : ((projEncodedMatrix s p₀ ⊗ₖ onesRow) *ᵥ z) (k, 0) =
      ((projEncodedMatrix s p₀).mulVec (fun k' ↦ ∑ i : Fin N, z (k', i))) k := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, onesRow, of_apply,
      mul_one]
    exact Finset.sum_congr rfl fun k' _ ↦ (Finset.mul_sum _ _ _).symm
  rw [← hleft, mulVec_mulVec, kronecker_one_transpose_mul_commonStepMatrix, hright]
end CommonStepOperator

section ChannelAverage
variable {N M : ℕ}

/-- Channel-wise average encoded state $\overline{r}^k = \frac{1}{N} \sum_{i=1}^N r_i^k$. -/
noncomputable def channelAvgEncoded (r : Fin N → Fin M → ℝ) : Fin M → ℝ :=
  fun k ↦ (∑ i : Fin N, r i k) / (N : ℝ)
theorem channelAvgEncoded_def (r : Fin N → Fin M → ℝ) :
    channelAvgEncoded r = fun k ↦ (∑ i : Fin N, r i k) / (N : ℝ) := by rfl
@[simp, grind =] theorem channelAvgEncoded_apply (r : Fin N → Fin M → ℝ) (k : Fin M) :
    channelAvgEncoded r k = (∑ i : Fin N, r i k) / (N : ℝ) := by rfl

/-- Average initial private polynomial coefficients $b_\ell = \frac{1}{N} \sum_{j=1}^N a_{j\ell}$.
-/
noncomputable def avgEncodingCoeff {p₀ : ℕ} (a₀ : Fin N → Fin p₀ → ℝ) : Fin p₀ → ℝ :=
  fun ℓ ↦ (∑ j : Fin N, a₀ j ℓ) / (N : ℝ)
theorem avgEncodingCoeff_def {p₀ : ℕ} (a₀ : Fin N → Fin p₀ → ℝ) :
    avgEncodingCoeff a₀ = fun ℓ ↦ (∑ j : Fin N, a₀ j ℓ) / (N : ℝ) := by rfl
@[simp, grind =] theorem avgEncodingCoeff_apply {p₀ : ℕ} (a₀ : Fin N → Fin p₀ → ℝ) (ℓ : Fin p₀) :
    avgEncodingCoeff a₀ ℓ = (∑ j : Fin N, a₀ j ℓ) / (N : ℝ) := by rfl

/-- Averaging initial encoded shares evaluates the averaged encoding polynomial $f_\infty$. -/
theorem channelAvgEncoded_encodeState {p₀ : ℕ} (s : Fin M → ℝ) (x₀ : Fin N → ℝ)
    (a₀ : Fin N → Fin p₀ → ℝ) :
    channelAvgEncoded (fun j ↦ encodeState s (x₀ j) (a₀ j)) =
      encodeState s ((∑ j : Fin N, x₀ j) / (N : ℝ)) (avgEncodingCoeff a₀) := by
  rw [channelAvgEncoded_def]; ext k; rw [sum_encodeState, div_eq_inv_mul]
  have h1 : (∑ j : Fin N, x₀ j) / (N : ℝ) = (N : ℝ)⁻¹ * ∑ j : Fin N, x₀ j := div_eq_inv_mul _ _
  have h2 : avgEncodingCoeff a₀ = (N : ℝ)⁻¹ • fun ℓ ↦ ∑ j : Fin N, a₀ j ℓ := by
    ext ℓ; simp [avgEncodingCoeff_apply, div_eq_inv_mul]
  rw [h1, h2, encodeState_smul, Pi.smul_apply, smul_eq_mul]

/-- At $t = 0$, `channelAvgEncoded` equals the share vector of the averaged initial state and
averaged initial polynomial coefficients. -/
theorem channelAvgEncoded_syncEncoded_zero (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p₀ : ℕ) (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) :
    channelAvgEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c 0) =
      encodeState s ((∑ j : Fin N, x₀ j) / (N : ℝ)) (avgEncodingCoeff a₀) := by
  have h0 : syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c 0 = fun j ↦ encodeState s (x₀ j) (a₀ j) :=
    funext fun j ↦ syncEncoded_zero G s γ (fun _ ↦ p₀) x₀ a₀ c j
  rw [h0, channelAvgEncoded_encodeState]

/-- One-step projection recurrence $\overline{r}(t+1) = \overline{T}_0 \overline{r}(t)$. -/
theorem channelAvgEncoded_syncEncoded_common_succ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p₀ : ℕ) (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) :
    channelAvgEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c (t + 1)) =
      (projEncodedMatrix s p₀).mulVec
        (channelAvgEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c t)) := by
  ext k
  have hstep : ∀ i : Fin N, syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c (t + 1) i k =
      (commonStepMatrix G s p₀ γ (c t) *ᵥ
        stackedEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c t)) (k, i) := fun i ↦ by
    rw [← stackedEncoded_syncEncoded_common_succ, stackedEncoded_apply]
  rw [channelAvgEncoded_apply]; simp_rw [hstep]; rw [sum_commonStepMatrix_mulVec]
  have hdiv : channelAvgEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c t) =
      (N : ℝ)⁻¹ • fun k' ↦ ∑ i : Fin N,
        stackedEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c t) (k', i) := by
    ext k'; simp [channelAvgEncoded_apply, div_eq_inv_mul]
  rw [hdiv, mulVec_smul, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- Initial Vandermonde column-space invariance $\overline{T}_0 \overline{r}(0) =
\overline{r}(0)$. -/
theorem projEncodedMatrix_mulVec_channelAvgEncoded_syncEncoded_zero (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {s : Fin M → ℝ} (hs : Function.Injective s) (γ : ℝ)
    {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M) (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) :
    (projEncodedMatrix s p₀).mulVec
        (channelAvgEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c 0)) =
      channelAvgEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c 0) := by
  rw [channelAvgEncoded_syncEncoded_zero, projEncodedMatrix_mulVec_encodeState hs hp₀]

/-- Iterated projection formula $\overline{r}(t) = (\overline{T}_0)^t \overline{r}(0)$. -/
theorem channelAvgEncoded_syncEncoded_common_eq_pow (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : Fin M → ℝ) (γ : ℝ) (p₀ : ℕ) (x₀ : Fin N → ℝ)
    (a₀ : Fin N → Fin p₀ → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) :
    channelAvgEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c t) =
      ((projEncodedMatrix s p₀) ^ t).mulVec
        (channelAvgEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c 0)) := by
  induction t with
  | zero => simp
  | succ t ih => rw [channelAvgEncoded_syncEncoded_common_succ, ih, mulVec_mulVec, ← pow_succ']

/-- Conservation $\overline{r}(t) = \overline{r}(0)$ for all $t \in \mathbb{N}$. -/
theorem channelAvgEncoded_syncEncoded_common_eq_zero (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {s : Fin M → ℝ} (hs : Function.Injective s) (γ : ℝ)
    {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M) (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) :
    channelAvgEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c t) =
      channelAvgEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [channelAvgEncoded_syncEncoded_common_succ, ih,
        projEncodedMatrix_mulVec_channelAvgEncoded_syncEncoded_zero G hs γ hp₀ x₀ a₀ c]
end ChannelAverage

section DisagreementDynamics

/-- Channel-wise zero-sum disagreement subspace
$\mathcal{S} = \{z \in \mathbb{R}^{MN} : \forall k \in [M], \sum_{i=1}^N z(k, i) = 0\}$. -/
def zeroSumChannelSubspace (N M : ℕ) : Submodule ℝ (Fin M × Fin N → ℝ) where
  carrier := {z : Fin M × Fin N → ℝ | ∀ k : Fin M, ∑ i : Fin N, z (k, i) = 0}
  add_mem' {x y} hx hy k := by simp [Finset.sum_add_distrib, hx k, hy k]
  zero_mem' _ := by simp
  smul_mem' r {x} hx k := by simp [← Finset.mul_sum, hx k]
theorem zeroSumChannelSubspace_def (N M : ℕ) :
    (zeroSumChannelSubspace N M : Set (Fin M × Fin N → ℝ)) =
      {z : Fin M × Fin N → ℝ | ∀ k : Fin M, ∑ i : Fin N, z (k, i) = 0} := by rfl
@[simp, grind =] theorem mem_zeroSumChannelSubspace_iff {N M : ℕ} {z : Fin M × Fin N → ℝ} :
    z ∈ zeroSumChannelSubspace N M ↔ ∀ k : Fin M, ∑ i : Fin N, z (k, i) = 0 := by rfl

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (S : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ S, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i S hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i S)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Topological closedness of `zeroSumChannelSubspace N M` in $\mathbb{R}^{MN}$. -/
theorem isClosed_zeroSumChannelSubspace (N M : ℕ) :
    IsClosed (zeroSumChannelSubspace N M : Set (Fin M × Fin N → ℝ)) := by
  have heq : (zeroSumChannelSubspace N M : Set (Fin M × Fin N → ℝ)) =
      ⋂ k : Fin M, {z : Fin M × Fin N → ℝ | (∑ i : Fin N, z (k, i)) = 0} := by ext z; simp
  rw [heq]
  exact isClosed_iInter fun k ↦
    isClosed_eq (continuous_sum_finset Finset.univ fun i _ ↦ continuous_apply (k, i))
      continuous_const

/-- When `Fin N` has at most one element ($N \le 1$), `zeroSumChannelSubspace N M` is trivial. -/
theorem eq_zero_of_mem_zeroSumChannelSubspace_of_subsingleton {N M : ℕ} [Subsingleton (Fin N)]
    {z : Fin M × Fin N → ℝ} (hz : z ∈ zeroSumChannelSubspace N M) : z = 0 := by
  ext ⟨k, i⟩
  have huniq : (Finset.univ : Finset (Fin N)) = {i} := by ext j; simp [Subsingleton.elim j i]
  have hk := mem_zeroSumChannelSubspace_iff.mp hz k; rwa [huniq, Finset.sum_singleton] at hk

variable {N M : ℕ}

/-- Forward invariance of `zeroSumChannelSubspace N M` under every `commonStepMatrix`. -/
theorem commonStepMatrix_mem_zeroSumChannelSubspace (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : Fin M → ℝ) (p₀ : ℕ) (γ : ℝ) (c : G.EdgeLabeling (Fin M))
    {z : Fin M × Fin N → ℝ} (hz : z ∈ zeroSumChannelSubspace N M) :
    commonStepMatrix G s p₀ γ c *ᵥ z ∈ zeroSumChannelSubspace N M := by
  rw [mem_zeroSumChannelSubspace_iff] at hz ⊢; intro k
  rw [sum_commonStepMatrix_mulVec, show (fun k' : Fin M ↦ ∑ i : Fin N, z (k', i)) = 0 from
    funext hz, mulVec_zero, Pi.zero_apply]

/-- Deterministic initial disagreement $\delta(0) = r(0) - (\overline{r}(0) \otimes
\mathbf{1}_N)$. -/
noncomputable def initialCommonDisagreement {p₀ : ℕ} (s : Fin M → ℝ) (x₀ : Fin N → ℝ)
    (a₀ : Fin N → Fin p₀ → ℝ) : Fin M × Fin N → ℝ :=
  fun ki ↦ encodeState s (x₀ ki.2) (a₀ ki.2) ki.1 -
    channelAvgEncoded (fun j ↦ encodeState s (x₀ j) (a₀ j)) ki.1
theorem initialCommonDisagreement_def {p₀ : ℕ} (s : Fin M → ℝ) (x₀ : Fin N → ℝ)
    (a₀ : Fin N → Fin p₀ → ℝ) :
    initialCommonDisagreement s x₀ a₀ = fun ki ↦ encodeState s (x₀ ki.2) (a₀ ki.2) ki.1 -
      channelAvgEncoded (fun j ↦ encodeState s (x₀ j) (a₀ j)) ki.1 := by rfl
@[simp, grind =] theorem initialCommonDisagreement_apply {p₀ : ℕ} (s : Fin M → ℝ)
    (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ) (k : Fin M) (i : Fin N) :
    initialCommonDisagreement s x₀ a₀ (k, i) = encodeState s (x₀ i) (a₀ i) k -
      channelAvgEncoded (fun j ↦ encodeState s (x₀ j) (a₀ j)) k := by rfl

/-- For $N \ge 1$, `initialCommonDisagreement s x₀ a₀` lies in `zeroSumChannelSubspace N M`. -/
theorem initialCommonDisagreement_mem_zeroSumChannelSubspace {p₀ : ℕ} (hN : 1 ≤ N)
    (s : Fin M → ℝ) (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ) :
    initialCommonDisagreement s x₀ a₀ ∈ zeroSumChannelSubspace N M := by
  rw [mem_zeroSumChannelSubspace_iff]; intro k
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [initialCommonDisagreement_apply, channelAvgEncoded_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hN_ne, sub_self]

/-- Stacked disagreement vector $\delta(t) = r(t) - (\overline{r}(0) \otimes \mathbf{1}_N)$. -/
noncomputable def commonDisagreement (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p₀ : ℕ) (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) : Fin M × Fin N → ℝ :=
  fun ki ↦ syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c t ki.2 ki.1 -
    channelAvgEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c 0) ki.1
theorem commonDisagreement_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p₀ : ℕ) (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) :
    commonDisagreement G s γ p₀ x₀ a₀ c t =
      fun ki ↦ syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c t ki.2 ki.1 -
        channelAvgEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c 0) ki.1 := by rfl
@[simp, grind =] theorem commonDisagreement_apply (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p₀ : ℕ) (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) (k : Fin M) (i : Fin N) :
    commonDisagreement G s γ p₀ x₀ a₀ c t (k, i) =
      syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c t i k -
        channelAvgEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c 0) k := by rfl
@[simp] theorem commonDisagreement_zero (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p₀ : ℕ) (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) :
    commonDisagreement G s γ p₀ x₀ a₀ c 0 = initialCommonDisagreement s x₀ a₀ := by
  ext ⟨k, i⟩
  have h0 : syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c 0 = fun j ↦ encodeState s (x₀ j) (a₀ j) :=
    funext fun j ↦ syncEncoded_zero G s γ (fun _ ↦ p₀) x₀ a₀ c j
  simp [h0]

/-- Linear recurrence $\delta(t+1) = (\overline{T}_0 \otimes I_N)(I_{MN} - \gamma \overline{L}(t))
\delta(t)$ for the disagreement vector. -/
theorem commonDisagreement_succ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {s : Fin M → ℝ} (hs : Function.Injective s) (γ : ℝ) {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M)
    (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) :
    commonDisagreement G s γ p₀ x₀ a₀ c (t + 1) =
      commonStepMatrix G s p₀ γ (c t) *ᵥ commonDisagreement G s γ p₀ x₀ a₀ c t := by
  have hdiff : ∀ τ : ℕ, commonDisagreement G s γ p₀ x₀ a₀ c τ =
      stackedEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c τ) -
        fun ki ↦ channelAvgEncoded (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c 0) ki.1 := by
    intro τ; ext ⟨k, i⟩; simp [commonDisagreement_apply, stackedEncoded_apply]
  rw [hdiff (t + 1), hdiff t, mulVec_sub, stackedEncoded_syncEncoded_common_succ,
    commonStepMatrix_mulVec_kronecker_one,
    projEncodedMatrix_mulVec_channelAvgEncoded_syncEncoded_zero G hs γ hp₀ x₀ a₀ c]

/-- For $N \ge 1$, distinct channel keys, and $p_0 + 1 \le M$, $\delta(t) \in \mathcal{S}$ for all
$t \in \mathbb{N}$. -/
theorem commonDisagreement_mem_zeroSumChannelSubspace (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hN : 1 ≤ N) {s : Fin M → ℝ} (hs : Function.Injective s)
    (γ : ℝ) {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M) (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) :
    commonDisagreement G s γ p₀ x₀ a₀ c t ∈ zeroSumChannelSubspace N M := by
  induction t with
  | zero =>
      rw [commonDisagreement_zero]
      exact initialCommonDisagreement_mem_zeroSumChannelSubspace hN s x₀ a₀
  | succ t ih =>
      rw [commonDisagreement_succ G hs γ hp₀ x₀ a₀ c t]
      exact commonStepMatrix_mem_zeroSumChannelSubspace G s p₀ γ (c t) ih

/-- Representation of `commonDisagreement` as a random linear operator trajectory driven by
`commonStepLinearMap` from `initialCommonDisagreement s x₀ a₀`. -/
theorem commonDisagreement_eq_linearStochTrajectory {Ω : Type*} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {s : Fin M → ℝ} (hs : Function.Injective s) (γ : ℝ)
    {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M) (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ)
    (c : ℕ → Ω → G.EdgeLabeling (Fin M)) (t : ℕ) (ω : Ω) :
    commonDisagreement G s γ p₀ x₀ a₀ (fun τ ↦ c τ ω) t =
      linearStochTrajectory (fun τ ω' ↦ commonStepLinearMap G s p₀ γ (c τ ω'))
        (initialCommonDisagreement s x₀ a₀) t ω := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [commonDisagreement_succ G hs γ hp₀ x₀ a₀ (fun τ ↦ c τ ω) t, ih,
        linearStochTrajectory_succ, commonStepLinearMap_apply]
end DisagreementDynamics

section ContractionAnalysis
variable {N M : ℕ}

private lemma integrable_edge_indicator_common {V : Type*} {G : SimpleGraph V} {M : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Ω → G.EdgeLabeling (Fin M)}
    (h_unif : ∀ (e : G.edgeSet) (k : Fin M),
      (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ))
    (e : G.edgeSet) (k : Fin M) :
    Integrable (fun ω ↦ if c ω e = k then (1 : ℝ) else 0) μ := by
  by_contra hni
  have h0 : (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 0 := integral_undef hni
  rw [h_unif e k] at h0
  exact one_div_ne_zero (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 k.pos)) h0

private lemma integrable_channelEdgeWeight_common {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Ω → G.EdgeLabeling (Fin M)}
    (h_unif : ∀ (e : G.edgeSet) (k : Fin M),
      (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ))
    (k : Fin M) (i j : V) :
    Integrable (fun ω ↦ channelEdgeWeight G (c ω) k i j) μ := by
  by_cases h : G.Adj i j
  · simp only [channelEdgeWeight_of_adj G _ k h]
    exact integrable_edge_indicator_common h_unif ⟨s(i, j), h⟩ k
  · simp only [channelEdgeWeight_of_not_adj G _ k h]; exact integrable_zero _ _ _

private lemma integrable_channelLapMatrix_apply_common {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Ω → G.EdgeLabeling (Fin M)}
    (h_unif : ∀ (e : G.edgeSet) (k : Fin M),
      (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ))
    (k : Fin M) (i j : V) :
    Integrable (fun ω ↦ channelLapMatrix G (c ω) k i j) μ := by
  by_cases hij : i = j
  · subst hij; simp only [channelLapMatrix_diag]
    exact integrable_finsetSum _ fun ℓ _ ↦ integrable_channelEdgeWeight_common h_unif k i ℓ
  · simp only [channelLapMatrix_offDiag G _ k hij]
    exact (integrable_channelEdgeWeight_common h_unif k i j).neg

/-- One-step mean-square Lyapunov contraction on `zeroSumChannelSubspace N M`. -/
theorem expectation_sum_sq_commonStepMatrix_le (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ct : Ω → G.EdgeLabeling (Fin M)} (hdist : IsUniformProperChannelDist G μ ct)
    {s : Fin M → ℝ} (hs : Function.Injective s) {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {z : Fin M × Fin N → ℝ} (hz : z ∈ zeroSumChannelSubspace N M) :
    (∫ ω, (∑ ki : Fin M × Fin N, ((commonStepMatrix G s p₀ γ (ct ω) *ᵥ z) ki) ^ 2) ∂μ) ≤
      consensusContractionFactor G M γ * ∑ ki : Fin M × Fin N, (z ki) ^ 2 := by
  have h_proper := (isUniformProperChannelDist_iff.mp hdist).1
  have h_unif := (isUniformProperChannelDist_iff.mp hdist).2
  have hg : Integrable (fun ω ↦ ∑ ki : Fin M × Fin N,
        (((1 - γ • blockChannelLapMatrix G (ct ω)) *ᵥ z) ki) ^ 2) μ := by
    have hpt : (fun ω ↦ ∑ ki : Fin M × Fin N,
          (((1 - γ • blockChannelLapMatrix G (ct ω)) *ᵥ z) ki) ^ 2) =
        fun ω ↦ ∑ k : Fin M, dotProduct
          ((1 - γ • channelLapMatrix G (ct ω) k).mulVec (fun i ↦ z (k, i)))
          ((1 - γ • channelLapMatrix G (ct ω) k).mulVec (fun i ↦ z (k, i))) := by
      ext ω; simp [Fintype.sum_prod_type, dotProduct, sq]
    rw [hpt]
    exact integrable_finsetSum Finset.univ fun k _ ↦
      integrable_dotProduct_one_sub_smul_channelLapMatrix_mulVec h_proper h_unif k γ _
  have hmeas_entry : ∀ ki : Fin M × Fin N,
      AEStronglyMeasurable (fun ω ↦ (commonStepMatrix G s p₀ γ (ct ω) *ᵥ z) ki) μ := by
    rintro ⟨k, i⟩
    have hint_entry : Integrable (fun ω ↦ (commonStepMatrix G s p₀ γ (ct ω) *ᵥ z) (k, i)) μ := by
      simp_rw [commonStepMatrix_mulVec_apply, mulVec, dotProduct, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      refine integrable_finsetSum Finset.univ fun k' _ ↦ Integrable.const_mul ?_ _
      refine integrable_finsetSum Finset.univ fun j _ ↦ Integrable.mul_const ?_ _
      exact (integrable_const _).sub
        ((integrable_channelLapMatrix_apply_common h_unif k' i j).const_mul γ)
    exact hint_entry.aestronglyMeasurable
  have hmeas_f : AEStronglyMeasurable
      (fun ω ↦ ∑ ki : Fin M × Fin N, ((commonStepMatrix G s p₀ γ (ct ω) *ᵥ z) ki) ^ 2) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun ki _ ↦ (hmeas_entry ki).pow 2
  have hpt_le : ∀ ω, ∑ ki : Fin M × Fin N, ((commonStepMatrix G s p₀ γ (ct ω) *ᵥ z) ki) ^ 2 ≤
      ∑ ki : Fin M × Fin N, (((1 - γ • blockChannelLapMatrix G (ct ω)) *ᵥ z) ki) ^ 2 := by
    intro ω
    rw [commonStepMatrix_def, ← mulVec_mulVec]
    exact sum_sq_projEncodedMatrix_kronecker_one_mulVec_le hs hp₀ _
  have hf : Integrable
      (fun ω ↦ ∑ ki : Fin M × Fin N, ((commonStepMatrix G s p₀ γ (ct ω) *ᵥ z) ki) ^ 2) μ :=
    hg.mono' hmeas_f (Filter.Eventually.of_forall fun ω ↦
      (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_le (hpt_le ω))
  have hupper : (∫ ω, (∑ ki : Fin M × Fin N,
        ((commonStepMatrix G s p₀ γ (ct ω) *ᵥ z) ki) ^ 2) ∂μ) ≤
      ∫ ω, (∑ ki : Fin M × Fin N,
        (((1 - γ • blockChannelLapMatrix G (ct ω)) *ᵥ z) ki) ^ 2) ∂μ :=
    integral_mono hf hg hpt_le
  exact hupper.trans (expectation_sum_sq_one_sub_smul_blockChannelLapMatrix_le_of_uniform G hdist
    hγ₀ hγ₁ (mem_zeroSumChannelSubspace_iff.mp hz))

private noncomputable def commonPrefixRollout (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p₀ : ℕ) (γ : ℝ) (z₀ : Fin M × Fin N → ℝ) :
    (t : ℕ) → (Fin t → ProperChannelChoice G M) → (Fin M × Fin N → ℝ)
  | 0, _ => z₀
  | t + 1, u =>
      commonStepMatrix G s p₀ γ (u (Fin.last t)).coloring *ᵥ
        commonPrefixRollout G s p₀ γ z₀ t (Fin.init u)

private lemma linearStochTrajectory_eq_commonPrefixRollout {Ω : Type*}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (s : Fin M → ℝ) (p₀ : ℕ) (γ : ℝ)
    (c : ℕ → Ω → ProperChannelChoice G M) (z₀ : Fin M × Fin N → ℝ) (t : ℕ) (ω : Ω) :
    linearStochTrajectory (fun τ ω' ↦ commonStepLinearMap G s p₀ γ (c τ ω').coloring) z₀ t ω =
      commonPrefixRollout G s p₀ γ z₀ t (fun τ : Fin t ↦ c τ.1 ω) := by
  induction t with
  | zero => simp [commonPrefixRollout]
  | succ t ih => rw [linearStochTrajectory_succ, commonStepLinearMap_apply, ih]; rfl

private lemma measurable_linearStochTrajectory_commonStep {Ω : Type*} [MeasurableSpace Ω]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (s : Fin M → ℝ) (p₀ : ℕ) (γ : ℝ)
    {c : ℕ → Ω → ProperChannelChoice G M} (hc_meas : ∀ t, Measurable (c t))
    (z₀ : Fin M × Fin N → ℝ) (t : ℕ) :
    Measurable (linearStochTrajectory
      (fun τ ω' ↦ commonStepLinearMap G s p₀ γ (c τ ω').coloring) z₀ t) := by
  rw [funext (linearStochTrajectory_eq_commonPrefixRollout G s p₀ γ c z₀ t)]
  exact (Measurable.of_discrete (f := commonPrefixRollout G s p₀ γ z₀ t)).comp
    (measurable_pi_iff.mpr fun τ : Fin t ↦ hc_meas τ.1)

/-- Integrability of the sum-of-squares Lyapunov function along `linearStochTrajectory`. -/
theorem integrable_sum_sq_linearStochTrajectory_commonStep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p₀ : ℕ) (γ : ℝ) {c : ℕ → Ω → ProperChannelChoice G M}
    (hc_meas : ∀ t, Measurable (c t)) (z₀ : Fin M × Fin N → ℝ) (t : ℕ) :
    Integrable (fun ω ↦ ∑ ki : Fin M × Fin N,
      (linearStochTrajectory
        (fun τ ω' ↦ commonStepLinearMap G s p₀ γ (c τ ω').coloring) z₀ t ω ki) ^ 2) μ := by
  let g : (Fin t → ProperChannelChoice G M) → ℝ :=
    fun u ↦ ∑ ki : Fin M × Fin N, (commonPrefixRollout G s p₀ γ z₀ t u ki) ^ 2
  have heq : (fun ω ↦ ∑ ki : Fin M × Fin N,
        (linearStochTrajectory
          (fun τ ω' ↦ commonStepLinearMap G s p₀ γ (c τ ω').coloring) z₀ t ω ki) ^ 2) =
      fun ω ↦ g (fun τ : Fin t ↦ c τ.1 ω) := by
    ext ω; simp only [g, linearStochTrajectory_eq_commonPrefixRollout]
  rw [heq]
  have hmeas : Measurable (fun ω ↦ g (fun τ : Fin t ↦ c τ.1 ω)) :=
    (Measurable.of_discrete (f := g)).comp (measurable_pi_iff.mpr fun τ : Fin t ↦ hc_meas τ.1)
  exact Integrable.of_bound hmeas.aestronglyMeasurable (∑ u, ‖g u‖)
    (Filter.Eventually.of_forall fun _ ↦
      single_le_sum (fun u _ ↦ norm_nonneg (g u)) (Finset.mem_univ _))

/-- Independence between the time-$t$ disagreement state and the time-$t$ channel selection `c t`.
-/
theorem indepFun_linearStochTrajectory_commonStep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p₀ : ℕ) (γ : ℝ) {c : ℕ → Ω → ProperChannelChoice G M}
    (hc_meas : ∀ t, Measurable (c t)) (hc_indep : ProbabilityTheory.iIndepFun c μ)
    (z₀ : Fin M × Fin N → ℝ) (t : ℕ) :
    linearStochTrajectory (fun τ ω' ↦ commonStepLinearMap G s p₀ γ (c τ ω').coloring) z₀ t
      ⟂ᵢ[μ] c t := by
  have hfin := ProbabilityTheory.iIndepFun.indepFun_finset (Finset.range t) ({t} : Finset ℕ)
    (by simp) hc_indep hc_meas
  have hg₁ : Measurable (fun u : Finset.range t → ProperChannelChoice G M ↦
      commonPrefixRollout G s p₀ γ z₀ t (fun τ : Fin t ↦ u ⟨τ.1, Finset.mem_range.mpr τ.2⟩)) :=
    Measurable.of_discrete
  have hind := hfin.comp hg₁ (measurable_pi_apply ⟨t, Finset.mem_singleton_self t⟩)
  have heq := (funext (linearStochTrajectory_eq_commonPrefixRollout G s p₀ γ c z₀ t)).symm
  simpa only [Function.comp_def, heq] using hind

private lemma measurable_sum_sq_commonStepMatrix_prod (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : Fin M → ℝ) (p₀ : ℕ) (γ : ℝ) :
    Measurable (fun p : (Fin M × Fin N → ℝ) × ProperChannelChoice G M ↦
      ∑ ki : Fin M × Fin N, ((commonStepMatrix G s p₀ γ p.2.coloring *ᵥ p.1) ki) ^ 2) := by
  have hdecomp : (fun p : (Fin M × Fin N → ℝ) × ProperChannelChoice G M ↦
        ∑ ki : Fin M × Fin N, ((commonStepMatrix G s p₀ γ p.2.coloring *ᵥ p.1) ki) ^ 2) =
      fun p ↦ ∑ u : ProperChannelChoice G M, (if p.2 = u then (1 : ℝ) else 0) *
        ∑ ki : Fin M × Fin N, ((commonStepMatrix G s p₀ γ u.coloring *ᵥ p.1) ki) ^ 2 := by
    ext ⟨x, w⟩; rw [Finset.sum_eq_single w]
    · simp
    · intro u _ hne; simp [Ne.symm hne]
    · exact fun h ↦ False.elim (h (Finset.mem_univ w))
  rw [hdecomp]; refine Finset.measurable_sum Finset.univ fun u _ ↦ ?_
  have h_ind : Measurable (fun p : (Fin M × Fin N → ℝ) × ProperChannelChoice G M ↦
      if p.2 = u then (1 : ℝ) else 0) :=
    (Measurable.of_discrete :
      Measurable fun w : ProperChannelChoice G M ↦ if w = u then (1 : ℝ) else 0).comp
      measurable_snd
  have h_x : Measurable (fun x : Fin M × Fin N → ℝ ↦
      ∑ ki : Fin M × Fin N, ((commonStepMatrix G s p₀ γ u.coloring *ᵥ x) ki) ^ 2) := by
    refine Finset.measurable_sum Finset.univ fun ki _ ↦ ?_
    simp only [mulVec, dotProduct]
    exact (Finset.measurable_sum Finset.univ fun kj _ ↦
      measurable_const.mul (measurable_pi_apply kj)).pow_const 2
  exact h_ind.mul (h_x.comp measurable_fst)

/-- Fubini Markov expectation contraction along `linearStochTrajectory` on $\mathcal{S}$. -/
theorem integral_sum_sq_linearStochTrajectory_commonStep_succ_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {s : Fin M → ℝ} (hs : Function.Injective s) {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {c : ℕ → Ω → ProperChannelChoice G M}
    (hc_meas : ∀ t, Measurable (c t)) (hc_indep : ProbabilityTheory.iIndepFun c μ)
    (hc_unif : ∀ t, IsUniformProperChannelDist G μ (fun ω ↦ (c t ω).coloring))
    {z₀ : Fin M × Fin N → ℝ} (hz₀ : z₀ ∈ zeroSumChannelSubspace N M) (t : ℕ) :
    (∫ ω, (∑ ki : Fin M × Fin N,
        (linearStochTrajectory (fun τ ω' ↦ commonStepLinearMap G s p₀ γ (c τ ω').coloring)
          z₀ (t + 1) ω ki) ^ 2) ∂μ) ≤
      consensusContractionFactor G M γ *
        ∫ ω, (∑ ki : Fin M × Fin N,
          (linearStochTrajectory (fun τ ω' ↦ commonStepLinearMap G s p₀ γ (c τ ω').coloring)
            z₀ t ω ki) ^ 2) ∂μ := by
  let A : ℕ → Ω → (Fin M × Fin N → ℝ) →ₗ[ℝ] (Fin M × Fin N → ℝ) :=
    fun τ ω' ↦ commonStepLinearMap G s p₀ γ (c τ ω').coloring
  have hXS : ∀ ω, linearStochTrajectory A z₀ t ω ∈
      (zeroSumChannelSubspace N M : Set (Fin M × Fin N → ℝ)) := fun ω ↦
    linearStochTrajectory_mem_submodule hz₀
      (fun τ ω' _ hx ↦ commonStepMatrix_mem_zeroSumChannelSubspace G s p₀ γ (c τ ω').coloring hx)
      t ω
  have hVNext_int : Integrable (fun ω ↦ ∑ ki : Fin M × Fin N,
      ((commonStepMatrix G s p₀ γ (c t ω).coloring *ᵥ linearStochTrajectory A z₀ t ω) ki) ^ 2)
      μ := by
    simpa only [A, linearStochTrajectory_succ, commonStepLinearMap_apply] using
      integrable_sum_sq_linearStochTrajectory_commonStep G s p₀ γ hc_meas z₀ (t + 1)
  have hstep : (∫ ω, (∑ ki : Fin M × Fin N,
        ((commonStepMatrix G s p₀ γ (c t ω).coloring *ᵥ linearStochTrajectory A z₀ t ω) ki) ^ 2)
        ∂μ) ≤ consensusContractionFactor G M γ *
        ∫ ω, (∑ ki : Fin M × Fin N, (linearStochTrajectory A z₀ t ω ki) ^ 2) ∂μ := by
    refine integral_comp_le_mul_integral_of_indepFun (X := linearStochTrajectory A z₀ t)
      (U := c t)
      (F := fun x (u : ProperChannelChoice G M) ↦ commonStepMatrix G s p₀ γ u.coloring *ᵥ x)
      (VNext := fun x ↦ ∑ ki : Fin M × Fin N, (x ki) ^ 2)
      (VCurr := fun x ↦ ∑ ki : Fin M × Fin N, (x ki) ^ 2)
      (indepFun_linearStochTrajectory_commonStep G s p₀ γ hc_meas hc_indep z₀ t)
      (measurable_linearStochTrajectory_commonStep G s p₀ γ hc_meas z₀ t).aemeasurable
      (hc_meas t).aemeasurable hXS
      (measurable_sum_sq_commonStepMatrix_prod G s p₀ γ).aestronglyMeasurable
      hVNext_int (integrable_sum_sq_linearStochTrajectory_commonStep G s p₀ γ hc_meas z₀ t)
      fun x hx ↦ ?_
    rw [integral_map (hc_meas t).aemeasurable
      (Measurable.of_discrete (f := fun u : ProperChannelChoice G M ↦
        ∑ ki : Fin M × Fin N,
          ((commonStepMatrix G s p₀ γ u.coloring *ᵥ x) ki) ^ 2)).aestronglyMeasurable]
    exact expectation_sum_sq_commonStepMatrix_le G (hc_unif t) hs hp₀ hγ₀ hγ₁ hx
  simpa only [A, linearStochTrajectory_succ, commonStepLinearMap_apply] using hstep

/-- Simultaneous almost-sure convergence to zero on `zeroSumChannelSubspace N M`. -/
theorem ae_forall_zeroSumChannelSubspace_tendsto_zero (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hG : G.Connected) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M) (hM : 2 * G.maxDegree ≤ M + 1) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : ℕ → Ω → ProperChannelChoice G M} (hc_meas : ∀ t, Measurable (c t))
    (hc_indep : ProbabilityTheory.iIndepFun c μ)
    (hc_unif : ∀ t, IsUniformProperChannelDist G μ (fun ω ↦ (c t ω).coloring)) :
    ∀ᵐ ω ∂μ, ∀ z₀ ∈ zeroSumChannelSubspace N M,
      Tendsto (fun t ↦ linearStochTrajectory
        (fun τ ω' ↦ commonStepLinearMap G s p₀ γ (c τ ω').coloring) z₀ t ω) atTop (𝓝 0) := by
  refine ae_forall_subspace_tendsto_zero_of_linear_contraction
    (fun z₀ _ t ↦ integrable_sum_sq_linearStochTrajectory_commonStep G s p₀ γ hc_meas z₀ t)
    fun z₀ hz₀ ↦ ?_
  by_cases hN2 : 2 ≤ N
  · have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN2
    exact ⟨consensusContractionFactor G M γ,
      (consensusContractionFactor_ge_maxDegree_ratio hG hM hγ₀ hγ₁).2.2, fun t ↦
        integral_sum_sq_linearStochTrajectory_commonStep_succ_le G hs hp₀ hγ₀.le hγ₁.le
          hc_meas hc_indep hc_unif hz₀ t⟩
  · have : Subsingleton (Fin N) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have hz0 : z₀ = 0 := eq_zero_of_mem_zeroSumChannelSubspace_of_subsingleton hz₀
    refine ⟨0, zero_lt_one, fun t ↦ ?_⟩; subst hz0; simp [linearStochTrajectory_zero_left]

/-- Asymptotic distance convergence $\lim_{t \to \infty} \mathrm{dist}(\delta(t), \mathcal{M}) =
0$ with target set $\mathcal{M} = \{0\}$. -/
theorem ae_tendsto_infDist_commonDisagreement_zero (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hG : G.Connected) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M) (hM : 2 * G.maxDegree ≤ M + 1) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : ℕ → Ω → ProperChannelChoice G M} (hc_meas : ∀ t, Measurable (c t))
    (hc_indep : ProbabilityTheory.iIndepFun c μ)
    (hc_unif : ∀ t, IsUniformProperChannelDist G μ (fun ω ↦ (c t ω).coloring))
    (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ) :
    lyapunovTargetSet (zeroSumChannelSubspace N M : Set (Fin M × Fin N → ℝ))
        (fun _ z ↦ ∑ ki : Fin M × Fin N, (z ki) ^ 2) = {0} ∧
      ∀ᵐ ω ∂μ, Tendsto (fun t ↦ Metric.infDist
        (commonDisagreement G s γ p₀ x₀ a₀ (fun τ ↦ (c τ ω).coloring) t) {0}) atTop (𝓝 0) := by
  refine ⟨lyapunovTargetSet_sum_sq (zeroSumChannelSubspace N M).zero_mem, ?_⟩
  have hN : 1 ≤ N := Fin.pos_iff_nonempty.mpr hG.nonempty
  have hz₀ := initialCommonDisagreement_mem_zeroSumChannelSubspace hN s x₀ a₀
  filter_upwards [ae_forall_zeroSumChannelSubspace_tendsto_zero G hG hs hp₀ hM hγ₀ hγ₁
    hc_meas hc_indep hc_unif] with ω hω
  have hlim : Tendsto
      (fun t ↦ commonDisagreement G s γ p₀ x₀ a₀ (fun τ ↦ (c τ ω).coloring) t) atTop (𝓝 0) := by
    simp_rw [commonDisagreement_eq_linearStochTrajectory G hs γ hp₀ x₀ a₀
      (fun τ ω' ↦ (c τ ω').coloring)]
    exact hω _ hz₀
  simpa only [Metric.infDist_singleton, dist_zero_right, ← tendsto_zero_iff_norm_tendsto_zero]
    using hlim
end ContractionAnalysis

section MainTheorems
variable {N M : ℕ}

/-- Almost-sure convergence of every encoded share $r_i^k(t)$ to $\frac{1}{N} \sum_{j=1}^N
r_j^k(0)$ simultaneously across all $x_0$ and $a_0$ on any general probability space. -/
theorem prop_r_converge_to_average_general (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hG : G.Connected) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M) (hM : 2 * G.maxDegree ≤ M + 1) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : ℕ → Ω → ProperChannelChoice G M} (hc_meas : ∀ t, Measurable (c t))
    (hc_indep : ProbabilityTheory.iIndepFun c μ)
    (hc_unif : ∀ t, IsUniformProperChannelDist G μ (fun ω ↦ (c t ω).coloring)) :
    ∀ᵐ ω ∂μ, ∀ (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ) (i : Fin N) (k : Fin M),
      Filter.Tendsto
        (fun t ↦ syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ (fun τ ↦ (c τ ω).coloring) t i k)
        Filter.atTop
        (nhds ((∑ j : Fin N,
          syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ (fun τ ↦ (c τ ω).coloring) 0 j k) / (N : ℝ))) := by
  have hN : 1 ≤ N := Fin.pos_iff_nonempty.mpr hG.nonempty
  filter_upwards [ae_forall_zeroSumChannelSubspace_tendsto_zero G hG hs hp₀ hM hγ₀ hγ₁
    hc_meas hc_indep hc_unif] with ω hω x₀ a₀ i k
  have hz₀ := initialCommonDisagreement_mem_zeroSumChannelSubspace hN s x₀ a₀
  have hvec : Tendsto
      (fun t ↦ commonDisagreement G s γ p₀ x₀ a₀ (fun τ ↦ (c τ ω).coloring) t) atTop (𝓝 0) := by
    simp_rw [commonDisagreement_eq_linearStochTrajectory G hs γ hp₀ x₀ a₀
      (fun τ ω' ↦ (c τ ω').coloring)]
    exact hω _ hz₀
  have hadd := ((tendsto_pi_nhds.mp hvec) (k, i)).add (tendsto_const_nhds (x :=
    (∑ j : Fin N, syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ (fun τ ↦ (c τ ω).coloring) 0 j k) /
      (N : ℝ)))
  simpa only [Pi.zero_apply, commonDisagreement_apply, channelAvgEncoded_apply, sub_add_cancel,
    zero_add] using hadd

/-- Proposition 9 (Section V.A, `privacy.tex:1020–1027`): unconditional almost-sure convergence of
every encoded share $r_i^k(t)$ to $\frac{1}{N} \sum_{j=1}^N r_j^k(0)$ on `handshakeSampleMeasure`.
-/
theorem prop_r_converge_to_average (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hG : G.Connected) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M) (hM : 2 * G.maxDegree ≤ M + 1)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∀ᵐ ω ∂handshakeSampleMeasure G hM (by omega),
      ∀ (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ) (i : Fin N) (k : Fin M),
        Filter.Tendsto
          (fun t ↦ syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ (fun τ ↦ (ω τ).coloring) t i k)
          Filter.atTop
          (nhds ((∑ j : Fin N,
            syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ (fun τ ↦ (ω τ).coloring) 0 j k) / (N : ℝ))) :=
  prop_r_converge_to_average_general G hG hs hp₀ hM hγ₀ hγ₁ (fun t ↦ measurable_pi_apply t)
    (iIndepFun_handshakeSample G hM (by omega))
    (isUniformProperChannelDist_handshakeSample G hM (by omega))

/-- Deterministic Lagrange-interpolation bridge from channel-share convergence to average
consensus via evaluation of $f_\infty$ at zero. -/
theorem tendsto_syncState_of_tendsto_syncEncoded_avg (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {s : Fin M → ℝ} (hs : Function.Injective s) (γ : ℝ)
    {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M) (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) (i : Fin N)
    (hconv : ∀ k : Fin M, Filter.Tendsto
      (fun t ↦ syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c t i k) Filter.atTop
      (nhds ((∑ j : Fin N, syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c 0 j k) / (N : ℝ)))) :
    Filter.Tendsto (fun t ↦ syncState G s γ (fun _ ↦ p₀) x₀ a₀ c t i) Filter.atTop
      (nhds ((∑ j : Fin N, x₀ j) / (N : ℝ))) := by
  have hfinf : ∀ k : Fin M,
      (∑ j : Fin N, syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c 0 j k) / (N : ℝ) =
        encodeState s ((∑ j : Fin N, x₀ j) / (N : ℝ)) (avgEncodingCoeff a₀) k := fun k ↦
    congrFun (channelAvgEncoded_syncEncoded_zero G s γ p₀ x₀ a₀ c) k
  have hrec := tendsto_reconstructState s Finset.univ
    (r := fun t ↦ syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c t i)
    (rInf := encodeState s ((∑ j : Fin N, x₀ j) / (N : ℝ)) (avgEncodingCoeff a₀))
    (fun k _ ↦ hfinf k ▸ hconv k)
  have hlhs : (fun t ↦ reconstructState s Finset.univ
        (syncEncoded G s γ (fun _ ↦ p₀) x₀ a₀ c t i)) =
      fun t ↦ syncState G s γ (fun _ ↦ p₀) x₀ a₀ c t i :=
    funext fun t ↦ reconstructState_syncEncoded G hs γ (fun _ ↦ p₀) x₀ a₀ c t i (by simpa)
  rwa [hlhs, reconstructState_univ_encodeState hs hp₀] at hrec

/-- Common-privacy-degree average consensus on any general probability space. -/
theorem thm_common_degree_general (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hG : G.Connected) {s : Fin M → ℝ} (hs : Function.Injective s) (hs0 : ∀ k : Fin M, s k ≠ 0)
    {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M) (hM : 2 * G.maxDegree ≤ M + 1) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : ℕ → Ω → ProperChannelChoice G M} (hc_meas : ∀ t, Measurable (c t))
    (hc_indep : ProbabilityTheory.iIndepFun c μ)
    (hc_unif : ∀ t, IsUniformProperChannelDist G μ (fun ω ↦ (c t ω).coloring)) :
    ∀ᵐ ω ∂μ, ∀ a₀ : Fin N → Fin p₀ → ℝ,
      SolvesPrivacyPreservingAverageConsensus G (fun _ ↦ p₀)
        (fun t ↦ syncEdgeEncoding G s (fun _ ↦ p₀) (c t ω).coloring ⟨0, by omega⟩)
        (fun x₀ t i ↦ syncState G s γ (fun _ ↦ p₀) x₀ a₀ (fun τ ↦ (c τ ω).coloring) t i) ∧
      SolvesPrivacyPreservingConsensus G (fun _ ↦ p₀)
        (fun t ↦ syncEdgeEncoding G s (fun _ ↦ p₀) (c t ω).coloring ⟨0, by omega⟩)
        (fun x₀ t i ↦ syncState G s γ (fun _ ↦ p₀) x₀ a₀ (fun τ ↦ (c τ ω).coloring) t i)
        (fun x₀ ↦ (∑ j : Fin N, x₀ j) / (N : ℝ)) := by
  have hNpos : 0 < N := Fin.pos_iff_nonempty.mpr hG.nonempty
  filter_upwards [prop_r_converge_to_average_general G hG hs hp₀ hM hγ₀ hγ₁
    hc_meas hc_indep hc_unif] with ω hω a₀
  have havg : SolvesPrivacyPreservingAverageConsensus G (fun _ ↦ p₀)
      (fun t ↦ syncEdgeEncoding G s (fun _ ↦ p₀) (c t ω).coloring ⟨0, by omega⟩)
      (fun x₀ t i ↦ syncState G s γ (fun _ ↦ p₀) x₀ a₀ (fun τ ↦ (c τ ω).coloring) t i) :=
    (solvesPrivacyPreservingAverageConsensus_iff G _ _ _).mpr
      ⟨fun t ↦ hasExactPrivacyDegree_syncEdgeEncoding G hs hs0 (fun _ ↦ p₀)
        (c t ω).isProper ⟨0, by omega⟩, fun x₀ i ↦
        tendsto_syncState_of_tendsto_syncEncoded_avg G hs γ hp₀ x₀ a₀
          (fun τ ↦ (c τ ω).coloring) i (hω x₀ a₀ i)⟩
  exact ⟨havg, havg.solvesPrivacyPreservingConsensus hNpos⟩

/-- Theorem 6 (Section IV.C, eq. (12), `privacy.tex:864–876`): main common-privacy-degree average
consensus theorem on `HandshakeSampleSpace` with exact privacy degree $p = p_0 \mathbf{1}_N$. -/
theorem thm_common_degree (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hG : G.Connected) {s : Fin M → ℝ} (hs : Function.Injective s) (hs0 : ∀ k : Fin M, s k ≠ 0)
    {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M) (hM : 2 * G.maxDegree ≤ M + 1)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∀ᵐ ω ∂handshakeSampleMeasure G hM (by omega), ∀ a₀ : Fin N → Fin p₀ → ℝ,
      SolvesPrivacyPreservingAverageConsensus G (fun _ ↦ p₀)
        (fun t ↦ syncEdgeEncoding G s (fun _ ↦ p₀) (ω t).coloring ⟨0, by omega⟩)
        (fun x₀ t i ↦ syncState G s γ (fun _ ↦ p₀) x₀ a₀ (fun τ ↦ (ω τ).coloring) t i) ∧
      SolvesPrivacyPreservingConsensus G (fun _ ↦ p₀)
        (fun t ↦ syncEdgeEncoding G s (fun _ ↦ p₀) (ω t).coloring ⟨0, by omega⟩)
        (fun x₀ t i ↦ syncState G s γ (fun _ ↦ p₀) x₀ a₀ (fun τ ↦ (ω τ).coloring) t i)
        (fun x₀ ↦ (∑ j : Fin N, x₀ j) / (N : ℝ)) :=
  thm_common_degree_general G hG hs hs0 hp₀ hM hγ₀ hγ₁ (fun t ↦ measurable_pi_apply t)
    (iIndepFun_handshakeSample G hM (by omega))
    (isUniformProperChannelDist_handshakeSample G hM (by omega))

/-- Almost-sure convergence $\lim_{t \to \infty} x_i(t) = \frac{1}{N} \sum_{j=1}^N x_j(0)$ for
each agent $i \in [N]$ under common privacy degree $p_0$ on `HandshakeSampleSpace`. -/
theorem thm_common_degree_ae_tendsto (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hG : G.Connected) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M) (hM : 2 * G.maxDegree ≤ M + 1)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ) (i : Fin N) :
    ∀ᵐ ω ∂handshakeSampleMeasure G hM (by omega),
      Filter.Tendsto
        (fun t ↦ syncState G s γ (fun _ ↦ p₀) x₀ a₀ (fun τ ↦ (ω τ).coloring) t i)
        Filter.atTop (nhds ((∑ j : Fin N, x₀ j) / (N : ℝ))) := by
  filter_upwards [prop_r_converge_to_average G hG hs hp₀ hM hγ₀ hγ₁] with ω hω
  exact tendsto_syncState_of_tendsto_syncEncoded_avg G hs γ hp₀ x₀ a₀
    (fun τ ↦ (ω τ).coloring) i (hω x₀ a₀ i)

/-- Coordinate-wise multi-dimensional extension of common-privacy-degree average consensus for
vector-valued agent states in $\mathbb{R}^d$ across all $M \times N \times d$ encoded shares. -/
theorem thm_common_degree_multiDim (d : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hG : G.Connected) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p₀ : ℕ} (hp₀ : p₀ + 1 ≤ M) (hM : 2 * G.maxDegree ≤ M + 1)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∀ᵐ ω ∂handshakeSampleMeasure G hM (by omega),
      ∀ (x₀ : Fin N → Fin d → ℝ) (a₀ : Fin d → Fin N → Fin p₀ → ℝ),
        (∀ kic : Fin M × Fin N × Fin d,
          Filter.Tendsto
            (fun t ↦ syncEncoded G s γ (fun _ ↦ p₀) (fun j ↦ x₀ j kic.2.2) (a₀ kic.2.2)
              (fun τ ↦ (ω τ).coloring) t kic.2.1 kic.1)
            Filter.atTop
            (nhds ((∑ j : Fin N,
              syncEncoded G s γ (fun _ ↦ p₀) (fun j' ↦ x₀ j' kic.2.2) (a₀ kic.2.2)
                (fun τ ↦ (ω τ).coloring) 0 j kic.1) / (N : ℝ)))) ∧
        ∀ i : Fin N,
          Filter.Tendsto
            (fun (t : ℕ) (coord : Fin d) ↦
              syncState G s γ (fun _ ↦ p₀) (fun j ↦ x₀ j coord) (a₀ coord)
                (fun τ ↦ (ω τ).coloring) t i)
            Filter.atTop
            (nhds (fun coord : Fin d ↦ (∑ j : Fin N, x₀ j coord) / (N : ℝ))) := by
  filter_upwards [prop_r_converge_to_average G hG hs hp₀ hM hγ₀ hγ₁] with ω hω x₀ a₀
  refine ⟨fun ⟨k, i, coord⟩ ↦ hω (fun j ↦ x₀ j coord) (a₀ coord) i k, fun i ↦ ?_⟩
  exact tendsto_pi_nhds.mpr fun coord ↦
    tendsto_syncState_of_tendsto_syncEncoded_avg G hs γ hp₀ (fun j ↦ x₀ j coord)
      (a₀ coord) (fun τ ↦ (ω τ).coloring) i (hω (fun j ↦ x₀ j coord) (a₀ coord) i)
end MainTheorems

end Papers.arxiv_2103_03432

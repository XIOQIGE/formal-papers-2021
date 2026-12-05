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
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Consensus Convergence under Different Privacy Degrees

Formalizes privacy-preserving consensus and convergence analysis for agents with heterogeneous
privacy degrees $p \in \mathbb{N}^N$ from Silun Zhang, Thomas Ohlson Timoudas, and Munther Dahleh,
*"Network Consensus with Privacy: A Secret Sharing Method"* (`arXiv:2103.03432v1`), proved under
standard Lean axioms.

## Source correspondence
* Theorem 7 (`\label{thm:dif_degree}`, eq. (13) `\label{eq:consensus_in_thm_common_degree}`,
  lines 889–900 of `privacy.tex`) and Remark 5:
  `thm_dif_degree_general`, `thm_dif_degree`, `thm_dif_degree_ae_tendsto`, `xInfDiff`.
* Equation (26) (`\label{eq:total_dynamics_distinctp}`, lines 1194–1209): `agentBlockProjMatrix`,
  `agentBlockProjMatrixFlat`, `channelAgentProjMatrix`, `diffStepMatrix`,
  `stackedEncoded_syncEncoded_diff_succ`.
* Equations (27)–(28) and Lemma 11 (`\label{lem:property_GTG_Tp}`, lines 1210–1245):
  `minPrivacyDegree`, `minProjEncodedMatrix`,
  `channelAgentProjMatrix_mulVec_vandermondeCol_kronecker_one`,
  `channelAgentProjMatrix_mul_minProjEncodedMatrix_kronecker_one`.
* Proposition 12 (`\label{prop:r_converge_diff}`, lines 1248–1349) and Equations (29)–(35)
  (`eq:def_delta_diff_k` through `eq:x_inf_different_degree`): `rBarInf`, `diffDisagreement`,
  `diffDisagreementSubspace`, `sup_zeroSum_consensusOrth_eq_diffDisagreementSubspace`,
  `expectation_sum_sq_diffStepMatrix_le`, `prop_r_converge_diff`,
  `xInfDiff_eq_sum_lagrangeZeroWeight`, `xInfDiff_const_degree`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2103_03432
open Filter Finset Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators Kronecker ProbabilityTheory Topology
variable {N M : ℕ}

/-- Agent-major block-diagonal projection matrix $\Pi = \mathrm{diag}(\overline{T}_1, \dots,
\overline{T}_N)$ on `Fin N × Fin M`. -/
noncomputable def agentBlockProjMatrix (s : Fin M → ℝ) (p : Fin N → ℕ) :
    Matrix (Fin N × Fin M) (Fin N × Fin M) ℝ :=
  of fun ik₁ ik₂ ↦ if ik₁.1 = ik₂.1 then projEncodedMatrix s (p ik₁.1) ik₁.2 ik₂.2 else 0
theorem agentBlockProjMatrix_def (s : Fin M → ℝ) (p : Fin N → ℕ) : agentBlockProjMatrix s p =
    of fun ik₁ ik₂ ↦ if ik₁.1 = ik₂.1 then projEncodedMatrix s (p ik₁.1) ik₁.2 ik₂.2 else 0 := by
  rfl
@[simp, grind =] theorem agentBlockProjMatrix_apply (s : Fin M → ℝ) (p : Fin N → ℕ)
    (ik₁ ik₂ : Fin N × Fin M) : agentBlockProjMatrix s p ik₁ ik₂ =
      if ik₁.1 = ik₂.1 then projEncodedMatrix s (p ik₁.1) ik₁.2 ik₂.2 else 0 := by rfl
@[simp] theorem agentBlockProjMatrix_mulVec_apply (s : Fin M → ℝ) (p : Fin N → ℕ)
    (w : Fin N × Fin M → ℝ) (i : Fin N) (k : Fin M) : (agentBlockProjMatrix s p *ᵥ w) (i, k) =
      ((projEncodedMatrix s (p i)).mulVec (fun k' ↦ w (i, k'))) k := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, agentBlockProjMatrix_apply]
  rw [sum_eq_single i]; · simp
  · intro _ _ hne; simp [Ne.symm hne]
  · exact fun h ↦ False.elim (h (mem_univ i))
/-- Flattened $MN \times MN$ block-diagonal projection matrix $\Pi$ on `Fin (M * N)`. -/
noncomputable def agentBlockProjMatrixFlat (s : Fin M → ℝ) (p : Fin N → ℕ) :
    Matrix (Fin (M * N)) (Fin (M * N)) ℝ := (agentBlockProjMatrix s p).submatrix
  (fun ℓ ↦ finProdFinEquiv.symm (Fin.cast (Nat.mul_comm M N) ℓ))
  (fun ℓ ↦ finProdFinEquiv.symm (Fin.cast (Nat.mul_comm M N) ℓ))
theorem agentBlockProjMatrixFlat_def (s : Fin M → ℝ) (p : Fin N → ℕ) :
    agentBlockProjMatrixFlat s p = (agentBlockProjMatrix s p).submatrix
      (fun ℓ ↦ finProdFinEquiv.symm (Fin.cast (Nat.mul_comm M N) ℓ))
      (fun ℓ ↦ finProdFinEquiv.symm (Fin.cast (Nat.mul_comm M N) ℓ)) := by rfl
@[simp] theorem agentBlockProjMatrixFlat_mulVec_stackedEncodedAgentFlat
    (s : Fin M → ℝ) (p : Fin N → ℕ) (r : Fin N → Fin M → ℝ) :
    agentBlockProjMatrixFlat s p *ᵥ stackedEncodedAgentFlat r =
      stackedEncodedAgentFlat (fun i ↦ (projEncodedMatrix s (p i)).mulVec (r i)) := by
  rw [agentBlockProjMatrixFlat_def, stackedEncodedAgentFlat_def, stackedEncodedAgentFlat_def]
  let eA : Fin (M * N) ≃ Fin N × Fin M := (finCongr (Nat.mul_comm M N)).trans finProdFinEquiv.symm
  ext ℓ; simp only [mulVec, dotProduct, submatrix_apply]
  change (∑ j, agentBlockProjMatrix s p (eA ℓ) (eA j) * stackedEncodedAgent r (eA j)) =
    stackedEncodedAgent (fun i ↦ (projEncodedMatrix s (p i)).mulVec (r i)) (eA ℓ)
  rw [eA.sum_comp (fun ik ↦ agentBlockProjMatrix s p (eA ℓ) ik * stackedEncodedAgent r ik)]
  rcases hℓ : eA ℓ with ⟨i, k⟩
  simpa [mulVec, dotProduct, stackedEncodedAgent_apply] using
    agentBlockProjMatrix_mulVec_apply s p (stackedEncodedAgent r) i k
/-- Conjugation of `agentBlockProjMatrixFlat` by `permMatrixGFlat` applies agent-wise projections
`projEncodedMatrix s (p i)` to `stackedEncodedFlat r`. -/
theorem permMatrixGFlat_conj_agentBlockProjMatrixFlat_mulVec_stackedEncodedFlat
    (s : Fin M → ℝ) (p : Fin N → ℕ) (r : Fin N → Fin M → ℝ) :
    ((permMatrixGFlat N M)ᵀ * agentBlockProjMatrixFlat s p * permMatrixGFlat N M) *ᵥ
      stackedEncodedFlat r =
      stackedEncodedFlat (fun i ↦ (projEncodedMatrix s (p i)).mulVec (r i)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    permMatrixGFlat_mulVec_stackedEncodedFlat,
    agentBlockProjMatrixFlat_mulVec_stackedEncodedAgentFlat,
    ← permMatrixGFlat_mulVec_stackedEncodedFlat, mulVec_mulVec,
    transpose_permMatrixGFlat_mul_self, one_mulVec]
/-- Channel-major conjugated projection operator $G^T \Pi G$ on `Fin M × Fin N`. -/
noncomputable def channelAgentProjMatrix (s : Fin M → ℝ) (p : Fin N → ℕ) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ :=
  (kroneckerComm ℝ (Fin N) (Fin M))ᵀ * agentBlockProjMatrix s p * kroneckerComm ℝ (Fin N) (Fin M)
theorem channelAgentProjMatrix_def (s : Fin M → ℝ) (p : Fin N → ℕ) : channelAgentProjMatrix s p =
    (kroneckerComm ℝ (Fin N) (Fin M))ᵀ * agentBlockProjMatrix s p *
      kroneckerComm ℝ (Fin N) (Fin M) := by rfl
@[simp, grind =] theorem channelAgentProjMatrix_apply (s : Fin M → ℝ) (p : Fin N → ℕ)
    (ki₁ ki₂ : Fin M × Fin N) : channelAgentProjMatrix s p ki₁ ki₂ =
      if ki₁.2 = ki₂.2 then projEncodedMatrix s (p ki₁.2) ki₁.1 ki₂.1 else 0 := by
  rw [channelAgentProjMatrix_def, transpose_kroneckerComm, kroneckerComm_mul_mul_kroneckerComm]
  simp [agentBlockProjMatrix_apply]
@[simp] theorem channelAgentProjMatrix_mulVec_apply (s : Fin M → ℝ) (p : Fin N → ℕ)
    (z : Fin M × Fin N → ℝ) (k : Fin M) (i : Fin N) : (channelAgentProjMatrix s p *ᵥ z) (k, i) =
      ((projEncodedMatrix s (p i)).mulVec (fun k' ↦ z (k', i))) k := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, channelAgentProjMatrix_apply]
  rw [Finset.sum_comm, sum_eq_single i]; · simp
  · intro _ _ hne; simp [Ne.symm hne]
  · exact fun h ↦ False.elim (h (mem_univ i))
/-- Symmetry of `channelAgentProjMatrix s p`. -/
theorem isSymm_channelAgentProjMatrix (s : Fin M → ℝ) (p : Fin N → ℕ) :
    (channelAgentProjMatrix s p).IsSymm := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  rw [transpose_apply, channelAgentProjMatrix_apply, channelAgentProjMatrix_apply]
  by_cases hi : i₁ = i₂
  · subst hi; simpa using congrFun (congrFun (transpose_projEncodedMatrix s (p i₁)) k₁) k₂
  · simp [hi, Ne.symm hi]
@[simp] theorem transpose_channelAgentProjMatrix (s : Fin M → ℝ) (p : Fin N → ℕ) :
    (channelAgentProjMatrix s p)ᵀ = channelAgentProjMatrix s p :=
  isSymm_channelAgentProjMatrix s p
/-- Idempotence of `channelAgentProjMatrix s p` for injective keys `s` and `p i + 1 ≤ M`. -/
theorem channelAgentProjMatrix_mul_self {s : Fin M → ℝ} (hs : Function.Injective s)
    {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) :
    channelAgentProjMatrix s p * channelAgentProjMatrix s p = channelAgentProjMatrix s p := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [channelAgentProjMatrix_apply]; rw [Finset.sum_comm]; by_cases hi : i₁ = i₂
  · subst hi; rw [sum_eq_single i₁]
    · simpa [Matrix.mul_apply] using
        congrFun (congrFun (projEncodedMatrix_mul_self hs (hp i₁)) k₁) k₂
    · intro _ _ hne; simp [Ne.symm hne]
    · exact fun h ↦ False.elim (h (mem_univ i₁))
  · simp only [hi, ↓reduceIte]; refine sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ ?_
    split_ifs with h₁ h₂; · exact False.elim (hi (h₁.trans h₂))
    all_goals ring
/-- Every eigenvalue of `channelAgentProjMatrix s p` lies in `{0, 1}`. -/
theorem eigenvalue_channelAgentProjMatrix_eq_zero_or_one {s : Fin M → ℝ}
    (hs : Function.Injective s) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) {μ : ℝ}
    {v : Fin M × Fin N → ℝ} (hv : v ≠ 0) (heig : channelAgentProjMatrix s p *ᵥ v = μ • v) :
    μ = 0 ∨ μ = 1 := by
  have h2 : channelAgentProjMatrix s p *ᵥ v = (μ * μ) • v := by
    calc channelAgentProjMatrix s p *ᵥ v
        = (channelAgentProjMatrix s p * channelAgentProjMatrix s p) *ᵥ v := by
          rw [channelAgentProjMatrix_mul_self hs hp]
      _ = channelAgentProjMatrix s p *ᵥ (channelAgentProjMatrix s p *ᵥ v) := by rw [mulVec_mulVec]
      _ = (μ * μ) • v := by rw [heig, mulVec_smul, heig, smul_smul]
  rw [heig] at h2; obtain ⟨ki, hki⟩ := Function.ne_iff.mp hv
  have hsub : (μ * μ - μ) * v ki = 0 := by
    have heq := congrFun h2 ki; simp only [Pi.smul_apply, smul_eq_mul] at heq; linarith
  rcases mul_eq_zero.mp hsub with hμ | hvki
  · rcases mul_eq_zero.mp (show μ * (μ - 1) = 0 by linarith) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · exact False.elim (hki hvki)
/-- Agent-channel decomposition of `∑ ki, ((channelAgentProjMatrix s p *ᵥ w) ki) ^ 2`. -/
theorem sum_sq_channelAgentProjMatrix_mulVec (s : Fin M → ℝ) (p : Fin N → ℕ)
    (w : Fin M × Fin N → ℝ) : (∑ ki : Fin M × Fin N, ((channelAgentProjMatrix s p *ᵥ w) ki) ^ 2) =
      ∑ i : Fin N, ∑ k : Fin M,
        ((projEncodedMatrix s (p i)).mulVec (fun k' ↦ w (k', i)) k) ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]; simp [channelAgentProjMatrix_mulVec_apply]
/-- Orthogonal Pythagorean decomposition of `‖w‖^2` along `channelAgentProjMatrix s p`. -/
theorem sum_sq_eq_sum_sq_channelAgentProjMatrix_add_sub {s : Fin M → ℝ}
    (hs : Function.Injective s) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M)
    (w : Fin M × Fin N → ℝ) : (∑ ki : Fin M × Fin N, (w ki) ^ 2) =
      (∑ ki : Fin M × Fin N, ((channelAgentProjMatrix s p *ᵥ w) ki) ^ 2) + ∑ i : Fin N,
        ∑ k : Fin M,
          (w (k, i) - (projEncodedMatrix s (p i)).mulVec (fun k' ↦ w (k', i)) k) ^ 2 := by
  have hlhs : (∑ ki, (w ki) ^ 2) = ∑ i, ∑ k, (w (k, i)) ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hlhs, sum_sq_channelAgentProjMatrix_mulVec, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦
    sum_sq_eq_sum_sq_projEncodedMatrix_add_sub hs (hp i) (fun k' ↦ w (k', i))
/-- Non-expansiveness `‖channelAgentProjMatrix s p *ᵥ w‖^2 ≤ ‖w‖^2`. -/
theorem sum_sq_channelAgentProjMatrix_mulVec_le {s : Fin M → ℝ} (hs : Function.Injective s)
    {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) (w : Fin M × Fin N → ℝ) :
    (∑ ki : Fin M × Fin N, ((channelAgentProjMatrix s p *ᵥ w) ki) ^ 2) ≤
      ∑ ki : Fin M × Fin N, (w ki) ^ 2 := by
  rw [sum_sq_eq_sum_sq_channelAgentProjMatrix_add_sub hs hp w]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Single-step stacked transition matrix $G^T \Pi G (I_{MN} - \gamma \overline{L}(t))$. -/
noncomputable def diffStepMatrix (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p : Fin N → ℕ) (γ : ℝ) (c : G.EdgeLabeling (Fin M)) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℝ :=
  channelAgentProjMatrix s p * (1 - γ • blockChannelLapMatrix G c)
theorem diffStepMatrix_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (s : Fin M → ℝ)
    (p : Fin N → ℕ) (γ : ℝ) (c : G.EdgeLabeling (Fin M)) :
    diffStepMatrix G s p γ c = channelAgentProjMatrix s p * (1 - γ • blockChannelLapMatrix G c) :=
  by rfl
/-- One-step stacked matrix evolution `r(t + 1) = diffStepMatrix *ᵥ r(t)` for general `p`. -/
theorem stackedEncoded_syncEncoded_diff_succ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) :
    stackedEncoded (syncEncoded G s γ p x₀ a₀ c (t + 1)) =
      diffStepMatrix G s p γ (c t) *ᵥ stackedEncoded (syncEncoded G s γ p x₀ a₀ c t) := by
  ext ⟨k, i⟩; rw [diffStepMatrix_def, ← mulVec_mulVec, channelAgentProjMatrix_mulVec_apply,
    stackedEncoded_apply, syncEncoded_succ]; congr 2; ext k'
  rw [one_sub_smul_blockChannelLapMatrix_mulVec_apply,
    intermediateEncodedStep_eq_channelLapMatrix]; simp only [stackedEncoded_apply]

/-- Minimum privacy degree $\overline{p} = \min_{i \in \mathcal{V}} p_i$ (or $0$ when $N = 0$). -/
def minPrivacyDegree (p : Fin N → ℕ) : ℕ :=
  if h : (univ : Finset (Fin N)).Nonempty then univ.inf' h p else 0
theorem minPrivacyDegree_def (p : Fin N → ℕ) : minPrivacyDegree p =
    if h : (univ : Finset (Fin N)).Nonempty then univ.inf' h p else 0 := by rfl
/-- For every vertex `i`, `minPrivacyDegree p ≤ p i`. -/
theorem minPrivacyDegree_le (p : Fin N → ℕ) (i : Fin N) : minPrivacyDegree p ≤ p i := by
  have h : (univ : Finset (Fin N)).Nonempty := ⟨i, mem_univ i⟩
  simp only [minPrivacyDegree_def, h, ↓reduceDIte]; exact inf'_le p (mem_univ i)
/-- When `1 ≤ N`, `minPrivacyDegree p` is attained by some agent `ℓ`. -/
theorem exists_eq_minPrivacyDegree (hN : 1 ≤ N) (p : Fin N → ℕ) :
    ∃ ℓ : Fin N, p ℓ = minPrivacyDegree p := by
  have h : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, mem_univ _⟩
  obtain ⟨ℓ, _, hℓ⟩ := exists_mem_eq_inf' h p; exact ⟨ℓ, by simp [minPrivacyDegree_def, h, hℓ]⟩
@[simp] theorem minPrivacyDegree_const (hN : 1 ≤ N) (p₀ : ℕ) :
    minPrivacyDegree (fun _ : Fin N ↦ p₀) = p₀ :=
  (exists_eq_minPrivacyDegree hN (fun _ : Fin N ↦ p₀)).choose_spec.symm
/-- Bounds `minPrivacyDegree p + 1 ≤ M` whenever `1 ≤ N` and `p i + 1 ≤ M` for all `i`. -/
theorem minPrivacyDegree_add_one_le (hN : 1 ≤ N) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) :
    minPrivacyDegree p + 1 ≤ M := by
  obtain ⟨ℓ, hℓ⟩ := exists_eq_minPrivacyDegree hN p; rw [← hℓ]; exact hp ℓ
/-- Minimum-degree orthogonal projection matrix $\overline{T}_a = \Phi_\ell T_\ell$. -/
noncomputable def minProjEncodedMatrix (s : Fin M → ℝ) (p : Fin N → ℕ) :
    Matrix (Fin M) (Fin M) ℝ := projEncodedMatrix s (minPrivacyDegree p)
theorem minProjEncodedMatrix_def (s : Fin M → ℝ) (p : Fin N → ℕ) :
    minProjEncodedMatrix s p = projEncodedMatrix s (minPrivacyDegree p) := by rfl
/-- Expresses `minProjEncodedMatrix s p` as `Φ_ℓ T_ℓ` for any agent `ℓ` achieving the minimum
privacy degree. -/
theorem minProjEncodedMatrix_eq_of_eq_minPrivacyDegree (s : Fin M → ℝ) {p : Fin N → ℕ} {ℓ : Fin N}
    (hℓ : p ℓ = minPrivacyDegree p) :
    minProjEncodedMatrix s p = vandermondeRect s (p ℓ) * projCoeffMatrix s (p ℓ) := by
  rw [minProjEncodedMatrix_def, ← hℓ, projEncodedMatrix_def]
/-- Invariance of `v_m ⊗ 1_N` under `channelAgentProjMatrix s p` for
`m ≤ minPrivacyDegree p`. -/
theorem channelAgentProjMatrix_mulVec_vandermondeCol_kronecker_one {s : Fin M → ℝ}
    (hs : Function.Injective s) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) {m : ℕ}
    (hm : m ≤ minPrivacyDegree p) :
    channelAgentProjMatrix s p *ᵥ (fun ki : Fin M × Fin N ↦ vandermondeCol s m ki.1) =
      fun ki ↦ vandermondeCol s m ki.1 := by
  ext ⟨k, i⟩; rw [channelAgentProjMatrix_mulVec_apply]
  exact congrFun
    (projEncodedMatrix_mulVec_vandermondeCol hs (hp i) (hm.trans (minPrivacyDegree_le p i))) k
/-- Matrix invariance `channelAgentProjMatrix s p * (Φ_min ⊗ 1_N) = Φ_min ⊗ 1_N`. -/
theorem channelAgentProjMatrix_mul_vandermondeRect_kronecker_one {s : Fin M → ℝ}
    (hs : Function.Injective s) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) :
    channelAgentProjMatrix s p * (vandermondeRect s (minPrivacyDegree p) ⊗ₖ
      of (fun (_ : Fin N) (_ : Fin 1) ↦ (1 : ℝ))) =
      vandermondeRect s (minPrivacyDegree p) ⊗ₖ of (fun (_ : Fin N) (_ : Fin 1) ↦ (1 : ℝ)) := by
  ext ⟨k, i⟩ ⟨m, _⟩; simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun
    (channelAgentProjMatrix_mulVec_vandermondeCol_kronecker_one hs hp (Nat.le_of_lt_succ m.2))
    (k, i)
/-- Matrix invariance `channelAgentProjMatrix s p * (minProjEncodedMatrix s p ⊗ 1_N) =
minProjEncodedMatrix s p ⊗ 1_N`. -/
theorem channelAgentProjMatrix_mul_minProjEncodedMatrix_kronecker_one {s : Fin M → ℝ}
    (hs : Function.Injective s) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) :
    channelAgentProjMatrix s p * (minProjEncodedMatrix s p ⊗ₖ
      of (fun (_ : Fin N) (_ : Fin 1) ↦ (1 : ℝ))) =
      minProjEncodedMatrix s p ⊗ₖ of (fun (_ : Fin N) (_ : Fin 1) ↦ (1 : ℝ)) := by
  have hkr : minProjEncodedMatrix s p ⊗ₖ of (fun (_ : Fin N) (_ : Fin 1) ↦ (1 : ℝ)) =
      (vandermondeRect s (minPrivacyDegree p) ⊗ₖ of (fun (_ : Fin N) (_ : Fin 1) ↦ (1 : ℝ))) *
        (projCoeffMatrix s (minPrivacyDegree p) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, minProjEncodedMatrix_def, projEncodedMatrix_def]
  rw [hkr, ← Matrix.mul_assoc, channelAgentProjMatrix_mul_vandermondeRect_kronecker_one hs hp]
/-- Invariance of `(minProjEncodedMatrix s p *ᵥ u) ⊗ 1_N` under `channelAgentProjMatrix s p`. -/
theorem channelAgentProjMatrix_mulVec_minProjEncodedMatrix_kronecker_one {s : Fin M → ℝ}
    (hs : Function.Injective s) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) (u : Fin M → ℝ) :
    channelAgentProjMatrix s p *ᵥ
      (fun ki : Fin M × Fin N ↦ (minProjEncodedMatrix s p *ᵥ u) ki.1) =
      fun ki ↦ (minProjEncodedMatrix s p *ᵥ u) ki.1 := by
  ext ⟨k, i⟩; rw [channelAgentProjMatrix_mulVec_apply, minProjEncodedMatrix_def]; dsimp only
  rw [mulVec_mulVec, projEncodedMatrix_mul_projEncodedMatrix_of_le hs (minPrivacyDegree_le p i)
    (hp i)]

/-- Steady-state encoded share vector $\overline{r}_\infty = \frac{1}{N} (\overline{T}_a \otimes
\mathbf{1}_N^T) r(0) \in \mathbb{R}^M$. -/
noncomputable def rBarInf (s : Fin M → ℝ) (p : Fin N → ℕ) (r₀ : Fin N → Fin M → ℝ) : Fin M → ℝ :=
  (minProjEncodedMatrix s p).mulVec (fun k ↦ (∑ j : Fin N, r₀ j k) / (N : ℝ))
theorem rBarInf_def (s : Fin M → ℝ) (p : Fin N → ℕ) (r₀ : Fin N → Fin M → ℝ) : rBarInf s p r₀ =
    (minProjEncodedMatrix s p).mulVec (fun k ↦ (∑ j : Fin N, r₀ j k) / (N : ℝ)) := by rfl
@[simp, grind =] theorem rBarInf_apply (s : Fin M → ℝ) (p : Fin N → ℕ)
    (r₀ : Fin N → Fin M → ℝ) (k : Fin M) : rBarInf s p r₀ k =
      ((minProjEncodedMatrix s p).mulVec (fun k' ↦ (∑ j : Fin N, r₀ j k') / (N : ℝ))) k := by rfl
/-- Kronecker expression `rBarInf ⊗ 1_N = (1 / N) (T_a ⊗ 1_{N×N}) *ᵥ stackedEncoded r₀`. -/
theorem rBarInf_kronecker_one_eq_ones_matrix (s : Fin M → ℝ) (p : Fin N → ℕ)
    (r₀ : Fin N → Fin M → ℝ) : (fun ki : Fin M × Fin N ↦ rBarInf s p r₀ ki.1) = (1 / (N : ℝ)) •
      ((minProjEncodedMatrix s p ⊗ₖ of (fun (_ : Fin N) (_ : Fin N) ↦ (1 : ℝ))) *ᵥ
        stackedEncoded r₀) := by
  ext ⟨k, i⟩; simp only [rBarInf_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, kronecker_apply, of_apply, mul_one, stackedEncoded_apply,
    div_eq_mul_inv, sum_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
/-- Factored Kronecker form `rBarInf ⊗ 1_N = (1 / N) (T_a ⊗ 1_N)(I_M ⊗ 1_Nᵀ) *ᵥ r(0)`. -/
theorem rBarInf_kronecker_one_eq_mul_sum (s : Fin M → ℝ) (p : Fin N → ℕ)
    (r₀ : Fin N → Fin M → ℝ) : (fun ki : Fin M × Fin N ↦ rBarInf s p r₀ ki.1) = (1 / (N : ℝ)) •
      (((minProjEncodedMatrix s p ⊗ₖ of (fun (_ : Fin N) (_ : Fin 1) ↦ (1 : ℝ))) *
        ((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ of (fun (_ : Fin 1) (_ : Fin N) ↦ (1 : ℝ)))) *ᵥ
        stackedEncoded r₀) := by
  rw [rBarInf_kronecker_one_eq_ones_matrix, ← mul_kronecker_mul, Matrix.mul_one]
  rw [show of (fun (_ : Fin N) (_ : Fin 1) ↦ (1 : ℝ)) *
    of (fun (_ : Fin 1) (_ : Fin N) ↦ (1 : ℝ)) = of (fun _ _ ↦ (1 : ℝ)) by
    ext _ _; simp [Matrix.mul_apply]]
/-- `diffStepMatrix` fixes the consensus equilibrium vector `rBarInf s p r₀ ⊗ 1_N`. -/
theorem diffStepMatrix_mulVec_rBarInf_kronecker_one (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {s : Fin M → ℝ} (hs : Function.Injective s) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M)
    (γ : ℝ) (ct : G.EdgeLabeling (Fin M)) (r₀ : Fin N → Fin M → ℝ) :
    diffStepMatrix G s p γ ct *ᵥ (fun ki : Fin M × Fin N ↦ rBarInf s p r₀ ki.1) =
      fun ki ↦ rBarInf s p r₀ ki.1 := by
  rw [diffStepMatrix_def, ← mulVec_mulVec, sub_mulVec, one_mulVec, smul_mulVec,
    blockChannelLapMatrix_mulVec_kronecker_one, smul_zero, sub_zero, rBarInf_def]
  exact channelAgentProjMatrix_mulVec_minProjEncodedMatrix_kronecker_one hs hp _
/-- Stacked disagreement trajectory $\delta(t) = r(t) - \overline{r}_\infty \otimes
\mathbf{1}_N$. -/
noncomputable def diffDisagreement (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) : Fin M × Fin N → ℝ :=
  fun ki ↦ syncEncoded G s γ p x₀ a₀ c t ki.2 ki.1 -
    rBarInf s p (fun j ↦ encodeState s (x₀ j) (a₀ j)) ki.1
theorem diffDisagreement_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (s : Fin M → ℝ)
    (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) : diffDisagreement G s γ p x₀ a₀ c t =
      fun ki ↦ syncEncoded G s γ p x₀ a₀ c t ki.2 ki.1 -
        rBarInf s p (fun j ↦ encodeState s (x₀ j) (a₀ j)) ki.1 := by rfl
@[simp, grind =] theorem diffDisagreement_apply (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (γ : ℝ) (p : Fin N → ℕ) (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) (ki : Fin M × Fin N) :
    diffDisagreement G s γ p x₀ a₀ c t ki = syncEncoded G s γ p x₀ a₀ c t ki.2 ki.1 -
      rBarInf s p (fun j ↦ encodeState s (x₀ j) (a₀ j)) ki.1 := by rfl
theorem diffDisagreement_succ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {s : Fin M → ℝ}
    (hs : Function.Injective s) (γ : ℝ) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M)
    (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) :
    diffDisagreement G s γ p x₀ a₀ c (t + 1) =
      diffStepMatrix G s p γ (c t) *ᵥ diffDisagreement G s γ p x₀ a₀ c t := by
  have hd : ∀ τ, diffDisagreement G s γ p x₀ a₀ c τ =
      stackedEncoded (syncEncoded G s γ p x₀ a₀ c τ) -
        fun ki ↦ rBarInf s p (fun j ↦ encodeState s (x₀ j) (a₀ j)) ki.1 :=
    fun _ ↦ by ext ⟨_, _⟩; simp [diffDisagreement_apply, stackedEncoded_apply]
  rw [hd (t + 1), hd t, mulVec_sub, stackedEncoded_syncEncoded_diff_succ,
    diffStepMatrix_mulVec_rBarInf_kronecker_one G hs hp γ (c t)]
/-- Expresses `diffDisagreement` along a stochastic realization as a `linearStochTrajectory`. -/
theorem diffDisagreement_eq_linearStochTrajectory {Ω : Type*} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {s : Fin M → ℝ} (hs : Function.Injective s) (γ : ℝ) {p : Fin N → ℕ}
    (hp : ∀ i : Fin N, p i + 1 ≤ M) (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ)
    (c : ℕ → Ω → G.EdgeLabeling (Fin M)) (t : ℕ) (ω : Ω) :
    diffDisagreement G s γ p x₀ a₀ (fun τ ↦ c τ ω) t =
      linearStochTrajectory (fun τ ω' ↦ toLin' (diffStepMatrix G s p γ (c τ ω')))
        (fun ki ↦ encodeState s (x₀ ki.2) (a₀ ki.2) ki.1 -
          rBarInf s p (fun j ↦ encodeState s (x₀ j) (a₀ j)) ki.1) t ω := by
  induction t with
  | zero => ext ⟨_, _⟩; simp [diffDisagreement_apply]
  | succ _ ih =>
      rw [diffDisagreement_succ G hs γ hp, linearStochTrajectory_succ, ← ih, toLin'_apply]
/-- Invariant moment-orthogonality subspace $\overline{\mathcal{S}} = \{z \in \mathbb{R}^{MN} :
(v_m \otimes \mathbf{1}_N)^T z = 0,\;\forall m \le \overline{p}\}$. -/
def diffDisagreementSubspace (N : ℕ) (s : Fin M → ℝ) (p : Fin N → ℕ) :
    Submodule ℝ (Fin M × Fin N → ℝ) where
  carrier := {z | ∀ m : Fin (minPrivacyDegree p + 1),
    ∑ ki : Fin M × Fin N, vandermondeCol s m.1 ki.1 * z ki = 0}
  zero_mem' _ := by simp
  add_mem' hx hy m := by simp only [Pi.add_apply, mul_add, sum_add_distrib, hx m, hy m, add_zero]
  smul_mem' r {x} hx m := by
    rw [show (∑ ki, vandermondeCol s m.1 ki.1 * (r • x) ki) =
      r * ∑ ki, vandermondeCol s m.1 ki.1 * x ki by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]; ring, hx m, mul_zero]
@[simp, grind =] theorem mem_diffDisagreementSubspace_iff {s : Fin M → ℝ} {p : Fin N → ℕ}
    {z : Fin M × Fin N → ℝ} : z ∈ diffDisagreementSubspace N s p ↔
      ∀ m : Fin (minPrivacyDegree p + 1),
        ∑ ki : Fin M × Fin N, vandermondeCol s m.1 ki.1 * z ki = 0 := by rfl
/-- Topological closedness of `diffDisagreementSubspace N s p`. -/
theorem isClosed_diffDisagreementSubspace (s : Fin M → ℝ) (p : Fin N → ℕ) :
    IsClosed (diffDisagreementSubspace N s p : Set (Fin M × Fin N → ℝ)) :=
  Submodule.isClosed_of_finiteDimensional (diffDisagreementSubspace N s p)
/-- Conservation of low-degree Vandermonde moments `m ≤ minPrivacyDegree p` under
`diffStepMatrix`. -/
theorem diffStepMatrix_vandermonde_moment (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {s : Fin M → ℝ} (hs : Function.Injective s) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M)
    (γ : ℝ) (ct : G.EdgeLabeling (Fin M)) (m : Fin (minPrivacyDegree p + 1))
    (z : Fin M × Fin N → ℝ) :
    (∑ ki : Fin M × Fin N, vandermondeCol s m.1 ki.1 * (diffStepMatrix G s p γ ct *ᵥ z) ki) =
      ∑ ki : Fin M × Fin N, vandermondeCol s m.1 ki.1 * z ki := by
  change (fun ki : Fin M × Fin N ↦ vandermondeCol s m.1 ki.1) ⬝ᵥ (diffStepMatrix G s p γ ct *ᵥ z)
    = (fun ki : Fin M × Fin N ↦ vandermondeCol s m.1 ki.1) ⬝ᵥ z
  rw [diffStepMatrix_def, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_channelAgentProjMatrix,
    channelAgentProjMatrix_mulVec_vandermondeCol_kronecker_one hs hp (Nat.le_of_lt_succ m.2),
    sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_mulVec,
    kroneckerVec_one_vecMul_blockChannelLapMatrix, zero_dotProduct, smul_zero, sub_zero]
/-- Forward invariance of `diffDisagreementSubspace N s p` under `diffStepMatrix`. -/
theorem diffStepMatrix_mem_diffDisagreementSubspace (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {s : Fin M → ℝ} (hs : Function.Injective s) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M)
    (γ : ℝ) (ct : G.EdgeLabeling (Fin M)) {z : Fin M × Fin N → ℝ}
    (hz : z ∈ diffDisagreementSubspace N s p) :
    diffStepMatrix G s p γ ct *ᵥ z ∈ diffDisagreementSubspace N s p :=
  fun m ↦ by rw [diffStepMatrix_vandermonde_moment G hs hp γ ct m z, hz m]
/-- The initial disagreement vector belongs to `diffDisagreementSubspace N s p`. -/
theorem initial_diffDisagreement_mem {s : Fin M → ℝ} (hs : Function.Injective s) {p : Fin N → ℕ}
    (hp : ∀ i : Fin N, p i + 1 ≤ M) (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) :
    (fun ki : Fin M × Fin N ↦ encodeState s (x₀ ki.2) (a₀ ki.2) ki.1 -
      rBarInf s p (fun j ↦ encodeState s (x₀ j) (a₀ j)) ki.1) ∈
      diffDisagreementSubspace N s p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · intro _; simp
  intro m; let r₀ : Fin N → Fin M → ℝ := fun j ↦ encodeState s (x₀ j) (a₀ j)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpBar := minPrivacyDegree_add_one_le hN hp
  have hproj : vandermondeCol s m.1 ⬝ᵥ rBarInf s p r₀ =
      vandermondeCol s m.1 ⬝ᵥ fun k ↦ (∑ j, r₀ j k) / (N : ℝ) := by
    rw [rBarInf_def, minProjEncodedMatrix_def, dotProduct_mulVec, ← mulVec_transpose,
      transpose_projEncodedMatrix,
      projEncodedMatrix_mulVec_vandermondeCol hs hpBar (Nat.le_of_lt_succ m.2)]
  simp only [mul_sub, sum_sub_distrib]; refine sub_eq_zero.mpr (Eq.symm ?_)
  calc (∑ ki : Fin M × Fin N, vandermondeCol s m.1 ki.1 * rBarInf s p r₀ ki.1)
      = (N : ℝ) * (vandermondeCol s m.1 ⬝ᵥ rBarInf s p r₀) := by
        simp [Fintype.sum_prod_type, dotProduct, mul_sum, mul_left_comm (N : ℝ)]
    _ = (N : ℝ) * (vandermondeCol s m.1 ⬝ᵥ fun k ↦ (∑ j, r₀ j k) / (N : ℝ)) := by rw [hproj]
    _ = ∑ k, vandermondeCol s m.1 k * ∑ j, r₀ j k := by
        dsimp only [dotProduct]; rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
        calc (N : ℝ) * (vandermondeCol s m.1 k * ((∑ j, r₀ j k) / (N : ℝ)))
            = vandermondeCol s m.1 k * ((∑ j, r₀ j k) / (N : ℝ) * (N : ℝ)) := by ring
          _ = vandermondeCol s m.1 k * ∑ j, r₀ j k := by rw [div_mul_cancel₀ _ hN_ne]
    _ = ∑ ki : Fin M × Fin N, vandermondeCol s m.1 ki.1 * r₀ ki.2 ki.1 := by
        simp [Fintype.sum_prod_type, mul_sum]
/-- Time-zero disagreement `diffDisagreement ... 0` lies in `diffDisagreementSubspace`. -/
theorem diffDisagreement_zero_mem (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {s : Fin M → ℝ}
    (hs : Function.Injective s) (γ : ℝ) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M)
    (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (c : ℕ → G.EdgeLabeling (Fin M)) :
    diffDisagreement G s γ p x₀ a₀ c 0 ∈ diffDisagreementSubspace N s p := by
  simpa only [diffDisagreement_def, syncEncoded_zero] using
    initial_diffDisagreement_mem hs hp x₀ a₀
/-- Disagreement invariance `diffDisagreement ... t ∈ diffDisagreementSubspace N s p` for all
`t : ℕ`. -/
theorem diffDisagreement_mem_diffDisagreementSubspace (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {s : Fin M → ℝ} (hs : Function.Injective s) (γ : ℝ) {p : Fin N → ℕ}
    (hp : ∀ i : Fin N, p i + 1 ≤ M) (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ)
    (c : ℕ → G.EdgeLabeling (Fin M)) (t : ℕ) :
    diffDisagreement G s γ p x₀ a₀ c t ∈ diffDisagreementSubspace N s p := by
  induction t with
  | zero => exact diffDisagreement_zero_mem G hs γ hp x₀ a₀ c
  | succ t ih =>
      rw [diffDisagreement_succ G hs γ hp]
      exact diffStepMatrix_mem_diffDisagreementSubspace G hs hp γ (c t) ih
/-- Channelwise zero-sum disagreement subspace $\mathcal{S} = \{z \in \mathbb{R}^{MN} :
\mathbf{1}_N^T z^k = 0,\; \forall k \in [M]\}$. -/
def zeroSumSubspaceDiff (N M : ℕ) : Submodule ℝ (Fin M × Fin N → ℝ) where
  carrier := {z | ∀ k : Fin M, ∑ i : Fin N, z (k, i) = 0}
  zero_mem' _ := by simp
  add_mem' hx hy k := by simp [sum_add_distrib, hx k, hy k]
  smul_mem' _ {_} hx k := by simp [← mul_sum, hx k]
@[simp, grind =] theorem mem_zeroSumSubspaceDiff_iff {z : Fin M × Fin N → ℝ} :
    z ∈ zeroSumSubspaceDiff N M ↔ ∀ k : Fin M, ∑ i : Fin N, z (k, i) = 0 := by rfl
/-- Consensus-direction orthogonal complement subspace $\mathcal{S}_c = \{u \otimes \mathbf{1}_N :
u \in \mathbb{R}^M,\; v_m^T u = 0\;\forall m \le \overline{p}\}$. -/
def consensusOrthSubspace (N : ℕ) (s : Fin M → ℝ) (p : Fin N → ℕ) :
    Submodule ℝ (Fin M × Fin N → ℝ) where
  carrier := {z | ∃ u : Fin M → ℝ,
    (∀ m : Fin (minPrivacyDegree p + 1), vandermondeCol s m.1 ⬝ᵥ u = 0) ∧ z = fun ki ↦ u ki.1}
  zero_mem' := ⟨0, fun _ ↦ by simp, rfl⟩
  add_mem' := by
    rintro _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
    exact ⟨u₁ + u₂, fun m ↦ by simp [dotProduct_add, hu₁ m, hu₂ m], rfl⟩
  smul_mem' := by
    rintro r _ ⟨u, hu, rfl⟩; exact ⟨r • u, fun m ↦ by simp [dotProduct_smul, hu m], rfl⟩
@[simp, grind =] theorem mem_consensusOrthSubspace_iff {s : Fin M → ℝ} {p : Fin N → ℕ}
    {z : Fin M × Fin N → ℝ} : z ∈ consensusOrthSubspace N s p ↔ ∃ u : Fin M → ℝ,
      (∀ m : Fin (minPrivacyDegree p + 1), vandermondeCol s m.1 ⬝ᵥ u = 0) ∧
        z = fun ki ↦ u ki.1 := by rfl
/-- Inclusion `zeroSumSubspaceDiff N M ≤ diffDisagreementSubspace N s p`. -/
theorem zeroSumSubspaceDiff_le_diffDisagreementSubspace (s : Fin M → ℝ) (p : Fin N → ℕ) :
    zeroSumSubspaceDiff N M ≤ diffDisagreementSubspace N s p := by
  intro z hz m; rw [Fintype.sum_prod_type]; dsimp only
  exact sum_eq_zero fun k _ ↦ by rw [← mul_sum, hz k, mul_zero]
/-- Inclusion `consensusOrthSubspace N s p ≤ diffDisagreementSubspace N s p`. -/
theorem consensusOrthSubspace_le_diffDisagreementSubspace (s : Fin M → ℝ) (p : Fin N → ℕ) :
    consensusOrthSubspace N s p ≤ diffDisagreementSubspace N s p := by
  rintro _ ⟨u, hu, rfl⟩ m
  have hsum : (∑ ki : Fin M × Fin N, vandermondeCol s m.1 ki.1 * u ki.1) =
      (N : ℝ) * (vandermondeCol s m.1 ⬝ᵥ u) := by
    simp [Fintype.sum_prod_type, dotProduct, mul_sum, mul_left_comm (N : ℝ)]
  dsimp only; rw [hsum, hu m, mul_zero]
/-- Orthogonality `dotProduct zs zsc = 0` between `zeroSumSubspaceDiff` and
`consensusOrthSubspace`. -/
theorem dotProduct_eq_zero_of_mem_zeroSum_of_mem_consensusOrth {s : Fin M → ℝ} {p : Fin N → ℕ}
    {zs zsc : Fin M × Fin N → ℝ} (hzs : zs ∈ zeroSumSubspaceDiff N M)
    (hzsc : zsc ∈ consensusOrthSubspace N s p) : dotProduct zs zsc = 0 := by
  rcases hzsc with ⟨u, _, rfl⟩; simp only [dotProduct, Fintype.sum_prod_type]
  exact sum_eq_zero fun k _ ↦ by rw [← sum_mul, hzs k, zero_mul]
/-- Disjointness of `zeroSumSubspaceDiff N M` and `consensusOrthSubspace N s p`. -/
theorem disjoint_zeroSumSubspaceDiff_consensusOrthSubspace (s : Fin M → ℝ) (p : Fin N → ℕ) :
    Disjoint (zeroSumSubspaceDiff N M) (consensusOrthSubspace N s p) := by
  rw [Submodule.disjoint_def]; intro z hzs hzsc
  have h0 := dotProduct_eq_zero_of_mem_zeroSum_of_mem_consensusOrth hzs hzsc
  exact sum_sq_eq_zero_iff.mp (by simpa [dotProduct, sq] using h0)
/-- Explicit orthogonal decomposition of any element of `diffDisagreementSubspace` into
`zeroSumSubspaceDiff` and `consensusOrthSubspace`. -/
theorem exists_decomp_diffDisagreementSubspace (hN : 1 ≤ N) {s : Fin M → ℝ} {p : Fin N → ℕ}
    {z : Fin M × Fin N → ℝ} (hz : z ∈ diffDisagreementSubspace N s p) :
    let u : Fin M → ℝ := fun k ↦ (∑ j : Fin N, z (k, j)) / (N : ℝ)
    let zs : Fin M × Fin N → ℝ := fun ki ↦ z ki - u ki.1
    let zsc : Fin M × Fin N → ℝ := fun ki ↦ u ki.1
    zs ∈ zeroSumSubspaceDiff N M ∧ zsc ∈ consensusOrthSubspace N s p ∧
      (∀ m : Fin (minPrivacyDegree p + 1), dotProduct (vandermondeCol s m.1) u = 0) ∧
      z = zs + zsc := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  let u : Fin M → ℝ := fun k ↦ (∑ j, z (k, j)) / (N : ℝ)
  have hzs : (fun ki : Fin M × Fin N ↦ z ki - u ki.1) ∈ zeroSumSubspaceDiff N M := fun k ↦ by
    simp [u, sum_sub_distrib, mul_div_cancel₀ _ hN_ne]
  have hu : ∀ m : Fin (minPrivacyDegree p + 1), vandermondeCol s m.1 ⬝ᵥ u = 0 := fun m ↦ by
    have hmul : (N : ℝ) * (vandermondeCol s m.1 ⬝ᵥ u) = 0 := by
      calc (N : ℝ) * (vandermondeCol s m.1 ⬝ᵥ u)
          = ∑ k, vandermondeCol s m.1 k * ∑ j, z (k, j) := by
            dsimp only [u, dotProduct]; rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
            calc (N : ℝ) * (vandermondeCol s m.1 k * ((∑ j, z (k, j)) / (N : ℝ)))
                = vandermondeCol s m.1 k * ((∑ j, z (k, j)) / (N : ℝ) * (N : ℝ)) := by ring
              _ = vandermondeCol s m.1 k * ∑ j, z (k, j) := by rw [div_mul_cancel₀ _ hN_ne]
        _ = ∑ ki : Fin M × Fin N, vandermondeCol s m.1 ki.1 * z ki := by
            simp [Fintype.sum_prod_type, mul_sum]
        _ = 0 := hz m
    exact (mul_eq_zero.mp hmul).resolve_left hN_ne
  exact ⟨hzs, ⟨u, hu, rfl⟩, hu, by ext _; simp⟩
/-- Direct-sum span identity `zeroSumSubspaceDiff ⊔ consensusOrthSubspace =
diffDisagreementSubspace`. -/
theorem sup_zeroSum_consensusOrth_eq_diffDisagreementSubspace (hN : 1 ≤ N)
    (s : Fin M → ℝ) (p : Fin N → ℕ) :
    zeroSumSubspaceDiff N M ⊔ consensusOrthSubspace N s p = diffDisagreementSubspace N s p := by
  refine le_antisymm (sup_le (zeroSumSubspaceDiff_le_diffDisagreementSubspace s p)
    (consensusOrthSubspace_le_diffDisagreementSubspace s p)) fun z hz ↦ ?_
  obtain ⟨hzs, hzsc, _, heq⟩ := exists_decomp_diffDisagreementSubspace hN hz
  exact heq ▸ Submodule.add_mem_sup hzs hzsc
/-- Dimension equality between `zeroSumSubspaceDiff ⊔ consensusOrthSubspace` and
`diffDisagreementSubspace`. -/
theorem finrank_sup_zeroSum_consensusOrth_eq (hN : 1 ≤ N) (s : Fin M → ℝ) (p : Fin N → ℕ) :
    Module.finrank ℝ ↥(zeroSumSubspaceDiff N M ⊔ consensusOrthSubspace N s p) =
      Module.finrank ℝ ↥(diffDisagreementSubspace N s p) := by
  rw [sup_zeroSum_consensusOrth_eq_diffDisagreementSubspace hN s p]
/-- Dimension additivity `finrank diffDisagreementSubspace = finrank zeroSumSubspaceDiff +
finrank consensusOrthSubspace`. -/
theorem finrank_diffDisagreementSubspace_eq_add (hN : 1 ≤ N) (s : Fin M → ℝ) (p : Fin N → ℕ) :
    Module.finrank ℝ ↥(diffDisagreementSubspace N s p) =
      Module.finrank ℝ ↥(zeroSumSubspaceDiff N M) +
        Module.finrank ℝ ↥(consensusOrthSubspace N s p) := by
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (zeroSumSubspaceDiff N M) (consensusOrthSubspace N s p)
  rw [sup_zeroSum_consensusOrth_eq_diffDisagreementSubspace hN s p,
    (disjoint_zeroSumSubspaceDiff_consensusOrthSubspace s p).eq_bot, finrank_bot,
    add_zero] at hadd; exact hadd
/-- Dimension formula `Module.finrank ℝ ↥(zeroSumSubspaceDiff N M) = M * N - M` when `1 ≤ N`. -/
theorem finrank_zeroSumSubspaceDiff (hN : 1 ≤ N) (M : ℕ) :
    Module.finrank ℝ ↥(zeroSumSubspaceDiff N M) = M * N - M := by
  let S : (Fin M × Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ) :=
    { toFun := fun z k ↦ ∑ i, z (k, i), map_add' := fun _ _ ↦ by ext _; simp [sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext _; simp [← mul_sum] }
  have hker : LinearMap.ker S = zeroSumSubspaceDiff N M := by ext _; simp [S, funext_iff]
  have hsurj : Function.Surjective S := fun y ↦
    ⟨fun ki ↦ if ki.2 = ⟨0, hN⟩ then y ki.1 else 0, by ext _; simp [S]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker S
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_pi,
    Module.finrank_pi] at hrn
  simp only [Fintype.card_prod, Fintype.card_fin] at hrn; omega
/-- Dimension formula `Module.finrank ℝ ↥(diffDisagreementSubspace N s p) = M * N - (pBar + 1)`
under `1 ≤ N`, injective `s`, and `∀ i, p i + 1 ≤ M`. -/
theorem finrank_diffDisagreementSubspace (hN : 1 ≤ N) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) :
    Module.finrank ℝ ↥(diffDisagreementSubspace N s p) = M * N - (minPrivacyDegree p + 1) := by
  have hpBar := minPrivacyDegree_add_one_le hN hp
  let L : (Fin M × Fin N → ℝ) →ₗ[ℝ] (Fin (minPrivacyDegree p + 1) → ℝ) :=
    { toFun := fun z m ↦ ∑ ki, vandermondeCol s m.1 ki.1 * z ki
      map_add' := fun _ _ ↦ by ext _; simp [mul_add, sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext _; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring }
  have hker : LinearMap.ker L = diffDisagreementSubspace N s p := by ext _; simp [L, funext_iff]
  have hsurj : Function.Surjective L := fun y ↦ by
    let w : Fin M → ℝ := (projCoeffMatrix s (minPrivacyDegree p))ᵀ *ᵥ y
    refine ⟨fun ki ↦ if ki.2 = ⟨0, hN⟩ then w ki.1 else 0, ?_⟩; ext m
    have hsum : (∑ ki : Fin M × Fin N,
        vandermondeCol s m.1 ki.1 * (if ki.2 = ⟨0, hN⟩ then w ki.1 else 0)) =
        ((vandermondeRect s (minPrivacyDegree p))ᵀ *ᵥ w) m := by
      simp [Fintype.sum_prod_type, mulVec, dotProduct]
    change (∑ ki : Fin M × Fin N,
        vandermondeCol s m.1 ki.1 * (if ki.2 = ⟨0, hN⟩ then w ki.1 else 0)) = y m
    have hright : (vandermondeRect s (minPrivacyDegree p))ᵀ *
        (projCoeffMatrix s (minPrivacyDegree p))ᵀ = 1 := by
      rw [← transpose_mul, projCoeffMatrix_mul_vandermondeRect hs hpBar, transpose_one]
    rw [hsum]; dsimp only [w]; rw [mulVec_mulVec, hright, one_mulVec]
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_pi,
    Module.finrank_pi] at hrn
  simp only [Fintype.card_prod, Fintype.card_fin] at hrn; omega
/-- Dimension formula `Module.finrank ℝ ↥(consensusOrthSubspace N s p) = M - (pBar + 1)` under
`1 ≤ N`, injective `s`, and `∀ i, p i + 1 ≤ M`. -/
theorem finrank_consensusOrthSubspace (hN : 1 ≤ N) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) :
    Module.finrank ℝ ↥(consensusOrthSubspace N s p) = M - (minPrivacyDegree p + 1) := by
  have _ := minPrivacyDegree_add_one_le hN hp; have _ := Nat.le_mul_of_pos_right M hN
  have hadd := finrank_diffDisagreementSubspace_eq_add hN s p
  rw [finrank_diffDisagreementSubspace hN hs hp, finrank_zeroSumSubspaceDiff hN M] at hadd; omega

section QuadraticAndConvergence
private lemma integrable_comp_properChannelChoice {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {G : SimpleGraph (Fin N)}
    {ct : Ω → ProperChannelChoice G M} (hct : Measurable ct) (g : ProperChannelChoice G M → ℝ) :
    Integrable (fun ω ↦ g (ct ω)) μ := by
  classical
  have _ : IsFiniteMeasure (μ.map ct) := Measure.isFiniteMeasure_map μ ct
  exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    hct.aemeasurable).mp Integrable.of_finite
private lemma one_sub_smul_blockChannelLapMatrix_mulVec_kronecker_one (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (ct : G.EdgeLabeling (Fin M)) (γ : ℝ) (u : Fin M → ℝ) :
    (1 - γ • blockChannelLapMatrix G ct) *ᵥ (fun ki : Fin M × Fin N ↦ u ki.1) =
      fun ki ↦ u ki.1 := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, blockChannelLapMatrix_mulVec_kronecker_one,
    smul_zero, sub_zero]
private lemma one_sub_smul_blockChannelLapMatrix_mem_zeroSumSubspaceDiff (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (ct : G.EdgeLabeling (Fin M)) (γ : ℝ) {zs : Fin M × Fin N → ℝ}
    (hzs : zs ∈ zeroSumSubspaceDiff N M) :
    (1 - γ • blockChannelLapMatrix G ct) *ᵥ zs ∈ zeroSumSubspaceDiff N M := fun k ↦ by
  simp_rw [one_sub_smul_blockChannelLapMatrix_mulVec_apply]; simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  have h : ∀ j, (∑ i, (1 - γ • channelLapMatrix G ct k) i j * zs (k, j)) = zs (k, j) := fun j ↦ by
    rw [← sum_mul, sum_col_one_sub_smul_channelLapMatrix G ct k γ j, one_mul]
  simp_rw [h]; exact hzs k
private lemma sum_sq_add_eq_of_dotProduct_eq_zero {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (horth : dotProduct x y = 0) :
    (∑ i : ι, ((x + y) i) ^ 2) = (∑ i : ι, (x i) ^ 2) + ∑ i : ι, (y i) ^ 2 := by
  have h : (∑ i, ((x + y) i) ^ 2) = ((∑ i, (x i) ^ 2) + ∑ i, (y i) ^ 2) + 2 * (x ⬝ᵥ y) := by
    simp only [Pi.add_apply, dotProduct, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [h, horth, mul_zero, add_zero]
/-- Split quadratic expectation bound `𝔼[‖diffStepMatrix *ᵥ (zs + zsc)‖^2] ≤ cBar ‖zs‖^2 +
‖zsc‖^2` on `zeroSumSubspaceDiff + consensusOrthSubspace`. -/
theorem expectation_sum_sq_diffStepMatrix_le_split {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {s : Fin M → ℝ} (hs : Function.Injective s) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {ct : Ω → ProperChannelChoice G M} (hct : Measurable ct)
    (hdist : IsUniformProperChannelDist G μ (fun ω ↦ (ct ω).coloring))
    {zs zsc : Fin M × Fin N → ℝ} (hzs : zs ∈ zeroSumSubspaceDiff N M)
    (hzsc : zsc ∈ consensusOrthSubspace N s p) :
    (∫ ω, (∑ ki : Fin M × Fin N,
      ((diffStepMatrix G s p γ (ct ω).coloring *ᵥ (zs + zsc)) ki) ^ 2) ∂μ) ≤
      consensusContractionFactor G M γ * (∑ ki : Fin M × Fin N, (zs ki) ^ 2) +
        ∑ ki : Fin M × Fin N, (zsc ki) ^ 2 := by
  obtain ⟨u, _, hzsc_eq⟩ := mem_consensusOrthSubspace_iff.mp hzsc
  have hdom : ∀ ω, (∑ ki, ((diffStepMatrix G s p γ (ct ω).coloring *ᵥ (zs + zsc)) ki) ^ 2) ≤
      (∑ ki, (((1 - γ • blockChannelLapMatrix G (ct ω).coloring) *ᵥ zs) ki) ^ 2) +
        ∑ ki, (zsc ki) ^ 2 := fun ω ↦ by
    have hinv : (1 - γ • blockChannelLapMatrix G (ct ω).coloring) *ᵥ zsc = zsc := by
      rw [hzsc_eq]
      exact one_sub_smul_blockChannelLapMatrix_mulVec_kronecker_one G (ct ω).coloring γ u
    have heq :
        (∑ ki, (((1 - γ • blockChannelLapMatrix G (ct ω).coloring) *ᵥ (zs + zsc)) ki) ^ 2) =
          (∑ ki, (((1 - γ • blockChannelLapMatrix G (ct ω).coloring) *ᵥ zs) ki) ^ 2) +
            ∑ ki, (zsc ki) ^ 2 := by
      rw [mulVec_add, hinv]; exact sum_sq_add_eq_of_dotProduct_eq_zero
        (dotProduct_eq_zero_of_mem_zeroSum_of_mem_consensusOrth
          (one_sub_smul_blockChannelLapMatrix_mem_zeroSumSubspaceDiff G (ct ω).coloring γ hzs)
          hzsc)
    rw [diffStepMatrix_def, ← mulVec_mulVec, ← heq]
    exact sum_sq_channelAgentProjMatrix_mulVec_le hs hp _
  have hint_lhs := integrable_comp_properChannelChoice μ hct
    (fun x ↦ ∑ ki, ((diffStepMatrix G s p γ x.coloring *ᵥ (zs + zsc)) ki) ^ 2)
  have hint_Y := integrable_comp_properChannelChoice μ hct
    (fun x ↦ ∑ ki, (((1 - γ • blockChannelLapMatrix G x.coloring) *ᵥ zs) ki) ^ 2)
  have hexp_Y : (∫ ω, (∑ ki,
        (((1 - γ • blockChannelLapMatrix G (ct ω).coloring) *ᵥ zs) ki) ^ 2) ∂μ) ≤
      consensusContractionFactor G M γ * ∑ ki, (zs ki) ^ 2 :=
    expectation_sum_sq_one_sub_smul_blockChannelLapMatrix_le_of_uniform G hdist hγ₀ hγ₁
      (mem_zeroSumSubspaceDiff_iff.mp hzs)
  calc (∫ ω, (∑ ki, ((diffStepMatrix G s p γ (ct ω).coloring *ᵥ (zs + zsc)) ki) ^ 2) ∂μ)
      ≤ ∫ ω, ((∑ ki, (((1 - γ • blockChannelLapMatrix G (ct ω).coloring) *ᵥ zs) ki) ^ 2) +
        ∑ ki, (zsc ki) ^ 2) ∂μ := integral_mono hint_lhs (hint_Y.add (integrable_const _)) hdom
    _ = (∫ ω, (∑ ki, (((1 - γ • blockChannelLapMatrix G (ct ω).coloring) *ᵥ zs) ki) ^ 2) ∂μ) +
        ∑ ki, (zsc ki) ^ 2 := by
        rw [integral_add hint_Y (integrable_const _), integral_const, Measure.real, measure_univ,
          ENNReal.toReal_one, one_smul]
    _ ≤ consensusContractionFactor G M γ * (∑ ki, (zs ki) ^ 2) + ∑ ki, (zsc ki) ^ 2 := by linarith
/-- Uniform strict mean-square contraction factor $\tilde{c} \in [0, 1)$ on
$\overline{\mathcal{S}}$. -/
noncomputable def diffContractionFactor (G : SimpleGraph (Fin N)) (M : ℕ) (γ : ℝ) : ℝ :=
  if N ≤ 1 then 0 else
    let cBar := consensusContractionFactor G M γ; let η := (1 - cBar) / 2
    max ((1 + η) * cBar) (1 - η / ((N : ℝ) * (1 + η)))
theorem diffContractionFactor_def (G : SimpleGraph (Fin N)) (M : ℕ) (γ : ℝ) :
    diffContractionFactor G M γ = if N ≤ 1 then 0 else
      let cBar := consensusContractionFactor G M γ; let η := (1 - cBar) / 2
      max ((1 + η) * cBar) (1 - η / ((N : ℝ) * (1 + η))) := by rfl
/-- Membership `diffContractionFactor G M γ ∈ [0, 1)` under connectedness, `2 * d_max ≤ M + 1`,
and `0 < γ < 1`. -/
theorem diffContractionFactor_mem_Ico {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hG : G.Connected) (hM : 2 * G.maxDegree ≤ M + 1) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    0 ≤ diffContractionFactor G M γ ∧ diffContractionFactor G M γ < 1 := by
  rw [diffContractionFactor_def]; split_ifs with hN1; · exact ⟨le_rfl, zero_lt_one⟩
  have _ : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨_, hc0, hc1⟩ := consensusContractionFactor_ge_maxDegree_ratio hG hM hγ₀ hγ₁
  let cBar := consensusContractionFactor G M γ; let η := (1 - cBar) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have h1η_pos : 0 < 1 + η := by linarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hden_pos : 0 < (N : ℝ) * (1 + η) := mul_pos (by linarith) h1η_pos
  have hleft_lt : (1 + η) * cBar < 1 := by
    have hid : 1 - (1 + η) * cBar = (1 - cBar) * (1 - cBar / 2) := by dsimp [η]; ring
    linarith [mul_pos (show 0 < 1 - cBar by linarith) (show 0 < 1 - cBar / 2 by linarith)]
  exact ⟨le_max_of_le_left (mul_nonneg h1η_pos.le hc0),
    max_lt hleft_lt (by linarith [div_pos hη_pos hden_pos])⟩
private lemma sq_add_ge_sub_of_pos {η : ℝ} (hη : 0 < 1 + η) (a b : ℝ) :
    (η / (1 + η)) * b ^ 2 - η * a ^ 2 ≤ (a + b) ^ 2 := by
  have hid : (a + b) ^ 2 - ((η / (1 + η)) * b ^ 2 - η * a ^ 2) =
      (1 + η) * (a + b / (1 + η)) ^ 2 := by field_simp [hη.ne']; ring
  linarith [mul_nonneg hη.le (sq_nonneg (a + b / (1 + η)))]
/-- Uniform quadratic expectation contraction `𝔼[‖diffStepMatrix *ᵥ z‖^2] ≤
diffContractionFactor * ‖z‖^2` on `diffDisagreementSubspace`. -/
theorem expectation_sum_sq_diffStepMatrix_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hG : G.Connected) (hM : 2 * G.maxDegree ≤ M + 1) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {ct : Ω → ProperChannelChoice G M} (hct : Measurable ct)
    (hdist : IsUniformProperChannelDist G μ (fun ω ↦ (ct ω).coloring))
    {z : Fin M × Fin N → ℝ} (hz : z ∈ diffDisagreementSubspace N s p) :
    (∫ ω, (∑ ki : Fin M × Fin N, ((diffStepMatrix G s p γ (ct ω).coloring *ᵥ z) ki) ^ 2) ∂μ) ≤
      diffContractionFactor G M γ * ∑ ki : Fin M × Fin N, (z ki) ^ 2 := by
  obtain ⟨i₀⟩ := hG.nonempty; have hN1_ge : 1 ≤ N := Nat.succ_le_of_lt i₀.pos
  by_cases hN_le1 : N ≤ 1
  · have hN1 : N = 1 := by omega
    subst hN1
    have hzero : ∀ ω, diffStepMatrix G s p γ (ct ω).coloring *ᵥ z = 0 := fun ω ↦ by
      let u : Fin M → ℝ := fun k ↦ z (k, 0)
      have hz_u : z = fun ki : Fin M × Fin 1 ↦ u ki.1 := by ext ⟨_, i⟩; rw [Subsingleton.elim i 0]
      have hp0 : minPrivacyDegree p = p 0 := by
        obtain ⟨ℓ, hℓ⟩ := exists_eq_minPrivacyDegree le_rfl p
        rw [Subsingleton.elim ℓ 0] at hℓ; exact hℓ.symm
      have hu_orth : ∀ m : Fin (p 0 + 1), vandermondeCol s m.1 ⬝ᵥ u = 0 := fun m ↦ by
        simpa [Fintype.sum_prod_type, dotProduct, u] using hz ⟨m.1, by omega⟩
      have hu_proj : (projEncodedMatrix s (p 0)).mulVec u = 0 :=
        projEncodedMatrix_mulVec_eq_zero_of_dotProduct_vandermondeCol_eq_zero hu_orth
      rw [hz_u, diffStepMatrix_def, ← mulVec_mulVec,
        one_sub_smul_blockChannelLapMatrix_mulVec_kronecker_one G (ct ω).coloring γ u]
      ext ⟨k, i⟩; rw [Subsingleton.elim i 0, channelAgentProjMatrix_mulVec_apply]
      exact congrFun hu_proj k
    simp [diffContractionFactor_def, hzero]
  · have _ : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨_, _, hc1⟩ := consensusContractionFactor_ge_maxDegree_ratio hG hM hγ₀ hγ₁
    let cBar := consensusContractionFactor G M γ; let η := (1 - cBar) / 2
    have hη_pos : 0 < η := by dsimp [η]; linarith
    have h1η_pos : 0 < 1 + η := by linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1_ge
    obtain ⟨ℓ, hℓ⟩ := exists_eq_minPrivacyDegree hN1_ge p
    let u : Fin M → ℝ := fun k ↦ (∑ j, z (k, j)) / (N : ℝ)
    let zs : Fin M × Fin N → ℝ := fun ki ↦ z ki - u ki.1
    let zsc : Fin M × Fin N → ℝ := fun ki ↦ u ki.1
    obtain ⟨hzs, hzsc, hu_orth, hz_eq⟩ := exists_decomp_diffDisagreementSubspace hN1_ge hz
    have hu_proj : (projEncodedMatrix s (p ℓ)).mulVec u = 0 :=
      projEncodedMatrix_mulVec_eq_zero_of_dotProduct_vandermondeCol_eq_zero
        (fun m ↦ hu_orth ⟨m.1, by omega⟩)
    have hzsc_sq : (∑ ki, (zsc ki) ^ 2) = (N : ℝ) * ∑ k, (u k) ^ 2 := by
      rw [Fintype.sum_prod_type]; dsimp only [zsc]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    have hpt : ∀ ω, (∑ ki, ((diffStepMatrix G s p γ (ct ω).coloring *ᵥ z) ki) ^ 2) ≤
        (1 + η) * (∑ ki, (((1 - γ • blockChannelLapMatrix G (ct ω).coloring) *ᵥ zs) ki) ^ 2) +
          (1 - η / ((N : ℝ) * (1 + η))) * ∑ ki, (zsc ki) ^ 2 := fun ω ↦ by
      let Y := (1 - γ • blockChannelLapMatrix G (ct ω).coloring) *ᵥ zs
      let W := (1 - γ • blockChannelLapMatrix G (ct ω).coloring) *ᵥ z
      have hW_eq : W = Y + zsc := by
        dsimp only [W, Y, zsc]; rw [hz_eq, mulVec_add,
          one_sub_smul_blockChannelLapMatrix_mulVec_kronecker_one G (ct ω).coloring γ u]
      have hW_sq : (∑ ki, (W ki) ^ 2) = (∑ ki, (Y ki) ^ 2) + ∑ ki, (zsc ki) ^ 2 := by
        rw [hW_eq]; exact sum_sq_add_eq_of_dotProduct_eq_zero
          (dotProduct_eq_zero_of_mem_zeroSum_of_mem_consensusOrth
            (one_sub_smul_blockChannelLapMatrix_mem_zeroSumSubspaceDiff G (ct ω).coloring γ hzs)
            hzsc)
      let a : Fin M → ℝ :=
        fun k ↦ Y (k, ℓ) - (projEncodedMatrix s (p ℓ)).mulVec (fun k' ↦ Y (k', ℓ)) k
      have hres_ℓ : ∀ k, W (k, ℓ) - (projEncodedMatrix s (p ℓ)).mulVec (fun k' ↦ W (k', ℓ)) k =
          a k + u k := fun k ↦ by
        have hWℓ : (fun k' ↦ W (k', ℓ)) = (fun k' ↦ Y (k', ℓ)) + u := by ext _; simp [hW_eq, zsc]
        rw [hWℓ, mulVec_add, hu_proj, add_zero]; dsimp [a]
        have hWk : W (k, ℓ) = Y (k, ℓ) + u k := by simp [hW_eq, zsc]
        linarith
      have hpyth_W := sum_sq_eq_sum_sq_channelAgentProjMatrix_add_sub hs hp W
      have hsingle : (∑ k, (a k + u k) ^ 2) ≤ ∑ i, ∑ k,
          (W (k, i) - (projEncodedMatrix s (p i)).mulVec (fun k' ↦ W (k', i)) k) ^ 2 := by
        simpa only [hres_ℓ] using single_le_sum (f := fun i : Fin N ↦ ∑ k : Fin M,
          (W (k, i) - (projEncodedMatrix s (p i)).mulVec (fun k' ↦ W (k', i)) k) ^ 2)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ ℓ)
      have hdrop : (∑ ki, ((diffStepMatrix G s p γ (ct ω).coloring *ᵥ z) ki) ^ 2) +
          ∑ k, (a k + u k) ^ 2 ≤ ∑ ki, (W ki) ^ 2 := by
        rw [diffStepMatrix_def, ← mulVec_mulVec]; linarith [hpyth_W, hsingle]
      have hsum_au : (η / (1 + η)) * (∑ k, (u k) ^ 2) - η * (∑ k, (a k) ^ 2) ≤
          ∑ k, (a k + u k) ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_le_sum fun k _ ↦ sq_add_ge_sub_of_pos h1η_pos (a k) (u k)
      have ha_le : (∑ k, (a k) ^ 2) ≤ ∑ ki, (Y ki) ^ 2 := by
        have ha1 : (∑ k, (a k) ^ 2) ≤ ∑ k, (Y (k, ℓ)) ^ 2 := by
          rw [sum_sq_eq_sum_sq_projEncodedMatrix_add_sub hs (hp ℓ) (fun k' ↦ Y (k', ℓ))]
          exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ sq_nonneg _)
        refine ha1.trans ?_; rw [Fintype.sum_prod_type, Finset.sum_comm]
        exact single_le_sum (f := fun i : Fin N ↦ ∑ k : Fin M, (Y (k, i)) ^ 2)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ ℓ)
      have hη_a := mul_le_mul_of_nonneg_left ha_le hη_pos.le
      have hu_term : (η / (1 + η)) * (∑ k, (u k) ^ 2) =
          (η / ((N : ℝ) * (1 + η))) * ∑ ki, (zsc ki) ^ 2 := by
        rw [hzsc_sq]; field_simp [hN_pos.ne', h1η_pos.ne']
      linarith
    have hint_lhs := integrable_comp_properChannelChoice μ hct
      (fun x ↦ ∑ ki, ((diffStepMatrix G s p γ x.coloring *ᵥ z) ki) ^ 2)
    have hint_Y := integrable_comp_properChannelChoice μ hct
      (fun x ↦ ∑ ki, (((1 - γ • blockChannelLapMatrix G x.coloring) *ᵥ zs) ki) ^ 2)
    have hexp_Y : (∫ ω, (∑ ki,
          (((1 - γ • blockChannelLapMatrix G (ct ω).coloring) *ᵥ zs) ki) ^ 2) ∂μ) ≤
        cBar * ∑ ki, (zs ki) ^ 2 :=
      expectation_sum_sq_one_sub_smul_blockChannelLapMatrix_le_of_uniform G hdist hγ₀.le hγ₁.le
        (mem_zeroSumSubspaceDiff_iff.mp hzs)
    have hz_pyth : (∑ ki, (z ki) ^ 2) = (∑ ki, (zs ki) ^ 2) + ∑ ki, (zsc ki) ^ 2 := by
      rw [hz_eq]; exact sum_sq_add_eq_of_dotProduct_eq_zero
        (dotProduct_eq_zero_of_mem_zeroSum_of_mem_consensusOrth hzs hzsc)
    let c₁ : ℝ := (1 + η) * cBar; let c₂ : ℝ := 1 - η / ((N : ℝ) * (1 + η))
    have hcT_eq : diffContractionFactor G M γ = max c₁ c₂ := by
      simp [diffContractionFactor_def, hN_le1, cBar, η, c₁, c₂]
    calc (∫ ω, (∑ ki, ((diffStepMatrix G s p γ (ct ω).coloring *ᵥ z) ki) ^ 2) ∂μ)
        ≤ ∫ ω, ((1 + η) * (∑ ki,
            (((1 - γ • blockChannelLapMatrix G (ct ω).coloring) *ᵥ zs) ki) ^ 2) +
          c₂ * ∑ ki, (zsc ki) ^ 2) ∂μ :=
          integral_mono hint_lhs ((hint_Y.const_mul (1 + η)).add (integrable_const _)) hpt
      _ = (1 + η) * (∫ ω, (∑ ki,
            (((1 - γ • blockChannelLapMatrix G (ct ω).coloring) *ᵥ zs) ki) ^ 2) ∂μ) +
          c₂ * ∑ ki, (zsc ki) ^ 2 := by
          rw [integral_add (hint_Y.const_mul (1 + η)) (integrable_const _), integral_const_mul,
            integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      _ ≤ c₁ * (∑ ki, (zs ki) ^ 2) + c₂ * ∑ ki, (zsc ki) ^ 2 := by
          dsimp only [c₁]; linarith [mul_le_mul_of_nonneg_left hexp_Y h1η_pos.le]
      _ ≤ diffContractionFactor G M γ * ∑ ki, (z ki) ^ 2 := by
          rw [hcT_eq, hz_pyth, mul_add]; exact add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) (sum_nonneg fun _ _ ↦ sq_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma continuous_sum_sq {ι : Type*} [Fintype ι] :
    Continuous (fun z : ι → ℝ ↦ ∑ i : ι, (z i) ^ 2) :=
  continuous_finsetSum univ fun i _ ↦ (continuous_apply i).pow 2
private lemma continuous_mulVec_const {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) :
    Continuous (fun z : ι → ℝ ↦ B *ᵥ z) :=
  show Continuous (fun z : ι → ℝ ↦ fun i ↦ ∑ j : ι, B i j * z j) from
    continuous_pi fun _ ↦ continuous_finsetSum univ fun j _ ↦
      continuous_const.mul (continuous_apply j)
private noncomputable abbrev diffLinOp {Ω : Type*} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p : Fin N → ℕ) (γ : ℝ) (c : ℕ → Ω → ProperChannelChoice G M) :
    ℕ → Ω → (Fin M × Fin N → ℝ) →ₗ[ℝ] (Fin M × Fin N → ℝ) :=
  fun τ ω ↦ toLin' (diffStepMatrix G s p γ (c τ ω).coloring)
private noncomputable def diffPrefixTrajectory (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p : Fin N → ℕ) (γ : ℝ) (z₀ : Fin M × Fin N → ℝ) :
    (t : ℕ) → (Fin t → ProperChannelChoice G M) → (Fin M × Fin N → ℝ)
  | 0, _ => z₀
  | t + 1, pref => diffStepMatrix G s p γ (pref ⟨t, Nat.lt_succ_self t⟩).coloring *ᵥ
      diffPrefixTrajectory G s p γ z₀ t (fun j ↦ pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
private lemma linearStochTrajectory_diff_eq_prefix {Ω : Type*} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s : Fin M → ℝ) (p : Fin N → ℕ) (γ : ℝ) (z₀ : Fin M × Fin N → ℝ)
    (c : ℕ → Ω → ProperChannelChoice G M) (t : ℕ) (ω : Ω) :
    linearStochTrajectory (diffLinOp G s p γ c) z₀ t ω =
      diffPrefixTrajectory G s p γ z₀ t (fun j : Fin t ↦ c j.1 ω) := by
  induction t with
  | zero => simp [diffPrefixTrajectory]
  | succ _ ih => simp [diffPrefixTrajectory, ih]
private lemma measurable_from_fin_properChannelChoice {α : Type*} [MeasurableSpace α]
    {G : SimpleGraph (Fin N)} {t : ℕ}
    (g : (Fin t → ProperChannelChoice G M) → α) : Measurable g := by
  classical
  have hsing : ∀ w₀ : Fin t → ProperChannelChoice G M, MeasurableSet ({w₀} : Set _) := fun w₀ ↦ by
    rw [show ({w₀} : Set (Fin t → ProperChannelChoice G M)) =
      ⋂ j : Fin t, (fun w : Fin t → ProperChannelChoice G M ↦ w j) ⁻¹' {w₀ j} by
      ext _; simp [funext_iff]]
    exact MeasurableSet.iInter fun j ↦ measurable_pi_apply j (MeasurableSet.of_discrete)
  intro U _; rw [show g ⁻¹' U =
    ⋃ w₀ ∈ ({w₀ : Fin t → ProperChannelChoice G M | g w₀ ∈ U} : Set _), ({w₀} : Set _) by
    ext _; simp]
  exact Set.Finite.measurableSet_biUnion (Set.toFinite _) fun w₀ _ ↦ hsing w₀
private lemma measurable_linearStochTrajectory_diff {Ω : Type*} [MeasurableSpace Ω]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (s : Fin M → ℝ) (p : Fin N → ℕ) (γ : ℝ)
    (z₀ : Fin M × Fin N → ℝ) {c : ℕ → Ω → ProperChannelChoice G M}
    (hc_meas : ∀ t, Measurable (c t)) (t : ℕ) :
    Measurable (linearStochTrajectory (diffLinOp G s p γ c) z₀ t) := by
  rw [show linearStochTrajectory (diffLinOp G s p γ c) z₀ t =
    (diffPrefixTrajectory G s p γ z₀ t) ∘ (fun ω (j : Fin t) ↦ c j.1 ω) from
    funext (linearStochTrajectory_diff_eq_prefix G s p γ z₀ c t)]
  exact (measurable_from_fin_properChannelChoice _).comp
    (measurable_pi_iff.mpr fun j ↦ hc_meas j.1)
private lemma integrable_sum_sq_linearStochTrajectory_diff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p : Fin N → ℕ) (γ : ℝ) (z₀ : Fin M × Fin N → ℝ)
    {c : ℕ → Ω → ProperChannelChoice G M} (hc_meas : ∀ t, Measurable (c t)) (t : ℕ) :
    Integrable (fun ω ↦ ∑ ki, (linearStochTrajectory (diffLinOp G s p γ c) z₀ t ω ki) ^ 2) μ := by
  let pref : Ω → (Fin t → ProperChannelChoice G M) := fun ω j ↦ c j.1 ω
  let g : (Fin t → ProperChannelChoice G M) → ℝ :=
    fun w ↦ ∑ ki, (diffPrefixTrajectory G s p γ z₀ t w ki) ^ 2
  have hg_meas : Measurable (fun ω ↦ g (pref ω)) :=
    (measurable_from_fin_properChannelChoice g).comp (measurable_pi_iff.mpr fun j ↦ hc_meas j.1)
  have hbound : ∀ ω, ‖g (pref ω)‖ ≤ ∑ w, |g w| := fun ω ↦ by
    rw [Real.norm_eq_abs]; exact single_le_sum (f := fun w ↦ |g w|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ (pref ω))
  rw [show (fun ω ↦ ∑ ki, (linearStochTrajectory (diffLinOp G s p γ c) z₀ t ω ki) ^ 2) =
    fun ω ↦ g (pref ω) by ext _; simp [g, pref, linearStochTrajectory_diff_eq_prefix]]
  exact Integrable.of_bound hg_meas.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)
private lemma indepFun_linearStochTrajectory_diff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin M → ℝ) (p : Fin N → ℕ) (γ : ℝ) (z₀ : Fin M × Fin N → ℝ)
    {c : ℕ → Ω → ProperChannelChoice G M} (hc_meas : ∀ t, Measurable (c t))
    (hc_indep : iIndepFun c μ) (t : ℕ) :
    linearStochTrajectory (diffLinOp G s p γ c) z₀ t ⟂ᵢ[μ] c t := by
  have hfin := iIndepFun.indepFun_finset (range t) ({t} : Finset ℕ) (by simp) hc_indep hc_meas
  have hg₁ : Measurable (fun u : range t → ProperChannelChoice G M ↦
      diffPrefixTrajectory G s p γ z₀ t (fun j : Fin t ↦ u ⟨j.1, mem_range.mpr j.2⟩)) :=
    (measurable_from_fin_properChannelChoice _).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hind := hfin.comp hg₁ (measurable_pi_apply ⟨t, mem_singleton_self t⟩)
  simpa [Function.comp_def, (funext (linearStochTrajectory_diff_eq_prefix G s p γ z₀ c t)).symm]
    using hind
private lemma step_integral_sum_sq_linearStochTrajectory_diff_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hG : G.Connected) (hM : 2 * G.maxDegree ≤ M + 1) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {c : ℕ → Ω → ProperChannelChoice G M} (hc_meas : ∀ t, Measurable (c t))
    (hc_indep : iIndepFun c μ)
    (hc_unif : ∀ t, IsUniformProperChannelDist G μ (fun ω ↦ (c t ω).coloring))
    {z₀ : Fin M × Fin N → ℝ} (hz₀ : z₀ ∈ diffDisagreementSubspace N s p) (t : ℕ) :
    (∫ ω, (∑ ki, (linearStochTrajectory (diffLinOp G s p γ c) z₀ (t + 1) ω ki) ^ 2) ∂μ) ≤
      diffContractionFactor G M γ *
        ∫ ω, (∑ ki, (linearStochTrajectory (diffLinOp G s p γ c) z₀ t ω ki) ^ 2) ∂μ := by
  let F : (Fin M × Fin N → ℝ) → ProperChannelChoice G M → (Fin M × Fin N → ℝ) :=
    fun x u ↦ diffStepMatrix G s p γ u.coloring *ᵥ x
  let V : (Fin M × Fin N → ℝ) → ℝ := fun x ↦ ∑ ki, (x ki) ^ 2
  have hXS : ∀ ω, linearStochTrajectory (diffLinOp G s p γ c) z₀ t ω ∈
      (diffDisagreementSubspace N s p : Set (Fin M × Fin N → ℝ)) := fun ω ↦
    linearStochTrajectory_mem_submodule hz₀ (fun τ ω' _ hx ↦
      diffStepMatrix_mem_diffDisagreementSubspace G hs hp γ (c τ ω').coloring hx) t ω
  have hΦ_meas :
      Measurable (fun q : (Fin M × Fin N → ℝ) × ProperChannelChoice G M ↦ V (F q.1 q.2)) := by
    classical
    rw [show (fun q : (Fin M × Fin N → ℝ) × ProperChannelChoice G M ↦ V (F q.1 q.2)) =
      fun q ↦ ∑ u₀ : ProperChannelChoice G M, (if q.2 = u₀ then (1 : ℝ) else 0) * V (F q.1 u₀) by
      ext ⟨_, u⟩; rw [sum_eq_single u]; · simp
      · intro _ _ hne; simp [hne.symm]
      · exact fun h ↦ False.elim (h (mem_univ u))]
    refine measurable_sum univ fun u₀ _ ↦
      ((Measurable.of_discrete (f := fun u : ProperChannelChoice G M ↦
        if u = u₀ then (1 : ℝ) else 0)).comp measurable_snd).mul
        ((continuous_sum_sq.comp (continuous_mulVec_const _)).measurable.comp measurable_fst)
  have h_cond : ∀ x ∈ (diffDisagreementSubspace N s p : Set (Fin M × Fin N → ℝ)),
      ∫ u, V (F x u) ∂(μ.map (c t)) ≤ diffContractionFactor G M γ * V x := fun x hx ↦ by
    rw [integral_map (hc_meas t).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    exact expectation_sum_sq_diffStepMatrix_le hG hM hs hp hγ₀ hγ₁ (hc_meas t) (hc_unif t) hx
  have hVNext_int : Integrable
      (fun ω ↦ V (F (linearStochTrajectory (diffLinOp G s p γ c) z₀ t ω) (c t ω))) μ := by
    simpa only [V, F, diffLinOp, linearStochTrajectory_succ, toLin'_apply] using
      integrable_sum_sq_linearStochTrajectory_diff μ G s p γ z₀ hc_meas (t + 1)
  simp only [diffLinOp, linearStochTrajectory_succ, toLin'_apply]
  exact integral_comp_le_mul_integral_of_indepFun
    (indepFun_linearStochTrajectory_diff G s p γ z₀ hc_meas hc_indep t)
    (measurable_linearStochTrajectory_diff G s p γ z₀ hc_meas t).aemeasurable
    (hc_meas t).aemeasurable hXS hΦ_meas.aestronglyMeasurable hVNext_int
    (integrable_sum_sq_linearStochTrajectory_diff μ G s p γ z₀ hc_meas t) h_cond
/-- Almost-sure distance convergence of `diffDisagreement` to the Lyapunov target set `{0}`
under general i.i.d. uniform proper channel distributions. -/
theorem ae_tendsto_infDist_diffDisagreement_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hG : G.Connected) (hM : 2 * G.maxDegree ≤ M + 1) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {c : ℕ → Ω → ProperChannelChoice G M} (hc_meas : ∀ t, Measurable (c t))
    (hc_indep : iIndepFun c μ)
    (hc_unif : ∀ t, IsUniformProperChannelDist G μ (fun ω ↦ (c t ω).coloring))
    (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ Metric.infDist
      (diffDisagreement G s γ p x₀ a₀ (fun τ ↦ (c τ ω).coloring) t)
      (lyapunovTargetSet (diffDisagreementSubspace N s p : Set (Fin M × Fin N → ℝ))
        (fun _ z ↦ ∑ ki : Fin M × Fin N, (z ki) ^ 2))) atTop (𝓝 0) := by
  obtain ⟨hc0, hc1⟩ := diffContractionFactor_mem_Ico hG hM hγ₀ hγ₁
  let z₀ : Fin M × Fin N → ℝ := fun ki ↦ encodeState s (x₀ ki.2) (a₀ ki.2) ki.1 -
    rBarInf s p (fun j ↦ encodeState s (x₀ j) (a₀ j)) ki.1
  have hz₀ := initial_diffDisagreement_mem hs hp x₀ a₀
  have h_eq : ∀ t ω, diffDisagreement G s γ p x₀ a₀ (fun τ ↦ (c τ ω).coloring) t =
      linearStochTrajectory (diffLinOp G s p γ c) z₀ t ω := fun t ω ↦
    diffDisagreement_eq_linearStochTrajectory G hs γ hp x₀ a₀ (fun τ ω' ↦ (c τ ω').coloring) t ω
  have h_ae := ae_tendsto_infDist_zero_of_step_le (μ := μ) (isClosed_diffDisagreementSubspace s p)
    continuous_sum_sq.continuousOn (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    (isRadiallyUnbounded_iff.mp
      (isRadiallyUnbounded_sum_sq (diffDisagreementSubspace N s p : Set (Fin M × Fin N → ℝ))) 0)
    (fun t ω ↦ diffDisagreement_mem_diffDisagreementSubspace G hs γ hp x₀ a₀
      (fun τ ↦ (c τ ω).coloring) t)
    (fun t ↦ by
      simp only [h_eq]; exact integrable_sum_sq_linearStochTrajectory_diff μ G s p γ z₀ hc_meas t)
    hc0 hc1
    (fun t ↦ by
      simp only [h_eq]
      exact step_integral_sum_sq_linearStochTrajectory_diff_le hG hM hs hp hγ₀ hγ₁
        hc_meas hc_indep hc_unif hz₀ t)
  simpa only [lyapunovTargetSet_const] using h_ae
/-- Simultaneous almost-sure encoded-share convergence to `rBarInf` for all initial states `x₀`
and coefficients `a₀` under any mutually independent uniform proper channel distribution. -/
theorem prop_r_converge_diff_general {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hG : G.Connected) (hM : 2 * G.maxDegree ≤ M + 1) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {c : ℕ → Ω → ProperChannelChoice G M} (hc_meas : ∀ t, Measurable (c t))
    (hc_indep : iIndepFun c μ)
    (hc_unif : ∀ t, IsUniformProperChannelDist G μ (fun ω ↦ (c t ω).coloring)) :
    ∀ᵐ ω ∂μ, ∀ (x₀ : Fin N → ℝ) (a₀ : ∀ j : Fin N, Fin (p j) → ℝ) (i : Fin N),
      Tendsto (fun t ↦ syncEncoded G s γ p x₀ a₀ (fun τ ↦ (c τ ω).coloring) t i)
        atTop (𝓝 (rBarInf s p (fun j ↦ encodeState s (x₀ j) (a₀ j)))) := by
  obtain ⟨_, hc1⟩ := diffContractionFactor_mem_Ico hG hM hγ₀ hγ₁
  have h_sub := ae_forall_subspace_tendsto_zero_of_linear_contraction (μ := μ)
    (S := diffDisagreementSubspace N s p) (A := diffLinOp G s p γ c)
    (fun z₀ _ t ↦ integrable_sum_sq_linearStochTrajectory_diff μ G s p γ z₀ hc_meas t)
    (fun z₀ hz₀ ↦ ⟨diffContractionFactor G M γ, hc1,
      step_integral_sum_sq_linearStochTrajectory_diff_le hG hM hs hp hγ₀ hγ₁
        hc_meas hc_indep hc_unif hz₀⟩)
  filter_upwards [h_sub] with ω hω x₀ a₀ i
  let z₀ : Fin M × Fin N → ℝ := fun ki ↦ encodeState s (x₀ ki.2) (a₀ ki.2) ki.1 -
    rBarInf s p (fun j ↦ encodeState s (x₀ j) (a₀ j)) ki.1
  have hlim := tendsto_pi_nhds.mp (hω z₀ (initial_diffDisagreement_mem hs hp x₀ a₀))
  refine tendsto_pi_nhds.mpr fun k ↦ ?_
  have heq : (fun t ↦ syncEncoded G s γ p x₀ a₀ (fun τ ↦ (c τ ω).coloring) t i k) = fun t ↦
      linearStochTrajectory (diffLinOp G s p γ c) z₀ t ω (k, i) +
        rBarInf s p (fun j ↦ encodeState s (x₀ j) (a₀ j)) k := by
    ext t; have hd := congrFun (diffDisagreement_eq_linearStochTrajectory G hs γ hp x₀ a₀
      (fun τ ω' ↦ (c τ ω').coloring) t ω) (k, i)
    simp only [diffDisagreement_apply] at hd; linarith
  rw [heq]; simpa using (hlim (k, i)).add tendsto_const_nhds
/-- Connected graph with bounded privacy degrees `p i + 1 ≤ M` forces `1 ≤ M`. -/
theorem one_le_channels_of_connected_of_privacy {G : SimpleGraph (Fin N)}
    (hG : G.Connected) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) : 1 ≤ M := by
  obtain ⟨i⟩ := hG.nonempty; have _ := hp i; omega
/-- Simultaneous almost-sure encoded-share convergence to `rBarInf` for general privacy degrees
under `handshakeSampleMeasure`. -/
theorem prop_r_converge_diff {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hG : G.Connected) (hM : 2 * G.maxDegree ≤ M + 1) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∀ᵐ ω ∂handshakeSampleMeasure G hM (one_le_channels_of_connected_of_privacy hG hp),
      ∀ (x₀ : Fin N → ℝ) (a₀ : ∀ j : Fin N, Fin (p j) → ℝ) (i : Fin N),
        Tendsto (fun t ↦ syncEncoded G s γ p x₀ a₀ (fun τ ↦ (ω τ).coloring) t i)
          atTop (𝓝 (rBarInf s p (fun j ↦ encodeState s (x₀ j) (a₀ j)))) :=
  prop_r_converge_diff_general hG hM hs hp hγ₀ hγ₁ (fun t ↦ measurable_pi_apply t)
    (iIndepFun_handshakeSample G hM (one_le_channels_of_connected_of_privacy hG hp))
    (isUniformProperChannelDist_handshakeSample G hM
      (one_le_channels_of_connected_of_privacy hG hp))
/-- Per-trajectory encoded-share convergence to `rBarInf` under `handshakeSampleMeasure`. -/
theorem prop_r_converge_diff_ae_tendsto {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hG : G.Connected) (hM : 2 * G.maxDegree ≤ M + 1) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (x₀ : Fin N → ℝ) (a₀ : ∀ j : Fin N, Fin (p j) → ℝ) (i : Fin N) :
    ∀ᵐ ω ∂handshakeSampleMeasure G hM (one_le_channels_of_connected_of_privacy hG hp),
      Tendsto (fun t ↦ syncEncoded G s γ p x₀ a₀ (fun τ ↦ (ω τ).coloring) t i)
        atTop (𝓝 (rBarInf s p (fun j ↦ encodeState s (x₀ j) (a₀ j)))) := by
  filter_upwards [prop_r_converge_diff hG hM hs hp hγ₀ hγ₁] with ω hω; exact hω x₀ a₀ i
/-- Steady-state scalar consensus value $x_\infty$ reached under heterogeneous privacy degrees. -/
noncomputable def xInfDiff (s : Fin M → ℝ) (p : Fin N → ℕ)
    (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) : ℝ :=
  reconstructState s univ (rBarInf s p (fun j ↦ encodeState s (x₀ j) (a₀ j)))
theorem xInfDiff_def (s : Fin M → ℝ) (p : Fin N → ℕ)
    (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) : xInfDiff s p x₀ a₀ =
      reconstructState s univ (rBarInf s p (fun j ↦ encodeState s (x₀ j) (a₀ j))) := by rfl
/-- Lagrange zero-weight expansion of `xInfDiff` matching the explicit limit formula. -/
theorem xInfDiff_eq_sum_lagrangeZeroWeight (s : Fin M → ℝ) (p : Fin N → ℕ)
    (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) : xInfDiff s p x₀ a₀ = ∑ k : Fin M,
      rBarInf s p (fun j ↦ encodeState s (x₀ j) (a₀ j)) k * lagrangeZeroWeight s univ k := by
  rw [xInfDiff_def, reconstructState_def]
/-- Uniform translation equivariance `xInfDiff s p (x₀ + δ) a₀ = xInfDiff s p x₀ a₀ + δ`. -/
theorem xInfDiff_add_const (hN : 1 ≤ N) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) (x₀ : Fin N → ℝ)
    (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (δ : ℝ) :
    xInfDiff s p (fun j ↦ x₀ j + δ) a₀ = xInfDiff s p x₀ a₀ + δ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hpBar := minPrivacyDegree_add_one_le hN hp; have hM1 : 1 ≤ M := by omega
  have havg : (fun k ↦ (∑ j, encodeState s (x₀ j + δ) (a₀ j) k) / (N : ℝ)) =
      (fun k ↦ (∑ j, encodeState s (x₀ j) (a₀ j) k) / (N : ℝ)) + δ • vandermondeCol s 0 := by
    ext k
    have hpt : ∀ j, encodeState s (x₀ j + δ) (a₀ j) k = encodeState s (x₀ j) (a₀ j) k + δ :=
      fun _ ↦ by
        rw [encodeState_apply, encodeState_apply, encodingEval_def, encodingEval_def]; ring
    simp only [hpt, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      add_div, mul_div_cancel_left₀ _ hN_ne, Pi.add_apply, Pi.smul_apply, vandermondeCol_apply,
      pow_zero, smul_eq_mul, mul_one]
  have hrbar : rBarInf s p (fun j ↦ encodeState s (x₀ j + δ) (a₀ j)) =
      rBarInf s p (fun j ↦ encodeState s (x₀ j) (a₀ j)) + δ • vandermondeCol s 0 := by
    rw [rBarInf_def, havg, mulVec_add, mulVec_smul, minProjEncodedMatrix_def,
      projEncodedMatrix_mulVec_vandermondeCol hs hpBar (Nat.zero_le _), rBarInf_def,
      minProjEncodedMatrix_def]
  rw [xInfDiff_def, hrbar, reconstructState_add, reconstructState_smul,
    reconstructState_univ_vandermondeCol_zero hs hM1, mul_one, ← xInfDiff_def]
/-- Non-triviality: for every initial coefficient profile `a₀`, `x₀ ↦ xInfDiff s p x₀ a₀` is
not constant. -/
theorem not_exists_const_xInfDiff (hN : 1 ≤ N) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) :
    ¬ ∃ c : ℝ, ∀ x₀ : Fin N → ℝ, xInfDiff s p x₀ a₀ = c := by
  rintro ⟨c, hc⟩; have h0 := hc 0; have h1 := hc (fun j ↦ (0 : Fin N → ℝ) j + 1)
  rw [xInfDiff_add_const hN hs hp 0 a₀ 1, h0] at h1; linarith
private lemma avg_encodeState_eq (s : Fin M → ℝ) (p₀ : ℕ) (x₀ : Fin N → ℝ)
    (a₀ : Fin N → Fin p₀ → ℝ) :
    (fun k ↦ (∑ j, encodeState s (x₀ j) (a₀ j) k) / (N : ℝ)) =
      encodeState s ((∑ j, x₀ j) / (N : ℝ)) (fun ℓ ↦ (∑ j, a₀ j ℓ) / (N : ℝ)) := by
  have ha : (fun ℓ ↦ (∑ j, a₀ j ℓ) / (N : ℝ)) = (N : ℝ)⁻¹ • fun ℓ ↦ ∑ j, a₀ j ℓ := by
    ext _; simp [div_eq_inv_mul]
  have hx : (∑ j, x₀ j) / (N : ℝ) = (N : ℝ)⁻¹ * ∑ j, x₀ j := div_eq_inv_mul _ _
  ext k; rw [sum_encodeState, encodeState_apply, encodeState_apply, hx, ha,
    encodingEval_smul, div_eq_inv_mul]
/-- In the equal-degree case `p = fun _ ↦ p₀`, `rBarInf` reduces to the channelwise average of
initial shares. -/
theorem rBarInf_const_degree (hN : 1 ≤ N) {s : Fin M → ℝ} (hs : Function.Injective s) {p₀ : ℕ}
    (hp₀ : p₀ + 1 ≤ M) (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ) :
    rBarInf s (fun _ : Fin N ↦ p₀) (fun j ↦ encodeState s (x₀ j) (a₀ j)) =
      fun k ↦ (∑ j : Fin N, encodeState s (x₀ j) (a₀ j) k) / (N : ℝ) := by
  rw [rBarInf_def, minProjEncodedMatrix_def, minPrivacyDegree_const hN p₀, avg_encodeState_eq,
    projEncodedMatrix_mulVec_encodeState hs hp₀]
/-- In the equal-degree case `p = fun _ ↦ p₀`, `xInfDiff` reduces to the initial state average
`(∑ j, x₀ j) / N`. -/
theorem xInfDiff_const_degree (hN : 1 ≤ N) {s : Fin M → ℝ} (hs : Function.Injective s) {p₀ : ℕ}
    (hp₀ : p₀ + 1 ≤ M) (x₀ : Fin N → ℝ) (a₀ : Fin N → Fin p₀ → ℝ) :
    xInfDiff s (fun _ : Fin N ↦ p₀) x₀ a₀ = (∑ j : Fin N, x₀ j) / (N : ℝ) := by
  rw [xInfDiff_def, rBarInf_const_degree hN hs hp₀, avg_encodeState_eq,
    reconstructState_univ_encodeState hs hp₀]
/-- General-distribution consensus convergence under distinct privacy degrees: almost surely,
simultaneously for all initial coefficient choices `a₀`, the protocol solves privacy-preserving
consensus on `xInfDiff s p x₀ a₀` with exact privacy degree `p`. -/
theorem thm_dif_degree_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected)
    (hM : 2 * G.maxDegree ≤ M + 1) {s : Fin M → ℝ} (hs : Function.Injective s)
    (hs0 : ∀ k : Fin M, s k ≠ 0) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {c : ℕ → Ω → ProperChannelChoice G M}
    (hc_meas : ∀ t, Measurable (c t)) (hc_indep : iIndepFun c μ)
    (hc_unif : ∀ t, IsUniformProperChannelDist G μ (fun ω ↦ (c t ω).coloring)) :
    ∀ᵐ ω ∂μ, ∀ a₀ : ∀ i : Fin N, Fin (p i) → ℝ, SolvesPrivacyPreservingConsensus G p
      (fun t ↦ syncEdgeEncoding G s p (c t ω).coloring
        ⟨0, one_le_channels_of_connected_of_privacy hG hp⟩)
      (fun x₀ t i ↦ syncState G s γ p x₀ a₀ (fun τ ↦ (c τ ω).coloring) t i)
      (fun x₀ ↦ xInfDiff s p x₀ a₀) := by
  obtain ⟨i₀⟩ := hG.nonempty; have hN : 1 ≤ N := Nat.succ_le_of_lt i₀.pos
  filter_upwards [prop_r_converge_diff_general hG hM hs hp hγ₀ hγ₁ hc_meas hc_indep hc_unif]
    with ω hω a₀
  rw [solvesPrivacyPreservingConsensus_iff]
  refine ⟨fun t ↦ hasExactPrivacyDegree_syncEdgeEncoding G hs hs0 p (c t ω).isProper _,
    not_exists_const_xInfDiff hN hs hp a₀, fun x₀ i ↦ ?_⟩
  have hr_lim := tendsto_pi_nhds.mp (hω x₀ a₀ i)
  have hrec_lim := tendsto_reconstructState s univ (fun k _ ↦ hr_lim k)
  have hstate_eq : (fun t ↦ reconstructState s univ
      (syncEncoded G s γ p x₀ a₀ (fun τ ↦ (c τ ω).coloring) t i)) =
      fun t ↦ syncState G s γ p x₀ a₀ (fun τ ↦ (c τ ω).coloring) t i := funext fun t ↦
    reconstructState_syncEncoded G hs γ p x₀ a₀ (fun τ ↦ (c τ ω).coloring) t i
      (by simpa using hp i)
  rwa [hstate_eq, ← xInfDiff_def] at hrec_lim
/-- Privacy-preserving consensus under heterogeneous privacy degrees on the canonical
`handshakeSampleMeasure` probability space. -/
theorem thm_dif_degree {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected)
    (hM : 2 * G.maxDegree ≤ M + 1) {s : Fin M → ℝ} (hs : Function.Injective s)
    (hs0 : ∀ k : Fin M, s k ≠ 0) {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∀ᵐ ω ∂handshakeSampleMeasure G hM (one_le_channels_of_connected_of_privacy hG hp),
      ∀ a₀ : ∀ i : Fin N, Fin (p i) → ℝ, SolvesPrivacyPreservingConsensus G p
        (fun t ↦ syncEdgeEncoding G s p (ω t).coloring
          ⟨0, one_le_channels_of_connected_of_privacy hG hp⟩)
        (fun x₀ t i ↦ syncState G s γ p x₀ a₀ (fun τ ↦ (ω τ).coloring) t i)
        (fun x₀ ↦ xInfDiff s p x₀ a₀) :=
  thm_dif_degree_general hG hM hs hs0 hp hγ₀ hγ₁ (fun t ↦ measurable_pi_apply t)
    (iIndepFun_handshakeSample G hM (one_le_channels_of_connected_of_privacy hG hp))
    (isUniformProperChannelDist_handshakeSample G hM
      (one_le_channels_of_connected_of_privacy hG hp))
/-- Per-trajectory almost-sure scalar convergence `syncState ... t i → xInfDiff s p x₀ a₀` under
`handshakeSampleMeasure`. -/
theorem thm_dif_degree_ae_tendsto {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hG : G.Connected) (hM : 2 * G.maxDegree ≤ M + 1) {s : Fin M → ℝ} (hs : Function.Injective s)
    {p : Fin N → ℕ} (hp : ∀ i : Fin N, p i + 1 ≤ M) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (x₀ : Fin N → ℝ) (a₀ : ∀ i : Fin N, Fin (p i) → ℝ) (i : Fin N) :
    ∀ᵐ ω ∂handshakeSampleMeasure G hM (one_le_channels_of_connected_of_privacy hG hp),
      Tendsto (fun t ↦ syncState G s γ p x₀ a₀ (fun τ ↦ (ω τ).coloring) t i)
        atTop (𝓝 (xInfDiff s p x₀ a₀)) := by
  filter_upwards [prop_r_converge_diff_ae_tendsto hG hM hs hp hγ₀ hγ₁ x₀ a₀ i] with ω hω
  have hr_lim := tendsto_pi_nhds.mp hω
  have hrec_lim := tendsto_reconstructState s univ (fun k _ ↦ hr_lim k)
  have hstate_eq : (fun t ↦ reconstructState s univ
      (syncEncoded G s γ p x₀ a₀ (fun τ ↦ (ω τ).coloring) t i)) =
      fun t ↦ syncState G s γ p x₀ a₀ (fun τ ↦ (ω τ).coloring) t i := funext fun t ↦
    reconstructState_syncEncoded G hs γ p x₀ a₀ (fun τ ↦ (ω τ).coloring) t i (by simpa using hp i)
  rwa [hstate_eq, ← xInfDiff_def] at hrec_lim
end QuadraticAndConvergence

end Papers.arxiv_2103_03432

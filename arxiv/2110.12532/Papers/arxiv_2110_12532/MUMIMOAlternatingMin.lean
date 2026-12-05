module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswathylakshmi P, Radha Krishna Ganti,
   "Fronthaul Compression for Uplink Massive MIMO using Matrix Decomposition", arXiv:2110.12532
   (v1), https://arxiv.org/abs/2110.12532, DOI: https://doi.org/10.1109/WCNC51071.2022.9771783.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12532.DFTSystemModel

/-!
# Multi-User MIMO Fronthaul Compression and Alternating Minimization

Formalizes the multi-user time-domain system model (Section II) and the MU-MIMO frequency-domain
block decomposition, alternating minimization algorithm (Algorithm 2), and BBU zero-forcing
recovery (Section III.B, Eqs. (5)–(7) and Eq. (10)) from Aswathylakshmi P and Radha Krishna Ganti,
*Fronthaul Compression for Uplink Massive MIMO using Matrix Decomposition* (`arXiv:2110.12532v1`).

## Main declarations

- `Papers.arxiv_2110_12532.muReceivedSignalMatrix`: time-domain multi-user received signal
  matrix `Y_sig ∈ ℂ^{N × N_r}` formed by summing circular convolutions across `N_u` users.
- `Papers.arxiv_2110_12532.muDiagBlock`, `Papers.arxiv_2110_12532.blockDiagDFT`, and
  `Papers.arxiv_2110_12532.muChannelStack`: the block-row user diagonal matrix
  `[X_f(1) ⋯ X_f(N_u)]`, block-diagonal truncated DFT `diag(F_L)`, and stacked time-domain
  channel matrix `[H_t(1)^T ⋯ H_t(N_u)^T]^T`.
- `Papers.arxiv_2110_12532.dft_muReceivedSignalMatrix`: frequency-domain block factorization
  `F_N Y_sig = [X_f(1) ⋯ X_f(N_u)] diag(F_L) [H_t(1)^T ⋯ H_t(N_u)^T]^T` (Eqs. (5)–(6)).
- `Papers.arxiv_2110_12532.muInitX`, `Papers.arxiv_2110_12532.muUpdateH`,
  `Papers.arxiv_2110_12532.muUpdateXVec`, `Papers.arxiv_2110_12532.muAltMinStep`, and
  `Papers.arxiv_2110_12532.muAltMinIter`: Algorithm 2 initialization, closed-form alternating
  updates, and iteration sequence.
- `Papers.arxiv_2110_12532.muUpdateH_optimal`, `Papers.arxiv_2110_12532.muUpdateX_optimal`,
  `Papers.arxiv_2110_12532.muAltMinStep_monotone`, and
  `Papers.arxiv_2110_12532.muAltMinIter_monotone`: global optimality of each subproblem and
  monotonic non-increase of the Frobenius objective along Algorithm 2.
- `Papers.arxiv_2110_12532.muReconstruction_smul_invariant` and
  `Papers.arxiv_2110_12532.muZFRecover_noiseless`: user-wise scalar scaling invariance of the
  BBU reconstruction (Eq. (10)) and exact noiseless zero-forcing equalization at the BBU.

## Source correspondence

- Section II (multi-user time-domain model): `muReceivedSignalMatrix`.
- Section III.B, Eqs. (5)–(6): `muDiagBlock`, `blockDiagDFT`, `muChannelStack`,
  `dft_muReceivedSignalMatrix`.
- Section III.B, Algorithm 2 & Eq. (7): `muSubcarrierChannel`, `muInitX`, `muUpdateH`,
  `muUpdateXVec`, `muUpdateX_eq_inv_of_vecMul_injective`, `muObjective`, `muStoppingCond`,
  `muAltMinStep`, `muAltMinIter`, `muUpdateH_optimal`, `muUpdateX_optimal`,
  `muAltMinStep_monotone`, `muAltMinIter_monotone`.
- Section III.B, Eq. (8) & Recovery at BBU, Eq. (10): `muCompressionRatio`,
  `muReconstructFreq`, `muReconstruction_smul_invariant`, `muZFRecover_noiseless`.

## Verification

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2110_12532

open scoped ComplexOrder Matrix Matrix.Norms.Frobenius

/-! ### Multi-User Time-Domain Model and Frequency-Domain Block Factorization -/

/-- Noise-free time-domain multi-user received signal matrix `Y_sig ∈ ℂ^{N × N_r}` at the RRH
(Section II): entry `(n, r)` is `∑_{u=0}^{N_u-1} (x_u ⊛ h_{r,u})[n]`. -/
@[expose] def muReceivedSignalMatrix {Nu N L Nr : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (x : Fin Nu → Fin N → ℂ) (Ht : Fin Nu → Matrix (Fin L) (Fin Nr) ℂ) :
    Matrix (Fin N) (Fin Nr) ℂ :=
  Matrix.of fun n r ↦ ∑ u : Fin Nu, circularConv hN (x u) (zeroPadVec hLN (fun l ↦ Ht u l r)) n

/-- Definitional unfolding of `muReceivedSignalMatrix`. -/
theorem muReceivedSignalMatrix_def {Nu N L Nr : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (x : Fin Nu → Fin N → ℂ) (Ht : Fin Nu → Matrix (Fin L) (Fin Nr) ℂ) :
    muReceivedSignalMatrix hN hLN x Ht = Matrix.of fun n r ↦
      ∑ u : Fin Nu, circularConv hN (x u) (zeroPadVec hLN (fun l ↦ Ht u l r)) n := rfl

/-- Entrywise evaluation of `muReceivedSignalMatrix`. -/
@[simp, grind =]
theorem muReceivedSignalMatrix_apply {Nu N L Nr : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (x : Fin Nu → Fin N → ℂ) (Ht : Fin Nu → Matrix (Fin L) (Fin Nr) ℂ)
    (n : Fin N) (r : Fin Nr) :
    muReceivedSignalMatrix hN hLN x Ht n r =
      ∑ u : Fin Nu, circularConv hN (x u) (zeroPadVec hLN (fun l ↦ Ht u l r)) n := rfl

/-- `muReceivedSignalMatrix` decomposes as the sum of single-user received signal matrices. -/
theorem muReceivedSignalMatrix_eq_sum_receivedSignalMatrix {Nu N L Nr : ℕ}
    (hN : 0 < N) (hLN : L ≤ N)
    (x : Fin Nu → Fin N → ℂ) (Ht : Fin Nu → Matrix (Fin L) (Fin Nr) ℂ) :
    muReceivedSignalMatrix hN hLN x Ht =
      ∑ u : Fin Nu, receivedSignalMatrix hN hLN (x u) (Ht u) := by
  ext n r
  rw [muReceivedSignalMatrix_apply, Matrix.sum_apply]
  rfl

/-- Block-row user diagonal matrix `[X_f(1) ⋯ X_f(N_u)] ∈ ℂ^{N × (N_u N)}` (Eq. (5)):
entry `(m, (u, n))` is `X u m` if `m = n` and `0` otherwise. -/
@[expose] def muDiagBlock {Nu N : ℕ} (X : Fin Nu → Fin N → ℂ) :
    Matrix (Fin N) (Fin Nu × Fin N) ℂ :=
  Matrix.of fun m p ↦ if m = p.2 then X p.1 m else 0

/-- Definitional unfolding of `muDiagBlock`. -/
theorem muDiagBlock_def {Nu N : ℕ} (X : Fin Nu → Fin N → ℂ) :
    muDiagBlock X = Matrix.of fun m p ↦ if m = p.2 then X p.1 m else 0 := rfl

/-- Entrywise evaluation of `muDiagBlock`. -/
@[simp, grind =]
theorem muDiagBlock_apply {Nu N : ℕ} (X : Fin Nu → Fin N → ℂ)
    (m : Fin N) (u : Fin Nu) (n : Fin N) :
    muDiagBlock X m (u, n) = if m = n then X u m else 0 := rfl

/-- Block-diagonal truncated DFT matrix `diag(F_L) ∈ ℂ^{(N_u N) × (N_u L)}` (Eq. (6)):
entry `((u, m), (v, l))` is `truncatedDFT N L m l` if `u = v` and `0` otherwise. -/
@[expose] noncomputable def blockDiagDFT (Nu N L : ℕ) :
    Matrix (Fin Nu × Fin N) (Fin Nu × Fin L) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then truncatedDFT N L p.2 q.2 else 0

/-- Definitional unfolding of `blockDiagDFT`. -/
theorem blockDiagDFT_def (Nu N L : ℕ) :
    blockDiagDFT Nu N L =
      Matrix.of fun p q ↦ if p.1 = q.1 then truncatedDFT N L p.2 q.2 else 0 := rfl

/-- Entrywise evaluation of `blockDiagDFT`. -/
@[simp, grind =]
theorem blockDiagDFT_apply (Nu N L : ℕ) (u : Fin Nu) (m : Fin N) (v : Fin Nu) (l : Fin L) :
    blockDiagDFT Nu N L (u, m) (v, l) = if u = v then truncatedDFT N L m l else 0 := rfl

/-- Vertically stacked multi-user time-domain channel matrix `[H_t(1)^T ⋯ H_t(N_u)^T]^T`
of shape `(N_u L) × N_r` (Eq. (6)): entry `((u, l), r)` is `Ht u l r`. -/
@[expose] def muChannelStack {Nu L Nr : ℕ} (Ht : Fin Nu → Matrix (Fin L) (Fin Nr) ℂ) :
    Matrix (Fin Nu × Fin L) (Fin Nr) ℂ :=
  Matrix.of fun p r ↦ Ht p.1 p.2 r

/-- Definitional unfolding of `muChannelStack`. -/
theorem muChannelStack_def {Nu L Nr : ℕ} (Ht : Fin Nu → Matrix (Fin L) (Fin Nr) ℂ) :
    muChannelStack Ht = Matrix.of fun p r ↦ Ht p.1 p.2 r := rfl

/-- Entrywise evaluation of `muChannelStack`. -/
@[simp, grind =]
theorem muChannelStack_apply {Nu L Nr : ℕ} (Ht : Fin Nu → Matrix (Fin L) (Fin Nr) ℂ)
    (u : Fin Nu) (l : Fin L) (r : Fin Nr) :
    muChannelStack Ht (u, l) r = Ht u l r := rfl

private lemma muDiagBlock_mul_blockDiagDFT_apply {Nu N L : ℕ}
    (X : Fin Nu → Fin N → ℂ) (m : Fin N) (v : Fin Nu) (l : Fin L) :
    (muDiagBlock X * blockDiagDFT Nu N L) m (v, l) = X v m * truncatedDFT N L m l := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [muDiagBlock_apply, blockDiagDFT_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single v]
  · rw [Finset.sum_eq_single m]
    · simp
    · intro n _ hnm
      simp [Ne.symm hnm]
    · intro hm
      exact False.elim (hm (Finset.mem_univ m))
  · intro u _ huv
    simp [huv]
  · intro hv
    exact False.elim (hv (Finset.mem_univ v))

private lemma muDiagBlock_mul_apply {Nu N Nr : ℕ}
    (X : Fin Nu → Fin N → ℂ) (B : Matrix (Fin Nu × Fin N) (Fin Nr) ℂ)
    (m : Fin N) (r : Fin Nr) :
    (muDiagBlock X * B) m r = ∑ u : Fin Nu, X u m * B (u, m) r := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single m]
  · simp
  · intro n _ hnm
    simp [Ne.symm hnm]
  · intro hm
    exact False.elim (hm (Finset.mem_univ m))

private lemma muDiagBlock_mul_blockDiagDFT_mul_apply {Nu N L Nr : ℕ}
    (X : Fin Nu → Fin N → ℂ) (H : Matrix (Fin Nu × Fin L) (Fin Nr) ℂ)
    (m : Fin N) (r : Fin Nr) :
    (muDiagBlock X * blockDiagDFT Nu N L * H) m r =
      ∑ u : Fin Nu, X u m * ∑ l : Fin L, truncatedDFT N L m l * H (u, l) r := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp_rw [muDiagBlock_mul_blockDiagDFT_apply, mul_assoc, ← Finset.mul_sum]

/-- **MU-MIMO Frequency-Domain Block Factorization (Eqs. (5)–(6))**: applying the `N × N` DFT
matrix `F_N` to the time-domain multi-user received signal matrix `Y_sig` yields
`[X_f(1) ⋯ X_f(N_u)] * diag(F_L) * [H_t(1)^T ⋯ H_t(N_u)^T]^T`. -/
theorem dft_muReceivedSignalMatrix {Nu N L Nr : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (x : Fin Nu → Fin N → ℂ) (Ht : Fin Nu → Matrix (Fin L) (Fin Nr) ℂ) :
    dftMatrixRaw N * muReceivedSignalMatrix hN hLN x Ht =
      muDiagBlock (fun u ↦ dftMatrixRaw N *ᵥ x u) * blockDiagDFT Nu N L *
        muChannelStack Ht := by
  ext m r
  rw [muReceivedSignalMatrix_eq_sum_receivedSignalMatrix, Matrix.mul_sum, Matrix.sum_apply]
  simp_rw [dft_receivedSignalMatrix, muDiagBlock_mul_blockDiagDFT_mul_apply, muChannelStack_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single m]
  · simp [mul_assoc]
  · intro j _ hjm
    simp [Ne.symm hjm]
  · intro hm
    exact False.elim (hm (Finset.mem_univ m))

/-- Noisy MU-MIMO frequency-domain model `Y_f = F_N Y_sig + W_f` (Eq. (6)). -/
theorem dft_muReceivedSignalMatrix_add_noise {Nu N L Nr : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (x : Fin Nu → Fin N → ℂ) (Ht : Fin Nu → Matrix (Fin L) (Fin Nr) ℂ)
    (Wf : Matrix (Fin N) (Fin Nr) ℂ) :
    dftMatrixRaw N * muReceivedSignalMatrix hN hLN x Ht + Wf =
      muDiagBlock (fun u ↦ dftMatrixRaw N *ᵥ x u) * blockDiagDFT Nu N L *
        muChannelStack Ht + Wf := by
  rw [dft_muReceivedSignalMatrix]

/-! ### Algorithm 2: MU-MIMO Alternating Minimization -/

/-- Subcarrier channel matrix `B_m ∈ ℂ^{N_u × N_r}` extracted from `B ∈ ℂ^{(N_u N) × N_r}`
at subcarrier `m` (Algorithm 2 footnote): entry `(u, r)` is `B (u, m) r`. -/
@[expose] def muSubcarrierChannel {Nu N Nr : ℕ}
    (B : Matrix (Fin Nu × Fin N) (Fin Nr) ℂ) (m : Fin N) :
    Matrix (Fin Nu) (Fin Nr) ℂ :=
  Matrix.of fun u r ↦ B (u, m) r

/-- Definitional unfolding of `muSubcarrierChannel`. -/
theorem muSubcarrierChannel_def {Nu N Nr : ℕ}
    (B : Matrix (Fin Nu × Fin N) (Fin Nr) ℂ) (m : Fin N) :
    muSubcarrierChannel B m = Matrix.of fun u r ↦ B (u, m) r := rfl

/-- Entrywise evaluation of `muSubcarrierChannel`. -/
@[simp, grind =]
theorem muSubcarrierChannel_apply {Nu N Nr : ℕ}
    (B : Matrix (Fin Nu × Fin N) (Fin Nr) ℂ) (m : Fin N) (u : Fin Nu) (r : Fin Nr) :
    muSubcarrierChannel B m u r = B (u, m) r := rfl

/-- Algorithm 2 initialization (line 3): set the diagonal of `X̂_0(u)` to column `cols u` of
`Y_f` for each user `u : Fin Nu`. -/
@[expose] def muInitX {Nu N Nr : ℕ} (cols : Fin Nu → Fin Nr) (Yf : Matrix (Fin N) (Fin Nr) ℂ) :
    Fin Nu → Fin N → ℂ :=
  fun u m ↦ Yf m (cols u)

/-- Definitional unfolding of `muInitX`. -/
theorem muInitX_def {Nu N Nr : ℕ} (cols : Fin Nu → Fin Nr) (Yf : Matrix (Fin N) (Fin Nr) ℂ) :
    muInitX cols Yf = fun u m ↦ Yf m (cols u) := rfl

/-- Entrywise evaluation of `muInitX`. -/
@[simp, grind =]
theorem muInitX_apply {Nu N Nr : ℕ} (cols : Fin Nu → Fin Nr) (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (u : Fin Nu) (m : Fin N) :
    muInitX cols Yf u m = Yf m (cols u) := rfl

/-- Algorithm 2 channel update (line 5, Eq. (7a)): `Ĥ_{k+1} = (X̂_k diag(F_L))† Y_f`. -/
@[expose] noncomputable def muUpdateH {Nu N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (X : Fin Nu → Fin N → ℂ) : Matrix (Fin Nu × Fin L) (Fin Nr) ℂ :=
  (muDiagBlock X * blockDiagDFT Nu N L).pinv * Yf

/-- Definitional unfolding of `muUpdateH`. -/
theorem muUpdateH_def {Nu N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (X : Fin Nu → Fin N → ℂ) :
    muUpdateH Yf X = (muDiagBlock X * blockDiagDFT Nu N L).pinv * Yf := rfl

/-- Algorithm 2 subcarrier-wise user symbol update (lines 6–9, Eq. (7b)): for each subcarrier
`m`, `x_{k+1}^T(m) = y_m^T B_m†`. -/
@[expose] noncomputable def muUpdateXVec {Nu N Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (B : Matrix (Fin Nu × Fin N) (Fin Nr) ℂ) : Fin Nu → Fin N → ℂ :=
  fun u m ↦ ((Matrix.of fun (_ : Fin 1) (r : Fin Nr) ↦ Yf m r) *
    (muSubcarrierChannel B m).pinv) 0 u

/-- Definitional unfolding of `muUpdateXVec`. -/
theorem muUpdateXVec_def {Nu N Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (B : Matrix (Fin Nu × Fin N) (Fin Nr) ℂ) :
    muUpdateXVec Yf B = fun u m ↦
      ((Matrix.of fun (_ : Fin 1) (r : Fin Nr) ↦ Yf m r) *
        (muSubcarrierChannel B m).pinv) 0 u := rfl

/-- Entrywise evaluation of `muUpdateXVec`. -/
@[simp, grind =]
theorem muUpdateXVec_apply {Nu N Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (B : Matrix (Fin Nu × Fin N) (Fin Nr) ℂ) (u : Fin Nu) (m : Fin N) :
    muUpdateXVec Yf B u m =
      ((Matrix.of fun (_ : Fin 1) (r : Fin Nr) ↦ Yf m r) *
        (muSubcarrierChannel B m).pinv) 0 u := rfl

/-- When `B_m` has full row rank `N_u` (`Function.Injective (muSubcarrierChannel B m).vecMul`), its
Moore–Penrose right pseudoinverse equals `B_mᴴ * (B_m * B_mᴴ)⁻¹`. -/
theorem muUpdateX_eq_inv_of_vecMul_injective {Nu N Nr : ℕ}
    (B : Matrix (Fin Nu × Fin N) (Fin Nr) ℂ) (m : Fin N)
    (hB : Function.Injective (muSubcarrierChannel B m).vecMul) :
    (muSubcarrierChannel B m).pinv =
      (muSubcarrierChannel B m)ᴴ *
        ((muSubcarrierChannel B m) * (muSubcarrierChannel B m)ᴴ)⁻¹ :=
  Matrix.pinv_eq_of_vecMul_injective hB

/-- Explicit right-inverse expression for `muUpdateXVec` when `B_m` has full row rank. -/
theorem muUpdateXVec_eq_inv_of_vecMul_injective {Nu N Nr : ℕ}
    (Yf : Matrix (Fin N) (Fin Nr) ℂ) (B : Matrix (Fin Nu × Fin N) (Fin Nr) ℂ)
    (u : Fin Nu) (m : Fin N)
    (hB : Function.Injective (muSubcarrierChannel B m).vecMul) :
    muUpdateXVec Yf B u m =
      ((Matrix.of fun (_ : Fin 1) (r : Fin Nr) ↦ Yf m r) *
        ((muSubcarrierChannel B m)ᴴ *
          ((muSubcarrierChannel B m) * (muSubcarrierChannel B m)ᴴ)⁻¹)) 0 u := by
  rw [muUpdateXVec_apply, muUpdateX_eq_inv_of_vecMul_injective B m hB]

/-- Frobenius-norm-squared alternating minimization objective
`‖Y_f - X̂ diag(F_L) Ĥ‖_F^2` (Eq. (7)). -/
@[expose] noncomputable def muObjective {Nu N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (X : Fin Nu → Fin N → ℂ) (H : Matrix (Fin Nu × Fin L) (Fin Nr) ℂ) : ℝ :=
  ‖Yf - muDiagBlock X * blockDiagDFT Nu N L * H‖ ^ 2

/-- Definitional unfolding of `muObjective`. -/
theorem muObjective_def {Nu N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (X : Fin Nu → Fin N → ℂ) (H : Matrix (Fin Nu × Fin L) (Fin Nr) ℂ) :
    muObjective Yf X H = ‖Yf - muDiagBlock X * blockDiagDFT Nu N L * H‖ ^ 2 := rfl

/-- Algorithm 2 stopping criterion (line 11):
`‖Y_f - X̂_k diag(F_L) Ĥ_k‖_F / ‖Y_f‖_F < ε`. -/
@[expose] noncomputable def muStoppingCond {Nu N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (X : Fin Nu → Fin N → ℂ) (H : Matrix (Fin Nu × Fin L) (Fin Nr) ℂ) (ε : ℝ) : Prop :=
  ‖Yf - muDiagBlock X * blockDiagDFT Nu N L * H‖ / ‖Yf‖ < ε

/-- Definitional unfolding of `muStoppingCond`. -/
theorem muStoppingCond_def {Nu N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (X : Fin Nu → Fin N → ℂ) (H : Matrix (Fin Nu × Fin L) (Fin Nr) ℂ) (ε : ℝ) :
    muStoppingCond Yf X H ε ↔ ‖Yf - muDiagBlock X * blockDiagDFT Nu N L * H‖ / ‖Yf‖ < ε :=
  Iff.rfl

/-- One iteration of Algorithm 2 (lines 5–9): update `Ĥ_{k+1} = muUpdateH Y_f X̂_k`, set
`B = diag(F_L) Ĥ_{k+1}`, and update `X̂_{k+1} = muUpdateXVec Y_f B`. -/
@[expose] noncomputable def muAltMinStep {Nu N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (state : (Fin Nu → Fin N → ℂ) × Matrix (Fin Nu × Fin L) (Fin Nr) ℂ) :
    (Fin Nu → Fin N → ℂ) × Matrix (Fin Nu × Fin L) (Fin Nr) ℂ :=
  let H' := muUpdateH Yf state.1
  let X' := muUpdateXVec Yf (blockDiagDFT Nu N L * H')
  (X', H')

/-- Definitional unfolding of `muAltMinStep`. -/
theorem muAltMinStep_def {Nu N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (state : (Fin Nu → Fin N → ℂ) × Matrix (Fin Nu × Fin L) (Fin Nr) ℂ) :
    muAltMinStep Yf state =
      let H' := muUpdateH Yf state.1
      let X' := muUpdateXVec Yf (blockDiagDFT Nu N L * H')
      (X', H') := rfl

/-- `k`-th iterate `(X̂_k, Ĥ_k)` of Algorithm 2 starting from `(X_0, H_0)`. -/
@[expose] noncomputable def muAltMinIter {Nu N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (X₀ : Fin Nu → Fin N → ℂ) (H₀ : Matrix (Fin Nu × Fin L) (Fin Nr) ℂ) :
    ℕ → (Fin Nu → Fin N → ℂ) × Matrix (Fin Nu × Fin L) (Fin Nr) ℂ
  | 0 => (X₀, H₀)
  | k + 1 => muAltMinStep Yf (muAltMinIter Yf X₀ H₀ k)

/-- Base case `k = 0` of `muAltMinIter`. -/
@[simp, grind =]
theorem muAltMinIter_zero {Nu N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (X₀ : Fin Nu → Fin N → ℂ) (H₀ : Matrix (Fin Nu × Fin L) (Fin Nr) ℂ) :
    muAltMinIter Yf X₀ H₀ 0 = (X₀, H₀) := rfl

/-- Inductive step `k + 1` of `muAltMinIter`. -/
@[simp, grind =]
theorem muAltMinIter_succ {Nu N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (X₀ : Fin Nu → Fin N → ℂ) (H₀ : Matrix (Fin Nu × Fin L) (Fin Nr) ℂ) (k : ℕ) :
    muAltMinIter Yf X₀ H₀ (k + 1) = muAltMinStep Yf (muAltMinIter Yf X₀ H₀ k) := rfl

/-! ### Global Subproblem Optimality and Monotone Convergence -/

/-- **Global Optimality of the Channel Update (Eq. (7a))**: `muUpdateH Y_f X` globally minimizes
`‖Y_f - X̂ diag(F_L) H‖_F^2` over all `H ∈ ℂ^{(N_u L) × N_r}`. -/
theorem muUpdateH_optimal {Nu N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (X : Fin Nu → Fin N → ℂ) (H : Matrix (Fin Nu × Fin L) (Fin Nr) ℂ) :
    muObjective Yf X (muUpdateH (L := L) Yf X) ≤ muObjective Yf X H :=
  frobenius_norm_sq_sub_pinv_mul_le (muDiagBlock X * blockDiagDFT Nu N L) Yf H

private lemma frobenius_norm_sq_sub_muDiagBlock_eq_sum {Nu N Nr : ℕ}
    (Yf : Matrix (Fin N) (Fin Nr) ℂ) (B : Matrix (Fin Nu × Fin N) (Fin Nr) ℂ)
    (X : Fin Nu → Fin N → ℂ) :
    ‖Yf - muDiagBlock X * B‖ ^ 2 =
      ∑ m : Fin N, ‖(Matrix.of fun (_ : Fin 1) (r : Fin Nr) ↦ Yf m r) -
        (Matrix.of fun (_ : Fin 1) (u : Fin Nu) ↦ X u m) * muSubcarrierChannel B m‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  rw [Matrix.sub_apply, muDiagBlock_mul_apply]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, muSubcarrierChannel_apply]

/-- **Global Optimality of the User Data Update (Eq. (7b))**: `muUpdateXVec Y_f B` globally
minimizes `‖Y_f - X̂ B‖_F^2` over all `X : Fin Nu → Fin N → ℂ`. -/
theorem muUpdateX_optimal {Nu N Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (B : Matrix (Fin Nu × Fin N) (Fin Nr) ℂ) (X : Fin Nu → Fin N → ℂ) :
    ‖Yf - muDiagBlock (muUpdateXVec Yf B) * B‖ ^ 2 ≤ ‖Yf - muDiagBlock X * B‖ ^ 2 := by
  rw [frobenius_norm_sq_sub_muDiagBlock_eq_sum, frobenius_norm_sq_sub_muDiagBlock_eq_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hrow : (Matrix.of fun (_ : Fin 1) (u : Fin Nu) ↦ muUpdateXVec Yf B u m) =
      (Matrix.of fun (_ : Fin 1) (r : Fin Nr) ↦ Yf m r) * (muSubcarrierChannel B m).pinv := by
    ext i u
    fin_cases i
    rfl
  rw [hrow]
  exact frobenius_norm_sq_sub_mul_pinv_le
    (Matrix.of fun (_ : Fin 1) (r : Fin Nr) ↦ Yf m r)
    (muSubcarrierChannel B m)
    (Matrix.of fun (_ : Fin 1) (u : Fin Nu) ↦ X u m)

/-- **One-Step Monotonicity of Algorithm 2**: one alternating minimization step does not increase
the Frobenius objective `muObjective`. -/
theorem muAltMinStep_monotone {Nu N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (state : (Fin Nu → Fin N → ℂ) × Matrix (Fin Nu × Fin L) (Fin Nr) ℂ) :
    muObjective Yf (muAltMinStep Yf state).1 (muAltMinStep Yf state).2 ≤
      muObjective Yf state.1 state.2 := by
  dsimp only [muAltMinStep]
  set H' := muUpdateH Yf state.1
  set X' := muUpdateXVec Yf (blockDiagDFT Nu N L * H')
  calc
    muObjective Yf X' H'
        = ‖Yf - muDiagBlock X' * (blockDiagDFT Nu N L * H')‖ ^ 2 := by
          rw [muObjective_def, Matrix.mul_assoc]
      _ ≤ ‖Yf - muDiagBlock state.1 * (blockDiagDFT Nu N L * H')‖ ^ 2 :=
          muUpdateX_optimal Yf (blockDiagDFT Nu N L * H') state.1
      _ = muObjective Yf state.1 H' := by
          rw [muObjective_def, Matrix.mul_assoc]
      _ ≤ muObjective Yf state.1 state.2 :=
          muUpdateH_optimal Yf state.1 state.2

/-- **Monotone Non-Increase Along Algorithm 2 Iterations**: for all `j ≤ k`,
`muObjective Y_f X̂_k Ĥ_k ≤ muObjective Y_f X̂_j Ĥ_j`. -/
theorem muAltMinIter_monotone {Nu N L Nr : ℕ} (Yf : Matrix (Fin N) (Fin Nr) ℂ)
    (X₀ : Fin Nu → Fin N → ℂ) (H₀ : Matrix (Fin Nu × Fin L) (Fin Nr) ℂ)
    {j k : ℕ} (hjk : j ≤ k) :
    muObjective Yf (muAltMinIter Yf X₀ H₀ k).1 (muAltMinIter Yf X₀ H₀ k).2 ≤
      muObjective Yf (muAltMinIter Yf X₀ H₀ j).1 (muAltMinIter Yf X₀ H₀ j).2 := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact (muAltMinStep_monotone Yf (muAltMinIter Yf X₀ H₀ m)).trans ih

/-! ### Compression Ratio, Scaling Ambiguity, and BBU Zero-Forcing Recovery -/

/-- MU-MIMO fronthaul compression ratio `CR_MU = (N N_r) / (N_u (N + L N_r))` (Eq. (8)). -/
@[expose] noncomputable def muCompressionRatio (N Nr L Nu : ℕ) : ℝ :=
  (N * Nr : ℝ) / (Nu * (N + L * Nr) : ℝ)

/-- Definitional unfolding of `muCompressionRatio`. -/
theorem muCompressionRatio_def (N Nr L Nu : ℕ) :
    muCompressionRatio N Nr L Nu = (N * Nr : ℝ) / (Nu * (N + L * Nr) : ℝ) := rfl

/-- BBU frequency-domain signal reconstruction `Ŷ_f = X̂ diag(F_L) Ĥ` (Eq. (10)). -/
@[expose] noncomputable def muReconstructFreq {Nu N L Nr : ℕ}
    (X : Fin Nu → Fin N → ℂ) (H : Matrix (Fin Nu × Fin L) (Fin Nr) ℂ) :
    Matrix (Fin N) (Fin Nr) ℂ :=
  muDiagBlock X * blockDiagDFT Nu N L * H

/-- Definitional unfolding of `muReconstructFreq`. -/
theorem muReconstructFreq_def {Nu N L Nr : ℕ}
    (X : Fin Nu → Fin N → ℂ) (H : Matrix (Fin Nu × Fin L) (Fin Nr) ℂ) :
    muReconstructFreq X H = muDiagBlock X * blockDiagDFT Nu N L * H := rfl

/-- **User-Wise Scalar Scaling Invariance of BBU Reconstruction (Eq. (10))**: scaling user `u`'s
symbol diagonal by `(λ_u)⁻¹` and user `u`'s channel block by `λ_u` for nonzero `λ_u : ℂ` leaves
the reconstructed matrix `X̂ diag(F_L) Ĥ` invariant. -/
theorem muReconstruction_smul_invariant {Nu N L Nr : ℕ}
    (X : Fin Nu → Fin N → ℂ) (H : Matrix (Fin Nu × Fin L) (Fin Nr) ℂ)
    (lam : Fin Nu → ℂ) (hlam : ∀ u, lam u ≠ 0) :
    muDiagBlock (fun u m ↦ (lam u)⁻¹ * X u m) * blockDiagDFT Nu N L *
        Matrix.of (fun (p : Fin Nu × Fin L) (r : Fin Nr) ↦ lam p.1 * H p r) =
      muDiagBlock X * blockDiagDFT Nu N L * H := by
  ext m r
  simp_rw [muDiagBlock_mul_blockDiagDFT_mul_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsum : (∑ l : Fin L, truncatedDFT N L m l * (lam u * H (u, l) r)) =
      lam u * ∑ l : Fin L, truncatedDFT N L m l * H (u, l) r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum]
  calc
    (lam u)⁻¹ * X u m * (lam u * ∑ l : Fin L, truncatedDFT N L m l * H (u, l) r)
        = ((lam u)⁻¹ * lam u) * (X u m * ∑ l : Fin L, truncatedDFT N L m l * H (u, l) r) := by
          ring
      _ = X u m * ∑ l : Fin L, truncatedDFT N L m l * H (u, l) r := by
          rw [inv_mul_cancel₀ (hlam u), one_mul]

/-- **BBU Zero-Forcing Equalization (Section III.B)**: at subcarrier `m`, when the `N_r × N_u`
subcarrier channel matrix `H_m` has full column rank (`Function.Injective Hm.mulVec`) and
`y_m = H_m *ᵥ x_m`, applying the Moore–Penrose zero-forcing equalizer `H_m†` recovers `x_m`
exactly. -/
theorem muZFRecover_noiseless {Nu Nr : ℕ} (Hm : Matrix (Fin Nr) (Fin Nu) ℂ)
    (xm : Fin Nu → ℂ) (ym : Fin Nr → ℂ)
    (hy : ym = Hm *ᵥ xm) (hHm : Function.Injective Hm.mulVec) :
    Hm.pinv *ᵥ ym = xm := by
  apply hHm
  calc
    Hm *ᵥ (Hm.pinv *ᵥ ym) = (Hm * Hm.pinv * Hm) *ᵥ xm := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = Hm *ᵥ xm := by rw [Hm.mul_pinv_mul_self]

/-- Explicit Gram-inverse form `(H_mᴴ * H_m)⁻¹ * H_mᴴ` of the BBU zero-forcing equalizer when
`H_m` has full column rank. -/
theorem muZFEqualizer_eq_inv_of_mulVec_injective {Nu Nr : ℕ}
    (Hm : Matrix (Fin Nr) (Fin Nu) ℂ) (hHm : Function.Injective Hm.mulVec) :
    Hm.pinv = (Hmᴴ * Hm)⁻¹ * Hmᴴ :=
  Matrix.pinv_eq_of_mulVec_injective hHm

end Papers.arxiv_2110_12532

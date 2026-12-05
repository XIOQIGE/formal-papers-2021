module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Brandsen, Isabelle J. Geng, Mark M.
   Wilde, Gilad Gour, "Quantum conditional entropy from information-theoretic principles",
   arXiv:2110.15330 (v1), https://arxiv.org/abs/2110.15330. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_15330.ChannelUniqueness
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Exact Gambling-Game Rewards for Special Noisy Qubit Channels

Section X and Appendix E of Sarah Brandsen, Isabelle J. Geng, Mark M. Wilde, and Gilad Gour,
*"Quantum conditional entropy from information-theoretic principles"*, `arXiv:2110.15330v1`,
formalized under standard Lean axioms (`main2.tex` lines 1287–1344
and 1843–1950).

- Special noisy qubit channels: `qubitDepolarizingChannel`, `pvmOutputChannel`, `pvmPinchChannel`,
  `amplitudeDampingChannel`, and `dephasingChannel`.
- Exact Table I & Appendix E product-pure-state (`basisState (0, 0)`) and maximally entangled
  (`maxEntangledState (Fin 2)`) gambling-game rewards for unitary, classical identity, qubit
  depolarizing, rank-one PVM output/pinching, amplitude damping, replacement, and dephasing
  channels, together with `exists_tableI_amplitudeDamping_discrepancy`. -/

public section
noncomputable section
open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2110_15330
local notation "EndMat " A:max => Matrix A A ℂ
local infixr:26 " ⟶ₘ " => fun A B => Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ
local notation "finLt " n:max w:max => Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < w

/-! ### Section X & Appendix E: Special Noisy Qubit Channels and Exact Rewards -/

/-- Qubit depolarizing channel
$\mathcal{D}_\gamma(\rho) = (1 - \gamma)\rho + \gamma \mathrm{Tr}(\rho)\mathbf{u}_2$. -/
def qubitDepolarizingChannel (γ : ℝ) : Fin 2 ⟶ₘ Fin 2 :=
  ((1 - γ : ℝ) : ℂ) • LinearMap.id + (γ : ℂ) • randomizingChannel (Fin 2) (Fin 2)

theorem qubitDepolarizingChannel_def (γ : ℝ) : qubitDepolarizingChannel γ =
    ((1 - γ : ℝ) : ℂ) • LinearMap.id + (γ : ℂ) • randomizingChannel (Fin 2) (Fin 2) := by rfl

@[simp] theorem qubitDepolarizingChannel_apply_of_trace_one {γ : ℝ} {ρ : EndMat (Fin 2)}
    (hρ : ρ.trace = 1) :
    qubitDepolarizingChannel γ ρ = ((1 - γ : ℝ) : ℂ) • ρ + (γ : ℂ) • maxMixedState (Fin 2) := by
  simp [qubitDepolarizingChannel_def, randomizingChannel_apply, hρ]

theorem isQuantumChannel_qubitDepolarizingChannel {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) :
    IsQuantumChannel (qubitDepolarizingChannel γ) := by
  refine isQuantumChannel_iff.mpr ⟨?_, isTracePreserving_iff.mpr fun X ↦ ?_⟩
  · rw [isCPMap_iff]
    have hlin : choiMatrix (qubitDepolarizingChannel γ) =
        (1 - γ) • choiMatrix (LinearMap.id : Fin 2 ⟶ₘ Fin 2) +
          γ • choiMatrix (randomizingChannel (Fin 2) (Fin 2)) := by
      ext ⟨c₁, d₁⟩ ⟨c₂, d₂⟩
      simp [qubitDepolarizingChannel_def, choiMatrix_apply, Complex.real_smul, Matrix.single_apply]
    rw [hlin]
    exact ((isCPMap_iff.mp IsQuantumChannel.id.isCPMap).smul (sub_nonneg.mpr hγ.2)).add
      ((isCPMap_iff.mp (isQuantumChannel_randomizingChannel (Fin 2) (Fin 2)).isCPMap).smul hγ.1)
  · simp [qubitDepolarizingChannel_def, randomizingChannel_apply, maxMixedState_def,
      Matrix.trace_one]; ring

/-- Projective measurement channel
$\mathcal{N}_{\hat{\Pi}}(\rho) = \sum_j \mathrm{Tr}[\Pi_j \rho]\ket{j}\!\bra{j}$
(`main2.tex:1326`). -/
def pvmOutputChannel (P : Fin (Fintype.card (Fin 2)) → EndMat (Fin 2)) : Fin 2 ⟶ₘ Fin 2 :=
  { toFun X := ∑ j, (P j * X).trace • basisState (finCongr (Fintype.card_fin 2) j)
    map_add' X Y := by simp [mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib]
    map_smul' c X := by simp [Matrix.trace_smul, mul_smul, Finset.smul_sum] }

/-- Projective pinching channel
$\mathcal{N}'_{\hat{\Pi}}(\rho) = \sum_j \mathrm{Tr}[\Pi_j \rho]\Pi_j$
(`main2.tex:1928`). -/
def pvmPinchChannel (P : Fin (Fintype.card (Fin 2)) → EndMat (Fin 2)) : Fin 2 ⟶ₘ Fin 2 :=
  { toFun X := ∑ j, (P j * X).trace • P j
    map_add' X Y := by simp [mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib]
    map_smul' c X := by simp [Matrix.trace_smul, mul_smul, Finset.smul_sum] }

private lemma exists_unitary_of_isRankOnePVM_fin2
    {P : Fin (Fintype.card (Fin 2)) → EndMat (Fin 2)} (hP : IsRankOnePVM P) :
    ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∀ j,
      P j = isometricChannel U (basisState (finCongr (Fintype.card_fin 2) j)) := by
  let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)
  obtain ⟨hPVM, hPure⟩ := isRankOnePVM_iff.mp hP
  obtain ⟨_, hsum⟩ := isProjectiveMeasurement_iff.mp hPVM
  choose v _ hv_eq using fun j ↦ isPureState_iff.mp (hPure j)
  let U : EndMat (Fin 2) := Matrix.of fun i k ↦ v (e.symm k) i
  have hU_col (j : Fin (Fintype.card (Fin 2))) :
      isometricChannel U (basisState (e j)) = P j := by
    rw [hv_eq j]; ext r s
    simp only [isometricChannel_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, U,
      Matrix.of_apply, basisState_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [Finset.sum_eq_single (e j) (fun b _ hb ↦ by simp [hb.symm]) (by simp),
      Finset.sum_eq_single (e j) (fun a _ ha ↦ by simp [ha.symm]) (by simp)]
    simp
  have hUU_adj : U * Uᴴ = 1 := by
    have hsum' : ∑ k : Fin 2, isometricChannel U (basisState k) = 1 := by
      have hs := Equiv.sum_comp e (fun k ↦ isometricChannel U (basisState k))
      rw [← hs]; simpa [hU_col] using hsum
    rw [← hsum']; ext r s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.sum_apply,
      isometricChannel_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [basisState_apply, hb.symm]) (by simp),
      Finset.sum_eq_single k (fun a _ ha ↦ by simp [basisState_apply, ha.symm]) (by simp)]
    simp [basisState_apply]
  exact ⟨U, Matrix.mem_unitaryGroup_iff.mpr hUU_adj, fun j ↦ (hU_col j).symm⟩

theorem pvmOutputChannel_eq_comp_unitary
    {P : Fin (Fintype.card (Fin 2)) → EndMat (Fin 2)} (hP : IsRankOnePVM P) :
    ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ,
      pvmOutputChannel P = (classicalIdentityChannel (Fin 2)).comp (isometricChannel Uᴴ) ∧
      pvmPinchChannel P = (isometricChannel U).comp (pvmOutputChannel P) := by
  let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)
  obtain ⟨U, hU, hU_eq⟩ := exists_unitary_of_isRankOnePVM_fin2 hP
  refine ⟨U, hU, ?_, ?_⟩
  · ext X r s
    have htr (j) : (P j * X).trace = (isometricChannel Uᴴ X) (e j) (e j) := by
      have hassoc : (U * basisState (e j) * Uᴴ) * X = U * (basisState (e j) * (Uᴴ * X)) := by
        simp only [Matrix.mul_assoc]
      rw [hU_eq j, isometricChannel_apply, show finCongr (Fintype.card_fin 2) j = e j from rfl,
        hassoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, basisState_apply,
        isometricChannel_apply, Matrix.conjTranspose_conjTranspose]
      rw [Finset.sum_eq_single (e j) (fun k _ hk ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hk.symm])
        (by simp), Finset.sum_eq_single (e j) (fun l _ hl ↦ by simp [hl.symm]) (by simp)]
      simp
    simp only [pvmOutputChannel, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      classicalIdentityChannel_apply, Matrix.sum_apply, Matrix.smul_apply, basisState_apply,
      smul_eq_mul, htr]
    have hs := Equiv.sum_comp e (fun k : Fin 2 ↦
      (isometricChannel Uᴴ X) k k * if k = r ∧ k = s then (1 : ℂ) else 0)
    change (∑ j, (isometricChannel Uᴴ X) (e j) (e j) *
      if e j = r ∧ e j = s then (1 : ℂ) else 0) = _
    rw [hs]
    by_cases hrs : r = s
    · subst hrs; rw [Finset.sum_eq_single r (fun k _ hk ↦ by simp [hk]) (by simp)]; simp
    · simp only [hrs, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = r
      · subst hk; simp [hrs]
      · simp [hk]
  · refine LinearMap.ext fun X ↦ ?_
    simp only [pvmPinchChannel, pvmOutputChannel, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, map_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hU_eq j]

theorem isQuantumChannel_pvmOutputChannel
    {P : Fin (Fintype.card (Fin 2)) → EndMat (Fin 2)} (hP : IsRankOnePVM P) :
    IsQuantumChannel (pvmOutputChannel P) := by
  obtain ⟨U, hU, hout, _⟩ := pvmOutputChannel_eq_comp_unitary hP
  have hU_iso : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU
  exact hout ▸ (isQuantumChannel_classicalIdentityChannel (Fin 2)).comp
    (isQuantumChannel_isometricChannel hU_iso)

theorem isQuantumChannel_pvmPinchChannel
    {P : Fin (Fintype.card (Fin 2)) → EndMat (Fin 2)} (hP : IsRankOnePVM P) :
    IsQuantumChannel (pvmPinchChannel P) := by
  obtain ⟨U, hU, _, hpinch⟩ := pvmOutputChannel_eq_comp_unitary hP
  exact hpinch ▸ (isQuantumChannel_isometricChannel (Matrix.mem_unitaryGroup_iff'.mp hU)).comp
    (isQuantumChannel_pvmOutputChannel hP)

theorem channelGameReward_pvmOutputChannel {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {ℓ : ℕ} {P : Fin (Fintype.card (Fin 2)) → EndMat (Fin 2)}
    (hP : IsRankOnePVM P) (p : Fin ℓ → ℝ) (ρ : Fin ℓ → EndMat (A × B)) :
    channelGameReward (pvmOutputChannel P) p ρ =
      channelGameReward (classicalIdentityChannel (Fin 2)) p ρ := by
  obtain ⟨U, hU, hout, _⟩ := pvmOutputChannel_eq_comp_unitary hP
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_iso : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hUU
  rw [hout, channelGameReward_def, channelGameReward_def]; congr 1; ext r
  refine ⟨fun ⟨ℰ, hℰ, hr⟩ ↦ ⟨(isometricChannel Uᴴ).comp ℰ,
      (isQuantumChannel_isometricChannel hU_iso).comp hℰ, by simpa [LinearMap.comp_assoc] using hr⟩,
    fun ⟨ℰ', hℰ', hr⟩ ↦ ⟨(isometricChannel U).comp ℰ',
      (isQuantumChannel_isometricChannel hUU').comp hℰ', ?_⟩⟩
  have hcomp : (isometricChannel Uᴴ).comp ((isometricChannel U).comp ℰ') = ℰ' := by
    ext X i j
    simp [isometricChannel_apply, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ U, hUU']
  simpa [LinearMap.comp_assoc, hcomp] using hr

theorem channelGameReward_pvmPinchChannel {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {ℓ : ℕ} {P : Fin (Fintype.card (Fin 2)) → EndMat (Fin 2)}
    (hP : IsRankOnePVM P) (p : Fin ℓ → ℝ) (ρ : Fin ℓ → EndMat (A × B)) :
    channelGameReward (pvmPinchChannel P) p ρ =
      channelGameReward (classicalIdentityChannel (Fin 2)) p ρ := by
  obtain ⟨U, hU, _, hpinch⟩ := pvmOutputChannel_eq_comp_unitary hP
  have hU_iso : IsIsometricChannel (isometricChannel U) :=
    isIsometricChannel_iff.mpr ⟨U, Matrix.mem_unitaryGroup_iff'.mp hU, rfl⟩
  rw [← channelGameReward_pvmOutputChannel hP, hpinch, channelGameReward_def, channelGameReward_def]
  congr 1; ext r; refine exists_congr fun ℰ ↦ and_congr_right fun _ ↦ ?_
  have heq (x : Fin ℓ) : kyFanNorm (x.val + 1)
      (tensorChannel (((isometricChannel U).comp (pvmOutputChannel P)).comp ℰ) LinearMap.id
        (ρ x)) =
      kyFanNorm (x.val + 1) (tensorChannel ((pvmOutputChannel P).comp ℰ) LinearMap.id (ρ x)) := by
    have hfact : tensorChannel (((isometricChannel U).comp (pvmOutputChannel P)).comp ℰ)
        LinearMap.id (ρ x) = tensorChannel (isometricChannel U) LinearMap.id
          (tensorChannel ((pvmOutputChannel P).comp ℰ) LinearMap.id (ρ x)) := by
      rw [tensorChannel_comp, LinearMap.comp_assoc, LinearMap.comp_id]
    rw [hfact, kyFanNorm_tensorChannel_isometric hU_iso IsIsometricChannel.id]
  simp_rw [heq]

/-- Kraus operator $K_0 = \begin{pmatrix} 1 & 0 \\ 0 & \sqrt{1 - \gamma} \end{pmatrix}$ of the
qubit amplitude damping channel. -/
def ampKraus0 (γ : ℝ) : EndMat (Fin 2) :=
  Matrix.of ![![1, 0], ![0, (Real.sqrt (1 - γ) : ℂ)]]

/-- Kraus operator $K_1 = \begin{pmatrix} 0 & \sqrt{\gamma} \\ 0 & 0 \end{pmatrix}$ of the qubit
amplitude damping channel. -/
def ampKraus1 (γ : ℝ) : EndMat (Fin 2) :=
  Matrix.of ![![0, (Real.sqrt γ : ℂ)], ![0, 0]]

/-- Qubit amplitude damping channel
$\mathcal{A}_\gamma(\rho) = K_0 \rho K_0^\dagger + K_1 \rho K_1^\dagger$. -/
def amplitudeDampingChannel (γ : ℝ) : Fin 2 ⟶ₘ Fin 2 :=
  isometricChannel (ampKraus0 γ) + isometricChannel (ampKraus1 γ)

theorem amplitudeDampingChannel_def (γ : ℝ) :
    amplitudeDampingChannel γ =
      isometricChannel (ampKraus0 γ) + isometricChannel (ampKraus1 γ) := by
  rfl

theorem amplitudeDampingChannel_matrix {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) (M : EndMat (Fin 2)) :
    amplitudeDampingChannel γ M = Matrix.of
      ![![M 0 0 + (γ : ℂ) * M 1 1, (Real.sqrt (1 - γ) : ℂ) * M 0 1],
        ![(Real.sqrt (1 - γ) : ℂ) * M 1 0, ((1 - γ : ℝ) : ℂ) * M 1 1]] := by
  have hs0 : ((Real.sqrt (1 - γ) : ℂ)) * (Real.sqrt (1 - γ) : ℂ) = 1 - (γ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hγ.2)]; push_cast; rfl
  have hs1 : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ.1]
  ext i j
  simp only [amplitudeDampingChannel_def, LinearMap.add_apply, isometricChannel_apply,
    Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> dsimp [ampKraus0, ampKraus1] <;> simp
  · linear_combination M 1 1 * hs1
  · ring
  · linear_combination M 1 1 * hs0

theorem isQuantumChannel_amplitudeDampingChannel {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) :
    IsQuantumChannel (amplitudeDampingChannel γ) := by
  refine isQuantumChannel_iff.mpr ⟨?_, isTracePreserving_iff.mpr fun M ↦ ?_⟩
  · refine isCPMap_of_kraus (ι := Fin 2) ![ampKraus0 γ, ampKraus1 γ] fun X ↦ ?_
    simp [amplitudeDampingChannel_def, isometricChannel_apply, Fin.sum_univ_two]
  · rw [amplitudeDampingChannel_matrix hγ]; simp [Matrix.trace, Fin.sum_univ_two]; ring

/-- Qubit dephasing channel
$\mathcal{F}_\gamma(\rho) = (1 - \gamma)\rho + \gamma \mathcal{I}_{\mathrm{CL}}(\rho)$. -/
def dephasingChannel (γ : ℝ) : Fin 2 ⟶ₘ Fin 2 :=
  ((1 - γ : ℝ) : ℂ) • LinearMap.id + (γ : ℂ) • classicalIdentityChannel (Fin 2)

theorem dephasingChannel_def (γ : ℝ) : dephasingChannel γ =
    ((1 - γ : ℝ) : ℂ) • LinearMap.id + (γ : ℂ) • classicalIdentityChannel (Fin 2) := by rfl

theorem isQuantumChannel_dephasingChannel {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) :
    IsQuantumChannel (dephasingChannel γ) := by
  refine isQuantumChannel_iff.mpr ⟨?_, isTracePreserving_iff.mpr fun X ↦ ?_⟩
  · rw [isCPMap_iff]
    have hlin : choiMatrix (dephasingChannel γ) =
        (1 - γ) • choiMatrix (LinearMap.id : Fin 2 ⟶ₘ Fin 2) +
          γ • choiMatrix (classicalIdentityChannel (Fin 2)) := by
      ext ⟨c₁, d₁⟩ ⟨c₂, d₂⟩
      simp [dephasingChannel_def, choiMatrix_apply, Complex.real_smul, Matrix.single_apply]
    rw [hlin]
    exact ((isCPMap_iff.mp IsQuantumChannel.id.isCPMap).smul (sub_nonneg.mpr hγ.2)).add
      ((isCPMap_iff.mp (isQuantumChannel_classicalIdentityChannel (Fin 2)).isCPMap).smul hγ.1)
  · simp [dephasingChannel_def, Matrix.trace, Fin.sum_univ_two]; ring

/-! ### Spectral Helpers for Exact Table I & Appendix E Evaluations -/

private lemma kyFanNorm_kronecker_fin1_right {E : Type*} [Fintype E] (M : EndMat E) (w : ℕ) :
    kyFanNorm w (M ⊗ₖ (1 : EndMat (Fin 1))) = kyFanNorm w M := by
  classical
  let e : E × Fin 1 ≃ E := Equiv.prodUnique E (Fin 1)
  have hiso : M ⊗ₖ (1 : EndMat (Fin 1)) = isometricChannel (permIsometry e.symm) M := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; fin_cases j₁; fin_cases j₂
    rw [isometricChannel_permIsometry_apply]; simp [e]
  rw [hiso, kyFanNorm_isometricChannel (conjTranspose_mul_permIsometry e.symm)]

private lemma kyFanNorm_aff_shift_density {α : Type*} [Fintype α] [DecidableEq α] {σ : EndMat α}
    (hσ : σ.IsDensityMatrix) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {w : ℕ}
    (hw : w ≤ Fintype.card α) :
    kyFanNorm w ((a : ℂ) • σ + (b : ℂ) • (1 : EndMat α)) = a * kyFanNorm w σ + w * b := by
  let U : EndMat α := hσ.isHermitian.eigenvectorUnitary
  have hU_mem := hσ.isHermitian.eigenvectorUnitary.2
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hσ_eq : σ = isometricChannel U
      (Matrix.diagonal fun i : α ↦ (hσ.isHermitian.eigenvalues i : ℂ)) := by
    ext i j; rw [hσ.isHermitian.apply_eq_sum_eigenvalues i j, isometricChannel_apply,
      Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, U]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) (mul_comm _ _)
  let v : α → ℝ := fun i ↦ a * hσ.isHermitian.eigenvalues i + b
  have hmat : ((a : ℂ) • σ + (b : ℂ) • (1 : EndMat α)) =
      isometricChannel U (Matrix.diagonal fun i : α ↦ (v i : ℂ)) := by
    rw [hσ_eq]; ext i j
    simp only [isometricChannel_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, v,
      Complex.ofReal_add, Complex.ofReal_mul]
    have h1 : U * (1 : EndMat α) * Uᴴ = 1 := by rw [Matrix.mul_one, hU1]
    have hlin : (a : ℂ) • (U * Matrix.diagonal (fun k ↦ (hσ.isHermitian.eigenvalues k : ℂ)) * Uᴴ) +
        (b : ℂ) • (U * (1 : EndMat α) * Uᴴ) =
        U * Matrix.diagonal (fun k ↦ (a : ℂ) * (hσ.isHermitian.eigenvalues k : ℂ) + (b : ℂ)) *
          Uᴴ := by
      ext r s; simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_add, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
    have hlin_ij := congrArg (fun M ↦ M i j) hlin
    rw [h1] at hlin_ij; simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hlin_ij
  let e : Fin (Fintype.card α) ≃ α := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card α))
  have he (k : Fin (Fintype.card α)) : v (e k) = a * hσ.isHermitian.eigenvalues₀ k + b := by
    dsimp [v, Matrix.IsHermitian.eigenvalues]; rw [Equiv.symm_apply_apply]
  have hv_nn (i : α) : 0 ≤ v i :=
    add_nonneg (mul_nonneg ha (hσ.posSemidef.eigenvalues_nonneg i)) hb
  have hanti : Antitone (v ∘ e) := fun k₁ k₂ hk ↦ by
    change v (e k₂) ≤ v (e k₁); rw [he k₁, he k₂]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hσ.isHermitian.eigenvalues₀_antitone hk) ha) b
  rw [hmat, kyFanNorm_isometricChannel hU2, kyFanNorm_diagonal_of_antitone hv_nn e hanti w,
    PosSemidef.kyFanNorm_eq_sum_eigenvalues₀ hσ.posSemidef w]
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const]
  have hcard : (finLt (Fintype.card α) w).card = w := by
    have hbij : finLt (Fintype.card α) w =
        (Finset.range w).attach.map ⟨fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans_le hw⟩,
          fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hk ↦ ⟨k.val, hk, rfl⟩, fun ⟨m, hm, hmk⟩ ↦ hmk ▸ hm⟩
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
  rw [hcard, nsmul_eq_mul]

private lemma kyFanNorm_two_eigenvalues_fin4 {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    {M : EndMat (Fin 2 × Fin 2)} {U : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ} (hU : Uᴴ * U = 1)
    (hM : M = isometricChannel U (Matrix.diagonal fun k : Fin 4 ↦
      ((![1 - γ / 2, γ / 2, 0, 0] k : ℝ) : ℂ))) :
    kyFanNorm 1 M = 1 - γ / 2 ∧ ∀ w : ℕ, 2 ≤ w → kyFanNorm w M = 1 := by
  let d : Fin 4 → ℝ := ![1 - γ / 2, γ / 2, 0, 0]
  have hd_nn (k : Fin 4) : 0 ≤ d k := by fin_cases k <;> dsimp [d] <;> linarith [hγ.1, hγ.2]
  have hd_anti : Antitone (d ∘ Equiv.refl (Fin 4)) := fun i j hij ↦ by
    change d j ≤ d i
    fin_cases i <;> fin_cases j <;> dsimp [d] <;>
      first | exact absurd hij (by decide) | linarith [hγ.1, hγ.2]
  rw [hM]
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rw [kyFanNorm_isometricChannel hU, kyFanNorm_diagonal_of_antitone hd_nn (Equiv.refl _)
      hd_anti 1, Finset.sum_eq_single (0 : Fin 4)
        (fun k hk hne ↦ absurd (Fin.ext (Nat.lt_one_iff.mp (Finset.mem_filter.mp hk).2)) hne)
        (by simp)]; rfl
  · rw [kyFanNorm_isometricChannel hU, kyFanNorm_diagonal_of_antitone hd_nn (Equiv.refl _)
      hd_anti w]
    have hsub : ({0, 1} : Finset (Fin 4)) ⊆ finLt 4 w := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp <;> omega
    rw [← Finset.sum_subset hsub fun k _ hnk ↦ by fin_cases k <;> simp [d] at hnk ⊢]
    rw [Finset.sum_pair (by decide)]; dsimp [d]; ring

/-! ### Product Pure State Game (`basisState (0, 0)` on `Fin 2 × Fin 1`) -/

section ProductPureGame
variable {p : Fin 2 → ℝ}

private lemma productPureEnsemble (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    IsChannelGameEnsemble p (fun _ ↦ basisState ((0 : Fin 2), (0 : Fin 1))) :=
  ⟨hp, hp_sum, fun _ ↦ isDensityMatrix_basisState _⟩

private lemma basisState_zero_zero_eq_kronecker :
    basisState ((0 : Fin 2), (0 : Fin 1)) = basisState (0 : Fin 2) ⊗ₖ (1 : EndMat (Fin 1)) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; fin_cases b₁; fin_cases b₂; simp [basisState_apply]

private lemma channelGameReward_productPure_eq_one_of_fixes_zero {𝒩 : Fin 2 ⟶ₘ Fin 2}
    (h𝒩 : IsQuantumChannel 𝒩) (h0 : IsPureState (𝒩 (basisState 0)))
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    channelGameReward 𝒩 p (fun _ ↦ basisState ((0 : Fin 2), (0 : Fin 1))) = 1 := by
  have hE := productPureEnsemble hp hp_sum
  refine le_antisymm (channelGameReward_le_one h𝒩 hE) ?_
  have hle := le_channelGameReward h𝒩 IsQuantumChannel.id hp hE.2.2
  have hterm (x : Fin 2) : kyFanNorm (x.val + 1)
      (tensorChannel (𝒩.comp LinearMap.id) LinearMap.id (basisState ((0 : Fin 2), (0 : Fin 1)))) =
      1 := by
    rw [LinearMap.comp_id, basisState_zero_zero_eq_kronecker, tensorChannel_kronecker,
      LinearMap.id_apply, kyFanNorm_kronecker_fin1_right,
      kyFanNorm_of_isPureState h0 (Nat.succ_pos _)]
  simp_rw [hterm, mul_one] at hle; exact hp_sum ▸ hle

/-- Table I row 1 & Appendix E.1 (`main2.tex:1296, 1844–1850`): Every unitary qubit channel has
product-state game reward `1`. -/
theorem channelGameReward_unitary_productPure {𝒰 : Fin 2 ⟶ₘ Fin 2}
    (h𝒰 : IsUnitaryChannel 𝒰) (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    channelGameReward 𝒰 p (fun _ ↦ basisState ((0 : Fin 2), (0 : Fin 1))) = 1 := by
  rcases isUnitaryChannel_iff.mp h𝒰 with ⟨U, hU, rfl⟩
  have hpure : IsPureState (isometricChannel U (basisState 0)) := by
    refine isPureState_iff.mpr ⟨fun i ↦ U i 0, ?_, ?_⟩
    · have h1 : (U 0 0).re * (U 0 0).re + (U 0 0).im * (U 0 0).im +
          ((U 1 0).re * (U 1 0).re + (U 1 0).im * (U 1 0).im) = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using
          congrArg (fun M : EndMat (Fin 2) ↦ (M 0 0).re) (Matrix.mem_unitaryGroup_iff'.mp hU)
      rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      exact h1
    · ext i j; simp [isometricChannel_apply, Matrix.mul_apply, Fin.sum_univ_two, basisState_apply,
        Matrix.vecMulVec_apply]
  exact channelGameReward_productPure_eq_one_of_fixes_zero h𝒰.isQuantumChannel hpure hp hp_sum

/-- Table I row 2 (`main2.tex:1298`): The qubit classical identity channel has product-state game
reward `1`. -/
theorem channelGameReward_classicalIdentity_productPure (hp : ∀ x, 0 ≤ p x)
    (hp_sum : ∑ x, p x = 1) :
    channelGameReward (classicalIdentityChannel (Fin 2)) p
      (fun _ ↦ basisState ((0 : Fin 2), (0 : Fin 1))) = 1 :=
  channelGameReward_productPure_eq_one_of_fixes_zero
    (isQuantumChannel_classicalIdentityChannel (Fin 2))
    (by rw [classicalIdentityChannel_basisState]; exact isPureState_basisState 0) hp hp_sum

/-- Table I row 3 & Appendix E.2 (`main2.tex:1300, 1861–1868`): Product-state game reward of the
qubit depolarizing channel $\mathcal{D}_\gamma$ equals $1 - \gamma p_0 / 2$. -/
theorem channelGameReward_qubitDepolarizing_productPure {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    channelGameReward (qubitDepolarizingChannel γ) p
      (fun _ ↦ basisState ((0 : Fin 2), (0 : Fin 1))) = 1 - γ * (p 0 / 2) := by
  have hD := isQuantumChannel_qubitDepolarizingChannel hγ
  have hE := productPureEnsemble hp hp_sum
  have hp1 : p 1 = 1 - p 0 := by have := hp_sum; rw [Fin.sum_univ_two] at this; linarith
  have hval (ℰ : Fin 2 ⟶ₘ Fin 2) (hℰ : IsQuantumChannel ℰ) :
      (∑ x : Fin 2, p x * kyFanNorm (x.val + 1)
        (tensorChannel ((qubitDepolarizingChannel γ).comp ℰ) LinearMap.id
          (basisState ((0 : Fin 2), (0 : Fin 1))))) =
        (1 - γ) * p 0 * kyFanNorm 1 (ℰ (basisState 0)) +
          ((1 - γ / 2) * p 0 + (1 - p 0) - (1 - γ) * p 0) := by
    have hω : (ℰ (basisState 0)).IsDensityMatrix :=
      hℰ.isDensityMatrix (isDensityMatrix_basisState 0)
    have hmat : qubitDepolarizingChannel γ (ℰ (basisState 0)) =
        ((1 - γ : ℝ) : ℂ) • ℰ (basisState 0) + ((γ / 2 : ℝ) : ℂ) • (1 : EndMat (Fin 2)) := by
      rw [qubitDepolarizingChannel_apply_of_trace_one hω.trace, maxMixedState_def]
      ext i j; simp [Matrix.smul_apply, smul_eq_mul]; ring
    rw [Fin.sum_univ_two, basisState_zero_zero_eq_kronecker]
    simp only [tensorChannel_kronecker, LinearMap.comp_apply, LinearMap.id_apply,
      kyFanNorm_kronecker_fin1_right, hmat, Fin.val_zero, Fin.val_one]
    rw [kyFanNorm_aff_shift_density hω (sub_nonneg.mpr hγ.2) (by linarith [hγ.1])
        (by decide : 1 ≤ Fintype.card (Fin 2)),
      kyFanNorm_aff_shift_density hω (sub_nonneg.mpr hγ.2) (by linarith [hγ.1])
        (by decide : 2 ≤ Fintype.card (Fin 2)),
      IsDensityMatrix.kyFanNorm_of_card_le hω (by decide : Fintype.card (Fin 2) ≤ 2), hp1]
    push_cast; ring
  apply le_antisymm
  · rw [channelGameReward_le_iff hD hp hE.2.2]; intro ℰ hℰ
    have hω := hℰ.isDensityMatrix (isDensityMatrix_basisState 0)
    have h1 := kyFanNorm_le_one_of_isDensityMatrix hω 1
    have hnn : 0 ≤ (1 - γ) * p 0 := mul_nonneg (sub_nonneg.mpr hγ.2) (hp 0)
    linarith [hval ℰ hℰ, mul_le_mul_of_nonneg_left h1 hnn]
  · have hle := le_channelGameReward hD IsQuantumChannel.id hp hE.2.2
    rw [hval LinearMap.id IsQuantumChannel.id, LinearMap.id_apply,
      kyFanNorm_of_isPureState (isPureState_basisState 0) le_rfl] at hle
    linarith

/-- Table I row 4 & Appendix E.5 (`main2.tex:1302, 1932–1939`): Product-state game reward of any
rank-one PVM channel equals `1`. -/
theorem channelGameReward_pvmOutput_productPure
    {P : Fin (Fintype.card (Fin 2)) → EndMat (Fin 2)} (hP : IsRankOnePVM P)
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    channelGameReward (pvmOutputChannel P) p
      (fun _ ↦ basisState ((0 : Fin 2), (0 : Fin 1))) = 1 := by
  rw [channelGameReward_pvmOutputChannel hP]
  exact channelGameReward_classicalIdentity_productPure hp hp_sum

/-- Appendix E.5 (`main2.tex:1932–1939`): Product-state game reward of the rank-one pinching PVM
channel equals `1`. -/
theorem channelGameReward_pvmPinch_productPure
    {P : Fin (Fintype.card (Fin 2)) → EndMat (Fin 2)} (hP : IsRankOnePVM P)
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    channelGameReward (pvmPinchChannel P) p
      (fun _ ↦ basisState ((0 : Fin 2), (0 : Fin 1))) = 1 := by
  rw [channelGameReward_pvmPinchChannel hP]
  exact channelGameReward_classicalIdentity_productPure hp hp_sum

/-- Table I row 5 & Appendix E.3 (`main2.tex:1304, 1879–1885`): Product-state game reward of the
amplitude damping channel $\mathcal{A}_\gamma$ equals `1`. -/
theorem channelGameReward_amplitudeDamping_productPure {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    channelGameReward (amplitudeDampingChannel γ) p
      (fun _ ↦ basisState ((0 : Fin 2), (0 : Fin 1))) = 1 := by
  have hfix : amplitudeDampingChannel γ (basisState 0) = basisState 0 := by
    rw [amplitudeDampingChannel_matrix hγ]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [basisState_apply]
  exact channelGameReward_productPure_eq_one_of_fixes_zero
    (isQuantumChannel_amplitudeDampingChannel hγ) (by rw [hfix]; exact isPureState_basisState 0)
    hp hp_sum

/-- Table I row 6 (`main2.tex:1306`): Product-state game reward of the replacement channel
$\mathcal{R}_\sigma$ equals $\sum_x p_x \|\sigma\|_{(x+1)}$. -/
theorem channelGameReward_replacement_productPure {σ : EndMat (Fin 2)} (hσ : σ.IsDensityMatrix)
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    channelGameReward (replacementChannel (Fin 2) σ) p
      (fun _ ↦ basisState ((0 : Fin 2), (0 : Fin 1))) =
      ∑ x : Fin 2, p x * kyFanNorm (x.val + 1) σ := by
  have hE := productPureEnsemble hp hp_sum
  rw [channelGameReward_replacementChannel hσ hp hE.2.2]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg (p x * ·) ?_
  have hpt : (basisState ((0 : Fin 2), (0 : Fin 1))).partialTraceLeft = 1 := by
    ext b₁ b₂; fin_cases b₁; fin_cases b₂
    simp [Matrix.partialTraceLeft_apply, basisState_apply]
  rw [hpt, kyFanNorm_kronecker_fin1_right]

/-- Table I row 7 & Appendix E.4 (`main2.tex:1308, 1902–1908`): Product-state game reward of the
dephasing channel $\mathcal{F}_\gamma$ equals `1`. -/
theorem channelGameReward_dephasing_productPure {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    channelGameReward (dephasingChannel γ) p
      (fun _ ↦ basisState ((0 : Fin 2), (0 : Fin 1))) = 1 := by
  have hfix : dephasingChannel γ (basisState 0) = basisState 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dephasingChannel_def, basisState_apply]
  exact channelGameReward_productPure_eq_one_of_fixes_zero
    (isQuantumChannel_dephasingChannel hγ) (by rw [hfix]; exact isPureState_basisState 0) hp hp_sum

end ProductPureGame

/-! ### Maximally Entangled State Game (`maxEntangledState (Fin 2)`) -/

section EntangledGame
variable {p : Fin 4 → ℝ}

private lemma entangledEnsemble (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    IsChannelGameEnsemble p (fun _ ↦ maxEntangledState (Fin 2)) :=
  ⟨hp, hp_sum, fun _ ↦ isDensityMatrix_maxEntangledState (Fin 2)⟩

private lemma channelGameReward_entangled_of_rank_two {𝒩 : Fin 2 ⟶ₘ Fin 2}
    (h𝒩 : IsQuantumChannel 𝒩) {γ : ℝ}
    (hk1 : kyFanNorm 1 (tensorChannel 𝒩 LinearMap.id (maxEntangledState (Fin 2))) = 1 - γ / 2)
    (hkw : ∀ w : ℕ, 2 ≤ w →
      kyFanNorm w (tensorChannel 𝒩 LinearMap.id (maxEntangledState (Fin 2))) = 1)
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    channelGameReward 𝒩 p (fun _ ↦ maxEntangledState (Fin 2)) = 1 - (γ / 2) * p 0 := by
  have hE := entangledEnsemble hp hp_sum
  have hsum_rest : p 1 + p 2 + p 3 = 1 - p 0 := by
    have := hp_sum; rw [Fin.sum_univ_four] at this; linarith
  apply le_antisymm
  · rw [channelGameReward_le_iff h𝒩 hp hE.2.2]; intro ℰ hℰ
    have hk_comp : kyFanNorm 1
        (tensorChannel (𝒩.comp ℰ) LinearMap.id (maxEntangledState (Fin 2))) ≤ 1 - γ / 2 := by
      rw [kyFanNorm_tensorChannel_id_maxEntangledState (𝒩.comp ℰ), ← hk1,
        kyFanNorm_tensorChannel_id_maxEntangledState 𝒩]
      exact mul_le_mul_of_nonneg_left (kyFanNorm_one_choiMatrix_comp_le h𝒩 hℰ) (by positivity)
    have hdm : (tensorChannel (𝒩.comp ℰ) LinearMap.id
        (maxEntangledState (Fin 2))).IsDensityMatrix :=
      ((h𝒩.comp hℰ).tensorChannel IsQuantumChannel.id).isDensityMatrix
        (isDensityMatrix_maxEntangledState (Fin 2))
    have hb0 := mul_le_mul_of_nonneg_left hk_comp (hp 0)
    have hb1 := mul_le_mul_of_nonneg_left (kyFanNorm_le_one_of_isDensityMatrix hdm 2) (hp 1)
    have hb2 := mul_le_mul_of_nonneg_left (kyFanNorm_le_one_of_isDensityMatrix hdm 3) (hp 2)
    have hb3 := mul_le_mul_of_nonneg_left (kyFanNorm_le_one_of_isDensityMatrix hdm 4) (hp 3)
    rw [Fin.sum_univ_four]
    change p 0 * kyFanNorm 1 _ + p 1 * kyFanNorm 2 _ + p 2 * kyFanNorm 3 _ +
      p 3 * kyFanNorm 4 _ ≤ _
    linarith [hsum_rest]
  · have hle := le_channelGameReward h𝒩 IsQuantumChannel.id hp hE.2.2
    rw [LinearMap.comp_id, Fin.sum_univ_four] at hle
    change (p 0 * kyFanNorm 1 _ + p 1 * kyFanNorm 2 _ + p 2 * kyFanNorm 3 _ +
      p 3 * kyFanNorm 4 _) ≤ _ at hle
    rw [hk1, hkw 2 (by decide), hkw 3 (by decide), hkw 4 (by decide)] at hle
    linarith [hsum_rest]

/-- Table I row 1 & Appendix E.1 (`main2.tex:1296, 1836–1842`): Every unitary qubit channel has
maximally-entangled game reward `1`. -/
theorem channelGameReward_unitary_entangled {𝒰 : Fin 2 ⟶ₘ Fin 2} (h𝒰 : IsUnitaryChannel 𝒰)
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    channelGameReward 𝒰 p (fun _ ↦ maxEntangledState (Fin 2)) = 1 := by
  have hE := entangledEnsemble hp hp_sum
  refine le_antisymm (channelGameReward_le_one h𝒰.isQuantumChannel hE) ?_
  have hle := le_channelGameReward h𝒰.isQuantumChannel IsQuantumChannel.id hp hE.2.2
  have hterm (x : Fin 4) : kyFanNorm (x.val + 1)
      (tensorChannel (𝒰.comp LinearMap.id) LinearMap.id (maxEntangledState (Fin 2))) = 1 := by
    rw [LinearMap.comp_id, kyFanNorm_tensorChannel_isometric h𝒰.isIsometricChannel
      IsIsometricChannel.id, kyFanNorm_of_isPureState (isPureState_maxEntangledState (Fin 2))
      (Nat.succ_pos _)]
  simp_rw [hterm, mul_one] at hle; exact hp_sum ▸ hle

private lemma tensorChannel_id_maxEntangledState_apply {C D : Type*} [Fintype C] [DecidableEq C]
    (Φ : C ⟶ₘ D) (d₁ : D) (c₁ : C) (d₂ : D) (c₂ : C) :
    tensorChannel Φ LinearMap.id (maxEntangledState C) (d₁, c₁) (d₂, c₂) =
      (Fintype.card C : ℂ)⁻¹ * Φ (Matrix.single c₁ c₂ 1) d₁ d₂ := by
  rw [maxEntangledState_def, LinearMap.map_smul, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [tensorChannel_def, unnormMaxEntangled_apply, LinearMap.id_coe, id_eq,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
    smul_eq_mul, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]; simp

/-- Table I row 7 & Appendix E.4 (`main2.tex:1308, 1910–1917`): Entangled-game reward of the qubit
dephasing channel $\mathcal{F}_\gamma$ equals
$1 - (\gamma / 2) p_0 = (1 - \gamma) + \gamma(1 - p_0 / 2)$. -/
theorem channelGameReward_dephasing_entangled {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    channelGameReward (dephasingChannel γ) p (fun _ ↦ maxEntangledState (Fin 2)) =
      1 - (γ / 2) * p 0 := by
  let s : ℂ := ((Real.sqrt 2 : ℂ))⁻¹
  have hs2 : s * s = (2⁻¹ : ℂ) := by
    dsimp [s]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hstar_s : (starRingEnd ℂ) s = s := by simp [s]
  let uVec : Fin 2 → Fin 2 → Fin 4 → ℂ :=
    ![![![s, s, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 0, 1], ![s, -s, 0, 0]]]
  let U : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ := Matrix.of fun pq k ↦ uVec pq.1 pq.2 k
  have hU : Uᴴ * U = 1 := by
    ext k₁ k₂; fin_cases k₁ <;> fin_cases k₂ <;>
      dsimp [U, uVec] <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hstar_s]
    · linear_combination 2 * hs2
    · linear_combination 2 * hs2
  have hM : tensorChannel (dephasingChannel γ) LinearMap.id (maxEntangledState (Fin 2)) =
      isometricChannel U (Matrix.diagonal fun k : Fin 4 ↦
        ((![1 - γ / 2, γ / 2, 0, 0] k : ℝ) : ℂ)) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [tensorChannel_id_maxEntangledState_apply]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      dsimp [U, uVec] <;>
      simp [dephasingChannel_def, classicalIdentityChannel_apply, isometricChannel_apply,
        Matrix.mul_apply, Fin.sum_univ_four, hstar_s]
    · linear_combination -hs2
    · linear_combination -(1 - (γ : ℂ)) * hs2
    · linear_combination -(1 - (γ : ℂ)) * hs2
    · linear_combination -hs2
  obtain ⟨hk1, hkw⟩ := kyFanNorm_two_eigenvalues_fin4 hγ hU hM
  exact channelGameReward_entangled_of_rank_two (isQuantumChannel_dephasingChannel hγ) hk1 hkw hp
    hp_sum

/-- Table I row 2 & Appendix E.4 (`main2.tex:1298, 1919`): Entangled-game reward of the qubit
classical identity channel $\mathcal{I}_{\mathrm{CL}}$ equals $1 - p_0 / 2$. -/
theorem channelGameReward_classicalIdentity_entangled (hp : ∀ x, 0 ≤ p x)
    (hp_sum : ∑ x, p x = 1) :
    channelGameReward (classicalIdentityChannel (Fin 2)) p (fun _ ↦ maxEntangledState (Fin 2)) =
      1 - p 0 / 2 := by
  have heq : dephasingChannel 1 = classicalIdentityChannel (Fin 2) := by
    ext X i j; simp [dephasingChannel_def]
  have h := channelGameReward_dephasing_entangled (γ := 1) ⟨by norm_num, le_rfl⟩ hp hp_sum
  rw [heq] at h; linarith

/-- Table I row 4 & Appendix E.5 (`main2.tex:1302, 1941–1949`): Entangled-game reward of any
rank-one PVM output channel equals $1 - p_0 / 2$. -/
theorem channelGameReward_pvmOutput_entangled
    {P : Fin (Fintype.card (Fin 2)) → EndMat (Fin 2)} (hP : IsRankOnePVM P)
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    channelGameReward (pvmOutputChannel P) p (fun _ ↦ maxEntangledState (Fin 2)) =
      1 - p 0 / 2 := by
  rw [channelGameReward_pvmOutputChannel hP]
  exact channelGameReward_classicalIdentity_entangled hp hp_sum

/-- Appendix E.5 (`main2.tex:1941–1949`): Entangled-game reward of any rank-one pinching PVM
channel equals $1 - p_0 / 2$. -/
theorem channelGameReward_pvmPinch_entangled
    {P : Fin (Fintype.card (Fin 2)) → EndMat (Fin 2)} (hP : IsRankOnePVM P)
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    channelGameReward (pvmPinchChannel P) p (fun _ ↦ maxEntangledState (Fin 2)) =
      1 - p 0 / 2 := by
  rw [channelGameReward_pvmPinchChannel hP]
  exact channelGameReward_classicalIdentity_entangled hp hp_sum

/-- Table I row 3 & Appendix E.2 (`main2.tex:1300, 1854–1860`): Entangled-game reward of the qubit
depolarizing channel $\mathcal{D}_\gamma$ equals
$(1 - \gamma) + \frac{\gamma}{4}\sum_{x=0}^{3} (x+1) p_x$. -/
theorem channelGameReward_qubitDepolarizing_entangled {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    channelGameReward (qubitDepolarizingChannel γ) p (fun _ ↦ maxEntangledState (Fin 2)) =
      (1 - γ) + γ / 4 * ∑ x : Fin 4, ((x.val : ℝ) + 1) * p x := by
  have hD := isQuantumChannel_qubitDepolarizingChannel hγ
  have hE := entangledEnsemble hp hp_sum
  have hshift (ℰ : Fin 2 ⟶ₘ Fin 2) (hℰ : IsQuantumChannel ℰ) :
      tensorChannel ((qubitDepolarizingChannel γ).comp ℰ) LinearMap.id
        (maxEntangledState (Fin 2)) =
        ((1 - γ : ℝ) : ℂ) • tensorChannel ℰ LinearMap.id (maxEntangledState (Fin 2)) +
          ((γ / 4 : ℝ) : ℂ) • (1 : EndMat (Fin 2 × Fin 2)) := by
    have hrand : tensorChannel ((randomizingChannel (Fin 2) (Fin 2)).comp ℰ) LinearMap.id
        (maxEntangledState (Fin 2)) = (4⁻¹ : ℂ) • (1 : EndMat (Fin 2 × Fin 2)) := by
      have hrc : (randomizingChannel (Fin 2) (Fin 2)).comp ℰ =
          randomizingChannel (Fin 2) (Fin 2) := by
        ext X i j; simp [randomizingChannel_apply,
          isTracePreserving_iff.mp hℰ.isTracePreserving X]
      rw [hrc, tensorChannel_randomizingChannel_id, partialTraceLeft_maxEntangledState]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        simp [maxMixedState_apply] <;> norm_num
    ext pq rs
    have hr := congrArg (fun M ↦ M pq rs) hrand
    have hlin_t : tensorChannel ((qubitDepolarizingChannel γ).comp ℰ) LinearMap.id
        (maxEntangledState (Fin 2)) =
        ((1 - γ : ℝ) : ℂ) • tensorChannel ℰ LinearMap.id (maxEntangledState (Fin 2)) +
          (γ : ℂ) • tensorChannel ((randomizingChannel (Fin 2) (Fin 2)).comp ℰ) LinearMap.id
            (maxEntangledState (Fin 2)) := by
      ext ⟨d₁, c₁⟩ ⟨d₂, c₂⟩
      simp [tensorChannel_id_maxEntangledState_apply, qubitDepolarizingChannel_def]
      split_ifs <;> ring
    have ht := congrArg (fun M ↦ M pq rs) hlin_t
    rw [ht]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hr, Matrix.one_apply]
    split_ifs <;> push_cast <;> ring
  have hlin : ∑ x : Fin 4, p x * ((1 - γ) + ((x.val : ℝ) + 1) * (γ / 4)) =
      (1 - γ) * (∑ x : Fin 4, p x) + γ / 4 * ∑ x : Fin 4, ((x.val : ℝ) + 1) * p x := by
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; ring
  apply le_antisymm
  · rw [channelGameReward_le_iff hD hp hE.2.2]; intro ℰ hℰ
    have hσ := (hℰ.tensorChannel IsQuantumChannel.id).isDensityMatrix
      (isDensityMatrix_maxEntangledState (Fin 2))
    have hle_sum : ∑ x : Fin 4, p x * kyFanNorm (x.val + 1)
        (tensorChannel ((qubitDepolarizingChannel γ).comp ℰ) LinearMap.id
          (maxEntangledState (Fin 2))) ≤
        ∑ x : Fin 4, p x * ((1 - γ) + ((x.val : ℝ) + 1) * (γ / 4)) := by
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hp x)
      rw [hshift ℰ hℰ, kyFanNorm_aff_shift_density hσ (sub_nonneg.mpr hγ.2) (by linarith [hγ.1])
        (by simp [Fintype.card_prod])]
      have h1 := kyFanNorm_le_one_of_isDensityMatrix hσ (x.val + 1)
      push_cast; linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hγ.2)]
    rw [hlin, hp_sum, mul_one] at hle_sum; exact hle_sum
  · have hle := le_channelGameReward hD IsQuantumChannel.id hp hE.2.2
    have hid_φ : tensorChannel (LinearMap.id : Fin 2 ⟶ₘ Fin 2) LinearMap.id
        (maxEntangledState (Fin 2)) = maxEntangledState (Fin 2) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      rw [tensorChannel_id_maxEntangledState_apply, LinearMap.id_apply]
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        simp [maxEntangledState_apply]
    have hId (x : Fin 4) : kyFanNorm (x.val + 1)
        (tensorChannel ((qubitDepolarizingChannel γ).comp LinearMap.id) LinearMap.id
          (maxEntangledState (Fin 2))) = (1 - γ) + ((x.val : ℝ) + 1) * (γ / 4) := by
      rw [hshift LinearMap.id IsQuantumChannel.id, hid_φ,
        kyFanNorm_aff_shift_density (isDensityMatrix_maxEntangledState (Fin 2))
          (sub_nonneg.mpr hγ.2) (by linarith [hγ.1]) (by simp [Fintype.card_prod]),
        kyFanNorm_of_isPureState (isPureState_maxEntangledState (Fin 2)) (Nat.succ_pos _)]
      push_cast; ring
    simp_rw [hId] at hle; rw [hlin, hp_sum, mul_one] at hle; exact hle

/-- Appendix E.3 (`main2.tex:1886–1894`): Entangled-game reward of the qubit amplitude damping
channel $\mathcal{A}_\gamma$ equals $1 - (\gamma / 2) p_0 = p_0 (1 - \gamma / 2) + (1 - p_0)$. -/
theorem channelGameReward_amplitudeDamping_entangled {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    channelGameReward (amplitudeDampingChannel γ) p (fun _ ↦ maxEntangledState (Fin 2)) =
      1 - (γ / 2) * p 0 := by
  have h2γ : 0 < 2 - γ := by linarith [hγ.2]
  let αr : ℝ := (Real.sqrt (2 - γ))⁻¹
  let βr : ℝ := Real.sqrt (1 - γ) * (Real.sqrt (2 - γ))⁻¹
  have hαβ_sq : αr ^ 2 + βr ^ 2 = 1 := by
    dsimp [αr, βr]; rw [mul_pow, inv_pow, Real.sq_sqrt h2γ.le, Real.sq_sqrt (sub_nonneg.mpr hγ.2)]
    field_simp [h2γ.ne']; ring
  let α : ℂ := αr; let β : ℂ := βr
  have hstar_α : (starRingEnd ℂ) α = α := by simp [α]
  have hstar_β : (starRingEnd ℂ) β = β := by simp [β]
  have hαβ_c : α * α + β * β = 1 := by
    dsimp [α, β]
    have hr : αr * αr + βr * βr = 1 := by linear_combination hαβ_sq
    exact_mod_cast hr
  let uVec : Fin 2 → Fin 2 → Fin 4 → ℂ :=
    ![![![α, 0, β, 0], ![0, 1, 0, 0]], ![![0, 0, 0, 1], ![β, 0, -α, 0]]]
  let U : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ := Matrix.of fun pq k ↦ uVec pq.1 pq.2 k
  have hU : Uᴴ * U = 1 := by
    ext k₁ k₂; fin_cases k₁ <;> fin_cases k₂ <;>
      dsimp [U, uVec] <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hstar_α, hstar_β]
    · linear_combination hαβ_c
    · ring
    · ring
    · linear_combination hαβ_c
  have hc00 : (1 - (γ : ℂ) / 2) * α * α = 2⁻¹ := by
    dsimp [α]
    have hr : (1 - γ / 2) * αr * αr = 2⁻¹ := by
      dsimp [αr]; rw [mul_assoc, ← sq, inv_pow, Real.sq_sqrt h2γ.le]
      field_simp [h2γ.ne']
    have hc : (((1 - γ / 2) * αr * αr : ℝ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) := congrArg Complex.ofReal hr
    push_cast at hc; exact hc
  have hc11 : (1 - (γ : ℂ) / 2) * β * β = (1 - (γ : ℂ)) * 2⁻¹ := by
    dsimp [β]
    have hr : (1 - γ / 2) * βr * βr = (1 - γ) * 2⁻¹ := by
      dsimp [βr]
      have hsq : (Real.sqrt (1 - γ) * (Real.sqrt (2 - γ))⁻¹) *
          (Real.sqrt (1 - γ) * (Real.sqrt (2 - γ))⁻¹) = (1 - γ) * (2 - γ)⁻¹ := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (sub_nonneg.mpr hγ.2), ← mul_inv,
          Real.mul_self_sqrt h2γ.le]
      rw [mul_assoc, hsq]; field_simp [h2γ.ne']
    have hc : (((1 - γ / 2) * βr * βr : ℝ) : ℂ) = (((1 - γ) * 2⁻¹ : ℝ) : ℂ) :=
      congrArg Complex.ofReal hr
    push_cast at hc; exact hc
  have hc01 : (1 - (γ : ℂ) / 2) * α * β = (Real.sqrt (1 - γ) : ℂ) * 2⁻¹ := by
    dsimp [α, β]
    have hr : (1 - γ / 2) * αr * βr = Real.sqrt (1 - γ) * 2⁻¹ := by
      dsimp [αr, βr]
      have hsq : (Real.sqrt (2 - γ))⁻¹ * (Real.sqrt (1 - γ) * (Real.sqrt (2 - γ))⁻¹) =
          Real.sqrt (1 - γ) * (2 - γ)⁻¹ := by
        rw [mul_left_comm, ← mul_inv, Real.mul_self_sqrt h2γ.le]
      rw [mul_assoc, hsq]; field_simp [h2γ.ne']
    have hc : (((1 - γ / 2) * αr * βr : ℝ) : ℂ) = ((Real.sqrt (1 - γ) * 2⁻¹ : ℝ) : ℂ) :=
      congrArg Complex.ofReal hr
    push_cast at hc; exact hc
  have hM : tensorChannel (amplitudeDampingChannel γ) LinearMap.id (maxEntangledState (Fin 2)) =
      isometricChannel U (Matrix.diagonal fun k : Fin 4 ↦
        ((![1 - γ / 2, γ / 2, 0, 0] k : ℝ) : ℂ)) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [tensorChannel_id_maxEntangledState_apply]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      dsimp [U, uVec] <;>
      simp [amplitudeDampingChannel_matrix hγ, isometricChannel_apply, Matrix.mul_apply,
        Fin.sum_univ_four, hstar_α, hstar_β]
    · linear_combination -hc00
    · linear_combination -hc01
    · ring
    · linear_combination -hc01
    · linear_combination -hc11
  obtain ⟨hk1, hkw⟩ := kyFanNorm_two_eigenvalues_fin4 hγ hU hM
  exact channelGameReward_entangled_of_rank_two (isQuantumChannel_amplitudeDampingChannel hγ) hk1
    hkw hp hp_sum

/-- Counterexample witnessing the clerical misprint in Table I row 5 (`main2.tex:1304`), where
$(1 - \gamma/2) p_1 + (1 - p_1)$ from Appendix E.3 (`main2.tex:1892`) was misprinted as
$(1 - \gamma/2) p_1 + \gamma/2$. -/
theorem exists_tableI_amplitudeDamping_discrepancy :
    ∃ (γ : ℝ) (p : Fin 4 → ℝ), γ ∈ Set.Icc 0 1 ∧ (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      Antitone p ∧
      channelGameReward (amplitudeDampingChannel γ) p (fun _ ↦ maxEntangledState (Fin 2)) ≠
        (1 - γ / 2) * p 0 + γ / 2 := by
  refine ⟨1 / 2, ![1 / 2, 1 / 2, 0, 0], ⟨by norm_num, by norm_num⟩,
    fun x ↦ by fin_cases x <;> norm_num, by simp [Fin.sum_univ_four]; norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Fin.le_def], ?_⟩
  rw [channelGameReward_amplitudeDamping_entangled ⟨by norm_num, by norm_num⟩
    (fun x ↦ by fin_cases x <;> norm_num) (by simp [Fin.sum_univ_four]; norm_num)]
  norm_num

/-- Table I row 6 (`main2.tex:1306`): Entangled-game reward of the replacement channel
$\mathcal{R}_\sigma$ equals $\sum_x p_x \|\sigma \otimes \mathbf{u}_2\|_{(x+1)}$. -/
theorem channelGameReward_replacement_entangled {σ : EndMat (Fin 2)} (hσ : σ.IsDensityMatrix)
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    channelGameReward (replacementChannel (Fin 2) σ) p (fun _ ↦ maxEntangledState (Fin 2)) =
      ∑ x : Fin 4, p x * kyFanNorm (x.val + 1) (σ ⊗ₖ maxMixedState (Fin 2)) := by
  have hE := entangledEnsemble hp hp_sum
  rw [channelGameReward_replacementChannel hσ hp hE.2.2]
  simp [partialTraceLeft_maxEntangledState]

end EntangledGame

end Papers.arxiv_2110_15330

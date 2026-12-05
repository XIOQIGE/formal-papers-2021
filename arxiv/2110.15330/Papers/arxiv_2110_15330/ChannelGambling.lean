module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Brandsen, Isabelle J. Geng, Mark M.
   Wilde, Gilad Gour, "Quantum conditional entropy from information-theoretic principles",
   arXiv:2110.15330 (v1), https://arxiv.org/abs/2110.15330. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_15330.Basic
public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Channel Gambling Games and Channel Entropy

Section VII of Sarah Brandsen, Isabelle J. Geng, Mark M. Wilde, and Gilad Gour, *"Quantum
conditional entropy from information-theoretic principles"*, `arXiv:2110.15330v1`, formalized under
standard Lean axioms (`main2.tex` lines 1046–1110).

- Game ensembles (`IsChannelGameEnsemble`, `tripartiteQCState`), rank-one PVM variational bounds,
  and expected channel game reward (`channelGameReward`).
- Quantum channel majorization (`ChannelMajorizedBy`, `StrictChannelMajorizedBy`).
- Axiomatic quantum channel entropy (`QuantumChannelEntropy`), Choi min-entropy value
  (`choiMinEntropyVal`), monotonicity of `kyFanNorm 1 (choiMatrix 𝒩)`, and concrete non-vacuous
  instance `choiMinChannelEntropy`. -/

public section
noncomputable section
open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2110_15330
local notation "Mat " A:max B:max => Matrix A B ℂ
local notation "EndMat " A:max => Matrix A A ℂ
local notation "HomMat " A:max B:max => Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ
local notation "finLt " n:max w:max => Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < w
local notation "topFin " A:max w:max => finLt (Fintype.card A) w

/-! ### Isometric, Diagonal, and Kronecker Spectral Helpers -/

/-- Isometric matrix induced by an injection `f : A ↪ A'`. -/
def embedIsometry {A A' : Type*} [DecidableEq A'] (f : A ↪ A') : Mat A' A :=
  Matrix.of fun i' i ↦ if f i = i' then 1 else 0
theorem embedIsometry_def {A A' : Type*} [DecidableEq A'] (f : A ↪ A') :
    embedIsometry f = Matrix.of fun i' i ↦ if f i = i' then 1 else 0 := by rfl
@[simp, grind =] theorem embedIsometry_apply {A A' : Type*} [DecidableEq A'] (f : A ↪ A')
    (i' : A') (i : A) : embedIsometry f i' i = if f i = i' then 1 else 0 := by rfl
theorem conjTranspose_mul_embedIsometry {A A' : Type*} [Fintype A'] [DecidableEq A]
    [DecidableEq A'] (f : A ↪ A') : (embedIsometry f)ᴴ * embedIsometry f = 1 := by
  ext i j; simp [embedIsometry_apply, Matrix.mul_apply, Matrix.one_apply, f.injective.eq_iff]
/-- Unitary permutation matrix induced by an equivalence `e : A ≃ A'`. -/
def permIsometry {A A' : Type*} [DecidableEq A'] (e : A ≃ A') : Mat A' A :=
  embedIsometry e.toEmbedding
theorem permIsometry_def {A A' : Type*} [DecidableEq A'] (e : A ≃ A') :
    permIsometry e = embedIsometry e.toEmbedding := by rfl
@[simp, grind =] theorem permIsometry_apply {A A' : Type*} [DecidableEq A'] (e : A ≃ A')
    (i' : A') (i : A) : permIsometry e i' i = if e i = i' then 1 else 0 := by rfl
theorem conjTranspose_mul_permIsometry {A A' : Type*} [Fintype A'] [DecidableEq A]
    [DecidableEq A'] (e : A ≃ A') : (permIsometry e)ᴴ * permIsometry e = 1 :=
  conjTranspose_mul_embedIsometry e.toEmbedding
theorem isometricChannel_permIsometry_apply {A A' : Type*} [Fintype A] [DecidableEq A']
    (e : A ≃ A') (M : EndMat A) (i j : A') :
    isometricChannel (permIsometry e) M i j = M (e.symm i) (e.symm j) := by
  rw [isometricChannel_apply, Matrix.mul_apply, Finset.sum_eq_single (e.symm j)
    (fun b _ hb ↦ by simp [permIsometry_apply, Matrix.conjTranspose_apply, hb,
      ← e.eq_symm_apply]) (by simp), Matrix.mul_apply, Finset.sum_eq_single (e.symm i)
    (fun a _ ha ↦ by simp [permIsometry_apply, ha, ← e.eq_symm_apply]) (by simp)]
  simp [permIsometry_apply]
private lemma isometricChannel_perm_comp_symm {A A' : Type*} [Fintype A] [DecidableEq A]
    [Fintype A'] [DecidableEq A'] (e : A ≃ A') :
    (isometricChannel (permIsometry e)).comp (isometricChannel (permIsometry e.symm)) =
      LinearMap.id :=
  LinearMap.ext fun X ↦ Matrix.ext fun i j ↦ by
    rw [LinearMap.comp_apply, isometricChannel_permIsometry_apply,
      isometricChannel_permIsometry_apply]; simp
theorem isometricChannel_comp_conjTranspose {C : Type*} [Fintype C] [DecidableEq C]
    {U : EndMat C} (hU : U * Uᴴ = 1) :
    (isometricChannel U).comp (isometricChannel Uᴴ) = LinearMap.id :=
  LinearMap.ext fun X ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_coe, id_eq, isometricChannel_apply,
      Matrix.conjTranspose_conjTranspose]
    calc U * (Uᴴ * X * U) * Uᴴ = (U * Uᴴ) * X * (U * Uᴴ) := by simp [Matrix.mul_assoc]
      _ = X := by rw [hU, Matrix.one_mul, Matrix.mul_one]
private lemma tensorChannel_isometricChannel {A B A' B' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (V : Mat A' A) (W : Mat B' B) :
    tensorChannel (isometricChannel V) (isometricChannel W) = isometricChannel (V ⊗ₖ W) :=
  LinearMap.ext fun X ↦ by
    conv_lhs => rw [matrix_eq_sum_single X]
    conv_rhs => rw [matrix_eq_sum_single X]
    simp only [map_sum, LinearMap.map_smul, tensorChannel_single, isometricChannel_apply]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ congrArg (X r s • ·) ?_
    have hs : Matrix.single r s (1 : ℂ) = Matrix.single r.1 s.1 1 ⊗ₖ Matrix.single r.2 s.2 1 := by
      ext ⟨i, k⟩ ⟨j, l⟩; by_cases h1 : r.1 = i <;> by_cases h2 : r.2 = k <;>
        by_cases h3 : s.1 = j <;> by_cases h4 : s.2 = l <;>
        simp [Matrix.single_apply, Prod.ext_iff, h1, h2, h3, h4]
    rw [hs, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
theorem kyFanNorm_tensorChannel_isometric {A B A' B' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype A'] [Fintype B'] {Φ : HomMat A A'} {Ψ : HomMat B B'}
    (hΦ : IsIsometricChannel Φ) (hΨ : IsIsometricChannel Ψ) (w : ℕ) (X : EndMat (A × B)) :
    kyFanNorm w (tensorChannel Φ Ψ X) = kyFanNorm w X := by
  rcases isIsometricChannel_iff.mp hΦ with ⟨V, hV, rfl⟩
  rcases isIsometricChannel_iff.mp hΨ with ⟨W, hW, rfl⟩
  have hVW : (V ⊗ₖ W)ᴴ * (V ⊗ₖ W) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hV, hW,
      Matrix.one_kronecker_one]
  rw [tensorChannel_isometricChannel, kyFanNorm_isometricChannel hVW]
theorem kyFanNorm_fin_sum_le {ι A B : Type*} [Fintype A] [Fintype B] (s : Finset ι)
    (w : ℕ) (f : ι → Mat A B) : kyFanNorm w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, kyFanNorm w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [kyFanNorm_add_le w (f a) (∑ i ∈ s, f i)]
theorem kyFanNorm_le_one_of_isDensityMatrix {A : Type*} [Fintype A] {ρ : EndMat A}
    (hρ : ρ.IsDensityMatrix) (w : ℕ) : kyFanNorm w ρ ≤ 1 := by
  rcases le_total (Fintype.card A) w with hw | hw
  · exact (IsDensityMatrix.kyFanNorm_of_card_le hρ hw).le
  · exact (kyFanNorm_mono ρ hw).trans (IsDensityMatrix.kyFanNorm_of_card_le hρ le_rfl).le
private lemma diagonal_kronecker_diagonal {A B : Type*} [DecidableEq A] [DecidableEq B]
    (d₁ : A → ℂ) (d₂ : B → ℂ) : Matrix.diagonal d₁ ⊗ₖ Matrix.diagonal d₂ =
      Matrix.diagonal fun ij : A × B ↦ d₁ ij.1 * d₂ ij.2 :=
  Matrix.ext fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ by
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [Prod.ext_iff, hi, hj]
theorem kyFanNorm_diagonal_of_antitone {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (π : Fin n ≃ ι) (hanti : Antitone (v ∘ π)) (w : ℕ) :
    kyFanNorm w (Matrix.diagonal fun i ↦ (v i : ℂ)) = ∑ k ∈ finLt n w, v (π k) := by
  have hn : Fintype.card ι = n := (Fintype.card_eq.mpr ⟨π.symm⟩).trans (Fintype.card_fin n)
  let D := Matrix.diagonal fun i : ι ↦ (v i : ℂ); let T := Matrix.toEuclideanLin D
  let b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ ι) :=
    (EuclideanSpace.basisFun ι ℂ).reindex π.symm
  have hT_b (k : Fin n) : T (b k) = (v (π k) : ℂ) • b k := by
    ext j; simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, T, D,
      Matrix.toLpLin_apply]
  have hadj : LinearMap.adjoint T = T := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; congr 1
    ext i j; by_cases hij : i = j <;> simp [D, hij, eq_comm]
  have hμ : Antitone (fun k : Fin n ↦ v (π k) ^ 2) :=
    fun _ _ hij ↦ pow_le_pow_left₀ (hv _) (hanti hij) 2
  have he (k : Fin n) : (LinearMap.adjoint T ∘ₗ T) (b k) = ((v (π k) ^ 2 : ℝ) : ℂ) • b k := by
    rw [LinearMap.comp_apply, hadj, hT_b, map_smul, hT_b, smul_smul, sq, Complex.ofReal_mul]
  have hsv (k : Fin n) : T.singularValues k = v (π k) := (sq_eq_sq₀ (T.singularValues_nonneg k)
    (hv (π k))).mp (LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis T b hμ he k)
  rw [kyFanNorm_def, LinearMap.kyFanSum_def, ← Finset.sum_subset
    (Finset.range_mono (Nat.min_le_left w n)) fun i hi hni ↦ by
      simp only [Finset.mem_range, Nat.lt_min, not_and] at hi hni
      exact T.singularValues_of_finrank_le
        ((finrank_euclideanSpace.trans hn).trans_le (Nat.not_lt.mp (hni hi)))]
  have hbij : (∑ k ∈ finLt n w, v (π k)) = ∑ i ∈ Finset.range (min w n), T.singularValues i :=
    Finset.sum_bij (fun (k : Fin n) _ ↦ (k : ℕ))
      (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_min.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩))
      (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ⟨⟨i, (Nat.lt_min.mp (Finset.mem_range.mp hi)).2⟩,
        by simp [(Nat.lt_min.mp (Finset.mem_range.mp hi)).1], rfl⟩) fun k _ ↦ (hsv k).symm
  exact hbij.symm
theorem sum_le_kyFanNorm_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (S : Finset ι) {w : ℕ} (hS : S.card ≤ w) :
    ∑ i ∈ S, v i ≤ kyFanNorm w (Matrix.diagonal fun i ↦ (v i : ℂ)) := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (v ∘ e)
  have hanti : Antitone (v ∘ σ.trans e) := by
    change Antitone ((v ∘ e) ∘ σ); rw [← hσ]; exact TauCeti.decSort_antitone _
  rw [kyFanNorm_diagonal_of_antitone hv (σ.trans e) hanti w]
  change _ ≤ ∑ k ∈ finLt (Fintype.card ι) w, ((v ∘ e) ∘ σ) k
  rw [← hσ, ← TauCeti.prefixSum_def]
  have hdec_nn : 0 ≤ TauCeti.decSort (v ∘ e) := fun k ↦ by rw [hσ]; exact hv _
  refine (le_of_eq ?_).trans ((TauCeti.sum_le_prefixSum_decSort (v ∘ e) (S.image e.symm)).trans
    (TauCeti.monotone_prefixSum hdec_nn (Finset.card_image_le.trans hS)))
  rw [Finset.sum_image (fun _ _ _ _ h ↦ e.symm.injective h)]; simp
private lemma isHermitian_eq_isometricChannel_diagonal {A : Type*} [Fintype A] [DecidableEq A]
    {M : EndMat A} (hM : M.IsHermitian) : M = isometricChannel (hM.eigenvectorUnitary : EndMat A)
      (Matrix.diagonal fun k : A ↦ (hM.eigenvalues k : ℂ)) := by
  ext i j; rw [hM.apply_eq_sum_eigenvalues i j, isometricChannel_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) (mul_comm _ _)
theorem kyFanNorm_kronecker_eq_diagonal_eigenvalues₀ {A B : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] {P : EndMat A} {Q : EndMat B}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (w : ℕ) :
    kyFanNorm w (P ⊗ₖ Q) = kyFanNorm w (Matrix.diagonal fun jk :
      Fin (Fintype.card A) × Fin (Fintype.card B) ↦
        ((hP.isHermitian.eigenvalues₀ jk.1 * hQ.isHermitian.eigenvalues₀ jk.2 : ℝ) : ℂ)) := by
  have hUA := Matrix.mem_unitaryGroup_iff'.mp hP.isHermitian.eigenvectorUnitary.2
  have hUB := Matrix.mem_unitaryGroup_iff'.mp hQ.isHermitian.eigenvectorUnitary.2
  conv_lhs => rw [isHermitian_eq_isometricChannel_diagonal hP.isHermitian,
    isHermitian_eq_isometricChannel_diagonal hQ.isHermitian]
  rw [← tensorChannel_kronecker, kyFanNorm_tensorChannel_isometric
    (isIsometricChannel_iff.mpr ⟨_, hUA, rfl⟩) (isIsometricChannel_iff.mpr ⟨_, hUB, rfl⟩),
    diagonal_kronecker_diagonal]
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card A))).prodCongr
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card B)))
  have hperm : (Matrix.diagonal fun ij : A × B ↦ (hP.isHermitian.eigenvalues ij.1 : ℂ) *
        (hQ.isHermitian.eigenvalues ij.2 : ℂ)) = isometricChannel (permIsometry e)
      (Matrix.diagonal fun jk : Fin (Fintype.card A) × Fin (Fintype.card B) ↦
        ((hP.isHermitian.eigenvalues₀ jk.1 * hQ.isHermitian.eigenvalues₀ jk.2 : ℝ) : ℂ)) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rw [isometricChannel_permIsometry_apply]
    by_cases hij : i₁ = i₂ ∧ j₁ = j₂ <;>
      simp [e, hij, Prod.ext_iff, Matrix.IsHermitian.eigenvalues]
  rw [hperm, kyFanNorm_isometricChannel (conjTranspose_mul_permIsometry e)]
theorem eigenvalues₀_nonneg_of_posSemidef {A : Type*} [Fintype A] [DecidableEq A]
    {M : EndMat A} (hM : M.PosSemidef) (k : Fin (Fintype.card A)) :
    0 ≤ hM.isHermitian.eigenvalues₀ k := by
  have h := hM.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card A)) k)
  dsimp only [Matrix.IsHermitian.eigenvalues] at h; rwa [Equiv.symm_apply_apply] at h
theorem sum_eigenvalues₀_eq_re_trace {A : Type*} [Fintype A] [DecidableEq A] {M : EndMat A}
    (hM : M.IsHermitian) : ∑ k : Fin (Fintype.card A), hM.eigenvalues₀ k = RCLike.re M.trace := by
  have hsum : ∑ i : A, hM.eigenvalues i = ∑ k : Fin (Fintype.card A), hM.eigenvalues₀ k :=
    Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card A))).symm
      hM.eigenvalues₀
  simpa [← hsum] using congrArg RCLike.re hM.trace_eq_sum_eigenvalues.symm


/-- Quantum-classical gambling game ensemble `(p, ρ)` on `Fin ℓ` and `A × B`. -/
@[expose] def IsChannelGameEnsemble {A B : Type*} [Fintype A] [Fintype B] {ℓ : ℕ}
    (p : Fin ℓ → ℝ) (ρ : Fin ℓ → EndMat (A × B)) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ ∀ x, (ρ x).IsDensityMatrix
theorem isChannelGameEnsemble_iff {A B : Type*} [Fintype A] [Fintype B] {ℓ : ℕ}
    {p : Fin ℓ → ℝ} {ρ : Fin ℓ → EndMat (A × B)} : IsChannelGameEnsemble p ρ ↔
      (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ ∀ x, (ρ x).IsDensityMatrix := by rfl
/-- Tripartite game state $\sum_{x} p_x \rho_{AB}^{(x)} \otimes \ket{x}\!\bra{x}$. -/
def tripartiteQCState {A B : Type*} {ℓ : ℕ} (p : Fin ℓ → ℝ)
    (ρ : Fin ℓ → EndMat (A × B)) : EndMat ((A × B) × Fin ℓ) :=
  ∑ x : Fin ℓ, (p x : ℂ) • (ρ x ⊗ₖ basisState x)
theorem tripartiteQCState_def {A B : Type*} {ℓ : ℕ} (p : Fin ℓ → ℝ)
    (ρ : Fin ℓ → EndMat (A × B)) :
    tripartiteQCState p ρ = ∑ x : Fin ℓ, (p x : ℂ) • (ρ x ⊗ₖ basisState x) := by rfl
@[simp, grind =] theorem tripartiteQCState_apply {A B : Type*} {ℓ : ℕ} (p : Fin ℓ → ℝ)
    (ρ : Fin ℓ → EndMat (A × B)) (u v : (A × B) × Fin ℓ) :
    tripartiteQCState p ρ u v = if u.2 = v.2 then (p u.2 : ℂ) * ρ u.2 u.1 v.1 else 0 := by
  simp only [tripartiteQCState_def, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, basisState_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with huv
  · rw [Finset.sum_eq_single u.2 (fun x _ hx ↦ by simp [hx]) (by simp)]; simp [huv]
  · exact Finset.sum_eq_zero fun x _ ↦ by by_cases hx : x = u.2 <;> simp [hx, huv]
theorem isDensityMatrix_tripartiteQCState {A B : Type*} [Fintype A] [Fintype B] {ℓ : ℕ}
    {p : Fin ℓ → ℝ} {ρ : Fin ℓ → EndMat (A × B)} (h : IsChannelGameEnsemble p ρ) :
    (tripartiteQCState p ρ).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.posSemidef_sum _ fun x _ ↦ ?_, ?_⟩
  · rw [show ((p x : ℂ) • (ρ x ⊗ₖ basisState x)) = p x • (ρ x ⊗ₖ basisState x) by
      ext; simp [Complex.real_smul]]
    exact (isDensityMatrix_kronecker (h.2.2 x) (isDensityMatrix_basisState x)).posSemidef.smul
      (h.1 x)
  · simp only [tripartiteQCState_def, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      fun x ↦ (isDensityMatrix_kronecker (h.2.2 x) (isDensityMatrix_basisState x)).trace, mul_one,
      ← Complex.ofReal_sum, h.2.1, Complex.ofReal_one]

section GameAndReward
variable {A B C D : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [Fintype D] {ℓ : ℕ}

/-- Expected reward $R_{\rho_{ABX}}(\mathcal{N})$ of playing game `(p, ρ)` with channel `𝒩`. -/
def channelGameReward (𝒩 : HomMat C D) (p : Fin ℓ → ℝ) (ρ : Fin ℓ → EndMat (A × B)) : ℝ :=
  sSup { r : ℝ | ∃ ℰ : HomMat A C, IsQuantumChannel ℰ ∧
    r = ∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1) (tensorChannel (𝒩.comp ℰ) LinearMap.id (ρ x)) }
theorem channelGameReward_def (𝒩 : HomMat C D) (p : Fin ℓ → ℝ) (ρ : Fin ℓ → EndMat (A × B)) :
    channelGameReward 𝒩 p ρ = sSup { r : ℝ | ∃ ℰ : HomMat A C, IsQuantumChannel ℰ ∧
      r = ∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1)
        (tensorChannel (𝒩.comp ℰ) LinearMap.id (ρ x)) } := by rfl
theorem sum_rankOnePVM_le_kyFan_payoff [DecidableEq C] [DecidableEq D] {𝒩 : HomMat C D}
    {ℰ : HomMat A C} (h𝒩 : IsQuantumChannel 𝒩) (hℰ : IsQuantumChannel ℰ) {p : Fin ℓ → ℝ}
    {ρ : Fin ℓ → EndMat (A × B)} (hp : ∀ x, 0 ≤ p x) (hρ : ∀ x, (ρ x).IsDensityMatrix)
    {P : Fin ℓ → Fin (Fintype.card (D × B)) → EndMat (D × B)} (hP : ∀ x, IsRankOnePVM (P x)) :
    ∑ x : Fin ℓ, p x * ∑ y ∈ topFin (D × B) (x.val + 1),
        RCLike.re (P x y * tensorChannel (𝒩.comp ℰ) LinearMap.id (ρ x)).trace ≤
      ∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1) (tensorChannel (𝒩.comp ℰ) LinearMap.id (ρ x)) :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
    (PosSemidef.sum_re_trace_mul_le_kyFanNorm
      (((h𝒩.comp hℰ).tensorChannel IsQuantumChannel.id).isDensityMatrix (hρ x)).posSemidef
      (hP x) (x.val + 1)) (hp x)
theorem exists_rankOnePVM_eq_kyFan_payoff [DecidableEq C] [DecidableEq D] {𝒩 : HomMat C D}
    {ℰ : HomMat A C} (h𝒩 : IsQuantumChannel 𝒩) (hℰ : IsQuantumChannel ℰ) (p : Fin ℓ → ℝ)
    {ρ : Fin ℓ → EndMat (A × B)} (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    ∃ P : Fin ℓ → Fin (Fintype.card (D × B)) → EndMat (D × B), (∀ x, IsRankOnePVM (P x)) ∧
      ∑ x : Fin ℓ, p x * ∑ y ∈ topFin (D × B) (x.val + 1),
          RCLike.re (P x y * tensorChannel (𝒩.comp ℰ) LinearMap.id (ρ x)).trace =
        ∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1)
          (tensorChannel (𝒩.comp ℰ) LinearMap.id (ρ x)) := by
  choose P hP hEq using fun x ↦ PosSemidef.exists_isRankOnePVM_sum_re_trace_mul_eq_kyFanNorm
    (((h𝒩.comp hℰ).tensorChannel IsQuantumChannel.id).isDensityMatrix (hρ x)).posSemidef
  exact ⟨P, hP, Finset.sum_congr rfl fun x _ ↦ by rw [hEq x (x.val + 1)]⟩
private lemma bddAbove_channelGameReward_set [DecidableEq C] {𝒩 : HomMat C D}
    (h𝒩 : IsQuantumChannel 𝒩) {p : Fin ℓ → ℝ} {ρ : Fin ℓ → EndMat (A × B)} (hp : ∀ x, 0 ≤ p x)
    (hρ : ∀ x, (ρ x).IsDensityMatrix) : BddAbove { r : ℝ | ∃ ℰ : HomMat A C, IsQuantumChannel ℰ ∧
      r = ∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1)
        (tensorChannel (𝒩.comp ℰ) LinearMap.id (ρ x)) } := by
  refine ⟨∑ x : Fin ℓ, p x, ?_⟩; rintro r ⟨ℰ, hℰ, rfl⟩
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have h1 := kyFanNorm_le_one_of_isDensityMatrix
    (((h𝒩.comp hℰ).tensorChannel IsQuantumChannel.id).isDensityMatrix (hρ x)) (x.val + 1)
  exact (mul_le_mul_of_nonneg_left h1 (hp x)).trans_eq (mul_one _)
private lemma nonempty_channelGameReward_set [Nonempty C] (𝒩 : HomMat C D) (p : Fin ℓ → ℝ)
    (ρ : Fin ℓ → EndMat (A × B)) : { r : ℝ | ∃ ℰ : HomMat A C, IsQuantumChannel ℰ ∧
      r = ∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1)
        (tensorChannel (𝒩.comp ℰ) LinearMap.id (ρ x)) }.Nonempty := by
  classical
  let c₀ : C := Classical.arbitrary C
  exact ⟨_, replacementChannel A (basisState c₀),
    isQuantumChannel_replacementChannel (isDensityMatrix_basisState c₀), rfl⟩
theorem le_channelGameReward [DecidableEq C] {𝒩 : HomMat C D} {ℰ : HomMat A C}
    (h𝒩 : IsQuantumChannel 𝒩) (hℰ : IsQuantumChannel ℰ) {p : Fin ℓ → ℝ}
    {ρ : Fin ℓ → EndMat (A × B)} (hp : ∀ x, 0 ≤ p x) (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    ∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1) (tensorChannel (𝒩.comp ℰ) LinearMap.id (ρ x)) ≤
      channelGameReward 𝒩 p ρ :=
  le_csSup (bddAbove_channelGameReward_set h𝒩 hp hρ) ⟨ℰ, hℰ, rfl⟩
theorem channelGameReward_le_iff [DecidableEq C] [Nonempty C] {𝒩 : HomMat C D}
    (h𝒩 : IsQuantumChannel 𝒩) {p : Fin ℓ → ℝ} {ρ : Fin ℓ → EndMat (A × B)} (hp : ∀ x, 0 ≤ p x)
    (hρ : ∀ x, (ρ x).IsDensityMatrix) {b : ℝ} : channelGameReward 𝒩 p ρ ≤ b ↔
      ∀ ℰ : HomMat A C, IsQuantumChannel ℰ → ∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1)
        (tensorChannel (𝒩.comp ℰ) LinearMap.id (ρ x)) ≤ b := by
  rw [channelGameReward_def, csSup_le_iff (bddAbove_channelGameReward_set h𝒩 hp hρ)
    (nonempty_channelGameReward_set 𝒩 p ρ)]
  exact ⟨fun h ℰ hℰ ↦ h _ ⟨ℰ, hℰ, rfl⟩, fun h r ⟨ℰ, hℰ, hr⟩ ↦ hr ▸ h ℰ hℰ⟩
theorem channelGameReward_nonneg [DecidableEq C] [Nonempty C] {𝒩 : HomMat C D}
    (h𝒩 : IsQuantumChannel 𝒩) {p : Fin ℓ → ℝ} {ρ : Fin ℓ → EndMat (A × B)} (hp : ∀ x, 0 ≤ p x)
    (hρ : ∀ x, (ρ x).IsDensityMatrix) : 0 ≤ channelGameReward 𝒩 p ρ := by
  let c₀ : C := Classical.arbitrary C
  exact (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x) (kyFanNorm_nonneg _ _)).trans
    (le_channelGameReward h𝒩 (isQuantumChannel_replacementChannel (isDensityMatrix_basisState c₀))
      hp hρ)
theorem channelGameReward_le_one [DecidableEq C] [Nonempty C] {𝒩 : HomMat C D}
    (h𝒩 : IsQuantumChannel 𝒩) {p : Fin ℓ → ℝ} {ρ : Fin ℓ → EndMat (A × B)}
    (h : IsChannelGameEnsemble p ρ) : channelGameReward 𝒩 p ρ ≤ 1 := by
  rw [channelGameReward_le_iff h𝒩 h.1 h.2.2]; intro ℰ hℰ
  refine (Finset.sum_le_sum fun x _ ↦ ?_).trans_eq h.2.1
  have h1 := kyFanNorm_le_one_of_isDensityMatrix
    (((h𝒩.comp hℰ).tensorChannel IsQuantumChannel.id).isDensityMatrix (h.2.2 x)) (x.val + 1)
  exact (mul_le_mul_of_nonneg_left h1 (h.1 x)).trans_eq (mul_one _)
theorem kyFanNorm_tensorChannel_eq_one_of_card_mul_le [DecidableEq C] {𝒩 : HomMat C D}
    {ℰ : HomMat A C} (h𝒩 : IsQuantumChannel 𝒩) (hℰ : IsQuantumChannel ℰ) {ρ : EndMat (A × B)}
    (hρ : ρ.IsDensityMatrix) {w : ℕ} (hw : Fintype.card D * Fintype.card B ≤ w) :
    kyFanNorm w (tensorChannel (𝒩.comp ℰ) LinearMap.id ρ) = 1 :=
  IsDensityMatrix.kyFanNorm_of_card_le
    (((h𝒩.comp hℰ).tensorChannel IsQuantumChannel.id).isDensityMatrix hρ)
    (by simpa [Fintype.card_prod] using hw)
end GameAndReward

private lemma channelGameReward_reindex {A A' B B' C D : Type*} [Fintype A] [DecidableEq A]
    [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    [Fintype C] [Fintype D] {ℓ : ℕ} (eA : A ≃ A') (eB : B ≃ B') (𝒩 : HomMat C D)
    (p : Fin ℓ → ℝ) (ρ : Fin ℓ → EndMat (A × B)) :
    channelGameReward 𝒩 p (fun x ↦ tensorChannel (isometricChannel (permIsometry eA))
      (isometricChannel (permIsometry eB)) (ρ x)) = channelGameReward 𝒩 p ρ := by
  classical
  rw [channelGameReward_def, channelGameReward_def]; congr 1; ext r
  have hB : IsIsometricChannel (isometricChannel (permIsometry eB)) :=
    isIsometricChannel_iff.mpr ⟨permIsometry eB, conjTranspose_mul_permIsometry eB, rfl⟩
  have hid (Ψ : HomMat A C) (x : Fin ℓ) : kyFanNorm (x.val + 1)
      (tensorChannel (𝒩.comp Ψ) (isometricChannel (permIsometry eB)) (ρ x)) =
      kyFanNorm (x.val + 1) (tensorChannel (𝒩.comp Ψ) LinearMap.id (ρ x)) := by
    have hcomp : tensorChannel (𝒩.comp Ψ) (isometricChannel (permIsometry eB)) (ρ x) =
        tensorChannel LinearMap.id (isometricChannel (permIsometry eB))
          (tensorChannel (𝒩.comp Ψ) LinearMap.id (ρ x)) := by
      rw [tensorChannel_comp, LinearMap.id_comp, LinearMap.comp_id]
    rw [hcomp, kyFanNorm_tensorChannel_isometric (IsIsometricChannel.id (A := D)) hB]
  refine ⟨fun ⟨ℰ', hℰ', hr⟩ ↦ ⟨ℰ'.comp (isometricChannel (permIsometry eA)),
      hℰ'.comp (isQuantumChannel_isometricChannel (conjTranspose_mul_permIsometry eA)),
      hr.trans (Finset.sum_congr rfl fun x _ ↦ congrArg (p x * ·) ?_)⟩,
    fun ⟨ℰ, hℰ, hr⟩ ↦ ⟨ℰ.comp (isometricChannel (permIsometry eA.symm)),
      hℰ.comp (isQuantumChannel_isometricChannel (conjTranspose_mul_permIsometry eA.symm)),
      hr.trans (Finset.sum_congr rfl fun x _ ↦ congrArg (p x * ·) ?_)⟩⟩
  · rw [tensorChannel_comp, LinearMap.id_comp, LinearMap.comp_assoc, hid]
  · have hcompA : (ℰ.comp (isometricChannel (permIsometry eA.symm))).comp
        (isometricChannel (permIsometry eA)) = ℰ := by
      rw [LinearMap.comp_assoc]
      change ℰ.comp ((isometricChannel (permIsometry eA.symm)).comp
        (isometricChannel (permIsometry eA.symm.symm))) = ℰ
      rw [isometricChannel_perm_comp_symm eA.symm, LinearMap.comp_id]
    rw [tensorChannel_comp, LinearMap.id_comp, LinearMap.comp_assoc, hcompA, hid]

section ChannelMajorization
variable {C D C' D' : Type*} [Fintype C] [Fintype D] [Fintype C'] [Fintype D']
/-- Quantum channel majorization $\mathcal{M} \precsim_q \mathcal{N}$ over all gambling games. -/
@[expose] def ChannelMajorizedBy (ℳ : HomMat C D) (𝒩 : HomMat C' D') : Prop :=
  ∀ (a b ℓ : ℕ) (p : Fin ℓ → ℝ) (ρ : Fin ℓ → EndMat (Fin a × Fin b)),
    0 < a → 0 < b → IsChannelGameEnsemble p ρ → channelGameReward ℳ p ρ ≤ channelGameReward 𝒩 p ρ
theorem channelMajorizedBy_def (ℳ : HomMat C D) (𝒩 : HomMat C' D') : ChannelMajorizedBy ℳ 𝒩 ↔
    ∀ (a b ℓ : ℕ) (p : Fin ℓ → ℝ) (ρ : Fin ℓ → EndMat (Fin a × Fin b)),
      0 < a → 0 < b → IsChannelGameEnsemble p ρ →
        channelGameReward ℳ p ρ ≤ channelGameReward 𝒩 p ρ := by rfl
/-- Strict quantum channel majorization $\mathcal{M} \prec_q \mathcal{N}$. -/
@[expose] def StrictChannelMajorizedBy (ℳ : HomMat C D) (𝒩 : HomMat C' D') : Prop :=
  ChannelMajorizedBy ℳ 𝒩 ∧ ¬ ChannelMajorizedBy 𝒩 ℳ
theorem strictChannelMajorizedBy_iff {ℳ : HomMat C D} {𝒩 : HomMat C' D'} :
    StrictChannelMajorizedBy ℳ 𝒩 ↔ ChannelMajorizedBy ℳ 𝒩 ∧ ¬ ChannelMajorizedBy 𝒩 ℳ := by rfl
theorem ChannelMajorizedBy.refl (𝒩 : HomMat C D) : ChannelMajorizedBy 𝒩 𝒩 :=
  fun _ _ _ _ _ _ _ _ ↦ le_rfl
theorem ChannelMajorizedBy.trans {C₃ D₃ : Type*} [Fintype C₃] [Fintype D₃]
    {ℳ : HomMat C D} {𝒩 : HomMat C' D'} {𝒦 : HomMat C₃ D₃}
    (hMN : ChannelMajorizedBy ℳ 𝒩) (hNK : ChannelMajorizedBy 𝒩 𝒦) : ChannelMajorizedBy ℳ 𝒦 :=
  fun a b ℓ p ρ ha hb h ↦ (hMN a b ℓ p ρ ha hb h).trans (hNK a b ℓ p ρ ha hb h)
theorem ChannelMajorizedBy.channelGameReward_le {A B : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B] {ℳ : HomMat C D} {𝒩 : HomMat C' D'}
    (hMN : ChannelMajorizedBy ℳ 𝒩) {ℓ : ℕ} {p : Fin ℓ → ℝ} {ρ : Fin ℓ → EndMat (A × B)}
    (h : IsChannelGameEnsemble p ρ) : channelGameReward ℳ p ρ ≤ channelGameReward 𝒩 p ρ := by
  let eA := Fintype.equivFin A; let eB := Fintype.equivFin B
  let Φ := tensorChannel (isometricChannel (permIsometry eA)) (isometricChannel (permIsometry eB))
  have hΦ : IsQuantumChannel Φ :=
    (isQuantumChannel_isometricChannel (conjTranspose_mul_permIsometry eA)).tensorChannel
      (isQuantumChannel_isometricChannel (conjTranspose_mul_permIsometry eB))
  rw [← channelGameReward_reindex eA eB ℳ p ρ, ← channelGameReward_reindex eA eB 𝒩 p ρ]
  exact hMN _ _ ℓ p _ Fintype.card_pos Fintype.card_pos
    ⟨h.1, h.2.1, fun x ↦ hΦ.isDensityMatrix (h.2.2 x)⟩
end ChannelMajorization

/-- Axiomatic quantum channel entropy on CPTP maps between finite nonempty quantum systems. -/
structure QuantumChannelEntropy.{u} where
  /-- Channel entropy value $H(\mathcal{N})$. -/
  val : ∀ {C D : Type u} [Fintype C] [DecidableEq C] [Nonempty C]
    [Fintype D] [DecidableEq D] [Nonempty D], HomMat C D → ℝ
  /-- Non-zero condition on quantum channels. -/
  exists_ne_zero : ∃ (C D : Type u) (_ : Fintype C) (_ : DecidableEq C) (_ : Nonempty C)
    (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D) (𝒩 : HomMat C D),
    IsQuantumChannel 𝒩 ∧ val 𝒩 ≠ 0
  /-- Order-reversing monotonicity under quantum channel majorization. -/
  mono : ∀ {C D C' D' : Type u} [Fintype C] [DecidableEq C] [Nonempty C]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype C'] [DecidableEq C'] [Nonempty C']
    [Fintype D'] [DecidableEq D'] [Nonempty D'] {ℳ : HomMat C D} {𝒩 : HomMat C' D'},
    IsQuantumChannel ℳ → IsQuantumChannel 𝒩 → ChannelMajorizedBy ℳ 𝒩 → val 𝒩 ≤ val ℳ
  /-- Additivity under tensor products of quantum channels. -/
  add_tensor : ∀ {C₁ D₁ C₂ D₂ : Type u} [Fintype C₁] [DecidableEq C₁] [Nonempty C₁]
    [Fintype D₁] [DecidableEq D₁] [Nonempty D₁] [Fintype C₂] [DecidableEq C₂] [Nonempty C₂]
    [Fintype D₂] [DecidableEq D₂] [Nonempty D₂] {𝒩 : HomMat C₁ D₁} {ℳ : HomMat C₂ D₂},
    IsQuantumChannel 𝒩 → IsQuantumChannel ℳ → val (tensorChannel 𝒩 ℳ) = val 𝒩 + val ℳ

/-- Concrete Choi min-entropy functional $-\log_2 \|J^{\mathcal{N}}\|_{(1)}$. -/
def choiMinEntropyVal {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D]
    (𝒩 : HomMat C D) : ℝ := -Real.logb 2 (kyFanNorm 1 (choiMatrix 𝒩))
theorem choiMinEntropyVal_def {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D]
    (𝒩 : HomMat C D) : choiMinEntropyVal 𝒩 = -Real.logb 2 (kyFanNorm 1 (choiMatrix 𝒩)) := by rfl

private lemma kyFanNorm_one_posSemidef {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {M : EndMat α} (hM : M.PosSemidef) :
    kyFanNorm 1 M = hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [PosSemidef.kyFanNorm_eq_sum_eigenvalues₀ hM 1, Finset.sum_eq_single ⟨0, Fintype.card_pos⟩
    (fun k hk hne ↦ absurd (Fin.ext (Nat.lt_one_iff.mp (Finset.mem_filter.mp hk).2)) hne)
    (by simp)]
private lemma kyFanNorm_one_choiMatrix_pos {C D : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    [Fintype D] [Nonempty D] {𝒩 : HomMat C D} (h𝒩 : IsQuantumChannel 𝒩) :
    0 < kyFanNorm 1 (choiMatrix 𝒩) := by
  classical
  have hJ : (choiMatrix 𝒩).PosSemidef := isCPMap_iff.mp h𝒩.isCPMap
  have htr : RCLike.re (choiMatrix 𝒩).trace = Fintype.card C := by
    rw [← Matrix.trace_partialTraceRight,
      (isTracePreserving_iff_partialTraceRight_choiMatrix 𝒩).mp h𝒩.isTracePreserving]
    simp [Matrix.trace_one]
  rw [kyFanNorm_one_posSemidef hJ]
  by_contra hle; push Not at hle
  have h0 (k) : hJ.isHermitian.eigenvalues₀ k = 0 :=
    le_antisymm ((hJ.isHermitian.eigenvalues₀_antitone (Fin.zero_le k)).trans hle)
      (eigenvalues₀_nonneg_of_posSemidef hJ k)
  have hsum := sum_eigenvalues₀_eq_re_trace hJ.isHermitian
  rw [Finset.sum_eq_zero fun k _ ↦ h0 k, htr] at hsum
  exact (Nat.cast_pos.mpr Fintype.card_pos).ne' hsum.symm
private lemma kyFanNorm_one_kronecker {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] {P : EndMat α} {Q : EndMat β} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    kyFanNorm 1 (P ⊗ₖ Q) = kyFanNorm 1 P * kyFanNorm 1 Q := by
  classical
  rw [kyFanNorm_kronecker_eq_diagonal_eigenvalues₀ hP hQ 1, kyFanNorm_one_posSemidef hP,
    kyFanNorm_one_posSemidef hQ]
  let u := hP.isHermitian.eigenvalues₀; let v := hQ.isHermitian.eigenvalues₀
  let p₀ : Fin (Fintype.card α) × Fin (Fintype.card β) :=
    (⟨0, Fintype.card_pos⟩, ⟨0, Fintype.card_pos⟩)
  apply le_antisymm
  · let e := (Fintype.equivFin (Fin (Fintype.card α) × Fin (Fintype.card β))).symm
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort ((fun jk ↦ u jk.1 * v jk.2) ∘ e)
    have hanti : Antitone ((fun jk ↦ u jk.1 * v jk.2) ∘ σ.trans e) := by
      change Antitone (((fun jk ↦ u jk.1 * v jk.2) ∘ e) ∘ σ); rw [← hσ]
      exact TauCeti.decSort_antitone _
    have hn : 0 < Fintype.card (Fin (Fintype.card α) × Fin (Fintype.card β)) := Fintype.card_pos
    rw [kyFanNorm_diagonal_of_antitone (fun jk ↦ mul_nonneg
      (eigenvalues₀_nonneg_of_posSemidef hP jk.1) (eigenvalues₀_nonneg_of_posSemidef hQ jk.2))
      (σ.trans e) hanti 1, Finset.sum_eq_single ⟨0, hn⟩
      (fun k hk hne ↦ absurd (Fin.ext (Nat.lt_one_iff.mp (Finset.mem_filter.mp hk).2)) hne)
      (by simp)]
    exact mul_le_mul (hP.isHermitian.eigenvalues₀_antitone (Fin.zero_le _))
      (hQ.isHermitian.eigenvalues₀_antitone (Fin.zero_le _))
      (eigenvalues₀_nonneg_of_posSemidef hQ _) (eigenvalues₀_nonneg_of_posSemidef hP _)
  · have h := sum_le_kyFanNorm_diagonal (v := fun jk ↦ u jk.1 * v jk.2) (fun jk ↦ mul_nonneg
      (eigenvalues₀_nonneg_of_posSemidef hP jk.1) (eigenvalues₀_nonneg_of_posSemidef hQ jk.2))
      {p₀} (w := 1) (by simp)
    simpa only [Finset.sum_singleton] using h
theorem kyFanNorm_tensorChannel_id_maxEntangledState {C E : Type*} [Fintype C]
    [DecidableEq C] [Fintype E] (Φ : HomMat C E) :
    kyFanNorm 1 (tensorChannel Φ LinearMap.id (maxEntangledState C)) =
      (Fintype.card C : ℝ)⁻¹ * kyFanNorm 1 (choiMatrix Φ) := by
  classical
  have hchoi : tensorChannel Φ LinearMap.id (unnormMaxEntangled C) =
      isometricChannel (permIsometry (Equiv.prodComm C E)) (choiMatrix Φ) := by
    ext ⟨d₁, c₁⟩ ⟨d₂, c₂⟩; rw [isometricChannel_permIsometry_apply]
    simp only [tensorChannel_def, unnormMaxEntangled_apply, LinearMap.id_coe, id_eq,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
      smul_eq_mul, Equiv.prodComm_symm, Equiv.prodComm_apply, choiMatrix_apply, ite_and, ite_mul,
      one_mul, zero_mul, mul_ite, mul_one, mul_zero]; simp
  rw [maxEntangledState_def, LinearMap.map_smul, kyFanNorm_smul, norm_inv, Complex.norm_natCast,
    hchoi, kyFanNorm_isometricChannel (conjTranspose_mul_permIsometry (Equiv.prodComm C E))]
theorem kyFanNorm_choiMatrix_unitaryChannel {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    {𝒰 : HomMat C C} (h𝒰 : IsUnitaryChannel 𝒰) :
    kyFanNorm 1 (choiMatrix 𝒰) = Fintype.card C := by
  have h := kyFanNorm_tensorChannel_id_maxEntangledState 𝒰
  rw [kyFanNorm_tensorChannel_isometric h𝒰.isIsometricChannel IsIsometricChannel.id,
    kyFanNorm_of_isPureState (isPureState_maxEntangledState C) le_rfl] at h
  exact ((eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mp h).symm.trans
    (mul_one _)
private lemma re_quad_le_kyFanNorm_one {α : Type*} [Fintype α] [Nonempty α]
    {J : EndMat α} (hJ : J.PosSemidef) (v : Mat Unit α) :
    RCLike.re ((v * J * vᴴ) () ()) ≤ kyFanNorm 1 J * RCLike.re ((v * vᴴ) () ()) := by
  classical
  let U : EndMat α := hJ.isHermitian.eigenvectorUnitary; let w : Mat Unit α := v * U
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hJ.isHermitian.eigenvectorUnitary.2
  have hJ_eq : v * J * vᴴ =
      w * Matrix.diagonal (fun k ↦ (hJ.isHermitian.eigenvalues k : ℂ)) * wᴴ := by
    conv_lhs => rw [isHermitian_eq_isometricChannel_diagonal hJ.isHermitian,
      isometricChannel_apply]
    dsimp only [U, w]; simp [Matrix.mul_assoc]
  have hnorm (z : ℂ) : RCLike.re (z * star z) = ‖z‖ ^ 2 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_to_complex,
      Complex.ofReal_re]
  have hdiag (k : α) :
      (w * Matrix.diagonal fun j ↦ (hJ.isHermitian.eigenvalues j : ℂ)) () k =
        w () k * (hJ.isHermitian.eigenvalues k : ℂ) := by
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  have hL : RCLike.re ((v * J * vᴴ) () ()) =
      ∑ k : α, hJ.isHermitian.eigenvalues k * ‖w () k‖ ^ 2 := by
    rw [hJ_eq, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hdiag k, Matrix.conjTranspose_apply]
    have hr : w () k * (hJ.isHermitian.eigenvalues k : ℂ) * star (w () k) =
        (hJ.isHermitian.eigenvalues k : ℂ) * (w () k * star (w () k)) := by ring
    rw [hr, RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex, hnorm]
  have hR : RCLike.re ((v * vᴴ) () ()) = ∑ k : α, ‖w () k‖ ^ 2 := by
    have hwv : w * wᴴ = v * vᴴ := by simp [w, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU1]
    rw [← hwv]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, hnorm]
  rw [hL, hR, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_
    (sq_nonneg _)
  rw [kyFanNorm_one_posSemidef hJ]; exact hJ.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
theorem kyFanNorm_one_choiMatrix_comp_le {C C' D' : Type*} [Fintype C] [DecidableEq C]
    [Fintype C'] [DecidableEq C'] [Fintype D'] {𝒩 : HomMat C' D'} {ℰ : HomMat C C'}
    (h𝒩 : IsQuantumChannel 𝒩) (hℰ : IsQuantumChannel ℰ) :
    kyFanNorm 1 (choiMatrix (𝒩.comp ℰ)) ≤ kyFanNorm 1 (choiMatrix 𝒩) := by
  classical
  rcases isEmpty_or_nonempty (C × D') with _ | _
  · rw [Subsingleton.elim (choiMatrix (𝒩.comp ℰ)) 0, kyFanNorm_zero_right]
    exact kyFanNorm_nonneg _ _
  have : Nonempty C := ⟨(Classical.arbitrary (C × D')).1⟩
  have : Nonempty D' := ⟨(Classical.arbitrary (C × D')).2⟩
  rcases isEmpty_or_nonempty C' with _ | _
  · exfalso; have htr := isTracePreserving_iff.mp hℰ.isTracePreserving
      (basisState (Classical.arbitrary C))
    rw [(isDensityMatrix_basisState _).trace] at htr; simp [Matrix.trace] at htr
  obtain ⟨K, hK⟩ := (isCPMap_iff_exists_kraus ℰ).mp hℰ.isCPMap
  have hKT : ∑ s : C × C', (K s)ᵀ * ((K s)ᵀ)ᴴ = 1 := by
    have hK_tp : ∑ s : C × C', (K s)ᴴ * K s = 1 := by
      ext c₁ c₂
      have htr := isTracePreserving_iff.mp hℰ.isTracePreserving (Matrix.single c₂ c₁ (1 : ℂ))
      rw [hK, Matrix.trace_sum] at htr
      have hterm (s) : (K s * Matrix.single c₂ c₁ (1 : ℂ) * (K s)ᴴ).trace =
          ((K s)ᴴ * K s) c₁ c₂ := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_and]
      simp_rw [hterm] at htr; rw [← Matrix.sum_apply] at htr
      have htr1 : (Matrix.single c₂ c₁ (1 : ℂ)).trace = (1 : EndMat C) c₁ c₂ := by
        by_cases hc : c₁ = c₂ <;> simp [hc, eq_comm, Matrix.trace, Matrix.one_apply]
      exact htr.trans htr1
    ext c₁ c₂; simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, mul_comm] using
      congrArg (fun M : EndMat C ↦ star (M c₁ c₂)) hK_tp
  let B : C × C' → Mat (C × D') (C' × D') := fun s ↦ (K s)ᵀ ⊗ₖ (1 : EndMat D')
  have hB_ap (s : C × C') (c : C) (d : D') (c' : C') (d' : D') :
      B s (c, d) (c', d') = if d = d' then K s c' c else 0 := by
    simp [B, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hB_choi : choiMatrix (𝒩.comp ℰ) = ∑ s : C × C', B s * choiMatrix 𝒩 * (B s)ᴴ := by
    ext ⟨c₁, d₁⟩ ⟨c₂, d₂⟩
    rw [choiMatrix_apply, LinearMap.comp_apply, hK, map_sum, Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [apply_eq_sum_choiMatrix 𝒩]
    have hL (c'₁ c'₂ : C') : (K s * Matrix.single c₁ c₂ (1 : ℂ) * (K s)ᴴ) c'₁ c'₂ =
        K s c'₁ c₁ * star (K s c'₂ c₂) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single c₂ (fun l _ hl ↦ by simp [hl.symm]) (by simp),
        Finset.sum_eq_single c₁ (fun k _ hk ↦ by simp [hk.symm]) (by simp)]; simp
    simp_rw [hL]; rw [Finset.sum_comm]; symm
    rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp_rw [Matrix.conjTranspose_apply, hB_ap]
    rw [Finset.sum_comm, Finset.sum_eq_single d₂ (fun d _ hd ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [hd.symm]) (by simp)]
    simp only [↓reduceIte, Matrix.mul_apply, Fintype.sum_prod_type, hB_ap]
    refine Finset.sum_congr rfl fun c'₂ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c'₁ _ ↦ ?_
    rw [Finset.sum_eq_single d₁ (fun d _ hd ↦ by simp [hd.symm]) (by simp)]
    simp only [↓reduceIte]; ring
  have hB_sum : ∑ s : C × C', B s * (B s)ᴴ = 1 := by
    have h1 : (∑ s : C × C', B s * (B s)ᴴ) =
        (∑ s : C × C', (K s)ᵀ * ((K s)ᵀ)ᴴ) ⊗ₖ (1 : EndMat D') := by
      ext ⟨c₁, d₁⟩ ⟨c₂, d₂⟩; simp [B, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.sum_apply, Finset.sum_mul]
    rw [h1, hKT, Matrix.one_kronecker_one]
  obtain ⟨P, hP, hEq⟩ := PosSemidef.exists_isRankOnePVM_sum_re_trace_mul_eq_kyFanNorm
    (isCPMap_iff.mp (h𝒩.comp hℰ).isCPMap)
  let i₀ : Fin (Fintype.card (C × D')) := ⟨0, Fintype.card_pos⟩
  obtain ⟨ψ, hψ, hP0⟩ := isPureState_iff.mp ((isRankOnePVM_iff.mp hP).2 i₀)
  let V : Mat Unit (C × D') := Matrix.of fun _ j ↦ star (ψ j)
  have hVV : Vᴴ * V = P i₀ := by ext j k; simp [V, hP0, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hVV1 : RCLike.re ((V * Vᴴ) () ()) = 1 := by
    have htr : (V * Vᴴ) () () = (P i₀).trace := by
      rw [show (V * Vᴴ) () () = (V * Vᴴ).trace by simp [Matrix.trace], Matrix.trace_mul_comm, hVV]
    rw [htr, (isDensityMatrix_of_isPureState ((isRankOnePVM_iff.mp hP).2 i₀)).trace]; simp
  have hk : kyFanNorm 1 (choiMatrix (𝒩.comp ℰ)) =
      RCLike.re ((V * choiMatrix (𝒩.comp ℰ) * Vᴴ) () ()) := by
    rw [← hEq 1, Finset.sum_eq_single i₀ (fun k hk hne ↦
      absurd (Fin.ext (Nat.lt_one_iff.mp (Finset.mem_filter.mp hk).2)) hne) (by simp [i₀])]
    rw [show (V * choiMatrix (𝒩.comp ℰ) * Vᴴ) () () =
      (V * choiMatrix (𝒩.comp ℰ) * Vᴴ).trace by simp [Matrix.trace]]
    conv_rhs => rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV]
  have hsum1 : ∑ s : C × C', (V * B s) * (V * B s)ᴴ = V * Vᴴ := by
    have hterm_s (s : C × C') : (V * B s) * (V * B s)ᴴ = V * (B s * (B s)ᴴ) * Vᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [hterm_s, ← Matrix.sum_mul, ← Matrix.mul_sum, hB_sum, Matrix.mul_one]
  rw [hk, hB_choi, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, map_sum]
  calc ∑ s : C × C', RCLike.re ((V * (B s * choiMatrix 𝒩 * (B s)ᴴ) * Vᴴ) () ())
      ≤ ∑ s : C × C', kyFanNorm 1 (choiMatrix 𝒩) *
          RCLike.re (((V * B s) * (V * B s)ᴴ) () ()) := Finset.sum_le_sum fun s _ ↦ by
        simpa [Matrix.mul_assoc] using re_quad_le_kyFanNorm_one (isCPMap_iff.mp h𝒩.isCPMap)
          (V * B s)
    _ = kyFanNorm 1 (choiMatrix 𝒩) := by
        rw [← Finset.mul_sum, ← map_sum, ← Matrix.sum_apply, hsum1, hVV1, mul_one]

/-- Monotonicity of $\|J^{\mathcal{N}}\|_{(1)}$ under quantum channel majorization. -/
theorem kyFanNorm_one_choiMatrix_le_of_channelMajorizedBy {C D C' D' : Type*} [Fintype C]
    [DecidableEq C] [Nonempty C] [Fintype D] [Fintype C'] [DecidableEq C'] [Nonempty C']
    [Fintype D'] {ℳ : HomMat C D} {𝒩 : HomMat C' D'} (hℳ : IsQuantumChannel ℳ)
    (h𝒩 : IsQuantumChannel 𝒩) (hMN : ChannelMajorizedBy ℳ 𝒩) :
    kyFanNorm 1 (choiMatrix ℳ) ≤ kyFanNorm 1 (choiMatrix 𝒩) := by
  let p : Fin 1 → ℝ := fun _ ↦ 1; let ρ : Fin 1 → EndMat (C × C) := fun _ ↦ maxEntangledState C
  have hE : IsChannelGameEnsemble p ρ :=
    ⟨fun _ ↦ zero_le_one, by simp [p], fun _ ↦ isDensityMatrix_maxEntangledState C⟩
  have hpos : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  have hL : (Fintype.card C : ℝ)⁻¹ * kyFanNorm 1 (choiMatrix ℳ) ≤ channelGameReward ℳ p ρ := by
    simpa [p, ρ, kyFanNorm_tensorChannel_id_maxEntangledState ℳ] using
      le_channelGameReward hℳ IsQuantumChannel.id hE.1 hE.2.2
  have hR : channelGameReward 𝒩 p ρ ≤ (Fintype.card C : ℝ)⁻¹ * kyFanNorm 1 (choiMatrix 𝒩) := by
    rw [channelGameReward_le_iff h𝒩 hE.1 hE.2.2]; intro ℰ hℰ
    simpa [p, ρ, kyFanNorm_tensorChannel_id_maxEntangledState (𝒩.comp ℰ)] using
      mul_le_mul_of_nonneg_left (kyFanNorm_one_choiMatrix_comp_le h𝒩 hℰ) (inv_nonneg.mpr hpos.le)
  exact le_of_mul_le_mul_left (hL.trans ((hMN.channelGameReward_le hE).trans hR))
    (inv_pos.mpr hpos)

/-- Concrete non-vacuous instance of `QuantumChannelEntropy` given by `choiMinEntropyVal`. -/
def choiMinChannelEntropy.{u} : QuantumChannelEntropy.{u} where
  val 𝒩 := choiMinEntropyVal 𝒩
  exists_ne_zero := by
    refine ⟨ULift.{u} (Fin 2), ULift.{u} (Fin 2), inferInstance, inferInstance, ⟨⟨0⟩⟩,
      inferInstance, inferInstance, ⟨⟨0⟩⟩, LinearMap.id, IsQuantumChannel.id, ?_⟩
    rw [choiMinEntropyVal_def, kyFanNorm_choiMatrix_unitaryChannel IsUnitaryChannel.id,
      show (Fintype.card (ULift.{u} (Fin 2)) : ℝ) = 2 by simp,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num
  mono hℳ h𝒩 hMN := by
    rw [choiMinEntropyVal_def, choiMinEntropyVal_def, neg_le_neg_iff]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (kyFanNorm_one_choiMatrix_pos hℳ)
      (kyFanNorm_one_choiMatrix_le_of_channelMajorizedBy hℳ h𝒩 hMN)
  add_tensor {C₁ D₁ C₂ D₂} _ _ _ _ _ _ _ _ _ _ _ _ {𝒩 ℳ} h𝒩 hℳ := by
    rw [choiMinEntropyVal_def, choiMinEntropyVal_def, choiMinEntropyVal_def]
    let e : (C₁ × C₂) × (D₁ × D₂) ≃ (C₁ × D₁) × (C₂ × D₂) :=
      { toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2)), invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2)),
        left_inv _ := rfl, right_inv _ := rfl }
    have hchoi : choiMatrix (tensorChannel 𝒩 ℳ) =
        isometricChannel (permIsometry e.symm) (choiMatrix 𝒩 ⊗ₖ choiMatrix ℳ) := by
      ext ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩ ⟨⟨c'₁, c'₂⟩, ⟨d'₁, d'₂⟩⟩
      rw [isometricChannel_permIsometry_apply]; simp [e, choiMatrix_apply, tensorChannel_single]
    rw [hchoi, kyFanNorm_isometricChannel (conjTranspose_mul_permIsometry e.symm),
      kyFanNorm_one_kronecker (isCPMap_iff.mp h𝒩.isCPMap) (isCPMap_iff.mp hℳ.isCPMap),
      Real.logb_mul (kyFanNorm_one_choiMatrix_pos h𝒩).ne'
        (kyFanNorm_one_choiMatrix_pos hℳ).ne']; ring


end Papers.arxiv_2110_15330

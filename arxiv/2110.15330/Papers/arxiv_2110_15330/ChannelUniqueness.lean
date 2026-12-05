module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Brandsen, Isabelle J. Geng, Mark M.
   Wilde, Gilad Gour, "Quantum conditional entropy from information-theoretic principles",
   arXiv:2110.15330 (v1), https://arxiv.org/abs/2110.15330. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_15330.ChannelClasses
public import Papers.arxiv_2110_15330.SemiCausal

/-!
# Uniqueness of the Quantum Channel Gambling Game

Section IX and Appendix D of Sarah Brandsen, Isabelle J. Geng, Mark M. Wilde, and Gilad Gour,
*"Quantum conditional entropy from information-theoretic principles"*, `arXiv:2110.15330v1`,
formalized under standard Lean axioms (`main2.tex` lines 1246–1286
and 1722–1822).

- Classical identity channel and qubit Hadamard/`ketPlusState` gates (`classicalIdentityChannel`,
  `hadamard2`, `ketPlusState`).
- Section IX & Appendix D.1: gambling game with a classical communication wire
  (`IsQuantumInstrument`, `classicalWireGameReward`,
  `classicalWireGameReward_classicalIdentity_pure_eq_one`).
- Section IX & Appendix D.2: 3-tooth quantum comb games (`combEval`, `combGameReward`,
  `combGame_C3_breaks_unitary_equiv`, `combGame_C1_breaks_unitary_equiv`,
  `combGameReward_C2_absorbed`). -/

public section
noncomputable section
open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2110_15330
local notation "EndMat " A:max => Matrix A A ℂ
local infixr:26 " ⟶ₘ " => fun A B => Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ
local notation "finLt " n:max w:max => Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < w

/-! ### Classical Identity Channel and Basic Qubit Gates -/

/-- Classical identity (completely dephasing) channel $\mathcal{I}_{\mathrm{CL}}$ on `A`. -/
def classicalIdentityChannel (A : Type*) [Fintype A] [DecidableEq A] : A ⟶ₘ A :=
  classicalChannel (1 : Matrix A A ℝ)

theorem classicalIdentityChannel_def (A : Type*) [Fintype A] [DecidableEq A] :
    classicalIdentityChannel A = classicalChannel (1 : Matrix A A ℝ) := by rfl

@[simp, grind =] theorem classicalIdentityChannel_apply {A : Type*} [Fintype A] [DecidableEq A]
    (X : EndMat A) (i j : A) :
    classicalIdentityChannel A X i j = if i = j then X i i else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [classicalIdentityChannel_def, classicalChannel_apply, ↓reduceIte]
    rw [Finset.sum_eq_single i (fun c _ hc ↦ by simp [hc.symm]) (by simp)]; simp
  · simp [classicalIdentityChannel_def, classicalChannel_apply, hij]

theorem isQuantumChannel_classicalIdentityChannel (A : Type*) [Fintype A] [DecidableEq A] :
    IsQuantumChannel (classicalIdentityChannel A) := by
  refine isQuantumChannel_classicalChannel (Matrix.mem_colStochasticSet_iff.mpr ⟨fun i j ↦ ?_, ?_⟩)
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · intro j; rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)]; simp

@[simp] theorem classicalIdentityChannel_basisState {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) : classicalIdentityChannel A (basisState a) = basisState a := by
  ext i j; by_cases hij : i = j <;> by_cases hai : a = i <;> simp [hij, hai, basisState_apply]

/-- Qubit Hadamard unitary matrix
$H = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
def hadamard2 : EndMat (Fin 2) :=
  ((Real.sqrt 2 : ℂ))⁻¹ • Matrix.of ![![1, 1], ![1, -1]]

theorem hadamard2_def :
    hadamard2 = ((Real.sqrt 2 : ℂ))⁻¹ • Matrix.of ![![1, 1], ![1, -1]] := by rfl

theorem hadamard2_conjTranspose : hadamard2ᴴ = hadamard2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hadamard2_def, Matrix.conjTranspose_apply]

theorem hadamard2_mul_self : hadamard2 * hadamard2 = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 * 2 = 1 := by
    have h2 : (Real.sqrt 2 : ℝ)⁻¹ ^ 2 * 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    exact_mod_cast h2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamard2_def, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hsq
  · linear_combination hsq

theorem hadamard2_mem_unitaryGroup : hadamard2 ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (by
    change hadamard2 * hadamard2ᴴ = 1
    rw [hadamard2_conjTranspose, hadamard2_mul_self])

theorem isUnitaryChannel_hadamard2 : IsUnitaryChannel (isometricChannel hadamard2) :=
  isUnitaryChannel_iff.mpr ⟨hadamard2, hadamard2_mem_unitaryGroup, rfl⟩

/-- The qubit pure state $\ket{+}\!\bra{+} = H \ket{0}\!\bra{0} H^\dagger$. -/
def ketPlusState : EndMat (Fin 2) := isometricChannel hadamard2 (basisState 0)

theorem ketPlusState_def : ketPlusState = isometricChannel hadamard2 (basisState 0) := by rfl

@[simp] theorem ketPlusState_apply (i j : Fin 2) : ketPlusState i j = 2⁻¹ := by
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 2⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [ketPlusState_def, isometricChannel_apply, hadamard2_conjTranspose,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [basisState_apply, hadamard2_def] <;>
    linear_combination hsq

theorem isPureState_ketPlusState : IsPureState ketPlusState := by
  refine isPureState_iff.mpr ⟨fun _ ↦ ((Real.sqrt 2 : ℂ))⁻¹, ?_, ?_⟩
  · simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  · have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 2⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    ext i j; rw [ketPlusState_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hst : star (((Real.sqrt 2 : ℂ))⁻¹) = ((Real.sqrt 2 : ℂ))⁻¹ := by simp
    rw [hst, hsq]

theorem isDensityMatrix_ketPlusState : ketPlusState.IsDensityMatrix :=
  isDensityMatrix_of_isPureState isPureState_ketPlusState

/-! ### Section IX & Appendix D.1: Gambling Game with Classical Wire -/

/-- A quantum instrument `{ℰ m}_{m : M}` consists of CP maps whose sum is a quantum channel. -/
def IsQuantumInstrument {M A C : Type*} [Fintype M] [Fintype A] [DecidableEq A] [Fintype C]
    (ℰ : M → (A ⟶ₘ C)) : Prop :=
  (∀ m, IsCPMap (ℰ m)) ∧ IsQuantumChannel (∑ m, ℰ m)

theorem isQuantumInstrument_iff {M A C : Type*} [Fintype M] [Fintype A] [DecidableEq A]
    [Fintype C] {ℰ : M → (A ⟶ₘ C)} :
    IsQuantumInstrument ℰ ↔ (∀ m, IsCPMap (ℰ m)) ∧ IsQuantumChannel (∑ m, ℰ m) := by rfl

/-- Expected reward in the channel gambling game augmented by a classical communication wire `M`
from the preprocessor instrument `ℰ` to the final measurement. -/
def classicalWireGameReward (M : Type*) [Fintype M] {A B C D : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [Fintype D] {ℓ : ℕ}
    (𝒩 : C ⟶ₘ D) (p : Fin ℓ → ℝ) (ρ : Fin ℓ → EndMat (A × B)) : ℝ :=
  sSup { r : ℝ | ∃ ℰ : M → (A ⟶ₘ C), IsQuantumInstrument ℰ ∧
    r = ∑ x : Fin ℓ, p x * ∑ m : M,
      kyFanNorm (x.val + 1) (tensorChannel (𝒩.comp (ℰ m)) LinearMap.id (ρ x)) }

theorem classicalWireGameReward_def (M : Type*) [Fintype M] {A B C D : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [Fintype D] {ℓ : ℕ}
    (𝒩 : C ⟶ₘ D) (p : Fin ℓ → ℝ) (ρ : Fin ℓ → EndMat (A × B)) :
    classicalWireGameReward M 𝒩 p ρ = sSup { r : ℝ | ∃ ℰ : M → (A ⟶ₘ C),
      IsQuantumInstrument ℰ ∧ r = ∑ x : Fin ℓ, p x * ∑ m : M,
        kyFanNorm (x.val + 1) (tensorChannel (𝒩.comp (ℰ m)) LinearMap.id (ρ x)) } := by rfl

private lemma kyFanNorm_le_re_trace_of_posSemidef {α : Type*} [Fintype α] {X : EndMat α}
    (hX : X.PosSemidef) (w : ℕ) : kyFanNorm w X ≤ RCLike.re X.trace := by
  classical
  rw [PosSemidef.kyFanNorm_eq_sum_eigenvalues₀ hX w, ← sum_eigenvalues₀_eq_re_trace hX.isHermitian]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun k _ _ ↦ eigenvalues₀_nonneg_of_posSemidef hX k

private lemma tensorChannel_sum_left_id {ι A B D : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (s : Finset ι) (Φ : ι → (A ⟶ₘ D)) (X : EndMat (A × B)) :
    tensorChannel (∑ m ∈ s, Φ m) LinearMap.id X =
      ∑ m ∈ s, tensorChannel (Φ m) LinearMap.id X := by
  classical
  have hadd (Φ₁ Φ₂ : A ⟶ₘ D) : tensorChannel (Φ₁ + Φ₂) LinearMap.id X =
      tensorChannel Φ₁ LinearMap.id X + tensorChannel Φ₂ LinearMap.id X := by
    simp [tensorChannel_def, Matrix.add_kronecker, Finset.sum_add_distrib]
  induction s using Finset.induction_on with
  | empty => simp [tensorChannel_def]
  | @insert m₀ s hm ih => rw [Finset.sum_insert hm, Finset.sum_insert hm, hadd, ih]

private lemma one_mem_upperBounds_classicalWireGameReward_set {M A B C D : Type*} [Fintype M]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype D] {ℓ : ℕ} {𝒩 : C ⟶ₘ D} (h𝒩 : IsQuantumChannel 𝒩) {p : Fin ℓ → ℝ}
    {ρ : Fin ℓ → EndMat (A × B)} (hE : IsChannelGameEnsemble p ρ) :
    (1 : ℝ) ∈ upperBounds { r : ℝ | ∃ ℰ : M → (A ⟶ₘ C), IsQuantumInstrument ℰ ∧
      r = ∑ x : Fin ℓ, p x * ∑ m : M,
        kyFanNorm (x.val + 1) (tensorChannel (𝒩.comp (ℰ m)) LinearMap.id (ρ x)) } := by
  classical
  rintro r ⟨ℰ, hℰ_inst, rfl⟩
  obtain ⟨hℰ_cp, hℰ_ch⟩ := isQuantumInstrument_iff.mp hℰ_inst
  have hsum_m (x : Fin ℓ) : ∑ m : M,
      kyFanNorm (x.val + 1) (tensorChannel (𝒩.comp (ℰ m)) LinearMap.id (ρ x)) ≤ 1 := by
    have hpsd (m : M) : (tensorChannel (𝒩.comp (ℰ m)) LinearMap.id (ρ x)).PosSemidef :=
      ((h𝒩.isCPMap.comp (hℰ_cp m)).tensorChannel IsQuantumChannel.id.isCPMap).posSemidef
        (hE.2.2 x).posSemidef
    refine (Finset.sum_le_sum fun m _ ↦ kyFanNorm_le_re_trace_of_posSemidef (hpsd m) _).trans ?_
    rw [← map_sum, ← Matrix.trace_sum, ← tensorChannel_sum_left_id]
    have hcomp : (∑ m : M, 𝒩.comp (ℰ m)) = 𝒩.comp (∑ m : M, ℰ m) := by
      ext X i j; simp [LinearMap.sum_apply, map_sum, Matrix.sum_apply]
    rw [hcomp, ((h𝒩.comp hℰ_ch).tensorChannel IsQuantumChannel.id).isDensityMatrix
      (hE.2.2 x) |>.re_trace]
  exact (Finset.sum_le_sum fun x _ ↦
    (mul_le_mul_of_nonneg_left (hsum_m x) (hE.1 x)).trans_eq (mul_one _)).trans_eq hE.2.1

/-- Appendix D.1 (`main2.tex:1724–1761`): Adding a 1-bit classical communication wire allows the
qubit classical identity channel $\mathcal{I}_{\mathrm{CL}}$ to achieve reward `1` in every pure
bipartite state game $\ket{\psi_{AB}}\!\bra{\psi_{AB}} \otimes \rho_X$. -/
theorem classicalWireGameReward_classicalIdentity_pure_eq_one {ℓ : ℕ} {p : Fin ℓ → ℝ}
    {ψ_AB : EndMat (Fin 2 × Fin 2)} (hψ : IsPureState ψ_AB)
    (hE : IsChannelGameEnsemble p (fun _ ↦ ψ_AB)) :
    classicalWireGameReward (Fin 2) (classicalIdentityChannel (Fin 2)) p (fun _ ↦ ψ_AB) = 1 := by
  let 𝒩 := classicalIdentityChannel (Fin 2)
  have h𝒩 := isQuantumChannel_classicalIdentityChannel (Fin 2)
  let ℰ : Fin 2 → (Fin 2 ⟶ₘ Fin 2) := fun m ↦
    { toFun X := X m m • basisState m
      map_add' X Y := by simp [add_smul]
      map_smul' c X := by simp [mul_smul] }
  have hℰ_cp (m : Fin 2) : IsCPMap (ℰ m) := by
    refine isCPMap_of_kraus (ι := Unit) (fun _ ↦ basisState m) fun X ↦ ?_
    ext i j; fin_cases m <;> fin_cases i <;> fin_cases j <;>
      simp [ℰ, Matrix.mul_apply, basisState_apply]
  have hℰ_sum : ∑ m : Fin 2, ℰ m = 𝒩 := by
    ext X i j; fin_cases i <;> fin_cases j <;>
      simp [ℰ, 𝒩, Fin.sum_univ_two, basisState_apply, classicalIdentityChannel_apply]
  have hℰ_inst : IsQuantumInstrument ℰ := isQuantumInstrument_iff.mpr ⟨hℰ_cp, hℰ_sum ▸ h𝒩⟩
  have hbu := one_mem_upperBounds_classicalWireGameReward_set (M := Fin 2) h𝒩 hE
  rw [classicalWireGameReward_def]
  apply le_antisymm
  · exact csSup_le ⟨_, ℰ, hℰ_inst, rfl⟩ hbu
  · refine (le_of_eq ?_).trans (le_csSup ⟨1, hbu⟩ ⟨ℰ, hℰ_inst, rfl⟩)
    obtain ⟨v, hv_norm, rfl⟩ := isPureState_iff.mp hψ
    have hinner (x : Fin ℓ) : ∑ m : Fin 2, kyFanNorm (x.val + 1)
        (tensorChannel (𝒩.comp (ℰ m)) LinearMap.id (Matrix.vecMulVec v (star v))) = 1 := by
      have hm (m : Fin 2) : kyFanNorm (x.val + 1)
          (tensorChannel (𝒩.comp (ℰ m)) LinearMap.id (Matrix.vecMulVec v (star v))) =
            ∑ b : Fin 2, ‖v (m, b)‖ ^ 2 := by
        let w : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = m then v (m, p.2) else 0
        have hmat : tensorChannel (𝒩.comp (ℰ m)) LinearMap.id (Matrix.vecMulVec v (star v)) =
            Matrix.vecMulVec w (star w) := by
          ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
          rw [tensorChannel_def]
          fin_cases m <;> fin_cases i₁ <;> fin_cases b₁ <;> fin_cases i₂ <;> fin_cases b₂ <;>
            simp [ℰ, 𝒩, w, Fin.sum_univ_two, basisState_apply, Matrix.single_apply,
              Matrix.vecMulVec_apply]
        rw [hmat]
        let s : ℝ := ∑ b : Fin 2, ‖v (m, b)‖ ^ 2
        have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hw_sum : ∑ p : Fin 2 × Fin 2, ‖w p‖ ^ 2 = s := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single m
            (fun i _ hi ↦ Finset.sum_eq_zero fun b _ ↦ by simp [w, hi]) (by simp)]
          simp [w, s]
        rcases hs_nn.eq_or_lt with hs0 | hs_pos
        · have hw0 (p) : w p = 0 := by
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg ‖w p‖).mp
              (hw_sum.trans hs0.symm) p (Finset.mem_univ p)
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
          have hzero : Matrix.vecMulVec w (star w) = 0 := by ext; simp [Matrix.vecMulVec_apply, hw0]
          rw [hzero, kyFanNorm_zero_right, hs0]
        · let u : Fin 2 × Fin 2 → ℂ := fun p ↦ ((Real.sqrt s : ℂ))⁻¹ * w p
          have hu_pure : IsPureState (Matrix.vecMulVec u (star u)) := by
            refine isPureState_iff.mpr ⟨u, ?_, rfl⟩
            have hterm (p) : ‖u p‖ ^ 2 = s⁻¹ * ‖w p‖ ^ 2 := by
              simp [u, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg s),
                mul_pow, inv_pow, Real.sq_sqrt hs_pos.le]
            simp_rw [hterm, ← Finset.mul_sum, hw_sum, inv_mul_cancel₀ hs_pos.ne']
          have hscale : Matrix.vecMulVec w (star w) = (s : ℂ) • Matrix.vecMulVec u (star u) := by
            ext p q; simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.star_apply, u,
              star_mul', star_inv₀, smul_eq_mul]
            have hst : star (Real.sqrt s : ℂ) = (Real.sqrt s : ℂ) := by simp
            rw [hst]
            have hsq : (s : ℂ) * ((Real.sqrt s : ℂ))⁻¹ * ((Real.sqrt s : ℂ))⁻¹ = 1 := by
              have hr : s * (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ = 1 := by
                rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt hs_pos.le, mul_inv_cancel₀ hs_pos.ne']
              have hc := congrArg Complex.ofReal hr
              push_cast at hc; exact hc
            linear_combination w p * star (w q) * hsq.symm
          rw [hscale, kyFanNorm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
            kyFanNorm_of_isPureState hu_pure (Nat.succ_pos _), mul_one]
      simp_rw [hm]
      exact (Fintype.sum_prod_type fun p : Fin 2 × Fin 2 ↦ ‖v p‖ ^ 2).symm.trans hv_norm
    dsimp only [𝒩] at hinner
    simp_rw [hinner, mul_one]; exact hE.2.1.symm

/-! ### Section IX & Appendix D.2: Quantum Comb Games -/

/-- Evaluation of a 3-tooth quantum comb `(C₁, C₂, C₃)` with player preprocessor `ℰ` and channel
`𝒩` on tripartite state `X` on `(A × B) × E` (`game_with_combs.PNG`):
`(C₃ ⊗ id_{E'}) ∘ (𝒩 ⊗ C₂) ∘ (C₁ ⊗ id_E) ∘ (ℰ ⊗ id_{B × E})`. -/
def combEval {A A' B B' C D D' E E' : Type*} [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype C]
    [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype E']
    [DecidableEq E'] (𝒩 : C ⟶ₘ D) (C₁ : (A' × B) ⟶ₘ (C × B)) (C₂ : (B × E) ⟶ₘ (B' × E'))
    (C₃ : (D × B') ⟶ₘ (D' × B')) (ℰ : A ⟶ₘ A') (X : EndMat ((A × B) × E)) :
    EndMat ((D' × B') × E') :=
  let s₀ : EndMat ((A' × B) × E) := tensorChannel (tensorChannel ℰ LinearMap.id) LinearMap.id X
  let s₁ : EndMat ((C × B) × E) := tensorChannel C₁ LinearMap.id s₀
  let s₂ : EndMat (D × (B' × E')) :=
    tensorChannel 𝒩 C₂ ((assocMatrixEquiv C B E).symm s₁)
  tensorChannel C₃ LinearMap.id (assocMatrixEquiv D B' E' s₂)

theorem combEval_def {A A' B B' C D D' E E' : Type*} [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype C]
    [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype E']
    [DecidableEq E'] (𝒩 : C ⟶ₘ D) (C₁ : (A' × B) ⟶ₘ (C × B)) (C₂ : (B × E) ⟶ₘ (B' × E'))
    (C₃ : (D × B') ⟶ₘ (D' × B')) (ℰ : A ⟶ₘ A') (X : EndMat ((A × B) × E)) :
    combEval 𝒩 C₁ C₂ C₃ ℰ X =
      tensorChannel C₃ LinearMap.id (assocMatrixEquiv D B' E' (tensorChannel 𝒩 C₂
        ((assocMatrixEquiv C B E).symm (tensorChannel C₁ LinearMap.id
          (tensorChannel (tensorChannel ℰ LinearMap.id) LinearMap.id X))))) := by rfl

/-- Expected reward of `𝒩` in the quantum comb game `(C₁, C₂, C₃, p, ρ)`. -/
def combGameReward {A A' B B' C D D' E E' : Type*} [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype C]
    [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype D'] [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E'] {ℓ : ℕ} (𝒩 : C ⟶ₘ D) (C₁ : (A' × B) ⟶ₘ (C × B))
    (C₂ : (B × E) ⟶ₘ (B' × E')) (C₃ : (D × B') ⟶ₘ (D' × B')) (p : Fin ℓ → ℝ)
    (ρ : Fin ℓ → EndMat ((A × B) × E)) : ℝ :=
  sSup { r : ℝ | ∃ ℰ : A ⟶ₘ A', IsQuantumChannel ℰ ∧
    r = ∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1) (combEval 𝒩 C₁ C₂ C₃ ℰ (ρ x)) }

theorem combGameReward_def {A A' B B' C D D' E E' : Type*} [Fintype A] [DecidableEq A]
    [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype D'] [Fintype E]
    [DecidableEq E] [Fintype E'] [DecidableEq E'] {ℓ : ℕ} (𝒩 : C ⟶ₘ D)
    (C₁ : (A' × B) ⟶ₘ (C × B)) (C₂ : (B × E) ⟶ₘ (B' × E')) (C₃ : (D × B') ⟶ₘ (D' × B'))
    (p : Fin ℓ → ℝ) (ρ : Fin ℓ → EndMat ((A × B) × E)) :
    combGameReward 𝒩 C₁ C₂ C₃ p ρ = sSup { r : ℝ | ∃ ℰ : A ⟶ₘ A', IsQuantumChannel ℰ ∧
      r = ∑ x : Fin ℓ, p x * kyFanNorm (x.val + 1) (combEval 𝒩 C₁ C₂ C₃ ℰ (ρ x)) } := by rfl

private lemma combEval_id_C2_id {A A' B C D D' E : Type*} [Fintype A] [DecidableEq A]
    [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] (𝒩 : C ⟶ₘ D)
    (C₁ : (A' × B) ⟶ₘ (C × B)) (C₃ : (D × B) ⟶ₘ (D' × B)) (ℰ : A ⟶ₘ A')
    (X : EndMat ((A × B) × E)) :
    combEval 𝒩 C₁ (LinearMap.id : (B × E) ⟶ₘ (B × E)) C₃ ℰ X =
      tensorChannel (C₃.comp ((tensorChannel 𝒩 LinearMap.id).comp C₁)) LinearMap.id
        (tensorChannel (tensorChannel ℰ LinearMap.id) LinearMap.id X) := by
  have hassoc (Y : EndMat ((C × B) × E)) :
      assocMatrixEquiv D B E (tensorChannel 𝒩 LinearMap.id ((assocMatrixEquiv C B E).symm Y)) =
        tensorChannel (tensorChannel 𝒩 LinearMap.id) LinearMap.id Y := by
    have hs (c₁ c₂ : C) (b₁ b₂ : B) (e₁ e₂ : E) :
        Matrix.single ((c₁, b₁), e₁) ((c₂, b₂), e₂) (1 : ℂ) =
          (Matrix.single c₁ c₂ 1 ⊗ₖ Matrix.single b₁ b₂ 1) ⊗ₖ Matrix.single e₁ e₂ 1 := by
      ext ⟨⟨c, b⟩, e⟩ ⟨⟨c', b'⟩, e'⟩
      by_cases hc : c₁ = c <;> by_cases hb : b₁ = b <;> by_cases he : e₁ = e <;>
        by_cases hc' : c₂ = c' <;> by_cases hb' : b₂ = b' <;> by_cases he' : e₂ = e' <;>
        simp [Prod.ext_iff, hc, hb, he, hc', hb', he']
    have hkr (M : EndMat C) (N : EndMat B) (K : EndMat E) :
        (assocMatrixEquiv C B E).symm ((M ⊗ₖ N) ⊗ₖ K) = M ⊗ₖ (N ⊗ₖ K) := by
      ext ⟨c₁, b₁, e₁⟩ ⟨c₂, b₂, e₂⟩; simp [Matrix.kroneckerMap_apply, mul_assoc]
    have hkr' (M : EndMat D) (N : EndMat B) (K : EndMat E) :
        assocMatrixEquiv D B E (M ⊗ₖ (N ⊗ₖ K)) = (M ⊗ₖ N) ⊗ₖ K := by
      ext ⟨⟨d₁, b₁⟩, e₁⟩ ⟨⟨d₂, b₂⟩, e₂⟩; simp [Matrix.kroneckerMap_apply, mul_assoc]
    conv_lhs => rw [matrix_eq_sum_single Y]
    conv_rhs => rw [matrix_eq_sum_single Y]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, map_smul, map_smul, map_smul]
    refine congrArg (Y r s • ·) ?_
    simp only [hs, hkr, tensorChannel_kronecker, hkr', LinearMap.id_apply]
  rw [combEval_def, hassoc, tensorChannel_comp, tensorChannel_comp, LinearMap.id_comp,
    LinearMap.id_comp, LinearMap.comp_assoc]

private lemma basisState_zero_triple_eq :
    basisState (((0 : Fin 2), (0 : Fin 2)), (0 : Fin 2)) =
      (basisState (0 : Fin 2) ⊗ₖ basisState (0 : Fin 2)) ⊗ₖ basisState (0 : Fin 2) := by
  ext ⟨⟨a₁, b₁⟩, e₁⟩ ⟨⟨a₂, b₂⟩, e₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases e₁ <;>
    fin_cases a₂ <;> fin_cases b₂ <;> fin_cases e₂ <;> simp [basisState_apply]

private lemma basisState_zero_pair_eq :
    basisState ((0 : Fin 2), (0 : Fin 2)) = basisState (0 : Fin 2) ⊗ₖ basisState (0 : Fin 2) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp [basisState_apply]

/-- Appendix D.2 (`main2.tex:1765–1791`): Allowing an arbitrary post-processing comb `C₃` assigns
different rewards (`1` vs `1 / 2`) to unitarily equivalent pure-state replacement channels
`𝒩₁ = R_{|0⟩⟨0|}` and `𝒩₂ = H ∘ 𝒩₁ = R_|+⟩⟨+|`. -/
theorem combGame_C3_breaks_unitary_equiv :
    ∃ (C₃ : (Fin 2 × Fin 2) ⟶ₘ (Fin 2 × Fin 2)),
      IsQuantumChannel C₃ ∧
      let 𝒩₁ := replacementChannel (Fin 2) (basisState (0 : Fin 2))
      let 𝒩₂ := (isometricChannel hadamard2).comp 𝒩₁
      let p : Fin 1 → ℝ := fun _ ↦ 1
      let ρ : Fin 1 → EndMat ((Fin 2 × Fin 2) × Fin 2) :=
        fun _ ↦ basisState (((0 : Fin 2), (0 : Fin 2)), (0 : Fin 2))
      combGameReward 𝒩₁ LinearMap.id LinearMap.id C₃ p ρ = 1 ∧
      combGameReward 𝒩₂ LinearMap.id LinearMap.id C₃ p ρ = 1 / 2 := by
  let s000 : (Fin 2 × Fin 2) × Fin 2 := ((0, 0), 0)
  let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    Matrix.of fun out inp ↦ if out = (inp.1, inp.1) then 1 else 0
  have hP : P ∈ Matrix.colStochasticSet (Fin 2 × Fin 2) (Fin 2 × Fin 2) := by
    refine Matrix.mem_colStochasticSet_iff.mpr ⟨fun out inp ↦ by dsimp [P]; split_ifs <;> norm_num,
      fun inp ↦ ?_⟩
    rw [Finset.sum_eq_single (inp.1, inp.1) (fun out _ hne ↦ by simp [P, hne]) (by simp)]
    simp [P]
  let C₃ := classicalChannel P
  refine ⟨C₃, isQuantumChannel_classicalChannel hP, ?_, ?_⟩
  · have hval (ℰ : Fin 2 ⟶ₘ Fin 2) (hℰ : IsQuantumChannel ℰ) :
        kyFanNorm 1 (combEval (replacementChannel (Fin 2) (basisState (0 : Fin 2))) LinearMap.id
          LinearMap.id C₃ ℰ (basisState s000)) = 1 := by
      have htr : (ℰ (basisState 0)).trace = 1 :=
        (hℰ.isDensityMatrix (isDensityMatrix_basisState 0)).trace
      have hev : combEval (replacementChannel (Fin 2) (basisState (0 : Fin 2))) LinearMap.id
          LinearMap.id C₃ ℰ (basisState s000) = basisState s000 := by
        rw [combEval_id_C2_id]; dsimp only [s000]
        rw [basisState_zero_triple_eq, tensorChannel_kronecker, tensorChannel_kronecker,
          LinearMap.id_apply, LinearMap.id_apply, tensorChannel_kronecker, LinearMap.comp_apply,
          LinearMap.comp_id, tensorChannel_kronecker, replacementChannel_apply, htr, one_smul]
        ext ⟨⟨d₁, b₁⟩, e₁⟩ ⟨⟨d₂, b₂⟩, e₂⟩
        fin_cases d₁ <;> fin_cases b₁ <;> fin_cases e₁ <;>
          fin_cases d₂ <;> fin_cases b₂ <;> fin_cases e₂ <;>
          simp [C₃, P, classicalChannel_apply, Fintype.sum_prod_type, basisState_apply]
      rw [hev, kyFanNorm_of_isPureState (isPureState_basisState _) le_rfl]
    have hset : { r : ℝ | ∃ ℰ : Fin 2 ⟶ₘ Fin 2, IsQuantumChannel ℰ ∧
        r = ∑ x : Fin 1, (1 : ℝ) * kyFanNorm (x.val + 1)
          (combEval (replacementChannel (Fin 2) (basisState (0 : Fin 2))) LinearMap.id
            LinearMap.id C₃ ℰ (basisState s000)) } = {1} := by
      ext r; simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, one_mul, Set.mem_ofPred,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨ℰ, hℰ, hr⟩ ↦ hr.trans (hval ℰ hℰ), fun hr ↦ ⟨LinearMap.id, IsQuantumChannel.id,
        hr.trans (hval LinearMap.id IsQuantumChannel.id).symm⟩⟩
    dsimp only [s000] at hset; rw [combGameReward_def, hset, csSup_singleton]
  · let 𝒩₂ :=
      (isometricChannel hadamard2).comp (replacementChannel (Fin 2) (basisState (0 : Fin 2)))
    have hval (ℰ : Fin 2 ⟶ₘ Fin 2) (hℰ : IsQuantumChannel ℰ) :
        kyFanNorm 1 (combEval 𝒩₂ LinearMap.id LinearMap.id C₃ ℰ (basisState s000)) = 1 / 2 := by
      have htr : (ℰ (basisState 0)).trace = 1 :=
        (hℰ.isDensityMatrix (isDensityMatrix_basisState 0)).trace
      let v : (Fin 2 × Fin 2) × Fin 2 → ℝ := fun p ↦
        if p = ((0, 0), 0) ∨ p = ((1, 1), 0) then 1 / 2 else 0
      have hev : combEval 𝒩₂ LinearMap.id LinearMap.id C₃ ℰ (basisState s000) =
          Matrix.diagonal fun p ↦ (v p : ℂ) := by
        rw [combEval_id_C2_id]; dsimp only [s000, 𝒩₂]
        rw [basisState_zero_triple_eq, tensorChannel_kronecker, tensorChannel_kronecker,
          LinearMap.id_apply, LinearMap.id_apply, tensorChannel_kronecker, LinearMap.comp_apply,
          LinearMap.comp_id, tensorChannel_kronecker, LinearMap.comp_apply,
          replacementChannel_apply, htr, one_smul, ← ketPlusState_def]
        ext ⟨⟨d₁, b₁⟩, e₁⟩ ⟨⟨d₂, b₂⟩, e₂⟩
        fin_cases d₁ <;> fin_cases b₁ <;> fin_cases e₁ <;>
          fin_cases d₂ <;> fin_cases b₂ <;> fin_cases e₂ <;>
          simp [C₃, P, v, classicalChannel_apply, Fintype.sum_prod_type, basisState_apply]
      rw [hev]
      apply le_antisymm
      · let e := (Fintype.equivFin ((Fin 2 × Fin 2) × Fin 2)).symm
        obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (v ∘ e)
        have hv_nn (p) : 0 ≤ v p := by dsimp [v]; split_ifs <;> norm_num
        have hanti : Antitone (v ∘ σ.trans e) := by
          change Antitone ((v ∘ e) ∘ σ); rw [← hσ]; exact TauCeti.decSort_antitone _
        rw [kyFanNorm_diagonal_of_antitone hv_nn (σ.trans e) hanti 1,
          Finset.sum_eq_single ⟨0, by decide⟩
            (fun k hk hne ↦ absurd (Fin.ext (Nat.lt_one_iff.mp (Finset.mem_filter.mp hk).2)) hne)
            (by simp)]
        dsimp [v]; split_ifs <;> norm_num
      · have hv_nn (p) : 0 ≤ v p := by dsimp [v]; split_ifs <;> norm_num
        simpa [v] using sum_le_kyFanNorm_diagonal hv_nn {((0, 0), 0)} (w := 1) (by simp)
    have hset : { r : ℝ | ∃ ℰ : Fin 2 ⟶ₘ Fin 2, IsQuantumChannel ℰ ∧
        r = ∑ x : Fin 1, (1 : ℝ) * kyFanNorm (x.val + 1)
          (combEval 𝒩₂ LinearMap.id LinearMap.id C₃ ℰ (basisState s000)) } = {1 / 2} := by
      ext r; simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, one_mul, Set.mem_ofPred,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨ℰ, hℰ, hr⟩ ↦ hr.trans (hval ℰ hℰ), fun hr ↦ ⟨LinearMap.id, IsQuantumChannel.id,
        hr.trans (hval LinearMap.id IsQuantumChannel.id).symm⟩⟩
    dsimp only [s000, 𝒩₂] at hset; rw [combGameReward_def, hset, csSup_singleton]

/-- Appendix D.2 (`main2.tex:1793–1815`): Allowing an arbitrary pre-processing comb `C₁` assigns
different rewards (`1` vs `1 / 2`) to unitarily conjugate projective measurement channels
`𝒩₁ = ℐ_CL` and `𝒩₂ = H ∘ ℐ_CL ∘ Hᴴ`. -/
theorem combGame_C1_breaks_unitary_equiv :
    ∃ (C₁ : (Fin 2 × Fin 2) ⟶ₘ (Fin 2 × Fin 2)),
      IsQuantumChannel C₁ ∧
      let 𝒩₁ := classicalIdentityChannel (Fin 2)
      let 𝒩₂ := (isometricChannel hadamard2).comp
        (𝒩₁.comp (isometricChannel hadamard2ᴴ))
      let p : Fin 1 → ℝ := fun _ ↦ 1
      let ρ : Fin 1 → EndMat ((Fin 2 × Fin 2) × Fin 2) :=
        fun _ ↦ basisState (((0 : Fin 2), (0 : Fin 2)), (0 : Fin 2))
      combGameReward 𝒩₁ C₁ LinearMap.id LinearMap.id p ρ = 1 ∧
      combGameReward 𝒩₂ C₁ LinearMap.id LinearMap.id p ρ = 1 / 2 := by
  let s000 : (Fin 2 × Fin 2) × Fin 2 := ((0, 0), 0)
  let C₁ := replacementChannel (Fin 2 × Fin 2) (basisState ((0 : Fin 2), (0 : Fin 2)))
  refine ⟨C₁, isQuantumChannel_replacementChannel (isDensityMatrix_basisState _), ?_, ?_⟩
  · have hval (ℰ : Fin 2 ⟶ₘ Fin 2) (hℰ : IsQuantumChannel ℰ) :
        kyFanNorm 1 (combEval (classicalIdentityChannel (Fin 2)) C₁ LinearMap.id LinearMap.id ℰ
          (basisState s000)) = 1 := by
      have htr : (ℰ (basisState 0) ⊗ₖ basisState (0 : Fin 2)).trace = 1 :=
        (isDensityMatrix_kronecker (hℰ.isDensityMatrix (isDensityMatrix_basisState 0))
          (isDensityMatrix_basisState 0)).trace
      have hev : combEval (classicalIdentityChannel (Fin 2)) C₁ LinearMap.id LinearMap.id ℰ
          (basisState s000) = basisState s000 := by
        rw [combEval_id_C2_id]; dsimp only [s000]
        rw [basisState_zero_triple_eq, tensorChannel_kronecker, tensorChannel_kronecker,
          LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_comp, tensorChannel_kronecker,
          LinearMap.comp_apply, LinearMap.id_apply]
        dsimp only [C₁]
        rw [replacementChannel_apply, htr, one_smul, basisState_zero_pair_eq,
          tensorChannel_kronecker, classicalIdentityChannel_basisState, LinearMap.id_apply,
          ← basisState_zero_triple_eq]
      rw [hev, kyFanNorm_of_isPureState (isPureState_basisState _) le_rfl]
    have hset : { r : ℝ | ∃ ℰ : Fin 2 ⟶ₘ Fin 2, IsQuantumChannel ℰ ∧
        r = ∑ x : Fin 1, (1 : ℝ) * kyFanNorm (x.val + 1)
          (combEval (classicalIdentityChannel (Fin 2)) C₁ LinearMap.id LinearMap.id ℰ
            (basisState s000)) } = {1} := by
      ext r; simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, one_mul, Set.mem_ofPred,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨ℰ, hℰ, hr⟩ ↦ hr.trans (hval ℰ hℰ), fun hr ↦ ⟨LinearMap.id, IsQuantumChannel.id,
        hr.trans (hval LinearMap.id IsQuantumChannel.id).symm⟩⟩
    dsimp only [s000] at hset; rw [combGameReward_def, hset, csSup_singleton]
  · let 𝒩₁ := classicalIdentityChannel (Fin 2)
    let 𝒩₂ := (isometricChannel hadamard2).comp (𝒩₁.comp (isometricChannel hadamard2ᴴ))
    have hval (ℰ : Fin 2 ⟶ₘ Fin 2) (hℰ : IsQuantumChannel ℰ) :
        kyFanNorm 1 (combEval 𝒩₂ C₁ LinearMap.id LinearMap.id ℰ (basisState s000)) = 1 / 2 := by
      have htr : (ℰ (basisState 0) ⊗ₖ basisState (0 : Fin 2)).trace = 1 :=
        (isDensityMatrix_kronecker (hℰ.isDensityMatrix (isDensityMatrix_basisState 0))
          (isDensityMatrix_basisState 0)).trace
      have hN2 : 𝒩₂ (basisState 0) = maxMixedState (Fin 2) := by
        dsimp only [𝒩₂, 𝒩₁]; rw [LinearMap.comp_apply, LinearMap.comp_apply,
          hadamard2_conjTranspose, ← ketPlusState_def]
        have hdiag : classicalIdentityChannel (Fin 2) ketPlusState = maxMixedState (Fin 2) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [classicalIdentityChannel_apply, maxMixedState_apply]
        rw [hdiag, isometricChannel_apply, maxMixedState_def, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hadamard2_conjTranspose, hadamard2_mul_self]
      have hev : combEval 𝒩₂ C₁ LinearMap.id LinearMap.id ℰ (basisState s000) =
          (maxMixedState (Fin 2) ⊗ₖ basisState (0 : Fin 2)) ⊗ₖ basisState (0 : Fin 2) := by
        rw [combEval_id_C2_id]; dsimp only [s000]
        rw [basisState_zero_triple_eq, tensorChannel_kronecker, tensorChannel_kronecker,
          LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_comp, tensorChannel_kronecker,
          LinearMap.comp_apply, LinearMap.id_apply]
        dsimp only [C₁]
        rw [replacementChannel_apply, htr, one_smul, basisState_zero_pair_eq,
          tensorChannel_kronecker, hN2, LinearMap.id_apply]
      rw [hev]
      let v : (Fin 2 × Fin 2) × Fin 2 → ℝ := fun p ↦ if p.1.2 = 0 ∧ p.2 = 0 then 1 / 2 else 0
      have hdiag : ((maxMixedState (Fin 2) ⊗ₖ basisState (0 : Fin 2)) ⊗ₖ basisState (0 : Fin 2)) =
          Matrix.diagonal fun p ↦ (v p : ℂ) := by
        ext ⟨⟨d₁, b₁⟩, e₁⟩ ⟨⟨d₂, b₂⟩, e₂⟩
        fin_cases d₁ <;> fin_cases b₁ <;> fin_cases e₁ <;>
          fin_cases d₂ <;> fin_cases b₂ <;> fin_cases e₂ <;>
          simp [v, maxMixedState_apply, basisState_apply]
      rw [hdiag]
      apply le_antisymm
      · let e := (Fintype.equivFin ((Fin 2 × Fin 2) × Fin 2)).symm
        obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (v ∘ e)
        have hv_nn (p) : 0 ≤ v p := by dsimp [v]; split_ifs <;> norm_num
        have hanti : Antitone (v ∘ σ.trans e) := by
          change Antitone ((v ∘ e) ∘ σ); rw [← hσ]; exact TauCeti.decSort_antitone _
        rw [kyFanNorm_diagonal_of_antitone hv_nn (σ.trans e) hanti 1,
          Finset.sum_eq_single ⟨0, by decide⟩
            (fun k hk hne ↦ absurd (Fin.ext (Nat.lt_one_iff.mp (Finset.mem_filter.mp hk).2)) hne)
            (by simp)]
        dsimp [v]; split_ifs <;> norm_num
      · have hv_nn (p) : 0 ≤ v p := by dsimp [v]; split_ifs <;> norm_num
        simpa [v] using sum_le_kyFanNorm_diagonal hv_nn {((0, 0), 0)} (w := 1) (by simp)
    have hset : { r : ℝ | ∃ ℰ : Fin 2 ⟶ₘ Fin 2, IsQuantumChannel ℰ ∧
        r = ∑ x : Fin 1, (1 : ℝ) * kyFanNorm (x.val + 1)
          (combEval 𝒩₂ C₁ LinearMap.id LinearMap.id ℰ (basisState s000)) } = {1 / 2} := by
      ext r; simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, one_mul, Set.mem_ofPred,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨ℰ, hℰ, hr⟩ ↦ hr.trans (hval ℰ hℰ), fun hr ↦ ⟨LinearMap.id, IsQuantumChannel.id,
        hr.trans (hval LinearMap.id IsQuantumChannel.id).symm⟩⟩
    dsimp only [s000, 𝒩₂, 𝒩₁] at hset; rw [combGameReward_def, hset, csSup_singleton]

private lemma single_triple_eq {A B E : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (a₁ a₂ : A) (b₁ b₂ : B) (e₁ e₂ : E) :
    Matrix.single ((a₁, b₁), e₁) ((a₂, b₂), e₂) (1 : ℂ) =
      (Matrix.single a₁ a₂ 1 ⊗ₖ Matrix.single b₁ b₂ 1) ⊗ₖ Matrix.single e₁ e₂ 1 := by
  ext ⟨⟨a, b⟩, e⟩ ⟨⟨a', b'⟩, e'⟩
  by_cases ha : a₁ = a <;> by_cases hb : b₁ = b <;> by_cases he : e₁ = e <;>
    by_cases ha' : a₂ = a' <;> by_cases hb' : b₂ = b' <;> by_cases he' : e₂ = e' <;>
    simp [Prod.ext_iff, ha, hb, he, ha', hb', he']

private lemma combEval_id_C1_C2_eq {A B B' C D D' E E' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E'] (𝒩 : C ⟶ₘ D) (C₂ : (B × E) ⟶ₘ (B' × E'))
    (C₃ : (D × B') ⟶ₘ (D' × B')) (ℰ : A ⟶ₘ C) (X : EndMat ((A × B) × E)) :
    combEval 𝒩 (LinearMap.id : (C × B) ⟶ₘ (C × B)) C₂ C₃ ℰ X =
      tensorChannel C₃ LinearMap.id (assocMatrixEquiv D B' E'
        (tensorChannel (𝒩.comp ℰ) LinearMap.id
          (tensorChannel LinearMap.id C₂ ((assocMatrixEquiv A B E).symm X)))) := by
  rw [combEval_def, tensorChannel_id_id]
  have hassoc (Y : EndMat ((A × B) × E)) :
      (assocMatrixEquiv C B E).symm (tensorChannel (tensorChannel ℰ LinearMap.id) LinearMap.id Y) =
        tensorChannel ℰ LinearMap.id ((assocMatrixEquiv A B E).symm Y) := by
    have hkr_in (M : EndMat A) (N : EndMat B) (K : EndMat E) :
        (assocMatrixEquiv A B E).symm ((M ⊗ₖ N) ⊗ₖ K) = M ⊗ₖ (N ⊗ₖ K) := by
      ext ⟨a₁, b₁, e₁⟩ ⟨a₂, b₂, e₂⟩; simp [Matrix.kroneckerMap_apply, mul_assoc]
    have hkr_out (M : EndMat C) (N : EndMat B) (K : EndMat E) :
        (assocMatrixEquiv C B E).symm ((M ⊗ₖ N) ⊗ₖ K) = M ⊗ₖ (N ⊗ₖ K) := by
      ext ⟨c₁, b₁, e₁⟩ ⟨c₂, b₂, e₂⟩; simp [Matrix.kroneckerMap_apply, mul_assoc]
    conv_lhs => rw [matrix_eq_sum_single Y]
    conv_rhs => rw [matrix_eq_sum_single Y]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, map_smul, map_smul, map_smul]
    refine congrArg (Y r s • ·) ?_
    rw [single_triple_eq, tensorChannel_kronecker, tensorChannel_kronecker, LinearMap.id_apply,
      LinearMap.id_apply, hkr_out, hkr_in, tensorChannel_kronecker, LinearMap.id_apply]
  rw [hassoc, tensorChannel_comp, LinearMap.comp_id, tensorChannel_comp, LinearMap.id_comp,
    LinearMap.comp_id]

/-- Appendix D.2 (`main2.tex:1817–1821`): When `C₁` is identity and `C₃` is unitary, `C₂` acting on
`(B, E)` is absorbed into the initial state preparation `ρ_ABE^{(x)} ↦ (id_A ⊗ C₂)(ρ_ABE^{(x)})`. -/
theorem combGameReward_C2_absorbed_of_isUnitaryChannel {A B B' C D E E' : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype C]
    [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype E']
    [DecidableEq E'] {ℓ : ℕ} (𝒩 : C ⟶ₘ D) (C₂ : (B × E) ⟶ₘ (B' × E'))
    {C₃ : (D × B') ⟶ₘ (D × B')} (hC₃ : IsUnitaryChannel C₃) (p : Fin ℓ → ℝ)
    (ρ : Fin ℓ → EndMat ((A × B) × E)) :
    combGameReward 𝒩 (LinearMap.id : (C × B) ⟶ₘ (C × B)) C₂ C₃ p ρ =
      channelGameReward 𝒩 p
        (fun x ↦ tensorChannel LinearMap.id C₂ ((assocMatrixEquiv A B E).symm (ρ x))) := by
  classical
  rw [combGameReward_def, channelGameReward_def]
  refine congrArg sSup (Set.ext fun r ↦ exists_congr fun ℰ ↦ and_congr_right fun _ ↦ ?_)
  have heq (x : Fin ℓ) : kyFanNorm (x.val + 1)
      (combEval 𝒩 LinearMap.id C₂ C₃ ℰ (ρ x)) =
      kyFanNorm (x.val + 1)
        (tensorChannel (𝒩.comp ℰ) LinearMap.id
          (tensorChannel LinearMap.id C₂ ((assocMatrixEquiv A B E).symm (ρ x)))) := by
    rw [combEval_id_C1_C2_eq, kyFanNorm_tensorChannel_isometric hC₃.isIsometricChannel
      IsIsometricChannel.id]
    have hiso (M : EndMat (D × (B' × E'))) :
        assocMatrixEquiv D B' E' M =
          isometricChannel (permIsometry (Equiv.prodAssoc D B' E').symm) M := by
      ext ⟨⟨d₁, b₁⟩, e₁⟩ ⟨⟨d₂, b₂⟩, e₂⟩
      rw [assocMatrixEquiv_apply, isometricChannel_permIsometry_apply]; rfl
    rw [hiso, kyFanNorm_isometricChannel (conjTranspose_mul_permIsometry _)]
  simp_rw [heq]

/-- Appendix D.2 (`main2.tex:1817–1821`): When `C₁` and `C₃` are identity channels, `C₂` acting on
`(B, E)` is absorbed into the initial state preparation `ρ_ABE^{(x)} ↦ (id_A ⊗ C₂)(ρ_ABE^{(x)})`. -/
theorem combGameReward_C2_absorbed {A B B' C D E E' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {ℓ : ℕ} (𝒩 : C ⟶ₘ D) (C₂ : (B × E) ⟶ₘ (B' × E')) (p : Fin ℓ → ℝ)
    (ρ : Fin ℓ → EndMat ((A × B) × E)) :
    combGameReward 𝒩 (LinearMap.id : (C × B) ⟶ₘ (C × B)) C₂
        (LinearMap.id : (D × B') ⟶ₘ (D × B')) p ρ =
      channelGameReward 𝒩 p
        (fun x ↦ tensorChannel LinearMap.id C₂ ((assocMatrixEquiv A B E).symm (ρ x))) :=
  combGameReward_C2_absorbed_of_isUnitaryChannel 𝒩 C₂ IsUnitaryChannel.id p ρ

end Papers.arxiv_2110_15330

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Brandsen, Isabelle J. Geng, Mark M.
   Wilde, Gilad Gour, "Quantum conditional entropy from information-theoretic principles",
   arXiv:2110.15330 (v1), https://arxiv.org/abs/2110.15330. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_15330.ConditionalEntropy
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Universal Bounds and Separability Nonnegativity for Quantum Conditional Entropy

Discrete Heisenberg–Weyl operators, generalized Bell basis, CUSC teleportation, and Theorem 1
(`val_maxEntangledState`, `neg_logb_min_card_le_val`, `val_nonneg_of_isSeparableState`) of
Section III (`main2.tex` lines 375–451) of Sarah Brandsen,
Isabelle J. Geng, Mark M. Wilde, and Gilad Gour, *"Quantum conditional entropy from
information-theoretic principles"*, `arXiv:2110.15330v1`, formalized under standard Lean axioms. -/

public section
noncomputable section
open scoped ComplexOrder Kronecker Matrix MatrixOrder
universe u

namespace Papers.arxiv_2110_15330
local notation "Mat " A:max B:max => Matrix A B ℂ
local notation "EndMat " A:max => Matrix A A ℂ
local infixr:26 " ⟶ₘ " => fun A B => Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ

private lemma nonempty_of_isDensityMatrix {S : Type*} [Fintype S] {ρ : EndMat S}
    (hρ : ρ.IsDensityMatrix) : Nonempty S := by
  by_contra hS; rw [not_nonempty_iff] at hS
  exact zero_ne_one ((by simp [Matrix.trace] : ρ.trace = 0).symm.trans hρ.trace)

private lemma isDensityMatrix_one_punit : (1 : EndMat PUnit.{u + 1}).IsDensityMatrix :=
  (show (1 : EndMat PUnit.{u + 1}) = maxMixedState PUnit.{u + 1} by
    ext ⟨⟩ ⟨⟩; simp [maxMixedState_apply]) ▸ isDensityMatrix_maxMixedState PUnit.{u + 1}

private lemma linearMap_ext_single {S V : Type*} [Finite S] [DecidableEq S] [AddCommMonoid V]
    [Module ℂ V] {L₁ L₂ : EndMat S →ₗ[ℂ] V}
    (h : ∀ i j : S, L₁ (Matrix.single i j 1) = L₂ (Matrix.single i j 1)) (X : EndMat S) :
    L₁ X = L₂ X := by
  have _ := Fintype.ofFinite S; rw [matrix_eq_sum_single X]
  simp only [map_sum, LinearMap.map_smul, h]

private lemma trace_mul_single {S : Type*} [Fintype S] [DecidableEq S] (P : EndMat S) (i j : S) :
    (P * Matrix.single i j (1 : ℂ)).trace = P j i := by
  rw [Matrix.trace, Finset.sum_eq_single j (fun b _ hb ↦ by
    simp [Matrix.diag_apply, Matrix.mul_apply, hb.symm]) (by simp),
    Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single i (fun a _ ha ↦ by
      simp [ha.symm]) (by simp)]
  simp

private lemma posSemidef_of_hermitian_idem {S : Type*} [Fintype S] {P : EndMat S}
    (hH : Pᴴ = P) (hI : P * P = P) : P.PosSemidef :=
  (show P = Pᴴ * P by rw [hH, hI]) ▸ Matrix.posSemidef_conjTranspose_mul_self P

private lemma exists_conjTranspose_mul_self_of_posSemidef {S : Type*} [Fintype S] {P : EndMat S}
    (hP : P.PosSemidef) : ∃ R : EndMat S, Rᴴ * R = P := by
  classical
  let hH := hP.isHermitian; let U : EndMat S := (hH.eigenvectorUnitary : EndMat S)
  refine ⟨Matrix.of fun i j ↦ (Real.sqrt (hH.eigenvalues i) : ℂ) * star (U j i), ?_⟩
  ext i j; rw [hH.apply_eq_sum_eigenvalues i j, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : ((Real.sqrt (hH.eigenvalues k) : ℂ) * (Real.sqrt (hH.eigenvalues k) : ℂ)) =
      (hH.eigenvalues k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hP.eigenvalues_nonneg k)]
  rw [Matrix.conjTranspose_apply]
  simp only [Matrix.of_apply, star_mul', star_star]
  simp only [Complex.star_def, Complex.conj_ofReal]
  calc (Real.sqrt (hH.eigenvalues k) : ℂ) * U i k *
        ((Real.sqrt (hH.eigenvalues k) : ℂ) * (starRingEnd ℂ) (U j k))
      = ((Real.sqrt (hH.eigenvalues k) : ℂ) * (Real.sqrt (hH.eigenvalues k) : ℂ)) *
          U i k * (starRingEnd ℂ) (U j k) := by ring
    _ = (hH.eigenvalues k : ℂ) * U i k * (starRingEnd ℂ) (U j k) := by rw [hsq]

private def permMat {S T : Type*} [DecidableEq T] (e : S ≃ T) : Mat T S :=
  Matrix.of fun t s ↦ if e s = t then 1 else 0

private lemma permMat_conj_mul {S T : Type*} [DecidableEq S] [Fintype T] [DecidableEq T]
    (e : S ≃ T) : (permMat e)ᴴ * permMat e = 1 := by
  ext s₁ s₂; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e s₁)
    (fun _ _ ht ↦ by simp [permMat, ht.symm]) (by simp)]
  by_cases h : s₁ = s₂ <;> simp [permMat, h, eq_comm]

private lemma permMat_isometric_single {S T : Type*} [Fintype S] [DecidableEq S] [DecidableEq T]
    (e : S ≃ T) (s₁ s₂ : S) :
    isometricChannel (permMat e) (Matrix.single s₁ s₂ 1) = Matrix.single (e s₁) (e s₂) 1 := by
  ext x₁ x₂; rw [isometricChannel_apply, Matrix.mul_apply, Finset.sum_eq_single s₂
    (fun _ _ hs ↦ by simp [Matrix.mul_apply, hs.symm]) (by simp), Matrix.mul_apply,
    Finset.sum_eq_single s₁ (fun _ _ hs ↦ by simp [hs.symm]) (by simp)]
  by_cases h1 : x₁ = e s₁ <;> by_cases h2 : x₂ = e s₂ <;> simp [permMat, h1, h2, eq_comm]

private def subProdChannel {A B A' B' : Type*} (eA : A ≃ A') (eB : B ≃ B') :
    (A × B) ⟶ₘ (A' × B') :=
  { toFun X := X.submatrix (eA.prodCongr eB).symm (eA.prodCongr eB).symm
    map_add' _ _ := rfl, map_smul' _ _ := rfl }

private lemma isCUSC_subProdChannel {A B A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B']
    (eA : A ≃ A') (eB : B ≃ B') : IsCUSC (subProdChannel eA eB) := by
  let _ := Classical.decEq B'
  have hVA_r : permMat eA * (permMat eA)ᴴ = 1 := by
    have hs : (permMat eA)ᴴ = permMat eA.symm := by
      ext; simp [permMat, Equiv.eq_symm_apply, eq_comm]
    have h := permMat_conj_mul eA.symm; rwa [← hs, Matrix.conjTranspose_conjTranspose] at h
  have heq : subProdChannel eA eB =
      tensorChannel (isometricChannel (permMat eA)) (isometricChannel (permMat eB)) := by
    refine LinearMap.ext (linearMap_ext_single fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ ?_)
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [subProdChannel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, tensorChannel_single,
      permMat_isometric_single, Matrix.kroneckerMap_apply, Matrix.single_apply, Prod.ext_iff,
      Equiv.eq_symm_apply]
    split_ifs <;> first | tauto | ring
  rw [heq]
  exact isCUSC_tensorChannel_of_map_maxMixedState
    (isQuantumChannel_isometricChannel (permMat_conj_mul eA))
    (isQuantumChannel_isometricChannel (permMat_conj_mul eB)) (by
      rw [isometricChannel_apply, maxMixedState_def, maxMixedState_def, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hVA_r, Fintype.card_congr eA])

private lemma exists_col_isometry_of_isPureState {S : Type u} [Fintype S] {ψ : EndMat S}
    (hψ : IsPureState ψ) :
    ∃ V : Mat S PUnit.{u + 1}, Vᴴ * V = 1 ∧ ψ = isometricChannel V (1 : EndMat PUnit.{u + 1}) := by
  rcases isPureState_iff.mp hψ with ⟨v, hv, rfl⟩
  let V : Mat S PUnit.{u + 1} := Matrix.of fun s _ ↦ v s
  refine ⟨V, ?_, by ext; simp [isometricChannel_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, V]⟩
  ext ⟨⟩ ⟨⟩
  have h1 (s : S) : star (v s) * v s = ((‖v s‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte, V,
    Matrix.of_apply, h1, ← Complex.ofReal_sum, hv, Complex.ofReal_one]

/-! ### Discrete Weyl Operators, Generalized Bell Basis, and Universal Lower Bound -/

/-- Primitive $d$-th root of unity $\exp(2\pi i / d)$ used in discrete Weyl operators. -/
def weylRoot (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

theorem weylRoot_def (d : ℕ) :
    weylRoot d = Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) := by rfl

/-- Discrete Heisenberg–Weyl unitary operator $W_{x,z}$ on `Fin d`. -/
def weylUnitary {d : ℕ} (x z : Fin d) : EndMat (Fin d) :=
  Matrix.of fun j k ↦ if j = k + x then weylRoot d ^ (z.val * k.val) else 0

theorem weylUnitary_def {d : ℕ} (x z : Fin d) :
    weylUnitary x z =
      Matrix.of fun j k ↦ if j = k + x then weylRoot d ^ (z.val * k.val) else 0 := by rfl

@[simp, grind =] theorem weylUnitary_apply {d : ℕ} (x z j k : Fin d) :
    weylUnitary x z j k = if j = k + x then weylRoot d ^ (z.val * k.val) else 0 := by rfl

/-- Generalized Bell state $(W_{x,z} \otimes I)\phi^+(W_{x,z}^{\mathsf{H}} \otimes I)$ on
`Fin d × Fin d`. -/
def bellState {d : ℕ} (x z : Fin d) : EndMat (Fin d × Fin d) :=
  tensorChannel (isometricChannel (weylUnitary x z)) LinearMap.id (maxEntangledState (Fin d))

theorem bellState_def {d : ℕ} (x z : Fin d) : bellState x z =
    tensorChannel (isometricChannel (weylUnitary x z)) LinearMap.id
      (maxEntangledState (Fin d)) := by rfl

private lemma weylRoot_pow_conj_mul (d k : ℕ) : weylRoot d ^ k * star (weylRoot d ^ k) = 1 := by
  let θ : ℝ := 2 * Real.pi / (d : ℝ)
  have hθ : weylRoot d = Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp only [weylRoot, θ]; push_cast; ring_nf
  rw [hθ, ← Complex.exp_nat_mul, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal]

section WeylAndBell
variable {d : ℕ} [NeZero d]

private lemma weylRoot_pow_card : weylRoot d ^ d = 1 := by
  rw [weylRoot, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d)), Complex.exp_two_pi_mul_I]

private lemma sum_weylRoot_char (a b : Fin d) :
    ∑ m : Fin d, (weylRoot d ^ a.val * star (weylRoot d ^ b.val)) ^ m.val =
      if a = b then (d : ℂ) else 0 := by
  by_cases hab : a = b
  · subst hab; simp_rw [weylRoot_pow_conj_mul]; simp
  · simp only [hab, ↓reduceIte]
    set ω : ℂ := weylRoot d ^ a.val * star (weylRoot d ^ b.val)
    have hω_pow : ω ^ d = 1 := by
      dsimp only [ω]
      rw [mul_pow, ← pow_mul, mul_comm a.val d, pow_mul, weylRoot_pow_card, one_pow, one_mul,
        ← star_pow, ← pow_mul, mul_comm b.val d, pow_mul, weylRoot_pow_card, one_pow, star_one]
    have hlt_ne_one {u v : ℕ} (huv : u < v) (hvd : v < d) :
        weylRoot d ^ v * star (weylRoot d ^ u) ≠ 1 := by
      let θ : ℝ := 2 * Real.pi / (d : ℝ)
      have hθ : weylRoot d = Complex.exp ((θ : ℂ) * Complex.I) := by
        dsimp only [weylRoot, θ]; push_cast; ring_nf
      have hdiff : weylRoot d ^ v * star (weylRoot d ^ u) =
          Complex.exp (2 * Real.pi * Complex.I * ((v - u : ℕ) : ℂ) / (d : ℂ)) := by
        rw [hθ, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.star_def,
          ← Complex.exp_conj, ← Complex.exp_add]
        congr 1; simp only [map_mul, Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I,
          θ, Nat.cast_sub huv.le]; push_cast; ring
      rw [hdiff, Ne, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne d)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hω_ne : ω ≠ 1 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · intro hc
        have hst : weylRoot d ^ b.val * star (weylRoot d ^ a.val) = 1 := by
          calc weylRoot d ^ b.val * star (weylRoot d ^ a.val)
              = star ω := by dsimp only [ω]; rw [star_mul, star_star, mul_comm]
            _ = 1 := by rw [hc, star_one]
        exact hlt_ne_one hlt b.isLt hst
      · exact hlt_ne_one hgt a.isLt
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ ω ^ n), geom_sum_eq hω_ne d, hω_pow, sub_self,
      zero_div]

@[simp] theorem weylUnitary_zero_zero : weylUnitary (0 : Fin d) 0 = 1 := by
  ext j k; simp [weylUnitary_apply, Matrix.one_apply]

theorem weylUnitary_conjTranspose_mul_self (x z : Fin d) :
    (weylUnitary x z)ᴴ * weylUnitary x z = 1 := by
  ext k₁ k₂; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (k₁ + x)
    (fun j _ hj ↦ by simp [weylUnitary_apply, hj]) (by simp)]
  by_cases hk : k₁ = k₂
  · subst hk; simp only [Matrix.conjTranspose_apply, weylUnitary_apply, ↓reduceIte]
    rw [mul_comm, weylRoot_pow_conj_mul]
  · simp [weylUnitary_apply, hk, show k₁ + x ≠ k₂ + x from fun hc ↦ hk (add_right_cancel hc)]

theorem weylUnitary_mul_conjTranspose_self (x z : Fin d) :
    weylUnitary x z * (weylUnitary x z)ᴴ = 1 := by
  ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (j₁ - x)
    (fun k _ hk ↦ by
      have hne : j₁ ≠ k + x := by rintro rfl; exact hk (add_sub_cancel_right k x).symm
      simp [weylUnitary_apply, hne]) (by simp)]
  by_cases hj : j₁ = j₂
  · subst hj; simp only [weylUnitary_apply, Matrix.conjTranspose_apply, sub_add_cancel, ↓reduceIte]
    exact weylRoot_pow_conj_mul d _
  · simp [weylUnitary_apply, hj, Ne.symm hj, sub_add_cancel]

theorem weylUnitary_mem_unitaryGroup (x z : Fin d) :
    weylUnitary x z ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (weylUnitary_mul_conjTranspose_self x z)

theorem trace_conjTranspose_weylUnitary_mul (x₁ z₁ x₂ z₂ : Fin d) :
    ((weylUnitary x₁ z₁)ᴴ * weylUnitary x₂ z₂).trace =
      if (x₁, z₁) = (x₂, z₂) then (d : ℂ) else 0 := by
  rw [Matrix.trace]
  by_cases hx : x₁ = x₂
  · subst hx
    have hdiag (k : Fin d) : ((weylUnitary x₁ z₁)ᴴ * weylUnitary x₁ z₂) k k =
        (weylRoot d ^ z₂.val * star (weylRoot d ^ z₁.val)) ^ k.val := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (k + x₁)
        (fun j _ hj ↦ by simp [weylUnitary_apply, hj]) (by simp)]
      simp only [Matrix.conjTranspose_apply, weylUnitary_apply, ↓reduceIte]
      rw [pow_mul, pow_mul, star_pow, mul_comm, ← mul_pow]
    simp only [Matrix.diag_apply, hdiag, Prod.mk.injEq, true_and]
    simpa [eq_comm] using sum_weylRoot_char z₂ z₁
  · have hzero (k : Fin d) : ((weylUnitary x₁ z₁)ᴴ * weylUnitary x₂ z₂) k k = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = k + x₁
      · simp [weylUnitary_apply, show j ≠ k + x₂ by rw [hj]; exact fun hc ↦ hx (add_left_cancel hc)]
      · simp [weylUnitary_apply, hj]
    simp [Matrix.diag_apply, hzero, hx]

/-- Single-system Weyl twirling identity
$\sum_{x,z} W_{x,z} M W_{x,z}^{\mathsf{H}} = d \mathrm{Tr}(M) I$. -/
theorem sum_weylUnitary_conj (M : EndMat (Fin d)) :
    ∑ x : Fin d, ∑ z : Fin d, weylUnitary x z * M * (weylUnitary x z)ᴴ =
      (d : ℂ) • (M.trace • 1) := by
  ext j₁ j₂
  have hentry (x z : Fin d) : (weylUnitary x z * M * (weylUnitary x z)ᴴ) j₁ j₂ =
      M (j₁ - x) (j₂ - x) *
        (weylRoot d ^ (j₁ - x).val * star (weylRoot d ^ (j₂ - x).val)) ^ z.val := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (j₂ - x) (fun k₂ _ hk₂ ↦ by
      have hne : j₂ ≠ k₂ + x := by rintro rfl; exact hk₂ (add_sub_cancel_right k₂ x).symm
      simp [weylUnitary_apply, hne]) (by simp), Matrix.mul_apply, Finset.sum_eq_single (j₁ - x)
      (fun k₁ _ hk₁ ↦ by
        have hne : j₁ ≠ k₁ + x := by rintro rfl; exact hk₁ (add_sub_cancel_right k₁ x).symm
        simp [weylUnitary_apply, hne]) (by simp)]
    simp only [weylUnitary_apply, Matrix.conjTranspose_apply, sub_add_cancel, ↓reduceIte]
    have hph : weylRoot d ^ (z.val * (j₁ - x).val) * star (weylRoot d ^ (z.val * (j₂ - x).val)) =
        (weylRoot d ^ (j₁ - x).val * star (weylRoot d ^ (j₂ - x).val)) ^ z.val := by
      rw [mul_comm z.val, mul_comm z.val, pow_mul, pow_mul, star_pow, mul_pow]
    linear_combination M (j₁ - x) (j₂ - x) * hph
  simp only [Matrix.sum_apply, hentry, ← Finset.mul_sum, sum_weylRoot_char]
  by_cases hj : j₁ = j₂
  · subst hj; simp only [↓reduceIte, ← Finset.sum_mul, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_one]
    have hs : ∑ i : Fin d, M (j₁ - i) (j₁ - i) = M.trace :=
      Equiv.sum_comp (Equiv.subLeft j₁) fun y ↦ M y y
    rw [hs, mul_comm]
  · simp [hj, fun x : Fin d ↦ show j₁ - x ≠ j₂ - x from fun hc ↦ hj (sub_left_inj.mp hc)]

theorem bellState_apply (x z : Fin d) (p q : Fin d × Fin d) :
    bellState x z p q =
      (d : ℂ)⁻¹ * (weylUnitary x z p.1 p.2 * star (weylUnitary x z q.1 q.2)) := by
  have hunnorm : maxEntangledState (Fin d) =
      (d : ℂ)⁻¹ • ∑ a : Fin d, ∑ b : Fin d, Matrix.single (a, a) (b, b) (1 : ℂ) := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [maxEntangledState_apply, Fintype.card_fin, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.single_apply, Prod.ext_iff, smul_eq_mul]
    by_cases h1 : i₁ = k₁ ∧ i₂ = k₂
    · rcases h1 with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single i₁ (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
        (by simp), Finset.sum_eq_single i₂ (fun b _ hb ↦ by simp [hb]) (by simp)]
      simp
    · rw [ite_eq_right_iff.mpr fun hc ↦ (h1 hc).elim]
      suffices ∑ a : Fin d, ∑ b : Fin d,
          (if (a = i₁ ∧ a = k₁) ∧ b = i₂ ∧ b = k₂ then (1 : ℂ) else 0) = 0 by rw [this, mul_zero]
      exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
        ite_eq_right_iff.mpr fun ⟨⟨rfl, hk⟩, ⟨rfl, hl⟩⟩ ↦ (h1 ⟨hk, hl⟩).elim
  rcases p with ⟨j₁, k₁⟩; rcases q with ⟨j₂, k₂⟩
  rw [bellState_def, hunnorm, map_smul, map_sum]
  simp only [map_sum, tensorChannel_single, isometricChannel_apply, LinearMap.id_coe, id_eq,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, smul_eq_mul]; congr 1
  rw [Finset.sum_eq_single k₁ (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha]) (by simp),
    Finset.sum_eq_single k₂ (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_one]
  rw [Matrix.mul_apply, Finset.sum_eq_single k₂ (fun b _ hb ↦ by
    simp [Matrix.mul_apply, hb.symm]) (by simp), Matrix.mul_apply,
    Finset.sum_eq_single k₁ (fun a _ ha ↦ by simp [ha.symm]) (by simp)]; simp

@[simp] theorem bellState_zero_zero : bellState (0 : Fin d) 0 = maxEntangledState (Fin d) := by
  have hid : isometricChannel (1 : EndMat (Fin d)) = LinearMap.id := by
    ext X j k; simp [isometricChannel_apply]
  rw [bellState_def, weylUnitary_zero_zero, hid, tensorChannel_id_id]

theorem isPureState_bellState (x z : Fin d) : IsPureState (bellState x z) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  let ψ : Fin d × Fin d → ℂ := fun p ↦ ((Real.sqrt d : ℝ) : ℂ)⁻¹ * weylUnitary x z p.1 p.2
  refine isPureState_iff.mpr ⟨ψ, ?_, ?_⟩
  · have hcol (k : Fin d) : ∑ j : Fin d, ‖weylUnitary x z j k‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (k + x) (fun j _ hj ↦ by simp [weylUnitary_apply, hj]) (by simp)]
      have h1 := weylRoot_pow_conj_mul d (z.val * k.val)
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
      simpa [weylUnitary_apply] using Complex.ofReal_injective h1
    have hterm (j k : Fin d) : ‖ψ (j, k)‖ ^ 2 = (d : ℝ)⁻¹ * ‖weylUnitary x z j k‖ ^ 2 := by
      simp only [ψ, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]
    rw [Fintype.sum_prod_type]; simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]; simp_rw [hcol]; simp [NeZero.ne d]
  · ext p q
    simp only [bellState_apply, Matrix.vecMulVec_apply, Pi.star_apply, ψ, star_mul', star_inv₀,
      Complex.star_def, Complex.conj_ofReal]
    have hsq : (((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le]; push_cast; rfl
    rw [← hsq]; ring

theorem isDensityMatrix_bellState (x z : Fin d) : (bellState x z).IsDensityMatrix :=
  isDensityMatrix_of_isPureState (isPureState_bellState x z)

@[simp] theorem partialTraceLeft_bellState (x z : Fin d) :
    (bellState x z).partialTraceLeft = maxMixedState (Fin d) := by
  rw [bellState_def, partialTraceLeft_tensorChannel_of_isTracePreserving
    (isQuantumChannel_isometricChannel (weylUnitary_conjTranspose_mul_self x z)).isTracePreserving,
    LinearMap.id_apply, partialTraceLeft_maxEntangledState]

theorem bellState_mul_bellState (x₁ z₁ x₂ z₂ : Fin d) :
    bellState x₁ z₁ * bellState x₂ z₂ =
      if (x₁, z₁) = (x₂, z₂) then bellState x₁ z₁ else 0 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext p q; rw [Matrix.mul_apply]
  have hinner : ∑ r : Fin d × Fin d,
      star (weylUnitary x₁ z₁ r.1 r.2) * weylUnitary x₂ z₂ r.1 r.2 =
        if (x₁, z₁) = (x₂, z₂) then (d : ℂ) else 0 := by
    rw [← trace_conjTranspose_weylUnitary_mul, Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  have hrew : ∑ r : Fin d × Fin d, bellState x₁ z₁ p r * bellState x₂ z₂ r q =
      ((d : ℂ)⁻¹ * weylUnitary x₁ z₁ p.1 p.2) *
        ((d : ℂ)⁻¹ * star (weylUnitary x₂ z₂ q.1 q.2)) *
        (∑ r : Fin d × Fin d, star (weylUnitary x₁ z₁ r.1 r.2) * weylUnitary x₂ z₂ r.1 r.2) := by
    simp only [bellState_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, hinner]
  by_cases h : (x₁, z₁) = (x₂, z₂)
  · cases h; simp only [↓reduceIte, bellState_apply]
    calc ((d : ℂ)⁻¹ * weylUnitary x₁ z₁ p.1 p.2) *
          ((d : ℂ)⁻¹ * star (weylUnitary x₁ z₁ q.1 q.2)) * (d : ℂ)
        = ((d : ℂ)⁻¹ * (d : ℂ)) * ((d : ℂ)⁻¹ *
            (weylUnitary x₁ z₁ p.1 p.2 * star (weylUnitary x₁ z₁ q.1 q.2))) := by ring
      _ = (d : ℂ)⁻¹ * (weylUnitary x₁ z₁ p.1 p.2 * star (weylUnitary x₁ z₁ q.1 q.2)) := by
          rw [inv_mul_cancel₀ hd, one_mul]
  · simp [h]

theorem sum_bellState : ∑ x : Fin d, ∑ z : Fin d, bellState x z = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext ⟨j₁, k₁⟩ ⟨j₂, k₂⟩
  have htw := congrArg (fun M : EndMat (Fin d) ↦ M j₁ j₂)
    (sum_weylUnitary_conj (d := d) (Matrix.single k₁ k₂ 1))
  have hentry (x z : Fin d) :
      (weylUnitary x z * Matrix.single k₁ k₂ (1 : ℂ) * (weylUnitary x z)ᴴ) j₁ j₂ =
        weylUnitary x z j₁ k₁ * star (weylUnitary x z j₂ k₂) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k₂ (fun b _ hb ↦ by
      simp [Matrix.mul_apply, hb.symm]) (by simp), Matrix.mul_apply,
      Finset.sum_eq_single k₁ (fun a _ ha ↦ by simp [ha.symm]) (by simp)]; simp
  have htr : (Matrix.single k₁ k₂ (1 : ℂ)).trace = if k₁ = k₂ then 1 else 0 := by
    by_cases hk : k₁ = k₂ <;> simp [hk, Matrix.trace]
  simp only [Matrix.sum_apply, hentry, Matrix.smul_apply, htr, Matrix.one_apply, smul_eq_mul] at htw
  simp only [Matrix.sum_apply, bellState_apply, ← Finset.mul_sum, htw, Matrix.one_apply,
    Prod.ext_iff]
  by_cases hj : j₁ = j₂ <;> by_cases hk : k₁ = k₂ <;> simp [hj, hk, inv_mul_cancel₀ hd]

private lemma sum_tensorChannel_weylUnitary {B : Type*} [Fintype B] [DecidableEq B]
    (X : EndMat (Fin d × B)) :
    ∑ x : Fin d, ∑ z : Fin d,
      tensorChannel (isometricChannel (weylUnitary x z)) LinearMap.id X =
        (d : ℂ) • ((1 : EndMat (Fin d)) ⊗ₖ X.partialTraceLeft) := by
  let L₁ : (Fin d × B) ⟶ₘ (Fin d × B) :=
    ∑ x : Fin d, ∑ z : Fin d, tensorChannel (isometricChannel (weylUnitary x z)) LinearMap.id
  let L₂ : (Fin d × B) ⟶ₘ (Fin d × B) :=
    { toFun Y := (d : ℂ) • ((1 : EndMat (Fin d)) ⊗ₖ Y.partialTraceLeft)
      map_add' _ _ := by ext; simp [Matrix.partialTraceLeft_add, mul_add]
      map_smul' _ _ := by ext; simp [Matrix.partialTraceLeft_smul, mul_left_comm] }
  have hL : L₁ X = L₂ X := linearMap_ext_single (L₁ := L₁) (L₂ := L₂) (fun ⟨i, b₁⟩ ⟨j, b₂⟩ ↦ ?_) X
  · simpa [L₁, L₂, LinearMap.sum_apply] using hL
  have hpt : (Matrix.single (i, b₁) (j, b₂) (1 : ℂ)).partialTraceLeft =
      (Matrix.single i j (1 : ℂ)).trace • Matrix.single b₁ b₂ 1 := by
    ext c₁ c₂; by_cases hij : i = j
    · subst hij; rw [Matrix.partialTraceLeft_apply,
        Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha.symm]) (by simp)]
      simp [Matrix.trace, Matrix.single_apply]
    · have htr : (Matrix.single i j (1 : ℂ)).trace = 0 := by simp [Matrix.trace, hij]
      rw [htr, zero_smul, Matrix.zero_apply, Matrix.partialTraceLeft_apply]
      exact Finset.sum_eq_zero fun a _ ↦ by
        simp only [Matrix.single_apply, Prod.ext_iff]
        exact ite_eq_right_iff.mpr fun ⟨⟨ha₁, _⟩, ⟨ha₂, _⟩⟩ ↦ (hij (ha₁.trans ha₂.symm)).elim
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  have htw := congrArg (fun M : EndMat (Fin d) ↦ M a₁ a₂)
    (sum_weylUnitary_conj (d := d) (Matrix.single i j 1))
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at htw
  simp only [L₁, L₂, LinearMap.sum_apply, tensorChannel_single, isometricChannel_apply,
    LinearMap.id_coe, id_eq, LinearMap.coe_mk, AddHom.coe_mk, hpt, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_mul, htw]; ring

private lemma trace_mul_kronecker_left {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T]
    (M : EndMat (S × T)) (N : EndMat T) :
    (M * ((1 : EndMat S) ⊗ₖ N)).trace = (M.partialTraceLeft * N).trace := by
  rw [Matrix.trace, Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.partialTraceLeft_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul]
  symm; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  symm; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
  rw [Finset.sum_eq_single s₁ (fun s₂ _ hs ↦ by simp [hs]) (by simp)]
  simp

private theorem exists_cusc_map_maxEntangledState_fin {B : Type*} [Fintype B]
    {ρ : EndMat (Fin d × B)} (hρ : ρ.IsDensityMatrix) :
    ∃ 𝒯 : (Fin d × Fin d) ⟶ₘ (Fin d × B), IsCUSC 𝒯 ∧ 𝒯 (maxEntangledState (Fin d)) = ρ := by
  classical
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let σ : Fin d × Fin d → EndMat (Fin d × B) := fun p ↦
    tensorChannel (isometricChannel (weylUnitary p.1 p.2)) LinearMap.id ρ
  have hσ_dens (p : Fin d × Fin d) : (σ p).IsDensityMatrix :=
    ((isQuantumChannel_isometricChannel
      (weylUnitary_conjTranspose_mul_self p.1 p.2)).tensorChannel
        IsQuantumChannel.id).isDensityMatrix hρ
  let 𝒯 : (Fin d × Fin d) ⟶ₘ (Fin d × B) :=
    ∑ p : Fin d × Fin d, traceMulSmulMap (bellState p.1 p.2) (σ p)
  have hρ_pt_dens : ρ.partialTraceLeft.IsDensityMatrix := by
    simpa using (isQuantumChannel_partialTraceLeftMap (Fin d) B).isDensityMatrix hρ
  have hCUSC : IsCUSC 𝒯 := isCUSC_sum_traceMulSmulMap
    (fun p ↦ (isDensityMatrix_bellState p.1 p.2).posSemidef)
    (by rw [Fintype.sum_prod_type]; exact sum_bellState)
    (fun p ↦ (hσ_dens p).posSemidef) hρ_pt_dens
    (fun p ↦ by
      dsimp only [σ]
      simpa using partialTraceLeft_tensorChannel_of_isTracePreserving
        (isQuantumChannel_isometricChannel
          (weylUnitary_conjTranspose_mul_self p.1 p.2)).isTracePreserving LinearMap.id ρ)
    (fun τ hτ ↦ by
      have htr_p (p : Fin d × Fin d) :
          (bellState p.1 p.2 * (maxMixedState (Fin d) ⊗ₖ τ)).trace = (d : ℂ)⁻¹ * (d : ℂ)⁻¹ := by
        have hkr : maxMixedState (Fin d) ⊗ₖ τ = (d : ℂ)⁻¹ • ((1 : EndMat (Fin d)) ⊗ₖ τ) := by
          ext ⟨_, _⟩ ⟨_, _⟩; simp [maxMixedState_apply, Matrix.one_apply]
        rw [hkr, Matrix.mul_smul, Matrix.trace_smul, trace_mul_kronecker_left,
          partialTraceLeft_bellState, maxMixedState_def, Fintype.card_fin, Matrix.smul_mul,
          Matrix.one_mul, Matrix.trace_smul, hτ.trace, smul_eq_mul, smul_eq_mul, mul_one]
      simp_rw [htr_p, ← Finset.smul_sum, Fintype.sum_prod_type]; dsimp only [σ]
      rw [sum_tensorChannel_weylUnitary, smul_smul, mul_assoc, inv_mul_cancel₀ hd, mul_one]
      ext ⟨_, _⟩ ⟨_, _⟩; simp [maxMixedState_apply, Matrix.one_apply])
  have hmap : 𝒯 (maxEntangledState (Fin d)) = ρ := by
    simp only [𝒯, LinearMap.sum_apply, traceMulSmulMap_apply]
    rw [← bellState_zero_zero, Finset.sum_eq_single (0, 0) (fun p _ hp ↦ by
      rw [bellState_mul_bellState]; simp [hp]) (by simp)]
    dsimp only; rw [bellState_mul_bellState]; simp only [↓reduceIte,
      (isDensityMatrix_bellState 0 0).trace, one_smul]; dsimp only [σ]
    have hid : isometricChannel (1 : EndMat (Fin d)) = LinearMap.id := by
      ext X j k; simp [isometricChannel_apply]
    rw [weylUnitary_zero_zero, hid, tensorChannel_id_id]
  exact ⟨𝒯, hCUSC, hmap⟩

end WeylAndBell

private lemma trace_bipartiteTensor_mul {A B A' B' : Type*} [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] (M₁ N₁ : EndMat (A × B)) (M₂ N₂ : EndMat (A' × B')) :
    (bipartiteTensor M₁ M₂ * bipartiteTensor N₁ N₂).trace =
      (M₁ * N₁).trace * (M₂ * N₂).trace := by
  let e := Equiv.prodProdProdComm A A' B B'
  have h1 : (bipartiteTensor M₁ M₂ * bipartiteTensor N₁ N₂).trace =
      ∑ p : (A × B) × (A' × B'), ∑ q : (A × B) × (A' × B'),
        (M₁ p.1 q.1 * M₂ p.2 q.2) * (N₁ q.1 p.1 * N₂ q.2 p.2) := by
    rw [Matrix.trace, ← e.sum_comp]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, ← e.sum_comp]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [bipartiteTensor_apply, e]
  rw [h1, Fintype.sum_prod_type, Matrix.trace, Matrix.trace, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
  rw [Fintype.sum_prod_type, Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.mul_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_mul_mul_comm _ _ _ _

namespace QuantumConditionalEntropy

private lemma exists_cusc_map_maxEntangledState {A B : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [Fintype B] {ρ : EndMat (A × B)} (hρ : ρ.IsDensityMatrix) :
    ∃ 𝒩 : (A × A) ⟶ₘ (A × B), IsCUSC 𝒩 ∧ 𝒩 (maxEntangledState A) = ρ := by
  classical
  let d := Fintype.card A; have _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  let e : A ≃ Fin d := Fintype.equivFin A
  let ρ' : EndMat (Fin d × B) := subProdChannel e (Equiv.refl B) ρ
  obtain ⟨𝒯, h𝒯, h𝒯_eq⟩ := exists_cusc_map_maxEntangledState_fin
    ((isCUSC_subProdChannel e (Equiv.refl B)).isQuantumChannel.isDensityMatrix hρ)
  have hphi : subProdChannel e e (maxEntangledState A) = maxEntangledState (Fin d) := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [subProdChannel, maxEntangledState_apply, d]
  have hout : subProdChannel e.symm (Equiv.refl B) ρ' = ρ := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [subProdChannel, ρ']
  refine ⟨(subProdChannel e.symm (Equiv.refl B)).comp (𝒯.comp (subProdChannel e e)),
    (isCUSC_subProdChannel e.symm (Equiv.refl B)).comp (h𝒯.comp (isCUSC_subProdChannel e e)), ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hphi, h𝒯_eq, hout]

/-- Any normalized conditional entropy evaluates on $\phi^+_{AA}$ to $-\log_2 |A|$. -/
theorem val_maxEntangledState (H : QuantumConditionalEntropy.{u}) (hH : H.IsNormalized)
    (A : Type u) [Fintype A] [DecidableEq A] [Nonempty A] :
    H.val (maxEntangledState A) = -Real.logb 2 (Fintype.card A) := by
  let d := Fintype.card A; have hd_pos : 0 < d := Fintype.card_pos
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  have hge : 0 ≤ H.val (maxEntangledState A) + Real.logb 2 (d : ℝ) := by
    let σ' : EndMat ((A × A) × (A × A)) :=
      bipartiteTensor (maxEntangledState A) (maxMixedState A ⊗ₖ maxMixedState A)
    have hσ'_dens : σ'.IsDensityMatrix := isDensityMatrix_bipartiteTensor
      (isDensityMatrix_maxEntangledState A)
      (isDensityMatrix_kronecker (isDensityMatrix_maxMixedState A)
        (isDensityMatrix_maxMixedState A))
    have hval_σ' : H.val σ' = H.val (maxEntangledState A) + Real.logb 2 (d : ℝ) := by
      rw [H.add_tensor (isDensityMatrix_maxEntangledState A)
        (isDensityMatrix_kronecker (isDensityMatrix_maxMixedState A)
          (isDensityMatrix_maxMixedState A)),
        H.val_kronecker_eq_entropy (isDensityMatrix_maxMixedState A)
          (isDensityMatrix_maxMixedState A), H.entropy_maxMixedState hH A]
    have hQ_psd : ((1 : EndMat (A × A)) - maxEntangledState A).PosSemidef :=
      posSemidef_of_hermitian_idem
        (by simp [(isDensityMatrix_maxEntangledState A).isHermitian.eq])
        (by rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
              maxEntangledState_mul_self]; abel)
    have hM_psd : (bipartiteTensor (1 - maxEntangledState A) (1 : EndMat (A × A))).PosSemidef := by
      rw [bipartiteTensor_eq_submatrix_kronecker]
      exact (hQ_psd.kronecker Matrix.PosSemidef.one).submatrix _
    have hdiff : (Fintype.card (A × A) : ℝ)⁻¹ • (1 : EndMat ((A × A) × (A × A))) - σ' =
        (Fintype.card (A × A) : ℝ)⁻¹ •
          bipartiteTensor (1 - maxEntangledState A) (1 : EndMat (A × A)) := by
      ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
      have h1 : (1 : EndMat ((A × A) × (A × A))) ((a₁, a₂), (b₁, b₂)) ((c₁, c₂), (d₁, d₂)) =
          (1 : EndMat (A × A)) (a₁, b₁) (c₁, d₁) * (1 : EndMat (A × A)) (a₂, b₂) (c₂, d₂) := by
        simp only [Matrix.one_apply, Prod.ext_iff]; split_ifs <;> first | tauto | ring
      have h2 : (maxMixedState A ⊗ₖ maxMixedState A) (a₂, b₂) (c₂, d₂) =
          (Fintype.card (A × A) : ℂ)⁻¹ * (1 : EndMat (A × A)) (a₂, b₂) (c₂, d₂) := by
        rw [← maxMixedState_prod, maxMixedState_def, Matrix.smul_apply, smul_eq_mul]
      simp only [σ', Matrix.sub_apply, Matrix.smul_apply, bipartiteTensor_apply, h1, h2,
        Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]; ring
    have hpt : σ'.partialTraceLeft = maxMixedState (A × A) := by
      dsimp only [σ']
      rw [partialTraceLeft_bipartiteTensor, partialTraceLeft_maxEntangledState,
        Matrix.partialTraceLeft_kronecker, trace_maxMixedState, one_smul, maxMixedState_prod]
    rw [← hval_σ']
    exact H.val_nonneg_of_le_inv_card_and_marginal_maxMixed rfl hσ'_dens
      (hdiff ▸ hM_psd.smul (by positivity)) hpt
  have hle : H.val (maxEntangledState A) + Real.logb 2 (d : ℝ) ≤ 0 := by
    let U1 := PUnit.{u + 1}; let e : A ≃ Fin d := Fintype.equivFin A
    let σ : EndMat ((A × A) × (A × U1)) :=
      bipartiteTensor (maxEntangledState A) (maxMixedState A ⊗ₖ (1 : EndMat U1))
    have hσ_dens : σ.IsDensityMatrix := isDensityMatrix_bipartiteTensor
      (isDensityMatrix_maxEntangledState A)
      (isDensityMatrix_kronecker (isDensityMatrix_maxMixedState A) isDensityMatrix_one_punit)
    have hval_σ : H.val σ = H.val (maxEntangledState A) + Real.logb 2 (d : ℝ) := by
      rw [H.add_tensor (isDensityMatrix_maxEntangledState A)
        (isDensityMatrix_kronecker (isDensityMatrix_maxMixedState A) isDensityMatrix_one_punit),
        ← entropy_def, H.entropy_maxMixedState hH A]
    let P_f : Fin d × Fin d → EndMat ((Fin d × Fin d) × (Fin d × U1)) := fun p ↦
      bipartiteTensor (bellState p.1 p.2) ((1 : EndMat (Fin d)) ⊗ₖ (1 : EndMat U1))
    let Q_f : Fin d × Fin d → EndMat ((Fin d × Fin d) × U1) := fun p ↦
      basisState p ⊗ₖ (1 : EndMat U1)
    let 𝒩_f : ((Fin d × Fin d) × (Fin d × U1)) ⟶ₘ ((Fin d × Fin d) × U1) :=
      ∑ p : Fin d × Fin d, traceMulSmulMap (P_f p) (Q_f p)
    have hid1 : (1 : EndMat (Fin d)) ⊗ₖ (1 : EndMat U1) = 1 := by
      ext ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩; simp [Matrix.one_apply]
    have hP_sum : ∑ p : Fin d × Fin d, P_f p = 1 := by
      ext ⟨⟨a₁, a₂⟩, ⟨b₁, ⟨⟩⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, ⟨⟩⟩⟩
      have hb := congrArg (fun M ↦ M (a₁, b₁) (c₁, d₁)) (sum_bellState (d := d))
      simp only [P_f, Fintype.sum_prod_type, Matrix.sum_apply, bipartiteTensor_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, ← Finset.sum_mul] at hb ⊢
      rw [hb]
      by_cases h1 : a₁ = c₁ <;> by_cases h2 : b₁ = d₁ <;> by_cases h3 : a₂ = c₂ <;>
        simp [h1, h2, h3]
    have hCUSC_f : IsCUSC 𝒩_f := isCUSC_sum_traceMulSmulMap
      (fun p ↦ by
        dsimp only [P_f]; rw [bipartiteTensor_eq_submatrix_kronecker]
        exact ((isDensityMatrix_bellState p.1 p.2).posSemidef.kronecker
          (Matrix.PosSemidef.one.kronecker Matrix.PosSemidef.one)).submatrix _)
      hP_sum (fun p ↦ (isDensityMatrix_basisState p).posSemidef.kronecker
        isDensityMatrix_one_punit.posSemidef) isDensityMatrix_one_punit
      (fun p ↦ by
        dsimp only [Q_f]
        rw [Matrix.partialTraceLeft_kronecker, (isDensityMatrix_basisState p).trace, one_smul])
      (fun τ hτ ↦ by
        have hτ_eq : τ = τ.partialTraceRight ⊗ₖ (1 : EndMat U1) := by
          ext ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩; simp [Matrix.partialTraceRight_apply]; rfl
        have hbt : maxMixedState (Fin d × Fin d) ⊗ₖ τ =
            bipartiteTensor (maxMixedState (Fin d) ⊗ₖ τ.partialTraceRight)
              (maxMixedState (Fin d) ⊗ₖ (1 : EndMat U1)) := by
          conv_lhs => rw [hτ_eq]
          rw [maxMixedState_prod, bipartiteTensor_kronecker]
        have htr_p (p : Fin d × Fin d) :
            (P_f p * (maxMixedState (Fin d × Fin d) ⊗ₖ τ)).trace = (d : ℂ)⁻¹ * (d : ℂ)⁻¹ := by
          dsimp only [P_f]; rw [hbt, trace_bipartiteTensor_mul, hid1, Matrix.one_mul,
            (isDensityMatrix_kronecker (isDensityMatrix_maxMixedState (Fin d))
              isDensityMatrix_one_punit).trace, mul_one]
          have hkr : maxMixedState (Fin d) ⊗ₖ τ.partialTraceRight =
              (d : ℂ)⁻¹ • ((1 : EndMat (Fin d)) ⊗ₖ τ.partialTraceRight) := by
            ext ⟨_, _⟩ ⟨_, _⟩; simp [maxMixedState_apply, Matrix.one_apply]
          rw [hkr, Matrix.mul_smul, Matrix.trace_smul, trace_mul_kronecker_left,
            partialTraceLeft_bellState, maxMixedState_def, Fintype.card_fin, Matrix.smul_mul,
            Matrix.one_mul, Matrix.trace_smul, Matrix.trace_partialTraceRight, hτ.trace,
            smul_eq_mul, smul_eq_mul, mul_one]
        simp_rw [htr_p, ← Finset.smul_sum]
        ext ⟨p₁, ⟨⟩⟩ ⟨p₂, ⟨⟩⟩; by_cases hp : p₁ = p₂
        · subst hp; rw [Matrix.smul_apply, Matrix.sum_apply, Finset.sum_eq_single p₁
            (fun p _ hne ↦ by simp [Q_f, basisState_apply, hne]) (by simp)]
          simp [Q_f, maxMixedState_apply]
        · rw [Matrix.smul_apply, Matrix.sum_apply, Finset.sum_eq_zero fun p _ ↦ by
            simp only [Q_f, Matrix.kroneckerMap_apply, basisState_apply, Matrix.one_apply,
              ↓reduceIte, mul_one]
            exact ite_eq_right_iff.mpr fun ⟨rfl, h⟩ ↦ (hp h).elim, maxMixedState_def]
          simp [hp])
    let a₀ : A := e.symm ⟨0, hd_pos⟩
    let ψ₀ : EndMat ((A × A) × U1) := basisState (a₀, a₀) ⊗ₖ (1 : EndMat U1)
    let 𝒩_A : ((A × A) × (A × U1)) ⟶ₘ ((A × A) × U1) :=
      (subProdChannel (e.prodCongr e).symm (Equiv.refl U1)).comp
        (𝒩_f.comp (subProdChannel (e.prodCongr e) (e.prodCongr (Equiv.refl U1))))
    have hCUSC_A : IsCUSC 𝒩_A :=
      (isCUSC_subProdChannel _ _).comp (hCUSC_f.comp (isCUSC_subProdChannel _ _))
    have hmap_A : 𝒩_A σ = ψ₀ := by
      have hin : subProdChannel (e.prodCongr e) (e.prodCongr (Equiv.refl U1)) σ =
          bipartiteTensor (bellState (0 : Fin d) 0)
            (maxMixedState (Fin d) ⊗ₖ (1 : EndMat U1)) := by
        rw [bellState_zero_zero]; ext ⟨⟨_, _⟩, ⟨_, ⟨⟩⟩⟩ ⟨⟨_, _⟩, ⟨_, ⟨⟩⟩⟩
        simp [subProdChannel, σ, bipartiteTensor_apply, maxEntangledState_apply,
          maxMixedState_apply, d]
      have hmid : 𝒩_f (bipartiteTensor (bellState (0 : Fin d) 0)
          (maxMixedState (Fin d) ⊗ₖ (1 : EndMat U1))) = Q_f (0, 0) := by
        simp only [𝒩_f, LinearMap.sum_apply, traceMulSmulMap_apply]
        have htr_p (p : Fin d × Fin d) :
            (P_f p * bipartiteTensor (bellState (0 : Fin d) 0)
              (maxMixedState (Fin d) ⊗ₖ (1 : EndMat U1))).trace =
              if p = (0, 0) then 1 else 0 := by
          dsimp only [P_f]; rw [trace_bipartiteTensor_mul, hid1, Matrix.one_mul,
            (isDensityMatrix_kronecker (isDensityMatrix_maxMixedState (Fin d))
              isDensityMatrix_one_punit).trace, mul_one, bellState_mul_bellState]
          by_cases hp : p = (0, 0)
          · subst hp; simp only [↓reduceIte, (isDensityMatrix_bellState 0 0).trace]
          · have hp' : (p.1, p.2) ≠ (0, 0) := by simpa using hp
            rw [ite_eq_right_iff.mpr fun hc ↦ (hp' hc).elim, Matrix.trace_zero,
              ite_eq_right_iff.mpr fun hc ↦ (hp hc).elim]
        simp_rw [htr_p]; rw [Finset.sum_eq_single (0, 0) (fun p _ hp ↦ by simp [hp]) (by simp)]
        simp
      have hout : subProdChannel (e.prodCongr e).symm (Equiv.refl U1) (Q_f (0, 0)) = ψ₀ := by
        ext ⟨⟨_, _⟩, ⟨⟩⟩ ⟨⟨_, _⟩, ⟨⟩⟩
        have hz : (⟨0, hd_pos⟩ : Fin d) = 0 := rfl
        simp [subProdChannel, Q_f, ψ₀, a₀, basisState_apply, Prod.ext_iff, hz, Equiv.eq_symm_apply,
          eq_comm]
      dsimp only [𝒩_A]; rw [LinearMap.comp_apply, LinearMap.comp_apply, hin, hmid, hout]
    have hψ₀_val : H.val ψ₀ = 0 := by
      rw [← entropy_def, H.entropy_of_isPureState (isPureState_basisState (a₀, a₀))]
    rw [← hval_σ, ← hψ₀_val]
    exact H.mono hσ_dens
      (isDensityMatrix_kronecker (isDensityMatrix_basisState (a₀, a₀)) isDensityMatrix_one_punit)
      (hmap_A ▸ ConditionallyMajorizedBy.of_isCUSC hCUSC_A σ)
  linarith

private lemma exists_unitary_compression_of_isPureState {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {V₀ : Mat A B} (hV₀ : V₀ᴴ * V₀ = 1) {ψ_mat : EndMat (A × B)}
    (hψ : IsPureState ψ_mat) :
    ∃ (U : Matrix.unitaryGroup A ℂ) (ω : EndMat (B × B)),
      IsPureState ω ∧
        ψ_mat = tensorChannel (isometricChannel ((U : EndMat A) * V₀)) LinearMap.id ω := by
  rcases isPureState_iff.mp hψ with ⟨ψ, hψ_norm, rfl⟩
  let M : Mat A B := Matrix.of fun a b ↦ ψ (a, b)
  obtain ⟨C, hC_gram⟩ :=
    exists_conjTranspose_mul_self_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self M)
  have hVC_gram : (V₀ * C)ᴴ * (V₀ * C) = Mᴴ * M := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V₀ᴴ V₀ C, hV₀,
      Matrix.one_mul, hC_gram]
  obtain ⟨U, hU_eq⟩ := TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul.mp hVC_gram
  let V : Mat A B := (U : EndMat A) * V₀
  have hV_iso : Vᴴ * V = 1 := by
    have hUU : (U : EndMat A)ᴴ * (U : EndMat A) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
    calc Vᴴ * V = V₀ᴴ * (((U : EndMat A)ᴴ * (U : EndMat A)) * V₀) := by
          simp [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.one_mul, hV₀]
  let φ : B × B → ℂ := fun p ↦ C p.1 p.2
  let ω : EndMat (B × B) := Matrix.vecMulVec φ (star φ)
  have hmap : Matrix.vecMulVec ψ (star ψ) =
      tensorChannel (isometricChannel V) LinearMap.id ω := by
    have hM_eq : M = V * C := by rw [hU_eq, Matrix.mul_assoc]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rw [tensorChannel_def]
    simp only [ω, φ, isometricChannel_apply, LinearMap.id_coe, id_eq, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    have hsum_kl (i j : B) : ∑ k : B, ∑ l : B,
        (C i k * star (C j l)) *
          ((V * Matrix.single i j (1 : ℂ) * Vᴴ) a₁ a₂ * Matrix.single k l (1 : ℂ) b₁ b₂) =
        (C i b₁ * star (C j b₂)) * (V a₁ i * star (V a₂ j)) := by
      rw [Finset.sum_eq_single b₁ (fun k _ hk ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hk])
        (by simp), Finset.sum_eq_single b₂ (fun l _ hl ↦ by simp [hl]) (by simp)]
      simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_one]; congr 1
      rw [Matrix.mul_apply, Finset.sum_eq_single j (fun x _ hx ↦ by
        simp [Matrix.mul_apply, hx.symm]) (by simp), Matrix.mul_apply,
        Finset.sum_eq_single i (fun y _ hy ↦ by simp [hy.symm]) (by simp)]; simp
    simp_rw [hsum_kl]
    have ha₁ : ψ (a₁, b₁) = ∑ i : B, V a₁ i * C i b₁ := by
      simpa [M, Matrix.mul_apply] using congrArg (fun N ↦ N a₁ b₁) hM_eq
    have ha₂ : star (ψ (a₂, b₂)) = ∑ j : B, star (V a₂ j) * star (C j b₂) := by
      simpa [M, Matrix.mul_apply, star_sum, star_mul'] using
        congrArg (fun N ↦ star (N a₂ b₂)) hM_eq
    rw [ha₁, ha₂, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hφ_norm : ∑ p : B × B, ‖φ p‖ ^ 2 = 1 := by
    have htr_eq : ω.trace = (Matrix.vecMulVec ψ (star ψ)).trace := by
      rw [hmap, isTracePreserving_iff.mp
        ((isQuantumChannel_isometricChannel hV_iso).isTracePreserving.tensorChannel
          IsTracePreserving.id) ω]
    rw [trace_vecMulVec_star, trace_vecMulVec_star, hψ_norm] at htr_eq
    exact Complex.ofReal_injective htr_eq
  exact ⟨U, ω, isPureState_iff.mpr ⟨φ, hφ_norm, rfl⟩, hmap⟩

/-- Universal conditional entropy lower bound:
$-\log_2 \min(|A|, |B|) \le \mathbf{H}(A|B)_\rho$ for every bipartite state $\rho_{AB}$. -/
theorem neg_logb_min_card_le_val (H : QuantumConditionalEntropy.{u}) (hH : H.IsNormalized)
    {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : EndMat (A × B)} (hρ : ρ.IsDensityMatrix) :
    -Real.logb 2 (min (Fintype.card A) (Fintype.card B) : ℝ) ≤ H.val ρ := by
  obtain ⟨⟨a₀, b₀⟩⟩ : Nonempty (A × B) := nonempty_of_isDensityMatrix hρ
  have _ : Nonempty A := ⟨a₀⟩; have _ : Nonempty B := ⟨b₀⟩
  rcases le_total (Fintype.card A) (Fintype.card B) with hAB | hBA
  · rw [min_eq_left (Nat.cast_le.mpr hAB), ← H.val_maxEntangledState hH A]
    obtain ⟨𝒩, h𝒩, hEq⟩ := exists_cusc_map_maxEntangledState hρ
    exact H.mono (isDensityMatrix_maxEntangledState A) hρ
      (hEq ▸ ConditionallyMajorizedBy.of_isCUSC h𝒩 (maxEntangledState A))
  · rw [min_eq_right (Nat.cast_le.mpr hBA), ← H.val_maxEntangledState hH B]
    let eA := Fintype.equivFin A; let eB := Fintype.equivFin B
    let ι : B ↪ A := ⟨fun b ↦ eA.symm (Fin.castLE hBA (eB b)), fun _ _ h ↦
      eB.injective (Fin.ext (by simpa using congrArg (fun x ↦ (eA x).val) h))⟩
    let V₀ : Mat A B := Matrix.of fun a b ↦ if ι b = a then 1 else 0
    have hV₀ : V₀ᴴ * V₀ = 1 := by
      ext b₁ b₂; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (ι b₁)
        (fun a _ ha ↦ by simp [V₀, ha.symm]) (by simp)]
      by_cases hb : b₁ = b₂ <;> simp [V₀, hb, ι.injective.eq_iff, eq_comm]
    let σ₀ : EndMat (A × B) :=
      tensorChannel (isometricChannel V₀) LinearMap.id (maxEntangledState B)
    have hσ₀_dens : σ₀.IsDensityMatrix :=
      ((isQuantumChannel_isometricChannel hV₀).tensorChannel IsQuantumChannel.id).isDensityMatrix
        (isDensityMatrix_maxEntangledState B)
    rw [← H.map_tensorChannel_isometric_id (isIsometricChannel_iff.mpr ⟨V₀, hV₀, rfl⟩)
      (isDensityMatrix_maxEntangledState B)]
    obtain ⟨p, ψ, hp, hp_sum, hψ_pure, hρ_decomp⟩ := IsDensityMatrix.exists_convex_pureStates hρ
    choose U ω hω_pure hψ_eq using fun k ↦
      exists_unitary_compression_of_isPureState hV₀ (hψ_pure k)
    choose 𝒩 h𝒩_cusc h𝒩_eq using fun k ↦
      exists_cusc_map_maxEntangledState (isDensityMatrix_of_isPureState (hω_pure k))
    let P₀ : EndMat A := V₀ * V₀ᴴ; let Q₀ : EndMat A := 1 - P₀
    have hQ₀_herm : Q₀ᴴ = Q₀ := by simp [Q₀, P₀, Matrix.conjTranspose_mul]
    have hQ₀_idem : Q₀ * Q₀ = Q₀ := by
      have hP₀_idem : P₀ * P₀ = P₀ := by
        dsimp only [P₀]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc V₀ᴴ V₀ V₀ᴴ, hV₀, Matrix.one_mul]
      dsimp only [Q₀]
      rw [mul_sub, sub_mul, sub_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, hP₀_idem,
        sub_self, sub_zero]
    have hQ₀_V₀ : Q₀ * V₀ = 0 := by
      dsimp only [Q₀, P₀]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV₀, Matrix.mul_one, sub_self]
    let ℳ : (A × B) → (A × B) ⟶ₘ (A × B) := fun k ↦
      (tensorChannel (isometricChannel ((U k : EndMat A) * V₀)) LinearMap.id).comp
        ((𝒩 k).comp (tensorChannel (isometricChannel V₀ᴴ) LinearMap.id)) +
      tensorChannel (isometricChannel ((U k : EndMat A) * Q₀)) (marginalChannelB (𝒩 k))
    have hℳ_cusc (k : A × B) : IsCUSC (ℳ k) := by
      have hUk_l : (U k : EndMat A)ᴴ * (U k : EndMat A) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp (U k).property
      have hUk_r : (U k : EndMat A) * (U k : EndMat A)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (U k).property
      have hUV_iso : (((U k : EndMat A) * V₀)ᴴ * ((U k : EndMat A) * V₀)) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U k : EndMat A)ᴴ,
          hUk_l, Matrix.one_mul, hV₀]
      have hUQ_sq : (((U k : EndMat A) * Q₀)ᴴ * ((U k : EndMat A) * Q₀)) = Q₀ := by
        rw [Matrix.conjTranspose_mul, hQ₀_herm, Matrix.mul_assoc,
          ← Matrix.mul_assoc (U k : EndMat A)ᴴ, hUk_l, Matrix.one_mul, hQ₀_idem]
      have hCP_k : IsCPMap (ℳ k) := by
        let L₁ : (A × B) ⟶ₘ (A × B) :=
          (tensorChannel (isometricChannel ((U k : EndMat A) * V₀)) LinearMap.id).comp
            ((𝒩 k).comp (tensorChannel (isometricChannel V₀ᴴ) LinearMap.id))
        let L₂ : (A × B) ⟶ₘ (A × B) :=
          tensorChannel (isometricChannel ((U k : EndMat A) * Q₀)) (marginalChannelB (𝒩 k))
        have h₁ : IsCPMap L₁ := ((isCPMap_isometricChannel ((U k : EndMat A) * V₀)).tensorChannel
          (IsCPMap.id (A := B))).comp ((h𝒩_cusc k).isQuantumChannel.isCPMap.comp
            ((isCPMap_isometricChannel V₀ᴴ).tensorChannel (IsCPMap.id (A := B))))
        have h₂ : IsCPMap L₂ := (isCPMap_isometricChannel ((U k : EndMat A) * Q₀)).tensorChannel
          (isQuantumChannel_marginalChannelB (h𝒩_cusc k).isQuantumChannel).isCPMap
        have hchoi : choiMatrix (ℳ k) = choiMatrix L₁ + choiMatrix L₂ := by
          ext; simp [ℳ, L₁, L₂]
        exact isCPMap_iff.mpr (hchoi ▸ (isCPMap_iff.mp h₁).add (isCPMap_iff.mp h₂))
      have hpt_k (X : EndMat (A × B)) :
          (ℳ k X).partialTraceLeft = marginalChannelB (𝒩 k) X.partialTraceLeft := by
        simpa using linearMap_ext_single (L₁ := (partialTraceLeftMap A B).comp (ℳ k))
          (L₂ := (marginalChannelB (𝒩 k)).comp (partialTraceLeftMap A B))
          (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
            simp only [LinearMap.comp_apply, partialTraceLeftMap_apply, ℳ, LinearMap.add_apply,
              Matrix.partialTraceLeft_add, tensorChannel_single, LinearMap.id_apply,
              partialTraceLeft_tensorChannel_of_isTracePreserving
                (isQuantumChannel_isometricChannel hUV_iso).isTracePreserving,
              isSemiCausal_iff_partialTraceLeft_eq_marginalChannelB.mp (h𝒩_cusc k).isSemiCausal,
              Matrix.partialTraceLeft_kronecker, map_smul]
            have htr₁ : (isometricChannel V₀ᴴ (Matrix.single a₁ a₂ 1)).trace = P₀ a₂ a₁ := by
              calc (isometricChannel V₀ᴴ (Matrix.single a₁ a₂ 1)).trace
                  = (P₀ * Matrix.single a₁ a₂ 1).trace := by
                    dsimp only [P₀]
                    rw [isometricChannel_apply, Matrix.conjTranspose_conjTranspose,
                      Matrix.trace_mul_comm, ← Matrix.mul_assoc]
                _ = P₀ a₂ a₁ := trace_mul_single P₀ a₁ a₂
            have htr₂ :
                (isometricChannel ((U k : EndMat A) * Q₀) (Matrix.single a₁ a₂ 1)).trace =
                  Q₀ a₂ a₁ := by
              calc (isometricChannel ((U k : EndMat A) * Q₀) (Matrix.single a₁ a₂ 1)).trace
                  = (((U k : EndMat A) * Q₀)ᴴ * ((U k : EndMat A) * Q₀) *
                      Matrix.single a₁ a₂ 1).trace := by
                    rw [isometricChannel_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
                _ = Q₀ a₂ a₁ := by rw [hUQ_sq, trace_mul_single]
            have hpt_s : (Matrix.single (a₁, b₁) (a₂, b₂) (1 : ℂ)).partialTraceLeft =
                (P₀ a₂ a₁ + Q₀ a₂ a₁) • Matrix.single b₁ b₂ 1 := by
              rw [show P₀ a₂ a₁ + Q₀ a₂ a₁ = if a₁ = a₂ then 1 else 0 by
                dsimp only [Q₀]; simp [Matrix.one_apply, eq_comm]]
              ext c₁ c₂; by_cases ha : a₁ = a₂
              · subst ha; rw [Matrix.partialTraceLeft_apply,
                  Finset.sum_eq_single a₁ (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
                simp [Matrix.single_apply]
              · simp only [ha, ↓reduceIte, zero_smul, Matrix.zero_apply,
                  Matrix.partialTraceLeft_apply]
                exact Finset.sum_eq_zero fun x _ ↦ by
                  simp only [Matrix.single_apply, Prod.ext_iff]
                  exact ite_eq_right_iff.mpr fun ⟨⟨ha₁, _⟩, ⟨ha₂, _⟩⟩ ↦
                    (ha (ha₁.trans ha₂.symm)).elim
            rw [htr₁, htr₂, hpt_s, map_smul, add_smul]) X
      have hTP_k : IsTracePreserving (ℳ k) := isTracePreserving_iff.mpr fun X ↦ by
        rw [← Matrix.trace_partialTraceLeft, hpt_k X, isTracePreserving_iff.mp
          (isQuantumChannel_marginalChannelB (h𝒩_cusc k).isQuantumChannel).isTracePreserving,
          Matrix.trace_partialTraceLeft]
      have hSC_k : IsSemiCausal (ℳ k) := isSemiCausal_iff.mpr fun Φ hΦ X ↦ by
        rw [hpt_k, hpt_k, partialTraceLeft_tensorChannel_of_isTracePreserving hΦ.isTracePreserving,
          LinearMap.id_apply]
      have hCU_k : IsConditionallyUnital (ℳ k) := isConditionallyUnital_iff.mpr fun τ hτ ↦ by
        refine ⟨marginalChannelB (𝒩 k) τ,
          (isQuantumChannel_marginalChannelB (h𝒩_cusc k).isQuantumChannel).isDensityMatrix hτ, ?_⟩
        have hcB : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hV₀_u : isometricChannel V₀ᴴ (maxMixedState A) =
            ((Fintype.card B : ℂ) * (Fintype.card A : ℂ)⁻¹) • maxMixedState B := by
          rw [isometricChannel_apply, Matrix.conjTranspose_conjTranspose, maxMixedState_def,
            maxMixedState_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV₀, smul_smul,
            mul_right_comm, mul_inv_cancel₀ hcB, one_mul]
        dsimp only [ℳ]; rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          tensorChannel_kronecker, hV₀_u, LinearMap.id_apply,
          show (((Fintype.card B : ℂ) * (Fintype.card A : ℂ)⁻¹) • maxMixedState B) ⊗ₖ τ =
            ((Fintype.card B : ℂ) * (Fintype.card A : ℂ)⁻¹) • (maxMixedState B ⊗ₖ τ) by
            ext ⟨_, _⟩ ⟨_, _⟩; simp [mul_assoc],
          map_smul, map_smul, (h𝒩_cusc k).isConditionallyUnital.apply_maxMixedState_kronecker,
          tensorChannel_kronecker, tensorChannel_kronecker, LinearMap.id_apply]
        have h₁ : ((Fintype.card B : ℂ) * (Fintype.card A : ℂ)⁻¹) •
            (isometricChannel ((U k : EndMat A) * V₀) (maxMixedState B) ⊗ₖ
              marginalChannelB (𝒩 k) τ) =
            ((Fintype.card A : ℂ)⁻¹ • ((U k : EndMat A) * P₀ * (U k : EndMat A)ᴴ)) ⊗ₖ
              marginalChannelB (𝒩 k) τ := by
          have hisoB : isometricChannel ((U k : EndMat A) * V₀) (maxMixedState B) =
              (Fintype.card B : ℂ)⁻¹ • ((U k : EndMat A) * P₀ * (U k : EndMat A)ᴴ) := by
            rw [isometricChannel_apply, maxMixedState_def, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.conjTranspose_mul]
            simp only [P₀, Matrix.mul_assoc]
          rw [hisoB]; ext ⟨_, _⟩ ⟨_, _⟩
          simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
          rw [← mul_assoc, ← mul_assoc, mul_right_comm (Fintype.card B : ℂ),
            mul_inv_cancel₀ hcB, one_mul]
        have h₂ : isometricChannel ((U k : EndMat A) * Q₀) (maxMixedState A) =
            (Fintype.card A : ℂ)⁻¹ • ((U k : EndMat A) * Q₀ * (U k : EndMat A)ᴴ) := by
          rw [isometricChannel_apply, maxMixedState_def, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.conjTranspose_mul, hQ₀_herm]
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q₀ Q₀, hQ₀_idem]
        rw [h₁, h₂]
        have hsum_PQ : (U k : EndMat A) * P₀ * (U k : EndMat A)ᴴ +
            (U k : EndMat A) * Q₀ * (U k : EndMat A)ᴴ = 1 := by
          rw [← Matrix.add_mul, ← Matrix.mul_add, show P₀ + Q₀ = 1 by dsimp only [Q₀]; abel,
            Matrix.mul_one, hUk_r]
        ext ⟨a₁, _⟩ ⟨a₂, _⟩
        have hent := congrArg (fun N ↦ N a₁ a₂) hsum_PQ
        simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
          maxMixedState_def, smul_eq_mul] at hent ⊢
        rw [← add_mul, ← mul_add, hent]
      exact isCUSC_iff.mpr ⟨isQuantumChannel_iff.mpr ⟨hCP_k, hTP_k⟩, hSC_k, hCU_k⟩
    have hℳ_map (k : A × B) : ℳ k σ₀ = ψ k := by
      dsimp only [ℳ, σ₀]
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, tensorChannel_comp,
        tensorChannel_comp, LinearMap.comp_id]
      have hid₁ : (isometricChannel V₀ᴴ).comp (isometricChannel V₀) = LinearMap.id := by
        ext Y b₁ b₂; simp [isometricChannel_apply, Matrix.mul_assoc,
          ← Matrix.mul_assoc V₀ᴴ V₀ Y, hV₀]
      have hzero₂ : (isometricChannel ((U k : EndMat A) * Q₀)).comp (isometricChannel V₀) = 0 := by
        ext Y a₁ a₂
        have h0 : (U k : EndMat A) * Q₀ * V₀ = 0 := by
          rw [Matrix.mul_assoc, hQ₀_V₀, Matrix.mul_zero]
        have h0' : ((U k : EndMat A) * Q₀ * V₀) * Y * (V₀ᴴ * ((U k : EndMat A) * Q₀)ᴴ) = 0 := by
          rw [h0, Matrix.zero_mul, Matrix.zero_mul]
        simpa [isometricChannel_apply, Matrix.mul_assoc] using congrArg (fun N ↦ N a₁ a₂) h0'
      have htensor_zero : tensorChannel (0 : B ⟶ₘ A)
          ((marginalChannelB (𝒩 k)).comp LinearMap.id) (maxEntangledState B) = 0 := by
        ext; simp [tensorChannel_def]
      rw [hid₁, tensorChannel_id_id, h𝒩_eq k, hzero₂, htensor_zero, add_zero, ← hψ_eq k]
    let ℳ_tot : (A × B) ⟶ₘ (A × B) := ∑ k : A × B, (p k : ℂ) • ℳ k
    have htot_map : ℳ_tot σ₀ = ρ := by
      simp only [ℳ_tot, LinearMap.sum_apply, LinearMap.smul_apply, hℳ_map, ← hρ_decomp]
    exact H.mono hσ₀_dens hρ
      (htot_map ▸ ConditionallyMajorizedBy.of_isCUSC (IsCUSC.convex_sum hp hp_sum hℳ_cusc) σ₀)

private lemma exists_unitary_map_basisState_of_isPureState {S : Type u} [Fintype S] [DecidableEq S]
    (s₀ : S) {ω : EndMat S} (hω : IsPureState ω) :
    ∃ U : Matrix.unitaryGroup S ℂ, isometricChannel (U : EndMat S) (basisState s₀) = ω := by
  obtain ⟨V₁, hV₁, hb⟩ := exists_col_isometry_of_isPureState (isPureState_basisState s₀)
  obtain ⟨V₂, hV₂, hω_eq⟩ := exists_col_isometry_of_isPureState hω
  obtain ⟨U, hU⟩ :=
    TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul.mp (hV₁.trans hV₂.symm)
  refine ⟨U, ?_⟩
  rw [hb, hω_eq, isometricChannel_apply, isometricChannel_apply, isometricChannel_apply,
    Matrix.mul_one, Matrix.mul_one, hU, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Every quantum conditional entropy is nonnegative on all separable bipartite states. -/
theorem val_nonneg_of_isSeparableState (H : QuantumConditionalEntropy.{u})
    {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ρ : EndMat (A × B)} (hρ : ρ.IsDensityMatrix) (hsep : IsSeparableState ρ) :
    0 ≤ H.val ρ := by
  obtain ⟨⟨a₀, b₀⟩⟩ : Nonempty (A × B) := nonempty_of_isDensityMatrix hρ
  obtain ⟨n, p, ω, τ, hp, hp_sum, hω, hτ, hEq⟩ := isSeparableState_iff_exists_pure.mp hsep
  choose U hU using fun k ↦ exists_unitary_map_basisState_of_isPureState a₀ (hω k)
  choose W hW using fun k ↦ exists_unitary_map_basisState_of_isPureState b₀ (hτ k)
  let 𝒩 : (A × B) ⟶ₘ (A × B) := ∑ k : Fin n, (p k : ℂ) •
    tensorChannel (isometricChannel (U k : EndMat A)) (isometricChannel (W k : EndMat B))
  have hCUSC : IsCUSC 𝒩 := IsCUSC.convex_sum hp hp_sum fun k ↦
    isCUSC_unitary_tensorChannel (isUnitaryChannel_iff.mpr ⟨U k, (U k).property, rfl⟩)
      (IsUnitaryChannel.isQuantumChannel (isUnitaryChannel_iff.mpr ⟨W k, (W k).property, rfl⟩))
  have hmap : 𝒩 (basisState a₀ ⊗ₖ basisState b₀) = ρ := by
    simp only [𝒩, LinearMap.sum_apply, LinearMap.smul_apply, tensorChannel_kronecker, hU, hW,
      ← hEq]
  rw [← H.val_kronecker_of_isPureState (isPureState_basisState a₀) (isPureState_basisState b₀)]
  exact H.mono (isDensityMatrix_kronecker (isDensityMatrix_basisState a₀)
    (isDensityMatrix_basisState b₀)) hρ (hmap ▸ ConditionallyMajorizedBy.of_isCUSC hCUSC _)

end QuantumConditionalEntropy
end Papers.arxiv_2110_15330

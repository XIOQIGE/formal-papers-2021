module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Brandsen, Isabelle J. Geng, Mark M.
   Wilde, Gilad Gour, "Quantum conditional entropy from information-theoretic principles",
   arXiv:2110.15330 (v1), https://arxiv.org/abs/2110.15330. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_15330.SemiCausal
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Axiomatic Quantum Relative Entropy and Conditional Entropy Construction

First part of Section IV (`main2.tex` lines 503–560) of Sarah
Brandsen, Isabelle J. Geng, Mark M. Wilde, and Gilad Gour, *"Quantum conditional entropy from
information-theoretic principles"*, `arXiv:2110.15330v1`, formalized under standard Lean axioms.

- Support dominance (`DominatesSupport`) and automatic bipartite support inclusion
  `dominatesSupport_maxMixedState_kronecker_partialTraceLeft`.
- Axiomatic `QuantumRelativeEntropy`, isometric invariance (`map_isometricChannel`), and Theorem 2:
  construction of a normalized `QuantumConditionalEntropy`
  (`QuantumRelativeEntropy.toConditionalEntropy`,
  `QuantumRelativeEntropy.toConditionalEntropy_isNormalized`). -/

public section
noncomputable section
open scoped ComplexOrder Filter Kronecker Matrix MatrixOrder Topology
universe u

namespace Papers.arxiv_2110_15330
local notation "EndMat " A:max => Matrix A A ℂ
local infixr:26 " ⟶ₘ " => fun A B => Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ
local notation "Mat " A:max B:max => Matrix A B ℂ

/-! ### Support Dominance and Bipartite Marginal Support Inclusion -/

section SupportDominance
variable {S S' S₁ S₂ : Type*} [Fintype S]

/-- Support dominance $\mathrm{supp}(\rho) \subseteq \mathrm{supp}(\sigma)$, expressed via kernel
inclusion $\ker(\sigma) \subseteq \ker(\rho)$. -/
def DominatesSupport (σ ρ : EndMat S) : Prop :=
  ∀ v : S → ℂ, σ.mulVec v = 0 → ρ.mulVec v = 0

theorem dominatesSupport_def (σ ρ : EndMat S) :
    DominatesSupport σ ρ = (∀ v : S → ℂ, σ.mulVec v = 0 → ρ.mulVec v = 0) := by rfl

@[simp, grind =] theorem dominatesSupport_iff {σ ρ : EndMat S} :
    DominatesSupport σ ρ ↔ ∀ v : S → ℂ, σ.mulVec v = 0 → ρ.mulVec v = 0 := by rfl

theorem dominatesSupport_iff_ker_mulVecLin_le {σ ρ : EndMat S} :
    DominatesSupport σ ρ ↔ LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by rfl

theorem DominatesSupport.refl (σ : EndMat S) : DominatesSupport σ σ := by
  exact fun _ h ↦ h

theorem DominatesSupport.trans {σ τ ρ : EndMat S} (h₁ : DominatesSupport σ τ)
    (h₂ : DominatesSupport τ ρ) : DominatesSupport σ ρ := by
  exact fun v hv ↦ h₂ v (h₁ v hv)

theorem DominatesSupport.of_posDef {σ : EndMat S} (hσ : σ.PosDef) (ρ : EndMat S) :
    DominatesSupport σ ρ := by
  exact fun v hv ↦ by
    rw [hσ.mulVec_injective (hv.trans (Matrix.mulVec_zero σ).symm), Matrix.mulVec_zero]

theorem DominatesSupport.smul_left {σ ρ : EndMat S} {c : ℂ} (hc : c ≠ 0)
    (h : DominatesSupport σ ρ) : DominatesSupport (c • σ) ρ := by
  exact fun v hv ↦ h v ((smul_eq_zero.mp (by rwa [Matrix.smul_mulVec] at hv)).resolve_left hc)

theorem DominatesSupport.kronecker [Fintype S₁] [Fintype S₂] {σ₁ ρ₁ : EndMat S₁}
    {σ₂ ρ₂ : EndMat S₂} (h₁ : DominatesSupport σ₁ ρ₁) (h₂ : DominatesSupport σ₂ ρ₂) :
    DominatesSupport (σ₁ ⊗ₖ σ₂) (ρ₁ ⊗ₖ ρ₂) := by
  classical
  have hleft {A₁ B₁ : EndMat S₁} (hAB : DominatesSupport A₁ B₁) (w : S₁ × S₂ → ℂ)
      (hw : (A₁ ⊗ₖ (1 : EndMat S₂)).mulVec w = 0) : (B₁ ⊗ₖ (1 : EndMat S₂)).mulVec w = 0 := by
    have slice (M : EndMat S₁) (i : S₁) (j : S₂) :
        (M ⊗ₖ (1 : EndMat S₂)).mulVec w (i, j) = M.mulVec (fun i' ↦ w (i', j)) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      simp
    ext ⟨i, j⟩
    have hj : A₁.mulVec (fun i' ↦ w (i', j)) = 0 := by
      ext i'; rw [← slice A₁ i' j, hw]; rfl
    rw [slice B₁ i j, hAB _ hj]; rfl
  have hright {A₂ B₂ : EndMat S₂} (hAB : DominatesSupport A₂ B₂) (w : S₁ × S₂ → ℂ)
      (hw : ((1 : EndMat S₁) ⊗ₖ A₂).mulVec w = 0) : ((1 : EndMat S₁) ⊗ₖ B₂).mulVec w = 0 := by
    have slice (M : EndMat S₂) (i : S₁) (j : S₂) :
        ((1 : EndMat S₁) ⊗ₖ M).mulVec w (i, j) = M.mulVec (fun j' ↦ w (i, j')) j := by
      simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type, ite_mul]
    ext ⟨i, j⟩
    have hi : A₂.mulVec (fun j' ↦ w (i, j')) = 0 := by
      ext j'; rw [← slice A₂ i j', hw]; rfl
    rw [slice B₂ i j, hAB _ hi]; rfl
  intro v hv
  have hmul₁ : σ₁ ⊗ₖ σ₂ = (σ₁ ⊗ₖ (1 : EndMat S₂)) * ((1 : EndMat S₁) ⊗ₖ σ₂) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hmul₂ : (ρ₁ ⊗ₖ (1 : EndMat S₂)) * ((1 : EndMat S₁) ⊗ₖ σ₂) =
      ((1 : EndMat S₁) ⊗ₖ σ₂) * (ρ₁ ⊗ₖ (1 : EndMat S₂)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  have hmul₃ : ((1 : EndMat S₁) ⊗ₖ ρ₂) * (ρ₁ ⊗ₖ (1 : EndMat S₂)) = ρ₁ ⊗ₖ ρ₂ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hmul₁, ← Matrix.mulVec_mulVec] at hv
  have step₁ := hleft h₁ _ hv
  rw [Matrix.mulVec_mulVec, hmul₂, ← Matrix.mulVec_mulVec] at step₁
  have step₂ := hright h₂ _ step₁
  rwa [Matrix.mulVec_mulVec, hmul₃] at step₂

theorem DominatesSupport.map_cpMap [DecidableEq S] [Fintype S'] {Φ : S ⟶ₘ S'} (hΦ : IsCPMap Φ)
    {σ ρ : EndMat S} (hσ : σ.PosSemidef) (hdom : DominatesSupport σ ρ) :
    DominatesSupport (Φ σ) (Φ ρ) := by
  obtain ⟨K, hK⟩ := (isCPMap_iff_exists_kraus Φ).mp hΦ
  intro v hv
  have hdot : star v ⬝ᵥ ((Φ σ).mulVec v) = 0 := by rw [hv, dotProduct_zero]
  rw [hK σ] at hdot
  have hsum_re : ∑ r : S × S',
      RCLike.re (star ((K r)ᴴ.mulVec v) ⬝ᵥ (σ.mulVec ((K r)ᴴ.mulVec v))) = 0 := by
    have hterm (r : S × S') :
        star v ⬝ᵥ ((K r * σ * (K r)ᴴ).mulVec v) =
          star ((K r)ᴴ.mulVec v) ⬝ᵥ (σ.mulVec ((K r)ᴴ.mulVec v)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    have hsum : ∑ r : S × S', star ((K r)ᴴ.mulVec v) ⬝ᵥ (σ.mulVec ((K r)ᴴ.mulVec v)) = 0 := by
      rw [← hdot, Matrix.sum_mulVec, dotProduct_sum]
      exact Finset.sum_congr rfl fun r _ ↦ (hterm r).symm
    simpa only [map_sum, RCLike.zero_re] using congrArg RCLike.re hsum
  have hnn (r : S × S') :
      0 ≤ RCLike.re (star ((K r)ᴴ.mulVec v) ⬝ᵥ (σ.mulVec ((K r)ᴴ.mulVec v))) := by
    have h := hσ.dotProduct_mulVec_nonneg ((K r)ᴴ.mulVec v)
    exact (Complex.le_def.mp h).1
  rw [hK ρ, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hr0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hnn r).mp hsum_re r (Finset.mem_univ r)
  have hc0 : star ((K r)ᴴ.mulVec v) ⬝ᵥ (σ.mulVec ((K r)ᴴ.mulVec v)) = 0 := by
    have h := hσ.dotProduct_mulVec_nonneg ((K r)ᴴ.mulVec v)
    exact Complex.ext hr0 (Complex.le_def.mp h).2.symm
  have hmul0 : σ.mulVec ((K r)ᴴ.mulVec v) = 0 := hσ.dotProduct_mulVec_zero_iff.mp hc0
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdom _ hmul0,
    Matrix.mulVec_zero]

theorem dominatesSupport_one_kronecker_partialTraceLeft {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] {ρ : EndMat (A × B)} (hρ : ρ.PosSemidef) :
    DominatesSupport ((1 : EndMat A) ⊗ₖ ρ.partialTraceLeft) ρ := by
  obtain ⟨m, ψ, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ
  intro x hx
  have hdot : star x ⬝ᵥ (((1 : EndMat A) ⊗ₖ
      (∑ k : Fin m, Matrix.vecMulVec (ψ k) (star (ψ k))).partialTraceLeft).mulVec x) = 0 := by
    rw [hx, dotProduct_zero]
  have hterm_re : ∑ k : Fin m, ∑ a : A, ∑ c : A,
      ‖∑ b : B, star (ψ k (c, b)) * x (a, b)‖ ^ 2 = 0 := by
    have hexpand : star x ⬝ᵥ (((1 : EndMat A) ⊗ₖ
        (∑ k : Fin m, Matrix.vecMulVec (ψ k) (star (ψ k))).partialTraceLeft).mulVec x) =
          ∑ k : Fin m, ∑ a : A, ∑ c : A,
            ((‖∑ b : B, star (ψ k (c, b)) * x (a, b)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.partialTraceLeft_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
      have hrow (a₁ : A) (b₁ : B) : ∑ a₂ : A, ∑ b₂ : B,
          (if a₁ = a₂ then (∑ c : A, ∑ k : Fin m, ψ k (c, b₁) * star (ψ k (c, b₂))) *
            x (a₂, b₂) else 0) =
          ∑ k : Fin m, ∑ c : A, ψ k (c, b₁) * (∑ b₂ : B, star (ψ k (c, b₂)) * x (a₁, b₂)) := by
        rw [Finset.sum_eq_single a₁ (fun _ _ hne ↦ by simp [hne.symm]) (by simp)]
        simp only [↓reduceIte, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ (α := B))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      simp_rw [hrow]
      have hswap (a : A) : ∑ b₁ : B, star (x (a, b₁)) *
            ∑ k : Fin m, ∑ c : A, ψ k (c, b₁) * ∑ b₂ : B, star (ψ k (c, b₂)) * x (a, b₂) =
          ∑ k : Fin m, ∑ c : A, ∑ b₁ : B,
            star (x (a, b₁)) * (ψ k (c, b₁) * ∑ b₂ : B, star (ψ k (c, b₂)) * x (a, b₂)) := by
        have hdist (b₁ : B) : star (x (a, b₁)) *
              ∑ k : Fin m, ∑ c : A, ψ k (c, b₁) * ∑ b₂ : B, star (ψ k (c, b₂)) * x (a, b₂) =
            ∑ k : Fin m, ∑ c : A,
              star (x (a, b₁)) * (ψ k (c, b₁) * ∑ b₂ : B, star (ψ k (c, b₂)) * x (a, b₂)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
        simp_rw [hdist]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      have hnorm : (∑ b₁ : B, star (x (a, b₁)) *
          (ψ k (c, b₁) * ∑ b₂ : B, star (ψ k (c, b₂)) * x (a, b₂))) =
            star (∑ b₁ : B, star (ψ k (c, b₁)) * x (a, b₁)) *
              (∑ b₂ : B, star (ψ k (c, b₂)) * x (a, b₂)) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [star_mul', star_star]
        ring
      rw [hnorm, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hexpand] at hdot
    exact_mod_cast hdot
  rw [Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hterm_re k (Finset.mem_univ k)
  have hdiag (a : A) : ∑ b : B, star (ψ k (a, b)) * x (a, b) = 0 := by
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _).mp hk0 a (Finset.mem_univ a)
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp ha0 a
      (Finset.mem_univ a)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hfull : ∑ p : A × B, star (ψ k p) * x p = 0 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun a _ ↦ hdiag a
  ext p
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, mul_assoc,
    ← Finset.mul_sum, hfull, mul_zero, Pi.zero_apply]

theorem dominatesSupport_maxMixedState_kronecker_partialTraceLeft {A B : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] {ρ : EndMat (A × B)} (hρ : ρ.IsDensityMatrix) :
    DominatesSupport (maxMixedState A ⊗ₖ ρ.partialTraceLeft) ρ := by
  have hne : Nonempty (A × B) := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    have htr := hρ.trace; simp [Matrix.trace] at htr
  obtain ⟨⟨a₀, _⟩⟩ := hne
  have _ : Nonempty A := ⟨a₀⟩
  have hcard : (Fintype.card A : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hsmul : maxMixedState A ⊗ₖ ρ.partialTraceLeft =
      (Fintype.card A : ℂ)⁻¹ • ((1 : EndMat A) ⊗ₖ ρ.partialTraceLeft) := by
    rw [maxMixedState_def, Matrix.smul_kronecker]
  rw [hsmul]
  exact (dominatesSupport_one_kronecker_partialTraceLeft hρ.posSemidef).smul_left hcard

end SupportDominance

/-! ### Pinch-and-Reset Left Inverse of an Isometric Channel -/

private def pinchResetChannel {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (V : Mat T S) (s₀ : S) : T ⟶ₘ S where
  toFun Y := Vᴴ * Y * V + ((1 - V * Vᴴ) * Y).trace • basisState s₀
  map_add' _ _ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, add_smul, add_add_add_comm]
  map_smul' _ _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply, smul_add,
      smul_eq_mul, mul_smul]

private lemma isQuantumChannel_pinchResetChannel {S T : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] {V : Mat T S} (hV : Vᴴ * V = 1) (s₀ : S) :
    IsQuantumChannel (pinchResetChannel V s₀) := by
  let Q : EndMat T := 1 - V * Vᴴ
  have hQ_herm : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_mul]
  have hQ_idem : Q * Q = Q := by
    have hPP : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
      rw [Matrix.mul_assoc V, ← Matrix.mul_assoc Vᴴ V Vᴴ, hV, Matrix.one_mul]
    simp only [Q, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hPP, sub_self, sub_zero]
  let K : Option T → Mat S T := fun
    | none => Vᴴ
    | some t => Matrix.of fun s t' ↦ if s = s₀ then Q t t' else 0
  have hkraus (Y : EndMat T) : pinchResetChannel V s₀ Y = ∑ k : Option T, K k * Y * (K k)ᴴ := by
    rw [Fintype.sum_option]
    simp only [pinchResetChannel, LinearMap.coe_mk, AddHom.coe_mk, K,
      Matrix.conjTranspose_conjTranspose]
    congr 1
    have hQtr : (Q * Y).trace = (Q * Y * Qᴴ).trace := by
      rw [hQ_herm, Matrix.trace_mul_comm (Q * Y) Q, ← Matrix.mul_assoc, hQ_idem]
    rw [hQtr]
    ext s₁ s₂
    simp only [Matrix.smul_apply, basisState_apply, Matrix.sum_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases hs : s₀ = s₁ ∧ s₀ = s₂
    · rcases hs with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [Matrix.mul_apply]
    · simp only [hs, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases h1 : s₁ = s₀ <;> by_cases h2 : s₂ = s₀
      · exact False.elim (hs ⟨h1.symm, h2.symm⟩)
      · simp [Matrix.mul_apply, h1, h2]
      · simp [Matrix.mul_apply, h1]
      · simp [Matrix.mul_apply, h1]
  refine isQuantumChannel_iff.mpr ⟨isCPMap_of_kraus K hkraus, isTracePreserving_iff.mpr fun Y ↦ ?_⟩
  simp only [pinchResetChannel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_add,
    Matrix.trace_smul, (isDensityMatrix_basisState s₀).trace, smul_eq_mul, mul_one]
  rw [Matrix.trace_mul_comm (Vᴴ * Y) V, ← Matrix.mul_assoc, sub_mul, Matrix.one_mul,
    Matrix.trace_sub, add_sub_cancel]

private lemma pinchResetChannel_isometricChannel {S T : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] {V : Mat T S} (hV : Vᴴ * V = 1) (s₀ : S) (X : EndMat S) :
    pinchResetChannel V s₀ (isometricChannel V X) = X := by
  have h1 : Vᴴ * (V * X * Vᴴ) * V = X := by
    calc Vᴴ * (V * X * Vᴴ) * V = (Vᴴ * V) * X * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  have h2 : (1 - V * Vᴴ) * (V * X * Vᴴ) = 0 := by
    have hv : V * Vᴴ * (V * X * Vᴴ) = V * X * Vᴴ := by
      calc V * Vᴴ * (V * X * Vᴴ) = V * (Vᴴ * V) * X * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * X * Vᴴ := by rw [hV, Matrix.mul_one]
    rw [sub_mul, Matrix.one_mul, hv, sub_self]
  simp [pinchResetChannel, isometricChannel_apply, h1, h2]

/-! ### Axiomatic Quantum Relative Entropy and Conditional Entropy Construction -/

/-- An axiomatic quantum relative entropy $\mathbf{D}(\rho \| \sigma)$ on finite-dimensional
quantum systems at universe `u`, normalized in base `2`. -/
structure QuantumRelativeEntropy where
  /-- Relative entropy value $\mathbf{D}(\rho \| \sigma)$ on `EndMat S`. -/
  val : ∀ {S : Type u} [Fintype S] [DecidableEq S], EndMat S → EndMat S → ℝ
  /-- Data processing inequality under completely positive trace-preserving maps. -/
  dpi : ∀ {S S' : Type u} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
    {𝒩 : S ⟶ₘ S'} {ρ σ : EndMat S},
    IsQuantumChannel 𝒩 → ρ.IsDensityMatrix → σ.PosSemidef → DominatesSupport σ ρ →
      val (𝒩 ρ) (𝒩 σ) ≤ val ρ σ
  /-- Additivity under Kronecker tensor products. -/
  add_kronecker : ∀ {S₁ S₂ : Type u} [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
    {ρ₁ σ₁ : EndMat S₁} {ρ₂ σ₂ : EndMat S₂},
    ρ₁.IsDensityMatrix → ρ₂.IsDensityMatrix → σ₁.PosSemidef → σ₂.PosSemidef →
      DominatesSupport σ₁ ρ₁ → DominatesSupport σ₂ ρ₂ →
      val (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) = val ρ₁ σ₁ + val ρ₂ σ₂
  /-- Scaling in the second argument by a positive scalar $t > 0$. -/
  smul_right : ∀ {S : Type u} [Fintype S] [DecidableEq S] {ρ σ : EndMat S} {t : ℝ},
    0 < t → ρ.IsDensityMatrix → σ.PosSemidef → DominatesSupport σ ρ →
      val ρ ((t : ℂ) • σ) = val ρ σ - Real.logb 2 t
  /-- Support-projection invariance when an orthogonal projection supporting $\rho$ commutes with
  $\sigma$. -/
  block_orthog : ∀ {S : Type u} [Fintype S] [DecidableEq S] {ρ σ P : EndMat S},
    ρ.IsDensityMatrix → σ.PosSemidef → DominatesSupport σ ρ →
      P.IsHermitian → P * P = P → P * ρ * P = ρ → P * σ = σ * P →
      val ρ σ = val ρ (P * σ * P)

namespace QuantumRelativeEntropy

private lemma isQuantumChannel_kroneckerLeft {S : Type*} [Fintype S] [DecidableEq S]
    {ρ : EndMat S} (hρ : ρ.IsDensityMatrix) :
    IsQuantumChannel ({ toFun := fun X : EndMat S ↦ X ⊗ₖ ρ
                        map_add' := fun _ _ ↦ by ext; simp [add_mul]
                        map_smul' := fun _ _ ↦ by ext; simp [mul_assoc] } : S ⟶ₘ (S × S)) := by
  let Φ : S ⟶ₘ (S × S) :=
    { toFun X := X ⊗ₖ ρ, map_add' _ _ := by ext; simp [add_mul],
      map_smul' _ _ := by ext; simp [mul_assoc] }
  let f : S × (S × S) → (S × S) × S := fun x ↦ ((x.1, x.2.1), x.2.2)
  have hchoi : choiMatrix Φ = (choiMatrix (LinearMap.id : S ⟶ₘ S) ⊗ₖ ρ).submatrix f f := by
    ext ⟨_, _, _⟩ ⟨_, _, _⟩; simp [Φ, choiMatrix_apply, f]
  refine isQuantumChannel_iff.mpr ⟨isCPMap_iff.mpr
    (hchoi ▸ ((isCPMap_iff.mp IsCPMap.id).kronecker hρ.posSemidef).submatrix f),
    isTracePreserving_iff.mpr fun X ↦ ?_⟩
  change (X ⊗ₖ ρ).trace = X.trace
  rw [Matrix.trace_kronecker, hρ.trace, mul_one]

theorem self_eq_zero (D : QuantumRelativeEntropy.{u}) {S : Type u} [Fintype S] [DecidableEq S]
    {ρ : EndMat S} (hρ : ρ.IsDensityMatrix) : D.val ρ ρ = 0 := by
  have hadd := D.add_kronecker hρ hρ hρ.posSemidef hρ.posSemidef (.refl ρ) (.refl ρ)
  have hρρ := isDensityMatrix_kronecker hρ hρ
  have hrep : replacementChannel (S × S) ρ (ρ ⊗ₖ ρ) = ρ := by
    rw [replacementChannel_apply, hρρ.trace, one_smul]
  have hle₁ : D.val ρ ρ ≤ D.val (ρ ⊗ₖ ρ) (ρ ⊗ₖ ρ) := by
    have h := D.dpi (isQuantumChannel_replacementChannel (A := S × S) hρ) hρρ hρρ.posSemidef
      (.refl _)
    rwa [hrep] at h
  have hle₂ : D.val (ρ ⊗ₖ ρ) (ρ ⊗ₖ ρ) ≤ D.val ρ ρ :=
    D.dpi (isQuantumChannel_kroneckerLeft hρ) hρ hρ.posSemidef (.refl ρ)
  linarith

theorem nonneg_of_isDensityMatrix (D : QuantumRelativeEntropy.{u}) {S : Type u} [Fintype S]
    [DecidableEq S] {ρ σ : EndMat S} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hdom : DominatesSupport σ ρ) : 0 ≤ D.val ρ σ := by
  have h := D.dpi (isQuantumChannel_replacementChannel (A := S) hρ) hρ hσ.posSemidef hdom
  rwa [replacementChannel_apply, hρ.trace, one_smul, replacementChannel_apply, hσ.trace, one_smul,
    D.self_eq_zero hρ] at h

theorem map_isometricChannel (D : QuantumRelativeEntropy.{u}) {S T : Type u} [Fintype S]
    [DecidableEq S] [Fintype T] [DecidableEq T] {V : Mat T S} (hV : Vᴴ * V = 1) {ρ σ : EndMat S}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.PosSemidef) (hdom : DominatesSupport σ ρ) :
    D.val (isometricChannel V ρ) (isometricChannel V σ) = D.val ρ σ := by
  have hne : Nonempty S := by
    by_contra hs; rw [not_nonempty_iff] at hs
    have htr := hρ.trace; simp [Matrix.trace] at htr
  obtain ⟨s₀⟩ := hne
  have hiso := isQuantumChannel_isometricChannel hV
  have hle₁ := D.dpi hiso hρ hσ hdom
  have hle₂ := D.dpi (isQuantumChannel_pinchResetChannel hV s₀) (hiso.isDensityMatrix hρ)
    (hiso.posSemidef hσ) (hdom.map_cpMap hiso.isCPMap hσ)
  rw [pinchResetChannel_isometricChannel hV s₀ ρ,
    pinchResetChannel_isometricChannel hV s₀ σ] at hle₂
  exact le_antisymm hle₁ hle₂

/-- Conditional entropy generated from a quantum relative entropy via
$\mathbf{H}^{\downarrow}(A|B)_\rho = \log_2 |A| - \mathbf{D}(\rho_{AB} \| \mathbf{u}_A \otimes
\rho_B)$. -/
def condEntropyVal (D : QuantumRelativeEntropy.{u}) {A B : Type u} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (ρ : EndMat (A × B)) : ℝ :=
  Real.logb 2 (Fintype.card A) - D.val ρ (maxMixedState A ⊗ₖ ρ.partialTraceLeft)

theorem condEntropyVal_def (D : QuantumRelativeEntropy.{u}) {A B : Type u} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] (ρ : EndMat (A × B)) :
    D.condEntropyVal ρ =
      Real.logb 2 (Fintype.card A) - D.val ρ (maxMixedState A ⊗ₖ ρ.partialTraceLeft) := by rfl

@[simp, grind =] theorem condEntropyVal_apply (D : QuantumRelativeEntropy.{u}) {A B : Type u}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (ρ : EndMat (A × B)) :
    D.condEntropyVal ρ =
      Real.logb 2 (Fintype.card A) - D.val ρ (maxMixedState A ⊗ₖ ρ.partialTraceLeft) := by rfl

private lemma nonempty_prod_of_isDensityMatrix {A B : Type*} [Fintype A] [Fintype B]
    {ρ : EndMat (A × B)} (hρ : ρ.IsDensityMatrix) : Nonempty A ∧ Nonempty B := by
  have hne : Nonempty (A × B) := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    have htr := hρ.trace; simp [Matrix.trace] at htr
  obtain ⟨⟨a, b⟩⟩ := hne
  exact ⟨⟨a⟩, ⟨b⟩⟩

private lemma tensorChannel_isometricChannel_id_eq {A B A' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (V : Mat A' A) (X : EndMat (A × B)) :
    tensorChannel (isometricChannel V) LinearMap.id X =
      isometricChannel (V ⊗ₖ (1 : EndMat B)) X := by
  let L₁ : (A × B) ⟶ₘ (A' × B) := tensorChannel (isometricChannel V) LinearMap.id
  let L₂ : (A × B) ⟶ₘ (A' × B) := isometricChannel (V ⊗ₖ (1 : EndMat B))
  have hbasis (p q : A × B) : L₁ (Matrix.single p q 1) = L₂ (Matrix.single p q 1) := by
    have hsingle : Matrix.single p q (1 : ℂ) =
        Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ) := by
      ext ⟨i, k⟩ ⟨j, l⟩; simp only [Matrix.single_apply, Matrix.kroneckerMap_apply, Prod.ext_iff]
      by_cases h1 : p.1 = i <;> by_cases h2 : p.2 = k <;>
        by_cases h3 : q.2 = l <;> by_cases h4 : q.1 = j <;> simp [h1, h2, h3, h4]
    dsimp only [L₁, L₂]
    rw [tensorChannel_single, LinearMap.id_apply, hsingle, isometricChannel_apply,
      isometricChannel_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [matrix_eq_sum_single X]
  change L₁ _ = L₂ _
  simp only [map_sum, LinearMap.map_smul, hbasis]

theorem condEntropyVal_le_of_isCUSC (D : QuantumRelativeEntropy.{u}) {A B B' : Type u}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    {𝒩 : (A × B) ⟶ₘ (A × B')} (h𝒩 : IsCUSC 𝒩) {ρ : EndMat (A × B)} (hρ : ρ.IsDensityMatrix) :
    D.condEntropyVal ρ ≤ D.condEntropyVal (𝒩 ρ) := by
  obtain ⟨hA, _⟩ := nonempty_prod_of_isDensityMatrix hρ
  have hmap := h𝒩.map_maxMixedState_kronecker_partialTraceLeft ρ
  have hσ_psd : (maxMixedState A ⊗ₖ ρ.partialTraceLeft).PosSemidef :=
    (posSemidef_maxMixedState A).kronecker hρ.posSemidef.partialTraceLeft
  have hdom := dominatesSupport_maxMixedState_kronecker_partialTraceLeft hρ
  have hdpi := D.dpi h𝒩.isQuantumChannel hρ hσ_psd hdom
  rw [hmap] at hdpi
  simp only [condEntropyVal_apply]
  linarith

theorem condEntropyVal_tensorChannel_isometric_id (D : QuantumRelativeEntropy.{u})
    {A B A' : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A']
    [DecidableEq A'] {𝒱 : A ⟶ₘ A'} (h𝒱 : IsIsometricChannel 𝒱) {ρ : EndMat (A × B)}
    (hρ : ρ.IsDensityMatrix) :
    D.condEntropyVal (tensorChannel 𝒱 LinearMap.id ρ) = D.condEntropyVal ρ := by
  obtain ⟨hA, _⟩ := nonempty_prod_of_isDensityMatrix hρ
  have hcard_le : Fintype.card A ≤ Fintype.card A' := h𝒱.card_le
  have hcardA_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hcardA'_pos : (0 : ℝ) < Fintype.card A' :=
    lt_of_lt_of_le hcardA_pos (Nat.cast_le.mpr hcard_le)
  rcases isIsometricChannel_iff.mp h𝒱 with ⟨V, hV, rfl⟩
  let W : Mat (A' × B) (A × B) := V ⊗ₖ (1 : EndMat B)
  have hW : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hV,
      Matrix.one_mul, Matrix.one_kronecker_one]
  let P : EndMat (A' × B) := W * Wᴴ
  have hP_eq : P = (V * Vᴴ) ⊗ₖ (1 : EndMat B) := by
    dsimp only [P, W]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
  have hP_herm : P.IsHermitian := by simp [P, Matrix.IsHermitian, Matrix.conjTranspose_mul]
  have hP_idem : P * P = P := by
    dsimp only [P]; rw [Matrix.mul_assoc W, ← Matrix.mul_assoc Wᴴ W Wᴴ, hW, Matrix.one_mul]
  let ρ' : EndMat (A' × B) := tensorChannel (isometricChannel V) LinearMap.id ρ
  have hρ'_eq : ρ' = isometricChannel W ρ := tensorChannel_isometricChannel_id_eq V ρ
  have hρ'_dens : ρ'.IsDensityMatrix :=
    ((isQuantumChannel_isometricChannel hV).tensorChannel IsQuantumChannel.id).isDensityMatrix hρ
  have hρ'_pt : ρ'.partialTraceLeft = ρ.partialTraceLeft := by
    simpa using partialTraceLeft_tensorChannel_of_isTracePreserving
      (isQuantumChannel_isometricChannel hV).isTracePreserving LinearMap.id ρ
  let σ' : EndMat (A' × B) := maxMixedState A' ⊗ₖ ρ'.partialTraceLeft
  have hσ'_psd : σ'.PosSemidef :=
    (posSemidef_maxMixedState A').kronecker hρ'_dens.posSemidef.partialTraceLeft
  have hdom' : DominatesSupport σ' ρ' :=
    dominatesSupport_maxMixedState_kronecker_partialTraceLeft hρ'_dens
  have hPρ'P : P * ρ' * P = ρ' := by
    rw [hρ'_eq, isometricChannel_apply]
    dsimp only [P]
    calc (W * Wᴴ) * (W * ρ * Wᴴ) * (W * Wᴴ)
        = W * (Wᴴ * W) * ρ * (Wᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * ρ * Wᴴ := by rw [hW, Matrix.mul_one, Matrix.mul_one]
  have hPσ'_comm : P * σ' = σ' * P := by
    dsimp only [σ']
    rw [hP_eq, maxMixedState_def, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  let t : ℝ := (Fintype.card A : ℝ) / (Fintype.card A' : ℝ)
  have ht_pos : 0 < t := div_pos hcardA_pos hcardA'_pos
  let σ₀ : EndMat (A × B) := maxMixedState A ⊗ₖ ρ.partialTraceLeft
  have hσ₀_psd : σ₀.PosSemidef :=
    (posSemidef_maxMixedState A).kronecker hρ.posSemidef.partialTraceLeft
  have hdom₀ : DominatesSupport σ₀ ρ :=
    dominatesSupport_maxMixedState_kronecker_partialTraceLeft hρ
  have hPσ'P : P * σ' * P = isometricChannel W ((t : ℂ) • σ₀) := by
    have h1 : P * σ' * P = P * σ' := by rw [hPσ'_comm, Matrix.mul_assoc, hP_idem, ← hPσ'_comm]
    rw [h1]
    dsimp only [σ', σ₀, W, t]
    rw [hρ'_pt, hP_eq, maxMixedState_def, maxMixedState_def, isometricChannel_apply,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.smul_kronecker,
      Matrix.smul_kronecker, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    congr 1
    have hcA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    push_cast
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hcA, one_mul]
  have ht_psd : ((t : ℂ) • σ₀).PosSemidef :=
    hσ₀_psd.smul (by simpa using ht_pos.le)
  have ht_dom : DominatesSupport ((t : ℂ) • σ₀) ρ :=
    hdom₀.smul_left (Complex.ofReal_ne_zero.mpr ht_pos.ne')
  have hblock := D.block_orthog hρ'_dens hσ'_psd hdom' hP_herm hP_idem hPρ'P hPσ'_comm
  rw [hPσ'P, hρ'_eq, D.map_isometricChannel hW hρ ht_psd ht_dom,
    D.smul_right ht_pos hρ hσ₀_psd hdom₀] at hblock
  simp only [condEntropyVal_apply]
  change Real.logb 2 (Fintype.card A') - D.val ρ' σ' = Real.logb 2 (Fintype.card A) - D.val ρ σ₀
  rw [hρ'_eq, hblock, show t = (Fintype.card A : ℝ) / (Fintype.card A' : ℝ) from rfl,
    Real.logb_div hcardA_pos.ne' hcardA'_pos.ne']
  ring

/-- Conditional entropy `QuantumConditionalEntropy` induced by any `QuantumRelativeEntropy`. -/
def toConditionalEntropy (D : QuantumRelativeEntropy.{u}) : QuantumConditionalEntropy.{u} where
  val ρ := D.condEntropyVal ρ
  exists_ne_zero := by
    let A := ULift.{u} (Fin 2)
    let B := PUnit.{u + 1}
    let ρ : EndMat (A × B) := maxMixedState A ⊗ₖ (1 : EndMat B)
    have h1 : (1 : EndMat B) = maxMixedState B := by ext ⟨⟩ ⟨⟩; simp [maxMixedState_apply]
    have hρ : ρ.IsDensityMatrix := by
      dsimp only [ρ]; rw [h1]
      exact isDensityMatrix_kronecker (isDensityMatrix_maxMixedState A)
        (isDensityMatrix_maxMixedState B)
    have hpt : ρ.partialTraceLeft = (1 : EndMat B) := by
      dsimp only [ρ]
      rw [Matrix.partialTraceLeft_kronecker, trace_maxMixedState, one_smul]
    have hval : D.condEntropyVal ρ = 1 := by
      rw [condEntropyVal_apply, hpt, show maxMixedState A ⊗ₖ (1 : EndMat B) = ρ from rfl,
        D.self_eq_zero hρ, sub_zero]
      have hcard : (Fintype.card A : ℝ) = 2 := by simp [A]
      rw [hcard, Real.logb_self_eq_one (by norm_num)]
    exact ⟨A, B, inferInstance, inferInstance, inferInstance, inferInstance, ρ, hρ,
      by rw [hval]; exact one_ne_zero⟩
  mono {A B A' B'} _ _ _ _ _ _ _ _ {ρ σ} hρ hσ hmaj := by
    rcases conditionallyMajorizedBy_iff.mp hmaj with
      ⟨_, 𝒱, 𝒩, h𝒱, h𝒩, rfl⟩ | ⟨_, 𝒰, 𝒩, h𝒰, h𝒩, hEq⟩
    · rw [D.condEntropyVal_tensorChannel_isometric_id h𝒱 (h𝒩.isQuantumChannel.isDensityMatrix hρ)]
      exact D.condEntropyVal_le_of_isCUSC h𝒩 hρ
    · have hiso := D.condEntropyVal_tensorChannel_isometric_id h𝒰 hσ
      rw [hEq] at hiso
      rw [← hiso]
      exact D.condEntropyVal_le_of_isCUSC h𝒩 hρ
  add_tensor {A B A' B'} _ _ _ _ _ _ _ _ {ρ τ} hρ hτ := by
    obtain ⟨hA, _⟩ := nonempty_prod_of_isDensityMatrix hρ
    obtain ⟨hA', _⟩ := nonempty_prod_of_isDensityMatrix hτ
    have hcardA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    have hcardA' : (0 : ℝ) < Fintype.card A' := Nat.cast_pos.mpr Fintype.card_pos
    let e := Equiv.prodProdProdComm A A' B B'
    let U : Mat ((A × A') × (B × B')) ((A × B) × (A' × B')) :=
      Matrix.of fun p q ↦ if e p = q then 1 else 0
    have hU : Uᴴ * U = 1 := by
      ext q₁ q₂
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e.symm q₁)
        (fun p _ hp ↦ by simp [U, show e p ≠ q₁ from fun h ↦ hp (e.symm_apply_eq.mpr h.symm).symm])
        (by simp)]
      by_cases hq : q₁ = q₂ <;> simp [U, hq, eq_comm]
    have hsub (M : EndMat ((A × B) × (A' × B'))) : M.submatrix e e = isometricChannel U M := by
      ext p₁ p₂
      rw [isometricChannel_apply, Matrix.mul_apply, Finset.sum_eq_single (e p₂)
        (fun _ _ hq ↦ by simp [U, Matrix.mul_apply, hq.symm]) (by simp), Matrix.mul_apply,
        Finset.sum_eq_single (e p₁) (fun _ _ hq ↦ by simp [U, hq.symm]) (by simp)]
      simp [U]
    let σ₁ := maxMixedState A ⊗ₖ ρ.partialTraceLeft
    let σ₂ := maxMixedState A' ⊗ₖ τ.partialTraceLeft
    have hσ₁ : σ₁.PosSemidef :=
      (posSemidef_maxMixedState A).kronecker hρ.posSemidef.partialTraceLeft
    have hσ₂ : σ₂.PosSemidef :=
      (posSemidef_maxMixedState A').kronecker hτ.posSemidef.partialTraceLeft
    have hdom₁ := dominatesSupport_maxMixedState_kronecker_partialTraceLeft hρ
    have hdom₂ := dominatesSupport_maxMixedState_kronecker_partialTraceLeft hτ
    have hb_rho : bipartiteTensor ρ τ = isometricChannel U (ρ ⊗ₖ τ) := by
      rw [bipartiteTensor_eq_submatrix_kronecker, hsub]
    have hb_sig : maxMixedState (A × A') ⊗ₖ (bipartiteTensor ρ τ).partialTraceLeft =
        isometricChannel U (σ₁ ⊗ₖ σ₂) := by
      rw [maxMixedState_prod, partialTraceLeft_bipartiteTensor, ← bipartiteTensor_kronecker,
        bipartiteTensor_eq_submatrix_kronecker, hsub]
    simp only [condEntropyVal_apply]
    rw [hb_sig, hb_rho, D.map_isometricChannel hU (isDensityMatrix_kronecker hρ hτ)
      (hσ₁.kronecker hσ₂) (hdom₁.kronecker hdom₂),
      D.add_kronecker hρ hτ hσ₁ hσ₂ hdom₁ hdom₂, Fintype.card_prod, Nat.cast_mul,
      Real.logb_mul hcardA.ne' hcardA'.ne']
    ring

@[simp, grind =] theorem toConditionalEntropy_val (D : QuantumRelativeEntropy.{u})
    {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (ρ : EndMat (A × B)) :
    D.toConditionalEntropy.val ρ = D.condEntropyVal ρ := by
  rw [toConditionalEntropy]

theorem toConditionalEntropy_isNormalized (D : QuantumRelativeEntropy.{u}) :
    D.toConditionalEntropy.IsNormalized := by
  rw [QuantumConditionalEntropy.isNormalized_iff, toConditionalEntropy_val, condEntropyVal_apply]
  let A := ULift.{u} (Fin 2)
  let B := PUnit.{u + 1}
  let ρ : EndMat (A × B) := maxMixedState A ⊗ₖ (1 : EndMat B)
  have h1 : (1 : EndMat B) = maxMixedState B := by ext ⟨⟩ ⟨⟩; simp [maxMixedState_apply]
  have hρ : ρ.IsDensityMatrix := by
    dsimp only [ρ]; rw [h1]
    exact isDensityMatrix_kronecker (isDensityMatrix_maxMixedState A)
      (isDensityMatrix_maxMixedState B)
  have hpt : ρ.partialTraceLeft = (1 : EndMat B) := by
    dsimp only [ρ]
    rw [Matrix.partialTraceLeft_kronecker, trace_maxMixedState, one_smul]
  change Real.logb 2 (Fintype.card A) - D.val ρ (maxMixedState A ⊗ₖ ρ.partialTraceLeft) = 1
  rw [hpt, show maxMixedState A ⊗ₖ (1 : EndMat B) = ρ from rfl, D.self_eq_zero hρ, sub_zero]
  have hcard : (Fintype.card A : ℝ) = 2 := by simp [A]
  rw [hcard, Real.logb_self_eq_one (by norm_num)]

end QuantumRelativeEntropy

end Papers.arxiv_2110_15330

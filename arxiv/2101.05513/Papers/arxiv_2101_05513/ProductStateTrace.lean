module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "Local classical MAX-CUT
   algorithm outperforms $p=2$ QAOA on high-girth regular graphs", arXiv:2101.05513,
   https://arxiv.org/abs/2101.05513, DOI: https://doi.org/10.22331/q-2021-04-20-437. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05513.PauliAlgebra

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Product-State Trace Factorization and Crossover Dephasing Channel (`arXiv:2101.05513`)

This module establishes the initial-state density matrix properties, qubit-support locality
(`ActsOn S M`), product-state trace factorization over disjoint qubit supports, and the single-
and multi-edge crossover dephasing channel `dephaseOp` used in Appendix B.2.3
(`\label{sub:b1crossover}`) and Appendix B.3.3 (`\label{sub:ecrossover}`) of `arXiv:2101.05513`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_05513

open Complex Finset Matrix SimpleGraph
open scoped BigOperators

section InitialStateAndActsOn

/-- The uniform computational-basis state `|+⟩^⊗V` as a unit vector in
`EuclideanSpace ℂ (V → Bool)`. -/
def plusState (V : Type*) [Fintype V] : EuclideanSpace ℂ (V → Bool) :=
  WithLp.toLp 2 (fun _ : V → Bool ↦ ((Real.sqrt (2 ^ Fintype.card V) : ℝ) : ℂ)⁻¹)

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem norm_plusState : ‖plusState V‖ = 1 := by
  have hsq : ‖plusState V‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
    simp only [plusState, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (plusState V)]

omit [DecidableEq V] in
/-- `initialState V` equals the pure density matrix `|+⟩⟨+|` of `plusState V`. -/
theorem initialState_eq_pureState :
    initialState V = Cslib.Quantum.pureState (plusState V) := by
  ext x y
  simp only [initialState_apply, Cslib.Quantum.pureState_apply, plusState,
    Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv]
  congr 1
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ Fintype.card V := by positivity
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos]
  push_cast; rfl

/-- `initialState V` is a genuine quantum density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
theorem isDensityMatrix_initialState : Cslib.Quantum.IsDensityMatrix (initialState V) := by
  rw [initialState_eq_pureState]
  exact Cslib.Quantum.isDensityMatrix_pureState norm_plusState

/-- Exact trace formula against `initialState V`:
$\mathrm{Tr}(\rho_0 M) = 2^{-|V|} \sum_{x, y} M_{x, y}$. -/
theorem trace_initialState_mul (M : Matrix (V → Bool) (V → Bool) ℂ) :
    (initialState V * M).trace =
      ((2 : ℂ) ^ Fintype.card V)⁻¹ * ∑ x : V → Bool, ∑ y : V → Bool, M x y := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, initialState_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Trace of `initialState V` against `1` is `1`. -/
theorem trace_initialState_one :
    (initialState V * (1 : Matrix (V → Bool) (V → Bool) ℂ)).trace = 1 := by
  rw [mul_one]
  exact isDensityMatrix_initialState.trace_eq_one

/-- Left absorption of $\sigma_v^x$ into $\rho_0$: $\rho_0 \sigma_v^x = \rho_0$. -/
theorem initialState_mul_sigmaX (v : V) :
    initialState V * sigmaX v = initialState V := by
  ext x y
  rw [Matrix.mul_apply, initialState_apply]
  have hsum : ∑ z : V → Bool, initialState V x z * sigmaX v z y =
      initialState V x (y + singleBit v) := by
    rw [Finset.sum_eq_single (y + singleBit v)]
    · rw [sigmaX_apply]
      simp only [Cslib.BitString.add_cancel_right, ite_true, mul_one]
    · intro z _ hz
      have hne : y ≠ z + singleBit v := by
        intro h; apply hz; rw [h, Cslib.BitString.add_cancel_right]
      rw [sigmaX_apply]
      simp only [hne, ite_false, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum, initialState_apply]

/-- Right absorption of $\sigma_v^x$ into $\rho_0$: $\sigma_v^x \rho_0 = \rho_0$. -/
theorem sigmaX_mul_initialState (v : V) :
    sigmaX v * initialState V = initialState V := by
  have h := congrArg Matrix.conjTranspose (initialState_mul_sigmaX v)
  have hρ : (initialState V)ᴴ = initialState V := by
    ext x y
    simp only [conjTranspose_apply, initialState_apply, Complex.star_def, map_inv₀, map_pow,
      map_ofNat]
  rw [conjTranspose_mul, (sigmaX_isHermitian v).eq, hρ] at h
  exact h

/-- Trace of `initialState V` against `sigmaX v` is `1`. -/
@[simp] theorem trace_initialState_sigmaX (v : V) :
    (initialState V * sigmaX v).trace = 1 := by
  rw [initialState_mul_sigmaX]
  exact isDensityMatrix_initialState.trace_eq_one

/-- Trace of `initialState V` against `sigmaX v * M` equals trace against `M`. -/
theorem trace_initialState_mul_sigmaX_left (v : V) (M : Matrix (V → Bool) (V → Bool) ℂ) :
    (initialState V * (sigmaX v * M)).trace = (initialState V * M).trace := by
  rw [← Matrix.mul_assoc, initialState_mul_sigmaX]

/-- Trace of `initialState V` against `M * sigmaX v` equals trace against `M`. -/
theorem trace_initialState_mul_sigmaX_right (v : V) (M : Matrix (V → Bool) (V → Bool) ℂ) :
    (initialState V * (M * sigmaX v)).trace = (initialState V * M).trace := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, sigmaX_mul_initialState]

/-- Trace of `initialState V` against $\exp(i\theta \sigma_v^x)$ is $e^{i\theta}$
(Appendix B, `main.tex:316`). -/
theorem trace_initialState_exp_I_sigmaX (v : V) (θ : ℝ) :
    (initialState V * NormedSpace.exp ((Complex.I * (θ : ℂ)) • sigmaX v)).trace =
      Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [exp_I_mul_involution (sigmaX_mul_self v), mul_add, mul_smul_comm, mul_smul_comm,
    trace_add, trace_smul, trace_smul, trace_initialState_one, trace_initialState_sigmaX,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- Trace of `initialState V` against $\sigma_v^z$ is `0`. -/
@[simp] theorem trace_initialState_sigmaZ (v : V) :
    (initialState V * sigmaZ v).trace = 0 := by
  have h1 : (initialState V * sigmaZ v).trace =
      (initialState V * (sigmaX v * sigmaZ v * sigmaX v)).trace := by
    rw [trace_initialState_mul_sigmaX_right, trace_initialState_mul_sigmaX_left]
  have h2 : sigmaX v * sigmaZ v * sigmaX v = -sigmaZ v := by
    rw [Matrix.mul_assoc, sigmaZ_mul_sigmaX_self, Matrix.mul_neg, ← Matrix.mul_assoc,
      sigmaX_mul_self, one_mul]
  rw [h2, Matrix.mul_neg, trace_neg] at h1
  have h3 : (2 : ℂ) * (initialState V * sigmaZ v).trace = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

/-- Trace of `initialState V` against $\sigma_v^y$ is `0`. -/
@[simp] theorem trace_initialState_sigmaY (v : V) :
    (initialState V * sigmaY v).trace = 0 := by
  rw [sigmaY_eq, mul_smul_comm, trace_smul, trace_initialState_mul_sigmaX_left,
    trace_initialState_sigmaZ, smul_zero]

/-- Support predicate: matrix `M` acts nontrivially only on the qubits in `S : Finset V`, acting
as the identity on `Sᶜ`. -/
def ActsOn (S : Finset V) (M : Matrix (V → Bool) (V → Bool) ℂ) : Prop :=
  ∃ f : (S → Bool) → (S → Bool) → ℂ,
    ∀ x y : V → Bool, M x y =
      if (∀ v, v ∉ S → x v = y v) then f (fun v ↦ x v.1) (fun v ↦ y v.1) else 0

/-- The identity matrix acts on the empty qubit set. -/
theorem actsOn_one : ActsOn (∅ : Finset V) (1 : Matrix (V → Bool) (V → Bool) ℂ) := by
  refine ⟨fun _ _ ↦ 1, fun x y ↦ ?_⟩
  rw [Matrix.one_apply]
  have heq : (x = y) ↔ (∀ v : V, v ∉ (∅ : Finset V) → x v = y v) := by
    simp [funext_iff]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (heq.mp h1)).elim
  · exact (h1 (heq.mpr h2)).elim
  · rfl

private lemma bool_add_false (b : Bool) : b + false = b := by cases b <;> decide
private lemma bool_add_true (b : Bool) : b + true = !b := by cases b <;> decide

/-- `sigmaX v` acts on `{v}`. -/
theorem actsOn_sigmaX (v : V) : ActsOn ({v} : Finset V) (sigmaX v) := by
  refine ⟨fun a b ↦ if b ⟨v, Finset.mem_singleton_self v⟩ = !a ⟨v, Finset.mem_singleton_self v⟩
      then 1 else 0, fun x y ↦ ?_⟩
  rw [sigmaX_apply]
  have hiff : (y = x + singleBit v) ↔
      ((∀ w, w ∉ ({v} : Finset V) → x w = y w) ∧ y v = !x v) := by
    rw [funext_iff]
    constructor
    · intro h
      refine ⟨fun w hw ↦ ?_, ?_⟩
      · have hne : w ≠ v := Finset.notMem_singleton.mp hw
        have hw' := h w
        rw [Pi.add_apply, singleBit_of_ne hne, bool_add_false] at hw'
        exact hw'.symm
      · have hv := h v
        rw [Pi.add_apply, singleBit_self, bool_add_true] at hv
        exact hv
    · rintro ⟨h1, h2⟩ w
      by_cases hwv : w = v
      · subst hwv
        rw [Pi.add_apply, singleBit_self, bool_add_true]
        exact h2
      · rw [Pi.add_apply, singleBit_of_ne hwv, bool_add_false]
        exact (h1 w (Finset.notMem_singleton.mpr hwv)).symm
  dsimp only
  split_ifs with h1 h2 h3 h2 h3
  · rfl
  · exact (h3 (hiff.mp h1).2).elim
  · exact (h2 (hiff.mp h1).1).elim
  · exact (h1 (hiff.mpr ⟨h2, h3⟩)).elim
  · rfl
  · rfl

/-- `sigmaZ v` acts on `{v}`. -/
theorem actsOn_sigmaZ (v : V) : ActsOn ({v} : Finset V) (sigmaZ v) := by
  refine ⟨fun a b ↦ if a ⟨v, Finset.mem_singleton_self v⟩ = b ⟨v, Finset.mem_singleton_self v⟩
      then (Cslib.BitString.signVal (b ⟨v, Finset.mem_singleton_self v⟩) : ℂ) else 0,
    fun x y ↦ ?_⟩
  rw [sigmaZ_apply]
  have hiff : (x = y) ↔ ((∀ w, w ∉ ({v} : Finset V) → x w = y w) ∧ x v = y v) := by
    rw [funext_iff]
    constructor
    · intro h; exact ⟨fun w _ ↦ h w, h v⟩
    · rintro ⟨h1, h2⟩ w
      by_cases hwv : w = v
      · subst hwv; exact h2
      · exact h1 w (Finset.notMem_singleton.mpr hwv)
  dsimp only
  split_ifs with h1 h2 h3 h2 h3
  · rfl
  · exact (h3 (hiff.mp h1).2).elim
  · exact (h2 (hiff.mp h1).1).elim
  · exact (h1 (hiff.mpr ⟨h2, h3⟩)).elim
  · rfl
  · rfl

/-- Upward monotonicity of `ActsOn` in the support set. -/
theorem ActsOn.mono {S T : Finset V} {M : Matrix (V → Bool) (V → Bool) ℂ}
    (hST : S ⊆ T) (hM : ActsOn S M) : ActsOn T M := by
  rcases hM with ⟨f, hf⟩
  refine ⟨fun a b ↦ if (∀ v : T, v.1 ∉ S → a v = b v) then
      f (fun v ↦ a ⟨v.1, hST v.2⟩) (fun v ↦ b ⟨v.1, hST v.2⟩) else 0, fun x y ↦ ?_⟩
  rw [hf x y]
  dsimp only
  split_ifs with hS hT hTS hT hTS
  · rfl
  · exact (hTS fun v hv ↦ hS v.1 hv).elim
  · exact (hT fun v hvT ↦ hS v fun hvS ↦ hvT (hST hvS)).elim
  · refine (hS fun v hvS ↦ ?_).elim
    by_cases hvT : v ∈ T
    · exact hTS ⟨v, hvT⟩ hvS
    · exact hT v hvT
  · rfl
  · rfl

/-- `ActsOn S` is closed under addition. -/
theorem ActsOn.add {S : Finset V} {A B : Matrix (V → Bool) (V → Bool) ℂ}
    (hA : ActsOn S A) (hB : ActsOn S B) : ActsOn S (A + B) := by
  rcases hA with ⟨fA, hfA⟩
  rcases hB with ⟨fB, hfB⟩
  refine ⟨fun a b ↦ fA a b + fB a b, fun x y ↦ ?_⟩
  simp only [Matrix.add_apply, hfA x y, hfB x y]
  split_ifs <;> simp

/-- `ActsOn S` is closed under negation. -/
theorem ActsOn.neg {S : Finset V} {A : Matrix (V → Bool) (V → Bool) ℂ}
    (hA : ActsOn S A) : ActsOn S (-A) := by
  rcases hA with ⟨fA, hfA⟩
  refine ⟨fun a b ↦ -fA a b, fun x y ↦ ?_⟩
  simp only [Matrix.neg_apply, hfA x y]
  split_ifs <;> simp

/-- `ActsOn S` is closed under subtraction. -/
theorem ActsOn.sub {S : Finset V} {A B : Matrix (V → Bool) (V → Bool) ℂ}
    (hA : ActsOn S A) (hB : ActsOn S B) : ActsOn S (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

/-- `ActsOn S` is closed under scalar multiplication. -/
theorem ActsOn.smul {S : Finset V} {A : Matrix (V → Bool) (V → Bool) ℂ}
    (c : ℂ) (hA : ActsOn S A) : ActsOn S (c • A) := by
  rcases hA with ⟨fA, hfA⟩
  refine ⟨fun a b ↦ c * fA a b, fun x y ↦ ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, hfA x y]
  split_ifs <;> simp

/-- `ActsOn S` is closed under matrix multiplication. -/
theorem ActsOn.mul {S : Finset V} {A B : Matrix (V → Bool) (V → Bool) ℂ}
    (hA : ActsOn S A) (hB : ActsOn S B) : ActsOn S (A * B) := by
  rcases hA with ⟨fA, hfA⟩
  rcases hB with ⟨fB, hfB⟩
  refine ⟨fun a b ↦ ∑ c : S → Bool, fA a c * fB c b, fun x y ↦ ?_⟩
  rw [Matrix.mul_apply]
  split_ifs with hxy
  · let emb : (S → Bool) → (V → Bool) := fun c v ↦ if hv : v ∈ S then c ⟨v, hv⟩ else x v
    have hemb_inj : Function.Injective emb := by
      intro c₁ c₂ h
      ext ⟨v, hv⟩
      have := congrFun h v
      simpa [emb, hv] using this
    have hsupp : ∀ z : V → Bool, A x z * B z y ≠ 0 → ∃ c : S → Bool, emb c = z := by
      intro z hz
      have hxz : ∀ v, v ∉ S → x v = z v := by
        by_contra hc
        rw [hfA x z] at hz
        simp only [hc, ite_false, zero_mul] at hz
        exact hz rfl
      refine ⟨fun v ↦ z v.1, ?_⟩
      ext v
      by_cases hv : v ∈ S
      · simp [emb, hv]
      · simp [emb, hv, hxz v hv]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (f := fun z ↦ A x z * B z y) (fun _ _ _ _ h ↦ hemb_inj h)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have h1 : ∀ v, v ∉ S → x v = emb c v := fun v hv ↦ by simp [emb, hv]
      have h2 : ∀ v, v ∉ S → emb c v = y v := fun v hv ↦ by simp [emb, hv, hxy v hv]
      have h3 : (fun v : S ↦ emb c v.1) = c := by ext ⟨v, hv⟩; simp [emb, hv]
      rw [hfA, hfB]
      split_ifs
      rw [h3]
    · intro z _ hz
      by_contra hne
      rcases hsupp z hne with ⟨c, rfl⟩
      exact hz (Finset.mem_image_of_mem emb (Finset.mem_univ c))
  · refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hxz : ∀ v, v ∉ S → x v = z v
    · have hzy : ¬ ∀ v, v ∉ S → z v = y v := fun hzy ↦
        hxy fun v hv ↦ (hxz v hv).trans (hzy v hv)
      rw [hfB z y]; simp only [hzy, ite_false, mul_zero]
    · rw [hfA x z]; simp only [hxz, ite_false, zero_mul]

/-- `sigmaY v` acts on `{v}`. -/
theorem actsOn_sigmaY (v : V) : ActsOn ({v} : Finset V) (sigmaY v) := by
  rw [sigmaY_eq]
  exact ((actsOn_sigmaX v).mul (actsOn_sigmaZ v)).smul _

/-- `exp ((I * θ) • sigmaX v)` acts on `{v}`. -/
theorem actsOn_exp_I_sigmaX (v : V) (θ : ℝ) :
    ActsOn ({v} : Finset V) (NormedSpace.exp ((Complex.I * (θ : ℂ)) • sigmaX v)) := by
  rw [exp_I_mul_involution (sigmaX_mul_self v)]
  exact ((actsOn_one.mono (Finset.empty_subset _)).smul _).add ((actsOn_sigmaX v).smul _)

/-- `exp ((-I * θ) • (sigmaZ u * sigmaZ v))` acts on `{u, v}`. -/
theorem actsOn_exp_neg_I_zzOp (u v : V) (θ : ℝ) :
    ActsOn ({u, v} : Finset V)
      (NormedSpace.exp ((-Complex.I * (θ : ℂ)) • (sigmaZ u * sigmaZ v))) := by
  rw [exp_neg_I_mul_involution (sigmaZ_mul_sigmaZ_mul_self u v)]
  have hu : ({u} : Finset V) ⊆ {u, v} := Finset.singleton_subset_iff.mpr (by simp)
  have hv : ({v} : Finset V) ⊆ {u, v} := Finset.singleton_subset_iff.mpr (by simp)
  exact ((actsOn_one.mono (Finset.empty_subset _)).smul _).sub
    (((actsOn_sigmaZ u).mono hu).mul ((actsOn_sigmaZ v).mono hv) |>.smul _)

/-- Operators acting on disjoint qubit sets commute. -/
theorem ActsOn.commute_of_disjoint {S T : Finset V} {A B : Matrix (V → Bool) (V → Bool) ℂ}
    (hST : Disjoint S T) (hA : ActsOn S A) (hB : ActsOn T B) : Commute A B := by
  rcases hA with ⟨fA, hfA⟩
  rcases hB with ⟨fB, hfB⟩
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hxy : ∀ v, v ∉ S ∪ T → x v = y v
  · let z₁ : V → Bool := fun v ↦ if v ∈ S then y v else x v
    let z₂ : V → Bool := fun v ↦ if v ∈ T then y v else x v
    have hL : ∑ z : V → Bool, A x z * B z y = A x z₁ * B z₁ y := by
      refine Finset.sum_eq_single z₁ (fun z _ hz ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
      by_cases hxz : ∀ v, v ∉ S → x v = z v
      · by_cases hzy : ∀ v, v ∉ T → z v = y v
        · exfalso; apply hz; ext v
          by_cases hvS : v ∈ S
          · have hvT : v ∉ T := Finset.disjoint_left.mp hST hvS
            simp [z₁, hvS, hzy v hvT]
          · simp [z₁, hvS, (hxz v hvS).symm]
        · rw [hfB z y]; simp only [hzy, ite_false, mul_zero]
      · rw [hfA x z]; simp only [hxz, ite_false, zero_mul]
    have hR : ∑ z : V → Bool, B x z * A z y = B x z₂ * A z₂ y := by
      refine Finset.sum_eq_single z₂ (fun z _ hz ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
      by_cases hxz : ∀ v, v ∉ T → x v = z v
      · by_cases hzy : ∀ v, v ∉ S → z v = y v
        · exfalso; apply hz; ext v
          by_cases hvT : v ∈ T
          · have hvS : v ∉ S := Finset.disjoint_right.mp hST hvT
            simp [z₂, hvT, hzy v hvS]
          · simp [z₂, hvT, (hxz v hvT).symm]
        · rw [hfA z y]; simp only [hzy, ite_false, mul_zero]
      · rw [hfB x z]; simp only [hxz, ite_false, zero_mul]
    rw [hL, hR, hfA x z₁, hfB z₁ y, hfB x z₂, hfA z₂ y]
    have h1 : ∀ v, v ∉ S → x v = z₁ v := fun v hv ↦ by simp [z₁, hv]
    have h2 : ∀ v, v ∉ T → z₁ v = y v := fun v hvT ↦ by
      by_cases hvS : v ∈ S
      · simp [z₁, hvS]
      · simp [z₁, hvS, hxy v (by simp [hvS, hvT])]
    have h3 : ∀ v, v ∉ T → x v = z₂ v := fun v hv ↦ by simp [z₂, hv]
    have h4 : ∀ v, v ∉ S → z₂ v = y v := fun v hvS ↦ by
      by_cases hvT : v ∈ T
      · simp [z₂, hvT]
      · simp [z₂, hvT, hxy v (by simp [hvS, hvT])]
    have h5 : (fun v : S ↦ z₁ v.1) = (fun v : S ↦ y v.1) := by ext ⟨v, hv⟩; simp [z₁, hv]
    have h6 : (fun v : T ↦ z₁ v.1) = (fun v : T ↦ x v.1) := by
      ext ⟨v, hv⟩; simp [z₁, Finset.disjoint_right.mp hST hv]
    have h7 : (fun v : T ↦ z₂ v.1) = (fun v : T ↦ y v.1) := by ext ⟨v, hv⟩; simp [z₂, hv]
    have h8 : (fun v : S ↦ z₂ v.1) = (fun v : S ↦ x v.1) := by
      ext ⟨v, hv⟩; simp [z₂, Finset.disjoint_left.mp hST hv]
    split_ifs
    rw [h5, h6, h7, h8, mul_comm]
  · have hL : ∑ z : V → Bool, A x z * B z y = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hxz : ∀ v, v ∉ S → x v = z v
      · have hzy : ¬ ∀ v, v ∉ T → z v = y v := fun hzy ↦ hxy fun v hv ↦ by
          simp only [Finset.mem_union, not_or] at hv
          exact (hxz v hv.1).trans (hzy v hv.2)
        rw [hfB z y]; simp only [hzy, ite_false, mul_zero]
      · rw [hfA x z]; simp only [hxz, ite_false, zero_mul]
    have hR : ∑ z : V → Bool, B x z * A z y = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hxz : ∀ v, v ∉ T → x v = z v
      · have hzy : ¬ ∀ v, v ∉ S → z v = y v := fun hzy ↦ hxy fun v hv ↦ by
          simp only [Finset.mem_union, not_or] at hv
          exact (hxz v hv.2).trans (hzy v hv.1)
        rw [hfA z y]; simp only [hzy, ite_false, mul_zero]
      · rw [hfB x z]; simp only [hxz, ite_false, zero_mul]
    rw [hL, hR]

/-- Local trace formula: if `M` acts on `S` via kernel `f : (S → Bool) → (S → Bool) → ℂ`, then
$\mathrm{Tr}(\rho_0 M) = 2^{-|S|} \sum_{a, b : S \to \text{Bool}} f(a, b)$. -/
theorem trace_initialState_of_actsOn {S : Finset V} {M : Matrix (V → Bool) (V → Bool) ℂ}
    {f : (S → Bool) → (S → Bool) → ℂ}
    (hf : ∀ x y : V → Bool, M x y =
      if (∀ v, v ∉ S → x v = y v) then f (fun v ↦ x v.1) (fun v ↦ y v.1) else 0) :
    (initialState V * M).trace =
      ((2 : ℂ) ^ S.card)⁻¹ * ∑ a : S → Bool, ∑ b : S → Bool, f a b := by
  rw [trace_initialState_mul]
  let e : (V → Bool) ≃ (S → Bool) × ((Sᶜ : Finset V) → Bool) :=
    { toFun := fun x ↦ (fun v ↦ x v.1, fun v ↦ x v.1)
      invFun := fun p v ↦ if hv : v ∈ S then p.1 ⟨v, hv⟩ else p.2 ⟨v, Finset.mem_compl.mpr hv⟩
      left_inv := fun x ↦ by ext v; by_cases hv : v ∈ S <;> simp [hv]
      right_inv := fun p ↦ by
        ext ⟨v, hv⟩
        · simp [hv]
        · simp [Finset.mem_compl.mp hv] }
  have hsum : ∑ x : V → Bool, ∑ y : V → Bool, M x y =
      ((2 : ℂ) ^ Sᶜ.card) * ∑ a : S → Bool, ∑ b : S → Bool, f a b := by
    rw [← Equiv.sum_comp e.symm]
    simp_rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hinner : ∀ (a : S → Bool) (c : (Sᶜ : Finset V) → Bool) (b : S → Bool),
        ∑ d : (Sᶜ : Finset V) → Bool, M (e.symm (a, c)) (e.symm (b, d)) = f a b := by
      intro a c b
      rw [Finset.sum_eq_single c]
      · rw [hf]
        have h1 : ∀ v, v ∉ S → e.symm (a, c) v = e.symm (b, c) v := fun v hv ↦ by
          simp [e, hv]
        have h2 : (fun v : S ↦ e.symm (a, c) v.1) = a := by ext ⟨v, hv⟩; simp [e, hv]
        have h3 : (fun v : S ↦ e.symm (b, c) v.1) = b := by ext ⟨v, hv⟩; simp [e, hv]
        split_ifs
        rw [h2, h3]
      · intro d _ hdc
        rw [hf]
        have h1 : ¬ ∀ v, v ∉ S → e.symm (a, c) v = e.symm (b, d) v := by
          intro h; apply hdc; ext ⟨v, hv⟩
          have hv' : v ∉ S := Finset.mem_compl.mp hv
          have := h v hv'
          simpa [e, hv'] using this.symm
        split_ifs
        rfl
      · intro h; exact (h (Finset.mem_univ c)).elim
    simp_rw [hinner]
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hsum]
  have hcard : Fintype.card V = S.card + Sᶜ.card := by
    rw [Finset.card_add_card_compl]
  rw [hcard, pow_add, mul_inv, mul_assoc ((2 : ℂ) ^ S.card)⁻¹, ← mul_assoc ((2 : ℂ) ^ Sᶜ.card)⁻¹,
    inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]

/-- **Product-state trace factorization**: if `A` acts on `S`, `B` acts on `T`, and `S` and `T`
are disjoint, then
$\mathrm{Tr}(\rho_0 (A B)) = \mathrm{Tr}(\rho_0 A) \mathrm{Tr}(\rho_0 B)$. -/
theorem ActsOn.trace_initialState_mul_of_disjoint {S T : Finset V}
    {A B : Matrix (V → Bool) (V → Bool) ℂ}
    (hST : Disjoint S T) (hA : ActsOn S A) (hB : ActsOn T B) :
    (initialState V * (A * B)).trace =
      (initialState V * A).trace * (initialState V * B).trace := by
  rcases hA with ⟨fA, hfA⟩
  rcases hB with ⟨fB, hfB⟩
  let fAB : ((S ∪ T : Finset V) → Bool) → ((S ∪ T : Finset V) → Bool) → ℂ :=
    fun a b ↦ fA (fun v ↦ a ⟨v.1, Finset.mem_union_left T v.2⟩)
        (fun v ↦ b ⟨v.1, Finset.mem_union_left T v.2⟩) *
      fB (fun v ↦ a ⟨v.1, Finset.mem_union_right S v.2⟩)
        (fun v ↦ b ⟨v.1, Finset.mem_union_right S v.2⟩)
  have hfAB : ∀ x y : V → Bool, (A * B) x y =
      if (∀ v, v ∉ S ∪ T → x v = y v) then
        fAB (fun v ↦ x v.1) (fun v ↦ y v.1) else 0 := by
    intro x y
    rw [Matrix.mul_apply]
    split_ifs with hxy
    · let z₁ : V → Bool := fun v ↦ if v ∈ S then y v else x v
      rw [Finset.sum_eq_single z₁]
      · have h1 : ∀ v, v ∉ S → x v = z₁ v := fun v hv ↦ by simp [z₁, hv]
        have h2 : ∀ v, v ∉ T → z₁ v = y v := fun v hvT ↦ by
          by_cases hvS : v ∈ S
          · simp [z₁, hvS]
          · simp [z₁, hvS, hxy v (by simp [hvS, hvT])]
        have h3 : (fun v : S ↦ z₁ v.1) = (fun v : S ↦ y v.1) := by ext ⟨v, hv⟩; simp [z₁, hv]
        have h4 : (fun v : T ↦ z₁ v.1) = (fun v : T ↦ x v.1) := by
          ext ⟨v, hv⟩; simp [z₁, Finset.disjoint_right.mp hST hv]
        rw [hfA x z₁, hfB z₁ y]
        split_ifs
        simp only [h3, h4, fAB]
      · intro z _ hz
        by_cases hxz : ∀ v, v ∉ S → x v = z v
        · by_cases hzy : ∀ v, v ∉ T → z v = y v
          · exfalso; apply hz; ext v
            by_cases hvS : v ∈ S
            · simp [z₁, hvS, hzy v (Finset.disjoint_left.mp hST hvS)]
            · simp [z₁, hvS, (hxz v hvS).symm]
          · rw [hfB z y]; simp only [hzy, ite_false, mul_zero]
        · rw [hfA x z]; simp only [hxz, ite_false, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hxz : ∀ v, v ∉ S → x v = z v
      · have hzy : ¬ ∀ v, v ∉ T → z v = y v := fun hzy ↦ hxy fun v hv ↦ by
          simp only [Finset.mem_union, not_or] at hv
          exact (hxz v hv.1).trans (hzy v hv.2)
        rw [hfB z y]; simp only [hzy, ite_false, mul_zero]
      · rw [hfA x z]; simp only [hxz, ite_false, zero_mul]
  rw [trace_initialState_of_actsOn hfAB, trace_initialState_of_actsOn hfA,
    trace_initialState_of_actsOn hfB]
  let eST : ((S ∪ T : Finset V) → Bool) ≃ (S → Bool) × (T → Bool) :=
    { toFun := fun a ↦ (fun v ↦ a ⟨v.1, Finset.mem_union_left T v.2⟩,
        fun v ↦ a ⟨v.1, Finset.mem_union_right S v.2⟩)
      invFun := fun p v ↦
        if hv : v.1 ∈ S then p.1 ⟨v.1, hv⟩
        else p.2 ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
      left_inv := fun a ↦ by
        ext ⟨v, hv⟩
        by_cases hvS : v ∈ S <;> simp [hvS]
      right_inv := fun p ↦ by
        ext ⟨v, hv⟩
        · simp [hv]
        · simp [Finset.disjoint_right.mp hST hv] }
  have hsum : ∑ a : (S ∪ T : Finset V) → Bool, ∑ b : (S ∪ T : Finset V) → Bool, fAB a b =
      (∑ a₁ : S → Bool, ∑ b₁ : S → Bool, fA a₁ b₁) *
        (∑ a₂ : T → Bool, ∑ b₂ : T → Bool, fB a₂ b₂) := by
    rw [← Equiv.sum_comp eST.symm]
    simp_rw [← Equiv.sum_comp eST.symm, Fintype.sum_prod_type]
    have hval : ∀ (a₁ b₁ : S → Bool) (a₂ b₂ : T → Bool),
        fAB (eST.symm (a₁, a₂)) (eST.symm (b₁, b₂)) = fA a₁ b₁ * fB a₂ b₂ := by
      intro a₁ b₁ a₂ b₂
      have ha1 : (fun v : S ↦ eST.symm (a₁, a₂) ⟨v.1, Finset.mem_union_left T v.2⟩) = a₁ := by
        ext ⟨v, hv⟩; simp [eST, hv]
      have hb1 : (fun v : S ↦ eST.symm (b₁, b₂) ⟨v.1, Finset.mem_union_left T v.2⟩) = b₁ := by
        ext ⟨v, hv⟩; simp [eST, hv]
      have ha2 : (fun v : T ↦ eST.symm (a₁, a₂) ⟨v.1, Finset.mem_union_right S v.2⟩) = a₂ := by
        ext ⟨v, hv⟩; simp [eST, Finset.disjoint_right.mp hST hv]
      have hb2 : (fun v : T ↦ eST.symm (b₁, b₂) ⟨v.1, Finset.mem_union_right S v.2⟩) = b₂ := by
        ext ⟨v, hv⟩; simp [eST, Finset.disjoint_right.mp hST hv]
      simp only [fAB, ha1, hb1, ha2, hb2]
    simp_rw [hval]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    exact (Finset.sum_mul_sum _ _ _ _).symm
  rw [hsum, Finset.card_union_of_disjoint hST, pow_add, mul_inv]
  ring

/-- Multi-factor `ActsOn` closure over a `Finset` of pairwise-disjointly supported commuting
operators. -/
theorem actsOn_noncommProd {ι : Type*} (s : Finset ι)
    (S : ι → Finset V) (A : ι → Matrix (V → Bool) (V → Bool) ℂ)
    (hdisj : (s : Set ι).PairwiseDisjoint S)
    (hA : ∀ i ∈ s, ActsOn (S i) (A i))
    (hcomm : (s : Set ι).Pairwise (fun i j ↦ Commute (A i) (A j))) :
    ActsOn (s.biUnion S) (s.noncommProd A hcomm) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using actsOn_one
  | insert a t hat ih =>
    rw [Finset.noncommProd_insert_of_notMem t a A hcomm hat, Finset.biUnion_insert]
    have hdisj' : (t : Set ι).PairwiseDisjoint S :=
      hdisj.subset (Finset.subset_insert a t)
    have hA' : ∀ i ∈ t, ActsOn (S i) (A i) := fun i hi ↦
      hA i (Finset.mem_insert_of_mem hi)
    have hcomm' : (t : Set ι).Pairwise (fun i j ↦ Commute (A i) (A j)) :=
      hcomm.mono (Finset.subset_insert a t)
    have ha : ActsOn (S a) (A a) := hA a (Finset.mem_insert_self a t)
    have ht : ActsOn (t.biUnion S) (t.noncommProd A hcomm') := ih hdisj' hA' hcomm'
    exact (ha.mono Finset.subset_union_left).mul (ht.mono Finset.subset_union_right)

/-- Product-state trace factorization over a `Finset` of pairwise-disjointly supported operators. -/
theorem trace_initialState_noncommProd {ι : Type*} (s : Finset ι)
    (S : ι → Finset V) (A : ι → Matrix (V → Bool) (V → Bool) ℂ)
    (hdisj : (s : Set ι).PairwiseDisjoint S)
    (hA : ∀ i ∈ s, ActsOn (S i) (A i))
    (hcomm : (s : Set ι).Pairwise (fun i j ↦ Commute (A i) (A j))) :
    (initialState V * s.noncommProd A hcomm).trace =
      ∏ i ∈ s, (initialState V * A i).trace := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.noncommProd_empty, Finset.prod_empty, trace_initialState_one]
  | insert a t hat ih =>
    rw [Finset.noncommProd_insert_of_notMem t a A hcomm hat, Finset.prod_insert hat]
    have hdisj' : (t : Set ι).PairwiseDisjoint S :=
      hdisj.subset (Finset.subset_insert a t)
    have hA' : ∀ i ∈ t, ActsOn (S i) (A i) := fun i hi ↦
      hA i (Finset.mem_insert_of_mem hi)
    have hcomm' : (t : Set ι).Pairwise (fun i j ↦ Commute (A i) (A j)) :=
      hcomm.mono (Finset.subset_insert a t)
    have ha : ActsOn (S a) (A a) := hA a (Finset.mem_insert_self a t)
    have ht : ActsOn (t.biUnion S) (t.noncommProd A hcomm') :=
      actsOn_noncommProd t S A hdisj' hA' hcomm'
    have hdisj_at : Disjoint (S a) (t.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) (fun h ↦ hat (h ▸ hi))
    rw [ha.trace_initialState_mul_of_disjoint hdisj_at ht, ih hdisj' hA' hcomm']

end InitialStateAndActsOn

section DephasingChannel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-crossover dephasing channel on qubit `j` with angle `γ`:
$\mathcal{D}_j^\gamma(M) = \cos^2(\gamma/2)\, M + \sin^2(\gamma/2)\, \sigma_j^z M \sigma_j^z$
(Appendix B.2.3 & B.3.3, `main.tex:385, 551`). -/
def dephaseOp (j : V) (γ : ℝ) (M : Matrix (V → Bool) (V → Bool) ℂ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  ((Real.cos (γ / 2) : ℂ) ^ 2) • M +
    ((Real.sin (γ / 2) : ℂ) ^ 2) • (sigmaZ j * M * sigmaZ j)

/-- Expansion of `dephaseOp`. -/
theorem dephaseOp_eq (j : V) (γ : ℝ) (M : Matrix (V → Bool) (V → Bool) ℂ) :
    dephaseOp j γ M =
      ((Real.cos (γ / 2) : ℂ) ^ 2) • M +
        ((Real.sin (γ / 2) : ℂ) ^ 2) • (sigmaZ j * M * sigmaZ j) := by rfl

theorem dephaseOp_add (j : V) (γ : ℝ) (A B : Matrix (V → Bool) (V → Bool) ℂ) :
    dephaseOp j γ (A + B) = dephaseOp j γ A + dephaseOp j γ B := by
  unfold dephaseOp
  simp only [mul_add, add_mul, smul_add]
  abel

theorem dephaseOp_sub (j : V) (γ : ℝ) (A B : Matrix (V → Bool) (V → Bool) ℂ) :
    dephaseOp j γ (A - B) = dephaseOp j γ A - dephaseOp j γ B := by
  unfold dephaseOp
  simp only [mul_sub, sub_mul, smul_sub]
  abel

theorem dephaseOp_smul (j : V) (γ : ℝ) (c : ℂ) (M : Matrix (V → Bool) (V → Bool) ℂ) :
    dephaseOp j γ (c • M) = c • dephaseOp j γ M := by
  unfold dephaseOp
  simp only [mul_smul_comm, smul_mul_assoc, smul_add, smul_comm c]

theorem ActsOn.dephaseOp {S : Finset V} {j : V} {M : Matrix (V → Bool) (V → Bool) ℂ}
    (hS : ActsOn S M) (hj : j ∈ S) (γ : ℝ) : ActsOn S (dephaseOp j γ M) := by
  unfold Papers.arxiv_2101_05513.dephaseOp
  have hZ : ActsOn S (sigmaZ j) := (actsOn_sigmaZ j).mono (Finset.singleton_subset_iff.mpr hj)
  exact (hS.smul _).add (((hZ.mul hS).mul hZ).smul _)

/-- Dephasing at qubit `j` passes through right multiplication by an operator commuting with
$\sigma_j^z$. -/
theorem dephaseOp_mul_of_commute_right {j : V} {A B : Matrix (V → Bool) (V → Bool) ℂ}
    (hB : Commute (sigmaZ j) B) (γ : ℝ) :
    dephaseOp j γ (A * B) = dephaseOp j γ A * B := by
  unfold dephaseOp
  simp only [add_mul, smul_mul_assoc, Matrix.mul_assoc, ← hB.eq]

/-- Dephasing at qubit `j` passes through left multiplication by an operator commuting with
$\sigma_j^z$. -/
theorem dephaseOp_mul_of_commute_left {j : V} {A B : Matrix (V → Bool) (V → Bool) ℂ}
    (hA : Commute (sigmaZ j) A) (γ : ℝ) :
    dephaseOp j γ (A * B) = A * dephaseOp j γ B := by
  unfold dephaseOp
  simp only [mul_add, mul_smul_comm, ← Matrix.mul_assoc, hA.eq]

/-- Iterated dephasing preserves addition. -/
theorem dephaseOp_iterate_add (j : V) (γ : ℝ) (d : ℕ) (A B : Matrix (V → Bool) (V → Bool) ℂ) :
    (dephaseOp j γ)^[d] (A + B) = (dephaseOp j γ)^[d] A + (dephaseOp j γ)^[d] B := by
  induction d generalizing A B with
  | zero => rfl
  | succ d ih => simp only [Function.iterate_succ_apply, dephaseOp_add, ih]

/-- Iterated dephasing preserves scalar multiplication. -/
theorem dephaseOp_iterate_smul (j : V) (γ : ℝ) (d : ℕ) (c : ℂ)
    (M : Matrix (V → Bool) (V → Bool) ℂ) :
    (dephaseOp j γ)^[d] (c • M) = c • (dephaseOp j γ)^[d] M := by
  induction d generalizing M with
  | zero => rfl
  | succ d ih => simp only [Function.iterate_succ_apply, dephaseOp_smul, ih]

/-- Iterated dephasing passes through right multiplication by an operator commuting with
$\sigma_j^z$. -/
theorem dephaseOp_iterate_mul_of_commute_right {j : V} {A B : Matrix (V → Bool) (V → Bool) ℂ}
    (hB : Commute (sigmaZ j) B) (γ : ℝ) (d : ℕ) :
    (dephaseOp j γ)^[d] (A * B) = (dephaseOp j γ)^[d] A * B := by
  induction d generalizing A with
  | zero => rfl
  | succ d ih => simp only [Function.iterate_succ_apply, dephaseOp_mul_of_commute_right hB, ih]

/-- Iterated dephasing passes through left multiplication by an operator commuting with
$\sigma_j^z$. -/
theorem dephaseOp_iterate_mul_of_commute_left {j : V} {A B : Matrix (V → Bool) (V → Bool) ℂ}
    (hA : Commute (sigmaZ j) A) (γ : ℝ) (d : ℕ) :
    (dephaseOp j γ)^[d] (A * B) = A * (dephaseOp j γ)^[d] B := by
  induction d generalizing B with
  | zero => rfl
  | succ d ih => simp only [Function.iterate_succ_apply, dephaseOp_mul_of_commute_left hA, ih]

/-- Dephasing fixes every operator commuting with $\sigma_j^z$. -/
theorem dephaseOp_of_commute {j : V} {M : Matrix (V → Bool) (V → Bool) ℂ}
    (hM : Commute (sigmaZ j) M) (γ : ℝ) : dephaseOp j γ M = M := by
  unfold dephaseOp
  rw [hM.eq, Matrix.mul_assoc, sigmaZ_mul_self, mul_one, ← add_smul]
  have h1 : (Real.cos (γ / 2) : ℂ) ^ 2 + (Real.sin (γ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (γ / 2)
  rw [h1, one_smul]

/-- Dephasing scales every operator anticommuting with $\sigma_j^z$ by $\cos(\gamma)$. -/
theorem dephaseOp_of_anticommute {j : V} {M : Matrix (V → Bool) (V → Bool) ℂ}
    (hM : sigmaZ j * M = -(M * sigmaZ j)) (γ : ℝ) :
    dephaseOp j γ M = (Real.cos γ : ℂ) • M := by
  unfold dephaseOp
  rw [hM, Matrix.neg_mul, Matrix.mul_assoc, sigmaZ_mul_self, mul_one, smul_neg,
    ← sub_eq_add_neg, ← sub_smul]
  have h1 : (Real.cos (γ / 2) : ℂ) ^ 2 - (Real.sin (γ / 2) : ℂ) ^ 2 = (Real.cos γ : ℂ) := by
    have hr := Real.cos_two_mul' (γ / 2)
    rw [show 2 * (γ / 2) = γ by ring] at hr
    exact_mod_cast hr.symm
  rw [h1]

/-- Iterated dephasing fixes every operator commuting with $\sigma_j^z$. -/
theorem dephaseOp_iterate_of_commute {j : V} {M : Matrix (V → Bool) (V → Bool) ℂ}
    (hM : Commute (sigmaZ j) M) (γ : ℝ) (d : ℕ) : (dephaseOp j γ)^[d] M = M := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, dephaseOp_of_commute hM]

/-- Iterated dephasing scales every operator anticommuting with $\sigma_j^z$ by $\cos^d(\gamma)$. -/
theorem dephaseOp_iterate_of_anticommute {j : V} {M : Matrix (V → Bool) (V → Bool) ℂ}
    (hM : sigmaZ j * M = -(M * sigmaZ j)) (γ : ℝ) (d : ℕ) :
    (dephaseOp j γ)^[d] M = ((Real.cos γ : ℂ) ^ d) • M := by
  induction d with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero, one_smul]
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, dephaseOp_smul, dephaseOp_of_anticommute hM,
      smul_smul, ← pow_succ]

/-- Iterated dephasing of $\exp(i \theta \sigma_j^x)$:
$(\mathcal{D}_j^\gamma)^d(e^{i \theta \sigma_j^x}) =
\cos(\theta) I + i \sin(\theta) \cos^d(\gamma) \sigma_j^x$. -/
theorem dephaseOp_iterate_exp_I_sigmaX (j : V) (γ θ : ℝ) (d : ℕ) :
    (dephaseOp j γ)^[d] (NormedSpace.exp ((Complex.I * (θ : ℂ)) • sigmaX j)) =
      (Real.cos θ : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) +
        (Complex.I * (Real.sin θ : ℂ) * (Real.cos γ : ℂ) ^ d) • sigmaX j := by
  rw [exp_I_mul_involution (sigmaX_mul_self j), dephaseOp_iterate_add, dephaseOp_iterate_smul,
    dephaseOp_iterate_smul, dephaseOp_iterate_of_commute (Commute.one_right _),
    dephaseOp_iterate_of_anticommute (sigmaZ_mul_sigmaX_self j), smul_smul]

/-- Single crossover edge elimination (Appendix B.2.3 & B.3.3, `main.tex:385, 551`):
if `M` acts on `S`, `j ∈ S`, and `k ∉ S`, then conjugating `M` by
$e^{-i(\gamma/2)\sigma_j^z \sigma_k^z}$ inside $\mathrm{Tr}(\rho_0 \cdot)$ applies
`dephaseOp j γ`. -/
theorem trace_initialState_crossover_single {S : Finset V} {j k : V}
    {M : Matrix (V → Bool) (V → Bool) ℂ}
    (hS : ActsOn S M) (hj : j ∈ S) (hk : k ∉ S) (γ : ℝ) :
    (initialState V *
        (NormedSpace.exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • (sigmaZ j * sigmaZ k)) * M *
          NormedSpace.exp ((Complex.I * ((γ / 2 : ℝ) : ℂ)) • (sigmaZ j * sigmaZ k)))).trace =
      (initialState V * dephaseOp j γ M).trace := by
  have hZkM : Commute (sigmaZ k) M :=
    (actsOn_sigmaZ k).commute_of_disjoint (Finset.disjoint_singleton_left.mpr hk) hS
  rw [exp_neg_I_mul_involution (sigmaZ_mul_sigmaZ_mul_self j k),
    exp_I_mul_involution (sigmaZ_mul_sigmaZ_mul_self j k)]
  set p : ℂ := (Real.cos (γ / 2) : ℂ)
  set q : ℂ := (Real.sin (γ / 2) : ℂ)
  have hexp :
      (p • (1 : Matrix (V → Bool) (V → Bool) ℂ) - (Complex.I * q) • (sigmaZ j * sigmaZ k)) * M *
        (p • (1 : Matrix (V → Bool) (V → Bool) ℂ) + (Complex.I * q) • (sigmaZ j * sigmaZ k)) =
      (p ^ 2) • M + (q ^ 2) • (sigmaZ j * M * sigmaZ j) +
        (Complex.I * p * q) • ((M * sigmaZ j - sigmaZ j * M) * sigmaZ k) := by
    have hZjk : (sigmaZ j * M * sigmaZ k) * (sigmaZ j * sigmaZ k) = sigmaZ j * M * sigmaZ j := by
      calc
        sigmaZ j * M * sigmaZ k * (sigmaZ j * sigmaZ k)
            = sigmaZ j * M * (sigmaZ k * sigmaZ j) * sigmaZ k := by simp only [Matrix.mul_assoc]
        _ = sigmaZ j * M * (sigmaZ j * sigmaZ k) * sigmaZ k := by rw [sigmaZ_comm k j]
        _ = sigmaZ j * M * sigmaZ j * (sigmaZ k * sigmaZ k) := by simp only [Matrix.mul_assoc]
        _ = sigmaZ j * M * sigmaZ j := by rw [sigmaZ_mul_self, mul_one]
    have hZ1 : M * (sigmaZ j * sigmaZ k) = (M * sigmaZ j) * sigmaZ k := by
      simp only [Matrix.mul_assoc]
    have hZ2 : (sigmaZ j * sigmaZ k) * M = (sigmaZ j * M) * sigmaZ k := by
      calc
        sigmaZ j * sigmaZ k * M = sigmaZ j * (sigmaZ k * M) := by simp only [Matrix.mul_assoc]
        _ = sigmaZ j * (M * sigmaZ k) := by rw [hZkM.eq]
        _ = (sigmaZ j * M) * sigmaZ k := by simp only [Matrix.mul_assoc]
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
      one_mul, mul_one, hZ1, hZ2, hZjk]
    have hqq : -(Complex.I * q * (Complex.I * q)) = q ^ 2 := by
      calc
        -(Complex.I * q * (Complex.I * q)) = -(Complex.I * Complex.I) * (q * q) := by ring
        _ = q ^ 2 := by rw [Complex.I_mul_I]; ring
    have hpq1 : p * (Complex.I * q) = Complex.I * p * q := by ring
    have hpq2 : Complex.I * q * p = Complex.I * p * q := by ring
    rw [← sq, hpq1, hpq2]
    have hneg : -((Complex.I * q * (Complex.I * q)) • (sigmaZ j * M * sigmaZ j)) =
        (q ^ 2) • (sigmaZ j * M * sigmaZ j) := by
      rw [← neg_smul, hqq]
    calc
      (p ^ 2) • M - (Complex.I * p * q) • (sigmaZ j * M * sigmaZ k) +
          ((Complex.I * p * q) • (M * sigmaZ j * sigmaZ k) -
            (Complex.I * q * (Complex.I * q)) • (sigmaZ j * M * sigmaZ j))
          = (p ^ 2) • M + -((Complex.I * q * (Complex.I * q)) • (sigmaZ j * M * sigmaZ j)) +
            ((Complex.I * p * q) • (M * sigmaZ j * sigmaZ k) -
              (Complex.I * p * q) • (sigmaZ j * M * sigmaZ k)) := by abel
      _ = (p ^ 2) • M + (q ^ 2) • (sigmaZ j * M * sigmaZ j) +
            ((Complex.I * p * q) • (M * sigmaZ j * sigmaZ k) -
              (Complex.I * p * q) • (sigmaZ j * M * sigmaZ k)) := by rw [hneg]
      _ = _ := by rw [← smul_sub]
  rw [hexp, mul_add, trace_add, mul_smul_comm, trace_smul]
  have hS_comm : ActsOn S (M * sigmaZ j - sigmaZ j * M) := by
    have hZj : ActsOn S (sigmaZ j) := (actsOn_sigmaZ j).mono (Finset.singleton_subset_iff.mpr hj)
    exact (hS.mul hZj).sub (hZj.mul hS)
  have hzero : (initialState V * ((M * sigmaZ j - sigmaZ j * M) * sigmaZ k)).trace = 0 := by
    rw [hS_comm.trace_initialState_mul_of_disjoint (Finset.disjoint_singleton_right.mpr hk)
      (actsOn_sigmaZ k), trace_initialState_sigmaZ, mul_zero]
  rw [hzero, smul_zero, add_zero]
  rfl

/-- Star $ZZ$-exponential `zzExpProd (K.image (s(j, ·))) θ` acts on `S ∪ K` whenever `j ∈ S` and
`Disjoint S K`. -/
theorem actsOn_zzExpProd_star {S K : Finset V} {j : V} (hj : j ∈ S)
    (hdisj : Disjoint S K) (θ : ℝ) :
    ActsOn (S ∪ K) (zzExpProd (K.image (fun k ↦ s(j, k))) θ) := by
  induction K using Finset.induction with
  | empty => simpa using actsOn_one.mono (Finset.empty_subset _)
  | insert a t hat iht =>
    have hmem_a : s(j, a) ∉ t.image (fun k' ↦ s(j, k')) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro b hb heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hba⟩ | ⟨hja, _⟩
      · exact hat (hba ▸ hb)
      · exact Finset.disjoint_left.mp hdisj (hja ▸ hj) (Finset.mem_insert_self a t)
    rw [Finset.image_insert, zzExpProd_insert hmem_a, zzOpSym2_mk]
    have hsub1 : ({j, a} : Finset V) ⊆ S ∪ insert a t := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_union_left _ hj
      · exact Finset.mem_union_right _ (Finset.mem_insert_self x t)
    have hsub2 : S ∪ t ⊆ S ∪ insert a t :=
      Finset.union_subset_union_right (Finset.subset_insert a t)
    exact ((actsOn_exp_neg_I_zzOp j a θ).mono hsub1).mul
      ((iht (hdisj.mono_right (Finset.subset_insert a t))).mono hsub2)

/-- Iterated crossover elimination over a finset `K` of fresh outer neighbors of `j`
(`j ∈ S`, `Disjoint S K`). -/
theorem trace_initialState_crossover_finset {S K : Finset V} {j : V}
    {M : Matrix (V → Bool) (V → Bool) ℂ}
    (hS : ActsOn S M) (hj : j ∈ S) (hdisj : Disjoint S K) (γ : ℝ) :
    (initialState V *
        (zzExpProd (K.image (fun k ↦ s(j, k))) (γ / 2) * M *
          zzExpProd (K.image (fun k ↦ s(j, k))) (-(γ / 2)))).trace =
      (initialState V * (dephaseOp j γ)^[K.card] M).trace := by
  induction K using Finset.induction generalizing M with
  | empty => simp
  | insert k K' hk ih =>
    have hkS : k ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self k K')
    have hdisj' : Disjoint S K' := hdisj.mono_right (Finset.subset_insert k K')
    have himg : s(j, k) ∉ K'.image (fun k' ↦ s(j, k')) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro k' hk' heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hkk'⟩ | ⟨hjk, _⟩
      · exact hk (hkk' ▸ hk')
      · exact hkS (hjk ▸ hj)
    rw [Finset.image_insert, Finset.card_insert_of_notMem hk,
      zzExpProd_insert himg (γ / 2), zzExpProd_insert himg (-(γ / 2))]
    have hcomm_neg : Commute
        (NormedSpace.exp ((-Complex.I * ((-(γ / 2) : ℝ) : ℂ)) • zzOpSym2 s(j, k)))
        (zzExpProd (K'.image (fun k' ↦ s(j, k'))) (-(γ / 2))) := by
      rw [← zzExpProd_singleton]; exact zzExpProd_comm _ _ _ _
    have hneg_ang : (-Complex.I * ((-(γ / 2) : ℝ) : ℂ)) = Complex.I * ((γ / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hrearr :
        NormedSpace.exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • zzOpSym2 s(j, k)) *
            zzExpProd (K'.image (fun k' ↦ s(j, k'))) (γ / 2) * M *
          (NormedSpace.exp ((-Complex.I * ((-(γ / 2) : ℝ) : ℂ)) • zzOpSym2 s(j, k)) *
            zzExpProd (K'.image (fun k' ↦ s(j, k'))) (-(γ / 2))) =
        NormedSpace.exp ((-Complex.I * ((γ / 2 : ℝ) : ℂ)) • (sigmaZ j * sigmaZ k)) *
          (zzExpProd (K'.image (fun k' ↦ s(j, k'))) (γ / 2) * M *
            zzExpProd (K'.image (fun k' ↦ s(j, k'))) (-(γ / 2))) *
          NormedSpace.exp ((Complex.I * ((γ / 2 : ℝ) : ℂ)) • (sigmaZ j * sigmaZ k)) := by
      rw [hcomm_neg.eq, hneg_ang, zzOpSym2_mk]
      simp only [Matrix.mul_assoc]
    have hacts_inner : ActsOn (S ∪ K')
        (zzExpProd (K'.image (fun k' ↦ s(j, k'))) (γ / 2) * M *
          zzExpProd (K'.image (fun k' ↦ s(j, k'))) (-(γ / 2))) :=
      (((actsOn_zzExpProd_star hj hdisj' (γ / 2)).mul (hS.mono Finset.subset_union_left)).mul
        (actsOn_zzExpProd_star hj hdisj' (-(γ / 2))))
    have hk_not : k ∉ S ∪ K' := by simp [hkS, hk]
    rw [hrearr, trace_initialState_crossover_single hacts_inner (Finset.mem_union_left K' hj)
      hk_not γ]
    rw [dephaseOp_mul_of_commute_right (commute_sigmaZ_zzExpProd j _ (-(γ / 2))) γ,
      dephaseOp_mul_of_commute_left (commute_sigmaZ_zzExpProd j _ (γ / 2)) γ]
    rw [ih (hS.dephaseOp hj γ) hdisj', Function.iterate_succ_apply]

end DephasingChannel

end Papers.arxiv_2101_05513

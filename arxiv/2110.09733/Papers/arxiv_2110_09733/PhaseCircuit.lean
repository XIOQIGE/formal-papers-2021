module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import CslibFrontier.Foundations.Quantum.Measurement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase-Oracle Query Circuit Algebra and Abstract Grover Amplitude Amplification

Provides clean compositional primitives used to construct the amplified subspace-state cloner in
`AaronsonChristiano.lean`:

* `runCircuit` and `IsPhaseCircuit T F`: closure under constants (`0` queries), single oracle
  queries (`1` query), composition (`T₁ + T₂` queries), inversion (`T` queries), iteration
  (`j * T` queries), and promotion of `runValue phaseStep` algorithms.
* Elementary unitaries on `EuclideanSpace ℂ α`: basis permutations `permUnitary`, diagonal sign
  flips `diagSignUnitary`, single-qubit Hadamard `hadamardBit`, real-vector Householder state
  preparation `exists_unitary_ket_eq_of_real`, and tensor-factor lifting `liftLeftUnitary`.
* Exact 2D Grover amplitude amplification (`grover_iterate_plane`, `grover_boost_ge_half`).
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum
open scoped BigOperators

/-! ### Phase-oracle query circuit algebra -/

/-- Execute `T` alternating `phaseStep` oracle queries and oracle-independent unitaries `U`,
starting with `U 0` before the first query. -/
noncomputable def runCircuit {ι W : Type*} [Fintype ι] [Fintype W]
    (U : ℕ → ValueState ι Bool W ≃ₗᵢ[ℂ] ValueState ι Bool W)
    (x : ι → Bool) : ℕ → ValueState ι Bool W ≃ₗᵢ[ℂ] ValueState ι Bool W
  | 0 => U 0
  | T + 1 => (runCircuit U x T).trans ((valueOracle phaseStep x).trans (U (T + 1)))

theorem runCircuit_eq_runValue {ι W : Type*} [Fintype ι] [Fintype W]
    (U : ℕ → ValueState ι Bool W ≃ₗᵢ[ℂ] ValueState ι Bool W)
    (x : ι → Bool) (T : ℕ) (ψ : ValueState ι Bool W) :
    runCircuit U x T ψ = runValue phaseStep (fun t => (U t).toLinearIsometry) ψ x T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    change U (T + 1) (valueOracle phaseStep x (runCircuit U x T ψ)) =
      U (T + 1) (valueOracle phaseStep x
        (runValue phaseStep (fun t => (U t).toLinearIsometry) ψ x T))
    rw [ih]

/-- A family of unitaries `F : (ι → Bool) → S ≃ₗᵢ[ℂ] S` is realizable by a `T`-query `phaseStep`
circuit if `F x = runCircuit U x T` for some oracle-independent sequence of unitaries `U`. -/
def IsPhaseCircuit {ι W : Type*} [Fintype ι] [Fintype W] (T : ℕ)
    (F : (ι → Bool) → ValueState ι Bool W ≃ₗᵢ[ℂ] ValueState ι Bool W) : Prop :=
  ∃ U : ℕ → ValueState ι Bool W ≃ₗᵢ[ℂ] ValueState ι Bool W,
    ∀ x, F x = runCircuit U x T

theorem isPhaseCircuit_mk {ι W : Type*} [Fintype ι] [Fintype W] {T : ℕ}
    {F : (ι → Bool) → ValueState ι Bool W ≃ₗᵢ[ℂ] ValueState ι Bool W}
    (U : ℕ → ValueState ι Bool W ≃ₗᵢ[ℂ] ValueState ι Bool W)
    (h : ∀ x, F x = runCircuit U x T) :
    IsPhaseCircuit T F :=
  ⟨U, h⟩

theorem isPhaseCircuit_exists_runValue {ι W : Type*} [Fintype ι] [Fintype W] {T : ℕ}
    {F : (ι → Bool) → ValueState ι Bool W ≃ₗᵢ[ℂ] ValueState ι Bool W}
    (h : IsPhaseCircuit T F) :
    ∃ U : ℕ → ValueState ι Bool W →ₗᵢ[ℂ] ValueState ι Bool W,
      ∀ x ψ, F x ψ = runValue phaseStep U ψ x T := by
  rcases h with ⟨U, hU⟩
  exact ⟨fun t => (U t).toLinearIsometry, fun x ψ => by rw [hU x, runCircuit_eq_runValue]⟩

theorem isPhaseCircuit_const {ι W : Type*} [Fintype ι] [Fintype W]
    (V : ValueState ι Bool W ≃ₗᵢ[ℂ] ValueState ι Bool W) :
    IsPhaseCircuit 0 (fun _ => V) :=
  ⟨fun _ => V, fun _ => rfl⟩

theorem isPhaseCircuit_oracle {ι W : Type*} [Fintype ι] [Fintype W] :
    IsPhaseCircuit (ι := ι) (W := W) 1 (fun x => valueOracle phaseStep x) := by
  refine ⟨fun _ => LinearIsometryEquiv.refl ℂ _, fun x => ?_⟩
  ext ψ p
  rfl

theorem isPhaseCircuit_trans {ι W : Type*} [Fintype ι] [Fintype W] {T₁ T₂ : ℕ}
    {F₁ F₂ : (ι → Bool) → ValueState ι Bool W ≃ₗᵢ[ℂ] ValueState ι Bool W}
    (h₁ : IsPhaseCircuit T₁ F₁) (h₂ : IsPhaseCircuit T₂ F₂) :
    IsPhaseCircuit (T₁ + T₂) (fun x => (F₁ x).trans (F₂ x)) := by
  rcases h₁ with ⟨U₁, hU₁⟩
  rcases h₂ with ⟨U₂, hU₂⟩
  let U : ℕ → ValueState ι Bool W ≃ₗᵢ[ℂ] ValueState ι Bool W := fun t =>
    if t < T₁ then U₁ t
    else if t = T₁ then (U₁ T₁).trans (U₂ 0)
    else U₂ (t - T₁)
  refine ⟨U, fun x => ?_⟩
  have hprefix : ∀ t ≤ T₁,
      runCircuit U x t =
        if t = T₁ then (runCircuit U₁ x T₁).trans (U₂ 0) else runCircuit U₁ x t := by
    intro t ht
    induction t with
    | zero =>
      by_cases h0 : T₁ = 0
      · subst h0; simp [runCircuit, U]
      · have hlt : 0 < T₁ := Nat.pos_of_ne_zero h0
        simp [runCircuit, U, hlt, Ne.symm h0]
    | succ t ih =>
      have hlt : t < T₁ := by omega
      have ih' := ih hlt.le
      simp only [hlt.ne, ↓reduceIte] at ih'
      by_cases heq : t + 1 = T₁
      · subst heq
        simp only [↓reduceIte]
        ext ψ p
        change (U (t + 1) (valueOracle phaseStep x (runCircuit U x t ψ))).ofLp p =
          (U₂ 0 (U₁ (t + 1) (valueOracle phaseStep x (runCircuit U₁ x t ψ)))).ofLp p
        rw [ih']
        simp [U]
      · have hlt2 : t + 1 < T₁ := by omega
        simp only [hlt2.ne, ↓reduceIte]
        ext ψ p
        change (U (t + 1) (valueOracle phaseStep x (runCircuit U x t ψ))).ofLp p =
          (U₁ (t + 1) (valueOracle phaseStep x (runCircuit U₁ x t ψ))).ofLp p
        rw [ih']
        simp [U, hlt2]
  have hmain : ∀ k, (runCircuit U₁ x T₁).trans (runCircuit U₂ x k) = runCircuit U x (T₁ + k) := by
    intro k
    induction k with
    | zero =>
      have hp := hprefix T₁ le_rfl
      simpa [runCircuit] using hp.symm
    | succ k ih =>
      ext ψ p
      change (U₂ (k + 1) (valueOracle phaseStep x
          (((runCircuit U₁ x T₁).trans (runCircuit U₂ x k)) ψ))).ofLp p =
        (U (T₁ + k + 1) (valueOracle phaseStep x (runCircuit U x (T₁ + k) ψ))).ofLp p
      rw [ih]
      have h1 : ¬ (T₁ + k + 1 < T₁) := by omega
      have h2 : T₁ + k + 1 ≠ T₁ := by omega
      have hsub : T₁ + k + 1 - T₁ = k + 1 := by omega
      simp [U, h1, h2, hsub]
  dsimp only
  rw [hU₁ x, hU₂ x, hmain T₂]

theorem phaseStep_involutive (b : Bool) (φ : EuclideanSpace ℂ Bool) :
    phaseStep b (phaseStep b φ) = φ := by
  ext v
  simp only [phaseStep_apply]
  cases v <;> cases b <;> simp

theorem valueOracle_phaseStep_symm {ι W : Type*} [Fintype ι] [Fintype W] (x : ι → Bool) :
    (valueOracle (W := W) phaseStep x).symm = valueOracle phaseStep x := by
  apply LinearIsometryEquiv.ext
  intro ψ
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext ⟨i, v, w⟩
  change ψ.ofLp (i, v, w) = (valueOracle phaseStep x (valueOracle phaseStep x ψ)).ofLp (i, v, w)
  rw [valueOracle_apply]
  have hinner : (WithLp.toLp 2 fun v' => (valueOracle phaseStep x ψ).ofLp (i, v', w)) =
      phaseStep (x i) (WithLp.toLp 2 fun v' => ψ.ofLp (i, v', w)) := by
    ext v'; exact valueOracle_apply phaseStep x ψ i v' w
  rw [hinner, phaseStep_involutive]

theorem isPhaseCircuit_symm {ι W : Type*} [Fintype ι] [Fintype W] {T : ℕ}
    {F : (ι → Bool) → ValueState ι Bool W ≃ₗᵢ[ℂ] ValueState ι Bool W}
    (h : IsPhaseCircuit T F) :
    IsPhaseCircuit T (fun x => (F x).symm) := by
  rcases h with ⟨U, hU⟩
  have hsymm : ∀ n, IsPhaseCircuit n (fun x => (runCircuit U x n).symm) := by
    intro n
    induction n with
    | zero => exact isPhaseCircuit_const (U 0).symm
    | succ n ih =>
      have h1 : IsPhaseCircuit (0 + 1)
          (fun x => (U (n + 1)).symm.trans (valueOracle phaseStep x)) :=
        isPhaseCircuit_trans (isPhaseCircuit_const (U (n + 1)).symm) isPhaseCircuit_oracle
      have h2 := isPhaseCircuit_trans h1 ih
      rw [zero_add, add_comm] at h2
      rcases h2 with ⟨U', hU'⟩
      refine ⟨U', fun x => ?_⟩
      rw [← hU' x]
      apply LinearIsometryEquiv.ext
      intro ψ
      change (runCircuit U x (n + 1)).symm ψ =
        (runCircuit U x n).symm (valueOracle phaseStep x ((U (n + 1)).symm ψ))
      rw [LinearIsometryEquiv.symm_apply_eq]
      change ψ = U (n + 1) (valueOracle phaseStep x
        (runCircuit U x n ((runCircuit U x n).symm
          (valueOracle phaseStep x ((U (n + 1)).symm ψ)))))
      rw [LinearIsometryEquiv.apply_symm_apply]
      have hvo : valueOracle phaseStep x (valueOracle phaseStep x ((U (n + 1)).symm ψ)) =
          (U (n + 1)).symm ψ := by
        have hs := valueOracle_phaseStep_symm (W := W) x
        calc valueOracle phaseStep x (valueOracle phaseStep x ((U (n + 1)).symm ψ))
            = valueOracle phaseStep x ((valueOracle phaseStep x).symm ((U (n + 1)).symm ψ)) := by
              rw [hs]
          _ = (U (n + 1)).symm ψ := LinearIsometryEquiv.apply_symm_apply _ _
      rw [hvo, LinearIsometryEquiv.apply_symm_apply]
  rcases hsymm T with ⟨U', hU'⟩
  exact ⟨U', fun x => by dsimp only; rw [hU x]; exact hU' x⟩

/-- `j`-fold composition of a unitary equivalence `e : E ≃ₗᵢ[ℂ] E`. -/
noncomputable def iterateEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : E ≃ₗᵢ[ℂ] E) : ℕ → (E ≃ₗᵢ[ℂ] E)
  | 0 => LinearIsometryEquiv.refl ℂ E
  | j + 1 => (iterateEquiv e j).trans e

theorem iterateEquiv_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : E ≃ₗᵢ[ℂ] E) (ψ : E) : iterateEquiv e 0 ψ = ψ := by rfl

theorem iterateEquiv_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : E ≃ₗᵢ[ℂ] E) (j : ℕ) (ψ : E) :
    iterateEquiv e (j + 1) ψ = e (iterateEquiv e j ψ) := by rfl

theorem isPhaseCircuit_iterate {ι W : Type*} [Fintype ι] [Fintype W] {T : ℕ}
    {F : (ι → Bool) → ValueState ι Bool W ≃ₗᵢ[ℂ] ValueState ι Bool W}
    (h : IsPhaseCircuit T F) (j : ℕ) :
    IsPhaseCircuit (j * T) (fun x => iterateEquiv (F x) j) := by
  induction j with
  | zero =>
    rw [zero_mul]
    exact isPhaseCircuit_const (LinearIsometryEquiv.refl ℂ _)
  | succ j ih =>
    rw [Nat.succ_mul]
    exact isPhaseCircuit_trans ih h

/-- Every linear isometry on a finite-dimensional `EuclideanSpace ℂ α` is a unitary equivalence. -/
noncomputable def linearIsometryToEquiv {α : Type*} [Fintype α]
    (f : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  LinearIsometryEquiv.ofSurjective f (LinearMap.injective_iff_surjective.mp f.injective)

@[simp] theorem linearIsometryToEquiv_apply {α : Type*} [Fintype α]
    (f : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ α) :
    linearIsometryToEquiv f ψ = f ψ := by rfl

theorem isPhaseCircuit_of_runValue {ι W : Type*} [Fintype ι] [Fintype W]
    (U : ℕ → ValueState ι Bool W →ₗᵢ[ℂ] ValueState ι Bool W) (T : ℕ) :
    ∃ F : (ι → Bool) → ValueState ι Bool W ≃ₗᵢ[ℂ] ValueState ι Bool W,
      IsPhaseCircuit T F ∧ ∀ x ψ, F x ψ = runValue phaseStep U ψ x T := by
  let Ueq : ℕ → ValueState ι Bool W ≃ₗᵢ[ℂ] ValueState ι Bool W :=
    fun t => linearIsometryToEquiv (U t)
  refine ⟨fun x => runCircuit Ueq x T, ⟨Ueq, fun _ => rfl⟩, fun x ψ => ?_⟩
  rw [runCircuit_eq_runValue]
  induction T with
  | zero => rfl
  | succ T ih =>
    change U (T + 1) (valueOracle phaseStep x _) = U (T + 1) (valueOracle phaseStep x _)
    rw [ih]

/-! ### Elementary unitaries on `EuclideanSpace ℂ α` -/

/-- Basis permutation unitary `|a⟩ ↦ |e a⟩` on `EuclideanSpace ℂ α`. -/
noncomputable def permUnitary {α : Type*} [Fintype α] (e : α ≃ α) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α where
  toFun ψ := WithLp.toLp 2 fun a => ψ.ofLp (e.symm a)
  invFun ψ := WithLp.toLp 2 fun a => ψ.ofLp (e a)
  left_inv ψ := by ext a; simp
  right_inv ψ := by ext a; simp
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv e.symm (fun a => ‖ψ.ofLp (e.symm a)‖ ^ 2)
      (fun a => ‖ψ.ofLp a‖ ^ 2) (fun _ => rfl)

theorem permUnitary_apply {α : Type*} [Fintype α] (e : α ≃ α)
    (ψ : EuclideanSpace ℂ α) (a : α) :
    (permUnitary e ψ).ofLp a = ψ.ofLp (e.symm a) := by
  simp [permUnitary]

theorem permUnitary_symm_apply {α : Type*} [Fintype α] (e : α ≃ α)
    (ψ : EuclideanSpace ℂ α) (a : α) :
    ((permUnitary e).symm ψ).ofLp a = ψ.ofLp (e a) := by
  rfl

/-- Diagonal sign-flip unitary `|a⟩ ↦ (-1)^{p a} |a⟩`. -/
noncomputable def diagSignUnitary {α : Type*} [Fintype α] (p : α → Bool) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α where
  toFun ψ := WithLp.toLp 2 fun a => (if p a then (-1 : ℂ) else 1) * ψ.ofLp a
  invFun ψ := WithLp.toLp 2 fun a => (if p a then (-1 : ℂ) else 1) * ψ.ofLp a
  left_inv ψ := by
    ext a; change (if p a then (-1 : ℂ) else 1) * ((if p a then (-1 : ℂ) else 1) * ψ.ofLp a) = _
    cases p a <;> simp
  right_inv ψ := by
    ext a; change (if p a then (-1 : ℂ) else 1) * ((if p a then (-1 : ℂ) else 1) * ψ.ofLp a) = _
    cases p a <;> simp
  map_add' _ _ := by
    ext a
    change (if p a then (-1 : ℂ) else 1) * _ = _
    simp only [PiLp.add_apply]; ring
  map_smul' c _ := by
    ext a
    change (if p a then (-1 : ℂ) else 1) * _ = _
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun a _ => ?_
    change ‖(if p a then (-1 : ℂ) else 1) * ψ.ofLp a‖ ^ 2 = ‖ψ.ofLp a‖ ^ 2
    cases p a <;> simp

theorem diagSignUnitary_apply {α : Type*} [Fintype α] (p : α → Bool)
    (ψ : EuclideanSpace ℂ α) (a : α) :
    (diagSignUnitary p ψ).ofLp a = (if p a then (-1 : ℂ) else 1) * ψ.ofLp a := by
  simp [diagSignUnitary]

/-- Negation unitary `-I` on `EuclideanSpace ℂ α`. -/
noncomputable def negUnitary {α : Type*} [Fintype α] :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  diagSignUnitary (fun _ => true)

theorem negUnitary_apply {α : Type*} [Fintype α] (ψ : EuclideanSpace ℂ α) :
    negUnitary ψ = -ψ := by
  ext a; simp [negUnitary, diagSignUnitary_apply]

/-- Lift a unitary `V` on `EuclideanSpace ℂ α` to act on the left factor of
`EuclideanSpace ℂ (α × β)`. -/
noncomputable def liftLeftUnitary {α β : Type*} [Fintype α] [Fintype β]
    (V : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β) where
  toFun ψ := WithLp.toLp 2 fun p => (V (WithLp.toLp 2 fun a => ψ.ofLp (a, p.2))).ofLp p.1
  invFun ψ := WithLp.toLp 2 fun p => (V.symm (WithLp.toLp 2 fun a => ψ.ofLp (a, p.2))).ofLp p.1
  left_inv ψ := by
    ext ⟨a, b⟩
    change (V.symm (WithLp.toLp 2 fun a' =>
      (V (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', b))).ofLp a')).ofLp a = ψ.ofLp (a, b)
    have h : (WithLp.toLp 2 fun a' => (V (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', b))).ofLp a') =
        V (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', b)) := by ext _; rfl
    rw [h, V.symm_apply_apply]
  right_inv ψ := by
    ext ⟨a, b⟩
    change (V (WithLp.toLp 2 fun a' =>
      (V.symm (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', b))).ofLp a')).ofLp a = ψ.ofLp (a, b)
    have h : (WithLp.toLp 2 fun a' => (V.symm (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', b))).ofLp a') =
        V.symm (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', b)) := by ext _; rfl
    rw [h, V.apply_symm_apply]
  map_add' ψ₁ ψ₂ := by
    ext ⟨a, b⟩
    change (V (WithLp.toLp 2 fun a' => (ψ₁ + ψ₂).ofLp (a', b))).ofLp a =
      (V (WithLp.toLp 2 fun a' => ψ₁.ofLp (a', b))).ofLp a +
      (V (WithLp.toLp 2 fun a' => ψ₂.ofLp (a', b))).ofLp a
    have h : (WithLp.toLp 2 fun a' => (ψ₁ + ψ₂).ofLp (a', b)) =
        (WithLp.toLp 2 fun a' => ψ₁.ofLp (a', b)) +
        (WithLp.toLp 2 fun a' => ψ₂.ofLp (a', b)) := by ext _; rfl
    rw [h, map_add]; rfl
  map_smul' c ψ := by
    ext ⟨a, b⟩
    change (V (WithLp.toLp 2 fun a' => (c • ψ).ofLp (a', b))).ofLp a =
      c * (V (WithLp.toLp 2 fun a' => ψ.ofLp (a', b))).ofLp a
    have h : (WithLp.toLp 2 fun a' => (c • ψ).ofLp (a', b)) =
        c • (WithLp.toLp 2 fun a' => ψ.ofLp (a', b)) := by ext _; rfl
    rw [h, map_smul]; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    have h := congrArg (fun r : ℝ => r ^ 2) (V.norm_map (WithLp.toLp 2 fun a => ψ.ofLp (a, b)))
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
    exact h

theorem liftLeftUnitary_apply {α β : Type*} [Fintype α] [Fintype β]
    (V : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (ψ : EuclideanSpace ℂ (α × β)) (a : α) (b : β) :
    (liftLeftUnitary V ψ).ofLp (a, b) = (V (WithLp.toLp 2 fun a' => ψ.ofLp (a', b))).ofLp a := by
  simp [liftLeftUnitary]

/-- Lift a family of unitaries `V : β → (E_α ≃ₗᵢ E_α)` controlled on `β` to `α × β`. -/
noncomputable def ctrlLeftUnitary {α β : Type*} [Fintype α] [Fintype β]
    (V : β → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)) :
    EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β) where
  toFun ψ := WithLp.toLp 2 fun p =>
    (V p.2 (WithLp.toLp 2 fun a => ψ.ofLp (a, p.2))).ofLp p.1
  invFun ψ := WithLp.toLp 2 fun p =>
    ((V p.2).symm (WithLp.toLp 2 fun a => ψ.ofLp (a, p.2))).ofLp p.1
  left_inv ψ := by
    ext ⟨a, b⟩
    change ((V b).symm (WithLp.toLp 2 fun a' =>
      (V b (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', b))).ofLp a')).ofLp a = ψ.ofLp (a, b)
    have h : (WithLp.toLp 2 fun a' => (V b (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', b))).ofLp a') =
        V b (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', b)) := by ext _; rfl
    rw [h, (V b).symm_apply_apply]
  right_inv ψ := by
    ext ⟨a, b⟩
    change (V b (WithLp.toLp 2 fun a' =>
      ((V b).symm (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', b))).ofLp a')).ofLp a = ψ.ofLp (a, b)
    have h : (WithLp.toLp 2 fun a' =>
        ((V b).symm (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', b))).ofLp a') =
        (V b).symm (WithLp.toLp 2 fun a'' => ψ.ofLp (a'', b)) := by ext _; rfl
    rw [h, (V b).apply_symm_apply]
  map_add' ψ₁ ψ₂ := by
    ext ⟨a, b⟩
    change (V b (WithLp.toLp 2 fun a' => (ψ₁ + ψ₂).ofLp (a', b))).ofLp a =
      (V b (WithLp.toLp 2 fun a' => ψ₁.ofLp (a', b))).ofLp a +
      (V b (WithLp.toLp 2 fun a' => ψ₂.ofLp (a', b))).ofLp a
    have h : (WithLp.toLp 2 fun a' => (ψ₁ + ψ₂).ofLp (a', b)) =
        (WithLp.toLp 2 fun a' => ψ₁.ofLp (a', b)) +
        (WithLp.toLp 2 fun a' => ψ₂.ofLp (a', b)) := by ext _; rfl
    rw [h, map_add]; rfl
  map_smul' c ψ := by
    ext ⟨a, b⟩
    change (V b (WithLp.toLp 2 fun a' => (c • ψ).ofLp (a', b))).ofLp a =
      c * (V b (WithLp.toLp 2 fun a' => ψ.ofLp (a', b))).ofLp a
    have h : (WithLp.toLp 2 fun a' => (c • ψ).ofLp (a', b)) =
        c • (WithLp.toLp 2 fun a' => ψ.ofLp (a', b)) := by ext _; rfl
    rw [h, map_smul]; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    have h := congrArg (fun r : ℝ => r ^ 2) ((V b).norm_map (WithLp.toLp 2 fun a => ψ.ofLp (a, b)))
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
    exact h

theorem ctrlLeftUnitary_apply {α β : Type*} [Fintype α] [Fintype β]
    (V : β → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (ψ : EuclideanSpace ℂ (α × β)) (a : α) (b : β) :
    (ctrlLeftUnitary V ψ).ofLp (a, b) = (V b (WithLp.toLp 2 fun a' => ψ.ofLp (a', b))).ofLp a := by
  simp [ctrlLeftUnitary]

/-- Single-qubit Hadamard gate on `EuclideanSpace ℂ Bool`. -/
noncomputable def hadamardBit : EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool where
  toFun φ := WithLp.toLp 2 fun b =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (φ.ofLp false + (if b then (-1 : ℂ) else 1) * φ.ofLp true)
  invFun φ := WithLp.toLp 2 fun b =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (φ.ofLp false + (if b then (-1 : ℂ) else 1) * φ.ofLp true)
  left_inv φ := by
    ext b
    have h2 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * 2 = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
      have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
      rw [this, Complex.ofReal_one]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
      linear_combination (φ.ofLp false) * h2
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
      linear_combination (φ.ofLp true) * h2
  right_inv φ := by
    ext b
    have h2 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * 2 = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
      have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
      rw [this, Complex.ofReal_one]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
      linear_combination (φ.ofLp false) * h2
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
      linear_combination (φ.ofLp true) * h2
  map_add' _ _ := by ext b; cases b <;> simp only [PiLp.add_apply] <;> ring
  map_smul' c _ := by
    ext b; cases b <;> simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring
  norm_map' φ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_bool, Fintype.sum_bool]
    change ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (φ.ofLp false + (-1 : ℂ) * φ.ofLp true)‖ ^ 2 +
        ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (φ.ofLp false + 1 * φ.ofLp true)‖ ^ 2 =
      ‖φ.ofLp true‖ ^ 2 + ‖φ.ofLp false‖ ^ 2
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
    have hc : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hc, neg_one_mul, one_mul]
    have hpar := parallelogram_law_with_norm (𝕜 := ℂ) (φ.ofLp false) (φ.ofLp true)
    have hsub : φ.ofLp false + -φ.ofLp true = φ.ofLp false - φ.ofLp true := by ring
    rw [hsub]
    linarith

/-- Conjugating `phaseStep b` by `hadamardBit` yields the exact bit-XOR gate `|v⟩ ↦ |v ^^ b⟩`. -/
theorem hadamardBit_phaseStep_hadamardBit (b : Bool) (φ : EuclideanSpace ℂ Bool) (v : Bool) :
    (hadamardBit (phaseStep b (hadamardBit φ))).ofLp v = φ.ofLp (xor v b) := by
  have h2 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * 2 = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
    have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [this, Complex.ofReal_one]
  cases b <;> cases v <;>
    simp only [hadamardBit, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, phaseStep_apply, Bool.and_false, Bool.and_true, Bool.xor_false,
      Bool.xor_true, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
  · linear_combination (φ.ofLp false) * h2
  · linear_combination (φ.ofLp true) * h2
  · linear_combination (φ.ofLp true) * h2
  · linear_combination (φ.ofLp false) * h2

/-- Householder state preparation: for any unit vector `u` with real amplitudes
(`∀ a, (u a).im = 0`) and any basis element `a₀ : α`, there is a unitary `U` mapping `ket a₀`
to `u`. -/
theorem exists_unitary_ket_eq_of_real {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (u : EuclideanSpace ℂ α) (hu : ‖u‖ = 1) (hreal : ∀ a, (u.ofLp a).im = 0) :
    ∃ U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α, U (ket a₀) = u := by
  by_cases heq : u = ket a₀
  · exact ⟨LinearIsometryEquiv.refl ℂ _, heq.symm⟩
  set v : EuclideanSpace ℂ α := ket a₀ - u
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
  have hv_pos : (0 : ℝ) < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  let c : ℂ := ((2 / ‖v‖ ^ 2 : ℝ) : ℂ)
  let H : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α :=
    { toFun := fun ψ => ψ - (c * inner ℂ v ψ) • v
      map_add' := fun ψ₁ ψ₂ => by
        rw [inner_add_right, mul_add, add_smul]; abel
      map_smul' := fun r ψ => by
        simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
        congr 2; ring }
  have hvv : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
    simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using h
  have hc_mul : c * ((‖v‖ ^ 2 : ℝ) : ℂ) = 2 := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hv_pos.ne', Complex.ofReal_ofNat]
  have hHv_self : ∀ ψ, H (H ψ) = ψ := by
    intro ψ
    dsimp only [H, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_sub_right, inner_smul_right, hvv]
    have hcoeff : c * (inner ℂ v ψ - c * inner ℂ v ψ * ((‖v‖ ^ 2 : ℝ) : ℂ)) =
        -(c * inner ℂ v ψ) := by
      linear_combination -(c * inner ℂ v ψ) * hc_mul
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hH_norm : ∀ ψ, ‖H ψ‖ = ‖ψ‖ := by
    intro ψ
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (H ψ)
    have hL : inner ℂ (H ψ) (H ψ) = inner ℂ ψ ψ := by
      dsimp only [H, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, hvv]
      have hc_star : starRingEnd ℂ c = c := Complex.conj_ofReal _
      have hconj : inner ℂ ψ v = starRingEnd ℂ (inner ℂ v ψ) := (inner_conj_symm ψ v).symm
      rw [map_mul, hc_star, hconj]
      linear_combination (c * inner ℂ v ψ * starRingEnd ℂ (inner ℂ v ψ)) * hc_mul
    rw [hL, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
    exact_mod_cast h.symm
  let U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
    { toLinearMap := H
      invFun := H
      left_inv := hHv_self
      right_inv := hHv_self
      norm_map' := hH_norm }
  refine ⟨U, ?_⟩
  change ket a₀ - (c * inner ℂ v (ket a₀)) • v = u
  have him : (inner ℂ u (ket a₀)).im = 0 := by
    rw [PiLp.inner_apply, sum_eq_single a₀]
    · simp only [ket_apply, ↓reduceIte, RCLike.inner_apply', mul_one, Complex.conj_im, hreal a₀,
        neg_zero]
    · intro a _ ha; simp [ket_apply, ha]
    · intro h; exact absurd (mem_univ a₀) h
  have hre_symm : inner ℂ (ket a₀) u = inner ℂ u (ket a₀) := by
    have hconj : inner ℂ (ket a₀) u = starRingEnd ℂ (inner ℂ u (ket a₀)) :=
      (inner_conj_symm (ket a₀) u).symm
    rw [hconj]
    exact Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im, him, neg_zero])
  have hv_sq : ((‖v‖ ^ 2 : ℝ) : ℂ) = 2 * inner ℂ v (ket a₀) := by
    rw [← hvv]
    dsimp only [v]
    have hk1 : inner ℂ (ket a₀) (ket a₀) = 1 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_ket]; simp
    have hu1 : inner ℂ u u = 1 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hu]; simp
    rw [inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right, hk1, hu1, hre_symm]
    ring
  have h1 : c * inner ℂ v (ket a₀) = 1 := by
    have hne : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv_pos.ne'
    dsimp only [c]
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, hv_sq]
    field_simp [show inner ℂ v (ket a₀) ≠ 0 by
      intro hz; rw [hz, mul_zero] at hv_sq; exact hne hv_sq]
  rw [h1, one_smul]
  dsimp only [v]
  abel

/-! ### Abstract 2D Grover amplitude amplification -/

/-- Exact 2D Grover rotation formula for an abstract reflection pair `(R_good, R_init)` around
an orthogonal projection `P` and initial state `α` with `‖α‖ = 1` and `0 < ‖P α‖² < 1`. -/
theorem grover_iterate_plane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : E →ₗ[ℂ] E) (hP_idem : ∀ x, P (P x) = P x)
    (hP_sa : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (R_good R_alpha : E ≃ₗᵢ[ℂ] E)
    (α : E) (hα : ‖α‖ = 1)
    {p₀ : ℝ} (hp₀ : ‖P α‖ ^ 2 = p₀) (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < 1)
    (hRg_good : R_good (P α) = -P α)
    (hRg_bad : R_good (α - P α) = α - P α)
    (hRa_alpha : R_alpha α = -α)
    (hRa_orth : ∀ ψ, inner ℂ α ψ = 0 → R_alpha ψ = ψ)
    (Q : E ≃ₗᵢ[ℂ] E) (hQ : ∀ ψ, Q ψ = -(R_alpha (R_good ψ)))
    (j : ℕ) :
    ‖P (iterateEquiv Q j α)‖ ^ 2 =
      Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt p₀)) ^ 2 := by
  set θ : ℝ := Real.arcsin (Real.sqrt p₀)
  set g : E := (((Real.sqrt p₀)⁻¹ : ℝ) : ℂ) • P α
  set b : E := (((Real.sqrt (1 - p₀))⁻¹ : ℝ) : ℂ) • (α - P α)
  have hsp_pos : 0 < Real.sqrt p₀ := Real.sqrt_pos.mpr hp₀_pos
  have hsq1_pos : 0 < Real.sqrt (1 - p₀) := Real.sqrt_pos.mpr (by linarith)
  have horth_gb : inner ℂ (P α) (α - P α) = 0 := by
    rw [inner_sub_right, ← hP_sa, hP_idem, sub_self]
  have hbad_sq : ‖α - P α‖ ^ 2 = 1 - p₀ := by
    have h := norm_add_sq (𝕜 := ℂ) (P α) (α - P α)
    rw [add_sub_cancel, hα, one_pow, hp₀, horth_gb, RCLike.zero_re, mul_zero, add_zero] at h
    linarith
  have hgnorm : ‖g‖ = 1 := by
    dsimp only [g]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsp_pos)]
    have hPa : ‖P α‖ = Real.sqrt p₀ := by rw [← hp₀, Real.sqrt_sq (norm_nonneg _)]
    rw [hPa, inv_mul_cancel₀ hsp_pos.ne']
  have hbnorm : ‖b‖ = 1 := by
    dsimp only [b]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq1_pos)]
    have hba : ‖α - P α‖ = Real.sqrt (1 - p₀) := by rw [← hbad_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hba, inv_mul_cancel₀ hsq1_pos.ne']
  have hgb_orth : inner ℂ g b = 0 := by
    dsimp only [g, b]
    rw [inner_smul_left, inner_smul_right, horth_gb, mul_zero, mul_zero]
  have hsin : Real.sin θ = Real.sqrt p₀ :=
    Real.sin_arcsin (by linarith [hsp_pos]) (Real.sqrt_le_one.mpr hp₀_lt.le)
  have hcos : Real.cos θ = Real.sqrt (1 - p₀) := by
    rw [Real.cos_arcsin, Real.sq_sqrt hp₀_pos.le]
  have hα_eq : α = ((Real.sin θ : ℝ) : ℂ) • g + ((Real.cos θ : ℝ) : ℂ) • b := by
    dsimp only [g, b]
    rw [hsin, hcos, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hsp_pos.ne', mul_inv_cancel₀ hsq1_pos.ne', Complex.ofReal_one, one_smul,
      one_smul, add_sub_cancel]
  have hRg_g : R_good g = -g := by
    dsimp only [g]; rw [map_smul, hRg_good, smul_neg]
  have hRg_b : R_good b = b := by
    dsimp only [b]; rw [map_smul, hRg_bad]
  have hRa_formula : ∀ ψ : E, -R_alpha ψ = (2 * inner ℂ α ψ) • α - ψ := by
    intro ψ
    set ψ_perp : E := ψ - inner ℂ α ψ • α
    have horth : inner ℂ α ψ_perp = 0 := by
      dsimp only [ψ_perp]
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hα]
      simp
    have hdecomp : ψ = inner ℂ α ψ • α + ψ_perp := by dsimp only [ψ_perp]; abel
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, hRa_alpha, hRa_orth ψ_perp horth]
    dsimp only [ψ_perp]
    rw [smul_neg, neg_add, neg_neg]
    module
  have hQ_step : ∀ s c : ℝ,
      Q (((s : ℝ) : ℂ) • g + ((c : ℝ) : ℂ) • b) =
        (((s * Real.cos (2 * θ) + c * Real.sin (2 * θ) : ℝ) : ℂ)) • g +
        (((c * Real.cos (2 * θ) - s * Real.sin (2 * θ) : ℝ) : ℂ)) • b := by
    intro s c
    rw [hQ, hRa_formula, map_add, R_good.map_smul ((s : ℝ) : ℂ) g, R_good.map_smul ((c : ℝ) : ℂ) b,
      hRg_g, hRg_b, smul_neg]
    have hgg : inner ℂ g g = 1 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hgnorm]; simp
    have hbb : inner ℂ b b = 1 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hbnorm]; simp
    have hbg : inner ℂ b g = 0 := by rw [← inner_conj_symm, hgb_orth, map_zero]
    have hinner : inner ℂ α (-((s : ℂ) • g) + (c : ℂ) • b) =
        (((c * Real.cos θ - s * Real.sin θ : ℝ) : ℂ)) := by
      have h11 : inner ℂ (((Real.sin θ : ℝ) : ℂ) • g) (-((s : ℂ) • g)) =
          -((Real.sin θ : ℂ) * (s : ℂ)) := by
        rw [inner_neg_right, inner_smul_left g, inner_smul_right g g, hgg,
          Complex.conj_ofReal, mul_one]
      have h12 : inner ℂ (((Real.sin θ : ℝ) : ℂ) • g) ((c : ℂ) • b) = 0 := by
        rw [inner_smul_left g, inner_smul_right g b, hgb_orth, mul_zero, mul_zero]
      have h21 : inner ℂ (((Real.cos θ : ℝ) : ℂ) • b) (-((s : ℂ) • g)) = 0 := by
        rw [inner_neg_right, inner_smul_left b, inner_smul_right b g, hbg,
          mul_zero, mul_zero, neg_zero]
      have h22 : inner ℂ (((Real.cos θ : ℝ) : ℂ) • b) ((c : ℂ) • b) =
          (Real.cos θ : ℂ) * (c : ℂ) := by
        rw [inner_smul_left b, inner_smul_right b b, hbb, Complex.conj_ofReal, mul_one]
      conv_lhs => rw [hα_eq]
      rw [inner_add_left, inner_add_right, inner_add_right, h11, h12, h21, h22]
      push_cast; ring
    rw [hinner, hα_eq]
    have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    have hcos2' : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      linarith [Real.cos_two_mul' θ, Real.sin_sq_add_cos_sq θ]
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have h1 : (2 * ((c * Real.cos θ - s * Real.sin θ : ℝ) : ℂ) * (Real.sin θ : ℂ) + (s : ℂ)) =
        ((s * Real.cos (2 * θ) + c * Real.sin (2 * θ) : ℝ) : ℂ) := by
      rw [hcos2', hsin2]; push_cast; ring
    have h2 : (2 * ((c * Real.cos θ - s * Real.sin θ : ℝ) : ℂ) * (Real.cos θ : ℂ) - (c : ℂ)) =
        ((c * Real.cos (2 * θ) - s * Real.sin (2 * θ) : ℝ) : ℂ) := by
      rw [hcos2, hsin2]; push_cast; ring
    rw [smul_add, smul_smul, smul_smul, ← h1, ← h2]
    module
  have hind : ∀ k : ℕ, iterateEquiv Q k α =
      (((Real.sin ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ)) • g +
      (((Real.cos ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ)) • b := by
    intro k
    induction k with
    | zero =>
      rw [iterateEquiv_zero]
      simpa using hα_eq
    | succ k ih =>
      rw [iterateEquiv_succ, ih, hQ_step]
      have harg : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = (2 * (k : ℝ) + 1) * θ + 2 * θ := by
        push_cast; ring
      rw [harg, Real.sin_add, Real.cos_add]
  have hPg : P g = g := by dsimp only [g]; rw [map_smul, hP_idem]
  have hPb : P b = 0 := by dsimp only [b]; rw [map_smul, map_sub, hP_idem, sub_self, smul_zero]
  rw [hind j, map_add, P.map_smul _ g, P.map_smul _ b, hPg, hPb, smul_zero, add_zero, norm_smul,
    hgnorm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Choice of `j = ⌊π / (4 * arcsin √p₀)⌋₊` boosts `p₀ ∈ [ε, 1/2)` to success probability `≥ 1/2`
with `j ≤ 1 / √ε`. -/
theorem grover_boost_ge_half {ε p₀ : ℝ} (hε : 0 < ε) (hεp : ε ≤ p₀) (hp₀_lt : p₀ < 1 / 2) :
    let θ := Real.arcsin (Real.sqrt p₀)
    let j := ⌊Real.pi / (4 * θ)⌋₊
    (1 / 2 : ℝ) ≤ Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 ∧ (j : ℝ) ≤ 1 / Real.sqrt ε := by
  intro θ j
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le hε hεp
  have hsp_pos : 0 < Real.sqrt p₀ := Real.sqrt_pos.mpr hp₀_pos
  have hsp_lt : Real.sqrt p₀ < Real.sqrt (1 / 2) := Real.sqrt_lt_sqrt hp₀_pos.le hp₀_lt
  have hsin_pi4 : Real.sin (Real.pi / 4) = Real.sqrt (1 / 2) := by
    rw [Real.sin_pi_div_four, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [div_eq_div_iff (by norm_num) hs2, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    have h := Real.arcsin_lt_arcsin (show (-1 : ℝ) ≤ 0 by norm_num) hsp_pos
      (Real.sqrt_le_one.mpr (by linarith))
    rwa [Real.arcsin_zero] at h
  have hθ_lt : θ < Real.pi / 4 := by
    dsimp only [θ]
    have hpi4 : Real.arcsin (Real.sin (Real.pi / 4)) = Real.pi / 4 :=
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [← hpi4, hsin_pi4]
    exact Real.arcsin_lt_arcsin (by linarith) hsp_lt (Real.sqrt_le_one.mpr (by norm_num))
  have hθ_ge_sq : Real.sqrt p₀ ≤ θ := by
    have hsin_eq : Real.sin θ = Real.sqrt p₀ :=
      Real.sin_arcsin (by linarith) (Real.sqrt_le_one.mpr (by linarith))
    rw [← hsin_eq]
    exact Real.sin_le hθ_pos.le
  have hdiv_nn : 0 ≤ Real.pi / (4 * θ) := div_nonneg Real.pi_pos.le (by positivity)
  have hj_le : (j : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le hdiv_nn
  have hj_gt : Real.pi / (4 * θ) - 1 < (j : ℝ) := by
    have := Nat.lt_floor_add_one (Real.pi / (4 * θ)); linarith
  have hlo : Real.pi / 4 < (2 * (j : ℝ) + 1) * θ := by
    have hmul : (Real.pi / (4 * θ) - 1) * (2 * θ) < (j : ℝ) * (2 * θ) :=
      mul_lt_mul_of_pos_right hj_gt (by positivity)
    have hsimp : (Real.pi / (4 * θ) - 1) * (2 * θ) = Real.pi / 2 - 2 * θ := by
      field_simp [hθ_pos.ne']; ring
    linarith
  have hhi : (2 * (j : ℝ) + 1) * θ < 3 * Real.pi / 4 := by
    have hmul : (j : ℝ) * (2 * θ) ≤ (Real.pi / (4 * θ)) * (2 * θ) :=
      mul_le_mul_of_nonneg_right hj_le (by positivity)
    have hsimp : (Real.pi / (4 * θ)) * (2 * θ) = Real.pi / 2 := by
      field_simp [hθ_pos.ne']; ring
    linarith
  set φ := (2 * (j : ℝ) + 1) * θ
  have hsin_ge : Real.sqrt (1 / 2) ≤ Real.sin φ := by
    by_cases hmid : φ ≤ Real.pi / 2
    · rw [← hsin_pi4]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid hlo.le
    · push Not at hmid
      rw [← hsin_pi4, ← Real.sin_pi_sub φ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith) (by linarith)
  constructor
  · have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) hsin_ge)).mpr hsin_ge
    rwa [Real.sq_sqrt (by norm_num)] at hsq
  · have hpi4 : Real.pi / 4 ≤ 1 := by linarith [Real.pi_lt_d2]
    have hse_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hse_le : Real.sqrt ε ≤ θ := (Real.sqrt_le_sqrt hεp).trans hθ_ge_sq
    calc (j : ℝ) ≤ Real.pi / (4 * θ) := hj_le
      _ = (Real.pi / 4) / θ := by rw [div_div]
      _ ≤ 1 / θ := div_le_div_of_nonneg_right hpi4 hθ_pos.le
      _ ≤ 1 / Real.sqrt ε := one_div_le_one_div_of_le hse_pos hse_le

end Papers.arxiv_2110_09733

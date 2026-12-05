module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leila Taghavi, "Simplified Quantum
   Algorithm for the Oracle Identification Problem", arXiv:2109.03902,
   https://arxiv.org/abs/2109.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Composition
public import Papers.arxiv_2109_03902.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Coherent Clock Averaging and Option-Readout Amplification for Quantum Walks

This module provides the domain-general quantum query primitives used in `QuantumTreeWalk.lean` to
convert a two-reflection span-program walk into a bounded-error `Cslib.Quantum.run` algorithm under
standard Lean axioms:

* **Cesàro ergodic average (`norm_cesaro_sub_le`)**: telescoping `ℓ₂`-distance bound for the uniform
  average of `K` iterates of a linear isometry `W`.
* **Clock Householder reflection (`clockRefl`, `clockRefl_apply_zero`, `liftClockIso`)**: maps a
  uniform superposition over `Fin K` to the `0` clock slice, extracting the coherent average.
* **Query-budget parking (`embPark`, `parkToBudget`, `run_parkToBudget`)**: runs an `s`-query
  algorithm inside a `T`-query budget (`s ≤ T`) using an auxiliary `Bool` register.
* **Four-round `twice` amplification (`amplify_four_rounds`)**: boosts a partial `Option β` readout
  with `(P(none) ≤ 5 / 6, P(wrong some) ≤ 1 / 10000)` to `HasBoundedErrorQuantumQueryAlg` in `16 T`
  queries.

## Main definitions

* `Papers.arxiv_2109_03902.clockRefl`, `Papers.arxiv_2109_03902.liftClockIso`: clock-register
  Householder reflection and its workspace lift.
* `Papers.arxiv_2109_03902.embPark`, `Papers.arxiv_2109_03902.parkToBudget`: parking embedding
  and `s`-to-`T` query-budget extension.

## Main results

* `Papers.arxiv_2109_03902.norm_cesaro_sub_le`: Cesàro average distance bound `2 ‖ξ‖ / K`.
* `Papers.arxiv_2109_03902.clockRefl_apply_zero`: `0`-coordinate amplitude after `clockRefl`.
* `Papers.arxiv_2109_03902.run_parkToBudget`: state preservation under `parkToBudget`.
* `Papers.arxiv_2109_03902.amplify_four_rounds`: `16 T`-query amplification for `Option` readouts.
-/

public section

namespace Papers.arxiv_2109_03902

open Finset

/-- Telescoping ergodic average bound for any linear isometry `W`: if `φ₀ - φ_lim = ξ - W ξ` and
`W φ_lim = φ_lim`, then the `K`-step Cesàro average of `W^[s] φ₀` is within `2 ‖ξ‖ / K` of
`φ_lim`. -/
theorem norm_cesaro_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W : E ≃ₗᵢ[ℂ] E) (φ₀ φ_lim ξ : E) (hfix : W φ_lim = φ_lim)
    (htel : φ₀ - φ_lim = ξ - W ξ) {K : ℕ} (hK : 0 < K) :
    ‖(((K : ℝ)⁻¹ : ℝ) : ℂ) • (∑ s : Fin K, (W^[s.val]) φ₀) - φ_lim‖ ≤ 2 * ‖ξ‖ / K := by
  have hstep : ∀ s : ℕ, (W^[s]) φ₀ - φ_lim = (W^[s]) ξ - (W^[s + 1]) ξ := by
    intro s
    induction s with
    | zero => simpa using htel
    | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply' _ (s + 1), ← hfix, ← map_sub W, ih, map_sub]
  have hsum_fin : (∑ s : Fin K, (W^[s.val]) φ₀) - (K : ℂ) • φ_lim = ξ - (W^[K]) ξ := by
    have h1 : (∑ s : Fin K, (W^[s.val]) φ₀) - (K : ℂ) • φ_lim =
        ∑ s ∈ Finset.range K, ((W^[s]) φ₀ - φ_lim) := by
      rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun s ↦ (W^[s]) φ₀),
        Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
    rw [h1]
    simp_rw [hstep]
    exact Finset.sum_range_sub' (fun s ↦ (W^[s]) ξ) K
  have hdiff : (((K : ℝ)⁻¹ : ℝ) : ℂ) • (∑ s : Fin K, (W^[s.val]) φ₀) - φ_lim =
      (((K : ℝ)⁻¹ : ℝ) : ℂ) • (ξ - (W^[K]) ξ) := by
    have hKne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    rw [← hsum_fin, smul_sub, smul_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_mul_cancel₀ hKne, one_smul]
  have hnorm_iter : ∀ k : ℕ, ‖(W^[k]) ξ‖ = ‖ξ‖ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', W.norm_map, ih]
  have hKinv_pos : (0 : ℝ) < (K : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hK)
  rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hKinv_pos]
  have htri : ‖ξ - (W^[K]) ξ‖ ≤ 2 * ‖ξ‖ := by
    calc
      ‖ξ - (W^[K]) ξ‖ ≤ ‖ξ‖ + ‖(W^[K]) ξ‖ := norm_sub_le _ _
      _ = 2 * ‖ξ‖ := by rw [hnorm_iter K]; ring
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left htri hKinv_pos.le

/-- Uniform superposition `K^{-1/2} ∑_s |s⟩` on `Fin K`. -/
noncomputable def clockUniform (K : ℕ) : EuclideanSpace ℂ (Fin K) :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt K)⁻¹ : ℝ) : ℂ)

/-- Householder reflection on `EuclideanSpace ℂ (Fin K)` exchanging `|0⟩` and `clockUniform K`. -/
noncomputable def clockRefl (K : ℕ) [NeZero K] :
    EuclideanSpace ℂ (Fin K) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin K) :=
  (ℂ ∙ (clockUniform K - Cslib.Quantum.ket (0 : Fin K)))ᗮ.reflection

/-- Evaluating `clockRefl K φ` at `0 : Fin K` computes `K^{-1/2} ∑_s φ_s`. -/
theorem clockRefl_apply_zero {K : ℕ} [NeZero K]
    (φ : EuclideanSpace ℂ (Fin K)) :
    (clockRefl K φ).ofLp 0 = (((Real.sqrt K)⁻¹ : ℝ) : ℂ) * ∑ s : Fin K, φ.ofLp s := by
  have hK : 0 < K := NeZero.pos K
  set u := clockUniform K
  set e₀ : EuclideanSpace ℂ (Fin K) := Cslib.Quantum.ket 0
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [u, clockUniform, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg K)]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hK.ne')
    nlinarith [norm_nonneg u]
  have he_norm : ‖e₀‖ = 1 := Cslib.Quantum.norm_ket 0
  have horth : u + e₀ ∈ (ℂ ∙ (u - e₀))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    have huu : inner ℂ u u = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
    have hee : inner ℂ e₀ e₀ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he_norm]; norm_num
    have hue : inner ℂ u e₀ = (((Real.sqrt K)⁻¹ : ℝ) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, e₀, Cslib.Quantum.ket_apply, u, clockUniform]
    have heu : inner ℂ e₀ u = (((Real.sqrt K)⁻¹ : ℝ) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, e₀, Cslib.Quantum.ket_apply, u, clockUniform]
    rw [inner_add_left, inner_sub_right, inner_sub_right, huu, hee, hue, heu]
    ring
  have h1 : clockRefl K (u + e₀) = u + e₀ :=
    Submodule.reflection_mem_subspace_eq_self horth
  have h2 : clockRefl K (u - e₀) = -(u - e₀) :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg (u - e₀)
  have hRe0 : clockRefl K e₀ = u := by
    apply smul_right_injective (EuclideanSpace ℂ (Fin K)) (by norm_num : (2 : ℂ) ≠ 0)
    have h2e : u + e₀ - (u - e₀) = (2 : ℂ) • e₀ := by module
    calc
      (2 : ℂ) • clockRefl K e₀ = clockRefl K ((2 : ℂ) • e₀) :=
        (map_smul (clockRefl K) 2 e₀).symm
      _ = clockRefl K (u + e₀ - (u - e₀)) := by rw [h2e]
      _ = clockRefl K (u + e₀) - clockRefl K (u - e₀) := map_sub (clockRefl K) _ _
      _ = (u + e₀) - -(u - e₀) := by rw [h1, h2]
      _ = (2 : ℂ) • u := by module
  have hin0 : (clockRefl K φ).ofLp 0 = inner ℂ e₀ (clockRefl K φ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, e₀, Cslib.Quantum.ket_apply]
  have hiso : inner ℂ e₀ (clockRefl K φ) = inner ℂ u φ := by
    have hinv : clockRefl K (clockRefl K e₀) = e₀ :=
      Submodule.reflection_reflection _ e₀
    calc
      inner ℂ e₀ (clockRefl K φ)
          = inner ℂ (clockRefl K (clockRefl K e₀)) (clockRefl K φ) := by rw [hinv]
      _ = inner ℂ (clockRefl K e₀) φ := (clockRefl K).inner_map_map _ _
      _ = inner ℂ u φ := by rw [hRe0]
  rw [hin0, hiso, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [u, clockUniform, Pi.star_apply, RCLike.star_def,
    Complex.conj_ofReal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Lift a clock unitary `A` on `EuclideanSpace ℂ (Fin K)` to
`Cslib.Quantum.State n (W₀ × Fin K)`. -/
@[expose] noncomputable def liftClockIso {n K : ℕ} {W₀ : Type*} [Fintype W₀]
    (A : EuclideanSpace ℂ (Fin K) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin K)) :
    Cslib.Quantum.State n (W₀ × Fin K) →ₗᵢ[ℂ] Cslib.Quantum.State n (W₀ × Fin K) where
  toFun Ψ := WithLp.toLp 2 fun (i, b, w, s) ↦
    (A (WithLp.toLp 2 fun r ↦ Ψ.ofLp (i, b, w, r))).ofLp s
  map_add' Ψ₁ Ψ₂ := by
    ext ⟨i, b, w, s⟩
    have hlin : (WithLp.toLp 2 fun r ↦ (Ψ₁ + Ψ₂).ofLp (i, b, w, r)) =
        (WithLp.toLp 2 fun r ↦ Ψ₁.ofLp (i, b, w, r)) +
          (WithLp.toLp 2 fun r ↦ Ψ₂.ofLp (i, b, w, r)) := rfl
    change (A (WithLp.toLp 2 fun r ↦ (Ψ₁ + Ψ₂).ofLp (i, b, w, r))).ofLp s = _
    rw [hlin, map_add]
    rfl
  map_smul' a Ψ := by
    ext ⟨i, b, w, s⟩
    have hlin : (WithLp.toLp 2 fun r ↦ (a • Ψ).ofLp (i, b, w, r)) =
        a • (WithLp.toLp 2 fun r ↦ Ψ.ofLp (i, b, w, r)) := rfl
    change (A (WithLp.toLp 2 fun r ↦ (a • Ψ).ofLp (i, b, w, r))).ofLp s = _
    rw [hlin, map_smul]
    rfl
  norm_map' Ψ := by
    have hsq : ‖(WithLp.toLp 2 (fun (i, b, w, s) ↦
        (A (WithLp.toLp 2 fun r ↦ Ψ.ofLp (i, b, w, r))).ofLp s) :
          Cslib.Quantum.State n (W₀ × Fin K))‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      rw [Cslib.Quantum.norm_sq_eq_sum_slice, Cslib.Quantum.norm_sq_eq_sum_slice]
      simp only [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ⟨i, b, w⟩ _ ↦ ?_
      change ∑ s : Fin K, ‖(A (WithLp.toLp 2 fun r ↦ Ψ.ofLp (i, b, w, r))).ofLp s‖ ^ 2 = _
      rw [← EuclideanSpace.norm_sq_eq, A.norm_map, EuclideanSpace.norm_sq_eq]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Embed `State n W` into `State n (W × Bool)` on the active `sv = false` slice. -/
noncomputable def embPark {n : ℕ} {W : Type*}
    (ψ : Cslib.Quantum.State n W) : Cslib.Quantum.State n (W × Bool) :=
  WithLp.toLp 2 fun (i, b, w, sv) ↦ if sv then 0 else ψ.ofLp (i, b, w)

@[simp] theorem embPark_ofLp_false {n : ℕ} {W : Type*} (ψ : Cslib.Quantum.State n W)
    (i : Fin n) (b : Bool) (w : W) :
    (embPark ψ).ofLp (i, b, (w, false)) = ψ.ofLp (i, b, w) := by
  rfl

@[simp] theorem embPark_ofLp_true {n : ℕ} {W : Type*} (ψ : Cslib.Quantum.State n W)
    (i : Fin n) (b : Bool) (w : W) :
    (embPark ψ).ofLp (i, b, (w, true)) = 0 := by
  rfl

theorem norm_embPark {n : ℕ} {W : Type*} [Fintype W] (ψ : Cslib.Quantum.State n W) :
    ‖embPark ψ‖ = ‖ψ‖ := by
  have hsq : ‖embPark ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [Cslib.Quantum.norm_sq_eq_sum_slice, Fintype.sum_bool]
    have hf : Cslib.Quantum.slice false (embPark ψ) = ψ := by ext ⟨i, b, w⟩; rfl
    have ht : Cslib.Quantum.slice true (embPark ψ) = 0 := by ext ⟨i, b, w⟩; rfl
    rw [hf, ht]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Extend an `s`-query algorithm `U` on `State n W` to query budget `T` (`s ≤ T`) by parking the
control bit into an auxiliary `Bool` workspace register from step `s` to step `T`. -/
noncomputable def parkToBudget {n : ℕ} {W : Type*} [Fintype W] (s T : ℕ)
    (U : ℕ → Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W) :
    ℕ → Cslib.Quantum.State n (W × Bool) →ₗᵢ[ℂ] Cslib.Quantum.State n (W × Bool) :=
  let swapPark : Equiv.Perm (Fin n × Bool × (W × Bool)) :=
    { toFun := fun (i, b, w, sv) ↦ (i, sv, w, b)
      invFun := fun (i, b, w, sv) ↦ (i, sv, w, b)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  let liftU (m : ℕ) : Cslib.Quantum.State n (W × Bool) →ₗᵢ[ℂ]
      Cslib.Quantum.State n (W × Bool) :=
    Cslib.Quantum.controlled fun sv : Bool ↦ if sv then LinearIsometry.id else U m
  if s = T then liftU
  else fun m ↦
    if m < s then liftU m
    else if m = s then (Cslib.Quantum.permute swapPark).toLinearIsometry.comp (liftU s)
    else if m = T then (Cslib.Quantum.permute swapPark).toLinearIsometry
    else LinearIsometry.id

/-- After `T` queries (`s ≤ T`), `parkToBudget s T U` produces `embPark (run U ψ₀ x s)`. -/
theorem run_parkToBudget {n : ℕ} {W : Type*} [Fintype W] {s T : ℕ} (hsT : s ≤ T)
    (U : ℕ → Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W)
    (ψ₀ : Cslib.Quantum.State n W) (x : Cslib.BitString n) :
    Cslib.Quantum.run (parkToBudget s T U) (embPark ψ₀) x T =
      embPark (Cslib.Quantum.run U ψ₀ x s) := by
  let swapPark : Equiv.Perm (Fin n × Bool × (W × Bool)) :=
    { toFun := fun (i, b, w, sv) ↦ (i, sv, w, b)
      invFun := fun (i, b, w, sv) ↦ (i, sv, w, b)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  let liftU (m : ℕ) : Cslib.Quantum.State n (W × Bool) →ₗᵢ[ℂ]
      Cslib.Quantum.State n (W × Bool) :=
    Cslib.Quantum.controlled fun sv : Bool ↦ if sv then LinearIsometry.id else U m
  have hemb_slice (ψ : Cslib.Quantum.State n W) (sv : Bool) :
      Cslib.Quantum.slice sv (embPark ψ) = if sv then 0 else ψ := by
    ext ⟨i, b, w⟩; cases sv <;> rfl
  have hlift (m : ℕ) (ψ : Cslib.Quantum.State n W) :
      liftU m (embPark ψ) = embPark (U m ψ) := by
    ext ⟨i, b, w, sv⟩
    change (Cslib.Quantum.slice sv (liftU m (embPark ψ))).ofLp (i, b, w) = _
    rw [Cslib.Quantum.slice_controlled, hemb_slice]
    cases sv <;> rfl
  have horacle (ψ : Cslib.Quantum.State n W) :
      Cslib.Quantum.phaseOracle x (embPark ψ) = embPark (Cslib.Quantum.phaseOracle x ψ) := by
    ext ⟨i, b, w, sv⟩; cases sv <;> simp [embPark]
  rcases hsT.eq_or_lt with rfl | hlt
  · have hrun : ∀ m, Cslib.Quantum.run liftU (embPark ψ₀) x m =
        embPark (Cslib.Quantum.run U ψ₀ x m) := by
      intro m
      induction m with
      | zero => exact hlift 0 ψ₀
      | succ m ih => simp [Cslib.Quantum.run, ih, horacle, hlift]
    simpa [parkToBudget] using hrun s
  · have hne_sT : s ≠ T := hlt.ne
    let V : ℕ → Cslib.Quantum.State n (W × Bool) →ₗᵢ[ℂ]
        Cslib.Quantum.State n (W × Bool) := fun m ↦
      if m < s then liftU m
      else if m = s then (Cslib.Quantum.permute swapPark).toLinearIsometry.comp (liftU s)
      else if m = T then (Cslib.Quantum.permute swapPark).toLinearIsometry
      else LinearIsometry.id
    change Cslib.Quantum.run (if s = T then liftU else V) (embPark ψ₀) x T = _
    simp only [hne_sT, ↓reduceIte]
    have hbefore (m : ℕ) (hm : m < s) :
        Cslib.Quantum.run V (embPark ψ₀) x m = embPark (Cslib.Quantum.run U ψ₀ x m) := by
      induction m with
      | zero => simpa [Cslib.Quantum.run, V, hm] using hlift 0 ψ₀
      | succ m ih => simp [Cslib.Quantum.run, V, hm, ih (by omega), horacle, hlift]
    have hats : Cslib.Quantum.run V (embPark ψ₀) x s =
        Cslib.Quantum.permute swapPark (embPark (Cslib.Quantum.run U ψ₀ x s)) := by
      cases s with
      | zero =>
        simp only [Cslib.Quantum.run, V, lt_self_iff_false, ↓reduceIte, LinearIsometry.coe_comp,
          Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry, hlift]
      | succ s₀ =>
        simp only [Cslib.Quantum.run, V, lt_self_iff_false, ↓reduceIte, hbefore s₀ (by omega),
          horacle, LinearIsometry.coe_comp, Function.comp_apply,
          LinearIsometryEquiv.coe_toLinearIsometry, hlift]
    have hparked (m : ℕ) (hsm : s ≤ m) (hmT : m < T) :
        Cslib.Quantum.run V (embPark ψ₀) x m =
          Cslib.Quantum.permute swapPark (embPark (Cslib.Quantum.run U ψ₀ x s)) := by
      induction m, hsm using Nat.le_induction with
      | base => exact hats
      | succ m _ ih =>
        have h1 : ¬ m + 1 < s := by omega
        have h2 : m + 1 ≠ s := by omega
        have h3 : m + 1 ≠ T := by omega
        simp only [Cslib.Quantum.run, V, h1, h2, h3, ↓reduceIte, LinearIsometry.id_apply,
          ih (by omega)]
        exact Cslib.Quantum.phaseOracle_eq_self fun i ⟨w, sv⟩ ↦ by
          simp [Cslib.Quantum.permute_apply, swapPark, embPark]
    obtain ⟨T₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    have h1 : ¬ T₁ + 1 < s := by omega
    have h2 : T₁ + 1 ≠ s := by omega
    simp only [Cslib.Quantum.run, V, h1, h2, ↓reduceIte, hparked T₁ (by omega) (by omega),
      LinearIsometryEquiv.coe_toLinearIsometry]
    have hctrl0 : Cslib.Quantum.phaseOracle x
        (Cslib.Quantum.permute swapPark (embPark (Cslib.Quantum.run U ψ₀ x s))) =
        Cslib.Quantum.permute swapPark (embPark (Cslib.Quantum.run U ψ₀ x s)) :=
      Cslib.Quantum.phaseOracle_eq_self fun i ⟨w, sv⟩ ↦ by
        simp [Cslib.Quantum.permute_apply, swapPark, embPark]
    rw [hctrl0]
    ext ⟨i, b, w, sv⟩
    simp [Cslib.Quantum.permute_apply, swapPark]

/-- One round of `Cslib.Quantum.twice` with `Option.or` squares the `none` probability and at most
doubles the wrong-`some` probability. -/
private theorem amplify_optionReadout_step {n : ℕ} {β : Type*} [DecidableEq β] {W : Type}
    [Fintype W] {T : ℕ}
    (U : ℕ → Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W)
    {ψ₀ : Cslib.Quantum.State n W} (hψ₀ : ‖ψ₀‖ = 1)
    (out : Fin n × Bool × W → Option β) (x : Cslib.BitString n) (target : β) :
    let out' : Fin n × Bool × (W × Cslib.Quantum.QueryBasis n W) → Option β :=
      fun (i, b, w, q) ↦ (out (i, b, w)).or (out (Cslib.Quantum.QueryBasis.equiv q))
    let Ψ := Cslib.Quantum.run U ψ₀ x T
    let Ψ' := Cslib.Quantum.run (Cslib.Quantum.twice T U) (Cslib.Quantum.twiceInit ψ₀) x (T + T)
    Cslib.Quantum.measureProb Ψ' (Finset.univ.filter fun p ↦ out' p = none) =
        (Cslib.Quantum.measureProb Ψ (Finset.univ.filter fun p ↦ out p = none)) ^ 2 ∧
      Cslib.Quantum.measureProb Ψ'
          (Finset.univ.filter fun p ↦ (out' p).isSome = true ∧ out' p ≠ some target) ≤
        2 * Cslib.Quantum.measureProb Ψ
          (Finset.univ.filter fun p ↦ (out p).isSome = true ∧ out p ≠ some target) := by
  classical
  intro out' Ψ Ψ'
  have hnormΨ : ‖Ψ‖ = 1 := (Cslib.Quantum.norm_run U ψ₀ x T).trans hψ₀
  have hnormΨ' : ‖Ψ'‖ = 1 :=
    (Cslib.Quantum.norm_run _ _ x (T + T)).trans (Cslib.Quantum.norm_twiceInit hψ₀)
  constructor
  · set S_some : Finset (Fin n × Bool × W) := Finset.univ.filter fun p ↦ (out p).isSome = true
    set S_some' : Finset (Fin n × Bool × (W × Cslib.Quantum.QueryBasis n W)) :=
      Finset.univ.filter fun (i, b, w, q) ↦
        (i, b, w) ∈ S_some ∨ Cslib.Quantum.QueryBasis.equiv q ∈ S_some
    have htwice := Cslib.Quantum.measureProb_run_twice hψ₀ x S_some (T := T) (U := U)
    have hcompl : (Finset.univ.filter fun p ↦ out p = none) = S_someᶜ := by
      ext p; cases out p <;> simp [S_some]
    have hcompl' : (Finset.univ.filter fun p ↦ out' p = none) = S_some'ᶜ := by
      ext ⟨i, b, w, q⟩
      cases h1 : out (i, b, w)
      · cases h2 : out (q.index, q.ctrl, q.work) <;> simp [out', S_some', S_some, h1, h2]
      · simp [out', S_some', S_some, h1]
    rw [hcompl, hcompl', Cslib.Quantum.measureProb_compl, Cslib.Quantum.measureProb_compl,
      hnormΨ, hnormΨ']
    change 1 ^ 2 - Cslib.Quantum.measureProb Ψ' S_some' = _
    rw [htwice]
    ring
  · set S_bad : Finset (Fin n × Bool × W) :=
      Finset.univ.filter fun p ↦ (out p).isSome = true ∧ out p ≠ some target
    set S_bad_or : Finset (Fin n × Bool × (W × Cslib.Quantum.QueryBasis n W)) :=
      Finset.univ.filter fun (i, b, w, q) ↦
        (i, b, w) ∈ S_bad ∨ Cslib.Quantum.QueryBasis.equiv q ∈ S_bad
    have hsub : (Finset.univ.filter fun p ↦ (out' p).isSome = true ∧ out' p ≠ some target) ⊆
        S_bad_or := by
      intro ⟨i, b, w, q⟩ hp
      have hp' := (Finset.mem_filter.mp hp).2
      change ((out (i, b, w)).or (out (q.index, q.ctrl, q.work))).isSome = true ∧
        (out (i, b, w)).or (out (q.index, q.ctrl, q.work)) ≠ some target at hp'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases h1 : out (i, b, w) with _ | b₁
      · rcases h2 : out (q.index, q.ctrl, q.work) with _ | b₂
        · rw [h1, h2] at hp'
          exact False.elim (Bool.false_ne_true hp'.1)
        · right
          rw [h1, h2] at hp'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [h2] using hp'⟩
      · left
        rw [h1] at hp'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [h1] using hp'⟩
    have hle := Cslib.Quantum.measureProb_mono Ψ' hsub
    have htwice := Cslib.Quantum.measureProb_run_twice hψ₀ x S_bad (T := T) (U := U)
    change Cslib.Quantum.measureProb Ψ' S_bad_or = _ at htwice
    have hnonneg : 0 ≤ (Cslib.Quantum.measureProb Ψ S_bad) ^ 2 := sq_nonneg _
    nlinarith

/-- Partition identity: for any unit state `Ψ` and readout `out`, the probability of `some target`
equals `1 - P(none) - P(wrong some)`. -/
theorem measureProb_some_eq_one_sub {ι β : Type*} [Fintype ι]
    [DecidableEq β] {Ψ : EuclideanSpace ℂ ι} (hΨ : ‖Ψ‖ = 1) (out : ι → Option β) (target : β) :
    Cslib.Quantum.measureProb Ψ (Finset.univ.filter fun p ↦ out p = some target) =
      1 - Cslib.Quantum.measureProb Ψ (Finset.univ.filter fun p ↦ out p = none) -
        Cslib.Quantum.measureProb Ψ
          (Finset.univ.filter fun p ↦ (out p).isSome = true ∧ out p ≠ some target) := by
  have huniv := Cslib.Quantum.measureProb_univ Ψ
  rw [hΨ, one_pow] at huniv
  simp only [Cslib.Quantum.measureProb] at huniv ⊢
  have hsum : (∑ p : ι, ‖Ψ.ofLp p‖ ^ 2) =
      (∑ p ∈ Finset.univ.filter (fun p ↦ out p = some target), ‖Ψ.ofLp p‖ ^ 2) +
      (∑ p ∈ Finset.univ.filter (fun p ↦ out p = none), ‖Ψ.ofLp p‖ ^ 2) +
      (∑ p ∈ Finset.univ.filter (fun p ↦ (out p).isSome = true ∧ out p ≠ some target),
        ‖Ψ.ofLp p‖ ^ 2) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases h : out p with _ | b
    · simp
    · by_cases hb : b = target <;> simp [hb]
  linarith

/-- Fourfold `twice` amplification (`16 * T` queries): boosts `(P(none) ≤ 5/6, P(wrong) ≤ 1/10000)`
to `HasBoundedErrorQuantumQueryAlg D f (16 * T)`. -/
theorem amplify_four_rounds {n : ℕ} {β : Type*} [DecidableEq β] {W : Type}
    [Fintype W] {T : ℕ} (D : Set (Cslib.BitString n)) (f : Cslib.BitString n → β)
    (U : ℕ → Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W)
    {ψ₀ : Cslib.Quantum.State n W} (hψ₀ : ‖ψ₀‖ = 1)
    (out : Fin n × Bool × W → Option β)
    (hnone : ∀ x ∈ D,
      Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T)
        (Finset.univ.filter fun p ↦ out p = none) ≤ 5 / 6)
    (hbad : ∀ x ∈ D,
      Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T)
        (Finset.univ.filter fun p ↦ (out p).isSome = true ∧ out p ≠ some (f x)) ≤ 1 / 10000) :
    HasBoundedErrorQuantumQueryAlg D f (16 * T) := by
  have hiter : ∀ k : ℕ, ∃ (Wk : Type) (_ : Fintype Wk)
      (Uk : ℕ → Cslib.Quantum.State n Wk →ₗᵢ[ℂ] Cslib.Quantum.State n Wk)
      (ψk : Cslib.Quantum.State n Wk) (_ : ‖ψk‖ = 1)
      (outk : Fin n × Bool × Wk → Option β),
      ∀ x ∈ D,
        Cslib.Quantum.measureProb (Cslib.Quantum.run Uk ψk x (2 ^ k * T))
          (Finset.univ.filter fun p ↦ outk p = none) ≤ (5 / 6 : ℝ) ^ (2 ^ k) ∧
        Cslib.Quantum.measureProb (Cslib.Quantum.run Uk ψk x (2 ^ k * T))
          (Finset.univ.filter fun p ↦ (outk p).isSome = true ∧ outk p ≠ some (f x)) ≤
          (2 : ℝ) ^ k * (1 / 10000) := by
    intro k
    induction k with
    | zero =>
      refine ⟨W, inferInstance, U, ψ₀, hψ₀, out, fun x hx ↦ ?_⟩
      simp only [pow_zero, pow_one, one_mul]
      exact ⟨hnone x hx, hbad x hx⟩
    | succ k ih =>
      obtain ⟨Wk, hFWk, Uk, ψk, hψk, outk, hk⟩ := ih
      let outk' : Fin n × Bool × (Wk × Cslib.Quantum.QueryBasis n Wk) → Option β :=
        fun (i, b, w, q) ↦ (outk (i, b, w)).or (outk (Cslib.Quantum.QueryBasis.equiv q))
      refine ⟨Wk × Cslib.Quantum.QueryBasis n Wk, inferInstance,
        Cslib.Quantum.twice (2 ^ k * T) Uk, Cslib.Quantum.twiceInit ψk,
        Cslib.Quantum.norm_twiceInit hψk, outk', fun x hx ↦ ?_⟩
      have h2k : 2 ^ (k + 1) * T = 2 ^ k * T + 2 ^ k * T := by ring
      rw [h2k]
      obtain ⟨hstep_none, hstep_bad⟩ :=
        amplify_optionReadout_step Uk hψk outk x (f x)
      obtain ⟨hk_none, hk_bad⟩ := hk x hx
      refine ⟨?_, ?_⟩
      · have hexp : (5 / 6 : ℝ) ^ (2 ^ (k + 1)) = ((5 / 6 : ℝ) ^ (2 ^ k)) ^ 2 := by
          rw [pow_succ, pow_mul]
        rw [hstep_none, hexp]
        exact pow_le_pow_left₀ (Cslib.Quantum.measureProb_nonneg _ _) hk_none 2
      · calc
          _ ≤ 2 * ((2 : ℝ) ^ k * (1 / 10000)) := by linarith
          _ = (2 : ℝ) ^ (k + 1) * (1 / 10000) := by ring
  obtain ⟨W₄, hFW₄, U₄, ψ₄, hψ₄, out₄, h₄⟩ := hiter 4
  have h16 : 2 ^ 4 * T = 16 * T := by ring
  rw [h16] at h₄
  refine hasBoundedErrorQuantumQueryAlg_of_optionReadout D f (16 * T) U₄ ψ₄ hψ₄ out₄ ?_
  intro x hx S hS
  have hSev : S = Finset.univ.filter (fun p ↦ out₄ p = some (f x)) := by
    ext p; simp [hS]
  rw [hSev, measureProb_some_eq_one_sub
    ((Cslib.Quantum.norm_run U₄ ψ₄ x (16 * T)).trans hψ₄) out₄ (f x)]
  obtain ⟨hn₄, hb₄⟩ := h₄ x hx
  have hpow : ((5 / 6 : ℝ) ^ (2 ^ 4)) ≤ 1 / 10 := by norm_num
  have hbad4 : (2 : ℝ) ^ 4 * (1 / 10000) = 16 / 10000 := by norm_num
  linarith

end Papers.arxiv_2109_03902

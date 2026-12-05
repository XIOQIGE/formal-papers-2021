module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gutin, "Towards a Singular Value
   Decomposition and spectral theory for all rings", arXiv:2112.10247,
   https://arxiv.org/abs/2112.10247. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10247.ComplexDoubleChain

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Theorem 3 Row 6: Contragredient Equivalence over `ℂ ⊕ ℂ` (`arXiv:2112.10247`)

Proves Theorem 3 Row 6 of Ran Gutin, *"Towards a Singular Value Decomposition and spectral theory
for all rings"* (`arXiv:2112.10247v1`, `svds_via_monoids.tex:368-369, 425`), establishing Horn and
Merino's (1995) canonical form for contragredient equivalence under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_10247.hasGenDecomp_all`
- `Papers.arxiv_2112_10247.theorem_3_row6`

## Source correspondence

- §4, Theorem 3 Row 6 (`svds_via_monoids.tex:368-369, 425`): invertible Jordan block reduction,
  Fitting assembly, uniqueness invariants, and `theorem_3_row6`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_10247

open Matrix
open scoped MatrixGroups

/-! ### Invertible Jordan Block Reduction & Fitting Decomposition Assembly -/

private lemma exists_half_angle_sqrt {μ : ℂ} (hμ : μ ≠ 0) :
    ∃ (r : ℝ) (_ : 0 < r) (θ : ℝ) (_ : 0 ≤ θ ∧ θ < Real.pi),
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 = μ := by
  have hnorm_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  let r : ℝ := Real.sqrt ‖μ‖
  have hr_sq : (r : ℂ) ^ 2 = (‖μ‖ : ℂ) := by exact_mod_cast Real.sq_sqrt hnorm_pos.le
  by_cases harg : 0 ≤ μ.arg
  · refine ⟨r, Real.sqrt_pos.mpr hnorm_pos, μ.arg / 2,
      ⟨by linarith, by linarith [Complex.arg_le_pi μ, Real.pi_pos]⟩, ?_⟩
    rw [mul_pow, hr_sq, ← Complex.exp_nat_mul,
      show (2 : ℕ) * (((μ.arg / 2 : ℝ) : ℂ) * Complex.I) = (μ.arg : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_mul_exp_arg_mul_I]
  · push Not at harg
    refine ⟨r, Real.sqrt_pos.mpr hnorm_pos, (μ.arg + 2 * Real.pi) / 2,
      ⟨by linarith [Complex.neg_pi_lt_arg μ, Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    rw [mul_pow, hr_sq, ← Complex.exp_nat_mul,
      show (2 : ℕ) * ((((μ.arg + 2 * Real.pi) / 2 : ℝ) : ℂ) * Complex.I) =
        (μ.arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.norm_mul_exp_arg_mul_I]

/-- Squaring a nonzero complex Jordan block `J_m(λ)` yields a matrix similar to `J_m(λ²)`. -/
theorem isSimilar_jordanFormBlock_sq {m : ℕ} {lam : ℂ} (hlam : lam ≠ 0) :
    ∃ P : (Matrix (Fin m) (Fin m) ℂ)ˣ,
      P.val * (Matrix.jordanFormBlock lam m) ^ 2 * P.inv = Matrix.jordanFormBlock (lam ^ 2) m := by
  let J := Matrix.jordanFormBlock lam m
  let S : Matrix (Fin m) (Fin m) ℂ := TauCeti.superdiagonalShift m
  let U := Matrix.jordanFormBlock (2 * lam) m
  have hSU : J ^ 2 - (lam ^ 2) • (1 : Matrix (Fin m) (Fin m) ℂ) = S * U := by
    dsimp only [J, S, U]
    rw [Matrix.jordanFormBlock_def lam m, Matrix.jordanFormBlock_def (2 * lam) m, sq, sq,
      add_mul, mul_add, mul_add, mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      two_mul, add_smul, mul_add]
    abel
  have hcomm : Commute S U := by
    change S * U = U * S; dsimp only [S, U]
    rw [Matrix.jordanFormBlock_def (2 * lam) m, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, add_comm]
  have hU_unit : IsUnit U :=
    Matrix.isUnit_jordanFormBlock_of_isUnit (mul_ne_zero two_ne_zero hlam).isUnit m
  have hpow : ∀ k, (J ^ 2 - (lam ^ 2) • (1 : Matrix (Fin m) (Fin m) ℂ)) ^ k = U ^ k * S ^ k :=
    fun k ↦ by rw [hSU, hcomm.eq, hcomm.symm.mul_pow]
  have hsub_toLin : ∀ A : Matrix (Fin m) (Fin m) ℂ,
      (Matrix.toLin' A : Module.End ℂ _) - (lam ^ 2) • (1 : Module.End ℂ _) =
        Matrix.toLin' (A - (lam ^ 2) • (1 : Matrix (Fin m) (Fin m) ℂ)) := fun A ↦ by
    rw [map_sub, map_smul, Matrix.toLin'_one]; rfl
  have hker : ∀ k,
      LinearMap.ker (((Matrix.toLin' (J ^ 2) : Module.End ℂ _) - (lam ^ 2) • 1) ^ k) =
        LinearMap.ker (((Matrix.toLin' (Matrix.jordanFormBlock (lam ^ 2) m) : Module.End ℂ _) -
          (lam ^ 2) • 1) ^ k) := fun k ↦ by
    rw [hsub_toLin, hsub_toLin, ← Matrix.toLin'_pow, ← Matrix.toLin'_pow, hpow k,
      Matrix.jordanFormBlock_sub_smul, Matrix.toLin'_mul]
    exact LinearMap.ker_comp_of_ker_eq_bot _
      (LinearMap.ker_eq_bot.mpr (toLin'_injective_of_isUnit (hU_unit.pow k)))
  have hno_eig : ∀ μ : ℂ, μ ≠ lam ^ 2 → ¬ Module.End.HasEigenvalue (Matrix.toLin' (J ^ 2)) μ := by
    intro μ hμ heig
    obtain ⟨v, hv, hv0⟩ := heig.exists_hasEigenvector
    obtain ⟨k, hk⟩ := Matrix.isNilpotent_jordanFormBlock_sub_smul lam m
    rw [Matrix.jordanFormBlock_sub_smul] at hk
    have hv' : (Matrix.toLin' (J ^ 2) : Module.End ℂ _) v = μ • v :=
      Module.End.mem_eigenspace_iff.mp hv
    have hact : ∀ r, (((Matrix.toLin' (J ^ 2) : Module.End ℂ _) - (lam ^ 2) • 1) ^ r) v =
        (μ - lam ^ 2) ^ r • v := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hv']
        rw [← sub_smul, smul_smul, ← pow_succ]
    have h0 := hact k
    rw [hsub_toLin, ← Matrix.toLin'_pow, hpow k, hk, Matrix.mul_zero, map_zero,
      LinearMap.zero_apply] at h0
    exact hv0 ((smul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero k (sub_ne_zero.mpr hμ)))
  have hjb : Module.End.jordanBlocks (Matrix.toLin' (J ^ 2)) =
      Module.End.jordanBlocks (Matrix.toLin' (Matrix.jordanFormBlock (lam ^ 2) m)) := by
    classical
    refine Multiset.ext.mpr fun ⟨μ, k⟩ ↦ ?_
    cases k with
    | zero =>
      rw [Multiset.count_eq_zero.mpr (fun h ↦ (Module.End.pos_of_mem_jordanBlocks h).ne' rfl),
        Multiset.count_eq_zero.mpr (fun h ↦ (Module.End.pos_of_mem_jordanBlocks h).ne' rfl)]
    | succ k =>
      rw [Module.End.count_jordanBlocks, Module.End.count_jordanBlocks]
      by_cases hμ : μ = lam ^ 2
      · subst hμ
        rw [Module.End.count_jordanPartitionAt_succ, Module.End.count_jordanPartitionAt_succ,
          hker (k + 1), hker k, hker (k + 2)]
      · have hnoR : ¬ Module.End.HasEigenvalue
            (Matrix.toLin' (Matrix.jordanFormBlock (lam ^ 2) m)) μ := by
          rw [Module.End.hasEigenvalue_iff_exists_mem_jordanBlocks,
            Matrix.jordanBlocks_toLin'_jordanFormBlock]
          split_ifs
          · simp
          · simpa using fun h ↦ hμ h.symm
        rw [Module.End.jordanPartitionAt_of_not_hasEigenvalue (hno_eig μ hμ),
          Module.End.jordanPartitionAt_of_not_hasEigenvalue hnoR]
  rcases MulAction.mem_orbit_iff.mp (Matrix.mem_orbit_gl_iff_jordanBlocks_eq.mpr hjb) with ⟨g, hg⟩
  exact ⟨ConjAct.ofConjAct g, by rwa [ConjAct.units_smul_def] at hg⟩

private lemma hasGenDecomp_inv_block {m : ℕ} (hm : 0 < m) {μ : ℂ} (hμ : μ ≠ 0) :
    HasGenDecomp (Matrix.toLin' (1 : Matrix (Fin m) (Fin m) ℂ))
      (Matrix.toLin' (Matrix.jordanFormBlock μ m)) := by
  obtain ⟨r, hr, θ, hθ, hlam2⟩ := exists_half_angle_sqrt hμ
  let lam : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hlam : lam ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  obtain ⟨P, hP⟩ := isSimilar_jordanFormBlock_sq (m := m) hlam; rw [hlam2] at hP
  let J := Matrix.jordanFormBlock lam m
  let Ju := (Matrix.isUnit_jordanFormBlock_of_isUnit hlam.isUnit m).unit
  let Q := P * Ju
  obtain ⟨eV, heV, -⟩ := toLin'_linEquiv P.inv_val P.val_inv
  obtain ⟨eW, heW, -⟩ := toLin'_linEquiv Q.inv_val Q.val_inv
  refine ⟨invGen m r θ, AddSubmonoid.subset_closure
      (by left; left; left; left; left; exact ⟨m, hm, r, hr, θ, hθ, rfl⟩), eV, eW,
    fun w ↦ ?_, fun v ↦ ?_⟩
  · have h1 : P.inv = J * Q.inv := by
      change P.inv = Ju.val * (Ju.inv * P.inv); rw [← Matrix.mul_assoc, Ju.val_inv, Matrix.one_mul]
    rw [Matrix.toLin'_one, LinearMap.id_apply]
    change eV w = Matrix.toLin' J (eW w)
    rw [heV w, heW w, ← LinearMap.comp_apply, ← Matrix.toLin'_mul]
    exact LinearMap.congr_fun (congrArg Matrix.toLin' h1) w
  · have h1 : Q.inv * Matrix.jordanFormBlock μ m = J * P.inv := by
      change Ju.inv * P.inv * Matrix.jordanFormBlock μ m = J * P.inv; rw [← hP, sq]
      calc Ju.inv * P.inv * (P.val * (J * J) * P.inv)
          = Ju.inv * (P.inv * P.val) * (J * J) * P.inv := by simp only [Matrix.mul_assoc]
        _ = (Ju.inv * Ju.val) * J * P.inv := by
            rw [P.inv_val, Matrix.mul_one]; change Ju.inv * (Ju.val * J) * P.inv = _
            simp only [Matrix.mul_assoc]
        _ = J * P.inv := by rw [Ju.inv_val, Matrix.one_mul]
    change eW (Matrix.toLin' (Matrix.jordanFormBlock μ m) v) = Matrix.toLin' J (eV v)
    rw [heW, heV, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul,
      ← Matrix.toLin'_mul]
    exact LinearMap.congr_fun (congrArg Matrix.toLin' h1) v

private lemma hasGenDecomp_id_blockDiagonal' {p : ℕ} (d : Fin p → ℕ)
    (B : ∀ k : Fin p, Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (hB : ∀ k : Fin p, HasGenDecomp (Matrix.toLin' (1 : Matrix (Fin (d k)) (Fin (d k)) ℂ))
      (Matrix.toLin' (B k))) :
    HasGenDecomp (Matrix.toLin' (1 : Matrix (Σ k : Fin p, Fin (d k)) (Σ k : Fin p, Fin (d k)) ℂ))
      (Matrix.toLin' (Matrix.blockDiagonal' B)) := by
  induction p with
  | zero => exact hasGenDecomp_of_subsingleton inferInstance inferInstance _ _
  | succ p ih =>
    let e : ((Σ k : Fin (p + 1), Fin (d k)) → ℂ) ≃ₗ[ℂ]
        ((Fin (d 0) → ℂ) × ((Σ k : Fin p, Fin (d k.succ)) → ℂ)) :=
      { toFun := fun x ↦ (fun i ↦ x ⟨0, i⟩, fun q ↦ x ⟨q.1.succ, q.2⟩)
        invFun := fun y q ↦ Fin.cases (motive := fun k ↦ Fin (d k) → ℂ) y.1
          (fun k i ↦ y.2 ⟨k, i⟩) q.1 q.2
        left_inv := fun x ↦ funext fun ⟨k, i⟩ ↦ by cases k using Fin.cases <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine hasGenDecomp_of_linearEquiv e e (fun _ ↦ by simp [Matrix.toLin'_one]) (fun v ↦ ?_)
      (hasGenDecomp_prod (hB 0) (ih (fun k ↦ d k.succ) (fun k ↦ B k.succ) (fun k ↦ hB k.succ)))
    refine Prod.ext (funext fun i ↦ ?_) (funext fun ⟨k, i⟩ ↦ ?_)
    · simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply,
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      rw [Fintype.sum_sigma, Finset.sum_eq_single (0 : Fin (p + 1))
        (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.blockDiagonal'_apply, hk.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.blockDiagonal'_apply]
    · simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply,
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.sum_eq_single k.succ
        (fun k' _ hk' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.blockDiagonal'_apply,
          hk'.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim), Finset.sum_eq_single k
        (fun k' _ hk' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.blockDiagonal'_apply,
          hk'.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.blockDiagonal'_apply]

private lemma hasGenDecomp_of_bijective {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    {f : W →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}
    (hf : Function.Bijective f) (hg : Function.Bijective g) : HasGenDecomp f g := by
  let ef := LinearEquiv.ofBijective f hf; let eg := LinearEquiv.ofBijective g hg
  let eB : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFun
  let n := Module.finrank ℂ V
  let eH : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := eB.symm.trans ((eg.trans ef).trans eB)
  let H : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' eH.toLinearMap
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp
    ⟨⟨H, LinearMap.toMatrix' eH.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp, show eH.toLinearMap.comp eH.symm.toLinearMap = LinearMap.id
           from LinearMap.ext eH.apply_symm_apply, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp, show eH.symm.toLinearMap.comp eH.toLinearMap = LinearMap.id
           from LinearMap.ext eH.symm_apply_apply, LinearMap.toMatrix'_id]⟩, rfl⟩
  obtain ⟨blocks, hpos, hjb, hsum, u, hconj⟩ :=
    Matrix.exists_jordanBlockDirectSum_conj_of_isAlgClosed H
  let B : ∀ k : Fin blocks.length, Matrix (Fin (blocks[k]).2) (Fin (blocks[k]).2) ℂ :=
    fun k ↦ Matrix.jordanFormBlock (blocks[k]).1 (blocks[k]).2
  have hdiag := hasGenDecomp_id_blockDiagonal' (fun k : Fin blocks.length ↦ (blocks[k]).2) B
    (fun k ↦ hasGenDecomp_inv_block (hpos _ (List.getElem_mem k.isLt))
      (Matrix.ne_zero_of_isUnit_det_of_mem_jordanBlocks hH_det
        (hjb ▸ Multiset.mem_coe.mpr (List.getElem_mem k.isLt))))
  obtain ⟨eU, heU, -⟩ := toLin'_linEquiv (P := (u : Matrix (Fin n) (Fin n) ℂ))
    (Q := ((u⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
  let eIdx : (Σ k : Fin blocks.length, Fin (blocks[k]).2) ≃ Fin n :=
    (Matrix.jordanListEquiv blocks).trans (finCongr hsum)
  let eV := eB.trans (eU.trans (LinearEquiv.funCongrLeft ℂ ℂ eIdx))
  refine hasGenDecomp_of_linearEquiv eV (ef.trans eV)
    (fun w ↦ by simp [ef, Matrix.toLin'_one]) (fun v ↦ ?_) hdiag
  let uM : Matrix (Fin n) (Fin n) ℂ := u
  have hconj_eq : uM * H = ((Matrix.blockDiagonal' B).reindex eIdx eIdx) * uM := by
    calc uM * H = uM * H * ((u : Matrix (Fin n) (Fin n) ℂ)⁻¹ * uM) := by simp [uM]
      _ = (uM * H * (u : Matrix (Fin n) (Fin n) ℂ)⁻¹) * uM := by simp only [Matrix.mul_assoc]
      _ = ((Matrix.jordanBlockDirectSum blocks).reindex (finCongr hsum) (finCongr hsum)) * uM := by
          rw [hconj]
      _ = ((Matrix.blockDiagonal' B).reindex eIdx eIdx) * uM := by
          congr 1; rw [Matrix.jordanBlockDirectSum_def]; ext i j; rfl
  have h1 : Matrix.toLin' uM (Matrix.toLin' H (eB v)) =
      Matrix.toLin' ((Matrix.blockDiagonal' B).reindex eIdx eIdx) (Matrix.toLin' uM (eB v)) := by
    have hc := congrArg Matrix.toLin' hconj_eq
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul] at hc; exact LinearMap.congr_fun hc (eB v)
  have hlin : Matrix.toLin' H (eB v) = eB (f (g v)) := by
    rw [Matrix.toLin'_toMatrix']; simp [eH, ef, eg]
  have hre : ∀ x, LinearEquiv.funCongrLeft ℂ ℂ eIdx
      (Matrix.toLin' ((Matrix.blockDiagonal' B).reindex eIdx eIdx) x) =
      Matrix.toLin' (Matrix.blockDiagonal' B) (LinearEquiv.funCongrLeft ℂ ℂ eIdx x) := fun x ↦ by
    ext i
    simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    exact (eIdx.sum_comp fun j ↦ blockDiagonal' B i (eIdx.symm j) * x j).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ by simp)
  simp only [eV, ef, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply, ← hlin, heU, ← hre]
  exact congrArg (LinearEquiv.funCongrLeft ℂ ℂ eIdx) h1

private lemma comp_pow_apply {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F]
    (a : F →ₗ[ℂ] E) (b : E →ₗ[ℂ] F) (k : ℕ) (x : F) :
    ((a.comp b) ^ k) (a x) = a (((b.comp a) ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl

private lemma inj_codRestrict_range {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [AddCommGroup F] [Module ℂ F]
    (a : E →ₗ[ℂ] F) (b : F →ₗ[ℂ] E) (N : ℕ) (hNE : Module.finrank ℂ E ≤ N)
    (hba : ∀ x ∈ LinearMap.range ((b.comp a) ^ N), a x ∈ LinearMap.range ((a.comp b) ^ N)) :
    Function.Injective (LinearMap.codRestrict (LinearMap.range ((a.comp b) ^ N))
      (a.comp (LinearMap.range ((b.comp a) ^ N)).subtype) fun x ↦ hba x.1 x.2) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨x, hx⟩ hax
  have hx0 : (b.comp a) x = 0 := by
    have hval : a x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hax)
    change b (a x) = 0; simp [hval]
  have hxN : ((b.comp a) ^ N) x = 0 := by
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · have : Subsingleton E := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero (hN0 ▸ hNE))
      exact Subsingleton.elim _ _
    · rw [show N = (N - 1) + 1 by omega, pow_succ, mul_apply_eq_comp, hx0, map_zero]
  have hmem : x ∈ LinearMap.ker ((b.comp a) ^ N) ⊓ LinearMap.range ((b.comp a) ^ N) := ⟨hxN, hx⟩
  rw [(fitting_isCompl_ker_range (b.comp a) N hNE).disjoint.eq_bot] at hmem
  exact Subtype.ext ((Submodule.mem_bot ℂ).mp hmem)

/-- Every pair of linear maps `(f, g)` between finite-dimensional complex vector spaces admits a
contragredient decomposition over `theorem3Row6Generators`. -/
theorem hasGenDecomp_all {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : W →ₗ[ℂ] V) (g : V →ₗ[ℂ] W) : HasGenDecomp f g := by
  let N := Module.finrank ℂ V + Module.finrank ℂ W
  let hV := f.comp g; let hW := g.comp f
  let V_nil := LinearMap.ker (hV ^ N); let V_inv := LinearMap.range (hV ^ N)
  let W_nil := LinearMap.ker (hW ^ N); let W_inv := LinearMap.range (hW ^ N)
  have hf_nil : ∀ w ∈ W_nil, f w ∈ V_nil := fun w hw ↦ by
    rw [LinearMap.mem_ker]; change ((f.comp g) ^ N) (f w) = 0
    rw [comp_pow_apply, show ((g.comp f) ^ N) w = 0 from LinearMap.mem_ker.mp hw, map_zero]
  have hf_inv : ∀ w ∈ W_inv, f w ∈ V_inv := by
    rintro _ ⟨w, rfl⟩; exact ⟨f w, comp_pow_apply f g N w⟩
  have hg_nil : ∀ v ∈ V_nil, g v ∈ W_nil := fun v hv ↦ by
    rw [LinearMap.mem_ker]; change ((g.comp f) ^ N) (g v) = 0
    rw [comp_pow_apply, show ((f.comp g) ^ N) v = 0 from LinearMap.mem_ker.mp hv, map_zero]
  have hg_inv : ∀ v ∈ V_inv, g v ∈ W_inv := by
    rintro _ ⟨v, rfl⟩; exact ⟨g v, comp_pow_apply g f N v⟩
  let f_nil := LinearMap.codRestrict V_nil (f.comp W_nil.subtype) fun w ↦ hf_nil w.1 w.2
  let g_nil := LinearMap.codRestrict W_nil (g.comp V_nil.subtype) fun v ↦ hg_nil v.1 v.2
  let f_inv := LinearMap.codRestrict V_inv (f.comp W_inv.subtype) fun w ↦ hf_inv w.1 w.2
  let g_inv := LinearMap.codRestrict W_inv (g.comp V_inv.subtype) fun v ↦ hg_inv v.1 v.2
  have hnil : IsNilpotent (gradedOp f_nil g_nil) := by
    refine ⟨2 * N, LinearMap.ext fun ⟨v, w⟩ ↦ ?_⟩
    have hpow : ∀ k, ((((gradedOp f_nil g_nil ^ (2 * k)) (v, w)).1 : V),
        (((gradedOp f_nil g_nil ^ (2 * k)) (v, w)).2 : W)) = ((hV ^ k) v.1, (hW ^ k) w.1) :=
      fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, pow_succ', pow_succ', mul_apply_eq_comp,
            mul_apply_eq_comp]
          have h1 : (((gradedOp f_nil g_nil ^ (2 * k)) (v, w)).1 : V) = (hV ^ k) v.1 :=
            congrArg Prod.fst ih
          have h2 : (((gradedOp f_nil g_nil ^ (2 * k)) (v, w)).2 : W) = (hW ^ k) w.1 :=
            congrArg Prod.snd ih
          have hstep :
              ((((gradedOp f_nil g_nil ((gradedOp f_nil g_nil ((gradedOp f_nil g_nil ^ (2 * k))
                (v, w))))).1 : V)),
              (((gradedOp f_nil g_nil ((gradedOp f_nil g_nil ((gradedOp f_nil g_nil ^ (2 * k))
                (v, w))))).2 : W))) = ((hV ^ (k + 1)) v.1, (hW ^ (k + 1)) w.1) := by
            change (f (g (((gradedOp f_nil g_nil ^ (2 * k)) (v, w)).1 : V)),
              g (f (((gradedOp f_nil g_nil ^ (2 * k)) (v, w)).2 : W))) =
                ((hV ^ (k + 1)) v.1, (hW ^ (k + 1)) w.1)
            simp [h1, h2, hV, hW, pow_succ', mul_apply_eq_comp]
          exact hstep
    have h := hpow N; rw [LinearMap.mem_ker.mp v.2, LinearMap.mem_ker.mp w.2] at h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hf_inj : Function.Injective f_inv :=
    inj_codRestrict_range f g N (Nat.le_add_left _ _) hf_inv
  have hg_inj : Function.Injective g_inv :=
    inj_codRestrict_range g f N (Nat.le_add_right _ _) hg_inv
  have hdim_eq : Module.finrank ℂ V_inv = Module.finrank ℂ W_inv :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hg_inj)
      (LinearMap.finrank_le_finrank_of_injective hf_inj)
  exact hasGenDecomp_of_isCompl (fitting_isCompl_ker_range hV N (Nat.le_add_right _ _))
    (fitting_isCompl_ker_range hW N (Nat.le_add_left _ _)) hf_nil hf_inv hg_nil hg_inv
    (hasGenDecomp_of_nilpotent _ f_nil g_nil le_rfl hnil)
    (hasGenDecomp_of_bijective
      ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq.symm).mp hf_inj⟩
      ⟨hg_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hg_inj⟩)

/-! ### Uniqueness Invariants: Nonzero Jordan Blocks & Graded Kernel Second Differences -/

private lemma jordanBlocks_blockDiagMat' {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Module.End.jordanBlocks (Matrix.toLin' (blockDiagMat A B)) =
      Module.End.jordanBlocks (Matrix.toLin' A) + Module.End.jordanBlocks (Matrix.toLin' B) := by
  let idx : Bool → Type := fun b ↦ match b with | true => Fin m | false => Fin n
  let _ : ∀ b, Fintype (idx b) := fun b ↦
    match b with | true => inferInstance | false => inferInstance
  let _ : ∀ b, DecidableEq (idx b) := fun b ↦
    match b with | true => inferInstance | false => inferInstance
  let blk : ∀ b : Bool, Matrix (idx b) (idx b) ℂ := fun b ↦ match b with | true => A | false => B
  let e : (Σ b : Bool, idx b) ≃ Fin (m + n) :=
    ({ toFun := fun p ↦ match p with | ⟨true, i⟩ => Sum.inl i | ⟨false, j⟩ => Sum.inr j
       invFun := fun s ↦ match s with | Sum.inl i => ⟨true, i⟩ | Sum.inr j => ⟨false, j⟩
       left_inv := fun ⟨b, _⟩ ↦ by cases b <;> rfl
       right_inv := fun s ↦ by cases s <;> rfl } : _ ≃ Fin m ⊕ Fin n).trans finSumFinEquiv
  have hmat : blockDiagMat A B = (Matrix.blockDiagonal' blk).reindex e e := by
    ext i j; rcases finSumFinEquiv.surjective i with ⟨si, rfl⟩
    rcases finSumFinEquiv.surjective j with ⟨sj, rfl⟩
    cases si <;> cases sj <;> simp [e, Matrix.blockDiagonal'_apply] <;> rfl
  have hconj : Matrix.toLin' ((Matrix.blockDiagonal' blk).reindex e e) =
      (LinearEquiv.funCongrLeft ℂ ℂ e.symm).conj (Matrix.toLin' (Matrix.blockDiagonal' blk)) := by
    rw [Matrix.toLin'_reindex]; exact LinearMap.ext fun _ ↦ rfl
  rw [hmat, hconj, Module.End.jordanBlocks_conj, Matrix.jordanBlocks_blockDiagonal']; simp; rfl

private lemma toBar_add_eq_swapProdMat (M₁ M₂ : Mat (SwapProd ℂ)) :
    (M₁ + M₂).toBar =
      (swapProdMat (blockDiagMat (matA M₁) (matA M₂))
        (blockDiagMat (matC M₁) (matC M₂))).toBar := by
  let M₁₂ := swapProdMat (blockDiagMat (matA M₁) (matA M₂)) (blockDiagMat (matC M₁) (matC M₂))
  refine Quotient.sound (s := Mat.unitaryEquivSetoid (SwapProd ℂ))
    (matUnitaryEquiv_of_linearEquiv
      (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (rfl : (M₁ + M₂).rows = M₁₂.rows)))
      (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (rfl : (M₁ + M₂).cols = M₁₂.cols)))
      (fun w ↦ ?_) (fun v ↦ ?_))
  · ext i
    simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
      matA_add, matA_swapProdMat]
    rfl
  · ext i
    simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
      matC_add, matC_swapProdMat]
    rfl

private noncomputable def nonzeroJordanBlocks : MatBar (SwapProd ℂ) →+ Multiset (ℂ × ℕ) := by
  classical
  exact
    { toFun := Quotient.lift (s := Mat.unitaryEquivSetoid (SwapProd ℂ))
        (fun M ↦ (Module.End.jordanBlocks (Matrix.toLin' (matA M * matC M))).filter (·.1 ≠ 0))
        (fun M₁ M₂ h ↦ by
          obtain ⟨eV, eW, hA, hC⟩ := linearEquiv_of_matUnitaryEquiv h
          have hconj : eV.conj (Matrix.toLin' (matA M₁ * matC M₁)) =
              Matrix.toLin' (matA M₂ * matC M₂) :=
            LinearMap.ext fun v ↦ by
              rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
                Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.comp_apply, LinearMap.comp_apply]
              exact (hA _).trans (congrArg _ ((hC _).trans (congrArg _ (eV.apply_symm_apply v))))
          rw [← hconj, Module.End.jordanBlocks_conj])
      map_zero' := by
        have h0 : Module.End.jordanBlocks
            (Matrix.toLin' (matA (0 : Mat (SwapProd ℂ)) * matC (0 : Mat (SwapProd ℂ)))) = 0 :=
          Multiset.eq_zero_iff_forall_notMem.mpr fun p hp ↦ by
            obtain ⟨_, -, hv0⟩ :=
              (Module.End.hasEigenvalue_of_mem_jordanBlocks hp).exists_hasEigenvector
            exact hv0 (funext fun i ↦ Fin.elim0 i)
        change (Module.End.jordanBlocks
          (Matrix.toLin' (matA (0 : Mat (SwapProd ℂ)) * matC (0 : Mat (SwapProd ℂ))))).filter
          (·.1 ≠ 0) = 0
        rw [h0]; rfl
      map_add' := fun x y ↦ Quotient.inductionOn₂ x y fun M₁ M₂ ↦ by
        let A := blockDiagMat (matA M₁) (matA M₂); let C := blockDiagMat (matC M₁) (matC M₂)
        change Quotient.lift (s := Mat.unitaryEquivSetoid (SwapProd ℂ))
          (fun M ↦ (Module.End.jordanBlocks (Matrix.toLin' (matA M * matC M))).filter (·.1 ≠ 0))
          _ (M₁ + M₂).toBar = _
        rw [toBar_add_eq_swapProdMat M₁ M₂]
        change (Module.End.jordanBlocks (Matrix.toLin' (A * C))).filter (·.1 ≠ 0) = _
        rw [blockDiagMat_mul, jordanBlocks_blockDiagMat', Multiset.filter_add]; rfl }

private noncomputable def swapProdOp (M : Mat (SwapProd ℂ)) :
    Module.End ℂ ((Fin M.rows → ℂ) × (Fin M.cols → ℂ)) :=
  gradedOp (Matrix.toLin' (matA M)) (Matrix.toLin' (matC M))

private noncomputable def kerDimLeft (j : ℕ) : MatBar (SwapProd ℂ) →+ ℕ where
  toFun := Quotient.lift (s := Mat.unitaryEquivSetoid (SwapProd ℂ))
    (fun M ↦ Module.finrank ℂ (LinearMap.ker (((swapProdOp M) ^ j).comp (LinearMap.inl ℂ _ _))))
    (fun M₁ M₂ h ↦ by
      obtain ⟨eV, eW, hA, hC⟩ := linearEquiv_of_matUnitaryEquiv h
      have hpow : ∀ k p, (LinearEquiv.prodCongr eV eW) (((swapProdOp M₁) ^ k) p) =
          ((swapProdOp M₂) ^ k) ((LinearEquiv.prodCongr eV eW) p) := fun k p ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
          have h1 : (LinearEquiv.prodCongr eV eW (((swapProdOp M₁) ^ k) p)).1 =
              (((swapProdOp M₂) ^ k) ((LinearEquiv.prodCongr eV eW) p)).1 := congrArg Prod.fst ih
          have h2 : (LinearEquiv.prodCongr eV eW (((swapProdOp M₁) ^ k) p)).2 =
              (((swapProdOp M₂) ^ k) ((LinearEquiv.prodCongr eV eW) p)).2 := congrArg Prod.snd ih
          refine Prod.ext ?_ ?_
          · change eV (Matrix.toLin' (matA M₁) (((swapProdOp M₁) ^ k) p).2) =
              Matrix.toLin' (matA M₂) (((swapProdOp M₂) ^ k) ((LinearEquiv.prodCongr eV eW) p)).2
            rw [hA]; exact congrArg (Matrix.toLin' (matA M₂)) h2
          · change eW (Matrix.toLin' (matC M₁) (((swapProdOp M₁) ^ k) p).1) =
              Matrix.toLin' (matC M₂) (((swapProdOp M₂) ^ k) ((LinearEquiv.prodCongr eV eW) p)).1
            rw [hC]; exact congrArg (Matrix.toLin' (matC M₂)) h1
      have hmap : (LinearMap.ker (((swapProdOp M₁) ^ j).comp (LinearMap.inl ℂ _ _))).map
          eV.toLinearMap = LinearMap.ker (((swapProdOp M₂) ^ j).comp (LinearMap.inl ℂ _ _)) := by
        ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
          LinearMap.inl_apply, LinearEquiv.coe_toLinearMap]
        refine ⟨?_, ?_⟩
        · rintro ⟨u, hu, rfl⟩
          have h1 := hpow j (u, 0); rw [hu, map_zero] at h1
          simpa [LinearEquiv.prodCongr_apply] using h1.symm
        · intro hv
          refine ⟨eV.symm v, ?_, eV.apply_symm_apply v⟩
          apply (LinearEquiv.prodCongr eV eW).injective
          rw [hpow j, map_zero]; simpa [LinearEquiv.prodCongr_apply] using hv
      exact (Submodule.equivMapOfInjective eV.toLinearMap eV.injective _).finrank_eq.trans
        (congrArg (fun S : Submodule ℂ _ ↦ Module.finrank ℂ S) hmap))
  map_zero' := by
    change Module.finrank ℂ (LinearMap.ker (((swapProdOp (0 : Mat (SwapProd ℂ))) ^ j).comp
      (LinearMap.inl ℂ _ _))) = 0
    have : Subsingleton (LinearMap.ker (((swapProdOp (0 : Mat (SwapProd ℂ))) ^ j).comp
        (LinearMap.inl ℂ _ _))) :=
      ⟨fun ⟨x, _⟩ ⟨y, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
    exact Module.finrank_zero_of_subsingleton
  map_add' x y := Quotient.inductionOn₂ x y fun M₁ M₂ ↦ by
    let A := blockDiagMat (matA M₁) (matA M₂); let C := blockDiagMat (matC M₁) (matC M₂)
    change Quotient.lift (s := Mat.unitaryEquivSetoid (SwapProd ℂ))
      (fun M ↦ Module.finrank ℂ (LinearMap.ker (((swapProdOp M) ^ j).comp (LinearMap.inl ℂ _ _))))
      _ (M₁ + M₂).toBar = _
    rw [toBar_add_eq_swapProdMat M₁ M₂]
    let op₁₂ : Module.End ℂ ((Fin (M₁.rows + M₂.rows) → ℂ) × (Fin (M₁.cols + M₂.cols) → ℂ)) :=
      gradedOp (Matrix.toLin' A) (Matrix.toLin' C)
    change Module.finrank ℂ (LinearMap.ker ((op₁₂ ^ j).comp (LinearMap.inl ℂ _ _))) = _
    let eV := prodFunEquivFinAdd M₁.rows M₂.rows; let eW := prodFunEquivFinAdd M₁.cols M₂.cols
    let e : (((Fin M₁.rows → ℂ) × (Fin M₁.cols → ℂ)) × ((Fin M₂.rows → ℂ) × (Fin M₂.cols → ℂ)))
        ≃ₗ[ℂ] ((Fin (M₁.rows + M₂.rows) → ℂ) × (Fin (M₁.cols + M₂.cols) → ℂ)) :=
      (LinearEquiv.prodProdProdComm ℂ (Fin M₁.rows → ℂ) (Fin M₁.cols → ℂ)
        (Fin M₂.rows → ℂ) (Fin M₂.cols → ℂ)).trans (LinearEquiv.prodCongr eV eW)
    have hpow : ∀ k p₁ p₂, (op₁₂ ^ k) (e (p₁, p₂)) =
        e (((swapProdOp M₁) ^ k) p₁, ((swapProdOp M₂) ^ k) p₂) := fun k p₁ p₂ ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
          mul_apply_eq_comp, ih]
        refine Prod.ext ?_ ?_
        · exact toLin'_blockDiagMat_apply (matA M₁) (matA M₂) _
        · exact toLin'_blockDiagMat_apply (matC M₁) (matC M₂) _
    have hmap : ((LinearMap.ker (((swapProdOp M₁) ^ j).comp (LinearMap.inl ℂ _ _))).prod
        (LinearMap.ker (((swapProdOp M₂) ^ j).comp (LinearMap.inl ℂ _ _)))).map eV.toLinearMap =
        LinearMap.ker ((op₁₂ ^ j).comp (LinearMap.inl ℂ _ _)) := by
      ext v; simp only [Submodule.mem_map, Submodule.mem_prod, LinearMap.mem_ker,
        LinearMap.comp_apply, LinearMap.inl_apply, LinearEquiv.coe_toLinearMap]
      have hiff : ∀ v₁ v₂, (op₁₂ ^ j) (eV (v₁, v₂), 0) = 0 ↔
          ((swapProdOp M₁) ^ j) (v₁, 0) = 0 ∧ ((swapProdOp M₂) ^ j) (v₂, 0) = 0 := fun v₁ v₂ ↦ by
        have h0 : (eV (v₁, v₂), (0 : Fin (M₁.cols + M₂.cols) → ℂ)) = e ((v₁, 0), (v₂, 0)) :=
          Prod.ext rfl (congrArg Prod.snd (map_zero e)).symm
        rw [h0, hpow j, show (0 : _ × _) = e (0, 0) from (map_zero e).symm, e.injective.eq_iff]
        exact ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
          fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨v₁, v₂⟩, ⟨h1, h2⟩, rfl⟩; exact (hiff v₁ v₂).mpr ⟨h1, h2⟩
      · intro hv
        refine ⟨eV.symm v, (hiff _ _).mp ?_, eV.apply_symm_apply v⟩
        rw [show (eV (eV.symm v), (0 : Fin (M₁.cols + M₂.cols) → ℂ)) = (v, 0)
          from Prod.ext (eV.apply_symm_apply v) rfl]; exact hv
    rw [← hmap, ← (Submodule.equivMapOfInjective eV.toLinearMap eV.injective _).finrank_eq,
      (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]; rfl

private noncomputable def kerDimRight (j : ℕ) : MatBar (SwapProd ℂ) →+ ℕ :=
  (kerDimLeft j).comp swapProdBarAdj

private lemma kerDimLeft_swapProdBarAdj (j : ℕ) (M : Mat (SwapProd ℂ)) :
    kerDimLeft j (swapProdBarAdj M.toBar) =
      Module.finrank ℂ (LinearMap.ker (((swapProdOp M) ^ j).comp (LinearMap.inr ℂ _ _))) := by
  change Module.finrank ℂ
    (LinearMap.ker (((swapProdOp ⟨M.cols, M.rows, M.matrixᴴ⟩) ^ j).comp
      (LinearMap.inl ℂ _ _))) = _
  let sw := LinearEquiv.prodComm ℂ (Fin M.cols → ℂ) (Fin M.rows → ℂ)
  have hpow : ∀ k (p : (Fin M.cols → ℂ) × (Fin M.rows → ℂ)),
      sw (((swapProdOp ⟨M.cols, M.rows, M.matrixᴴ⟩) ^ k) p) =
        ((swapProdOp M) ^ k) (sw p) := fun k p ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change sw ((swapProdOp ⟨M.cols, M.rows, M.matrixᴴ⟩)
        (((swapProdOp ⟨M.cols, M.rows, M.matrixᴴ⟩) ^ k) p)) =
        (swapProdOp M) (((swapProdOp M) ^ k) (sw p))
      rw [← ih]; rcases (swapProdOp ⟨M.cols, M.rows, M.matrixᴴ⟩ ^ k) p with ⟨a, b⟩; ext <;> rfl
  refine congrArg (fun S : Submodule ℂ (Fin M.cols → ℂ) ↦ Module.finrank ℂ S) ?_
  ext w
  change ((swapProdOp ⟨M.cols, M.rows, M.matrixᴴ⟩) ^ j) (w, (0 : Fin M.rows → ℂ)) = 0 ↔
    ((swapProdOp M) ^ j) ((0 : Fin M.rows → ℂ), w) = 0
  have hsw0 : sw (w, (0 : Fin M.rows → ℂ)) = ((0 : Fin M.rows → ℂ), w) := rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := hpow j (w, (0 : Fin M.rows → ℂ))
    rw [h, map_zero, hsw0] at h1; exact h1.symm
  · apply sw.injective; have h1 := hpow j (w, (0 : Fin M.rows → ℂ))
    rw [hsw0] at h1; exact h1.trans (h.trans (map_zero sw).symm)

private lemma kerDimRight_swapProdBarAdj (j : ℕ) (x : MatBar (SwapProd ℂ)) :
    kerDimRight j (swapProdBarAdj x) = kerDimLeft j x :=
  Quotient.inductionOn x fun M ↦ by
    change kerDimLeft j (swapProdMatAdj (swapProdMatAdj M)).toBar = kerDimLeft j M.toBar
    rw [swapProdMatAdj_involutive]

private noncomputable def countStartV (L : ℕ) : MatBar (SwapProd ℂ) →+ ℤ where
  toFun x := ((kerDimLeft L x : ℤ) - (kerDimLeft (L - 1) x : ℤ)) -
    ((kerDimRight (L + 1) x : ℤ) - (kerDimRight L x : ℤ))
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Nat.cast_add]; ring

private noncomputable def countStartW (L : ℕ) : MatBar (SwapProd ℂ) →+ ℤ :=
  (countStartV L).comp swapProdBarAdj

private lemma countStartW_apply (L : ℕ) (x : MatBar (SwapProd ℂ)) :
    countStartW L x = ((kerDimRight L x : ℤ) - (kerDimRight (L - 1) x : ℤ)) -
      ((kerDimLeft (L + 1) x : ℤ) - (kerDimLeft L x : ℤ)) := by
  change countStartV L (swapProdBarAdj x) = _
  dsimp [countStartV]; rw [kerDimRight_swapProdBarAdj, kerDimRight_swapProdBarAdj]; rfl

private lemma nonzeroJordanBlocks_invGen {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    nonzeroJordanBlocks (invGen m r θ).toBar =
      {(((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2, m)} := by
  classical
  let lam : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hlam : lam ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  obtain ⟨P, hP⟩ := isSimilar_jordanFormBlock_sq (m := m) hlam
  have horb : Matrix.jordanFormBlock (lam ^ 2) m ∈
      MulAction.orbit (ConjAct (GL (Fin m) ℂ)) ((Matrix.jordanFormBlock lam m) ^ 2) :=
    MulAction.mem_orbit_iff.mpr ⟨ConjAct.toConjAct P, by
      rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]; exact hP⟩
  change (Module.End.jordanBlocks
    (Matrix.toLin' (Matrix.jordanFormBlock lam m * Matrix.jordanFormBlock lam m))).filter
    (·.1 ≠ 0) = _
  rw [← sq, Matrix.mem_orbit_gl_iff_jordanBlocks_eq.mp horb,
    Matrix.jordanBlocks_toLin'_jordanFormBlock_of_pos _ hm, Multiset.filter_singleton,
    ite_eq_left_iff.mpr (fun h ↦ absurd (pow_ne_zero 2 hlam) h)]

private lemma countStart_invGen {m : ℕ} {r : ℝ} (hr : 0 < r) (θ : ℝ) (L : ℕ) :
    countStartV L (invGen m r θ).toBar = 0 ∧ countStartW L (invGen m r θ).toBar = 0 := by
  let lam : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hlam : lam ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hJ_inj : Function.Injective (Matrix.toLin' (Matrix.jordanFormBlock lam m)) :=
    toLin'_injective_of_isUnit (Matrix.isUnit_jordanFormBlock_of_isUnit hlam.isUnit m)
  have hT_inj : Function.Injective (swapProdOp (invGen m r θ)) := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    have h1 : (swapProdOp (invGen m r θ) (a₁, b₁)).1 =
        (swapProdOp (invGen m r θ) (a₂, b₂)).1 := congrArg Prod.fst h
    have h2 : (swapProdOp (invGen m r θ) (a₁, b₁)).2 =
        (swapProdOp (invGen m r θ) (a₂, b₂)).2 := congrArg Prod.snd h
    exact Prod.ext (hJ_inj h2) (hJ_inj h1)
  have hker0 : ∀ j,
      kerDimLeft j (invGen m r θ).toBar = 0 ∧ kerDimRight j (invGen m r θ).toBar = 0 := fun j ↦ by
    have hpow : Function.Injective ((swapProdOp (invGen m r θ)) ^ j) := by
      induction j with
      | zero => exact Function.injective_id
      | succ j ih => rw [pow_succ']; exact hT_inj.comp ih
    have hinjL :
        Function.Injective (((swapProdOp (invGen m r θ)) ^ j).comp (LinearMap.inl ℂ _ _)) :=
      fun _ _ h ↦ (Prod.mk.inj (hpow h)).1
    have hinjR :
        Function.Injective (((swapProdOp (invGen m r θ)) ^ j).comp (LinearMap.inr ℂ _ _)) :=
      fun _ _ h ↦ (Prod.mk.inj (hpow h)).2
    exact ⟨by change Module.finrank ℂ _ = 0; rw [LinearMap.ker_eq_bot.mpr hinjL, finrank_bot],
      by rw [kerDimRight, AddMonoidHom.comp_apply, kerDimLeft_swapProdBarAdj,
        LinearMap.ker_eq_bot.mpr hinjR, finrank_bot]⟩
  exact ⟨by dsimp [countStartV]; simp [(hker0 L).1, (hker0 (L - 1)).1, (hker0 (L + 1)).2,
      (hker0 L).2],
    by rw [countStartW_apply]; simp [(hker0 L).2, (hker0 (L - 1)).2, (hker0 (L + 1)).1,
      (hker0 L).1]⟩

private lemma nonzeroJordanBlocks_eq_zero_of_nilpotent (M : Mat (SwapProd ℂ))
    (hnil : IsNilpotent (swapProdOp M)) : nonzeroJordanBlocks M.toBar = 0 := by
  classical
  rcases hnil with ⟨k, hk⟩
  have hAC_nil : (Matrix.toLin' (matA M * matC M)) ^ k = 0 := LinearMap.ext fun v ↦ by
    have hpow : ∀ r, ((swapProdOp M) ^ (2 * r)) (v, 0) =
        (((Matrix.toLin' (matA M * matC M)) ^ r) v, 0) := fun r ↦ by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, pow_succ', pow_succ', pow_succ',
          mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, ih]
        ext <;> simp [swapProdOp, gradedOp_apply, Matrix.toLin'_mul]
    have h2k : ((swapProdOp M) ^ (2 * k)) (v, 0) = 0 := by
      rw [show 2 * k = k + k by omega, pow_add, mul_apply_eq_comp, hk]; simp
    rw [hpow k] at h2k; exact congrArg Prod.fst h2k
  change (Module.End.jordanBlocks (Matrix.toLin' (matA M * matC M))).filter (·.1 ≠ 0) = 0
  refine Multiset.eq_zero_iff_forall_notMem.mpr fun p hp ↦ ?_
  rw [Multiset.mem_filter] at hp
  obtain ⟨v, hv, hv0⟩ := (Module.End.hasEigenvalue_of_mem_jordanBlocks hp.1).exists_hasEigenvector
  have hact : ∀ r, ((Matrix.toLin' (matA M * matC M)) ^ r) v = p.1 ^ r • v := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, Module.End.mem_eigenspace_iff.mp hv,
        smul_smul, ← pow_succ]
  have h0 := hact k; rw [hAC_nil, LinearMap.zero_apply] at h0
  exact hv0 ((smul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero k hp.2))

private lemma finrank_ker_of_basis_shift {n m : ℕ} {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (bE : Module.Basis (Fin n) ℂ E) (bF : Module.Basis (Fin m) ℂ F)
    (φ : E →ₗ[ℂ] F) (s : ℕ)
    (hφ : ∀ k : Fin n, φ (bE k) = if h : k.1 + s < m then bF ⟨k.1 + s, h⟩ else 0) :
    Module.finrank ℂ (LinearMap.ker φ) = n - min n (m - s) := by
  let S : Set (Fin n) := {k | ¬ (k.1 + s < m)}
  have hker : LinearMap.ker φ = Submodule.span ℂ (Set.range (bE ∘ (Subtype.val : S → Fin n))) := by
    ext x; rw [LinearMap.mem_ker]
    have hφx : φ x = ∑ k : Fin n, bE.repr x k •
        if h : k.1 + s < m then bF ⟨k.1 + s, h⟩ else 0 := by
      conv_lhs => rw [← bE.sum_repr x]
      rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hφ k]
    constructor
    · intro h0
      have hzero : ∀ k : Fin n, k.1 + s < m → bE.repr x k = 0 := fun k hk ↦ by
        have hrepr := congrArg (fun y ↦ bF.equivFun y ⟨k.1 + s, hk⟩) (hφx.symm.trans h0)
        rw [map_zero, map_sum, Finset.sum_apply, Finset.sum_eq_single k] at hrepr
        · simpa [hk, bF.equivFun_self] using hrepr
        · intro j _ hjk
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
          by_cases hj : j.1 + s < m
          · have hne : (⟨j.1 + s, hj⟩ : Fin m) ≠ ⟨k.1 + s, hk⟩ := fun heq ↦
              hjk (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
            rw [dite_eq_left_of_eq_true (eq_true hj)]
            change bE.repr x j * bF.equivFun (bF ⟨j.1 + s, hj⟩) ⟨k.1 + s, hk⟩ = 0
            rw [bF.equivFun_apply, bF.repr_self, Finsupp.single_apply,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
          · simp [hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [← bE.sum_repr x]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      by_cases hk : k.1 + s < m
      · rw [hzero k hk, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
    · intro hx
      refine Submodule.span_induction (p := fun y _ ↦ φ y = 0) ?_ (map_zero φ)
        (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun c _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hx
      rintro _ ⟨⟨k, hk⟩, rfl⟩
      simp only [Function.comp_apply]; rw [hφ k, dite_eq_right (fun h ↦ absurd h hk)]
  rw [hker, finrank_span_eq_card (bE.linearIndependent.comp Subtype.val Subtype.val_injective)]
  classical
  rw [Fintype.card_subtype]
  refine (Finset.card_bij (t := Finset.Ico (min n (m - s)) n) (fun k _ ↦ k.1)
    (fun k hk ↦ Finset.mem_Ico.mpr ⟨by simp only [S, Set.mem_ofPred_eq, Finset.mem_filter,
        Finset.mem_univ, true_and] at hk; omega, k.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun a ha ↦ ?_)).trans (Nat.card_Ico _ _)
  rcases Finset.mem_Ico.mp ha with ⟨h1, h2⟩
  refine ⟨⟨a, h2⟩, ?_, rfl⟩
  simp only [S, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private lemma ker_eq_ker_fst {E V W : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ψ : E →ₗ[ℂ] V × W) (h : ∀ x, (ψ x).2 = 0) :
    LinearMap.ker ψ = LinearMap.ker ((LinearMap.fst ℂ V W).comp ψ) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.fst_apply]
  exact ⟨fun hx ↦ by rw [hx]; rfl, fun hx ↦ Prod.ext hx (h x)⟩

private lemma ker_eq_ker_snd {E V W : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ψ : E →ₗ[ℂ] V × W) (h : ∀ x, (ψ x).1 = 0) :
    LinearMap.ker ψ = LinearMap.ker ((LinearMap.snd ℂ V W).comp ψ) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.snd_apply]
  exact ⟨fun hx ↦ by rw [hx]; rfl, fun hx ↦ Prod.ext (h x) hx⟩

private lemma countStart_of_chain_basis (M : Mat (SwapProd ℂ)) {L₀ : ℕ} (hL₀ : 0 < L₀)
    (bV : Module.Basis (Fin ((L₀ + 1) / 2)) ℂ (Fin M.rows → ℂ))
    (bW : Module.Basis (Fin (L₀ / 2)) ℂ (Fin M.cols → ℂ))
    (hf : ∀ k : Fin (L₀ / 2), Matrix.toLin' (matA M) (bW k) =
      if hk : k.1 + 1 < (L₀ + 1) / 2 then bV ⟨k.1 + 1, hk⟩ else 0)
    (hg : ∀ k : Fin ((L₀ + 1) / 2), Matrix.toLin' (matC M) (bV k) =
      if hk : k.1 < L₀ / 2 then bW ⟨k.1, hk⟩ else 0) :
    IsNilpotent (swapProdOp M) ∧
    (∀ L : ℕ, 0 < L → countStartV L M.toBar = if L = L₀ then 1 else 0) ∧
    (∀ L : ℕ, 0 < L → countStartW L M.toBar = 0) := by
  let T := swapProdOp M
  have hTV : ∀ k : Fin ((L₀ + 1) / 2),
      T (bV k, 0) = if h : k.1 < L₀ / 2 then (0, bW ⟨k.1, h⟩) else 0 := fun k ↦ by
    simp only [T, swapProdOp, gradedOp_apply, map_zero, hg k]
    split_ifs <;> rfl
  have hTW : ∀ k : Fin (L₀ / 2),
      T (0, bW k) = if h : k.1 + 1 < (L₀ + 1) / 2 then (bV ⟨k.1 + 1, h⟩, 0) else 0 := fun k ↦ by
    simp only [T, swapProdOp, gradedOp_apply, map_zero, hf k]
    split_ifs <;> rfl
  have hpowE : ∀ r : ℕ,
      (∀ k : Fin ((L₀ + 1) / 2), (T ^ (2 * r)) (bV k, 0) =
        if h : k.1 + r < (L₀ + 1) / 2 then (bV ⟨k.1 + r, h⟩, 0) else 0) ∧
      (∀ k : Fin (L₀ / 2), (T ^ (2 * r)) (0, bW k) =
        if h : k.1 + r < L₀ / 2 then (0, bW ⟨k.1 + r, h⟩) else 0) := fun r ↦ by
    induction r with
    | zero => exact ⟨fun k ↦ by simp [k.isLt], fun k ↦ by simp [k.isLt]⟩
    | succ r ih =>
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, pow_succ', pow_succ', mul_apply_eq_comp,
          mul_apply_eq_comp, ih.1 k]
        split_ifs with h1 h2 h2
        · rw [hTV]; split_ifs with h3
          · rw [hTW]; simp [h2, Nat.add_assoc]
          · dsimp only at h3; omega
        · rw [hTV]; split_ifs with h3
          · rw [hTW]; simp [show ¬ (k.1 + r + 1 < (L₀ + 1) / 2) by omega]
          · exact map_zero T
        · omega
        · simp
      · rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, pow_succ', pow_succ', mul_apply_eq_comp,
          mul_apply_eq_comp, ih.2 k]
        split_ifs with h1 h2 h2
        · rw [hTW]; split_ifs with h3
          · rw [hTV]; simp [h2, Nat.add_assoc]
          · dsimp only at h3; omega
        · rw [hTW]; split_ifs with h3
          · rw [hTV]; simp [show ¬ (k.1 + r + 1 < L₀ / 2) by omega]
          · exact map_zero T
        · omega
        · simp
  have hnil : IsNilpotent T := by
    refine ⟨2 * L₀, LinearMap.ext fun ⟨v, w⟩ ↦ ?_⟩
    have hL : (T ^ (2 * L₀)).comp (LinearMap.inl ℂ _ _) = 0 := bV.ext fun k ↦ by
      simp [LinearMap.comp_apply, (hpowE L₀).1 k, show ¬ (k.1 + L₀ < (L₀ + 1) / 2) by omega]
    have hR : (T ^ (2 * L₀)).comp (LinearMap.inr ℂ _ _) = 0 := bW.ext fun k ↦ by
      simp [LinearMap.comp_apply, (hpowE L₀).2 k, show ¬ (k.1 + L₀ < L₀ / 2) by omega]
    rw [show (v, w) = (v, 0) + (0, w) by ext <;> simp, map_add,
      show (T ^ (2 * L₀)) (v, 0) = 0 from LinearMap.congr_fun hL v,
      show (T ^ (2 * L₀)) (0, w) = 0 from LinearMap.congr_fun hR w, add_zero, LinearMap.zero_apply]
  have hkerL : ∀ j, kerDimLeft j M.toBar = min ((j + L₀ % 2) / 2) ((L₀ + 1) / 2) := fun j ↦ by
    change Module.finrank ℂ (LinearMap.ker ((T ^ j).comp (LinearMap.inl ℂ _ _))) = _
    rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [show r + r = 2 * r by omega]
      rw [ker_eq_ker_fst ((T ^ (2 * r)).comp (LinearMap.inl ℂ _ _))
          ((gradedOp_pow_parity _ _ (2 * r)).1 (even_two_mul r)).1,
        finrank_ker_of_basis_shift bV bV _ r (fun k ↦ by
          simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.fst_apply, (hpowE r).1 k]
          split_ifs <;> rfl)]
      omega
    · rw [ker_eq_ker_snd ((T ^ (2 * r + 1)).comp (LinearMap.inl ℂ _ _))
          ((gradedOp_pow_parity _ _ (2 * r + 1)).2 (odd_two_mul_add_one r)).1,
        finrank_ker_of_basis_shift bV bW _ r (fun k ↦ by
          simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.snd_apply, pow_succ',
            mul_apply_eq_comp, (hpowE r).1 k]
          split_ifs with h1 h2 h2
          · rw [hTV]; simp [h2]
          · rw [hTV]; simp [h2]
          · omega
          · simp)]
      omega
  have hkerR : ∀ j, kerDimRight j M.toBar = min ((j + (1 - L₀ % 2)) / 2) (L₀ / 2) := fun j ↦ by
    rw [kerDimRight, AddMonoidHom.comp_apply, kerDimLeft_swapProdBarAdj]
    rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [show r + r = 2 * r by omega]
      rw [ker_eq_ker_snd ((T ^ (2 * r)).comp (LinearMap.inr ℂ _ _))
          ((gradedOp_pow_parity _ _ (2 * r)).1 (even_two_mul r)).2,
        finrank_ker_of_basis_shift bW bW _ r (fun k ↦ by
          simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.snd_apply, (hpowE r).2 k]
          split_ifs <;> rfl)]
      omega
    · rw [ker_eq_ker_fst ((T ^ (2 * r + 1)).comp (LinearMap.inr ℂ _ _))
          ((gradedOp_pow_parity _ _ (2 * r + 1)).2 (odd_two_mul_add_one r)).2,
        finrank_ker_of_basis_shift bW bV _ (r + 1) (fun k ↦ by
          simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.fst_apply, pow_succ',
            mul_apply_eq_comp, (hpowE r).2 k]
          split_ifs with h1 h2 h2
          · rw [hTW]; simp [h2, Nat.add_assoc]
          · rw [hTW]; simp [show ¬ (k.1 + r + 1 < (L₀ + 1) / 2) by omega]
          · omega
          · simp)]
      omega
  refine ⟨hnil, fun L hL ↦ ?_, fun L hL ↦ ?_⟩
  · dsimp [countStartV]; simp only [hkerL, hkerR]; split_ifs <;> omega
  · rw [countStartW_apply]; simp only [hkerL, hkerR]; omega

private lemma inv_chainGen {L₀ : ℕ} (hL₀ : 0 < L₀) :
    nonzeroJordanBlocks (chainGen L₀).toBar = 0 ∧
    (∀ L, 0 < L → countStartV L (chainGen L₀).toBar = if L = L₀ then 1 else 0) ∧
    (∀ L, 0 < L → countStartW L (chainGen L₀).toBar = 0) := by
  obtain ⟨-, bV, bW, hf, hg⟩ := chainGen_mem_and_basis hL₀
  have h := countStart_of_chain_basis (chainGen L₀) hL₀ bV bW hf hg
  exact ⟨nonzeroJordanBlocks_eq_zero_of_nilpotent _ h.1, h.2.1, h.2.2⟩

private lemma inv_swapProdMatAdj {M : Mat (SwapProd ℂ)} {L₀ : ℕ}
    (h : nonzeroJordanBlocks M.toBar = 0 ∧
      (∀ L, 0 < L → countStartV L M.toBar = if L = L₀ then 1 else 0) ∧
      (∀ L, 0 < L → countStartW L M.toBar = 0)) :
    nonzeroJordanBlocks (swapProdMatAdj M).toBar = 0 ∧
    (∀ L, 0 < L → countStartV L (swapProdMatAdj M).toBar = 0) ∧
    (∀ L, 0 < L → countStartW L (swapProdMatAdj M).toBar = if L = L₀ then 1 else 0) := by
  classical
  refine ⟨?_, fun L hL ↦ h.2.2 L hL, fun L hL ↦ ?_⟩
  · change (Module.End.jordanBlocks (Matrix.toLin' (matC M * matA M))).filter (·.1 ≠ 0) = 0
    refine Multiset.eq_zero_iff_forall_notMem.mpr fun p hp ↦ ?_
    rw [Multiset.mem_filter] at hp
    obtain ⟨w, hw, hw0⟩ := (Module.End.hasEigenvalue_of_mem_jordanBlocks hp.1).exists_hasEigenvector
    have hw_eq : Matrix.toLin' (matC M) (Matrix.toLin' (matA M) w) = p.1 • w := by
      simpa [Matrix.toLin'_mul] using Module.End.mem_eigenspace_iff.mp hw
    have hAw_ne : Matrix.toLin' (matA M) w ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hw_eq; exact hw0 ((smul_eq_zero.mp hw_eq.symm).resolve_left hp.2)
    have heig : Module.End.HasEigenvalue (Matrix.toLin' (matA M * matC M)) p.1 :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨by rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_mul, LinearMap.comp_apply, hw_eq,
          map_smul], hAw_ne⟩
    obtain ⟨q, hq, hq1⟩ := (Module.End.hasEigenvalue_iff_exists_mem_jordanBlocks _ _).mp heig
    have hmem : q ∈ nonzeroJordanBlocks M.toBar := Multiset.mem_filter.mpr ⟨hq, hq1 ▸ hp.2⟩
    rw [h.1] at hmem; exact Multiset.notMem_zero _ hmem
  · change countStartV L (swapProdMatAdj (swapProdMatAdj M)).toBar = _
    rw [swapProdMatAdj_involutive]; exact h.2.1 L hL

private lemma inv_zeroOneZero :
    nonzeroJordanBlocks (Mat.zeroOneZero (SwapProd ℂ)).toBar = 0 ∧
    (∀ L, 0 < L → countStartV L (Mat.zeroOneZero (SwapProd ℂ)).toBar = if L = 1 then 1 else 0) ∧
    (∀ L, 0 < L → countStartW L (Mat.zeroOneZero (SwapProd ℂ)).toBar = 0) := by
  have h := inv_chainGen one_pos; rw [chainGen_def] at h; simp only [↓reduceIte] at h; exact h

private lemma inv_nilLeftGen {m : ℕ} (hm : 0 < m) :
    nonzeroJordanBlocks (nilLeftGen m).toBar = 0 ∧
    (∀ L, 0 < L → countStartV L (nilLeftGen m).toBar = if L = 2 * m then 1 else 0) ∧
    (∀ L, 0 < L → countStartW L (nilLeftGen m).toBar = 0) := by
  have h := inv_chainGen (by omega : 0 < 2 * m)
  rwa [show chainGen (2 * m) = nilLeftGen m by
    rw [chainGen_def]; simp [show 2 * m ≠ 1 by omega, show 2 * m / 2 = m by omega]] at h

private lemma inv_tallGen {m : ℕ} (hm : 0 < m) :
    nonzeroJordanBlocks (tallGen m).toBar = 0 ∧
    (∀ L, 0 < L → countStartV L (tallGen m).toBar = if L = 2 * m + 1 then 1 else 0) ∧
    (∀ L, 0 < L → countStartW L (tallGen m).toBar = 0) := by
  have h := inv_chainGen (by omega : 0 < 2 * m + 1)
  rwa [show chainGen (2 * m + 1) = tallGen m by
    rw [chainGen_def]
    simp [hm.ne', show ¬ Even (2 * m + 1) from fun ⟨k, hk⟩ ↦ by omega,
      show (2 * m + 1) / 2 = m by omega]] at h

private lemma inv_zeroZeroOne :
    nonzeroJordanBlocks (Mat.zeroZeroOne (SwapProd ℂ)).toBar = 0 ∧
    (∀ L, 0 < L → countStartV L (Mat.zeroZeroOne (SwapProd ℂ)).toBar = 0) ∧
    (∀ L, 0 < L → countStartW L (Mat.zeroZeroOne (SwapProd ℂ)).toBar = if L = 1 then 1 else 0) := by
  rw [show Mat.zeroZeroOne (SwapProd ℂ) = swapProdMatAdj (Mat.zeroOneZero (SwapProd ℂ)) from
    Mat.ext rfl rfl (by ext i j <;> exact Fin.elim0 i)]
  exact inv_swapProdMatAdj inv_zeroOneZero

private lemma inv_nilRightGen {m : ℕ} (hm : 0 < m) :
    nonzeroJordanBlocks (nilRightGen m).toBar = 0 ∧
    (∀ L, 0 < L → countStartV L (nilRightGen m).toBar = 0) ∧
    (∀ L, 0 < L → countStartW L (nilRightGen m).toBar = if L = 2 * m then 1 else 0) := by
  rw [show nilRightGen m = swapProdMatAdj (nilLeftGen m) from Mat.ext rfl rfl (by ext i j <;> rfl)]
  exact inv_swapProdMatAdj (inv_nilLeftGen hm)

private lemma inv_wideGen {m : ℕ} (hm : 0 < m) :
    nonzeroJordanBlocks (wideGen m).toBar = 0 ∧
    (∀ L, 0 < L → countStartV L (wideGen m).toBar = 0) ∧
    (∀ L, 0 < L → countStartW L (wideGen m).toBar = if L = 2 * m + 1 then 1 else 0) := by
  rw [show wideGen m = swapProdMatAdj (tallGen m) from Mat.ext rfl rfl (by ext i j <;> rfl)]
  exact inv_swapProdMatAdj (inv_tallGen hm)

private lemma half_angle_sq_inj {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hθ₁ : 0 ≤ θ₁ ∧ θ₁ < Real.pi) (hθ₂ : 0 ≤ θ₂ ∧ θ₂ < Real.pi)
    (heq : ((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)) ^ 2 =
      ((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) ^ 2) : r₁ = r₂ ∧ θ₁ = θ₂ := by
  have hnorm : r₁ ^ 2 = r₂ ^ 2 := by
    simpa [abs_of_pos hr₁, abs_of_pos hr₂] using congrArg (fun z : ℂ ↦ ‖z‖) heq
  have hr : r₁ = r₂ := by nlinarith
  subst hr
  have hexp : Complex.exp ((2 * θ₁ : ℝ) * Complex.I) = Complex.exp ((2 * θ₂ : ℝ) * Complex.I) := by
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at heq
    simpa [mul_assoc] using mul_left_cancel₀
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr₁.ne')) heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him : 2 * θ₁ = 2 * θ₂ + (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.add_im] using congrArg Complex.im hk
  have h1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [Real.pi_pos])
  have h2 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by nlinarith [Real.pi_pos])
  have hk0 : k = 0 := by omega
  subst hk0; simp at him; exact ⟨rfl, by linarith⟩

private lemma count_eq_of_unique_one [DecidableEq theorem3Row6Generators]
    {s₁ s₂ : Multiset theorem3Row6Generators}
    (h : freeAbelianEval theorem3Row6Generators s₁ = freeAbelianEval theorem3Row6Generators s₂)
    (g : theorem3Row6Generators) (φ : MatBar (SwapProd ℂ) →+ ℤ)
    (hg : φ g.1 = 1) (hzero : ∀ p : theorem3Row6Generators, φ p.1 = 0 ∨ p = g) :
    s₁.count g = s₂.count g := by
  have heval : ∀ s : Multiset theorem3Row6Generators,
      φ (freeAbelianEval theorem3Row6Generators s) = (s.count g : ℤ) := fun s ↦ by
    refine Multiset.induction_on s (by simp) fun p t ih ↦ ?_
    rw [← Multiset.singleton_add, map_add, map_add, freeAbelianEval_singleton, ih,
      Multiset.count_add, Multiset.count_singleton]
    by_cases hpg : p = g
    · subst hpg; simp [hg]
    · simp [Ne.symm hpg, (hzero p).resolve_right hpg]
  have hc := congrArg φ h; rw [heval s₁, heval s₂] at hc; exact Int.ofNat.inj hc

private lemma countStartV_ne_zero_iff {L : ℕ} (hL : 0 < L) (p : theorem3Row6Generators) :
    countStartV L p.1 = 0 ∨
      ((L = 1 ∧ p.1 = (Mat.zeroOneZero (SwapProd ℂ)).toBar) ∨
       (∃ m, 0 < m ∧ L = 2 * m ∧ p.1 = (nilLeftGen m).toBar) ∨
       (∃ m, 0 < m ∧ L = 2 * m + 1 ∧ p.1 = (tallGen m).toBar)) := by
  rcases p with ⟨b, hb⟩
  rcases hb with (((((⟨m', hm', r', hr', θ', hθ', rfl⟩ | ⟨m', hm', rfl⟩) | ⟨m', hm', rfl⟩) |
      ⟨m', hm', rfl⟩) | ⟨m', hm', rfl⟩) | (rfl | rfl))
  · exact Or.inl (countStart_invGen (m := m') hr' θ' L).1
  · exact Or.inl ((inv_wideGen hm').2.1 L hL)
  · by_cases hEq : L = 2 * m' + 1
    · exact Or.inr (Or.inr (Or.inr ⟨m', hm', hEq, rfl⟩))
    · exact Or.inl (by simp [(inv_tallGen hm').2.1 L hL, hEq])
  · by_cases hEq : L = 2 * m'
    · exact Or.inr (Or.inr (Or.inl ⟨m', hm', hEq, rfl⟩))
    · exact Or.inl (by simp [(inv_nilLeftGen hm').2.1 L hL, hEq])
  · exact Or.inl ((inv_nilRightGen hm').2.1 L hL)
  · by_cases hEq : L = 1
    · exact Or.inr (Or.inl ⟨hEq, rfl⟩)
    · exact Or.inl (by simp [inv_zeroOneZero.2.1 L hL, hEq])
  · exact Or.inl (inv_zeroZeroOne.2.1 L hL)

private lemma countStartW_ne_zero_iff {L : ℕ} (hL : 0 < L) (p : theorem3Row6Generators) :
    countStartW L p.1 = 0 ∨
      ((L = 1 ∧ p.1 = (Mat.zeroZeroOne (SwapProd ℂ)).toBar) ∨
       (∃ m, 0 < m ∧ L = 2 * m ∧ p.1 = (nilRightGen m).toBar) ∨
       (∃ m, 0 < m ∧ L = 2 * m + 1 ∧ p.1 = (wideGen m).toBar)) := by
  rcases p with ⟨b, hb⟩
  rcases hb with (((((⟨m', hm', r', hr', θ', hθ', rfl⟩ | ⟨m', hm', rfl⟩) | ⟨m', hm', rfl⟩) |
      ⟨m', hm', rfl⟩) | ⟨m', hm', rfl⟩) | (rfl | rfl))
  · exact Or.inl (countStart_invGen (m := m') hr' θ' L).2
  · by_cases hEq : L = 2 * m' + 1
    · exact Or.inr (Or.inr (Or.inr ⟨m', hm', hEq, rfl⟩))
    · exact Or.inl (by simp [(inv_wideGen hm').2.2 L hL, hEq])
  · exact Or.inl ((inv_tallGen hm').2.2 L hL)
  · exact Or.inl ((inv_nilLeftGen hm').2.2 L hL)
  · by_cases hEq : L = 2 * m'
    · exact Or.inr (Or.inr (Or.inl ⟨m', hm', hEq, rfl⟩))
    · exact Or.inl (by simp [(inv_nilRightGen hm').2.2 L hL, hEq])
  · exact Or.inl (inv_zeroOneZero.2.2 L hL)
  · by_cases hEq : L = 1
    · exact Or.inr (Or.inl ⟨hEq, rfl⟩)
    · exact Or.inl (by simp [inv_zeroZeroOne.2.2 L hL, hEq])

private lemma freeAbelianEval_theorem3Row6_injective :
    Function.Injective (freeAbelianEval theorem3Row6Generators) := by
  classical
  intro s₁ s₂ h; refine Multiset.ext.mpr fun ⟨a, ha⟩ ↦ ?_
  have hmem := ha
  rcases ha with (((((⟨m, hm, r, hr, θ, hθ, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩) |
      ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩) | (rfl | rfl))
  · let target : ℂ × ℕ := (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2, m)
    let φ : MatBar (SwapProd ℂ) →+ ℤ :=
      { toFun := fun x ↦ ((nonzeroJordanBlocks x).count target : ℤ)
        map_zero' := by simp
        map_add' := fun x y ↦ by simp [map_add, Multiset.count_add] }
    refine count_eq_of_unique_one h ⟨(invGen m r θ).toBar, hmem⟩ φ
      (by dsimp [φ, target]; rw [nonzeroJordanBlocks_invGen hm hr θ]; simp) (fun ⟨b, hb⟩ ↦ ?_)
    rcases hb with (((((⟨m', hm', r', hr', θ', hθ', rfl⟩ | ⟨m', hm', rfl⟩) | ⟨m', hm', rfl⟩) |
        ⟨m', hm', rfl⟩) | ⟨m', hm', rfl⟩) | (rfl | rfl))
    · by_cases heq : target = (((r' : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)) ^ 2, m')
      · obtain ⟨hr'eq, hθ'eq⟩ := half_angle_sq_inj hr hr' hθ hθ' (congrArg Prod.fst heq)
        have hm'eq : m = m' := congrArg Prod.snd heq; subst hm'eq hr'eq hθ'eq; exact Or.inr rfl
      · exact Or.inl (by
          dsimp [φ]; rw [nonzeroJordanBlocks_invGen hm' hr' θ',
            Multiset.count_singleton]; simp [heq])
    · exact Or.inl (by simp [φ, (inv_wideGen hm').1])
    · exact Or.inl (by simp [φ, (inv_tallGen hm').1])
    · exact Or.inl (by simp [φ, (inv_nilLeftGen hm').1])
    · exact Or.inl (by simp [φ, (inv_nilRightGen hm').1])
    · exact Or.inl (by simp [φ, inv_zeroOneZero.1])
    · exact Or.inl (by simp [φ, inv_zeroZeroOne.1])
  · refine count_eq_of_unique_one h ⟨(wideGen m).toBar, hmem⟩ (countStartW (2 * m + 1))
      (by rw [(inv_wideGen hm).2.2 _ (by omega)]; simp) (fun p ↦ ?_)
    rcases countStartW_ne_zero_iff (by omega : 0 < 2 * m + 1) p with
      hz | (⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨m', _, h3, hp⟩)
    · exact Or.inl hz
    · omega
    · omega
    · exact Or.inr (Subtype.ext (by rw [hp, show m' = m by omega]))
  · refine count_eq_of_unique_one h ⟨(tallGen m).toBar, hmem⟩ (countStartV (2 * m + 1))
      (by rw [(inv_tallGen hm).2.1 _ (by omega)]; simp) (fun p ↦ ?_)
    rcases countStartV_ne_zero_iff (by omega : 0 < 2 * m + 1) p with
      hz | (⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨m', _, h3, hp⟩)
    · exact Or.inl hz
    · omega
    · omega
    · exact Or.inr (Subtype.ext (by rw [hp, show m' = m by omega]))
  · refine count_eq_of_unique_one h ⟨(nilLeftGen m).toBar, hmem⟩ (countStartV (2 * m))
      (by rw [(inv_nilLeftGen hm).2.1 _ (by omega)]; simp) (fun p ↦ ?_)
    rcases countStartV_ne_zero_iff (by omega : 0 < 2 * m) p with
      hz | (⟨_, _⟩ | ⟨m', _, h2, hp⟩ | ⟨_, _, _, _⟩)
    · exact Or.inl hz
    · omega
    · exact Or.inr (Subtype.ext (by rw [hp, show m' = m by omega]))
    · omega
  · refine count_eq_of_unique_one h ⟨(nilRightGen m).toBar, hmem⟩ (countStartW (2 * m))
      (by rw [(inv_nilRightGen hm).2.2 _ (by omega)]; simp) (fun p ↦ ?_)
    rcases countStartW_ne_zero_iff (by omega : 0 < 2 * m) p with
      hz | (⟨_, _⟩ | ⟨m', _, h2, hp⟩ | ⟨_, _, _, _⟩)
    · exact Or.inl hz
    · omega
    · exact Or.inr (Subtype.ext (by rw [hp, show m' = m by omega]))
    · omega
  · refine count_eq_of_unique_one h ⟨(Mat.zeroOneZero (SwapProd ℂ)).toBar, hmem⟩ (countStartV 1)
      (by rw [inv_zeroOneZero.2.1 1 one_pos]; simp) (fun p ↦ ?_)
    rcases countStartV_ne_zero_iff one_pos p with hz | (⟨_, hp⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩)
    · exact Or.inl hz
    · exact Or.inr (Subtype.ext hp)
    · omega
    · omega
  · refine count_eq_of_unique_one h ⟨(Mat.zeroZeroOne (SwapProd ℂ)).toBar, hmem⟩ (countStartW 1)
      (by rw [inv_zeroZeroOne.2.2 1 one_pos]; simp) (fun p ↦ ?_)
    rcases countStartW_ne_zero_iff one_pos p with hz | (⟨_, hp⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩)
    · exact Or.inl hz
    · exact Or.inr (Subtype.ext hp)
    · omega
    · omega

/-- **Theorem 3 Row 6** (`svds_via_monoids.tex:368-369, 425`, Horn & Merino 1995):
`MatBar (SwapProd ℂ)` is freely generated by the six Horn–Merino contragredient equivalence
generator families `theorem3Row6Generators`. -/
theorem theorem_3_row6 :
    IsFreelyGeneratedBy (MatBar (SwapProd ℂ)) theorem3Row6Generators := by
  refine ⟨freeAbelianEval_theorem3Row6_injective, fun x ↦ ?_⟩
  have hmem : x ∈ AddSubmonoid.closure theorem3Row6Generators :=
    Quotient.inductionOn x fun M ↦ by
      obtain ⟨M', hM', eV, eW, hA, hC⟩ :=
        hasGenDecomp_all (Matrix.toLin' (matA M)) (Matrix.toLin' (matC M))
      have heq : M.toBar = M'.toBar :=
        Quotient.sound (s := Mat.unitaryEquivSetoid (SwapProd ℂ))
          (matUnitaryEquiv_of_linearEquiv eV eW hA hC)
      change M.toBar ∈ AddSubmonoid.closure theorem3Row6Generators; rwa [heq]
  induction hmem using AddSubmonoid.closure_induction with
  | mem y hy => exact ⟨{⟨y, hy⟩}, by simp⟩
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ _ _ ha hb =>
    rcases ha with ⟨s₁, hs₁⟩; rcases hb with ⟨s₂, hs₂⟩
    exact ⟨s₁ + s₂, by rw [map_add, hs₁, hs₂]⟩

/-- Including `m = 0` in the `m ∈ ℕ` families of Theorem 3 Row 6 (`svds_via_monoids.tex:369`)
places the `0 × 0` identity `nilLeftGen 0 = 0` inside the generating set, confirming `ℕ = ℕ₊`
(`0 < m`) is intended. -/
theorem not_isFreelyGeneratedBy_theorem3Row6_with_zero :
    ¬ IsFreelyGeneratedBy (MatBar (SwapProd ℂ))
      (theorem3Row6Generators ∪ {a | ∃ m : ℕ, a = (nilLeftGen m).toBar}) := by
  intro hfree
  have h0 : (0 : MatBar (SwapProd ℂ)) ∈
      theorem3Row6Generators ∪ {a | ∃ m : ℕ, a = (nilLeftGen m).toBar} :=
    Or.inr ⟨0, congrArg Mat.toBar (Mat.ext rfl rfl (Matrix.ext fun i _ ↦ Fin.elim0 i))⟩
  exact zero_not_mem_of_isFreelyGeneratedBy hfree h0

end Papers.arxiv_2112_10247

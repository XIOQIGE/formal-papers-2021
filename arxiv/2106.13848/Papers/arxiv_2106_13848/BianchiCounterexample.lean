module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Klatt, "A Generalization of Thorpe's
   Inequality", arXiv:2106.13848, https://arxiv.org/abs/2106.13848. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13848.AntisymmBianchi

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Curvature Symmetry Equivalence in Degree `(2, 2)` and Klatt's `(4, 4)` Counterexample

Lean 4 formalization (under standard Lean axioms) of the curvature-symmetry propositions and
counterexample construction in Section 4.1 (*The Bianchi Identity for Double Forms*) of Brian
Klatt, *A Generalization of Thorpe's Inequality* (`main.tex`,
`arXiv:2106.13848v1`, lines 253–298).

Building on `Papers.arxiv_2106_13848.AntisymmBianchi`, we establish:

1. Proposition `\eqref{altalt}` (`completeAntisymm_eq_initAntisymm`, `completeAntisymm_snoc_eq`):
   for every `(2p, 2p)`-curvature structure (`1 ≤ p`), complete antisymmetrization agrees with
   antisymmetrization over the first `4p - 1` vector arguments.
2. The classical `p = 1` equivalence (`completeAntisymm_eq_zero_iff_partialAntisymm_of_two`,
   `completeAntisymm_eq_zero_iff_bianchiSum_of_two`): for `(2, 2)`-curvature structures, vanishing
   complete antisymmetrization is equivalent to the algebraic Bianchi identity.
3. Proposition `` (`klattCounterexample`,
   `exists_curvatureStructure_completeAntisymm_eq_zero_bianchiSum_ne_zero`,
   `exists_curvatureStructure_completeAntisymm_eq_zero_partialAntisymm_ne_zero`, and the concrete
   `EuclideanSpace ℝ (Fin 8)` witness `euclidean8Counterexample`): whenever `8 ≤ finrank ℝ V`,
   there exists a `(4, 4)`-curvature structure whose complete antisymmetrization vanishes
   identically while its Bianchi sum and partial antisymmetrization do not vanish.

## Main declarations (in `Papers.arxiv_2106_13848`)

* `completeAntisymm_eq_initAntisymm`, `completeAntisymm_snoc_eq`: equality of complete
  antisymmetrization and `initAntisymm` for `(2p, 2p)`-curvature structures (`1 ≤ p`).
* `completeAntisymm_eq_zero_iff_partialAntisymm_of_two`,
  `completeAntisymm_eq_zero_iff_bianchiSum_of_two`: equivalence of vanishing complete
  antisymmetrization and the Bianchi identity for `(2, 2)`-curvature structures.
* `klattCounterexample`: Klatt's `(4, 4)`-curvature structure counterexample built from eight
  linear functionals.
* `exists_curvatureStructure_completeAntisymm_eq_zero_bianchiSum_ne_zero`,
  `exists_curvatureStructure_completeAntisymm_eq_zero_partialAntisymm_ne_zero`: existence of the
  `(4, 4)` counterexample whenever `8 ≤ Module.finrank ℝ V`.
* `euclidean8Counterexample`, `euclidean8Counterexample_spec`: concrete witness on
  `EuclideanSpace ℝ (Fin 8)`.

## Source correspondence

Corresponds to `main.tex`, Section 4.1 (`lines 253–298`):
* Classical `p = 1` equivalence (`line 255`):
  `completeAntisymm_eq_zero_iff_partialAntisymm_of_two`,
  `completeAntisymm_eq_zero_iff_bianchiSum_of_two`.
* Proposition `` (`lines 273–285`): `klattCounterexample`,
  `klattCounterexample_isCurvatureStructure`, `completeAntisymm_klattCounterexample_eq_zero`,
  `bianchiSum_klattCounterexample_ne_zero`, `partialAntisymm_klattCounterexample_ne_zero`,
  `exists_curvatureStructure_completeAntisymm_eq_zero_bianchiSum_ne_zero`,
  `exists_curvatureStructure_completeAntisymm_eq_zero_partialAntisymm_ne_zero`,
  `euclidean8Counterexample`, `euclidean8Counterexample_spec`.
* Proposition `\eqref{altalt}` (`lines 289–298`): `completeAntisymm_eq_initAntisymm`,
  `completeAntisymm_snoc_eq`.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct
open exteriorPower

namespace Papers.arxiv_2106_13848

section CurvatureSymmetry

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- For a `(2p, 2p)`-curvature structure (`1 ≤ p`), complete antisymmetrization equals the
partial antisymmetrization `initAntisymm` over the first `4p - 1` vector arguments. -/
theorem completeAntisymm_eq_initAntisymm {p : ℕ} (hp : 1 ≤ p)
    {T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) (2 * p) (2 * p)}
    (hT : T.IsCurvatureStructure) (v : Fin (2 * p + 2 * p) → V) :
    completeAntisymm T v = initAntisymm (by omega) T v := by
  let m : ℕ := 2 * p + 2 * p - 1
  have hm : m + 1 = 2 * p + 2 * p := by omega
  let blockSwap : Equiv.Perm (Fin (2 * p + 2 * p)) :=
    finAddFlip.trans (finCongr (add_comm (2 * p) (2 * p)))
  have hsign_blockSwap : Equiv.Perm.sign blockSwap = 1 := by
    have h1 := TauCeti.sign_finAddFlip_trans_finCongr (2 * p) (2 * p)
    change Equiv.Perm.sign blockSwap = (-1 : ℤˣ) ^ (2 * p * (2 * p)) at h1
    rw [h1, mul_comm, ← mul_assoc, pow_mul]
    simp
  have hblockSwap_castAdd (a : Fin (2 * p)) :
      blockSwap (Fin.castAdd (2 * p) a) = Fin.natAdd (2 * p) a := by
    simp [blockSwap]
  have hblockSwap_natAdd (b : Fin (2 * p)) :
      blockSwap (Fin.natAdd (2 * p) b) = Fin.castAdd (2 * p) b := by
    change finCongr (add_comm (2 * p) (2 * p)) (finAddFlip (Fin.natAdd (2 * p) b)) =
      Fin.castAdd (2 * p) b
    rw [finAddFlip_apply_natAdd]
    rfl
  let blockPerm (ρ₁ ρ₂ : Equiv.Perm (Fin (2 * p))) :
      Equiv.Perm (Fin (2 * p + 2 * p)) :=
    finSumFinEquiv.permCongr (Equiv.Perm.sumCongr ρ₁ ρ₂)
  have hblockPerm_castAdd (ρ₁ ρ₂ : Equiv.Perm (Fin (2 * p))) (a : Fin (2 * p)) :
      blockPerm ρ₁ ρ₂ (Fin.castAdd (2 * p) a) = Fin.castAdd (2 * p) (ρ₁ a) := by
    change finSumFinEquiv ((Equiv.Perm.sumCongr ρ₁ ρ₂)
      (finSumFinEquiv.symm (Fin.castAdd (2 * p) a))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]; simp [finSumFinEquiv_apply_left]
  have hblockPerm_natAdd (ρ₁ ρ₂ : Equiv.Perm (Fin (2 * p))) (b : Fin (2 * p)) :
      blockPerm ρ₁ ρ₂ (Fin.natAdd (2 * p) b) = Fin.natAdd (2 * p) (ρ₂ b) := by
    change finSumFinEquiv ((Equiv.Perm.sumCongr ρ₁ ρ₂)
      (finSumFinEquiv.symm (Fin.natAdd (2 * p) b))) = _
    rw [finSumFinEquiv_symm_apply_natAdd]; simp [finSumFinEquiv_apply_right]
  have heval_blockPerm (ρ₁ ρ₂ : Equiv.Perm (Fin (2 * p)))
      (u : Fin (2 * p + 2 * p) → V) :
      tensorEval T (fun a ↦ u (blockPerm ρ₁ ρ₂ (Fin.castAdd (2 * p) a)))
          (fun b ↦ u (blockPerm ρ₁ ρ₂ (Fin.natAdd (2 * p) b))) =
        (Equiv.Perm.sign (blockPerm ρ₁ ρ₂) : ℝ) *
          tensorEval T (fun a ↦ u (Fin.castAdd (2 * p) a))
            (fun b ↦ u (Fin.natAdd (2 * p) b)) := by
    simp_rw [hblockPerm_castAdd, hblockPerm_natAdd]
    change tensorEval T ((fun a ↦ u (Fin.castAdd (2 * p) a)) ∘ ρ₁)
        ((fun b ↦ u (Fin.natAdd (2 * p) b)) ∘ ρ₂) = _
    rw [tensorEval_comp_perm_left, tensorEval_comp_perm_right]
    have hsign : (Equiv.Perm.sign (blockPerm ρ₁ ρ₂) : ℝ) =
        (Equiv.Perm.sign ρ₁ : ℝ) * (Equiv.Perm.sign ρ₂ : ℝ) := by
      simp [blockPerm, Equiv.Perm.sign_sumCongr]
    rw [hsign]
    ring
  let lastIdx : Fin (2 * p + 2 * p) := ⟨m, by omega⟩
  let last2p : Fin (2 * p) := ⟨2 * p - 1, by omega⟩
  let α (k : Fin (2 * p + 2 * p)) : Equiv.Perm (Fin (2 * p + 2 * p)) :=
    if hk : k.1 < 2 * p then
      blockPerm 1 (Equiv.swap ⟨k.1, hk⟩ last2p) * blockSwap
    else
      blockPerm 1 (Equiv.swap ⟨k.1 - 2 * p, by omega⟩ last2p)
  have hα_apply (k : Fin (2 * p + 2 * p)) : α k k = lastIdx := by
    by_cases hk : k.1 < 2 * p
    · have hαk : α k = blockPerm 1 (Equiv.swap ⟨k.1, hk⟩ last2p) * blockSwap := by
        simp [α, hk]
      have hk_eq : k = Fin.castAdd (2 * p) ⟨k.1, hk⟩ := Fin.ext rfl
      rw [hαk, Equiv.Perm.mul_apply]
      conv_lhs => arg 2; arg 2; rw [hk_eq]
      rw [hblockSwap_castAdd, hblockPerm_natAdd, Equiv.swap_apply_left]
      exact Fin.ext (by dsimp [lastIdx, last2p, m]; omega)
    · have hαk : α k = blockPerm 1 (Equiv.swap ⟨k.1 - 2 * p, by omega⟩ last2p) := by
        simp [α, hk]
      have hk_eq : k = Fin.natAdd (2 * p) ⟨k.1 - 2 * p, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hαk]
      conv_lhs => arg 2; rw [hk_eq]
      rw [hblockPerm_natAdd, Equiv.swap_apply_left]
      exact Fin.ext (by dsimp [lastIdx, last2p, m]; omega)
  have heval_α (k : Fin (2 * p + 2 * p)) (u : Fin (2 * p + 2 * p) → V) :
      tensorEval T (fun a ↦ u (α k (Fin.castAdd (2 * p) a)))
          (fun b ↦ u (α k (Fin.natAdd (2 * p) b))) =
        (Equiv.Perm.sign (α k) : ℝ) *
          tensorEval T (fun a ↦ u (Fin.castAdd (2 * p) a))
            (fun b ↦ u (Fin.natAdd (2 * p) b)) := by
    by_cases hk : k.1 < 2 * p
    · have hαk : α k = blockPerm 1 (Equiv.swap ⟨k.1, hk⟩ last2p) * blockSwap := by
        simp [α, hk]
      rw [hαk]
      simp_rw [Equiv.Perm.mul_apply, hblockSwap_castAdd, hblockSwap_natAdd,
        hblockPerm_natAdd, hblockPerm_castAdd, Equiv.Perm.one_apply]
      change tensorEval T
          (fun a ↦ u (Fin.natAdd (2 * p) (Equiv.swap ⟨k.1, hk⟩ last2p a)))
          (fun b ↦ u (Fin.castAdd (2 * p) b)) = _
      rw [tensorEval_symm_of_isCurvatureStructure hT]
      change tensorEval T (fun b ↦ u (Fin.castAdd (2 * p) b))
          ((fun a ↦ u (Fin.natAdd (2 * p) a)) ∘ Equiv.swap ⟨k.1, hk⟩ last2p) = _
      rw [tensorEval_comp_perm_right, Equiv.Perm.sign_mul, hsign_blockSwap, mul_one]
      have hsign_bp : Equiv.Perm.sign (blockPerm 1 (Equiv.swap ⟨k.1, hk⟩ last2p)) =
          Equiv.Perm.sign (Equiv.swap ⟨k.1, hk⟩ last2p) := by
        simp [blockPerm]
      rw [hsign_bp]
    · have hαk : α k = blockPerm 1 (Equiv.swap ⟨k.1 - 2 * p, by omega⟩ last2p) := by
        simp [α, hk]
      rw [hαk]
      exact heval_blockPerm 1 (Equiv.swap ⟨k.1 - 2 * p, by omega⟩ last2p) u
  let eLast : Fin m ⊕ Fin 1 ≃ Fin (2 * p + 2 * p) :=
    finSumFinEquiv.trans (finCongr hm)
  let extPerm : Equiv.Perm (Fin m) → Equiv.Perm (Fin (2 * p + 2 * p)) :=
    fun τ ↦ eLast.permCongr (Equiv.Perm.sumCongr τ 1)
  have hext_sign (τ : Equiv.Perm (Fin m)) :
      Equiv.Perm.sign (extPerm τ) = Equiv.Perm.sign τ := by
    simp [extPerm]
  have hext_last (τ : Equiv.Perm (Fin m)) : extPerm τ lastIdx = lastIdx := by
    have hpre : lastIdx = eLast (Sum.inr 0) := Fin.ext (by simp [eLast, lastIdx, m])
    rw [hpre]
    simp [extPerm, eLast]
  have hext_lt (τ : Equiv.Perm (Fin m)) {i : ℕ} (hi : i < m) :
      extPerm τ ⟨i, by omega⟩ = ⟨(τ ⟨i, hi⟩).1, by omega⟩ := by
    have hpre : (⟨i, by omega⟩ : Fin (2 * p + 2 * p)) = eLast (Sum.inl ⟨i, hi⟩) :=
      Fin.ext (by simp [eLast])
    rw [hpre]
    simp only [extPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.Perm.sumCongr_apply, Sum.map_inl]
    exact Fin.ext (by simp [eLast])
  have hext_inj : Function.Injective extPerm := by
    intro τ₁ τ₂ h
    ext ⟨i, hi⟩
    have hpt :=
      congrArg (fun ρ : Equiv.Perm (Fin (2 * p + 2 * p)) ↦ (ρ ⟨i, by omega⟩).1) h
    simpa [hext_lt τ₁ hi, hext_lt τ₂ hi] using hpt
  let Φ : Fin (2 * p + 2 * p) × Equiv.Perm (Fin m) → Equiv.Perm (Fin (2 * p + 2 * p)) :=
    fun p₀ ↦ extPerm p₀.2 * α p₀.1
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨k₁, τ₁⟩ ⟨k₂, τ₂⟩ h
    have hk : k₁ = k₂ := by
      have h1 : Φ (k₁, τ₁) k₁ = lastIdx := by
        simp [Φ, Equiv.Perm.mul_apply, hα_apply, hext_last]
      have h2 : Φ (k₂, τ₂) k₁ = lastIdx := by rw [← h, h1]
      have h3 : extPerm τ₂ (α k₂ k₁) = extPerm τ₂ (α k₂ k₂) := by
        simpa [Φ, Equiv.Perm.mul_apply, hα_apply, hext_last] using h2
      exact (α k₂).injective ((extPerm τ₂).injective h3)
    subst hk
    exact Prod.ext rfl (hext_inj (mul_right_cancel h))
  have hΦ_bij : Function.Bijective Φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hΦ_inj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin, ← hm, Nat.factorial_succ]
  let ΦEquiv :
      Fin (2 * p + 2 * p) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (2 * p + 2 * p)) :=
    Equiv.ofBijective Φ hΦ_bij
  have hsum_eq :
      ∑ σ : Equiv.Perm (Fin (2 * p + 2 * p)), (Equiv.Perm.sign σ : ℝ) *
          tensorEval T (fun a : Fin (2 * p) ↦ v (σ (Fin.castAdd (2 * p) a)))
            (fun b : Fin (2 * p) ↦ v (σ (Fin.natAdd (2 * p) b))) =
        (2 * p + 2 * p : ℝ) * ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : ℝ) *
          tensorEval T
            (fun a : Fin (2 * p) ↦ v ⟨(τ ⟨a.1, by omega⟩).1, by omega⟩)
            (fun b : Fin (2 * p) ↦
              if hb : b.1 + 1 < 2 * p then v ⟨(τ ⟨2 * p + b.1, by omega⟩).1, by omega⟩
              else v ⟨2 * p + 2 * p - 1, by omega⟩) := by
    rw [← Fintype.sum_equiv ΦEquiv _ (fun σ ↦ (Equiv.Perm.sign σ : ℝ) *
      tensorEval T (fun a : Fin (2 * p) ↦ v (σ (Fin.castAdd (2 * p) a)))
        (fun b : Fin (2 * p) ↦ v (σ (Fin.natAdd (2 * p) b)))) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    have hΦ_coe (p₀ : Fin (2 * p + 2 * p) × Equiv.Perm (Fin m)) :
        ΦEquiv p₀ = Φ p₀ := rfl
    simp_rw [hΦ_coe]
    have hconst (k : Fin (2 * p + 2 * p)) :
        ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign (Φ (k, τ)) : ℝ) *
            tensorEval T (fun a : Fin (2 * p) ↦ v (Φ (k, τ) (Fin.castAdd (2 * p) a)))
              (fun b : Fin (2 * p) ↦ v (Φ (k, τ) (Fin.natAdd (2 * p) b))) =
          ∑ τ : Equiv.Perm (Fin m), (Equiv.Perm.sign τ : ℝ) *
            tensorEval T
              (fun a : Fin (2 * p) ↦ v ⟨(τ ⟨a.1, by omega⟩).1, by omega⟩)
              (fun b : Fin (2 * p) ↦
                if hb : b.1 + 1 < 2 * p then
                  v ⟨(τ ⟨2 * p + b.1, by omega⟩).1, by omega⟩
                else v ⟨2 * p + 2 * p - 1, by omega⟩) := by
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have heval_step := heval_α k (v ∘ extPerm τ)
      simp only [Function.comp_apply] at heval_step
      have hsign_step : (Equiv.Perm.sign (Φ (k, τ)) : ℝ) =
          (Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign (α k) : ℝ) := by
        simp [Φ, Equiv.Perm.sign_mul, hext_sign]
      have hsq : (Equiv.Perm.sign (α k) : ℝ) * (Equiv.Perm.sign (α k) : ℝ) = 1 := by
        norm_cast; simp
      have hlhs1 : (fun a : Fin (2 * p) ↦ v (extPerm τ (Fin.castAdd (2 * p) a))) =
          fun a : Fin (2 * p) ↦ v ⟨(τ ⟨a.1, by omega⟩).1, by omega⟩ := by
        ext a
        have ha : Fin.castAdd (2 * p) a = ⟨a.1, by omega⟩ := Fin.ext rfl
        rw [ha, hext_lt τ (by omega)]
      have hlhs2 : (fun b : Fin (2 * p) ↦ v (extPerm τ (Fin.natAdd (2 * p) b))) =
          fun b : Fin (2 * p) ↦
            if hb : b.1 + 1 < 2 * p then v ⟨(τ ⟨2 * p + b.1, by omega⟩).1, by omega⟩
            else v ⟨2 * p + 2 * p - 1, by omega⟩ := by
        ext b
        by_cases hb : b.1 + 1 < 2 * p
        · have hidx : Fin.natAdd (2 * p) b = ⟨2 * p + b.1, by omega⟩ := Fin.ext rfl
          rw [hidx, hext_lt τ (by omega)]
          simp [hb]
        · have hidx : Fin.natAdd (2 * p) b = lastIdx :=
            Fin.ext (by simp [lastIdx, m]; omega)
          have hlast : lastIdx = ⟨2 * p + 2 * p - 1, by omega⟩ := Fin.ext rfl
          rw [hidx, hext_last τ, hlast]
          simp [hb]
      change (Equiv.Perm.sign (Φ (k, τ)) : ℝ) *
          tensorEval T (fun a ↦ v (extPerm τ (α k (Fin.castAdd (2 * p) a))))
            (fun b ↦ v (extPerm τ (α k (Fin.natAdd (2 * p) b)))) = _
      rw [heval_step, hsign_step, hlhs1, hlhs2]
      rw [← mul_assoc, mul_assoc (Equiv.Perm.sign τ : ℝ), hsq, mul_one]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  rw [completeAntisymm_def, initAntisymm_def, hsum_eq]
  have hfac_eq : (((2 * p + 2 * p).factorial : ℝ)) =
      (2 * p + 2 * p : ℝ) * ((m.factorial : ℝ)) := by
    rw [← hm, Nat.factorial_succ]
    push_cast
    have hm_cast : (m : ℝ) + 1 = 2 * p + 2 * p := by exact_mod_cast hm
    rw [hm_cast]
  have hne : (2 * p + 2 * p : ℝ) ≠ 0 := by positivity
  change _ = ((m.factorial : ℝ)⁻¹) * _
  rw [hfac_eq]
  field_simp [hne]
  rfl

/-- `Fin.snoc` form of `completeAntisymm_eq_initAntisymm` for a `(2p, 2p)`-curvature
structure (`1 ≤ p`). -/
theorem completeAntisymm_snoc_eq {p : ℕ} (hp : 1 ≤ p)
    {T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) (2 * p) (2 * p)}
    (hT : T.IsCurvatureStructure) (u : Fin (2 * p + 2 * p - 1) → V) (x : V) :
    completeAntisymm T
        (fun k ↦ Fin.snoc (α := fun _ ↦ V) u x (Fin.cast (by omega) k)) =
      (((2 * p + 2 * p - 1).factorial : ℝ)⁻¹) *
        ∑ τ : Equiv.Perm (Fin (2 * p + 2 * p - 1)),
          (Equiv.Perm.sign τ : ℝ) *
            tensorEval T
              (fun a : Fin (2 * p) ↦ u (τ ⟨a.1, by omega⟩))
              (fun b : Fin (2 * p) ↦
                if hb : b.1 + 1 < 2 * p then u (τ ⟨2 * p + b.1, by omega⟩) else x) := by
  rw [completeAntisymm_eq_initAntisymm hp hT, initAntisymm_snoc]

/-- For a `(2, 2)`-curvature structure, complete antisymmetrization vanishes identically
if and only if its partial antisymmetrization vanishes identically. -/
theorem completeAntisymm_eq_zero_iff_partialAntisymm_of_two
    {T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 2 2}
    (hT : T.IsCurvatureStructure) :
    (∀ v : Fin (2 + 2) → V, completeAntisymm T v = 0) ↔
      (∀ (i : Fin (2 + 1) → V) (j : Fin 1 → V),
        partialAntisymm
          (DifferentialGeometry.BiForm.ofEq rfl (show 2 = 1 + 1 from rfl) T) i j = 0) := by
  let T' : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 2 (1 + 1) :=
    DifferentialGeometry.BiForm.ofEq rfl (show 2 = 1 + 1 from rfl) T
  constructor
  · intro hv i j
    have hsnoc := completeAntisymm_snoc_eq (p := 1) (by omega) hT i (j 0)
    have hzero :
        completeAntisymm T
          (fun k ↦ Fin.snoc (α := fun _ ↦ V) i (j 0) (Fin.cast rfl k)) = 0 :=
      hv _
    rw [hzero] at hsnoc
    have hmatch :
        (((2 * 1 + 2 * 1 - 1).factorial : ℝ)⁻¹) *
            ∑ τ : Equiv.Perm (Fin (2 * 1 + 2 * 1 - 1)),
              (Equiv.Perm.sign τ : ℝ) *
                tensorEval T
                  (fun a : Fin (2 * 1) ↦ i (τ ⟨a.1, by omega⟩))
                  (fun b : Fin (2 * 1) ↦
                    if hb : b.1 + 1 < 2 * 1 then i (τ ⟨2 * 1 + b.1, by omega⟩) else j 0) =
          partialAntisymm T' i j := by
      rw [partialAntisymm_def]
      congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      congr 1
      have hleft :
          (fun a : Fin 2 ↦ i (τ ⟨a.1, by omega⟩)) = fun a : Fin 2 ↦ i (τ a.castSucc) :=
        funext fun _ ↦ rfl
      have hright : (fun b : Fin 2 ↦
          if hb : b.1 + 1 < 2 then i (τ ⟨2 + b.1, by omega⟩) else j 0) =
          Fin.cons (i (τ (Fin.last 2))) j := by
        ext b
        fin_cases b
        · simp [Fin.last]
        · simp
      have hteq : tensorEval T' (fun a : Fin 2 ↦ i (τ a.castSucc))
          (Fin.cons (i (τ (Fin.last 2))) j) =
          tensorEval T (fun a : Fin 2 ↦ i (τ a.castSucc))
            (Fin.cons (i (τ (Fin.last 2))) j) := by
        simp [T']
      rw [hteq]
      exact congrArg₂ (tensorEval T) hleft hright
    exact (hsnoc.trans hmatch).symm
  · intro hpart v
    have hcomp := completeAntisymm_eq_zero_of_partialAntisymm_eq_zero T' hpart v
    simpa [T', completeAntisymm_ofEq] using hcomp

/-- For a `(2, 2)`-curvature structure, complete antisymmetrization vanishes identically
if and only if the Bianchi sum vanishes identically. -/
theorem completeAntisymm_eq_zero_iff_bianchiSum_of_two
    {T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 2 2}
    (hT : T.IsCurvatureStructure) :
    (∀ v : Fin (2 + 2) → V, completeAntisymm T v = 0) ↔
      (∀ (i : Fin (2 + 1) → V) (j : Fin 1 → V),
        bianchiSum
          (DifferentialGeometry.BiForm.ofEq rfl (show 2 = 1 + 1 from rfl) T) i j = 0) :=
  (completeAntisymm_eq_zero_iff_partialAntisymm_of_two hT).trans
    (bianchiSum_eq_zero_iff_partialAntisymm_eq_zero _).symm

end CurvatureSymmetry

section Counterexample

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Klatt's `(4, 4)`-curvature structure built from eight linear functionals `f : Fin 8 → V*`:
`(A ⊗ₜ B + C ⊗ₜ D).symmetrize`, where `A = f₀∧f₁∧f₂∧f₃`, `B = f₄∧f₅∧f₆∧f₇`,
`C = f₀∧f₁∧f₂∧f₆`, and `D = f₃∧f₄∧f₅∧f₇`. -/
noncomputable def klattCounterexample (f : Fin 8 → Module.Dual ℝ V) :
    DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 4 4 :=
  let A : ⋀[ℝ]^4 (Module.Dual ℝ V) := ιMulti ℝ 4 ![f 0, f 1, f 2, f 3]
  let B : ⋀[ℝ]^4 (Module.Dual ℝ V) := ιMulti ℝ 4 ![f 4, f 5, f 6, f 7]
  let C : ⋀[ℝ]^4 (Module.Dual ℝ V) := ιMulti ℝ 4 ![f 0, f 1, f 2, f 6]
  let D : ⋀[ℝ]^4 (Module.Dual ℝ V) := ιMulti ℝ 4 ![f 3, f 4, f 5, f 7]
  DifferentialGeometry.DoubleForm.symmetrize (A ⊗ₜ[ℝ] B + C ⊗ₜ[ℝ] D)

/-- Definitional unfolding of `klattCounterexample`. -/
theorem klattCounterexample_def (f : Fin 8 → Module.Dual ℝ V) :
    klattCounterexample f =
      DifferentialGeometry.DoubleForm.symmetrize
        (ιMulti ℝ 4 ![f 0, f 1, f 2, f 3] ⊗ₜ[ℝ] ιMulti ℝ 4 ![f 4, f 5, f 6, f 7] +
          ιMulti ℝ 4 ![f 0, f 1, f 2, f 6] ⊗ₜ[ℝ] ιMulti ℝ 4 ![f 3, f 4, f 5, f 7]) := by
  rfl

/-- `klattCounterexample f` is a `(4, 4)`-curvature structure. -/
theorem klattCounterexample_isCurvatureStructure (f : Fin 8 → Module.Dual ℝ V) :
    (klattCounterexample f).IsCurvatureStructure := by
  rw [klattCounterexample_def]
  exact DifferentialGeometry.DoubleForm.symmetrize_isCurvatureStructure _

/-- `klattCounterexample f` has identically vanishing complete antisymmetrization for any
eight linear functionals `f`. -/
theorem completeAntisymm_klattCounterexample_eq_zero (f : Fin 8 → Module.Dual ℝ V)
    (v : Fin (4 + 4) → V) :
    completeAntisymm (klattCounterexample f) v = 0 := by
  rw [completeAntisymm_eq_pairingDual_wedge]
  suffices h : TensorProduct.lift (exteriorPower.wedge ℝ (Module.Dual ℝ V) 4 4)
      (klattCounterexample f) = 0 by
    rw [h, map_zero, LinearMap.zero_apply, mul_zero]
  let A : ⋀[ℝ]^4 (Module.Dual ℝ V) := ιMulti ℝ 4 ![f 0, f 1, f 2, f 3]
  let B : ⋀[ℝ]^4 (Module.Dual ℝ V) := ιMulti ℝ 4 ![f 4, f 5, f 6, f 7]
  let C : ⋀[ℝ]^4 (Module.Dual ℝ V) := ιMulti ℝ 4 ![f 0, f 1, f 2, f 6]
  let D : ⋀[ℝ]^4 (Module.Dual ℝ V) := ιMulti ℝ 4 ![f 3, f 4, f 5, f 7]
  have hT :
      klattCounterexample f = A ⊗ₜ[ℝ] B + C ⊗ₜ[ℝ] D + (B ⊗ₜ[ℝ] A + D ⊗ₜ[ℝ] C) := by
    rw [klattCounterexample_def, DifferentialGeometry.DoubleForm.symmetrize_def,
      LinearEquiv.map_add, DifferentialGeometry.DoubleForm.transpose_tmul,
      DifferentialGeometry.DoubleForm.transpose_tmul]
  have hBA :
      wedge ℝ (Module.Dual ℝ V) 4 4 B A = wedge ℝ (Module.Dual ℝ V) 4 4 A B := by
    apply Subtype.ext
    rw [coe_wedge, coe_wedge, ιMulti_apply_coe, ιMulti_apply_coe,
      TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul]
    norm_num
  have hDC :
      wedge ℝ (Module.Dual ℝ V) 4 4 D C = wedge ℝ (Module.Dual ℝ V) 4 4 C D := by
    apply Subtype.ext
    rw [coe_wedge, coe_wedge, ιMulti_apply_coe, ιMulti_apply_coe,
      TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul]
    norm_num
  have hCD :
      wedge ℝ (Module.Dual ℝ V) 4 4 C D = -wedge ℝ (Module.Dual ℝ V) 4 4 A B := by
    rw [wedge_ιMulti, wedge_ιMulti]
    let q : Equiv.Perm (Fin 8) := Equiv.swap 5 6 * Equiv.swap 4 5 * Equiv.swap 3 4
    have hcomp : Fin.append ![f 0, f 1, f 2, f 6] ![f 3, f 4, f 5, f 7] =
        Fin.append ![f 0, f 1, f 2, f 3] ![f 4, f 5, f 6, f 7] ∘ q := by
      funext k
      fin_cases k <;> simp [q, Equiv.swap_apply_def, Fin.append] <;> rfl
    have hsign : Equiv.Perm.sign q = -1 := by
      simp [q, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap (by decide : (5 : Fin 8) ≠ 6),
        Equiv.Perm.sign_swap (by decide : (4 : Fin 8) ≠ 5),
        Equiv.Perm.sign_swap (by decide : (3 : Fin 8) ≠ 4)]
    rw [hcomp, (ιMulti ℝ 8).map_perm, hsign]
    simp
  rw [hT]
  simp only [map_add, TensorProduct.lift.tmul, hBA, hDC, hCD]
  abel

private lemma det_eq_zero_of_dual_col_zero {n : ℕ} (g : Fin n → Module.Dual ℝ V)
    (w : Fin n → V) (b : Fin n) (hb : ∀ a : Fin n, g b (w a) = 0) :
    (Matrix.of fun a c ↦ g c (w a)).det = 0 :=
  Matrix.det_eq_zero_of_column_eq_zero b fun a ↦ hb a

/-- For any biorthogonal eight-tuples `(e, f)`, the Bianchi sum of `klattCounterexample f` is
`-1` on `i = (e₀, e₁, e₂, e₃, e₄)` and `j = (e₅, e₆, e₇)`. -/
theorem bianchiSum_klattCounterexample_ne_zero {e : Fin 8 → V}
    {f : Fin 8 → Module.Dual ℝ V} (hef : ∀ a b, f a (e b) = if a = b then 1 else 0) :
    bianchiSum
        (DifferentialGeometry.BiForm.ofEq rfl (show 4 = 3 + 1 from rfl)
          (klattCounterexample f))
        ![e 0, e 1, e 2, e 3, e 4] ![e 5, e 6, e 7] = -1 := by
  let A : ⋀[ℝ]^4 (Module.Dual ℝ V) := ιMulti ℝ 4 ![f 0, f 1, f 2, f 3]
  let B : ⋀[ℝ]^4 (Module.Dual ℝ V) := ιMulti ℝ 4 ![f 4, f 5, f 6, f 7]
  let C : ⋀[ℝ]^4 (Module.Dual ℝ V) := ιMulti ℝ 4 ![f 0, f 1, f 2, f 6]
  let D : ⋀[ℝ]^4 (Module.Dual ℝ V) := ιMulti ℝ 4 ![f 3, f 4, f 5, f 7]
  have hT :
      klattCounterexample f = A ⊗ₜ[ℝ] B + B ⊗ₜ[ℝ] A + C ⊗ₜ[ℝ] D + D ⊗ₜ[ℝ] C := by
    rw [klattCounterexample_def, DifferentialGeometry.DoubleForm.symmetrize_def,
      LinearEquiv.map_add, DifferentialGeometry.DoubleForm.transpose_tmul,
      DifferentialGeometry.DoubleForm.transpose_tmul]
    abel
  let i0 : Fin 5 → V := ![e 0, e 1, e 2, e 3, e 4]
  let j0 : Fin 3 → V := ![e 5, e 6, e 7]
  have hi_idx (l : Fin 5) (a : Fin 4) :
      ∃ c : Fin 5, (i0 ∘ l.succAbove) a = e ⟨c.1, by omega⟩ :=
    ⟨l.succAbove a, by fin_cases l <;> fin_cases a <;> rfl⟩
  have hB_left (l : Fin 5) :
      (Matrix.of fun a b ↦ (![f 4, f 5, f 6, f 7] b) ((i0 ∘ l.succAbove) a)).det = 0 := by
    refine det_eq_zero_of_dual_col_zero _ _ 3 fun a ↦ ?_
    obtain ⟨c, hc⟩ := hi_idx l a
    rw [hc]
    simp [hef, Fin.ne_of_val_ne (show (7 : Fin 8).1 ≠ (⟨c.1, by omega⟩ : Fin 8).1 by
      dsimp; omega)]
  have hC_left (l : Fin 5) :
      (Matrix.of fun a b ↦ (![f 0, f 1, f 2, f 6] b) ((i0 ∘ l.succAbove) a)).det = 0 := by
    refine det_eq_zero_of_dual_col_zero _ _ 3 fun a ↦ ?_
    obtain ⟨c, hc⟩ := hi_idx l a
    rw [hc]
    simp [hef, Fin.ne_of_val_ne (show (6 : Fin 8).1 ≠ (⟨c.1, by omega⟩ : Fin 8).1 by
      dsimp; omega)]
  have hD_left (l : Fin 5) :
      (Matrix.of fun a b ↦ (![f 3, f 4, f 5, f 7] b) ((i0 ∘ l.succAbove) a)).det = 0 := by
    refine det_eq_zero_of_dual_col_zero _ _ 3 fun a ↦ ?_
    obtain ⟨c, hc⟩ := hi_idx l a
    rw [hc]
    simp [hef, Fin.ne_of_val_ne (show (7 : Fin 8).1 ≠ (⟨c.1, by omega⟩ : Fin 8).1 by
      dsimp; omega)]
  have hAB_term (l : Fin 5) :
      tensorEval (A ⊗ₜ[ℝ] B : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 4 4)
        (i0 ∘ l.succAbove) (Fin.cons (i0 l) j0) = if l = 4 then 1 else 0 := by
    let w : Fin 5 → Fin 4 → V := fun m ↦ Fin.cons (i0 m) j0
    have hlt4 (m : Fin 5) (hm : m ≠ 4) :
        (Matrix.of fun a b ↦ (![f 4, f 5, f 6, f 7] b) (w m a)).det = 0 := by
      refine det_eq_zero_of_dual_col_zero _ _ 0 fun a ↦ ?_
      fin_cases m <;> fin_cases a <;> simp_all [w, i0, j0]
    by_cases hl : l = 4
    · subst hl
      have hmatA : (Matrix.of fun a b ↦
            (![f 0, f 1, f 2, f 3] b) (i0 ((4 : Fin 5).succAbove a))) = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> dsimp [i0] <;> simp [Fin.succAbove, hef]
      have hmatB : (Matrix.of fun a b ↦ (![f 4, f 5, f 6, f 7] b) (w 4 a)) = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> dsimp [w, i0, j0] <;> simp [hef]
      dsimp only [A, B]
      rw [tensorEval_ιMulti_tmul]
      change (Matrix.of fun a b ↦
            (![f 0, f 1, f 2, f 3] b) (i0 ((4 : Fin 5).succAbove a))).det *
          (Matrix.of fun a b ↦ (![f 4, f 5, f 6, f 7] b) (w 4 a)).det =
        if (4 : Fin 5) = 4 then 1 else 0
      rw [hmatA, hmatB]
      simp
    · simp [A, B, show Fin.cons (i0 l) j0 = w l from rfl, hlt4 l hl, hl]
  rw [bianchiSum_def]
  have hterm (l : Fin 5) :
      tensorEval
          (DifferentialGeometry.BiForm.ofEq rfl (show 4 = 3 + 1 from rfl)
            (klattCounterexample f))
          (i0 ∘ l.succAbove) (Fin.cons (i0 l) j0) = if l = 4 then 1 else 0 := by
    have heval :
        tensorEval
            (DifferentialGeometry.BiForm.ofEq rfl (show 4 = 3 + 1 from rfl)
              (klattCounterexample f))
            (i0 ∘ l.succAbove) (Fin.cons (i0 l) j0) =
          tensorEval (klattCounterexample f) (i0 ∘ l.succAbove) (Fin.cons (i0 l) j0) := by
      simp
    rw [heval, hT, tensorEval_add, tensorEval_add, tensorEval_add]
    have hBA :
        tensorEval (B ⊗ₜ[ℝ] A : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 4 4)
          (i0 ∘ l.succAbove) (Fin.cons (i0 l) j0) = 0 := by
      dsimp only [B, A]
      rw [tensorEval_ιMulti_tmul, hB_left l, zero_mul]
    have hCD :
        tensorEval (C ⊗ₜ[ℝ] D : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 4 4)
          (i0 ∘ l.succAbove) (Fin.cons (i0 l) j0) = 0 := by
      dsimp only [C, D]
      rw [tensorEval_ιMulti_tmul, hC_left l, zero_mul]
    have hDC :
        tensorEval (D ⊗ₜ[ℝ] C : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 4 4)
          (i0 ∘ l.succAbove) (Fin.cons (i0 l) j0) = 0 := by
      dsimp only [D, C]
      rw [tensorEval_ιMulti_tmul, hD_left l, zero_mul]
    rw [hAB_term l, hBA, hCD, hDC, add_zero, add_zero, add_zero]
  change ∑ l : Fin 5, (-1 : ℝ) ^ ((l : ℕ) + 1) *
      tensorEval
        (DifferentialGeometry.BiForm.ofEq rfl (show 4 = 3 + 1 from rfl)
          (klattCounterexample f))
        (i0 ∘ l.succAbove) (Fin.cons (i0 l) j0) = -1
  simp_rw [hterm]
  rw [Fin.sum_univ_five]
  norm_num

/-- For any biorthogonal eight-tuples `(e, f)`, the partial antisymmetrization of
`klattCounterexample f` on `i = (e₀, e₁, e₂, e₃, e₄)` and `j = (e₅, e₆, e₇)` is `1 / 5`. -/
theorem partialAntisymm_klattCounterexample_ne_zero {e : Fin 8 → V}
    {f : Fin 8 → Module.Dual ℝ V} (hef : ∀ a b, f a (e b) = if a = b then 1 else 0) :
    partialAntisymm
        (DifferentialGeometry.BiForm.ofEq rfl (show 4 = 3 + 1 from rfl)
          (klattCounterexample f))
        ![e 0, e 1, e 2, e 3, e 4] ![e 5, e 6, e 7] = (1 / 5 : ℝ) := by
  rw [partialAntisymm_eq_bianchiSum, bianchiSum_klattCounterexample_ne_zero hef]
  norm_num

end Counterexample

section CounterexampleFiniteDim

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Counterexample to the forward implication in general: on any finite-dimensional real
vector space `V` with `8 ≤ Module.finrank ℝ V`, there exists a `(4, 4)`-curvature structure
whose complete antisymmetrization vanishes identically while both its partial
antisymmetrization and Bianchi sum are nonzero on some tuple. -/
theorem exists_curvatureStructure_completeAntisymm_eq_zero_bianchiSum_ne_zero
    (hdim : 8 ≤ Module.finrank ℝ V) :
    ∃ T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 4 4,
      T.IsCurvatureStructure ∧
      (∀ v : Fin (4 + 4) → V, completeAntisymm T v = 0) ∧
      (∃ (i : Fin (4 + 1) → V) (j : Fin 3 → V),
        partialAntisymm
            (DifferentialGeometry.BiForm.ofEq rfl (show 4 = 3 + 1 from rfl) T) i j ≠ 0 ∧
          bianchiSum
            (DifferentialGeometry.BiForm.ofEq rfl (show 4 = 3 + 1 from rfl) T) i j ≠ 0) := by
  let b := Module.finBasis ℝ V
  let e : Fin 8 → V := fun a ↦ b ⟨a.1, lt_of_lt_of_le a.2 hdim⟩
  let f : Fin 8 → Module.Dual ℝ V := fun a ↦ b.coord ⟨a.1, lt_of_lt_of_le a.2 hdim⟩
  have hef : ∀ a b₀ : Fin 8, f a (e b₀) = if a = b₀ then 1 else 0 := by
    intro a b₀
    simp only [f, e, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Fin.ext_iff]
    exact if_congr eq_comm rfl rfl
  refine ⟨klattCounterexample f, klattCounterexample_isCurvatureStructure f,
    completeAntisymm_klattCounterexample_eq_zero f,
    ⟨![e 0, e 1, e 2, e 3, e 4], ![e 5, e 6, e 7], ?_, ?_⟩⟩
  · rw [partialAntisymm_klattCounterexample_ne_zero hef]
    norm_num
  · rw [bianchiSum_klattCounterexample_ne_zero hef]
    norm_num

/-- Counterexample in the partial-antisymmetrization form: on any finite-dimensional real vector
space `V` with `8 ≤ Module.finrank ℝ V`, there exists a `(4, 4)`-curvature structure whose
complete antisymmetrization vanishes identically while its partial antisymmetrization does not. -/
theorem exists_curvatureStructure_completeAntisymm_eq_zero_partialAntisymm_ne_zero
    (hdim : 8 ≤ Module.finrank ℝ V) :
    ∃ T : DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ V) 4 4,
      T.IsCurvatureStructure ∧
      (∀ v : Fin (4 + 4) → V, completeAntisymm T v = 0) ∧
      (∃ (i : Fin (4 + 1) → V) (j : Fin 3 → V),
        partialAntisymm
          (DifferentialGeometry.BiForm.ofEq rfl (show 4 = 3 + 1 from rfl) T) i j ≠ 0) := by
  obtain ⟨T, hT, hcomp, i, j, hpart, _⟩ :=
    exists_curvatureStructure_completeAntisymm_eq_zero_bianchiSum_ne_zero (V := V) hdim
  exact ⟨T, hT, hcomp, i, j, hpart⟩

/-- Concrete `(4, 4)`-curvature structure counterexample on `EuclideanSpace ℝ (Fin 8)`
constructed from the duals of the standard orthonormal basis `EuclideanSpace.basisFun`. -/
noncomputable def euclidean8Counterexample :
    DifferentialGeometry.DoubleForm ℝ (Module.Dual ℝ (EuclideanSpace ℝ (Fin 8))) 4 4 :=
  klattCounterexample fun a ↦ (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.coord a

/-- Definitional unfolding of `euclidean8Counterexample`. -/
theorem euclidean8Counterexample_def :
    euclidean8Counterexample =
      klattCounterexample fun a ↦ (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.coord a := by
  rfl

/-- Intended-domain witness on `EuclideanSpace ℝ (Fin 8)`: `euclidean8Counterexample` is a
`(4, 4)`-curvature structure whose complete antisymmetrization vanishes identically while its
Bianchi sum equals `-1` and its partial antisymmetrization equals `1 / 5` on the standard
orthonormal basis tuples. -/
theorem euclidean8Counterexample_spec :
    euclidean8Counterexample.IsCurvatureStructure ∧
      (∀ v : Fin (4 + 4) → EuclideanSpace ℝ (Fin 8),
        completeAntisymm euclidean8Counterexample v = 0) ∧
      bianchiSum
          (DifferentialGeometry.BiForm.ofEq rfl (show 4 = 3 + 1 from rfl)
            euclidean8Counterexample)
          ![EuclideanSpace.basisFun (Fin 8) ℝ 0, EuclideanSpace.basisFun (Fin 8) ℝ 1,
            EuclideanSpace.basisFun (Fin 8) ℝ 2, EuclideanSpace.basisFun (Fin 8) ℝ 3,
            EuclideanSpace.basisFun (Fin 8) ℝ 4]
          ![EuclideanSpace.basisFun (Fin 8) ℝ 5, EuclideanSpace.basisFun (Fin 8) ℝ 6,
            EuclideanSpace.basisFun (Fin 8) ℝ 7] = -1 ∧
      partialAntisymm
          (DifferentialGeometry.BiForm.ofEq rfl (show 4 = 3 + 1 from rfl)
            euclidean8Counterexample)
          ![EuclideanSpace.basisFun (Fin 8) ℝ 0, EuclideanSpace.basisFun (Fin 8) ℝ 1,
            EuclideanSpace.basisFun (Fin 8) ℝ 2, EuclideanSpace.basisFun (Fin 8) ℝ 3,
            EuclideanSpace.basisFun (Fin 8) ℝ 4]
          ![EuclideanSpace.basisFun (Fin 8) ℝ 5, EuclideanSpace.basisFun (Fin 8) ℝ 6,
            EuclideanSpace.basisFun (Fin 8) ℝ 7] = (1 / 5 : ℝ) := by
  let b := (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis
  let e : Fin 8 → EuclideanSpace ℝ (Fin 8) := fun a ↦ EuclideanSpace.basisFun (Fin 8) ℝ a
  let f : Fin 8 → Module.Dual ℝ (EuclideanSpace ℝ (Fin 8)) := fun a ↦ b.coord a
  have hef : ∀ a b₀ : Fin 8, f a (e b₀) = if a = b₀ then 1 else 0 := by
    intro a b₀
    have he : e b₀ = b b₀ := rfl
    rw [he]
    simp only [f, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [euclidean8Counterexample_def]
    exact klattCounterexample_isCurvatureStructure f
  · intro v
    rw [euclidean8Counterexample_def]
    exact completeAntisymm_klattCounterexample_eq_zero f v
  · rw [euclidean8Counterexample_def]
    exact bianchiSum_klattCounterexample_ne_zero hef
  · rw [euclidean8Counterexample_def]
    exact partialAntisymm_klattCounterexample_ne_zero hef

end CounterexampleFiniteDim

end Papers.arxiv_2106_13848

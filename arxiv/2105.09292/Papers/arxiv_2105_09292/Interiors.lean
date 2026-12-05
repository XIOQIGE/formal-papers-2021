module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Feng, Jun Zhao, Liangyun Chen,
   "Conformal $(\si,\t)$-Derivations on Lie conformal superalgebras", arXiv:2105.09292,
   https://arxiv.org/abs/2105.09292. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09292.Defs
public import PaperLib.Algebra.LieSuperalgebra.ConformalEndomorphismBracket
public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The Interiors of Conformal $G$-Derivations

Formalizes Section 3 of arXiv:2105.09292 on the interiors $\mathrm{CDer}_\sigma^+(\mathcal{R})$,
$\mathrm{CDer}_\sigma^-(\mathcal{R})$, $\mathrm{CDer}_G^+(\mathcal{R})$,
$\mathrm{CDer}_G^-(\mathcal{R})$, and $\mathrm{CDer}_G^\star(\mathcal{R})$ of conformal
$G$-derivations:
- the basic inclusion chain (Section 3);
- the trivial-group specialization $G = \{1\}$ (Example 3.1);
- the cyclic-group decomposition $G = \langle\sigma\rangle$ and polynomial Hilbert series when
  $\sigma$ has finite order (Example 3.2);
- closure of the small interior $\mathrm{CDer}_G^-(\mathcal{R})$ under the general linear
  $\lambda$-bracket when $G$ is abelian (Proposition 3.3);
- rationality of the bilateral Hilbert series $H(\mathrm{CDer}_G^-(\mathcal{R}), t)$ in
  $\mathbb{Z}[t, t^{-1}]$ under shifted periodicity of ranks (Proposition 3.4).
-/

namespace Papers.arxiv_2105_09292

open scoped Polynomial
open LieConformalSuperalgebra Superalgebra
open LieSuperalgebra (LieConformalSuperalgebra)
open LieSuperalgebra.LieConformalSuperalgebra

public section

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
  [Module K[X] R] [IsScalarTower K K[X] R]
  (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

/-! ### Basic inclusion chain -/

/-- Every element of `CDer_σ^-(R)` lies in `CDer_σ^+(R)` whenever `σ ∈ G`. -/
theorem cderSigmaMinusSubmodule_le_plus {G : Subgroup (ConformalAut K ℛ)}
    {σ : ConformalAut K ℛ} (hσ : σ ∈ G) :
    cderSigmaMinusSubmodule ℛ G σ ≤ cderSigmaPlusSubmodule ℛ σ :=
  inf_le_inf_left _ (iInf_le (fun τ : G ↦ commutesWithAutSubmodule ℛ τ.1) ⟨σ, hσ⟩)

/-- Every element of `CDer_σ^+(R)` lies in `CDer_σ(R)`. -/
theorem cderSigmaPlusSubmodule_le_cderSigmaSubmodule (σ : ConformalAut K ℛ) :
    cderSigmaPlusSubmodule ℛ σ ≤ cderSigmaSubmodule ℛ σ :=
  inf_le_left

/-- The small interior `CDer_G^-(R)` is contained in the big interior `CDer_G^+(R)`. -/
theorem cderGroupMinus_le_plus (G : Subgroup (ConformalAut K ℛ)) :
    cderGroupMinus ℛ G ≤ cderGroupPlus ℛ G :=
  iSup_mono fun σ ↦ cderSigmaMinusSubmodule_le_plus ℛ σ.2

/-- The big interior `CDer_G^+(R)` is contained in the interior `CDer_G^⋆(R)`. -/
theorem cderGroupPlus_le_star (G : Subgroup (ConformalAut K ℛ)) :
    cderGroupPlus ℛ G ≤ cderGroupStar ℛ G :=
  iSup_mono fun σ ↦ cderSigmaPlusSubmodule_le_cderSigmaSubmodule ℛ σ.1

/-! ### Example 3.1: Trivial group $G = \{1\}$ -/

private theorem cderSigmaSubmodule_one : cderSigmaSubmodule ℛ 1 = cderSubmodule ℛ := rfl

private theorem commutesWithAutSubmodule_one : commutesWithAutSubmodule ℛ 1 = ⊤ := by
  ext d
  change ConformalLinearMap.compAutLeft ℛ 1 d = ConformalLinearMap.compAutRight ℛ d 1 ↔ True
  exact ⟨fun _ ↦ trivial, fun _ ↦ by ext n a; rfl⟩

private theorem cderSigmaPlusSubmodule_one : cderSigmaPlusSubmodule ℛ 1 = cderSubmodule ℛ := by
  change cderSigmaSubmodule ℛ 1 ⊓ commutesWithAutSubmodule ℛ 1 = cderSubmodule ℛ
  rw [cderSigmaSubmodule_one, commutesWithAutSubmodule_one, inf_top_eq]

private theorem cderSigmaMinusSubmodule_bot_one :
    cderSigmaMinusSubmodule ℛ (⊥ : Subgroup (ConformalAut K ℛ)) 1 = cderSubmodule ℛ := by
  change cderSigmaSubmodule ℛ 1 ⊓
      ⨅ τ : (⊥ : Subgroup (ConformalAut K ℛ)), commutesWithAutSubmodule ℛ τ.1 =
    cderSubmodule ℛ
  rw [cderSigmaSubmodule_one]
  have hconst :
      (fun τ : (⊥ : Subgroup (ConformalAut K ℛ)) ↦ commutesWithAutSubmodule ℛ τ.1) =
        fun _ ↦ ⊤ := by
    ext τ : 1
    rw [Subgroup.mem_bot.mp τ.2, commutesWithAutSubmodule_one]
  have : Nonempty (⊥ : Subgroup (ConformalAut K ℛ)) := ⟨⟨1, Subgroup.one_mem _⟩⟩
  rw [hconst, iInf_const, inf_top_eq]

/-- Example 3.1: when `G = ⊥` is the trivial subgroup `{1}`, all three interiors
`CDer_G^-(R)`, `CDer_G^+(R)`, `CDer_G^⋆(R)` and `CDer_G(R)` coincide with `CDer(R)`. -/
theorem example_3_1_trivial_group :
    cderGroupMinus ℛ (⊥ : Subgroup (ConformalAut K ℛ)) = cderSubmodule ℛ ∧
      cderGroupPlus ℛ (⊥ : Subgroup (ConformalAut K ℛ)) = cderSubmodule ℛ ∧
      cderGroupStar ℛ (⊥ : Subgroup (ConformalAut K ℛ)) = cderSubmodule ℛ ∧
      cderGroup ℛ (⊥ : Subgroup (ConformalAut K ℛ)) =
        (cderSubmodule ℛ : Set (ConformalLinearMap K ℛ ℛ)) := by
  have : Nonempty (⊥ : Subgroup (ConformalAut K ℛ)) := ⟨⟨1, Subgroup.one_mem _⟩⟩
  have hminus : cderGroupMinus ℛ (⊥ : Subgroup (ConformalAut K ℛ)) = cderSubmodule ℛ := by
    have hconst :
        (fun σ : (⊥ : Subgroup (ConformalAut K ℛ)) ↦
            cderSigmaMinusSubmodule ℛ (⊥ : Subgroup (ConformalAut K ℛ)) σ.1) =
          fun _ ↦ cderSubmodule ℛ := by
      ext σ : 1
      rw [Subgroup.mem_bot.mp σ.2, cderSigmaMinusSubmodule_bot_one]
    change (⨆ σ : (⊥ : Subgroup (ConformalAut K ℛ)),
      cderSigmaMinusSubmodule ℛ (⊥ : Subgroup (ConformalAut K ℛ)) σ.1) = cderSubmodule ℛ
    rw [hconst, iSup_const]
  have hplus : cderGroupPlus ℛ (⊥ : Subgroup (ConformalAut K ℛ)) = cderSubmodule ℛ := by
    have hconst :
        (fun σ : (⊥ : Subgroup (ConformalAut K ℛ)) ↦ cderSigmaPlusSubmodule ℛ σ.1) =
          fun _ ↦ cderSubmodule ℛ := by
      ext σ : 1
      rw [Subgroup.mem_bot.mp σ.2, cderSigmaPlusSubmodule_one]
    change (⨆ σ : (⊥ : Subgroup (ConformalAut K ℛ)), cderSigmaPlusSubmodule ℛ σ.1) =
      cderSubmodule ℛ
    rw [hconst, iSup_const]
  have hstar : cderGroupStar ℛ (⊥ : Subgroup (ConformalAut K ℛ)) = cderSubmodule ℛ := by
    have hconst :
        (fun σ : (⊥ : Subgroup (ConformalAut K ℛ)) ↦ cderSigmaSubmodule ℛ σ.1) =
          fun _ ↦ cderSubmodule ℛ := by
      ext σ : 1
      rw [Subgroup.mem_bot.mp σ.2, cderSigmaSubmodule_one]
    change (⨆ σ : (⊥ : Subgroup (ConformalAut K ℛ)), cderSigmaSubmodule ℛ σ.1) =
      cderSubmodule ℛ
    rw [hconst, iSup_const]
  have hgroup :
      cderGroup ℛ (⊥ : Subgroup (ConformalAut K ℛ)) =
        (cderSubmodule ℛ : Set (ConformalLinearMap K ℛ ℛ)) := by
    ext d
    change (∃ σ ∈ (⊥ : Subgroup (ConformalAut K ℛ)),
        ∃ τ ∈ (⊥ : Subgroup (ConformalAut K ℛ)), d ∈ cderSigmaTauSubmodule ℛ σ τ) ↔
      d ∈ cderSubmodule ℛ
    simp only [Subgroup.mem_bot]
    refine ⟨?_, fun hd ↦ ⟨1, rfl, 1, rfl, hd⟩⟩
    rintro ⟨σ, rfl, τ, rfl, hd⟩
    exact hd
  exact ⟨hminus, hplus, hstar, hgroup⟩

/-! ### Example 3.2: Cyclic group $G = \langle\sigma\rangle$ -/

private theorem iSup_zpowers_eq {α : Type*} [CompleteLattice α]
    (σ : ConformalAut K ℛ) (F : ConformalAut K ℛ → α) :
    (⨆ g : Subgroup.zpowers σ, F g.1) = ⨆ k : ℤ, F (σ ^ k) := by
  apply le_antisymm
  · refine iSup_le fun g ↦ ?_
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
    rw [← hk]
    exact le_iSup (fun k : ℤ ↦ F (σ ^ k)) k
  · refine iSup_le fun k ↦ ?_
    exact le_iSup (fun g : Subgroup.zpowers σ ↦ F g.1) ⟨σ ^ k, Subgroup.zpow_mem_zpowers σ k⟩

/-- For a cyclic group `G = ⟨σ⟩`, `CDer_G^+(R) = ∑_{k ∈ ℤ} CDer_{σ^k}^+(R)`. -/
theorem cderGroupPlus_zpowers (σ : ConformalAut K ℛ) :
    cderGroupPlus ℛ (Subgroup.zpowers σ) = ⨆ k : ℤ, cderSigmaPlusSubmodule ℛ (σ ^ k) :=
  iSup_zpowers_eq ℛ σ (cderSigmaPlusSubmodule ℛ)

/-- For a cyclic group `G = ⟨σ⟩`, `CDer_G^-(R) = ∑_{k ∈ ℤ} CDer_{σ^k}^-(R)`. -/
theorem cderGroupMinus_zpowers (σ : ConformalAut K ℛ) :
    cderGroupMinus ℛ (Subgroup.zpowers σ) =
      ⨆ k : ℤ, cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ k) :=
  iSup_zpowers_eq ℛ σ (cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ))

/-- For a cyclic group `G = ⟨σ⟩`, `CDer_G^⋆(R) = ∑_{k ∈ ℤ} CDer_{σ^k}(R)`. -/
theorem cderGroupStar_zpowers (σ : ConformalAut K ℛ) :
    cderGroupStar ℛ (Subgroup.zpowers σ) = ⨆ k : ℤ, cderSigmaSubmodule ℛ (σ ^ k) :=
  iSup_zpowers_eq ℛ σ (cderSigmaSubmodule ℛ)

/-- When `σ` has finite order, `σ ^ (k + orderOf σ) = σ ^ k` for all `k : ℤ`. -/
theorem zpow_add_orderOf_eq_of_isOfFinOrder {σ : ConformalAut K ℛ} (_hσ : IsOfFinOrder σ)
    (k : ℤ) : σ ^ (k + (orderOf σ : ℤ)) = σ ^ k := by
  rw [zpow_add, zpow_natCast, pow_orderOf_eq_one, mul_one]

/-- When `σ` has finite order, `σ ^ (k - orderOf σ) = σ ^ k` for all `k : ℤ`. -/
theorem zpow_sub_orderOf_eq_of_isOfFinOrder {σ : ConformalAut K ℛ} (_hσ : IsOfFinOrder σ)
    (k : ℤ) : σ ^ (k - (orderOf σ : ℤ)) = σ ^ k := by
  rw [sub_eq_add_neg, zpow_add, zpow_neg, zpow_natCast, pow_orderOf_eq_one, inv_one, mul_one]

/-- When `σ` has finite order, `CDer_{σ^k}^-(R)` is periodic in `k : ℤ` with period `orderOf σ`. -/
theorem cderSigmaMinusSubmodule_zpow_periodic {σ : ConformalAut K ℛ} (hσ : IsOfFinOrder σ)
    (k : ℤ) :
    cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ (k + (orderOf σ : ℤ))) =
      cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ k) := by
  rw [zpow_add_orderOf_eq_of_isOfFinOrder ℛ hσ k]

/-- When `σ` has finite order, `CDer_{σ^k}^+(R)` is periodic in `k : ℤ` with period `orderOf σ`. -/
theorem cderSigmaPlusSubmodule_zpow_periodic {σ : ConformalAut K ℛ} (hσ : IsOfFinOrder σ)
    (k : ℤ) :
    cderSigmaPlusSubmodule ℛ (σ ^ (k + (orderOf σ : ℤ))) =
      cderSigmaPlusSubmodule ℛ (σ ^ k) := by
  rw [zpow_add_orderOf_eq_of_isOfFinOrder ℛ hσ k]

/-- When `σ` has finite order, `CDer_{σ^k}(R)` is periodic in `k : ℤ` with period `orderOf σ`. -/
theorem cderSigmaSubmodule_zpow_periodic {σ : ConformalAut K ℛ} (hσ : IsOfFinOrder σ)
    (k : ℤ) :
    cderSigmaSubmodule ℛ (σ ^ (k + (orderOf σ : ℤ))) = cderSigmaSubmodule ℛ (σ ^ k) := by
  rw [zpow_add_orderOf_eq_of_isOfFinOrder ℛ hσ k]

/-- When `σ` has finite order, the `K[X]`-module rank of any family `F (σ ^ k)` is periodic in
`k : ℤ` with period `orderOf σ`. -/
theorem zpow_rank_periodic_of_isOfFinOrder
    (F : ConformalAut K ℛ → Submodule K[X] (ConformalLinearMap K ℛ ℛ))
    {σ : ConformalAut K ℛ} (hσ : IsOfFinOrder σ) (k : ℤ) :
    Module.rank K[X] (F (σ ^ (k + (orderOf σ : ℤ)))) = Module.rank K[X] (F (σ ^ k)) := by
  rw [zpow_add_orderOf_eq_of_isOfFinOrder ℛ hσ k]

/-- When `σ` has finite order and each graded piece `F (σ ^ k)` has finite `K[X]`-rank, the
bilateral Hilbert series `∑_{k ∈ ℤ} rank(F (σ^k)) t^k` satisfies `(1 - t^{orderOf σ}) H(t) = 0`.
Whenever any piece has positive rank, `H(t)` is a nonzero periodic bilateral series and hence does
not belong to `ℤ[t]` or `ℤ[t, t⁻¹]` (see `example_3_2_counterexample`). -/
theorem isRationalBilateralHilbertSeries_of_isOfFinOrder
    (F : ConformalAut K ℛ → Submodule K[X] (ConformalLinearMap K ℛ ℛ))
    {σ : ConformalAut K ℛ} (hσ : IsOfFinOrder σ)
    (hfin : ∀ k : ℤ, Module.rank K[X] (F (σ ^ k)) < Cardinal.aleph0) :
    ∃ c : ℤ → ℕ,
      (∀ k : ℤ, (c k : Cardinal) = Module.rank K[X] (F (σ ^ k))) ∧
      IsRationalBilateralHilbertSeries (fun k : ℤ ↦ (c k : ℤ)) := by
  refine ⟨fun k ↦ (Module.rank K[X] (F (σ ^ k))).toNat,
    fun k ↦ Cardinal.cast_toNat_of_lt_aleph0 (hfin k), orderOf σ, 0, hσ.orderOf_pos, fun k ↦ ?_⟩
  dsimp only; rw [zpow_sub_orderOf_eq_of_isOfFinOrder ℛ hσ k, sub_self]; rfl

/-- Fundamental-domain Laurent polynomial `∑_{0 ≤ i < m} c(i) t^i ∈ ℤ[t, t⁻¹]` encoding one
period `[0, m)` of a finite-rank periodic rank sequence `c : ℤ → ℕ`. -/
noncomputable def finiteOrderHilbertLaurentPoly (c : ℤ → ℕ) (m : ℕ) : LaurentPolynomial ℤ :=
  ∑ i ∈ Finset.range m, AddMonoidAlgebra.single (i : ℤ) (c i : ℤ)

private theorem laurent_coeff_single (a v m : ℤ) :
    (AddMonoidAlgebra.single a v : LaurentPolynomial ℤ).coeff m = if a = m then v else 0 :=
  Finsupp.single_apply

private theorem laurent_coeff_sum {ι : Type*} (s : Finset ι) (g : ι → LaurentPolynomial ℤ)
    (m : ℤ) : (∑ x ∈ s, g x).coeff m = ∑ x ∈ s, (g x).coeff m := by
  classical
  rw [AddMonoidAlgebra.coeff_sum]
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp only [Finset.sum_insert hx, Finsupp.coe_add, Pi.add_apply, ih]

/-- Coefficient formula for `finiteOrderHilbertLaurentPoly`. -/
theorem finiteOrderHilbertLaurentPoly_coeff (c : ℤ → ℕ) (m : ℕ) (k : ℤ) :
    (finiteOrderHilbertLaurentPoly c m).coeff k =
      if 0 ≤ k ∧ k < (m : ℤ) then (c k : ℤ) else 0 := by
  rw [finiteOrderHilbertLaurentPoly, laurent_coeff_sum]
  simp only [laurent_coeff_single]
  split_ifs with hk
  · obtain ⟨hk0, hklt⟩ := hk
    lift k to ℕ using hk0
    have hk_mem : k ∈ Finset.range m := Finset.mem_range.mpr (by exact_mod_cast hklt)
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
    · intro i _ hi; simp only [Nat.cast_injective.ne hi, ↓reduceIte]
    · intro hnot; exact False.elim (hnot hk_mem)
  · apply Finset.sum_eq_zero; intro i hi
    have hilt : (i : ℤ) < (m : ℤ) := by exact_mod_cast Finset.mem_range.mp hi
    have hne : (i : ℤ) ≠ k := fun heq ↦ hk ⟨heq ▸ Int.natCast_nonneg i, heq ▸ hilt⟩
    simp only [hne, ↓reduceIte]

/-- Support bound for `finiteOrderHilbertLaurentPoly` in `0 .. m - 1`. -/
theorem finiteOrderHilbertLaurentPoly_support_subset (c : ℤ → ℕ) (m : ℕ) :
    (finiteOrderHilbertLaurentPoly c m).coeff.support ⊆ Finset.Icc 0 ((m : ℤ) - 1) := by
  intro k hk
  rw [Finsupp.mem_support_iff, finiteOrderHilbertLaurentPoly_coeff c m k] at hk
  split_ifs at hk with hrange
  · exact Finset.mem_Icc.mpr ⟨hrange.1, by omega⟩
  · exact False.elim (hk rfl)

/-- Example 3.2: cyclic-group decomposition of `CDer_{⟨σ⟩}^*(R)` for `* ∈ {+, -, ⋆}`,
`orderOf σ`-periodicity of all three graded families and their `K[X]`-module ranks when `σ` has
finite order, and rationality `(1 - t^{orderOf σ}) H(t) = 0` of their finite-rank bilateral
Hilbert series. -/
theorem example_3_2_cyclic_group (σ : ConformalAut K ℛ) :
    (cderGroupPlus ℛ (Subgroup.zpowers σ) = ⨆ k : ℤ, cderSigmaPlusSubmodule ℛ (σ ^ k)) ∧
      (cderGroupMinus ℛ (Subgroup.zpowers σ) =
        ⨆ k : ℤ, cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ k)) ∧
      (cderGroupStar ℛ (Subgroup.zpowers σ) = ⨆ k : ℤ, cderSigmaSubmodule ℛ (σ ^ k)) ∧
      (IsOfFinOrder σ →
        (∀ k : ℤ,
          cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ (k + (orderOf σ : ℤ))) =
            cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ k)) ∧
        (∀ k : ℤ,
          cderSigmaPlusSubmodule ℛ (σ ^ (k + (orderOf σ : ℤ))) =
            cderSigmaPlusSubmodule ℛ (σ ^ k)) ∧
        (∀ k : ℤ,
          cderSigmaSubmodule ℛ (σ ^ (k + (orderOf σ : ℤ))) =
            cderSigmaSubmodule ℛ (σ ^ k)) ∧
        (∀ (F : ConformalAut K ℛ → Submodule K[X] (ConformalLinearMap K ℛ ℛ)) (k : ℤ),
          Module.rank K[X] (F (σ ^ (k + (orderOf σ : ℤ)))) = Module.rank K[X] (F (σ ^ k)))) ∧
      (IsOfFinOrder σ →
        ((∀ k : ℤ, Module.rank K[X]
            (cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ k)) < Cardinal.aleph0) →
          ∃ c : ℤ → ℕ,
            (∀ k : ℤ, (c k : Cardinal) =
              Module.rank K[X] (cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ k))) ∧
            IsRationalBilateralHilbertSeries (fun k : ℤ ↦ (c k : ℤ))) ∧
        ((∀ k : ℤ, Module.rank K[X] (cderSigmaPlusSubmodule ℛ (σ ^ k)) < Cardinal.aleph0) →
          ∃ c : ℤ → ℕ,
            (∀ k : ℤ, (c k : Cardinal) = Module.rank K[X] (cderSigmaPlusSubmodule ℛ (σ ^ k))) ∧
            IsRationalBilateralHilbertSeries (fun k : ℤ ↦ (c k : ℤ))) ∧
        ((∀ k : ℤ, Module.rank K[X] (cderSigmaSubmodule ℛ (σ ^ k)) < Cardinal.aleph0) →
          ∃ c : ℤ → ℕ,
            (∀ k : ℤ, (c k : Cardinal) = Module.rank K[X] (cderSigmaSubmodule ℛ (σ ^ k))) ∧
            IsRationalBilateralHilbertSeries (fun k : ℤ ↦ (c k : ℤ)))) := by
  refine ⟨cderGroupPlus_zpowers ℛ σ, cderGroupMinus_zpowers ℛ σ, cderGroupStar_zpowers ℛ σ,
    fun hσ ↦ ⟨cderSigmaMinusSubmodule_zpow_periodic ℛ hσ,
      cderSigmaPlusSubmodule_zpow_periodic ℛ hσ, cderSigmaSubmodule_zpow_periodic ℛ hσ,
      fun F k ↦ zpow_rank_periodic_of_isOfFinOrder ℛ F hσ k⟩,
    fun hσ ↦ ⟨?_, ?_, ?_⟩⟩
  · exact fun hfin ↦ isRationalBilateralHilbertSeries_of_isOfFinOrder ℛ
      (cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ)) hσ hfin
  · exact fun hfin ↦ isRationalBilateralHilbertSeries_of_isOfFinOrder ℛ
      (cderSigmaPlusSubmodule ℛ) hσ hfin
  · exact fun hfin ↦ isRationalBilateralHilbertSeries_of_isOfFinOrder ℛ
      (cderSigmaSubmodule ℛ) hσ hfin

/-! ### Proposition 3.3: Closure of `CDer_G^-(R)` for abelian $G$ -/

private theorem koszulSign_add_right_eq (i j k : ZMod 2) :
    Superalgebra.koszulSign i (k + j) =
      Superalgebra.koszulSign i j * Superalgebra.koszulSign i k := by
  revert i j k; decide

private theorem koszulSign_mul_add_left_eq (i j k : ZMod 2) :
    Superalgebra.koszulSign i j * Superalgebra.koszulSign j (k + i) =
      Superalgebra.koszulSign j k := by
  revert i j k; decide

private theorem koszulSign_mul_self_right_eq (i j k : ZMod 2) :
    Superalgebra.koszulSign j k * Superalgebra.koszulSign i k =
      Superalgebra.koszulSign (i + j) k := by
  revert i j k; decide

omit [CharZero K] [Module K[X] R] [IsScalarTower K K[X] R] in
private theorem units_smul_eq_cast_smul (u : ℤˣ) (y : R) :
    u • y = ((u : ℤ) : K) • y := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]

private theorem nMap_nProd_of_isConformalSigmaDerivationAt
    {σ : ConformalAut K ℛ} {i : ZMod 2} {f : ConformalLinearMap K ℛ ℛ}
    (hf : IsConformalSigmaDerivationAt ℛ σ i f) {k : ZMod 2} {a : R} (b : R) (ha : a ∈ ℛ k)
    (m n : ℕ) :
    f.nMap m (nProd (K := K) (ℛ := ℛ) n a b) =
      (∑ u ∈ Finset.range (m + 1),
        (m.choose u : K) •
          nProd (K := K) (ℛ := ℛ) (u + n) (f.nMap (m - u) a) (σ b)) +
        Superalgebra.koszulSign i k • nProd (K := K) (ℛ := ℛ) n a (f.nMap m b) := by
  have h1 := DFunLike.congr_fun (hf.2 b ha) (m, n)
  simp only [ConformalLinearMap.evalOnConfPolyRight_apply, lambdaBracket_apply,
    Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply, ConformalLinearMap.evalLambda_apply,
    bracketRightVarPoly_apply, ConformalAut.one_apply, Finsupp.coe_smul, Pi.smul_apply,
    map_smul] at h1
  have hm_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 := congrArg (fun x : R ↦ ((m.factorial : K) * (n.factorial : K)) • x) h1
  simp only [units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign i k),
    smul_add, Finset.smul_sum, LinearMap.smul_apply, smul_smul] at h2
  have hlhs :
      (m.factorial : K) * (n.factorial : K) * ((m.factorial : K)⁻¹ * (n.factorial : K)⁻¹) =
        1 := by field_simp [hm_ne, hn_ne]
  rw [hlhs, one_smul] at h2
  refine h2.trans ?_
  congr 1
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_le : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    refine congrArg
      (fun c : K ↦ c • nProd (K := K) (ℛ := ℛ) (u + n) (f.nMap (m - u) a) (σ b)) ?_
    have hnat : (m - u).factorial * u.factorial * m.choose u = m.factorial := by
      have hch := Nat.add_choose_mul_factorial_mul_factorial (m - u) u
      rw [Nat.sub_add_cancel hu_le] at hch
      linarith [mul_comm (m.choose u) ((m - u).factorial * u.factorial)]
    have hm_fac : (m.factorial : K) =
        ((m - u).factorial : K) * (u.factorial : K) * (m.choose u : K) := by
      exact_mod_cast hnat.symm
    have hne1 : ((m - u).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (u.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hm_fac]; field_simp [hne1, hne2, hn_ne]
  · rw [units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign i k)]
    refine congrArg (fun c : K ↦ c • nProd (K := K) (ℛ := ℛ) n a (f.nMap m b)) ?_
    field_simp [hm_ne, hn_ne]

private theorem isConformalSigmaDerivationAt_of_nMap_nProd
    {σ : ConformalAut K ℛ} {θ : ZMod 2} {h : ConformalLinearMap K ℛ ℛ}
    (hgrad : h ∈ ConformalLinearMap.chomGrading ℛ ℛ θ)
    (hleib : ∀ ⦃k : ZMod 2⦄ ⦃a : R⦄ (b : R), a ∈ ℛ k → ∀ (m n : ℕ),
      h.nMap m (nProd (K := K) (ℛ := ℛ) n a b) =
        (∑ u ∈ Finset.range (m + 1),
          (m.choose u : K) •
            nProd (K := K) (ℛ := ℛ) (u + n) (h.nMap (m - u) a) (σ b)) +
          Superalgebra.koszulSign θ k • nProd (K := K) (ℛ := ℛ) n a (h.nMap m b)) :
    IsConformalSigmaDerivationAt ℛ σ θ h := by
  refine ⟨hgrad, fun k a b ha ↦ ?_⟩
  ext ⟨m, n⟩
  simp only [ConformalLinearMap.evalOnConfPolyRight_apply, lambdaBracket_apply,
    Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply, ConformalLinearMap.evalLambda_apply,
    bracketRightVarPoly_apply, ConformalAut.one_apply, Finsupp.coe_smul, Pi.smul_apply,
    map_smul]
  have h1 := congrArg (fun x : R ↦ ((m.factorial : K)⁻¹ * (n.factorial : K)⁻¹) • x)
    (hleib b ha m n)
  rw [units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign θ k)] at h1
  rw [units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign θ k)]
  simp only [smul_add, Finset.smul_sum, smul_smul, LinearMap.smul_apply] at h1 ⊢
  refine h1.trans ?_
  congr 1
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_le : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    refine congrArg
      (fun c : K ↦ c • nProd (K := K) (ℛ := ℛ) (u + n) (h.nMap (m - u) a) (σ b)) ?_
    have hnat : (m - u).factorial * u.factorial * m.choose u = m.factorial := by
      have hch := Nat.add_choose_mul_factorial_mul_factorial (m - u) u
      rw [Nat.sub_add_cancel hu_le] at hch
      linarith [mul_comm (m.choose u) ((m - u).factorial * u.factorial)]
    have hm_fac : (m.factorial : K) =
        ((m - u).factorial : K) * (u.factorial : K) * (m.choose u : K) := by
      exact_mod_cast hnat.symm
    have hne1 : ((m - u).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (u.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (m.choose u : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hu_le).ne'
    have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hm_fac]; field_simp [hne1, hne2, hne3, hn_ne]
  · refine congrArg (fun c : K ↦ c • nProd (K := K) (ℛ := ℛ) n a (h.nMap m b)) ?_; ring

private theorem poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (u : ℕ) :
    (∑ t ∈ s, f t).coeff u = ∑ t ∈ s, (f t).coeff u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp only [Finset.sum_insert hx, Polynomial.coeff_add, ih]

private theorem comb_binom_alternating_sum (M p u : ℕ) :
    (∑ t ∈ Finset.range (M + 1),
      (-1 : K) ^ t * (M.choose t : K) *
        (if t ≤ u then ((M + p - t).choose (u - t) : K) else 0)) =
      (p.choose u : K) := by
  have hpoly :
      (∑ t ∈ Finset.range (M + 1),
        (M.choose t : ℤ[X]) * (-Polynomial.X) ^ t * (1 + Polynomial.X) ^ (M + p - t)) =
      (1 + Polynomial.X) ^ p := by
    have hterm : ∀ t ∈ Finset.range (M + 1),
        (M.choose t : ℤ[X]) * (-Polynomial.X) ^ t * (1 + Polynomial.X) ^ (M + p - t) =
        (1 + Polynomial.X) ^ p *
          ((M.choose t : ℤ[X]) * (-Polynomial.X) ^ t * (1 + Polynomial.X) ^ (M - t)) := by
      intro t ht
      have ht_le : t ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hexp : M + p - t = p + (M - t) := by omega
      rw [hexp, pow_add]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin := add_pow (-Polynomial.X : ℤ[X]) (1 + Polynomial.X : ℤ[X]) M
    have hzero : (-Polynomial.X : ℤ[X]) + (1 + Polynomial.X) = 1 := by ring
    rw [hzero, one_pow] at hbin
    have hbin_comm :
        (∑ t ∈ Finset.range (M + 1),
          (M.choose t : ℤ[X]) * (-Polynomial.X) ^ t * (1 + Polynomial.X) ^ (M - t)) =
        ∑ t ∈ Finset.range (M + 1),
          (-Polynomial.X) ^ t * (1 + Polynomial.X) ^ (M - t) * (M.choose t : ℤ[X]) :=
      Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hbin_comm, ← hbin, mul_one]
  have hcoeffZ := congrArg (fun q : ℤ[X] ↦ q.coeff u) hpoly
  rw [poly_finset_sum_coeff] at hcoeffZ
  have htermZ : ∀ t ∈ Finset.range (M + 1),
      ((M.choose t : ℤ[X]) * (-Polynomial.X) ^ t * (1 + Polynomial.X) ^ (M + p - t)).coeff u =
      (-1 : ℤ) ^ t * (M.choose t : ℤ) *
        (if t ≤ u then ((M + p - t).choose (u - t) : ℤ) else 0) := by
    intro t _
    have hnegX : (-Polynomial.X : ℤ[X]) ^ t = Polynomial.C ((-1 : ℤ) ^ t) * Polynomial.X ^ t := by
      rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg,
        ← map_pow Polynomial.C (-1 : ℤ) t]
    have hchooseC : (M.choose t : ℤ[X]) = Polynomial.C (M.choose t : ℤ) := by rw [map_natCast]
    have hmul :
        (M.choose t : ℤ[X]) * (-Polynomial.X) ^ t * (1 + Polynomial.X) ^ (M + p - t) =
        Polynomial.C ((-1 : ℤ) ^ t * (M.choose t : ℤ)) *
          (Polynomial.X ^ t * (1 + Polynomial.X) ^ (M + p - t)) := by
      rw [hnegX, hchooseC, Polynomial.C_mul]; ring
    rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with htu
    · rw [add_comm (1 : ℤ[X]) Polynomial.X, Polynomial.coeff_X_add_one_pow]
    · simp
  have hrhsZ : ((1 + Polynomial.X : ℤ[X]) ^ p).coeff u = (p.choose u : ℤ) := by
    rw [add_comm (1 : ℤ[X]) Polynomial.X, Polynomial.coeff_X_add_one_pow]
  rw [Finset.sum_congr rfl htermZ, hrhsZ] at hcoeffZ
  exact_mod_cast hcoeffZ

private theorem triple_binom_reidx {M : Type*} [AddCommMonoid M] [Module K M]
    (m p : ℕ) (g : ℕ → ℕ → M) :
    (∑ r ∈ Finset.range (m + 1),
      ∑ s ∈ Finset.range (m - r + p + 1),
        ∑ t ∈ Finset.range (r + 1),
          ((-1 : K) ^ (m - r) * (m.choose r : K) *
            ((m - r + p).choose s : K) * (r.choose t : K)) •
            g (r - t) (t + s)) =
    ∑ u ∈ Finset.range (p + 1),
      (p.choose u : K) •
        ∑ r' ∈ Finset.range (m + 1),
          ((-1 : K) ^ (m - r') * (m.choose r' : K)) • g r' u := by
  have hreidx_r : ∀ r ∈ Finset.range (m + 1),
      (∑ s ∈ Finset.range (m - r + p + 1), ∑ t ∈ Finset.range (r + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) *
          ((m - r + p).choose s : K) * (r.choose t : K)) • g (r - t) (t + s)) =
      ∑ u ∈ Finset.range (m + p + 1), ∑ r' ∈ Finset.range (m + 1),
        if r' ≤ r ∧ r - r' ≤ u ∧ u ≤ m - r' + p then
          ((-1 : K) ^ (m - r) * (m.choose r : K) *
            ((m - r + p).choose (u - (r - r')) : K) * (r.choose (r - r') : K)) • g r' u
        else 0 := by
    intro r hr
    have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsplit : ∀ s ∈ Finset.range (m - r + p + 1), ∀ t ∈ Finset.range (r + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) *
          ((m - r + p).choose s : K) * (r.choose t : K)) • g (r - t) (t + s) =
        ∑ u ∈ Finset.range (m + p + 1), ∑ r' ∈ Finset.range (m + 1),
          if u = t + s ∧ r' = r - t then
            ((-1 : K) ^ (m - r) * (m.choose r : K) *
              ((m - r + p).choose s : K) * (r.choose t : K)) • g r' u
          else 0 := by
      intro s hs t ht
      have hs_le : s ≤ m - r + p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have ht_le : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [Finset.sum_eq_single (t + s), Finset.sum_eq_single (r - t)]
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot ⟨rfl, rfl⟩))]
      · intro r' _ hr'; simp only [hr', and_false, ↓reduceIte]
      · intro hn; exact False.elim (hn (Finset.mem_range.mpr (by omega)))
      · intro u _ hu; apply Finset.sum_eq_zero; intro r' _; simp only [hu, false_and, ↓reduceIte]
      · intro hn; exact False.elim (hn (Finset.mem_range.mpr (by omega)))
    rw [Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun t ht ↦ hsplit s hs t ht]
    simp_rw [Finset.sum_comm (s := Finset.range (r + 1)) (t := Finset.range (m + p + 1))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_le : u ≤ m + p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    simp_rw [Finset.sum_comm (s := Finset.range (r + 1)) (t := Finset.range (m + 1))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    by_cases hcond : r' ≤ r ∧ r - r' ≤ u ∧ u ≤ m - r' + p
    · have hr'r : r' ≤ r := hcond.1
      have htu : r - r' ≤ u := hcond.2.1
      have hus : u ≤ m - r' + p := hcond.2.2
      have hsub1 : r - (r - r') = r' := by omega
      have hsub2 : r - r' + (u - (r - r')) = u := by omega
      rw [Finset.sum_eq_single (u - (r - r')), Finset.sum_eq_single (r - r')]
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot ⟨hsub2.symm, hsub1.symm⟩)),
          ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hcond))]
      · intro t _ ht; have hn : ¬(u = t + (u - (r - r')) ∧ r' = r - t) := by omega
        simp only [hn, ↓reduceIte]
      · intro hn; exact False.elim (hn (Finset.mem_range.mpr (by omega)))
      · intro s _ hs; apply Finset.sum_eq_zero; intro t ht
        have ht_le : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hn : ¬(u = t + s ∧ r' = r - t) := by omega
        simp only [hn, ↓reduceIte]
      · intro hn; exact False.elim (hn (Finset.mem_range.mpr (by omega)))
    · simp only [hcond, ↓reduceIte]; apply Finset.sum_eq_zero; intro s hs
      have hs_le : s ≤ m - r + p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      apply Finset.sum_eq_zero; intro t ht
      have ht_le : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hn : ¬(u = t + s ∧ r' = r - t) := by omega
      simp only [hn, ↓reduceIte]
  have heval : ∀ u ∈ Finset.range (m + p + 1), ∀ r' ∈ Finset.range (m + 1),
      (∑ r ∈ Finset.range (m + 1),
        if r' ≤ r ∧ r - r' ≤ u ∧ u ≤ m - r' + p then
          ((-1 : K) ^ (m - r) * (m.choose r : K) *
            ((m - r + p).choose (u - (r - r')) : K) * (r.choose (r - r') : K)) • g r' u
        else 0) =
      ((p.choose u : K) * ((-1 : K) ^ (m - r') * (m.choose r' : K))) • g r' u := by
    intro u _ r' hr'
    have hr'_le : r' ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
    have hcoeff : ∀ r ∈ Finset.range (m + 1),
        (if r' ≤ r ∧ r - r' ≤ u ∧ u ≤ m - r' + p then
          ((-1 : K) ^ (m - r) * (m.choose r : K) *
            ((m - r + p).choose (u - (r - r')) : K) * (r.choose (r - r') : K)) • g r' u
        else 0) =
        (if r' ≤ r ∧ r - r' ≤ u ∧ u ≤ m - r' + p then
          ((-1 : K) ^ (m - r) * (m.choose r : K) *
            ((m - r + p).choose (u - (r - r')) : K) * (r.choose (r - r') : K)) else 0) • g r' u :=
      fun _ _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hcoeff, ← Finset.sum_smul]
    refine congrArg (fun c : K ↦ c • g r' u) ?_
    have hshift :
        (∑ r ∈ Finset.range (m + 1),
          if r' ≤ r ∧ r - r' ≤ u ∧ u ≤ m - r' + p then
            (-1 : K) ^ (m - r) * (m.choose r : K) *
              ((m - r + p).choose (u - (r - r')) : K) * (r.choose (r - r') : K)
          else 0) =
        ∑ t ∈ Finset.range (m - r' + 1),
          if t ≤ u ∧ u ≤ m - r' + p then
            (-1 : K) ^ (m - (r' + t)) * (m.choose (r' + t) : K) *
              ((m - (r' + t) + p).choose (u - t) : K) * ((r' + t).choose t : K)
          else 0 := by
      have hsplit_r :
          (∑ r ∈ Finset.range (m + 1),
            if r' ≤ r ∧ r - r' ≤ u ∧ u ≤ m - r' + p then
              (-1 : K) ^ (m - r) * (m.choose r : K) *
                ((m - r + p).choose (u - (r - r')) : K) * (r.choose (r - r') : K)
            else 0) =
          ∑ r ∈ Finset.Ico r' (m + 1),
            if r' ≤ r ∧ r - r' ≤ u ∧ u ≤ m - r' + p then
              (-1 : K) ^ (m - r) * (m.choose r : K) *
                ((m - r + p).choose (u - (r - r')) : K) * (r.choose (r - r') : K)
            else 0 := by
        symm; refine Finset.sum_subset (fun x hx ↦ ?_) (fun r hr hrnot ↦ ?_)
        · simp only [Finset.mem_Ico] at hx; exact Finset.mem_range.mpr hx.2
        · simp only [Finset.mem_range] at hr; simp only [Finset.mem_Ico] at hrnot
          have hnotle : ¬ r' ≤ r := fun h ↦ hrnot ⟨h, hr⟩
          simp only [hnotle, false_and, ↓reduceIte]
      rw [hsplit_r]; refine Finset.sum_bij (fun r _ ↦ r - r') ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Ico] at hr; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
      · intro t ht; simp only [Finset.mem_range] at ht
        exact ⟨r' + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel_left r' t⟩
      · intro r hr; simp only [Finset.mem_Ico] at hr
        have hr'r : r' ≤ r := hr.1
        have hadd : r' + (r - r') = r := Nat.add_sub_cancel' hr'r
        simp only [hr'r, true_and, hadd]
    rw [hshift]
    by_cases hup : u ≤ m - r' + p
    · have hfactor : ∀ t ∈ Finset.range (m - r' + 1),
          (if t ≤ u ∧ u ≤ m - r' + p then
            (-1 : K) ^ (m - (r' + t)) * (m.choose (r' + t) : K) *
              ((m - (r' + t) + p).choose (u - t) : K) * ((r' + t).choose t : K)
          else 0) =
          ((-1 : K) ^ (m - r') * (m.choose r' : K)) *
            ((-1 : K) ^ t * ((m - r').choose t : K) *
              (if t ≤ u then ((m - r' + p - t).choose (u - t) : K) else 0)) := by
        intro t ht
        have ht_le : t ≤ m - r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hch_nat : m.choose (r' + t) * (r' + t).choose t = m.choose r' * (m - r').choose t := by
          have h1 := Nat.choose_mul (n := m) (k := r' + t) (s := r') (by omega)
          have hsub : r' + t - r' = t := Nat.add_sub_cancel_left r' t
          have hsym : (r' + t).choose r' = (r' + t).choose t := by
            simpa [hsub] using (Nat.choose_symm (Nat.le_add_right r' t)).symm
          rw [hsym, hsub] at h1; exact h1
        have hchK : (m.choose (r' + t) : K) * ((r' + t).choose t : K) =
            (m.choose r' : K) * ((m - r').choose t : K) := by exact_mod_cast hch_nat
        have hpow : (-1 : K) ^ (m - r') = (-1 : K) ^ (m - (r' + t)) * (-1 : K) ^ t := by
          rw [← pow_add]; congr 1; omega
        have hpow' : (-1 : K) ^ (m - (r' + t)) = (-1 : K) ^ (m - r') * (-1 : K) ^ t := by
          rw [hpow, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
        by_cases htu : t ≤ u
        · have hidx : m - (r' + t) + p = m - r' + p - t := by omega
          simp only [htu, hup, and_self, ↓reduceIte, hpow', hidx]
          calc
            (-1 : K) ^ (m - r') * (-1 : K) ^ t * (m.choose (r' + t) : K) *
                ((m - r' + p - t).choose (u - t) : K) * ((r' + t).choose t : K)
              = (-1 : K) ^ (m - r') * (-1 : K) ^ t *
                  ((m.choose (r' + t) : K) * ((r' + t).choose t : K)) *
                  ((m - r' + p - t).choose (u - t) : K) := by ring
            _ = (-1 : K) ^ (m - r') * (m.choose r' : K) *
                  ((-1 : K) ^ t * ((m - r').choose t : K) *
                    ((m - r' + p - t).choose (u - t) : K)) := by rw [hchK]; ring
        · simp only [htu, false_and, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum,
        comb_binom_alternating_sum (m - r') p u, mul_comm]
    · have hp_zero : p.choose u = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hp_zero, Nat.cast_zero, zero_mul]
      apply Finset.sum_eq_zero; intro t _; simp only [hup, and_false, ↓reduceIte]
  rw [Finset.sum_congr rfl hreidx_r, Finset.sum_comm]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (Nat.le_add_left p m) 1))]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_le : u ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [Finset.smul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun r' hr' ↦ ?_
    rw [heval u (Finset.mem_range.mpr (by omega)) r' hr', smul_smul]
  · intro u hu hnot
    have hu_gt : p < u := by simp only [Finset.mem_range, not_lt] at hnot; exact hnot
    rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro r' hr'
    rw [heval u hu r' hr', Nat.choose_eq_zero_of_lt hu_gt, Nat.cast_zero, zero_mul, zero_smul]

private theorem aut_map_smul_K' (ρ : ConformalAut K ℛ) (c : K) (x : R) :
    ρ.toLinearEquiv (c • x) = c • ρ.toLinearEquiv x := by
  rw [← algebraMap_smul K[X] c, ρ.toLinearEquiv.map_smul, algebraMap_smul K[X] c]

private theorem leftCompMode_mem_commutesWithAutSubmodule
    {ρ : ConformalAut K ℛ} {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ commutesWithAutSubmodule ℛ ρ)
    (hg : g ∈ commutesWithAutSubmodule ℛ ρ) (m : ℕ) :
    ConformalLinearMap.leftCompMode ℛ f g m ∈ commutesWithAutSubmodule ℛ ρ := by
  ext n a
  simp only [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.compAutRight_nMap,
    ConformalLinearMap.leftCompMode_nMap, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfr := ConformalLinearMap.ext_iff.mp hf r (g.nMap (m - r + n) a)
  have hgr := ConformalLinearMap.ext_iff.mp hg (m - r + n) a
  simp only [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.compAutRight_nMap]
    at hfr hgr
  rw [aut_map_smul_K', hfr, hgr]

private theorem rightCompMode_mem_commutesWithAutSubmodule
    {ρ : ConformalAut K ℛ} {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ commutesWithAutSubmodule ℛ ρ)
    (hg : g ∈ commutesWithAutSubmodule ℛ ρ) (m : ℕ) :
    ConformalLinearMap.rightCompMode ℛ f g m ∈ commutesWithAutSubmodule ℛ ρ := by
  ext n a
  simp only [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.compAutRight_nMap,
    ConformalLinearMap.rightCompMode_nMap, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hgr := ConformalLinearMap.ext_iff.mp hg (m - r + n) (f.nMap r a)
  have hfr := ConformalLinearMap.ext_iff.mp hf r a
  simp only [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.compAutRight_nMap]
    at hfr hgr
  rw [aut_map_smul_K', hgr, hfr]

private theorem gcBracketMode_mem_commutesWithAutSubmodule
    {ρ : ConformalAut K ℛ} {i j : ZMod 2} {f g : ConformalLinearMap K ℛ ℛ}
    (hfi : f ∈ ConformalLinearMap.chomGrading ℛ ℛ i)
    (hgj : g ∈ ConformalLinearMap.chomGrading ℛ ℛ j)
    (hf : f ∈ commutesWithAutSubmodule ℛ ρ)
    (hg : g ∈ commutesWithAutSubmodule ℛ ρ) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f g m ∈ commutesWithAutSubmodule ℛ ρ := by
  rw [ConformalLinearMap.gcBracketMode_of_mem ℛ hfi hgj m]
  have hsmul : Superalgebra.koszulSign i j • ConformalLinearMap.rightCompMode ℛ f g m =
      ((Superalgebra.koszulSign i j : ℤ) : K) •
        ConformalLinearMap.rightCompMode ℛ f g m := by
    ext n a; rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
  rw [hsmul]
  exact (commutesWithAutSubmodule ℛ ρ).sub_mem
    (leftCompMode_mem_commutesWithAutSubmodule ℛ hf hg m)
    ((commutesWithAutSubmodule ℛ ρ).smul_of_tower_mem ((Superalgebra.koszulSign i j : ℤ) : K)
      (rightCompMode_mem_commutesWithAutSubmodule ℛ hf hg m))

private theorem chomGrading_eq_zero_of_mem_both
    {x : ConformalLinearMap K ℛ ℛ}
    (hx0 : x ∈ ConformalLinearMap.chomGrading ℛ ℛ 0)
    (hx1 : x ∈ ConformalLinearMap.chomGrading ℛ ℛ 1) :
    x = 0 := by
  have h0 : proj (ConformalLinearMap.chomGrading ℛ ℛ) 0 x = x :=
    proj_of_mem_same (ConformalLinearMap.chomGrading ℛ ℛ) hx0
  have h1 : proj (ConformalLinearMap.chomGrading ℛ ℛ) 0 x = 0 :=
    proj_of_mem_ne (ConformalLinearMap.chomGrading ℛ ℛ) hx1 (by decide : (1 : ZMod 2) ≠ 0)
  exact h0.symm.trans h1

private theorem cderSigmaSubmodule_mem_at_of_mem_chomGrading
    {σ : ConformalAut K ℛ} {i : ZMod 2} {f : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ cderSigmaSubmodule ℛ σ)
    (hfi : f ∈ ConformalLinearMap.chomGrading ℛ ℛ i) :
    f ∈ cderSigmaAtSubmodule ℛ σ i := by
  change f ∈ cderSigmaAtSubmodule ℛ σ 0 ⊔ cderSigmaAtSubmodule ℛ σ 1 at hf
  rw [Submodule.mem_sup] at hf
  obtain ⟨f0, hf0, f1, hf1, rfl⟩ := hf
  rcases eq_zero_or_eq_one i with rfl | rfl
  · have hf1_zero : f1 = 0 := by
      have h0 : f1 ∈ ConformalLinearMap.chomGrading ℛ ℛ 0 := by
        have heq : f1 = (f0 + f1) - f0 := (add_sub_cancel_left f0 f1).symm
        rw [heq]
        exact (ConformalLinearMap.chomGrading ℛ ℛ 0).sub_mem hfi hf0.1
      exact chomGrading_eq_zero_of_mem_both ℛ h0 hf1.1
    rw [hf1_zero, add_zero]; exact hf0
  · have hf0_zero : f0 = 0 := by
      have h1 : f0 ∈ ConformalLinearMap.chomGrading ℛ ℛ 1 := by
        have heq : f0 = (f0 + f1) - f1 := (add_sub_cancel_right f0 f1).symm
        rw [heq]
        exact (ConformalLinearMap.chomGrading ℛ ℛ 1).sub_mem hfi hf1.1
      exact chomGrading_eq_zero_of_mem_both ℛ hf0.1 h1
    rw [hf0_zero, zero_add]; exact hf1

private theorem gcBracketMode_left_expand
    {σ₁ σ₂ : ConformalAut K ℛ} {i j k : ZMod 2} {f g : ConformalLinearMap K ℛ ℛ}
    (hf : IsConformalSigmaDerivationAt ℛ σ₁ i f)
    (hg : IsConformalSigmaDerivationAt ℛ σ₂ j g)
    (hfσ₂ : f ∈ commutesWithAutSubmodule ℛ σ₂)
    (hgσ₁ : g ∈ commutesWithAutSubmodule ℛ σ₁)
    {a : R} (ha : a ∈ ℛ k) (b : R) (m p q : ℕ) :
    (∑ r ∈ Finset.range (m + 1),
      ((-1 : K) ^ (m - r) * (m.choose r : K)) •
        f.nMap r (g.nMap (m - r + p) (nProd (K := K) (ℛ := ℛ) q a b))) =
    (∑ r ∈ Finset.range (m + 1),
      ∑ s ∈ Finset.range (m - r + p + 1),
        ∑ t ∈ Finset.range (r + 1),
          ((-1 : K) ^ (m - r) * (m.choose r : K) *
            ((m - r + p).choose s : K) * (r.choose t : K)) •
            nProd (K := K) (ℛ := ℛ) (t + (s + q))
              (f.nMap (r - t) (g.nMap (m - r + p - s) a)) ((σ₁ * σ₂) b)) +
    (∑ r ∈ Finset.range (m + 1),
      ∑ s ∈ Finset.range (m - r + p + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) *
          ((m - r + p).choose s : K) * Superalgebra.koszulSign i (k + j)) •
          nProd (K := K) (ℛ := ℛ) (s + q)
            (g.nMap (m - r + p - s) a) (σ₂ (f.nMap r b))) +
    (∑ r ∈ Finset.range (m + 1),
      ∑ t ∈ Finset.range (r + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) *
          Superalgebra.koszulSign j k * (r.choose t : K)) •
          nProd (K := K) (ℛ := ℛ) (t + q)
            (f.nMap (r - t) a) (g.nMap (m - r + p) (σ₁ b))) +
    (∑ r ∈ Finset.range (m + 1),
      ((-1 : K) ^ (m - r) * (m.choose r : K) *
        (Superalgebra.koszulSign j k * Superalgebra.koszulSign i k)) •
        nProd (K := K) (ℛ := ℛ) q a (f.nMap r (g.nMap (m - r + p) b))) := by
  have hfσ₂_pt : ∀ (r : ℕ) (x : R), f.nMap r (σ₂ x) = σ₂ (f.nMap r x) := fun r x ↦
    (ConformalLinearMap.ext_iff.mp hfσ₂ r x).symm
  have hgσ₁_pt : ∀ (r : ℕ) (x : R), g.nMap r (σ₁ x) = σ₁ (g.nMap r x) := fun r x ↦
    (ConformalLinearMap.ext_iff.mp hgσ₁ r x).symm
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [nMap_nProd_of_isConformalSigmaDerivationAt ℛ hg b ha (m - r + p) q,
    units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign j k),
    map_add, map_sum, map_smul,
    nMap_nProd_of_isConformalSigmaDerivationAt ℛ hf (g.nMap (m - r + p) b) ha r q,
    units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign i k),
    smul_add, smul_add]
  have hL1 :
      ((-1 : K) ^ (m - r) * (m.choose r : K)) •
          ∑ x ∈ Finset.range (m - r + p + 1),
            f.nMap r (((m - r + p).choose x : K) •
              nProd (K := K) (ℛ := ℛ) (x + q) (g.nMap (m - r + p - x) a) (σ₂ b)) =
        ∑ s ∈ Finset.range (m - r + p + 1),
          ((-1 : K) ^ (m - r) * (m.choose r : K)) • ((m - r + p).choose s : K) •
            f.nMap r (nProd (K := K) (ℛ := ℛ) (s + q) (g.nMap (m - r + p - s) a) (σ₂ b)) := by
    simp only [Finset.smul_sum, map_smul]
  have hL2 :
      ((-1 : K) ^ (m - r) * (m.choose r : K)) •
          (((Superalgebra.koszulSign j k : ℤ) : K) •
              ∑ x ∈ Finset.range (r + 1),
                (r.choose x : K) • nProd (K := K) (ℛ := ℛ) (x + q)
                  (f.nMap (r - x) a) (σ₁ (g.nMap (m - r + p) b)) +
            ((Superalgebra.koszulSign j k : ℤ) : K) •
              ((Superalgebra.koszulSign i k : ℤ) : K) •
                nProd (K := K) (ℛ := ℛ) q a (f.nMap r (g.nMap (m - r + p) b))) =
        (∑ t ∈ Finset.range (r + 1),
          ((-1 : K) ^ (m - r) * (m.choose r : K)) •
            ((Superalgebra.koszulSign j k : ℤ) : K) • (r.choose t : K) •
            nProd (K := K) (ℛ := ℛ) (t + q) (f.nMap (r - t) a) (σ₁ (g.nMap (m - r + p) b))) +
        ((-1 : K) ^ (m - r) * (m.choose r : K) *
          (Superalgebra.koszulSign j k * Superalgebra.koszulSign i k)) •
          nProd (K := K) (ℛ := ℛ) q a (f.nMap r (g.nMap (m - r + p) b)) := by
    rw [smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1; simp only [smul_smul, mul_assoc]
  rw [hL1, hL2, ← add_assoc]
  congr 1
  · congr 1
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hga : g.nMap (m - r + p - s) a ∈ ℛ (k + j) := hg.1 (m - r + p - s) ha
      rw [nMap_nProd_of_isConformalSigmaDerivationAt ℛ hf (σ₂ b) hga r (s + q),
        units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign i (k + j)),
        smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, hfσ₂_pt r b]
      congr 1
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [smul_smul, mul_assoc, ConformalAut.mul_apply]
      · simp only [smul_smul, mul_assoc]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hgσ₁_pt (m - r + p) b]; simp only [smul_smul, mul_assoc]

private theorem gcBracketMode_right_expand
    {σ₁ σ₂ : ConformalAut K ℛ} (hσ₁₂ : σ₁ * σ₂ = σ₂ * σ₁)
    {i j k : ZMod 2} {f g : ConformalLinearMap K ℛ ℛ}
    (hf : IsConformalSigmaDerivationAt ℛ σ₁ i f)
    (hg : IsConformalSigmaDerivationAt ℛ σ₂ j g)
    {a : R} (ha : a ∈ ℛ k) (b : R) (m p q : ℕ) :
    (∑ r ∈ Finset.range (m + 1),
      Superalgebra.koszulSign i j •
        ((-1 : K) ^ (m - r) * (m.choose r : K)) •
          g.nMap (m - r + p) (f.nMap r (nProd (K := K) (ℛ := ℛ) q a b))) =
    (∑ r ∈ Finset.range (m + 1),
      ∑ t ∈ Finset.range (r + 1),
        ∑ s ∈ Finset.range (m - r + p + 1),
          (Superalgebra.koszulSign i j * ((-1 : K) ^ (m - r) * (m.choose r : K)) *
            (r.choose t : K) * ((m - r + p).choose s : K)) •
            nProd (K := K) (ℛ := ℛ) (s + (t + q))
              (g.nMap (m - r + p - s) (f.nMap (r - t) a)) ((σ₁ * σ₂) b)) +
    (∑ r ∈ Finset.range (m + 1),
      ∑ s ∈ Finset.range (m - r + p + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) *
          ((m - r + p).choose s : K) * Superalgebra.koszulSign i (k + j)) •
          nProd (K := K) (ℛ := ℛ) (s + q)
            (g.nMap (m - r + p - s) a) (σ₂ (f.nMap r b))) +
    (∑ r ∈ Finset.range (m + 1),
      ∑ t ∈ Finset.range (r + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) *
          Superalgebra.koszulSign j k * (r.choose t : K)) •
          nProd (K := K) (ℛ := ℛ) (t + q)
            (f.nMap (r - t) a) (g.nMap (m - r + p) (σ₁ b))) +
    (∑ r ∈ Finset.range (m + 1),
      (Superalgebra.koszulSign i j * ((-1 : K) ^ (m - r) * (m.choose r : K)) *
        (Superalgebra.koszulSign i k * Superalgebra.koszulSign j k)) •
        nProd (K := K) (ℛ := ℛ) q a (g.nMap (m - r + p) (f.nMap r b))) := by
  have hσ₁₂_pt : ∀ x : R, σ₁ (σ₂ x) = σ₂ (σ₁ x) := fun x ↦ ConformalAut.ext_iff.mp hσ₁₂ x
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [nMap_nProd_of_isConformalSigmaDerivationAt ℛ hf b ha r q,
    units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign i k),
    map_add, map_sum, map_smul,
    nMap_nProd_of_isConformalSigmaDerivationAt ℛ hg (f.nMap r b) ha (m - r + p) q,
    units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign j k),
    units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign i j),
    smul_add, smul_add, smul_add, smul_add]
  have hL1 :
      ((Superalgebra.koszulSign i j : ℤ) : K) •
          ((-1 : K) ^ (m - r) * (m.choose r : K)) •
            ∑ x ∈ Finset.range (r + 1),
              g.nMap (m - r + p) ((r.choose x : K) •
                nProd (K := K) (ℛ := ℛ) (x + q) (f.nMap (r - x) a) (σ₁ b)) =
        ∑ t ∈ Finset.range (r + 1),
          ((Superalgebra.koszulSign i j : ℤ) : K) • ((-1 : K) ^ (m - r) * (m.choose r : K)) •
            (r.choose t : K) • g.nMap (m - r + p)
              (nProd (K := K) (ℛ := ℛ) (t + q) (f.nMap (r - t) a) (σ₁ b)) := by
    simp only [Finset.smul_sum, map_smul]
  have hL2 :
      ((Superalgebra.koszulSign i j : ℤ) : K) •
          (((-1 : K) ^ (m - r) * (m.choose r : K)) •
              ((Superalgebra.koszulSign i k : ℤ) : K) •
                ∑ u ∈ Finset.range (m - r + p + 1),
                  ((m - r + p).choose u : K) •
                    nProd (K := K) (ℛ := ℛ) (u + q)
                      (g.nMap (m - r + p - u) a) (σ₂ (f.nMap r b)) +
            ((-1 : K) ^ (m - r) * (m.choose r : K)) •
              ((Superalgebra.koszulSign i k : ℤ) : K) •
                ((Superalgebra.koszulSign j k : ℤ) : K) •
                  nProd (K := K) (ℛ := ℛ) q a (g.nMap (m - r + p) (f.nMap r b))) =
        (∑ s ∈ Finset.range (m - r + p + 1),
          ((Superalgebra.koszulSign i j : ℤ) : K) • ((-1 : K) ^ (m - r) * (m.choose r : K)) •
            ((Superalgebra.koszulSign i k : ℤ) : K) • ((m - r + p).choose s : K) •
            nProd (K := K) (ℛ := ℛ) (s + q) (g.nMap (m - r + p - s) a) (σ₂ (f.nMap r b))) +
        (Superalgebra.koszulSign i j * ((-1 : K) ^ (m - r) * (m.choose r : K)) *
          (Superalgebra.koszulSign i k * Superalgebra.koszulSign j k)) •
          nProd (K := K) (ℛ := ℛ) q a (g.nMap (m - r + p) (f.nMap r b)) := by
    rw [smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    congr 1; simp only [smul_smul, mul_assoc]
  rw [hL1, hL2]
  have hterm1 :
      (∑ t ∈ Finset.range (r + 1),
        ((Superalgebra.koszulSign i j : ℤ) : K) • ((-1 : K) ^ (m - r) * (m.choose r : K)) •
          (r.choose t : K) • g.nMap (m - r + p)
            (nProd (K := K) (ℛ := ℛ) (t + q) (f.nMap (r - t) a) (σ₁ b))) =
      (∑ t ∈ Finset.range (r + 1),
        ∑ s ∈ Finset.range (m - r + p + 1),
          (Superalgebra.koszulSign i j * ((-1 : K) ^ (m - r) * (m.choose r : K)) *
            (r.choose t : K) * ((m - r + p).choose s : K)) •
            nProd (K := K) (ℛ := ℛ) (s + (t + q))
              (g.nMap (m - r + p - s) (f.nMap (r - t) a)) ((σ₁ * σ₂) b)) +
      (∑ t ∈ Finset.range (r + 1),
        ((Superalgebra.koszulSign i j : ℤ) : K) • ((-1 : K) ^ (m - r) * (m.choose r : K)) •
          (r.choose t : K) • Superalgebra.koszulSign j (k + i) •
          nProd (K := K) (ℛ := ℛ) (t + q) (f.nMap (r - t) a) (g.nMap (m - r + p) (σ₁ b))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfa : f.nMap (r - t) a ∈ ℛ (k + i) := hf.1 (r - t) ha
    rw [nMap_nProd_of_isConformalSigmaDerivationAt ℛ hg (σ₁ b) hfa (m - r + p) (t + q),
      smul_add, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [smul_smul, mul_assoc, ConformalAut.mul_apply, hσ₁₂_pt b]
  have hcomm12 :
      (∑ t ∈ Finset.range (r + 1),
        ((Superalgebra.koszulSign i j : ℤ) : K) • ((-1 : K) ^ (m - r) * (m.choose r : K)) •
          (r.choose t : K) • Superalgebra.koszulSign j (k + i) •
          nProd (K := K) (ℛ := ℛ) (t + q) (f.nMap (r - t) a) (g.nMap (m - r + p) (σ₁ b))) +
      (∑ s ∈ Finset.range (m - r + p + 1),
        ((Superalgebra.koszulSign i j : ℤ) : K) • ((-1 : K) ^ (m - r) * (m.choose r : K)) •
          ((Superalgebra.koszulSign i k : ℤ) : K) • ((m - r + p).choose s : K) •
          nProd (K := K) (ℛ := ℛ) (s + q) (g.nMap (m - r + p - s) a) (σ₂ (f.nMap r b))) =
      (∑ s ∈ Finset.range (m - r + p + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) *
          ((m - r + p).choose s : K) * Superalgebra.koszulSign i (k + j)) •
          nProd (K := K) (ℛ := ℛ) (s + q)
            (g.nMap (m - r + p - s) a) (σ₂ (f.nMap r b))) +
      (∑ t ∈ Finset.range (r + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) *
          Superalgebra.koszulSign j k * (r.choose t : K)) •
          nProd (K := K) (ℛ := ℛ) (t + q)
            (f.nMap (r - t) a) (g.nMap (m - r + p) (σ₁ b))) := by
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [smul_smul]
      refine congrArg (fun c : K ↦ c • nProd (K := K) (ℛ := ℛ) (s + q)
        (g.nMap (m - r + p - s) a) (σ₂ (f.nMap r b))) ?_
      have hsign : ((Superalgebra.koszulSign i j : ℤ) : K) *
          ((Superalgebra.koszulSign i k : ℤ) : K) =
          ((Superalgebra.koszulSign i (k + j) : ℤ) : K) := by
        rw [← Int.cast_mul, ← Units.val_mul, ← koszulSign_add_right_eq i j k]
      rw [← hsign]; ring
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign j (k + i))]
      simp only [smul_smul]
      refine congrArg (fun c : K ↦ c • nProd (K := K) (ℛ := ℛ) (t + q)
        (f.nMap (r - t) a) (g.nMap (m - r + p) (σ₁ b))) ?_
      have hsign : ((Superalgebra.koszulSign i j : ℤ) : K) *
          ((Superalgebra.koszulSign j (k + i) : ℤ) : K) =
          ((Superalgebra.koszulSign j k : ℤ) : K) := by
        rw [← Int.cast_mul, ← Units.val_mul, koszulSign_mul_add_left_eq]
      rw [← hsign]; ring
  have hreassoc : ∀ A B C D : R, A + B + (C + D) = A + (B + C) + D := fun _ _ _ _ ↦ by abel
  rw [hterm1, hreassoc, hcomm12, ← add_assoc]

private theorem gcBracketMode_mainL_eq
    (σ₁ σ₂ : ConformalAut K ℛ) (f g : ConformalLinearMap K ℛ ℛ) (a b : R) (m p q : ℕ) :
    (∑ r ∈ Finset.range (m + 1),
      ∑ s ∈ Finset.range (m - r + p + 1),
        ∑ t ∈ Finset.range (r + 1),
          ((-1 : K) ^ (m - r) * (m.choose r : K) *
            ((m - r + p).choose s : K) * (r.choose t : K)) •
            nProd (K := K) (ℛ := ℛ) (t + (s + q))
              (f.nMap (r - t) (g.nMap (m - r + p - s) a)) ((σ₁ * σ₂) b)) =
    ∑ u ∈ Finset.range (p + 1),
      (p.choose u : K) •
        nProd (K := K) (ℛ := ℛ) (u + q)
          ((ConformalLinearMap.leftCompMode ℛ f g m).nMap (p - u) a) ((σ₁ * σ₂) b) := by
  have h1 :
      (∑ r ∈ Finset.range (m + 1),
        ∑ s ∈ Finset.range (m - r + p + 1),
          ∑ t ∈ Finset.range (r + 1),
            ((-1 : K) ^ (m - r) * (m.choose r : K) *
              ((m - r + p).choose s : K) * (r.choose t : K)) •
              nProd (K := K) (ℛ := ℛ) (t + (s + q))
                (f.nMap (r - t) (g.nMap (m - r + p - s) a)) ((σ₁ * σ₂) b)) =
      ∑ r ∈ Finset.range (m + 1),
        ∑ s ∈ Finset.range (m - r + p + 1),
          ∑ t ∈ Finset.range (r + 1),
            ((-1 : K) ^ (m - r) * (m.choose r : K) *
              ((m - r + p).choose s : K) * (r.choose t : K)) •
              nProd (K := K) (ℛ := ℛ) ((t + s) + q)
                (f.nMap (r - t) (g.nMap (m + p - (r - t) - (t + s)) a)) ((σ₁ * σ₂) b) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ m - r + p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_le : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hidx1 : t + (s + q) = (t + s) + q := by omega
    have hidx2 : m - r + p - s = m + p - (r - t) - (t + s) := by omega
    rw [hidx1, hidx2]
  rw [h1, triple_binom_reidx m p (fun r' u ↦ nProd (K := K) (ℛ := ℛ) (u + q)
    (f.nMap r' (g.nMap (m + p - r' - u) a)) ((σ₁ * σ₂) b))]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu_le : u ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  simp only [ConformalLinearMap.leftCompMode_nMap, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r' hr' ↦ ?_
  have hr'_le : r' ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
  have hidx : m + p - r' - u = m - r' + (p - u) := by omega
  rw [hidx]

private theorem gcBracketMode_mainR_eq
    (σ₁ σ₂ : ConformalAut K ℛ) (i j : ZMod 2) (f g : ConformalLinearMap K ℛ ℛ)
    (a b : R) (m p q : ℕ) :
    (∑ r ∈ Finset.range (m + 1),
      ∑ t ∈ Finset.range (r + 1),
        ∑ s ∈ Finset.range (m - r + p + 1),
          (Superalgebra.koszulSign i j * ((-1 : K) ^ (m - r) * (m.choose r : K)) *
            (r.choose t : K) * ((m - r + p).choose s : K)) •
            nProd (K := K) (ℛ := ℛ) (s + (t + q))
              (g.nMap (m - r + p - s) (f.nMap (r - t) a)) ((σ₁ * σ₂) b)) =
    ∑ u ∈ Finset.range (p + 1),
      (p.choose u : K) •
        nProd (K := K) (ℛ := ℛ) (u + q)
          ((Superalgebra.koszulSign i j •
            ConformalLinearMap.rightCompMode ℛ f g m).nMap (p - u) a) ((σ₁ * σ₂) b) := by
  have h1 :
      (∑ r ∈ Finset.range (m + 1),
        ∑ t ∈ Finset.range (r + 1),
          ∑ s ∈ Finset.range (m - r + p + 1),
            (Superalgebra.koszulSign i j * ((-1 : K) ^ (m - r) * (m.choose r : K)) *
              (r.choose t : K) * ((m - r + p).choose s : K)) •
              nProd (K := K) (ℛ := ℛ) (s + (t + q))
                (g.nMap (m - r + p - s) (f.nMap (r - t) a)) ((σ₁ * σ₂) b)) =
      Superalgebra.koszulSign i j •
        ∑ r ∈ Finset.range (m + 1),
          ∑ s ∈ Finset.range (m - r + p + 1),
            ∑ t ∈ Finset.range (r + 1),
              ((-1 : K) ^ (m - r) * (m.choose r : K) *
                ((m - r + p).choose s : K) * (r.choose t : K)) •
                nProd (K := K) (ℛ := ℛ) ((t + s) + q)
                  (g.nMap (m + p - (r - t) - (t + s)) (f.nMap (r - t) a)) ((σ₁ * σ₂) b) := by
    rw [units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign i j)]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ m - r + p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_le : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hidx1 : s + (t + q) = (t + s) + q := by omega
    have hidx2 : m - r + p - s = m + p - (r - t) - (t + s) := by omega
    rw [hidx1, hidx2, smul_smul]
    refine congrArg (fun c : K ↦ c • nProd (K := K) (ℛ := ℛ) ((t + s) + q)
      (g.nMap (m + p - (r - t) - (t + s)) (f.nMap (r - t) a)) ((σ₁ * σ₂) b)) ?_
    ring
  rw [h1, triple_binom_reidx (K := K) m p (fun r' u ↦ nProd (K := K) (ℛ := ℛ) (u + q)
    (g.nMap (m + p - r' - u) (f.nMap r' a)) ((σ₁ * σ₂) b)),
    units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign i j), Finset.smul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu_le : u ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  have hright_u :
      (Superalgebra.koszulSign i j • ConformalLinearMap.rightCompMode ℛ f g m).nMap (p - u) a =
        ((Superalgebra.koszulSign i j : ℤ) : K) •
          (ConformalLinearMap.rightCompMode ℛ f g m).nMap (p - u) a :=
    units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign i j) _
  rw [hright_u, ConformalLinearMap.rightCompMode_nMap]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun r' hr' ↦ ?_
  have hr'_le : r' ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
  have hidx : m + p - r' - u = m - r' + (p - u) := by omega
  rw [hidx]
  refine congrArg (fun c : K ↦ c • nProd (K := K) (ℛ := ℛ) (u + q)
    (g.nMap (m - r' + (p - u)) (f.nMap r' a)) ((σ₁ * σ₂) b)) ?_
  ring

private theorem gcBracketMode_tail_eq
    (i j k : ZMod 2) (f g : ConformalLinearMap K ℛ ℛ) (a b : R) (m p q : ℕ) :
    (∑ r ∈ Finset.range (m + 1),
      ((-1 : K) ^ (m - r) * (m.choose r : K) *
        (Superalgebra.koszulSign j k * Superalgebra.koszulSign i k)) •
        nProd (K := K) (ℛ := ℛ) q a (f.nMap r (g.nMap (m - r + p) b))) -
    (∑ r ∈ Finset.range (m + 1),
      (Superalgebra.koszulSign i j * ((-1 : K) ^ (m - r) * (m.choose r : K)) *
        (Superalgebra.koszulSign i k * Superalgebra.koszulSign j k)) •
        nProd (K := K) (ℛ := ℛ) q a (g.nMap (m - r + p) (f.nMap r b))) =
    Superalgebra.koszulSign (i + j) k •
      nProd (K := K) (ℛ := ℛ) q a
        ((ConformalLinearMap.leftCompMode ℛ f g m).nMap p b -
          (Superalgebra.koszulSign i j •
            ConformalLinearMap.rightCompMode ℛ f g m).nMap p b) := by
  have hright_b :
      (Superalgebra.koszulSign i j • ConformalLinearMap.rightCompMode ℛ f g m).nMap p b =
        ((Superalgebra.koszulSign i j : ℤ) : K) •
          (ConformalLinearMap.rightCompMode ℛ f g m).nMap p b :=
    units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign i j) _
  rw [hright_b,
    units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign (i + j) k),
    ConformalLinearMap.leftCompMode_nMap, ConformalLinearMap.rightCompMode_nMap]
  simp only [map_sub, map_sum, map_smul, Finset.smul_sum, smul_sub, smul_smul]
  have hsign_ijk : ((Superalgebra.koszulSign (i + j) k : ℤ) : K) =
      ((Superalgebra.koszulSign i k : ℤ) : K) * ((Superalgebra.koszulSign j k : ℤ) : K) := by
    rw [← koszulSign_mul_self_right_eq i j k, Units.val_mul, Int.cast_mul, mul_comm]
  rw [hsign_ijk]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine congrArg (fun c : K ↦ c • nProd (K := K) (ℛ := ℛ) q a
      (f.nMap r (g.nMap (m - r + p) b))) ?_
    ring
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine congrArg (fun c : K ↦ c • nProd (K := K) (ℛ := ℛ) q a
      (g.nMap (m - r + p) (f.nMap r b))) ?_
    ring

private theorem gcBracketMode_isConformalSigmaDerivationAt
    {σ₁ σ₂ : ConformalAut K ℛ} (hσ₁₂ : σ₁ * σ₂ = σ₂ * σ₁)
    {i j : ZMod 2} {f g : ConformalLinearMap K ℛ ℛ}
    (hf : IsConformalSigmaDerivationAt ℛ σ₁ i f)
    (hg : IsConformalSigmaDerivationAt ℛ σ₂ j g)
    (hfσ₂ : f ∈ commutesWithAutSubmodule ℛ σ₂)
    (hgσ₁ : g ∈ commutesWithAutSubmodule ℛ σ₁) (m : ℕ) :
    IsConformalSigmaDerivationAt ℛ (σ₁ * σ₂) (i + j)
      (ConformalLinearMap.gcBracketMode ℛ f g m) := by
  refine isConformalSigmaDerivationAt_of_nMap_nProd ℛ
    (ConformalLinearMap.gcBracketMode_mem_chomGrading ℛ hf.1 hg.1 m) fun k a b ha p q ↦ ?_
  rw [ConformalLinearMap.gcBracketMode_of_mem ℛ hf.1 hg.1 m]
  have hright : ∀ u' : ℕ, ∀ x' : R,
      (Superalgebra.koszulSign i j • ConformalLinearMap.rightCompMode ℛ f g m).nMap u' x' =
        Superalgebra.koszulSign i j • (ConformalLinearMap.rightCompMode ℛ f g m).nMap u' x' :=
    fun _ _ ↦ rfl
  have hcancel : ∀ x1 x2 x3 x4 y1 y4 : R,
      x1 + x2 + x3 + x4 - (y1 + x2 + x3 + y4) = (x1 - y1) + (x4 - y4) := fun _ _ _ _ _ _ ↦ by
    abel
  simp only [ConformalLinearMap.sub_nMap, ConformalLinearMap.leftCompMode_nMap]
  conv_lhs =>
    rw [hright p, ConformalLinearMap.rightCompMode_nMap,
      units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign i j), Finset.smul_sum]
    simp only [← units_smul_eq_cast_smul (K := K) (Superalgebra.koszulSign i j)]
  rw [gcBracketMode_left_expand ℛ hf hg hfσ₂ hgσ₁ ha b m p q,
    gcBracketMode_right_expand ℛ hσ₁₂ hf hg ha b m p q,
    gcBracketMode_mainL_eq ℛ σ₁ σ₂ f g a b m p q,
    gcBracketMode_mainR_eq ℛ σ₁ σ₂ i j f g a b m p q,
    hcancel, gcBracketMode_tail_eq ℛ i j k f g a b m p q]
  simp only [ConformalLinearMap.leftCompMode_nMap, map_sub, LinearMap.sub_apply,
    smul_sub, Finset.sum_sub_distrib]

/-- Homogeneous step of Proposition 3.3: when `G` is abelian and `σ, τ ∈ G`, the `m`-th mode
`[f_{(m)} g]` of homogeneous elements `f ∈ CDer_σ^-(R)_i` and `g ∈ CDer_τ^-(R)_j` lies in
`CDer_{στ}^-(R)_{i + j}`. -/
theorem gcBracketMode_mem_cderSigmaMinusSubmodule_inf_chomGrading
    {G : Subgroup (ConformalAut K ℛ)} (hcomm : ∀ σ ∈ G, ∀ τ ∈ G, σ * τ = τ * σ)
    {σ τ : ConformalAut K ℛ} (hσ : σ ∈ G) (hτ : τ ∈ G)
    {i j : ZMod 2} {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ cderSigmaMinusSubmodule ℛ G σ ∧ f ∈ ConformalLinearMap.chomGrading ℛ ℛ i)
    (hg : g ∈ cderSigmaMinusSubmodule ℛ G τ ∧ g ∈ ConformalLinearMap.chomGrading ℛ ℛ j)
    (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f g m ∈ cderSigmaMinusSubmodule ℛ G (σ * τ) ∧
      ConformalLinearMap.gcBracketMode ℛ f g m ∈ ConformalLinearMap.chomGrading ℛ ℛ (i + j) := by
  have hf_at := cderSigmaSubmodule_mem_at_of_mem_chomGrading ℛ hf.1.1 hf.2
  have hg_at := cderSigmaSubmodule_mem_at_of_mem_chomGrading ℛ hg.1.1 hg.2
  have hf_comm := ((mem_cderSigmaMinusSubmodule ℛ G σ f).mp hf.1).2
  have hg_comm := ((mem_cderSigmaMinusSubmodule ℛ G τ g).mp hg.1).2
  have hder := gcBracketMode_isConformalSigmaDerivationAt ℛ (hcomm σ hσ τ hτ)
    hf_at hg_at (hf_comm τ hτ) (hg_comm σ hσ) m
  have hmem_sub :
      ConformalLinearMap.gcBracketMode ℛ f g m ∈ cderSigmaSubmodule ℛ (σ * τ) := by
    change ConformalLinearMap.gcBracketMode ℛ f g m ∈
      cderSigmaTauAtSubmodule ℛ (σ * τ) 1 0 ⊔ cderSigmaTauAtSubmodule ℛ (σ * τ) 1 1
    rcases eq_zero_or_eq_one (i + j) with hij | hij
    · rw [hij] at hder; exact Submodule.mem_sup_left hder
    · rw [hij] at hder; exact Submodule.mem_sup_right hder
  have hmem_inf :
      ConformalLinearMap.gcBracketMode ℛ f g m ∈ ⨅ ρ : G, commutesWithAutSubmodule ℛ ρ.1 := by
    rw [Submodule.mem_iInf]; intro ρ
    exact gcBracketMode_mem_commutesWithAutSubmodule ℛ hf.2 hg.2
      (hf_comm ρ.1 ρ.2) (hg_comm ρ.1 ρ.2) m
  exact ⟨⟨hmem_sub, hmem_inf⟩, hder.1⟩

private theorem aut_comm_proj (ρ : ConformalAut K ℛ) (j : ZMod 2) (x : R) :
    ρ (proj ℛ j x) = proj ℛ j (ρ x) := by
  have hρx : ρ (proj ℛ 0 x) + ρ (proj ℛ 1 x) = ρ x := by
    rw [← map_add, proj_zero_add_proj_one ℛ x]
  rcases eq_zero_or_eq_one j with rfl | rfl
  · have hp := congrArg (proj ℛ 0) hρx
    rw [map_add, proj_of_mem_same ℛ (ρ.map_mem_grading (proj_mem ℛ 0 x)),
      proj_of_mem_ne ℛ (ρ.map_mem_grading (proj_mem ℛ 1 x)) (by decide), add_zero] at hp
    exact hp
  · have hp := congrArg (proj ℛ 1) hρx
    rw [map_add, proj_of_mem_ne ℛ (ρ.map_mem_grading (proj_mem ℛ 0 x)) (by decide),
      zero_add, proj_of_mem_same ℛ (ρ.map_mem_grading (proj_mem ℛ 1 x))] at hp
    exact hp

private theorem chomComponent_mem_commutesWithAutSubmodule
    {ρ : ConformalAut K ℛ} {f : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ commutesWithAutSubmodule ℛ ρ) (θ : ZMod 2) :
    f.chomComponent θ ∈ commutesWithAutSubmodule ℛ ρ := by
  ext n a
  have hcomp : ∀ (g : ConformalLinearMap K ℛ ℛ) (x : R), (g.chomComponent θ).nMap n x =
      proj ℛ 0 (g.nMap n (proj ℛ (0 - θ) x)) + proj ℛ 1 (g.nMap n (proj ℛ (1 - θ) x)) :=
    fun _ _ ↦ rfl
  simp only [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.compAutRight_nMap,
    hcomp, map_add]
  have hf0 := ConformalLinearMap.ext_iff.mp hf n (proj ℛ (0 - θ) a)
  have hf1 := ConformalLinearMap.ext_iff.mp hf n (proj ℛ (1 - θ) a)
  simp only [ConformalLinearMap.compAutLeft_nMap, ConformalLinearMap.compAutRight_nMap]
    at hf0 hf1
  rw [aut_comm_proj ℛ ρ 0, aut_comm_proj ℛ ρ 1, hf0, hf1,
    aut_comm_proj ℛ ρ (0 - θ), aut_comm_proj ℛ ρ (1 - θ)]

private theorem chomComponent_mem_cderSigmaSubmodule
    {σ : ConformalAut K ℛ} {f : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ cderSigmaSubmodule ℛ σ) (θ : ZMod 2) :
    f.chomComponent θ ∈ cderSigmaSubmodule ℛ σ := by
  change f ∈ cderSigmaAtSubmodule ℛ σ 0 ⊔ cderSigmaAtSubmodule ℛ σ 1 at hf
  change f.chomComponent θ ∈ cderSigmaAtSubmodule ℛ σ 0 ⊔ cderSigmaAtSubmodule ℛ σ 1
  rw [Submodule.mem_sup] at hf ⊢
  obtain ⟨f0, hf0, f1, hf1, rfl⟩ := hf
  have hcomp0 : (f0 + f1).chomComponent 0 = f0 := by
    have hsum : ((f0 + f1).chomComponent 0 - f0) + ((f0 + f1).chomComponent 1 - f1) = 0 := by
      calc ((f0 + f1).chomComponent 0 - f0) + ((f0 + f1).chomComponent 1 - f1)
          = ((f0 + f1).chomComponent 0 + (f0 + f1).chomComponent 1) - (f0 + f1) := by abel
        _ = (f0 + f1) - (f0 + f1) := by rw [(f0 + f1).chomComponent_zero_add_one]
        _ = 0 := sub_self (f0 + f1)
    have heq : (f0 + f1).chomComponent 0 - f0 = -((f0 + f1).chomComponent 1 - f1) :=
      eq_neg_of_add_eq_zero_left hsum
    have h0 : (f0 + f1).chomComponent 0 - f0 ∈ ConformalLinearMap.chomGrading ℛ ℛ 0 :=
      (ConformalLinearMap.chomGrading ℛ ℛ 0).sub_mem ((f0 + f1).chomComponent_mem 0) hf0.1
    have h1 : (f0 + f1).chomComponent 0 - f0 ∈ ConformalLinearMap.chomGrading ℛ ℛ 1 := by
      rw [heq]; exact (ConformalLinearMap.chomGrading ℛ ℛ 1).neg_mem
        ((ConformalLinearMap.chomGrading ℛ ℛ 1).sub_mem ((f0 + f1).chomComponent_mem 1) hf1.1)
    exact sub_eq_zero.mp (chomGrading_eq_zero_of_mem_both ℛ h0 h1)
  have hcomp1 : (f0 + f1).chomComponent 1 = f1 := by
    have htot := (f0 + f1).chomComponent_zero_add_one
    rw [hcomp0] at htot; exact add_left_cancel htot
  rcases eq_zero_or_eq_one θ with rfl | rfl
  · rw [hcomp0]; exact ⟨f0, hf0, 0, (cderSigmaAtSubmodule ℛ σ 1).zero_mem, add_zero f0⟩
  · rw [hcomp1]; exact ⟨0, (cderSigmaAtSubmodule ℛ σ 0).zero_mem, f1, hf1, zero_add f1⟩

private theorem chomComponent_mem_cderSigmaMinusSubmodule
    {G : Subgroup (ConformalAut K ℛ)} {σ : ConformalAut K ℛ} {f : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ cderSigmaMinusSubmodule ℛ G σ) (θ : ZMod 2) :
    f.chomComponent θ ∈ cderSigmaMinusSubmodule ℛ G σ ∧
      f.chomComponent θ ∈ ConformalLinearMap.chomGrading ℛ ℛ θ := by
  refine ⟨⟨chomComponent_mem_cderSigmaSubmodule ℛ hf.1 θ, ?_⟩, f.chomComponent_mem θ⟩
  change f.chomComponent θ ∈ ⨅ ρ : G, commutesWithAutSubmodule ℛ ρ.1
  rw [Submodule.mem_iInf]; intro ρ
  exact chomComponent_mem_commutesWithAutSubmodule ℛ
    (((mem_cderSigmaMinusSubmodule ℛ G σ f).mp hf).2 ρ.1 ρ.2) θ

private theorem gcBracketMode_mem_cderSigmaMinusSubmodule
    {G : Subgroup (ConformalAut K ℛ)} (hcomm : ∀ σ ∈ G, ∀ τ ∈ G, σ * τ = τ * σ)
    {σ τ : ConformalAut K ℛ} (hσ : σ ∈ G) (hτ : τ ∈ G)
    {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ cderSigmaMinusSubmodule ℛ G σ)
    (hg : g ∈ cderSigmaMinusSubmodule ℛ G τ) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f g m ∈ cderSigmaMinusSubmodule ℛ G (σ * τ) := by
  have hf0 := chomComponent_mem_cderSigmaMinusSubmodule ℛ hf 0
  have hf1 := chomComponent_mem_cderSigmaMinusSubmodule ℛ hf 1
  have hg0 := chomComponent_mem_cderSigmaMinusSubmodule ℛ hg 0
  have hg1 := chomComponent_mem_cderSigmaMinusSubmodule ℛ hg 1
  rw [← f.chomComponent_zero_add_one, ← g.chomComponent_zero_add_one,
    ConformalLinearMap.gcBracketMode_add_left, ConformalLinearMap.gcBracketMode_add_right,
    ConformalLinearMap.gcBracketMode_add_right]
  exact (cderSigmaMinusSubmodule ℛ G (σ * τ)).add_mem
    ((cderSigmaMinusSubmodule ℛ G (σ * τ)).add_mem
      (gcBracketMode_mem_cderSigmaMinusSubmodule_inf_chomGrading ℛ hcomm hσ hτ hf0 hg0 m).1
      (gcBracketMode_mem_cderSigmaMinusSubmodule_inf_chomGrading ℛ hcomm hσ hτ hf0 hg1 m).1)
    ((cderSigmaMinusSubmodule ℛ G (σ * τ)).add_mem
      (gcBracketMode_mem_cderSigmaMinusSubmodule_inf_chomGrading ℛ hcomm hσ hτ hf1 hg0 m).1
      (gcBracketMode_mem_cderSigmaMinusSubmodule_inf_chomGrading ℛ hcomm hσ hτ hf1 hg1 m).1)

/-- Proposition 3.3: when `G` is commutative, the small interior `CDer_G^-(R)` is closed
under all `m`-th modes `[f_{(m)} g]` of the general linear conformal `λ`-bracket. -/
theorem prop_3_3_cderGroupMinus_closed
    {G : Subgroup (ConformalAut K ℛ)} (hcomm : ∀ σ ∈ G, ∀ τ ∈ G, σ * τ = τ * σ)
    {f g : ConformalLinearMap K ℛ ℛ}
    (hf : f ∈ cderGroupMinus ℛ G) (hg : g ∈ cderGroupMinus ℛ G) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f g m ∈ cderGroupMinus ℛ G := by
  change f ∈ ⨆ σ : G, cderSigmaMinusSubmodule ℛ G σ.1 at hf
  change g ∈ ⨆ σ : G, cderSigmaMinusSubmodule ℛ G σ.1 at hg
  change ConformalLinearMap.gcBracketMode ℛ f g m ∈ ⨆ σ : G, cderSigmaMinusSubmodule ℛ G σ.1
  induction hf using Submodule.iSup_induction' with
  | mem σ x hx =>
    induction hg using Submodule.iSup_induction' with
    | mem τ y hy =>
      exact Submodule.mem_iSup_of_mem ⟨σ.1 * τ.1, G.mul_mem σ.2 τ.2⟩
        (gcBracketMode_mem_cderSigmaMinusSubmodule ℛ hcomm σ.2 τ.2 hx hy m)
    | zero =>
      rw [show ConformalLinearMap.gcBracketMode ℛ x 0 m = 0 by
        simpa using ConformalLinearMap.gcBracketMode_smul_right ℛ (0 : K) x 0 m]
      exact Submodule.zero_mem _
    | add _ _ _ _ ihy₁ ihy₂ =>
      rw [ConformalLinearMap.gcBracketMode_add_right]; exact Submodule.add_mem _ ihy₁ ihy₂
  | zero =>
    rw [show ConformalLinearMap.gcBracketMode ℛ 0 g m = 0 by
      simpa using ConformalLinearMap.gcBracketMode_smul_left ℛ (0 : K) 0 g m]
    exact Submodule.zero_mem _
  | add _ _ _ _ ihx₁ ihx₂ =>
    rw [ConformalLinearMap.gcBracketMode_add_left]; exact Submodule.add_mem _ ihx₁ ihx₂

/-! ### Proposition 3.4: Rationality of the bilateral Hilbert series -/

omit [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ] in
private theorem leftCompMode_partial_right_zero (f g : ConformalLinearMap K ℛ ℛ) :
    ConformalLinearMap.leftCompMode ℛ f ((Polynomial.X : K[X]) • g) 0 =
      (Polynomial.X : K[X]) • ConformalLinearMap.leftCompMode ℛ f g 0 := by
  ext n a
  simp only [ConformalLinearMap.leftCompMode_nMap, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_smul, zero_add,
    ConformalLinearMap.partial_nMap]
  split_ifs <;> simp

omit [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ] in
private theorem rightCompMode_partial_right_zero (f g : ConformalLinearMap K ℛ ℛ) :
    ConformalLinearMap.rightCompMode ℛ f ((Polynomial.X : K[X]) • g) 0 =
      (Polynomial.X : K[X]) • ConformalLinearMap.rightCompMode ℛ f g 0 := by
  ext n a
  simp only [ConformalLinearMap.rightCompMode_nMap, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_smul, zero_add,
    ConformalLinearMap.partial_nMap]

private theorem gcBracketMode_partial_right_zero (f g : ConformalLinearMap K ℛ ℛ) :
    ConformalLinearMap.gcBracketMode ℛ f ((Polynomial.X : K[X]) • g) 0 =
      (Polynomial.X : K[X]) • ConformalLinearMap.gcBracketMode ℛ f g 0 := by
  have hhom : ∀ {i j : ZMod 2} {u v : ConformalLinearMap K ℛ ℛ},
      u ∈ ConformalLinearMap.chomGrading ℛ ℛ i → v ∈ ConformalLinearMap.chomGrading ℛ ℛ j →
      ConformalLinearMap.gcBracketMode ℛ u ((Polynomial.X : K[X]) • v) 0 =
        (Polynomial.X : K[X]) • ConformalLinearMap.gcBracketMode ℛ u v 0 := by
    intro i j u v hu hv
    rw [ConformalLinearMap.gcBracketMode_of_mem ℛ hu hv 0,
      ConformalLinearMap.gcBracketMode_of_mem ℛ hu (IsEvenTranslation.partial_mem_grading hv) 0,
      leftCompMode_partial_right_zero, rightCompMode_partial_right_zero, smul_sub]
    congr 1
    rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;>
      simp [h, Units.smul_def, neg_smul, smul_neg]
  rw [← f.chomComponent_zero_add_one, ← g.chomComponent_zero_add_one, smul_add,
    ConformalLinearMap.gcBracketMode_add_left, ConformalLinearMap.gcBracketMode_add_right,
    ConformalLinearMap.gcBracketMode_add_right, ConformalLinearMap.gcBracketMode_add_left,
    ConformalLinearMap.gcBracketMode_add_right, ConformalLinearMap.gcBracketMode_add_right,
    smul_add, smul_add, smul_add, hhom (f.chomComponent_mem 0) (g.chomComponent_mem 0),
    hhom (f.chomComponent_mem 0) (g.chomComponent_mem 1),
    hhom (f.chomComponent_mem 1) (g.chomComponent_mem 0),
    hhom (f.chomComponent_mem 1) (g.chomComponent_mem 1)]

private theorem gcBracketMode_smul_poly_right_zero (p : K[X])
    (f g : ConformalLinearMap K ℛ ℛ) :
    ConformalLinearMap.gcBracketMode ℛ f (p • g) 0 =
      p • ConformalLinearMap.gcBracketMode ℛ f g 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_smul, ConformalLinearMap.gcBracketMode_add_right, hp, hq, add_smul]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, mul_smul,
      ← Polynomial.algebraMap_eq, algebraMap_smul K[X] c, algebraMap_smul K[X] c,
      ConformalLinearMap.gcBracketMode_smul_right]
    congr 1
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, mul_smul, gcBracketMode_partial_right_zero, ih]

private theorem zpowers_comm (σ : ConformalAut K ℛ) :
    ∀ a ∈ Subgroup.zpowers σ, ∀ b ∈ Subgroup.zpowers σ, a * b = b * a := by
  rintro a ha b hb
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  rw [← zpow_add, ← zpow_add, add_comm]

/-- The `K[X]`-linear degree-shifting adjoint operator `φ_d(f) = [d_{(0)} f]` from
`CDer_{σ^k}^-(R)` to `CDer_{σ^{k + l₀}}^-(R)` induced by `d ∈ CDer_{σ^{l₀}}^-(R)`
(`Proposition 3.3` + `3.4`). -/
noncomputable def adZeroModeShift (σ : ConformalAut K ℛ) (l₀ : ℕ)
    (d : cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ (l₀ : ℤ))) (k : ℤ) :
    cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ k) →ₗ[K[X]]
      cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ (k + (l₀ : ℤ))) where
  toFun f :=
    ⟨ConformalLinearMap.gcBracketMode ℛ d.1 f.1 0, by
      have hmem := gcBracketMode_mem_cderSigmaMinusSubmodule ℛ (zpowers_comm ℛ σ)
        (Subgroup.zpow_mem_zpowers σ (l₀ : ℤ)) (Subgroup.zpow_mem_zpowers σ k) d.2 f.2 0
      rwa [← zpow_add, add_comm (l₀ : ℤ) k] at hmem⟩
  map_add' f g := Subtype.ext (ConformalLinearMap.gcBracketMode_add_right ℛ d.1 f.1 g.1 0)
  map_smul' p f := Subtype.ext (gcBracketMode_smul_poly_right_zero ℛ p d.1 f.1)

/-- Under bijectivity of `adZeroModeShift ℛ σ l₀ d k : CDer_{σ^k}^-(R) → CDer_{σ^{k+l₀}}^-(R)`
for all `k ≠ l₀`, the `K[X]`-module ranks satisfy `rank(CDer_{σ^{k+l₀}}^-(R)) =
rank(CDer_{σ^k}^-(R))` for all `k ≠ l₀`. -/
theorem cderSigmaMinusSubmodule_rank_periodic
    (σ : ConformalAut K ℛ) (l₀ : ℕ)
    (hshift : ∃ d : cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ (l₀ : ℤ)),
      ∀ k : ℤ, k ≠ (l₀ : ℤ) → Function.Bijective (adZeroModeShift ℛ σ l₀ d k))
    (k : ℤ) (hk : k ≠ (l₀ : ℤ)) :
    Module.rank K[X]
      (cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ (k + (l₀ : ℤ)))) =
    Module.rank K[X] (cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ k)) := by
  obtain ⟨d, hd⟩ := hshift
  exact (LinearEquiv.ofBijective (adZeroModeShift ℛ σ l₀ d k) (hd k hk)).rank_eq.symm

/-- Explicit numerator Laurent polynomial `P ∈ ℤ[t, t⁻¹]` supported in `[l₀ + 1, 2 l₀]`
for Proposition 3.4, built from finite-rank witnesses `c : ℤ → ℕ`. -/
noncomputable def prop34NumeratorPoly (c : ℤ → ℕ) (l₀ : ℕ) : LaurentPolynomial ℤ :=
  ∑ k ∈ Finset.Icc ((l₀ : ℤ) + 1) (2 * (l₀ : ℤ)),
    AddMonoidAlgebra.single k ((c k : ℤ) - (c (k - (l₀ : ℤ)) : ℤ))

/-- Coefficient identity `(1 - t^{l₀}) H(CDer_G^-(R), t) = P(t)` for Proposition 3.4. -/
theorem cderSigmaMinusSubmodule_hilbert_eq_coeff
    (σ : ConformalAut K ℛ) (l₀ : ℕ) (hl₀ : 0 < l₀)
    (hshift : ∃ d : cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ (l₀ : ℤ)),
      ∀ k : ℤ, k ≠ (l₀ : ℤ) → Function.Bijective (adZeroModeShift ℛ σ l₀ d k))
    (c : ℤ → ℕ)
    (hc : ∀ m : ℤ, (c m : Cardinal) =
      Module.rank K[X] (cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ m)))
    (k : ℤ) :
    (c k : ℤ) - (c (k - (l₀ : ℤ)) : ℤ) = (prop34NumeratorPoly c l₀).coeff k := by
  have hzero_of_ne : ∀ m : ℤ, m ≠ 2 * (l₀ : ℤ) →
      (c m : ℤ) - (c (m - (l₀ : ℤ)) : ℤ) = 0 := by
    intro m hm
    have hm' : m - (l₀ : ℤ) ≠ (l₀ : ℤ) := by omega
    have hper := cderSigmaMinusSubmodule_rank_periodic ℛ σ l₀ hshift (m - (l₀ : ℤ)) hm'
    rw [sub_add_cancel] at hper
    have hcard : (c m : Cardinal) = (c (m - (l₀ : ℤ)) : Cardinal) := by
      rw [hc m, hc (m - (l₀ : ℤ)), hper]
    have hnat : c m = c (m - (l₀ : ℤ)) := Nat.cast_injective hcard
    rw [hnat, sub_self]
  rw [prop34NumeratorPoly, laurent_coeff_sum]
  simp only [laurent_coeff_single]
  by_cases hk : k = 2 * (l₀ : ℤ)
  · subst hk
    have hl₀Z : (0 : ℤ) < (l₀ : ℤ) := Nat.cast_pos.mpr hl₀
    have hk_mem : 2 * (l₀ : ℤ) ∈ Finset.Icc ((l₀ : ℤ) + 1) (2 * (l₀ : ℤ)) :=
      Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [Finset.sum_eq_single (2 * (l₀ : ℤ))]
    · simp only [↓reduceIte]
    · intro b _ hb; simp only [hb, ↓reduceIte]
    · intro hnot; exact False.elim (hnot hk_mem)
  · rw [hzero_of_ne k hk]; symm; apply Finset.sum_eq_zero; intro b _
    split_ifs with hbk
    · subst hbk; exact hzero_of_ne b hk
    · rfl

/-- Proposition 3.4: for `G = ⟨σ⟩` and `l₀ > 0`, if there exists `d ∈ CDer_{σ^{l₀}}^-(R)` such
that `φ_d = adZeroModeShift ℛ σ l₀ d k : CDer_{σ^k}^-(R) → CDer_{σ^{k + l₀}}^-(R)` is bijective
for all `k ≠ l₀`, and every graded piece `CDer_{σ^k}^-(R)` has finite `K[X]`-rank, then the
bilateral Hilbert series `H(CDer_G^-(R), t)` is rational in `ℤ[t, t⁻¹]`. -/
theorem prop_3_4_rational_hilbert_series
    (σ : ConformalAut K ℛ) (l₀ : ℕ) (hl₀ : 0 < l₀)
    (hshift : ∃ d : cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ (l₀ : ℤ)),
      ∀ k : ℤ, k ≠ (l₀ : ℤ) → Function.Bijective (adZeroModeShift ℛ σ l₀ d k))
    (hfin : ∀ k : ℤ, Module.rank K[X]
      (cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ k)) < Cardinal.aleph0) :
    ∃ c : ℤ → ℕ,
      (∀ k : ℤ, (c k : Cardinal) =
        Module.rank K[X] (cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ k))) ∧
      IsRationalBilateralHilbertSeries (fun k : ℤ ↦ (c k : ℤ)) := by
  let c : ℤ → ℕ := fun k ↦
    (Module.rank K[X] (cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ k))).toNat
  have hc : ∀ k : ℤ, (c k : Cardinal) =
      Module.rank K[X] (cderSigmaMinusSubmodule ℛ (Subgroup.zpowers σ) (σ ^ k)) :=
    fun k ↦ Cardinal.cast_toNat_of_lt_aleph0 (hfin k)
  exact ⟨c, hc, l₀, prop34NumeratorPoly c l₀, hl₀,
    cderSigmaMinusSubmodule_hilbert_eq_coeff ℛ σ l₀ hl₀ hshift c hc⟩

end

end Papers.arxiv_2105_09292

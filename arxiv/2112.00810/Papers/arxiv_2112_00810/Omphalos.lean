module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Aten, Alex Iosevich, "A
   multi-linear geometric estimate", arXiv:2112.00810, https://arxiv.org/abs/2112.00810.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2112_00810.MainTheorem

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NormNum.Prime

/-!
# Omphalos Sets, Multiplicative-Coset Constructions, and Nontrivial Bounds

Formalizes Section 6 (`sec:nontrivial_examples`, `main.tex:486-570`) and the Section 7 remark
(`main.tex:578-583`) of Charlotte Aten and Alex Iosevich, *A multi-linear geometric estimate*
(`arXiv:2112.00810v1`): `IsOmphalos` (`main.tex:490-496`), `omphalos_bound` (`prop:omphalos_bound`,
`main.tex:500-507`, correcting $\varpi(E^2) \to \varpi(E^3)$), `cosetSet` / `cosetOmphalosSet` /
`isOmphalos_cosetOmphalosSet` (`ex:coset`, `main.tex:523-533`, correcting $\Gamma \to E$ and
requiring $H$ nonempty), `coset_omphalos_bound` (`cor:coset_omphalos`, `main.tex:537-544`),
the concrete example at $q = 160001, s = 20, r = 16$ (`main.tex:548-570`), and the remark
comparing `minCoveringCosetReps` and `minPolyCosetReps` (`main.tex:578-583`).
-/

namespace Papers.arxiv_2112_00810

open scoped TensorProduct

public section

/-! ### 1. Omphalos sets and projective index -/

/-- A finite subset $E \subset F^2$ is a $(q, k, \ell)$-omphalos when $E = \bigcup_{h \in H} E_h$
for a nonempty finite set $H$ of $k$ distinct $1$-dimensional subspaces of $F^2$ and subsets
$E_h \subset h \setminus \{0\}$ of cardinality $\ell$. -/
def IsOmphalos (F : Type*) [Field F] [DecidableEq F] (k l : ℕ)
    (E : Finset (Fin 2 → F)) : Prop :=
  ∃ (H : Finset (Submodule F (Fin 2 → F)))
    (E_h : Submodule F (Fin 2 → F) → Finset (Fin 2 → F)),
    H.Nonempty ∧ H.card = k ∧ (∀ h ∈ H, Module.finrank F h = 1) ∧
    (∀ h ∈ H, (E_h h).card = l ∧ ∀ x ∈ E_h h, x ∈ h ∧ x ≠ 0) ∧ E = H.biUnion E_h

lemma isOmphalos_iff {F : Type*} [Field F] [DecidableEq F] {k l : ℕ}
    {E : Finset (Fin 2 → F)} :
    IsOmphalos F k l E ↔ ∃ (H : Finset (Submodule F (Fin 2 → F)))
      (E_h : Submodule F (Fin 2 → F) → Finset (Fin 2 → F)),
      H.Nonempty ∧ H.card = k ∧ (∀ h ∈ H, Module.finrank F h = 1) ∧
      (∀ h ∈ H, (E_h h).card = l ∧ ∀ x ∈ E_h h, x ∈ h ∧ x ≠ 0) ∧ E = H.biUnion E_h := Iff.rfl

private lemma span_eq_of_finrank_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {h : Submodule F V} (hh : Module.finrank F h = 1) {v : V} (hv : v ∈ h) (hv0 : v ≠ 0) :
    F ∙ v = h := by
  have _ : FiniteDimensional F h := FiniteDimensional.of_finrank_pos (by omega)
  exact Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
    (by rw [finrank_span_singleton hv0, hh])

private lemma finrank_one_inf_eq_bot {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {h₁ h₂ : Submodule F V} (h1 : Module.finrank F h₁ = 1) (h2 : Module.finrank F h₂ = 1)
    (hne : h₁ ≠ h₂) : h₁ ⊓ h₂ = ⊥ := by
  rw [eq_bot_iff]; rintro x ⟨hx1, hx2⟩; rw [Submodule.mem_bot]; by_contra hx0
  exact hne ((span_eq_of_finrank_one h1 hx1 hx0).symm.trans (span_eq_of_finrank_one h2 hx2 hx0))

private lemma exists_mem_ne_zero_of_finrank_one {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {h : Submodule F V} (hh : Module.finrank F h = 1) :
    ∃ v : V, v ∈ h ∧ v ≠ 0 ∧ F ∙ v = h := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show h ≠ ⊥ from fun hbot ↦ by rw [hbot, finrank_bot] at hh; omega)
  exact ⟨v, hv, hv0, span_eq_of_finrank_one hh hv hv0⟩

/-- A $(q, k, \ell)$-omphalos has cardinality $k\ell$. -/
theorem IsOmphalos.card_eq {F : Type*} [Field F] [DecidableEq F] {k l : ℕ}
    {E : Finset (Fin 2 → F)} (hE : IsOmphalos F k l E) : E.card = k * l := by
  obtain ⟨H, E_h, _, hcard, hdim, hEh, rfl⟩ := isOmphalos_iff.mp hE
  rw [Finset.card_biUnion]
  · simp [Finset.sum_congr rfl fun h hh ↦ (hEh h hh).1, hcard]
  · intro h₁ hh₁ h₂ hh₂ hne; change Disjoint (E_h h₁) (E_h h₂); rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hm : x ∈ h₁ ⊓ h₂ := ⟨((hEh h₁ hh₁).2 x hx₁).1, ((hEh h₂ hh₂).2 x hx₂).1⟩
    rw [finrank_one_inf_eq_bot (hdim h₁ hh₁) (hdim h₂ hh₂) hne, Submodule.mem_bot] at hm
    exact ((hEh h₁ hh₁).2 x hx₁).2 hm

private lemma isOmphalos_bounds {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k l : ℕ} {E : Finset (Fin 2 → F)} (hE : IsOmphalos F k l E) :
    1 ≤ k ∧ k ≤ Fintype.card F + 1 ∧ l ≤ Fintype.card F - 1 := by
  classical
  obtain ⟨H, E_h, hHne, hcard, hdim, hEh, _⟩ := isOmphalos_iff.mp hE
  refine ⟨hcard ▸ hHne.card_pos, ?_, ?_⟩
  · let lines := insert (F ∙ ![0, (1 : F)]) (Finset.univ.image fun c : F ↦ F ∙ ![1, c])
    have hsub : H ⊆ lines := fun h hh ↦ by
      obtain ⟨v, _, hv0, rfl⟩ := exists_mem_ne_zero_of_finrank_one (hdim h hh)
      have h1 : Module.finrank F (F ∙ v) = 1 := finrank_span_singleton hv0
      by_cases hv00 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := fun h1' ↦ hv0 (by ext i; fin_cases i <;> assumption)
        have hm : (![0, (1 : F)] : Fin 2 → F) ∈ F ∙ v := Submodule.mem_span_singleton.mpr
          ⟨(v 1)⁻¹, by ext i; fin_cases i <;> simp [hv00, inv_mul_cancel₀ hv1]⟩
        rw [← span_eq_of_finrank_one h1 hm (fun h0 ↦ by simpa using congrFun h0 1)]
        exact Finset.mem_insert_self _ _
      · have hm : (![1, (v 0)⁻¹ * v 1] : Fin 2 → F) ∈ F ∙ v := Submodule.mem_span_singleton.mpr
          ⟨(v 0)⁻¹, by ext i; fin_cases i <;> simp [inv_mul_cancel₀ hv00]⟩
        rw [← span_eq_of_finrank_one h1 hm (fun h0 ↦ by simpa using congrFun h0 0)]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    exact hcard.symm.trans_le ((Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans_eq Finset.card_univ) 1)))
  · obtain ⟨h₀, hh₀⟩ := hHne
    obtain ⟨v, _, _, hv⟩ := exists_mem_ne_zero_of_finrank_one (hdim h₀ hh₀)
    have hsub : E_h h₀ ⊆ (Finset.univ.erase (0 : F)).image (fun a : F ↦ a • v) := fun x hx ↦ by
      obtain ⟨hm, hx0⟩ := (hEh h₀ hh₀).2 x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hv.symm ▸ hm)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr
        ⟨fun ha ↦ hx0 (by rw [ha, zero_smul]), Finset.mem_univ _⟩, rfl⟩
    exact (hEh h₀ hh₀).1.symm.trans_le ((Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans_eq
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ])))

/-- Any $(q, k, \ell)$-omphalos over a finite field with $q > 2$ has projective index
$(\ell - 1) / (q - 2)$. -/
theorem IsOmphalos.hasProjectiveIndex {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k l : ℕ} {E : Finset (Fin 2 → F)} (hE : IsOmphalos F k l E)
    (hq : 2 < Fintype.card F) :
    HasProjectiveIndex (F := F) E (((l : ℝ) - 1) / ((Fintype.card F : ℝ) - 2)) := by
  have hq2pos : (0 : ℝ) < (Fintype.card F : ℝ) - 2 :=
    sub_pos.mpr (by exact_mod_cast hq : (2 : ℝ) < Fintype.card F)
  rcases Nat.eq_zero_or_pos l with rfl | hlpos
  · rw [hasProjectiveIndex_iff, ge_iff_le]
    exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) hq2pos.le).trans
      (hasProjectiveIndex_iff.mp (hasProjectiveIndex_zero (F := F) (V := Fin 2 → F) E))
  · obtain ⟨H, E_h, _, hcard, hdim, hEh, hEeq⟩ := isOmphalos_iff.mp hE
    let T : Finset ((Fin 2 → F) × (Fin 2 → F)) := H.biUnion fun h ↦ (E_h h).offDiag
    have hdisj : (H : Set (Submodule F (Fin 2 → F))).PairwiseDisjoint
        (fun h ↦ (E_h h).offDiag) := fun h₁ hh₁ h₂ hh₂ hne ↦ by
      change Disjoint (E_h h₁).offDiag (E_h h₂).offDiag; rw [Finset.disjoint_left]
      intro p hp₁ hp₂; rw [Finset.mem_offDiag] at hp₁ hp₂; have hx₁ := (hEh h₁ hh₁).2 p.1 hp₁.1
      have hm : p.1 ∈ h₁ ⊓ h₂ := ⟨hx₁.1, ((hEh h₂ hh₂).2 p.1 hp₂.1).1⟩
      rw [finrank_one_inf_eq_bot (hdim h₁ hh₁) (hdim h₂ hh₂) hne, Submodule.mem_bot] at hm
      exact hx₁.2 hm
    have hTcard : T.card = E.card * (l - 1) := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun h hh ↦ by
        rw [Finset.offDiag_card, (hEh h hh).1], Finset.sum_const, smul_eq_mul, hcard, hE.card_eq,
        show l * l - l = l * (l - 1) by rw [Nat.mul_sub_left_distrib, mul_one], mul_assoc]
    let ratio : (Fin 2 → F) → (Fin 2 → F) → F :=
      fun w w' ↦ if h : ∃ a : F, a • w = w' then h.choose else 0
    have hrat : ∀ {h : Submodule F (Fin 2 → F)}, h ∈ H → ∀ {w w' : Fin 2 → F},
        w ∈ E_h h → w' ∈ E_h h → ratio w w' • w = w' := fun {h} hh {w w'} hw hw' ↦ by
      have hw1 := (hEh h hh).2 w hw
      have hex : ∃ a : F, a • w = w' := by
        rw [← Submodule.mem_span_singleton, span_eq_of_finrank_one (hdim h hh) hw1.1 hw1.2]
        exact ((hEh h hh).2 w' hw').1
      dsimp only [ratio]; split_ifs; exact hex.choose_spec
    let φ : ((Fin 2 → F) × (Fin 2 → F)) → (F × (Fin 2 → F)) := fun p ↦ (ratio p.1 p.2, p.1)
    have hmaps : Set.MapsTo φ (T : Set _)
        ((((Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ a ≠ 1) ×ˢ E).filter
          fun p ↦ p.1 • p.2 ∈ E : Finset _) : Set _) := fun p hp ↦ by
      simp only [Finset.mem_coe, T, Finset.mem_biUnion, Finset.mem_offDiag] at hp
      obtain ⟨h, hh, hw1, hw2, hne⟩ := hp; have hr := hrat hh hw1 hw2
      have ha0 : ratio p.1 p.2 ≠ 0 :=
        fun ha ↦ ((hEh h hh).2 p.2 hw2).2 (by rw [← hr, ha, zero_smul])
      have ha1 : ratio p.1 p.2 ≠ 1 := fun ha ↦ hne (by rw [← hr, ha, one_smul])
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, φ]
      exact ⟨⟨⟨ha0, ha1⟩, hEeq ▸ Finset.mem_biUnion.mpr ⟨h, hh, hw1⟩⟩,
        hr.symm ▸ hEeq ▸ Finset.mem_biUnion.mpr ⟨h, hh, hw2⟩⟩
    have hinj : Set.InjOn φ (T : Set _) := fun p hp q hq hpq ↦ by
      simp only [Finset.mem_coe, T, Finset.mem_biUnion, Finset.mem_offDiag] at hp hq
      obtain ⟨_, hp_hh, hp1, hp2, _⟩ := hp; obtain ⟨_, hq_hh, hq1, hq2, _⟩ := hq
      have hp_eq : p.1 = q.1 := congrArg Prod.snd hpq
      have hrat_eq : ratio p.1 p.2 = ratio q.1 q.2 := congrArg Prod.fst hpq
      exact Prod.ext hp_eq (by rw [← hrat hp_hh hp1 hp2, ← hrat hq_hh hq1 hq2, hrat_eq, hp_eq])
    have hEpos : (0 : ℝ) < E.card := by
      exact_mod_cast hE.card_eq ▸ Nat.mul_pos (isOmphalos_bounds hE).1 hlpos
    rw [hasProjectiveIndex_iff, ge_iff_le, le_div_iff₀ (mul_pos hq2pos hEpos),
      show ((l : ℝ) - 1) / ((Fintype.card F : ℝ) - 2) * (((Fintype.card F : ℝ) - 2) * E.card) =
        (E.card : ℝ) * ((l : ℝ) - 1) by field_simp [hq2pos.ne']]
    simpa [Nat.cast_sub hlpos] using (Nat.cast_le (α := ℝ)).mpr
      (show E.card * (l - 1) ≤ projectivePairCount (F := F) E by
        rw [← hTcard, projectivePairCount_def]; exact Finset.card_le_card_of_injOn φ hmaps hinj)

/-! ### 2. Ternary omphalos bound -/

/-- If $E \subset F^2$ is a $(q, k, \ell)$-omphalos, $\varpi$ is a non-degenerate ternary form on
$F^2$, and $k^3 \ell^3 > q^6 - (\ell - 1) q^5$, then $F^\times \subseteq \varpi(E^3)$. -/
theorem omphalos_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k l : ℕ} {E : Finset (Fin 2 → F)} (hE : IsOmphalos F k l E)
    {ϖ : Form F (Fin 2 → F) 3} (hϖ : IsNonDegenerate ϖ)
    (hineq : (k : ℤ) ^ 3 * (l : ℤ) ^ 3 >
      (Fintype.card F : ℤ) ^ 6 - ((l : ℤ) - 1) * (Fintype.card F : ℤ) ^ 5) :
    ∀ t : F, t ≠ 0 →
      ∃ x : Fin 3 → (Fin 2 → F), (∀ i, x i ∈ E) ∧ ϖ (PiTensorProduct.tprod F x) = t := by
  have ⟨_, hkle, hlq⟩ := isOmphalos_bounds hE
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hl1 : 1 ≤ l := by
    by_contra hl0; have hlz : l = 0 := by omega
    subst hlz; norm_num at hineq
    have hqpos : (0 : ℤ) < Fintype.card F := by exact_mod_cast (by omega : 0 < Fintype.card F)
    nlinarith [pow_pos hqpos 5]
  have hqgt2 : 2 < Fintype.card F := by
    by_contra hqle2; have hqeq2 : Fintype.card F = 2 := by omega
    rw [hqeq2] at hkle hlq hineq; have hl_eq : l = 1 := by omega
    subst hl_eq
    have hk3 : (k : ℤ) ^ 3 ≤ 27 := by exact_mod_cast (Nat.pow_le_pow_left hkle 3 : k ^ 3 ≤ 3 ^ 3)
    norm_num at hineq; omega
  let q : ℝ := Fintype.card F; let α : ℝ := ((l : ℝ) - 1) / (q - 2)
  have hr : Module.finrank F (⊤ : Submodule F (⨂[F]^2 (Fin 2 → F))) = 4 := by
    rw [finrank_top, TensorPower.finrank_eq 2, Module.finrank_fin_fun]; norm_num
  have hnd : IsABNonDegenerate ϖ ⊤ (⊤ : Submodule F (Fin 2 → F)) := by
    obtain ⟨idx, hidx⟩ := isNonDegenerate_iff.mp hϖ
    exact isABNonDegenerate_iff.mpr ⟨idx, isABNonDegenerateAt_iff.mpr fun y _ hy0 ↦
      let ⟨z, hz⟩ := isNonDegenerateAt_iff.mp hidx y hy0; ⟨z, Submodule.mem_top, hz⟩⟩
  have hqpos : 0 < q := by dsimp only [q]; exact_mod_cast (by omega : 0 < Fintype.card F)
  have hq2pos : 0 < q - 2 := sub_pos.mpr (by dsimp only [q]; exact_mod_cast hqgt2)
  have hc_eq : 1 - α * (1 - 2 / q) = (q - ((l : ℝ) - 1)) / q := by
    dsimp only [α]; field_simp [hqpos.ne', hq2pos.ne']
  have hc_pos : 0 < 1 - α * (1 - 2 / q) := by
    rw [hc_eq]; refine div_pos ?_ hqpos
    have := (Nat.cast_le (α := ℝ)).mpr hlq
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one] at this; linarith
  have hthr : q ^ (((4 : ℝ) + (3 : ℝ) - 1) / (3 : ℝ)) *
      (1 - α * (1 - 2 / q)) ^ (1 / (3 : ℝ)) < (E.card : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 3 (Nat.cast_nonneg _) ?_
    have hpow : (q ^ (((4 : ℝ) + (3 : ℝ) - 1) / (3 : ℝ)) *
        (1 - α * (1 - 2 / q)) ^ (1 / (3 : ℝ))) ^ 3 = q ^ 6 - ((l : ℝ) - 1) * q ^ 5 := by
      rw [mul_pow, show (((4 : ℝ) + (3 : ℝ) - 1) / (3 : ℝ)) = 2 by norm_num, Real.rpow_two,
        show ((1 - α * (1 - 2 / q)) ^ (1 / (3 : ℝ))) ^ (3 : ℕ) = 1 - α * (1 - 2 / q) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]; norm_num,
        hc_eq]; field_simp [hqpos.ne']
    rw [hpow, hE.card_eq, Nat.cast_mul, mul_pow]; dsimp only [q]; exact_mod_cast hineq
  exact thm_generalized_result (by omega : 2 ≤ 3) ϖ E (hE.hasProjectiveIndex hqgt2)
    (fun _ _ ↦ Submodule.mem_top) (fun _ _ ↦ Submodule.mem_top) hr hnd hthr

/-! ### 3. Multiplicative-coset omphaloi -/

/-- The subset $H\Gamma \subset F$ of products $h\gamma$ with $h \in H$ and $\gamma \in \Gamma$. -/
noncomputable def cosetSet {F : Type*} [Monoid F] [Fintype Fˣ] [DecidableEq F]
    (H : Finset Fˣ) (Γ : Subgroup Fˣ) : Finset F :=
  (H ×ˢ @Finset.filter Fˣ (· ∈ Γ) (Classical.decPred _) Finset.univ).image
    fun p ↦ ((p.1 * p.2 : Fˣ) : F)

lemma cosetSet_def {F : Type*} [Monoid F] [Fintype Fˣ] [DecidableEq F]
    (H : Finset Fˣ) (Γ : Subgroup Fˣ) : cosetSet H Γ =
    (H ×ˢ @Finset.filter Fˣ (· ∈ Γ) (Classical.decPred _) Finset.univ).image
      fun p ↦ ((p.1 * p.2 : Fˣ) : F) := by rfl

@[simp]
lemma mem_cosetSet_iff {F : Type*} [Monoid F] [Fintype Fˣ] [DecidableEq F]
    {H : Finset Fˣ} {Γ : Subgroup Fˣ} {x : F} :
    x ∈ cosetSet H Γ ↔ ∃ h ∈ H, ∃ g ∈ Γ, ((h * g : Fˣ) : F) = x := by
  rw [cosetSet_def, Finset.mem_image]; constructor
  · rintro ⟨⟨h, g⟩, hm, rfl⟩
    rw [Finset.mem_product, @Finset.mem_filter _ _ (Classical.decPred _)] at hm
    exact ⟨h, hm.1, g, hm.2.2, rfl⟩
  · rintro ⟨h, hh, g, hg, rfl⟩; exact ⟨(h, g), Finset.mem_product.mpr
      ⟨hh, (@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨Finset.mem_univ _, hg⟩⟩, rfl⟩

lemma zero_notMem_cosetSet {F : Type*} [MonoidWithZero F] [Nontrivial F] [Fintype Fˣ]
    [DecidableEq F] (H : Finset Fˣ) (Γ : Subgroup Fˣ) : (0 : F) ∉ cosetSet H Γ := by
  intro hm; obtain ⟨h, _, g, _, h0⟩ := mem_cosetSet_iff.mp hm; exact Units.ne_zero (h * g) h0

/-- The omphalos set $E = \{x(1, y) \in F^2 \mid x, y \in H\Gamma\}$. -/
noncomputable def cosetOmphalosSet {F : Type*} [CommSemiring F] [Fintype Fˣ] [DecidableEq F]
    (H : Finset Fˣ) (Γ : Subgroup Fˣ) : Finset (Fin 2 → F) :=
  (cosetSet H Γ ×ˢ cosetSet H Γ).image fun p ↦ p.1 • ![1, p.2]

lemma cosetOmphalosSet_def {F : Type*} [CommSemiring F] [Fintype Fˣ] [DecidableEq F]
    (H : Finset Fˣ) (Γ : Subgroup Fˣ) : cosetOmphalosSet H Γ =
    (cosetSet H Γ ×ˢ cosetSet H Γ).image fun p ↦ p.1 • ![1, p.2] := by rfl

@[simp]
lemma mem_cosetOmphalosSet_iff {F : Type*} [CommSemiring F] [Fintype Fˣ] [DecidableEq F]
    {H : Finset Fˣ} {Γ : Subgroup Fˣ} {v : Fin 2 → F} :
    v ∈ cosetOmphalosSet H Γ ↔ ∃ x ∈ cosetSet H Γ, ∃ y ∈ cosetSet H Γ, x • ![1, y] = v := by
  rw [cosetOmphalosSet_def, Finset.mem_image]; constructor
  · rintro ⟨⟨x, y⟩, hm, rfl⟩; rw [Finset.mem_product] at hm; exact ⟨x, hm.1, y, hm.2, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

/-- When $H$ consists of representatives of distinct $\Gamma$-cosets,
$|H\Gamma| = |H| \cdot |\Gamma|$. -/
theorem cosetSet_card {F : Type*} [Monoid F] [Fintype Fˣ] [DecidableEq F]
    {H : Finset Fˣ} {Γ : Subgroup Fˣ} [Fintype Γ]
    (hcoset : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ →
      (QuotientGroup.mk h₁ : Fˣ ⧸ Γ) ≠ QuotientGroup.mk h₂) :
    (cosetSet H Γ).card = H.card * Fintype.card Γ := by
  classical
  rw [cosetSet_def]
  have hinj : Set.InjOn (fun p : Fˣ × Fˣ ↦ ((p.1 * p.2 : Fˣ) : F))
      ((H ×ˢ @Finset.filter Fˣ (· ∈ Γ) (Classical.decPred _) Finset.univ : Finset _) : Set _) := by
    rintro ⟨h₁, g₁⟩ hp ⟨h₂, g₂⟩ hq heq
    simp only [Finset.mem_coe, Finset.mem_product, @Finset.mem_filter _ _ (Classical.decPred _),
      Finset.mem_univ, true_and] at hp hq
    have hu : h₁ * g₁ = h₂ * g₂ := Units.ext heq
    have hquot : (QuotientGroup.mk h₁ : Fˣ ⧸ Γ) = QuotientGroup.mk h₂ := by
      rw [QuotientGroup.eq, show h₁⁻¹ * h₂ = g₁ * g₂⁻¹ from by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hu, mul_inv_cancel_right]]
      exact Γ.mul_mem hp.2 (Γ.inv_mem hq.2)
    have hh : h₁ = h₂ := by_contra fun hne ↦ hcoset h₁ hp.1 h₂ hq.1 hne hquot
    subst hh; have hg : g₁ = g₂ := mul_left_cancel hu; subst hg; rfl
  rw [Finset.card_image_of_injOn hinj, Finset.card_product]
  congr 1; rw [← Fintype.card_coe]; exact Fintype.card_congr
    (Equiv.subtypeEquivRight fun g ↦ by simp [@Finset.mem_filter _ _ (Classical.decPred _)])

/-- For $H \subset F^\times$ nonempty of size $r$ in distinct cosets of $\Gamma \le F^\times$ of
order $(q - 1) / s$ ($s \mid q - 1$), $E = \{x(1, y) \mid x, y \in H\Gamma\}$ is a
$(q, k, k)$-omphalos with $k = r(q - 1) / s$. -/
theorem isOmphalos_cosetOmphalosSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {Γ : Subgroup Fˣ} [Fintype Γ] {H : Finset Fˣ} {r s : ℕ}
    (hHne : H.Nonempty) (hH_card : H.card = r)
    (hdiv : s ∣ Fintype.card F - 1) (hΓ : Fintype.card Γ = (Fintype.card F - 1) / s)
    (hcoset : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ →
      (QuotientGroup.mk h₁ : Fˣ ⧸ Γ) ≠ QuotientGroup.mk h₂) :
    IsOmphalos F (r * (Fintype.card F - 1) / s) (r * (Fintype.card F - 1) / s)
      (cosetOmphalosSet H Γ) := by
  classical
  let A := cosetSet H Γ
  have hA_card : A.card = r * (Fintype.card F - 1) / s := by
    rw [show A = cosetSet H Γ from rfl, cosetSet_card hcoset, hH_card, hΓ,
      ← Nat.mul_div_assoc r hdiv]
  have hAne : A.Nonempty := let ⟨h₀, hh₀⟩ := hHne
    ⟨(h₀ : F), mem_cosetSet_iff.mpr ⟨h₀, hh₀, 1, Γ.one_mem, by simp⟩⟩
  have hline_inj : ∀ y₁ y₂ : F, F ∙ (![1, y₁] : Fin 2 → F) = F ∙ ![1, y₂] → y₁ = y₂ := by
    intro y₁ y₂ heq; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (heq ▸ Submodule.mem_span_singleton_self (![1, y₁] : Fin 2 → F))
    have hc0 : c = 1 := by simpa using congrFun hc 0
    simpa [hc0] using (congrFun hc 1).symm
  let H_lines := A.image (fun y : F ↦ F ∙ ![1, y])
  let E_h : Submodule F (Fin 2 → F) → Finset (Fin 2 → F) := fun h ↦
    if hy : ∃ y ∈ A, F ∙ ![1, y] = h then A.image (fun x : F ↦ x • ![1, hy.choose]) else ∅
  have hEh_eq : ∀ {h : Submodule F (Fin 2 → F)} (hy : ∃ y ∈ A, F ∙ ![1, y] = h),
      E_h h = A.image (fun x : F ↦ x • ![1, hy.choose]) := fun hy ↦ by
    dsimp only [E_h]; split_ifs; rfl
  refine isOmphalos_iff.mpr ⟨H_lines, E_h, hAne.image _, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ hline_inj y₁ y₂ h), hA_card]
  · intro h hh; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hh
    exact finrank_span_singleton (fun h0 ↦ by simpa using congrFun h0 0)
  · intro h hh
    have hy : ∃ y ∈ A, F ∙ ![1, y] = h := by
      obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hh; exact ⟨y, hyA, rfl⟩
    rw [hEh_eq hy]; refine ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun x₁ x₂ heq ↦ by simpa using congrFun heq 0),
        hA_card]
    · intro v hv; obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hv
      have hm : x • ![1, hy.choose] ∈ F ∙ ![1, hy.choose] :=
        Submodule.smul_mem _ x (Submodule.mem_span_singleton_self _)
      rw [hy.choose_spec.2] at hm
      exact ⟨hm, fun h0 ↦ zero_notMem_cosetSet H Γ ((by simpa using congrFun h0 0 : x = 0) ▸ hxA)⟩
  · ext v; rw [mem_cosetOmphalosSet_iff, Finset.mem_biUnion]; constructor
    · rintro ⟨x, hxA, y, hyA, rfl⟩
      have hex : ∃ y' ∈ A, F ∙ ![1, y'] = F ∙ ![1, y] := ⟨y, hyA, rfl⟩
      refine ⟨F ∙ ![1, y], Finset.mem_image.mpr ⟨y, hyA, rfl⟩, ?_⟩
      rw [hEh_eq hex, Finset.mem_image]; exact ⟨x, hxA, by rw [hline_inj _ _ hex.choose_spec.2]⟩
    · rintro ⟨h, hh, hv⟩; obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hh
      have hex : ∃ y' ∈ A, F ∙ ![1, y'] = F ∙ ![1, y] := ⟨y, hyA, rfl⟩
      rw [hEh_eq hex, Finset.mem_image] at hv
      obtain ⟨x, hxA, rfl⟩ := hv; exact ⟨x, hxA, hex.choose, hex.choose_spec.1, rfl⟩

/-- Coset omphalos bound: if $(q - 1)^6 r^6 + (q - 1) s^5 q^5 r - s^6 (q^6 + q^5) > 0$ and
$\varpi$ is a non-degenerate ternary form on $F^2$, then $F^\times \subseteq \varpi(E^3)$ for
$E = \mathrm{cosetOmphalosSet}\ H\ \Gamma$. -/
theorem coset_omphalos_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {Γ : Subgroup Fˣ} [Fintype Γ] {H : Finset Fˣ} {r s : ℕ}
    (hdiv : s ∣ Fintype.card F - 1) (hΓ : Fintype.card Γ = (Fintype.card F - 1) / s)
    (hH_card : H.card = r)
    (hH_coset : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ →
      (QuotientGroup.mk h₁ : Fˣ ⧸ Γ) ≠ QuotientGroup.mk h₂)
    {ϖ : Form F (Fin 2 → F) 3} (hϖ : IsNonDegenerate ϖ)
    (hineq : ((Fintype.card F : ℤ) - 1) ^ 6 * (r : ℤ) ^ 6 +
      ((Fintype.card F : ℤ) - 1) * (s : ℤ) ^ 5 * (Fintype.card F : ℤ) ^ 5 * (r : ℤ) -
      (s : ℤ) ^ 6 * ((Fintype.card F : ℤ) ^ 6 + (Fintype.card F : ℤ) ^ 5) > 0) :
    ∀ t : F, t ≠ 0 →
      ∃ x : Fin 3 → (Fin 2 → F),
        (∀ i, x i ∈ cosetOmphalosSet H Γ) ∧ ϖ (PiTensorProduct.tprod F x) = t := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hs1 : 1 ≤ s := by
    by_contra hs0; have hsz : s = 0 := by omega
    subst hsz; rw [zero_dvd_iff] at hdiv; omega
  have hr1 : 1 ≤ r := by
    by_contra hr0; have hrz : r = 0 := by omega
    subst hrz; norm_num at hineq
    have hspos : (0 : ℤ) < s := by exact_mod_cast hs1
    have hqpos : (0 : ℤ) < Fintype.card F := by exact_mod_cast (by omega : 0 < Fintype.card F)
    nlinarith [mul_pos (pow_pos hspos 6) (add_pos (pow_pos hqpos 6) (pow_pos hqpos 5))]
  have hE := isOmphalos_cosetOmphalosSet (Finset.card_pos.mp (hH_card.symm ▸ hr1))
    hH_card hdiv hΓ hH_coset
  let k : ℕ := r * (Fintype.card F - 1) / s
  have hsk : (s : ℤ) * (k : ℤ) = (r : ℤ) * ((Fintype.card F : ℤ) - 1) := by
    have hnat : s * k = r * (Fintype.card F - 1) := by
      dsimp only [k]; rw [Nat.mul_div_assoc r hdiv, mul_left_comm, Nat.mul_div_cancel' hdiv,
        mul_comm]
    have hZ : ((s * k : ℕ) : ℤ) = ((r * (Fintype.card F - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card F),
      Nat.cast_one] at hZ
  have hmul_pos : 0 < (s : ℤ) ^ 6 * ((k : ℤ) ^ 3 * (k : ℤ) ^ 3 -
      ((Fintype.card F : ℤ) ^ 6 - ((k : ℤ) - 1) * (Fintype.card F : ℤ) ^ 5)) := by
    calc 0 < _ := hineq
      _ = ((s : ℤ) * k) ^ 6 + (s : ℤ) ^ 5 * (s * k) * (Fintype.card F : ℤ) ^ 5 -
          (s : ℤ) ^ 6 * ((Fintype.card F : ℤ) ^ 6 + (Fintype.card F : ℤ) ^ 5) := by
        rw [hsk]; ring
      _ = _ := by ring
  have hk_ineq : (k : ℤ) ^ 3 * (k : ℤ) ^ 3 >
      (Fintype.card F : ℤ) ^ 6 - ((k : ℤ) - 1) * (Fintype.card F : ℤ) ^ 5 := by
    linarith [pos_of_mul_pos_right hmul_pos (pow_pos (by exact_mod_cast hs1 : (0 : ℤ) < s) 6).le]
  exact omphalos_bound hE hϖ hk_ineq

/-! ### 4. Concrete example: $q = 160001$, $s = 20$, $r = 16$ -/

/-- $160001$ is prime. -/
theorem prime_160001 : Nat.Prime 160001 := by norm_num

/-- Positivity of the coset-omphalos polynomial at $q = 160001$, $s = 20$, $r = 16$. -/
theorem coset_example_160001_poly_pos :
    ((160001 : ℤ) - 1) ^ 6 * 16 ^ 6 +
      ((160001 : ℤ) - 1) * 20 ^ 5 * 160001 ^ 5 * 16 -
      20 ^ 6 * ((160001 : ℤ) ^ 6 + 160001 ^ 5) > 0 := by
  norm_num

/-- In $(\mathbb{Z}/160001\mathbb{Z})^\times$, the subgroup $\Gamma$ of nonzero $20$th powers has
order $8000$ and index $20$, so there exists a set $H$ of $16$ distinct coset representatives of
$\Gamma$. -/
theorem exists_cosetReps_160001 :
    let Γ : Subgroup (ZMod 160001)ˣ := MonoidHom.range (powMonoidHom 20)
    @Fintype.card Γ (Fintype.ofFinite Γ) = 8000 ∧
      ∃ H : Finset (ZMod 160001)ˣ, H.card = 16 ∧
        ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ →
          (QuotientGroup.mk h₁ : (ZMod 160001)ˣ ⧸ Γ) ≠ QuotientGroup.mk h₂ := by
  classical
  have : Fact (Nat.Prime 160001) := ⟨prime_160001⟩
  intro Γ
  have hcard_units : Nat.card (ZMod 160001)ˣ = 160000 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime prime_160001]
  have hker : Nat.card (powMonoidHom 20 : (ZMod 160001)ˣ →* (ZMod 160001)ˣ).ker = 20 := by
    rw [IsCyclic.card_powMonoidHom_ker (G := (ZMod 160001)ˣ) 20, hcard_units]; norm_num
  have hΓ_fin : @Fintype.card Γ (Fintype.ofFinite Γ) = 8000 := by
    have hm := Subgroup.card_ker_mul_card_range (powMonoidHom 20 : (ZMod 160001)ˣ →* _)
    rw [hker, hcard_units] at hm; change 20 * Nat.card Γ = 160000 at hm
    rw [← @Nat.card_eq_fintype_card _ (Fintype.ofFinite Γ)]; omega
  have hquot_card : Fintype.card ((ZMod 160001)ˣ ⧸ Γ) = 20 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card,
      IsCyclic.index_powMonoidHom_range (G := (ZMod 160001)ˣ) 20, hcard_units]; norm_num
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq
    (show 16 ≤ (Finset.univ : Finset ((ZMod 160001)ˣ ⧸ Γ)).card by
      rw [Finset.card_univ, hquot_card]; decide)
  refine ⟨hΓ_fin, S.image Quotient.out, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun q₁ q₂ h ↦ by
      simpa [QuotientGroup.out_eq'] using
        congrArg (QuotientGroup.mk : (ZMod 160001)ˣ → (ZMod 160001)ˣ ⧸ Γ) h), hScard]
  · intro h₁ hh₁ h₂ hh₂ hne heq; obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hh₁
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hh₂
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at heq; exact hne (congrArg Quotient.out heq)

/-- For any set $H$ of $16$ distinct coset representatives of the $20$th-power subgroup $\Gamma$ in
$(\mathbb{Z}/160001\mathbb{Z})^\times$, every nonzero $t \in \mathbb{Z}/160001\mathbb{Z}$ is both
of the form $h_1 h_3 h_5 u_1^{20} (1 + h_2 h_4 h_6 u_2^{20})$ with
$u_1, u_2 \in (\mathbb{Z}/160001\mathbb{Z})^\times$ and of the form
$a_1 a_3 a_5 + a_1 a_2 a_3 a_4 a_5 a_6 \in A^3 + A^6$ for $A = H\Gamma$. -/
theorem coset_example_160001
    (H : Finset (ZMod 160001)ˣ) (hH_card : H.card = 16)
    (hH_coset : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ →
      (QuotientGroup.mk h₁ : (ZMod 160001)ˣ ⧸
        MonoidHom.range (powMonoidHom 20 : (ZMod 160001)ˣ →* (ZMod 160001)ˣ)) ≠
        QuotientGroup.mk h₂) :
    let Γ : Subgroup (ZMod 160001)ˣ := MonoidHom.range (powMonoidHom 20)
    ∀ t : ZMod 160001, t ≠ 0 →
      (∃ h1 ∈ H, ∃ h2 ∈ H, ∃ h3 ∈ H, ∃ h4 ∈ H, ∃ h5 ∈ H, ∃ h6 ∈ H,
        ∃ u1 u2 : (ZMod 160001)ˣ,
          t = (h1 : ZMod 160001) * h3 * h5 * (u1 : ZMod 160001) ^ 20 *
            (1 + (h2 : ZMod 160001) * h4 * h6 * (u2 : ZMod 160001) ^ 20)) ∧
      (∃ a1 ∈ cosetSet H Γ, ∃ a2 ∈ cosetSet H Γ,
        ∃ a3 ∈ cosetSet H Γ, ∃ a4 ∈ cosetSet H Γ,
        ∃ a5 ∈ cosetSet H Γ, ∃ a6 ∈ cosetSet H Γ,
          t = a1 * a3 * a5 + a1 * a2 * a3 * a4 * a5 * a6) := by
  classical
  have : Fact (Nat.Prime 160001) := ⟨prime_160001⟩
  intro Γ t ht; let _ : Fintype Γ := Fintype.ofFinite Γ
  have hΓ : Fintype.card Γ = (Fintype.card (ZMod 160001) - 1) / 20 := by
    rw [ZMod.card 160001]; convert exists_cosetReps_160001.1
  have hdiv : 20 ∣ Fintype.card (ZMod 160001) - 1 := by rw [ZMod.card 160001]; norm_num
  have hineq : ((Fintype.card (ZMod 160001) : ℤ) - 1) ^ 6 * (16 : ℤ) ^ 6 +
      ((Fintype.card (ZMod 160001) : ℤ) - 1) * (20 : ℤ) ^ 5 *
        (Fintype.card (ZMod 160001) : ℤ) ^ 5 * (16 : ℤ) - (20 : ℤ) ^ 6 *
      ((Fintype.card (ZMod 160001) : ℤ) ^ 6 + (Fintype.card (ZMod 160001) : ℤ) ^ 5) > 0 := by
    rw [ZMod.card 160001]; exact coset_example_160001_poly_pos
  obtain ⟨x, hx, hval⟩ := coset_omphalos_bound hdiv hΓ hH_card hH_coset
    (ternaryDotForm_isNonDegenerate (ZMod 160001) 2) hineq t ht
  obtain ⟨a1, ha1, a2, ha2, hx0⟩ := mem_cosetOmphalosSet_iff.mp (hx 0)
  obtain ⟨a3, ha3, a4, ha4, hx1⟩ := mem_cosetOmphalosSet_iff.mp (hx 1)
  obtain ⟨a5, ha5, a6, ha6, hx2⟩ := mem_cosetOmphalosSet_iff.mp (hx 2)
  have hsum : t = a1 * a3 * a5 + a1 * a2 * a3 * a4 * a5 * a6 := by
    rw [← hval, ternaryDotForm_tprod, Fin.sum_univ_two, ← hx0, ← hx1, ← hx2]; simp; ring
  obtain ⟨h1, hh1, g1, hg1, rfl⟩ := mem_cosetSet_iff.mp ha1
  obtain ⟨h2, hh2, g2, hg2, rfl⟩ := mem_cosetSet_iff.mp ha2
  obtain ⟨h3, hh3, g3, hg3, rfl⟩ := mem_cosetSet_iff.mp ha3
  obtain ⟨h4, hh4, g4, hg4, rfl⟩ := mem_cosetSet_iff.mp ha4
  obtain ⟨h5, hh5, g5, hg5, rfl⟩ := mem_cosetSet_iff.mp ha5
  obtain ⟨h6, hh6, g6, hg6, rfl⟩ := mem_cosetSet_iff.mp ha6
  obtain ⟨u1, hu1⟩ := MonoidHom.mem_range.mp (Γ.mul_mem (Γ.mul_mem hg1 hg3) hg5)
  obtain ⟨u2, hu2⟩ := MonoidHom.mem_range.mp (Γ.mul_mem (Γ.mul_mem hg2 hg4) hg6)
  refine ⟨⟨h1, hh1, h2, hh2, h3, hh3, h4, hh4, h5, hh5, h6, hh6, u1, u2, ?_⟩,
    ⟨_, ha1, _, ha2, _, ha3, _, ha4, _, ha5, _, ha6, hsum⟩⟩
  have hv1 : (u1 : ZMod 160001) ^ 20 = ↑(g1 * g3 * g5) := by simpa using congrArg Units.val hu1
  have hv2 : (u2 : ZMod 160001) ^ 20 = ↑(g2 * g4 * g6) := by simpa using congrArg Units.val hu2
  rw [hsum, hv1, hv2]; push_cast; ring

/-! ### 5. Minimal polynomial threshold vs. minimal covering size -/

/-- The least $r \in \mathbb{N}$ satisfying
$(q - 1)^6 r^6 + (q - 1) s^5 q^5 r - s^6 (q^6 + q^5) > 0$. -/
noncomputable def minPolyCosetReps (q s : ℕ) : ℕ :=
  sInf { r : ℕ | ((q : ℤ) - 1) ^ 6 * (r : ℤ) ^ 6 +
    ((q : ℤ) - 1) * (s : ℤ) ^ 5 * (q : ℤ) ^ 5 * (r : ℤ) -
    (s : ℤ) ^ 6 * ((q : ℤ) ^ 6 + (q : ℤ) ^ 5) > 0 }

lemma minPolyCosetReps_def (q s : ℕ) :
    minPolyCosetReps q s = sInf { r : ℕ | ((q : ℤ) - 1) ^ 6 * (r : ℤ) ^ 6 +
      ((q : ℤ) - 1) * (s : ℤ) ^ 5 * (q : ℤ) ^ 5 * (r : ℤ) -
      (s : ℤ) ^ 6 * ((q : ℤ) ^ 6 + (q : ℤ) ^ 5) > 0 } := by rfl

/-- The least $r \in \mathbb{N}$ such that for every subgroup
$\Gamma \le (\mathbb{Z}/q\mathbb{Z})^\times$ of order $(q - 1) / s$, every $r$-element set $H$
of distinct $\Gamma$-coset representatives, and every non-degenerate ternary form $\varpi$ on
$\mathbb{F}_q^2$, $F^\times \subseteq \varpi(E^3)$ for
$E = \mathrm{cosetOmphalosSet}\ H\ \Gamma$. -/
noncomputable def minCoveringCosetReps (q s : ℕ) : ℕ :=
  sInf { r : ℕ | ∀ [Fact (Nat.Prime q)] (Γ : Subgroup (ZMod q)ˣ) [Fintype Γ],
    Fintype.card Γ = (q - 1) / s → ∀ H : Finset (ZMod q)ˣ, H.card = r →
      (∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ →
        (QuotientGroup.mk h₁ : (ZMod q)ˣ ⧸ Γ) ≠ QuotientGroup.mk h₂) →
      ∀ ϖ : Form (ZMod q) (Fin 2 → ZMod q) 3, IsNonDegenerate ϖ → ∀ t : ZMod q, t ≠ 0 →
        ∃ x : Fin 3 → (Fin 2 → ZMod q),
          (∀ i, x i ∈ cosetOmphalosSet H Γ) ∧ ϖ (PiTensorProduct.tprod (ZMod q) x) = t }

lemma minCoveringCosetReps_def (q s : ℕ) :
    minCoveringCosetReps q s = sInf { r : ℕ | ∀ [Fact (Nat.Prime q)]
      (Γ : Subgroup (ZMod q)ˣ) [Fintype Γ], Fintype.card Γ = (q - 1) / s →
      ∀ H : Finset (ZMod q)ˣ, H.card = r → (∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ →
        (QuotientGroup.mk h₁ : (ZMod q)ˣ ⧸ Γ) ≠ QuotientGroup.mk h₂) →
      ∀ ϖ : Form (ZMod q) (Fin 2 → ZMod q) 3, IsNonDegenerate ϖ → ∀ t : ZMod q, t ≠ 0 →
        ∃ x : Fin 3 → (Fin 2 → ZMod q),
          (∀ i, x i ∈ cosetOmphalosSet H Γ) ∧ ϖ (PiTensorProduct.tprod (ZMod q) x) = t } := by rfl

/-- For any prime $q$ and $s \mid q - 1$, `minCoveringCosetReps q s ≤ minPolyCosetReps q s`. -/
theorem minCoveringCosetReps_le_minPolyCosetReps {q s : ℕ} (hq : Nat.Prime q)
    (hdiv : s ∣ q - 1) : minCoveringCosetReps q s ≤ minPolyCosetReps q s := by
  classical
  have hq2 : 2 ≤ q := hq.two_le
  have hs1 : 1 ≤ s := by
    by_contra hs0; have hsz : s = 0 := by omega
    subst hsz; rw [zero_dvd_iff] at hdiv; omega
  have hne : { r : ℕ | ((q : ℤ) - 1) ^ 6 * (r : ℤ) ^ 6 + ((q : ℤ) - 1) * (s : ℤ) ^ 5 *
      (q : ℤ) ^ 5 * (r : ℤ) - (s : ℤ) ^ 6 * ((q : ℤ) ^ 6 + (q : ℤ) ^ 5) > 0 }.Nonempty := by
    refine ⟨2 * s * q, ?_⟩
    change ((q : ℤ) - 1) ^ 6 * ((2 * s * q : ℕ) : ℤ) ^ 6 + ((q : ℤ) - 1) * (s : ℤ) ^ 5 *
      (q : ℤ) ^ 5 * ((2 * s * q : ℕ) : ℤ) - (s : ℤ) ^ 6 * ((q : ℤ) ^ 6 + (q : ℤ) ^ 5) > 0
    have hqZ : (2 : ℤ) ≤ q := by exact_mod_cast hq2
    have hq1 : (0 : ℤ) ≤ (q : ℤ) - 1 := by linarith
    have hbase : (s : ℤ) * (q : ℤ) ^ 2 ≤ ((q : ℤ) - 1) * (2 * (s : ℤ) * (q : ℤ)) := by
      nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ s) (by linarith : (0 : ℤ) ≤ q)]
    have hpow1 : (s : ℤ) ^ 6 * (q : ℤ) ^ 12 ≤ ((q : ℤ) - 1) ^ 6 * ((2 * s * q : ℕ) : ℤ) ^ 6 :=
      calc (s : ℤ) ^ 6 * (q : ℤ) ^ 12 = ((s : ℤ) * (q : ℤ) ^ 2) ^ 6 := by ring
        _ ≤ _ := by simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hbase 6
    have hq6 : (64 : ℤ) ≤ (q : ℤ) ^ 6 :=
      (by norm_num : (64 : ℤ) = 2 ^ 6) ▸ pow_le_pow_left₀ (by norm_num) hqZ 6
    have hpow2 : (s : ℤ) ^ 6 * ((q : ℤ) ^ 6 + (q : ℤ) ^ 5) < (s : ℤ) ^ 6 * (q : ℤ) ^ 12 :=
      mul_lt_mul_of_pos_left (by
        have : (0 : ℤ) < (q : ℤ) ^ 5 := by positivity
        have : (q : ℤ) ^ 5 ≤ (q : ℤ) ^ 6 := by nlinarith
        nlinarith) (by exact_mod_cast pow_pos hs1 6)
    have hmid : 0 ≤ ((q : ℤ) - 1) * (s : ℤ) ^ 5 * (q : ℤ) ^ 5 * ((2 * s * q : ℕ) : ℤ) := by
      positivity
    linarith
  have hineq : ((q : ℤ) - 1) ^ 6 * (minPolyCosetReps q s : ℤ) ^ 6 +
      ((q : ℤ) - 1) * (s : ℤ) ^ 5 * (q : ℤ) ^ 5 * (minPolyCosetReps q s : ℤ) -
      (s : ℤ) ^ 6 * ((q : ℤ) ^ 6 + (q : ℤ) ^ 5) > 0 := by
    rw [minPolyCosetReps_def]; exact Nat.sInf_mem hne
  rw [minCoveringCosetReps_def]; refine Nat.sInf_le ?_
  intro hfact Γ _ hΓ H hH_card hH_coset ϖ hϖ t ht
  exact coset_omphalos_bound (s := s) (by rwa [ZMod.card q]) (by rwa [ZMod.card q])
    hH_card hH_coset hϖ (by rwa [ZMod.card q]) t ht

end

end Papers.arxiv_2112_00810

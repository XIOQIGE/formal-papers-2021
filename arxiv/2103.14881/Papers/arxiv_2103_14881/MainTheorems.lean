module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "On the packing/covering
   conjecture of infinite matroids", arXiv:2103.14881, https://arxiv.org/abs/2103.14881, DOI:
   https://doi.org/10.1007/s11856-023-2595-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14881.FinitaryReduction
public import Papers.arxiv_2103_14881.KeyLemma
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Main Packing/Covering and Matroid Intersection Theorems (`§1`, `§4`)

This module completes the formalization of Sections 1 and 4 of Attila Joó's paper *"On the
Packing/Covering Conjecture of Infinite Matroids"* (`arXiv:2103.14881`,
`main.tex` lines 198–252 and 598–745) under standard Lean axioms.

## Main declarations

- `exists_isNiceFeasible_mem_closure_of_hasStrongWaveCondition`: Joó's Key Lemma
  (`\label{l: key-lemma}`, lines 700–703).
- `exists_isBase_indep_of_finitary_hasStrongWaveCondition`: Claim `\label{c: M-indep N-base}`
  (lines 674–677), proved from the Key Lemma via the hyperfilter `Filter.hyperfilter ℕ` (lines
  705–745).
- `packingCovering_and_intersection_of_exists_isBase_indep`,
  `packingCovering_and_intersection_of_keyLemma`: reductions `\label{l: reduc2}` (lines 678–691)
  and Lemma (lines 705–707).
- `hasIntersectionProperty_of_finitary_isFinitaryCofinitarySum`,
  `hasPackingCoveringFamily_of_isFinitaryCofinitarySum`,
  `hasPackingCovering_of_isFinitaryCofinitarySum`,
  `hasIntersectionProperty_of_isFinitaryCofinitarySum`,
  `exists_common_indep_bipartition_of_isFinitaryCofinitarySum`: Theorems `\label{t: main result0}`
  (lines 198–202) and `\label{t: main result}` (lines 248–252).
- `exists_isFinitaryCofinitarySum_non_finitary_non_cofinitary`,
  `exists_witness_isBase_indep_of_finitary_hasStrongWaveCondition`: non-vacuity witnesses on `ℕ`.

## Source correspondence

In `main.tex`:
- `\label{t: main result0}` (L198–202): `hasPackingCoveringFamily_of_isFinitaryCofinitarySum`,
  `hasPackingCovering_of_isFinitaryCofinitarySum`.
- `\label{t: main result}` (L248–252): `hasIntersectionProperty_of_isFinitaryCofinitarySum`,
  `exists_common_indep_bipartition_of_isFinitaryCofinitarySum`.
- `\label{c: M-indep N-base}` (L674–677): `exists_isBase_indep_of_finitary_hasStrongWaveCondition`.
- `\label{l: reduc2}` (L678–691): `packingCovering_and_intersection_of_exists_isBase_indep`.
- `\label{l: key-lemma}` (L700–703): `exists_isNiceFeasible_mem_closure_of_hasStrongWaveCondition`.
- Unlabelled Lemma (L705–745): `exists_isBase_indep_of_keyLemma`,
  `packingCovering_and_intersection_of_keyLemma`.
-/

public section

namespace Papers.arxiv_2103_14881

open Set Function Matroid

universe u v

/-! ### 1. Key Lemma Wrapper and Contraction/Separator Helpers -/

section Helpers

variable {α : Type*} {M N : Matroid α} {E₀ I : Set α}

/-- **Key Lemma**: if `M` is finitary, `N ↾ E₀` is finitary across a
separator partition `E₀ ⊔ E₁ = M.E` with `E₀` countable, and `M.HasStrongWaveCondition N` holds,
then for every `e ∈ E₀` there exists a nice feasible set `I` with `e ∈ N.closure I`. -/
theorem exists_isNiceFeasible_mem_closure_of_hasStrongWaveCondition {e : α} {E₁ : Set α}
    [M.Finitary] [(N ↾ E₀).Finitary]
    (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E) (hsep : N.IsSeparator E₀)
    (hcnt : E₀.Countable) (hcond : M.HasStrongWaveCondition N) (he : e ∈ E₀) :
    ∃ I, M.IsNiceFeasible N I ∧ e ∈ N.closure I := by
  obtain ⟨I, hI, -, hcl⟩ :=
    exists_isNiceFeasible_duallySafe_mem_closure_of_hasStrongWaveCondition
      hdj hun hsep hcnt hcond he
  exact ⟨I, hI, hcl⟩

private lemma contract_finitary (K : Matroid α) [K.Finitary] (C : Set α) : (K ／ C).Finitary := by
  have hmin : (K ／ C) ≤m K := by simpa using K.contract_delete_isMinor C ∅
  exact hmin.finitary

private lemma isSeparator_contract_sdiff (hsep : N.IsSeparator E₀) (I : Set α) :
    (N ／ I).IsSeparator (E₀ \ I) := by
  rw [← dual_isSeparator_iff, dual_contract, delete_eq_restrict]
  have heq : E₀ ∩ (N.E \ I) = E₀ \ I := by
    ext x
    simp only [mem_inter_iff, mem_sdiff]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hsep.subset_ground h1, h2⟩⟩
  have hres := hsep.dual.restrict (show N.E \ I ⊆ N✶.E from by rw [dual_ground]; exact sdiff_subset)
  rw [dual_ground]
  rwa [heq] at hres

private lemma contract_restrict_sdiff_eq_restrict_contract (hsep : N.IsSeparator E₀)
    (hIN : N.Indep I) :
    (N ／ I) ↾ (E₀ \ I) = (N ↾ E₀) ／ (I ∩ E₀) := by
  have hE : ((N ／ I) ↾ (E₀ \ I)).E = ((N ↾ E₀) ／ (I ∩ E₀)).E := by
    rw [restrict_ground_eq, contract_ground, restrict_ground_eq]
    ext x; simp only [mem_sdiff, mem_inter_iff]; tauto
  refine ext_indep hE fun S hSE ↦ ?_
  rw [restrict_ground_eq] at hSE
  have hdj : Disjoint S (I ∩ E₀) := disjoint_of_subset_left hSE
    (disjoint_sdiff_left.mono_right inter_subset_left)
  have hdjI : Disjoint S I := disjoint_of_subset_left hSE disjoint_sdiff_left
  have hIE₀ : (N ↾ E₀).Indep (I ∩ E₀) :=
    restrict_indep_iff.mpr ⟨hIN.subset inter_subset_left, inter_subset_right⟩
  rw [restrict_indep_iff, and_iff_left hSE, hIN.contract_indep_iff, and_iff_right hdjI,
    hIE₀.contract_indep_iff, and_iff_right hdj, restrict_indep_iff]
  have hsub : S ∪ I ∩ E₀ ⊆ E₀ := union_subset (hSE.trans sdiff_subset) inter_subset_right
  rw [and_iff_left hsub]
  have h1 : (S ∪ I) ∩ E₀ = S ∪ I ∩ E₀ := by
    rw [union_inter_distrib_right, inter_eq_self_of_subset_left (hSE.trans sdiff_subset)]
  have h2 : (S ∪ I) \ E₀ = I \ E₀ := by
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨hx, hxE₀⟩ ↦ ⟨hx.resolve_left fun hxS ↦ hxE₀ (hSE hxS).1, hxE₀⟩,
      fun ⟨hxI, hxE₀⟩ ↦ ⟨Or.inr hxI, hxE₀⟩⟩
  rw [hsep.indep_iff, h1, h2]
  exact ⟨And.left, fun h ↦ ⟨h, hIN.subset sdiff_subset⟩⟩

private lemma contract_contractTo_sdiff_eq_restrict_contract {E₁ : Set α}
    (hsep₁ : N.IsSeparator E₁) (I : Set α) :
    (N ／ I).contractTo (E₁ \ I) = (N ↾ E₁) ／ (I ∩ E₁) := by
  have hE_eq : N.E \ (E₁ \ I) = (N.E \ E₁) ∪ (I ∩ E₁) := by
    ext x; simp only [mem_sdiff, mem_union, mem_inter_iff]
    exact ⟨fun ⟨hxN, h⟩ ↦ by by_cases hx₁ : x ∈ E₁ <;> tauto,
      fun h ↦ h.elim (fun ⟨hxN, hx₁⟩ ↦ ⟨hxN, fun h' ↦ hx₁ h'.1⟩)
        fun ⟨hxI, hx₁⟩ ↦ ⟨hsep₁.subset_ground hx₁, fun h' ↦ h'.2 hxI⟩⟩
  rw [contract_contractTo_of_disjoint disjoint_sdiff_left.symm, contractTo_def, hE_eq,
    ← contract_contract, ← hsep₁.compl.delete_eq_contract, delete_eq_restrict,
    sdiff_sdiff_cancel_left hsep₁.subset_ground]

end Helpers

/-! ### 2. Claim `\ref{c: M-indep N-base}` and Reductions (`§4.2–4.3`) -/

section MainProof

private lemma exists_isBase_indep_of_keyLemma_nonempty {α : Type*} {M N : Matroid α}
    {E₀ E₁ : Set α} [M.Finitary] [(N ↾ E₀).Finitary] [(N ↾ E₁).Cofinitary]
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = N.E) (hsep : N.IsSeparator E₀)
    (hcnt : M.E.Countable) (hcond : M.HasStrongWaveCondition N) (hne : E₀.Nonempty)
    (hkey : ∀ (M₀ N₀ : Matroid α) (E₀' E₁' : Set α) (e : α),
      M₀.Finitary → (N₀ ↾ E₀').Finitary → (N₀ ↾ E₁').Cofinitary →
      Disjoint E₀' E₁' → E₀' ∪ E₁' = M₀.E → N₀.IsSeparator E₀' →
      M₀.E.Countable → M₀.HasStrongWaveCondition N₀ → e ∈ E₀' →
      ∃ I, M₀.IsNiceFeasible N₀ I ∧ e ∈ N₀.closure I) :
    ∃ B, N.IsBase B ∧ M.Indep B := by
  classical
  have hE₀ : E₀ ⊆ N.E := hsep.subset_ground
  have hE₁ : E₁ ⊆ N.E := hun ▸ subset_union_right
  have hsep₁ : N.IsSeparator E₁ := isSeparator_right_of_disjoint_union hdj hun hsep
  have hcnt₀ : E₀.Countable := hcnt.mono (hE₀.trans_eq hE.symm)
  have : Countable ↥E₀ := hcnt₀.to_subtype
  have : Nonempty ↥E₀ := hne.to_subtype
  obtain ⟨enum, henum⟩ := exists_surjective_nat ↥E₀
  let e : ℕ → α := fun n ↦ (enum n).1
  have he_mem : ∀ n, e n ∈ E₀ := fun n ↦ (enum n).2
  have he_surj : ∀ x ∈ E₀, ∃ n, e n = x := fun x hx ↦ by
    obtain ⟨n, hn⟩ := henum ⟨x, hx⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  let State := {I : Set α // M.IsNiceFeasible N I}
  have hstep_ex : ∀ (n : ℕ) (s : State), ∃ s' : State, s.1 ⊆ s'.1 ∧ e n ∈ N.closure s'.1 := by
    intro n s
    by_cases hen : e n ∈ N.closure s.1
    · exact ⟨s, Subset.rfl, hen⟩
    · have hM_fin : (M ／ s.1).Finitary := contract_finitary M s.1
      have hN₀_eq : (N ／ s.1) ↾ (E₀ \ s.1) = (N ↾ E₀) ／ (s.1 ∩ E₀) :=
        contract_restrict_sdiff_eq_restrict_contract hsep s.2.indep_right
      have hN₀_fin : ((N ／ s.1) ↾ (E₀ \ s.1)).Finitary :=
        hN₀_eq ▸ contract_finitary (N ↾ E₀) (s.1 ∩ E₀)
      have hN₁_eq : (N ／ s.1) ↾ (E₁ \ s.1) = (N ↾ E₁) ／ (s.1 ∩ E₁) :=
        contract_restrict_sdiff_eq_restrict_contract hsep₁ s.2.indep_right
      have hN₁_cof : ((N ／ s.1) ↾ (E₁ \ s.1)).Cofinitary := by
        rw [hN₁_eq]
        infer_instance
      have hdj_s : Disjoint (E₀ \ s.1) (E₁ \ s.1) := hdj.mono sdiff_subset sdiff_subset
      have hun_s : (E₀ \ s.1) ∪ (E₁ \ s.1) = (M ／ s.1).E := by
        rw [contract_ground, hE, ← hun]
        ext x; simp only [mem_union, mem_sdiff]; tauto
      have hsep_s : (N ／ s.1).IsSeparator (E₀ \ s.1) := isSeparator_contract_sdiff hsep s.1
      have hcnt_s : (M ／ s.1).E.Countable := by
        rw [contract_ground]
        exact hcnt.mono sdiff_subset
      have he_not_s : e n ∉ s.1 := fun hes ↦
        hen (N.mem_closure_of_mem' hes (hE₀ (he_mem n)))
      obtain ⟨J, hJ_nf, he_cl⟩ := hkey (M ／ s.1) (N ／ s.1) (E₀ \ s.1) (E₁ \ s.1) (e n)
        hM_fin hN₀_fin hN₁_cof hdj_s hun_s hsep_s hcnt_s s.2.hasStrongWaveCondition_contract
        ⟨he_mem n, he_not_s⟩
      rw [contract_closure_eq, union_comm] at he_cl
      exact ⟨⟨s.1 ∪ J, isNiceFeasible_union_of_contract s.2.indep_left s.2.indep_right hJ_nf⟩,
        subset_union_left, he_cl.1⟩
  let seq : ℕ → State := Nat.rec ⟨∅, IsNiceFeasible.empty hcond⟩ fun n s ↦ (hstep_ex n s).choose
  let I : ℕ → Set α := fun n ↦ (seq n).1
  have hI : ∀ n, M.IsNiceFeasible N (I n) := fun n ↦ (seq n).2
  have hI_mono : Monotone I :=
    monotone_nat_of_le_succ fun n ↦ (hstep_ex n (seq n)).choose_spec.1
  have he_cl_succ : ∀ n, e n ∈ N.closure (I (n + 1)) :=
    fun n ↦ (hstep_ex n (seq n)).choose_spec.2
  have hE₀_cl_I : ∀ x ∈ E₀, ∃ n, x ∈ N.closure (I (n + 1)) := fun x hx ↦ by
    obtain ⟨n, rfl⟩ := he_surj x hx
    exact ⟨n, he_cl_succ n⟩
  have hI_plus_ex : ∀ n, ∃ B, M.Indep (I n ∪ B) ∧ E₁ ⊆ N.closure (I n ∪ B) := fun n ↦ by
    have hM_con : (M ／ I n).Finitary := contract_finitary M (I n)
    have hM_fin : ((M ／ I n) ↾ (E₁ \ I n)).Finitary :=
      ⟨fun S hS ↦ by
        rw [restrict_indep_iff]
        refine ⟨indep_of_forall_finite_subset_indep S fun F hFS hFfin ↦
          (restrict_indep_iff.mp (hS F hFS hFfin)).1, ?_⟩
        exact fun x hxS ↦ (restrict_indep_iff.mp (hS {x} (singleton_subset_iff.mpr hxS)
          (finite_singleton x))).2 (mem_singleton x)⟩
    have hcon_eq : (N ／ I n).contractTo (E₁ \ I n) = (N ↾ E₁) ／ (I n ∩ E₁) :=
      contract_contractTo_sdiff_eq_restrict_contract hsep₁ (I n)
    have hN_cof : ((N ／ I n).contractTo (E₁ \ I n)).Cofinitary := by
      rw [hcon_eq]
      infer_instance
    have hE₁_sub_M : E₁ \ I n ⊆ (M ／ I n).E := by
      rw [contract_ground, hE]
      exact sdiff_subset_sdiff_left hE₁
    have hcond_n : ((M ／ I n) ↾ (E₁ \ I n)).HasStrongWaveCondition
        ((N ／ I n).contractTo (E₁ \ I n)) :=
      hasStrongWaveCondition_restrict_contractTo (hI n).hasStrongWaveCondition_contract hE₁_sub_M
    obtain ⟨B, hBN, hBM⟩ :=
      exists_isBase_indep_of_finitary_cofinitary_hasStrongWaveCondition hcond_n
    have hBM_con : (M ／ I n).Indep B := hBM.of_restrict
    have hMI_plus : M.Indep (I n ∪ B) := by
      rw [union_comm]
      exact hBM_con.union_of_contract_indep (hI n).indep_left Subset.rfl
    have hN₁_ind : (N ↾ E₁).Indep (I n ∩ E₁) :=
      restrict_indep_iff.mpr ⟨(hI n).indep_right.subset inter_subset_left, inter_subset_right⟩
    have hBN_con : ((N ↾ E₁) ／ (I n ∩ E₁)).IsBase B := by rwa [← hcon_eq]
    have hBN₁ : (N ↾ E₁).IsBase (B ∪ (I n ∩ E₁)) :=
      (hN₁_ind.contract_isBase_iff.mp hBN_con).1
    have hE₁_cl : E₁ ⊆ N.closure (I n ∪ B) := by
      have hbas : N.IsBasis (B ∪ (I n ∩ E₁)) E₁ := (isBase_restrict_iff hE₁).mp hBN₁
      exact hbas.subset_closure.trans (N.closure_subset_closure (union_subset subset_union_right
        (inter_subset_left.trans subset_union_left)))
    exact ⟨B, hMI_plus, hE₁_cl⟩
  choose B hMI_plus hE₁_cl using hI_plus_ex
  let I_plus : ℕ → Set α := fun n ↦ I n ∪ B n
  let 𝒰 : Filter ℕ := Filter.hyperfilter ℕ
  let S : Set α := {a ∈ M.E | ∀ᶠ n in 𝒰, a ∈ I_plus n}
  have hSM : M.Indep S := by
    refine indep_of_forall_finite_subset_indep S fun F hFS hFfin ↦ ?_
    have hF_ev : ∀ᶠ n in 𝒰, ∀ a ∈ F, a ∈ I_plus n :=
      (Filter.eventually_all_finite hFfin).mpr fun a ha ↦ (hFS ha).2
    obtain ⟨n, hn⟩ := hF_ev.exists
    exact (hMI_plus n).subset hn
  have hI_sub_S : ∀ m, I m ⊆ S := fun m a ha ↦ by
    refine ⟨(hI m).subset_ground_left ha, ?_⟩
    exact Nat.hyperfilter_le_atTop
      (Filter.eventually_atTop.mpr ⟨m, fun n hmn ↦ Or.inl (hI_mono hmn ha)⟩)
  have hE₀_S : E₀ ⊆ N.closure S := fun x hx ↦ by
    obtain ⟨n, hn⟩ := hE₀_cl_I x hx
    exact N.closure_subset_closure (hI_sub_S (n + 1)) hn
  have hE₁_S : E₁ ⊆ N.closure S := fun x hx₁ ↦ by
    by_contra hxnot
    obtain ⟨K, hK, hxK, hKS⟩ := (notMem_closure_iff_exists_isCocircuit (hE₁ hx₁)).mp hxnot
    have hKE₁ : K ⊆ E₁ := isCircuit_subset_of_mem_separator hsep₁.dual hK hxK hx₁
    have hfin_dual : (N✶ ↾ E₁).Finitary := by
      rw [← hsep₁.restrict_dual_eq]
      infer_instance
    have hKfin : K.Finite := ((restrict_isCircuit_iff (by simpa using hE₁)).mpr ⟨hK, hKE₁⟩).finite
    have hK_ev : ∀ᶠ n in 𝒰, ∀ y ∈ K, y ∉ I_plus n := by
      refine (Filter.eventually_all_finite hKfin).mpr fun y hyK ↦ ?_
      rw [Ultrafilter.eventually_not]
      intro hy_ev
      have hyM : y ∈ M.E := hE ▸ hE₁ (hKE₁ hyK)
      exact hKS.notMem_of_mem_left hyK ⟨hyM, hy_ev⟩
    obtain ⟨n, hn⟩ := hK_ev.exists
    have hdj_K : Disjoint K (I_plus n) := disjoint_left.mpr hn
    obtain ⟨y, hyK, hyIn⟩ :=
      (mem_closure_iff_forall_isCocircuit (hE₁ hx₁)).mp (hE₁_cl n hx₁) hK hxK
    exact hdj_K.notMem_of_mem_left hyK hyIn
  have hS_sp : N.Spanning S := by
    rw [spanning_iff_closure_eq (hSM.subset_ground.trans_eq hE)]
    exact Subset.antisymm (N.closure_subset_ground S)
      (hun ▸ union_subset hE₀_S hE₁_S)
  obtain ⟨B₀, hB₀, hB₀S⟩ := hS_sp.exists_isBase_subset
  exact ⟨B₀, hB₀, hSM.subset hB₀S⟩

/-- Reduction of Claim `\ref{c: M-indep N-base}` to the Key Lemma (`main.tex` L705–745). -/
theorem exists_isBase_indep_of_keyLemma {α : Type*} {M N : Matroid α} [M.Finitary]
    (hN : IsFinitaryCofinitarySum N) (hcnt : M.E.Countable) (hcond : M.HasStrongWaveCondition N)
    (hkey : ∀ (M₀ N₀ : Matroid α) (E₀ E₁ : Set α) (e : α),
      M₀.Finitary → (N₀ ↾ E₀).Finitary → (N₀ ↾ E₁).Cofinitary →
      Disjoint E₀ E₁ → E₀ ∪ E₁ = M₀.E → N₀.IsSeparator E₀ →
      M₀.E.Countable → M₀.HasStrongWaveCondition N₀ → e ∈ E₀ →
      ∃ I, M₀.IsNiceFeasible N₀ I ∧ e ∈ N₀.closure I) :
    ∃ B, N.IsBase B ∧ M.Indep B := by
  have hE : M.E = N.E := hcond.ground_eq
  obtain ⟨E₀, hE₀_N, hsep, hfin₀, hcofin₁⟩ := (isFinitaryCofinitarySum_def N).mp hN
  set E₁ : Set α := N.E \ E₀
  have hdj : Disjoint E₀ E₁ := disjoint_sdiff_right
  have hun : E₀ ∪ E₁ = N.E := union_sdiff_cancel hE₀_N
  by_cases hne : E₀.Nonempty
  · exact exists_isBase_indep_of_keyLemma_nonempty hE hdj hun hsep hcnt hcond hne hkey
  · have hE₀_emp : E₀ = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hE₁_eq : E₁ = N.E := by simp [E₁, hE₀_emp]
    have hN_cof : N.Cofinitary := by
      have hc := hcofin₁
      change (N ↾ E₁).Cofinitary at hc
      rwa [hE₁_eq, restrict_ground_eq_self] at hc
    exact exists_isBase_indep_of_finitary_cofinitary_hasStrongWaveCondition hcond

/-- **Claim `\ref{c: M-indep N-base}`** (`main.tex` L674–677): if `M` is finitary, `N` lies in
$\mathfrak{F} \oplus \mathfrak{F}^*$, `M.E` is countable, and `M.HasStrongWaveCondition N` holds,
then `N` admits an `M`-independent base. -/
theorem exists_isBase_indep_of_finitary_hasStrongWaveCondition {α : Type*} {M N : Matroid α}
    [M.Finitary] (hN : IsFinitaryCofinitarySum N) (hcnt : M.E.Countable)
    (hcond : M.HasStrongWaveCondition N) :
    ∃ B, N.IsBase B ∧ M.Indep B :=
  exists_isBase_indep_of_keyLemma hN hcnt hcond
    fun _ _ _ _ _ _ _ _ hdj hun hsep hcnt' hcond' he ↦
      exists_isNiceFeasible_mem_closure_of_hasStrongWaveCondition hdj hun hsep
        (hcnt'.mono (hun ▸ subset_union_left)) hcond' he

/-- **Lemma `\ref{l: reduc2}`** (`main.tex` L678–691): Claim `\ref{c: M-indep N-base}` implies both
`\ref{t: main result0}` and `\ref{t: main result}`. -/
theorem packingCovering_and_intersection_of_exists_isBase_indep
    (hclaim : ∀ {β : Type u} {M₀ N₀ : Matroid β},
      M₀.Finitary → IsFinitaryCofinitarySum N₀ → M₀.E.Countable →
      M₀.HasStrongWaveCondition N₀ → ∃ B, N₀.IsBase B ∧ M₀.Indep B) :
    (∀ {α : Type u} {ι : Type v} (M : ι → Matroid α) (E : Set α),
      (∀ i, (M i).E = E) → E.Countable → (∀ i, IsFinitaryCofinitarySum (M i)) →
      HasPackingCoveringFamily M E) ∧
    (∀ {α : Type u} (M N : Matroid α),
      IsFinitaryCofinitarySum M → IsFinitaryCofinitarySum N →
      M.E = N.E → M.E.Countable → M.HasIntersectionProperty N) := by
  refine packingCovering_and_intersection_of_finitary_intersection
    fun {β} {M₀} {N₀} hM₀ hN₀ hE hcnt ↦ ?_
  refine Matroid.HasIntersectionProperty.of_exists_isBase_indep_contract_maxWave_delete hE ?_
  exact hclaim (contract_finitary M₀ (M₀.maxWave N₀)) (hN₀.delete (M₀.maxWave N₀))
    (hcnt.mono sdiff_subset) (hasStrongWaveCondition_contract_maxWave_delete hE)

/-- **Unlabelled Reduction Lemma** (`main.tex` L705–745): Lemma `\ref{l: key-lemma}` implies both
`\ref{t: main result0}` and `\ref{t: main result}`. -/
theorem packingCovering_and_intersection_of_keyLemma
    (hkey : ∀ {β : Type u} (M₀ N₀ : Matroid β) (E₀ E₁ : Set β) (e : β),
      M₀.Finitary → (N₀ ↾ E₀).Finitary → (N₀ ↾ E₁).Cofinitary →
      Disjoint E₀ E₁ → E₀ ∪ E₁ = M₀.E → N₀.IsSeparator E₀ →
      M₀.E.Countable → M₀.HasStrongWaveCondition N₀ → e ∈ E₀ →
      ∃ I, M₀.IsNiceFeasible N₀ I ∧ e ∈ N₀.closure I) :
    (∀ {α : Type u} {ι : Type v} (M : ι → Matroid α) (E : Set α),
      (∀ i, (M i).E = E) → E.Countable → (∀ i, IsFinitaryCofinitarySum (M i)) →
      HasPackingCoveringFamily M E) ∧
    (∀ {α : Type u} (M N : Matroid α),
      IsFinitaryCofinitarySum M → IsFinitaryCofinitarySum N →
      M.E = N.E → M.E.Countable → M.HasIntersectionProperty N) :=
  packingCovering_and_intersection_of_exists_isBase_indep
    fun {_} {_} {_} hM₀ hN₀ hcnt hcond ↦
      @exists_isBase_indep_of_keyLemma _ _ _ hM₀ hN₀ hcnt hcond hkey

/-- Finitary-left countable intersection property for `IsFinitaryCofinitarySum`. -/
theorem hasIntersectionProperty_of_finitary_isFinitaryCofinitarySum {α : Type u}
    {M N : Matroid α} [M.Finitary] (hN : IsFinitaryCofinitarySum N)
    (hE : M.E = N.E) (hcnt : M.E.Countable) :
    M.HasIntersectionProperty N := by
  refine Matroid.HasIntersectionProperty.of_exists_isBase_indep_contract_maxWave_delete hE ?_
  have hM_fin : (M ／ M.maxWave N).Finitary := contract_finitary M (M.maxWave N)
  exact exists_isBase_indep_of_finitary_hasStrongWaveCondition (hN.delete (M.maxWave N))
    (hcnt.mono sdiff_subset) (hasStrongWaveCondition_contract_maxWave_delete hE)

/-- **Theorem `\ref{t: main result0}`** (`main.tex` L198–202): every family `(M i : i ∈ ι)` of
$\mathfrak{F} \oplus \mathfrak{F}^*$ matroids on a common countable ground set `E` admits a
packing/covering partition `E = E_p ⊔ E_c`. -/
theorem hasPackingCoveringFamily_of_isFinitaryCofinitarySum {α : Type u} {ι : Type v}
    {M : ι → Matroid α} {E : Set α} (hE : ∀ i, (M i).E = E) (hEc : E.Countable)
    (hM : ∀ i, IsFinitaryCofinitarySum (M i)) :
    HasPackingCoveringFamily M E :=
  hasPackingCoveringFamily_of_finitary_intersection hE hEc hM
    fun {_} {_} {_} _ hN₀ hE₀ hcnt₀ ↦
      hasIntersectionProperty_of_finitary_isFinitaryCofinitarySum hN₀ hE₀ hcnt₀

/-- **Theorem `\ref{t: main result0}` (nonempty index canonical carrier)**: for `[Nonempty ι]`,
every family of $\mathfrak{F} \oplus \mathfrak{F}^*$ matroids on a countable common ground set `E`
satisfies `Matroid.HasPackingCovering M E`. -/
theorem hasPackingCovering_of_isFinitaryCofinitarySum {α : Type u} {ι : Type v} [Nonempty ι]
    {M : ι → Matroid α} {E : Set α} (hE : ∀ i, (M i).E = E) (hEc : E.Countable)
    (hM : ∀ i, IsFinitaryCofinitarySum (M i)) :
    Matroid.HasPackingCovering M E :=
  (hasPackingCoveringFamily_iff_hasPackingCovering M E).mp
    (hasPackingCoveringFamily_of_isFinitaryCofinitarySum hE hEc hM)

/-- **Theorem `\ref{t: main result}`** (`main.tex` L248–252): any two matroids `M` and `N` in
$\mathfrak{F} \oplus \mathfrak{F}^*$ on the same countable ground set satisfy
`M.HasIntersectionProperty N`. -/
theorem hasIntersectionProperty_of_isFinitaryCofinitarySum {α : Type u} {M N : Matroid α}
    (hM : IsFinitaryCofinitarySum M) (hN : IsFinitaryCofinitarySum N)
    (hE : M.E = N.E) (hEc : M.E.Countable) :
    M.HasIntersectionProperty N :=
  hasIntersectionProperty_of_finitary_intersection hM hN hE hEc
    fun {_} {_} {_} _ hN₀ hE₀ hcnt₀ ↦
      hasIntersectionProperty_of_finitary_isFinitaryCofinitarySum hN₀ hE₀ hcnt₀

/-- **Theorem `\ref{t: main result}` (explicit bipartition form)**: any two matroids `M` and `N` in
$\mathfrak{F} \oplus \mathfrak{F}^*$ on the same countable ground set admit a common independent set
`I` and partition `M.E = E_M ⊔ E_N` such that `I ∩ E_M` spans `E_M` in `M` and `I ∩ E_N` spans
`E_N` in `N`. -/
theorem exists_common_indep_bipartition_of_isFinitaryCofinitarySum {α : Type u} {M N : Matroid α}
    (hM : IsFinitaryCofinitarySum M) (hN : IsFinitaryCofinitarySum N)
    (hE : M.E = N.E) (hEc : M.E.Countable) :
    ∃ (I E_M E_N : Set α), M.Indep I ∧ N.Indep I ∧ Disjoint E_M E_N ∧ E_M ∪ E_N = M.E ∧
      E_M ⊆ M.closure (I ∩ E_M) ∧ E_N ⊆ N.closure (I ∩ E_N) := by
  obtain ⟨_, I, E_M, hEM, hIM, hIN, hbM, hbN⟩ :=
    Matroid.hasIntersectionProperty_iff_restrict_isBase.mp
      (hasIntersectionProperty_of_isFinitaryCofinitarySum hM hN hE hEc)
  have hclM : E_M ⊆ M.closure (I ∩ E_M) :=
    ((isBase_restrict_iff hEM).mp hbM).subset_closure
  have hclN : N.E \ E_M ⊆ N.closure (I ∩ (N.E \ E_M)) := by
    have hsp := ((isBase_restrict_iff sdiff_subset).mp hbN).subset_closure
    have hinter : I \ E_M = I ∩ (N.E \ E_M) := by
      ext x; simp only [mem_sdiff, mem_inter_iff]
      exact ⟨fun ⟨hxI, hxEM⟩ ↦ ⟨hxI, hIN.subset_ground hxI, hxEM⟩,
        fun ⟨hxI, _, hxEM⟩ ↦ ⟨hxI, hxEM⟩⟩
    rwa [hinter] at hsp
  exact ⟨I, E_M, N.E \ E_M, hIM, hIN, disjoint_sdiff_right,
    by rw [hE, union_sdiff_cancel (hE ▸ hEM)], hclM, hclN⟩

end MainProof

/-! ### 3. Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma unifOn_finitary_local (E : Set ℕ) (k : ℕ) : (unifOn E k).Finitary := by
  have : (unifOn E k).RankFinite := inferInstance
  infer_instance

private lemma unifOn_dual_cofinitary_local (E : Set ℕ) (k : ℕ) :
    ((unifOn E k)✶).Cofinitary := by
  have : (unifOn E k).Finitary := unifOn_finitary_local E k
  infer_instance

private lemma not_finitary_unifOn_dual_of_infinite_local {E : Set ℕ} (hE : E.Infinite) :
    ¬ ((unifOn E 1)✶).Finitary := by
  intro hfin
  have hall : ∀ J ⊆ E, J.Finite → ((unifOn E 1)✶).Indep J := by
    intro J hJE hJfin
    rw [← coindep_def, coindep_iff_compl_spanning]
    obtain ⟨z, hzE, hzJ⟩ := (hE.sdiff hJfin).nonempty
    have hz_ind : (unifOn E 1).Indep {z} := by
      rw [unifOn_indep_iff, singleton_subset_iff]
      exact ⟨hzE, by simp⟩
    rw [spanning_iff_closure_eq sdiff_subset]
    refine Subset.antisymm (closure_subset_ground _ _) fun y hyE ↦ ?_
    rw [unifOn_ground] at hyE ⊢
    by_cases hyz : y = z
    · exact mem_closure_of_mem' _ (hyz ▸ ⟨hzE, hzJ⟩) hyE
    · have hyz_dep : (unifOn E 1).Dep (insert y {z}) := by
        rw [dep_iff, unifOn_indep_iff, not_and, unifOn_ground]
        exact ⟨fun _ hle ↦ by rw [encard_pair hyz] at hle; exact absurd hle (by decide),
          insert_subset hyE (singleton_subset_iff.mpr hzE)⟩
      have hy_cl : y ∈ (unifOn E 1).closure {z} :=
        (hz_ind.mem_closure_iff_of_notMem hyz).mpr hyz_dep
      exact closure_subset_closure _
        (singleton_subset_iff.mpr (show z ∈ E \ J from ⟨hzE, hzJ⟩)) hy_cl
  have hEind : ((unifOn E 1)✶).Indep E :=
    indep_of_forall_finite_subset_indep E fun J hJE hJfin ↦ hall J hJE hJfin
  rw [← coindep_def, coindep_iff_compl_spanning, unifOn_ground, Set.sdiff_self] at hEind
  obtain ⟨z, hzE⟩ := hE.nonempty
  have hz_cl : z ∈ (unifOn E 1).closure ∅ := hEind.closure_eq ▸ hzE
  have hz_ind : (unifOn E 1).Indep {z} := by
    rw [unifOn_indep_iff, singleton_subset_iff]
    exact ⟨hzE, by simp⟩
  exact (((unifOn E 1).empty_indep.mem_closure_iff_of_notMem (notMem_empty z)).mp hz_cl).not_indep
    (by simpa using hz_ind)

/-- Concrete infinite countable matroid on `ℕ` in $\mathfrak{F} \oplus \mathfrak{F}^*$ that is
neither finitary nor cofinitary: `unifOn {2 * n | n : ℕ} 1 ⊕ (unifOn {2 * n + 1 | n : ℕ} 1)✶`. -/
theorem exists_isFinitaryCofinitarySum_non_finitary_non_cofinitary :
    ∃ M : Matroid ℕ, M.E = Set.univ ∧ M.E.Countable ∧
      IsFinitaryCofinitarySum M ∧ ¬ M.Finitary ∧ ¬ M.Cofinitary := by
  let evens : Set ℕ := {k : ℕ | ∃ n, k = 2 * n}
  let odds : Set ℕ := {k : ℕ | ∃ n, k = 2 * n + 1}
  have hdj : Disjoint evens odds := disjoint_left.mpr fun k ⟨n, hn⟩ ⟨m, hm⟩ ↦ by omega
  have hun : evens ∪ odds = Set.univ := by
    ext k
    simp only [evens, odds, mem_union, mem_univ, mem_ofPred_eq, iff_true]
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact Or.inl ⟨n, by omega⟩
    · exact Or.inr ⟨n, rfl⟩
  have hev_inf : evens.Infinite := Set.infinite_of_injective_forall_mem
    (fun n m h ↦ by omega) fun n ↦ ⟨n, rfl⟩
  have hod_inf : odds.Infinite := Set.infinite_of_injective_forall_mem
    (fun n m h ↦ by omega) fun n ↦ ⟨n, rfl⟩
  let M₀ : Matroid ℕ := unifOn evens 1
  let M₁ : Matroid ℕ := (unifOn odds 1)✶
  have hdjM : Disjoint M₀.E M₁.E := by simpa [M₀, M₁] using hdj
  let M : Matroid ℕ := M₀.disjointSum M₁ hdjM
  have hME : M.E = Set.univ := by
    rw [show M.E = M₀.E ∪ M₁.E from disjointSum_ground_eq]
    simpa [M₀, M₁] using hun
  have hfin₀ : M₀.Finitary := unifOn_finitary_local evens 1
  have hcof₁ : M₁.Cofinitary := unifOn_dual_cofinitary_local odds 1
  have hsum : IsFinitaryCofinitarySum M :=
    (isFinitaryCofinitarySum_iff_exists_disjointSum M).mpr ⟨M₀, M₁, hdjM, rfl, hfin₀, hcof₁⟩
  have hnot_fin : ¬ M.Finitary := by
    intro hM
    have hminor : M₁ ≤m M := by
      have hdel : M ＼ M₀.E = M₁ := by
        rw [delete_eq_restrict, disjointSum_ground_eq,
          union_sdiff_cancel_left hdjM.inter_eq.subset, disjointSum_restrict_right]
      simpa [hdel] using M.contract_delete_isMinor ∅ M₀.E
    have : M₁.Finitary := hminor.finitary
    exact not_finitary_unifOn_dual_of_infinite_local hod_inf this
  have hnot_cof : ¬ M.Cofinitary := by
    intro hM
    have hdual : M✶ = M₀✶.disjointSum M₁✶ (by simpa using hdjM) := disjointSum_dual M₀ M₁ hdjM
    have hminor : M₀✶ ≤m M✶ := by
      have hdel : M✶ ＼ M₁✶.E = M₀✶ := by
        rw [hdual, delete_eq_restrict, disjointSum_ground_eq,
          union_sdiff_cancel_right (by simpa using hdjM.inter_eq.subset),
          disjointSum_restrict_left]
      have hmin : (M✶ ＼ M₁✶.E) ≤m M✶ := by simpa using M✶.contract_delete_isMinor ∅ M₁✶.E
      rwa [hdel] at hmin
    have : M₀✶.Finitary := hminor.finitary
    exact not_finitary_unifOn_dual_of_infinite_local hev_inf this
  exact ⟨M, hME, hME ▸ countable_univ, hsum, hnot_fin, hnot_cof⟩

/-- Joint non-vacuity witness for Claim `\ref{c: M-indep N-base}` and the main theorems: on
`Set.univ : Set ℕ`, there exist a finitary matroid `M` and a mixed matroid
`N ∈ 𝔉 ⊕ 𝔉*` (`¬ N.Finitary ∧ ¬ N.Cofinitary`) with `M.E = N.E`, `(M.maxWave N).Nonempty`,
`M.HasStrongWaveCondition N`, `∃ B, N.IsBase B ∧ M.Indep B`, and `M.HasIntersectionProperty N`. -/
theorem exists_witness_isBase_indep_of_finitary_hasStrongWaveCondition :
    ∃ M N : Matroid ℕ, M.E = Set.univ ∧ N.E = Set.univ ∧ M.Finitary ∧
      IsFinitaryCofinitarySum N ∧ ¬ N.Finitary ∧ ¬ N.Cofinitary ∧
      (M.maxWave N).Nonempty ∧ M.HasStrongWaveCondition N ∧
      (∃ B, N.IsBase B ∧ M.Indep B) ∧ M.HasIntersectionProperty N := by
  let evens : Set ℕ := {k : ℕ | ∃ n, k = 2 * n}
  let odds : Set ℕ := {k : ℕ | ∃ n, k = 2 * n + 1}
  have hdj : Disjoint evens odds := disjoint_left.mpr fun k ⟨n, hn⟩ ⟨m, hm⟩ ↦ by omega
  have hun : evens ∪ odds = Set.univ := by
    ext k
    simp only [evens, odds, mem_union, mem_univ, mem_ofPred_eq, iff_true]
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact Or.inl ⟨n, by omega⟩
    · exact Or.inr ⟨n, rfl⟩
  have hev_inf : evens.Infinite := Set.infinite_of_injective_forall_mem
    (fun n m h ↦ by omega) fun n ↦ ⟨n, rfl⟩
  have hod_inf : odds.Infinite := Set.infinite_of_injective_forall_mem
    (fun n m h ↦ by omega) fun n ↦ ⟨n, rfl⟩
  let N₀ : Matroid ℕ := unifOn evens 1
  let N₁ : Matroid ℕ := (unifOn odds 1)✶
  have hdjN : Disjoint N₀.E N₁.E := by simpa [N₀, N₁] using hdj
  let N : Matroid ℕ := N₀.disjointSum N₁ hdjN
  have hNE : N.E = Set.univ := by
    rw [show N.E = N₀.E ∪ N₁.E from disjointSum_ground_eq]
    simpa [N₀, N₁] using hun
  have hNsum : IsFinitaryCofinitarySum N :=
    (isFinitaryCofinitarySum_iff_exists_disjointSum N).mpr
      ⟨N₀, N₁, hdjN, rfl, unifOn_finitary_local evens 1, unifOn_dual_cofinitary_local odds 1⟩
  have hNnot_fin : ¬ N.Finitary := by
    intro hN
    have hminor : N₁ ≤m N := by
      have hdel : N ＼ N₀.E = N₁ := by
        rw [delete_eq_restrict, disjointSum_ground_eq,
          union_sdiff_cancel_left hdjN.inter_eq.subset, disjointSum_restrict_right]
      simpa [hdel] using N.contract_delete_isMinor ∅ N₀.E
    exact not_finitary_unifOn_dual_of_infinite_local hod_inf hminor.finitary
  have hNnot_cof : ¬ N.Cofinitary := by
    intro hN
    have hdual : N✶ = N₀✶.disjointSum N₁✶ (by simpa using hdjN) := disjointSum_dual N₀ N₁ hdjN
    have hminor : N₀✶ ≤m N✶ := by
      have hdel : N✶ ＼ N₁✶.E = N₀✶ := by
        rw [hdual, delete_eq_restrict, disjointSum_ground_eq,
          union_sdiff_cancel_right (by simpa using hdjN.inter_eq.subset),
          disjointSum_restrict_left]
      have hmin : (N✶ ＼ N₁✶.E) ≤m N✶ := by simpa using N✶.contract_delete_isMinor ∅ N₁✶.E
      rwa [hdel] at hmin
    exact not_finitary_unifOn_dual_of_infinite_local hev_inf hminor.finitary
  let L : Matroid ℕ := loopyOn ({0} : Set ℕ)
  let F : Matroid ℕ := freeOn ({0}ᶜ : Set ℕ)
  have hdjM : Disjoint L.E F.E := by simp [L, F]
  let M : Matroid ℕ := L.disjointSum F hdjM
  have hME : M.E = Set.univ := by
    rw [show M.E = L.E ∪ F.E from disjointSum_ground_eq]
    simp [L, F]
  have hMfin : M.Finitary := ⟨fun I hIfin ↦ by
    rw [show M = L.disjointSum F hdjM from rfl, disjointSum_indep_iff]
    have hIE : I ⊆ L.E ∪ F.E := fun x hxI ↦ by
      have hxM : x ∈ M.E :=
        (hIfin {x} (singleton_subset_iff.mpr hxI) (finite_singleton x)).subset_ground
          (mem_singleton x)
      rwa [show M.E = L.E ∪ F.E from disjointSum_ground_eq] at hxM
    refine ⟨?_, ?_, hIE⟩
    · exact indep_of_forall_finite_subset_indep _ fun J hJI hJfin ↦
        ((disjointSum_indep_iff.mp (hIfin J (hJI.trans inter_subset_left) hJfin)).1).subset
          (subset_inter Subset.rfl (hJI.trans inter_subset_right))
    · exact indep_of_forall_finite_subset_indep _ fun J hJI hJfin ↦
        ((disjointSum_indep_iff.mp (hIfin J (hJI.trans inter_subset_left) hJfin)).2.1).subset
          (subset_inter Subset.rfl (hJI.trans inter_subset_right))⟩
  have h0_loopM : M.IsLoop 0 := by
    rw [← singleton_dep, dep_iff, hME, singleton_subset_iff, and_iff_left (mem_univ _)]
    intro h0
    have h0L := (disjointSum_indep_iff.mp h0).1
    have h0mem : (0 : ℕ) ∈ ({0} : Set ℕ) ∩ L.E := ⟨rfl, rfl⟩
    simp [L] at h0L
  have hx_mem_B : ∀ {W B : Set ℕ} {y : ℕ},
      M.IsBasis B W → y ∈ W → y ≠ 0 → y ∈ B := by
    intro W B y hbas hyW hy0
    have hy_ind : M.Indep (insert y B) := by
      rw [show M = L.disjointSum F hdjM from rfl, disjointSum_indep_iff]
      have hB1 := (disjointSum_indep_iff.mp hbas.indep).1
      have h1 : insert y B ∩ L.E = B ∩ L.E := by
        ext z
        simp only [L, loopyOn_ground, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨hz, hz0⟩ ↦ ⟨hz.resolve_left (fun h ↦ hy0 (h ▸ hz0)), hz0⟩,
          fun ⟨hz, hz0⟩ ↦ ⟨Or.inr hz, hz0⟩⟩
      have hyM : y ∈ L.E ∪ F.E := by
        rw [← show M.E = L.E ∪ F.E from disjointSum_ground_eq, hME]
        exact mem_univ _
      have hBM : B ⊆ L.E ∪ F.E := by
        rw [← show M.E = L.E ∪ F.E from disjointSum_ground_eq]
        exact hbas.indep.subset_ground
      exact ⟨h1 ▸ hB1, freeOn_indep inter_subset_right, insert_subset hyM hBM⟩
    by_contra hynot
    have heq := hbas.eq_of_subset_indep hy_ind (subset_insert y B) (insert_subset hyW hbas.subset)
    exact hynot (heq ▸ mem_insert y B)
  have hsep_ev : N.IsSeparator evens := by
    simpa [N, N₀] using disjointSum_isSeparator_left N₀ N₁ hdjN
  have hsep_od : N.IsSeparator odds := by
    simpa [N, N₁] using disjointSum_isSeparator_right N₀ N₁ hdjN
  have hnot_con_ev : ∀ {W : Set ℕ} {x : ℕ},
      W ⊆ {0} ∪ (Set.univ : Set ℕ) → x ∈ evens → (evens \ W).Nonempty →
        ¬ (N.contractTo W).Indep {x} := by
    intro W x _ hx_ev ⟨z, hz_ev, hzW⟩ hcon
    rw [contractTo_def] at hcon
    obtain ⟨C, hC⟩ := N.exists_isBasis (N.E \ W) sdiff_subset
    have hxc : N.Indep (insert x C) := by
      rw [← singleton_union]
      exact (hC.isBasis'.contract_indep_iff.mp hcon).1
    have hC_ev_ne : (C ∩ evens).Nonempty := by
      by_contra hce
      rw [not_nonempty_iff_eq_empty] at hce
      have hzN : z ∈ N.E \ W := ⟨hNE ▸ mem_univ _, hzW⟩
      have hz_cl : z ∈ N.closure C := hC.subset_closure hzN
      have hz_not_C : z ∉ C := fun hmem ↦ by
        have : z ∈ C ∩ evens := ⟨hmem, hz_ev⟩
        rw [hce] at this
        exact this
      have hz_ind : N.Indep (insert z C) := by
        rw [hsep_ev.indep_iff]
        have h1 : insert z C ∩ evens = {z} := by
          ext u
          simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun ⟨hu, huev⟩ ↦ hu.elim id (fun huC ↦ by
            exfalso; have : u ∈ C ∩ evens := ⟨huC, huev⟩; rw [hce] at this; exact this),
            fun h ↦ ⟨Or.inl h, h ▸ hz_ev⟩⟩
        have h2 : insert z C \ evens = C := by
          ext u
          simp only [mem_sdiff, mem_insert_iff]
          exact ⟨fun ⟨hu, huev⟩ ↦ hu.elim (fun h ↦ False.elim (huev (h ▸ hz_ev))) id,
            fun huC ↦ ⟨Or.inr huC, fun huev ↦ by
              have : u ∈ C ∩ evens := ⟨huC, huev⟩
              rw [hce] at this
              exact this⟩⟩
        rw [h1, h2]
        refine ⟨?_, hC.indep⟩
        have hN0z : N₀.Indep {z} := by
          rw [show N₀ = unifOn evens 1 from rfl, unifOn_indep_iff, singleton_subset_iff]
          exact ⟨hz_ev, by simp⟩
        rw [show N = N₀.disjointSum N₁ hdjN from rfl, disjointSum_indep_iff]
        have hinter : ({z} : Set ℕ) ∩ N₀.E = {z} :=
          inter_eq_self_of_subset_left (singleton_subset_iff.mpr hz_ev)
        have hinter1 : ({z} : Set ℕ) ∩ N₁.E = ∅ := by
          ext u
          simp only [N₁, dual_ground, unifOn_ground, mem_inter_iff, mem_singleton_iff,
            mem_empty_iff_false, iff_false, not_and]
          rintro rfl hu_od
          exact hdj.notMem_of_mem_left hz_ev hu_od
        have hz_mem : z ∈ N₀.E ∪ N₁.E := by
          rw [← show N.E = N₀.E ∪ N₁.E from disjointSum_ground_eq, hNE]
          exact mem_univ _
        refine ⟨?_, ?_, singleton_subset_iff.mpr hz_mem⟩
        · rwa [hinter]
        · rw [hinter1]; exact N₁.empty_indep
      exact ((hC.indep.mem_closure_iff_of_notMem hz_not_C).mp hz_cl).not_indep hz_ind
    obtain ⟨w, hwC, hw_ev⟩ := hC_ev_ne
    have hxW_or : x ≠ w := by
      intro hxw
      subst hxw
      have hxC_ind := (hC.isBasis'.contract_indep_iff.mp hcon).2
      exact hxC_ind.notMem_of_mem_left (hC.subset hwC) rfl
    have hxw_sub : ({x, w} : Set ℕ) ⊆ insert x C := by
      intro u hu
      rcases hu with hu | hu
      · rw [hu]; exact mem_insert x C
      · rw [hu]; exact mem_insert_of_mem x hwC
    have hxw_N : N.Indep {x, w} := hxc.subset hxw_sub
    have hxw_N0 : N₀.Indep {x, w} := by
      have h1 := (disjointSum_indep_iff.mp hxw_N).1
      have heq : ({x, w} : Set ℕ) ∩ N₀.E = {x, w} :=
        inter_eq_self_of_subset_left (insert_subset hx_ev (singleton_subset_iff.mpr hw_ev))
      rwa [heq] at h1
    have hcard : ({x, w} : Set ℕ).encard ≤ 1 := (unifOn_indep_iff.mp hxw_N0).2
    rw [encard_pair hxW_or] at hcard
    exact absurd hcard (by decide)
  have hwave_sub : ∀ W, M.IsWave N W → W ⊆ {0} := by
    intro W hW x hxW
    by_contra hx0
    have hx_ne : x ≠ 0 := fun h ↦ hx0 (mem_singleton_iff.mpr h)
    obtain ⟨B, hBM, hBN⟩ := hW.exists_isBase_indep
    have hbas : M.IsBasis B W := (isBase_restrict_iff hW.subset_ground_left).mp hBM
    have hxB : x ∈ B := hx_mem_B hbas hxW hx_ne
    have hBN_ind : N.Indep B := hBN.of_contractTo
    rcases hun ▸ mem_univ x with hx_ev | hx_od
    · have hev_ne : (evens \ W).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have hev0_inf : (evens \ {0}).Infinite := hev_inf.sdiff (finite_singleton 0)
        have hB_ev_fin : (B ∩ evens).Finite := by
          have hB_ev : N₀.Indep (B ∩ N₀.E) := (disjointSum_indep_iff.mp hBN_ind).1
          exact finite_of_encard_le_coe (unifOn_indep_iff.mp hB_ev).2
        obtain ⟨y, ⟨hy_ev, hy0⟩, hyB⟩ := (hev0_inf.sdiff hB_ev_fin).nonempty
        exact hyB ⟨hx_mem_B hbas (hemp hy_ev) hy0, hy_ev⟩
      exact hnot_con_ev (fun _ _ ↦ Or.inr (mem_univ _)) hx_ev hev_ne
        (hBN.subset (singleton_subset_iff.mpr hxB))
    · obtain ⟨hBW, hsp⟩ := (contractTo_indep_iff_dual_restrict_spanning' hW.subset_ground_right).mp
        hBN
      let K : Matroid ℕ := N✶ ↾ W
      have hKE : K.E = W := restrict_ground_eq
      obtain ⟨D, hD⟩ := K.exists_isBasis (W \ B) (sdiff_subset.trans hKE.symm.subset)
      have hDK_sp : K.Spanning D := by
        rw [spanning_iff_closure_eq hD.indep.subset_ground]
        exact Subset.antisymm (closure_subset_ground _ _)
          (hsp.closure_eq ▸ closure_subset_closure_of_subset_closure (hKE ▸ hD.subset_closure))
      have hDK_base : K.IsBase D := hD.indep.isBase_of_spanning hDK_sp
      have hx_clD : x ∈ K.closure D := by
        rw [hDK_base.closure_eq, hKE]
        exact hxW
      have hx_not_D : x ∉ D := fun hxD ↦ (hD.subset hxD).2 hxB
      have hD_od_emp : D ∩ (odds ∩ W) = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hyD hy_od hyW
        have hy_not_ev : y ∉ evens := fun hy_ev ↦ hdj.notMem_of_mem_left hy_ev hy_od
        have hy_ne0 : y ≠ 0 := fun h ↦ hy_not_ev ⟨0, h⟩
        exact (hD.subset hyD).2 (hx_mem_B hbas hyW hy_ne0)
      have hsep_K : K.IsSeparator (odds ∩ W) :=
        hsep_od.dual.restrict (by rw [dual_ground]; exact hW.subset_ground_right)
      have hx_K_ind : K.Indep {x} := by
        rw [restrict_indep_iff, singleton_subset_iff, and_iff_left hxW]
        have hdual : N✶ = N₀✶.disjointSum N₁✶ (by simpa using hdjN) := disjointSum_dual N₀ N₁ hdjN
        rw [hdual, disjointSum_indep_iff]
        have hxN1 : N₁✶.Indep {x} := by
          rw [show N₁✶ = unifOn odds 1 from dual_dual _, unifOn_indep_iff, singleton_subset_iff]
          exact ⟨hx_od, by simp⟩
        have hinter : ({x} : Set ℕ) ∩ N₀✶.E = ∅ := by
          ext y
          simp only [N₀, dual_ground, unifOn_ground, mem_inter_iff, mem_singleton_iff,
            mem_empty_iff_false, iff_false, not_and]
          rintro rfl hy_ev
          exact hdj.notMem_of_mem_left hy_ev hx_od
        have hinter1 : ({x} : Set ℕ) ∩ N₁✶.E = {x} := by
          ext y
          simp only [N₁, dual_ground, unifOn_ground, mem_inter_iff, mem_singleton_iff,
            and_iff_left_iff_imp]
          rintro rfl
          exact hx_od
        have hx_mem : x ∈ N₀✶.E ∪ N₁✶.E := by
          rw [← show N✶.E = N₀✶.E ∪ N₁✶.E from disjointSum_ground_eq, dual_ground, hNE]
          exact mem_univ _
        refine ⟨?_, ?_, singleton_subset_iff.mpr hx_mem⟩
        · rw [hinter]; exact N₀✶.empty_indep
        · rwa [hinter1]
      have hxD_ind : K.Indep (insert x D) := by
        rw [hsep_K.indep_iff]
        have h1 : insert x D ∩ (odds ∩ W) = {x} := by
          ext y
          simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun ⟨hy, hy_od, hyW⟩ ↦ hy.elim id (fun hyD ↦ by
            exfalso
            have : y ∈ D ∩ (odds ∩ W) := ⟨hyD, hy_od, hyW⟩
            rw [hD_od_emp] at this
            exact this),
            fun h ↦ ⟨Or.inl h, h ▸ hx_od, h ▸ hxW⟩⟩
        have h2 : insert x D \ (odds ∩ W) = D := by
          ext y
          simp only [mem_sdiff, mem_insert_iff, mem_inter_iff]
          exact ⟨fun ⟨hy, hnot⟩ ↦ hy.elim (fun h ↦ False.elim (hnot ⟨h ▸ hx_od, h ▸ hxW⟩)) id,
            fun hyD ↦ ⟨Or.inr hyD, fun h ↦ by
              have : y ∈ D ∩ (odds ∩ W) := ⟨hyD, h⟩
              rw [hD_od_emp] at this
              exact this⟩⟩
        rw [h1, h2]
        exact ⟨hx_K_ind, hD.indep⟩
      exact ((hD.indep.mem_closure_iff_of_notMem hx_not_D).mp hx_clD).not_indep hxD_ind
  have h0_wave : M.IsWave N {0} := by
    rw [isWave_iff_of_ground_eq (hME.trans hNE.symm), hME, singleton_subset_iff]
    refine ⟨mem_univ _, ∅, (isBase_restrict_iff (hME ▸ singleton_subset_iff.mpr (mem_univ _))).mpr
      ?_, (N.contractTo {0}).empty_indep⟩
    refine isBasis_iff_indep_subset_closure.mpr ⟨M.empty_indep, empty_subset _, ?_⟩
    exact singleton_subset_iff.mpr (h0_loopM.mem_closure ∅)
  have hmax_eq : M.maxWave N = {0} :=
    Subset.antisymm (hwave_sub _ (M.maxWave_isWave N)) h0_wave.subset_maxWave
  have hmax_ne : (M.maxWave N).Nonempty := ⟨0, hmax_eq ▸ mem_singleton 0⟩
  have hcond : M.HasStrongWaveCondition N := by
    rw [hasStrongWaveCondition_def, hasWaveCondition_iff_maxWave, hmax_eq]
    refine ⟨⟨hME.trans hNE.symm, ∅, ?_, (M ↾ {0}).empty_indep⟩, fun e he ↦ by
      rw [mem_singleton_iff.mp he]; exact h0_loopM⟩
    obtain ⟨B, hB⟩ := (N.contractTo {0}).exists_isBase
    have hB_sub : B ⊆ {0} := by
      have hground : (N.contractTo {0}).E = {0} :=
        contractTo_ground_of_subset (hNE ▸ singleton_subset_iff.mpr (mem_univ _))
      exact hground ▸ hB.subset_ground
    rcases subset_singleton_iff_eq.mp hB_sub with rfl | rfl
    · exact hB
    · exfalso
      have h2_ev : (2 : ℕ) ∈ evens := ⟨1, rfl⟩
      have h2_not : (2 : ℕ) ∉ ({0} : Set ℕ) := by decide
      exact hnot_con_ev (fun _ _ ↦ Or.inr (mem_univ _)) ⟨0, rfl⟩ ⟨2, h2_ev, h2_not⟩ hB.indep
  obtain ⟨B, hBN, hBM⟩ := exists_isBase_indep_of_finitary_hasStrongWaveCondition
    hNsum (hME ▸ countable_univ) hcond
  have hIP : M.HasIntersectionProperty N :=
    hasIntersectionProperty_of_finitary_isFinitaryCofinitarySum hNsum (hME.trans hNE.symm)
      (hME ▸ countable_univ)
  exact ⟨M, N, hME, hNE, hMfin, hNsum, hNnot_fin, hNnot_cof, hmax_ne, hcond, ⟨B, hBN, hBM⟩, hIP⟩

end NonVacuityWitnesses

end Papers.arxiv_2103_14881

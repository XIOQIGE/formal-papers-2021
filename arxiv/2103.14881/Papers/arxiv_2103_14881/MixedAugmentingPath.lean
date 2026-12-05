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

public import Papers.arxiv_2103_14881.Prelims

/-!
# Mixed Augmenting Paths (`§5`)

This module formalizes Section 5 (*Mixed augmenting paths*, lines 746–951) of Attila Joó's paper
*"On the Packing/Covering Conjecture of Infinite Matroids"* (`arXiv:2103.14881`), proving all
results under standard Lean axioms on top of `Papers.arxiv_2103_14881.Prelims`.

## Source correspondence

In `main.tex` (Section 5, lines 746–951):
- `\label{l: enoughAddB}` (L758–773):
  `isNiceFeasible_duallySafe_union_of_mem_commonBases_maxWave`.
- `\label{prop: IE_1 common base}` (L774–783): `isBase_dual_restrict_properClosure_inter`.
- `\label{p: augpath}` (L807–866): `IsMixedAugmentingChain.duallySafe_and_indep_and_closures`,
  `IsMixedAugmentingPath.duallySafe_and_indep`.
- `\label{l: aug extend}` (L867–899):
  `IsMixedAugmentingChain.exists_superset_symmDiff_isNiceFeasible_duallySafe`,
  `IsMixedAugmentingPath.exists_superset_symmDiff_isNiceFeasible_duallySafe`,
  `coindep_properClosure_symmDiff`.
- `\label{l: arc remain lemma}` (L902–947): `mixedExchangeArc_symmDiff_of_disjoint`.
- `\label{arc remain fact}` (L948–951): `mixedExchangeArc_of_subset`.

## Formalization Notes

- In Lemma 5.1 (`\label{l: enoughAddB}`, L759), `\mathcal{I}_n` is a typographical slip for
  `N.Indep I`; the intended statement is formalized here.
- In Lemma 5.4, L875 writes `L := {x₁, x₃, ..., x_{2n-1}} ∩ E₀`
  (i.e. `(I ∩ P) ∩ E₀`), and L891–893 state minor equalities for `M / X₁ - Y₁` and
  `M / X₀ - Y₀` that hold on the restricted/contracted ground set `W \ (L ∪ Y₁)` disjoint from
  `I ∪ P ∪ Y₀ ∪ Y₁`; the proof establishes those exact minor equalities on `W \ (L ∪ Y₁)`.
- In Lemma 5.5 (`\label{l: arc remain lemma}`, L929–946), stepping through `E₁` vertices along
  `I_k` is avoided by processing only the `E₀`-exchange pairs along `I ∩ P ∩ E₀` and using
  `coindep_properClosure_symmDiff` for `u ∈ I ∩ E₁`.
-/

public section

namespace Papers.arxiv_2103_14881

open Set Function Matroid

/-! ### 1. Separator, Partition, and Dual-Safety Helpers -/

section SeparatorAndDualSafety

variable {α : Type*} {M N K : Matroid α} {E₀ E₁ E₁' S F I J C : Set α}

private lemma mem_closure_and_fundCircuit_eq_of_sdiff_subset {K : Matroid α} {I J : Set α}
    {e : α} (hIK : K.Indep I) (hJK : K.Indep J) (hecl : e ∈ K.closure I) (heI : e ∉ I)
    (hsub : K.fundCircuit e I \ {e} ⊆ J) :
    e ∈ K.closure J ∧ K.fundCircuit e J = K.fundCircuit e I := by
  have hC : K.IsCircuit (K.fundCircuit e I) := hIK.fundCircuit_isCircuit hecl heI
  have hCJ : K.fundCircuit e I ⊆ insert e J := fun z hz ↦
    (eq_or_ne z e).elim Or.inl fun hne ↦ Or.inr (hsub ⟨hz, hne⟩)
  exact ⟨K.closure_subset_closure hsub
      (hC.mem_closure_sdiff_singleton_of_mem (K.mem_fundCircuit e I)),
    (hC.eq_fundCircuit_of_subset hJK hCJ).symm⟩

/-- Complement transfer of `IsSeparator` across a disjoint partition `E₀ ∪ E₁ = K.E`. -/
theorem isSeparator_right_of_disjoint_union (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = K.E)
    (hsep : K.IsSeparator E₀) : K.IsSeparator E₁ := by
  have heq : K.E \ E₀ = E₁ := by rw [← hun, union_sdiff_cancel_left hdj.inter_eq.subset]
  exact heq ▸ hsep.compl

/-- Duality transfer of `N.IsSeparator E₀` to `N✶.IsSeparator E₁` across `E₀ ∪ E₁ = N.E`. -/
theorem dual_isSeparator_right_of_disjoint_union (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = N.E)
    (hsep : N.IsSeparator E₀) : N✶.IsSeparator E₁ :=
  (isSeparator_right_of_disjoint_union hdj hun hsep).dual

/-- Every circuit of `K` lies inside `E₀` or inside `E₁` across `E₀ ∪ E₁ = K.E`. -/
theorem isCircuit_subset_left_or_right (hun : E₀ ∪ E₁ = K.E) (hsep : K.IsSeparator E₀)
    (hC : K.IsCircuit C) : C ⊆ E₀ ∨ C ⊆ E₁ :=
  (hsep.subset_or_disjoint_of_isCircuit hC).imp_right fun hdjC _ hxC ↦
    (hun.symm ▸ hC.subset_ground hxC).resolve_left (hdjC.notMem_of_mem_left hxC)

/-- A circuit of `K` meeting a separator `S` is contained in `S`. -/
theorem isCircuit_subset_of_mem_separator (hsep : K.IsSeparator S) (hC : K.IsCircuit C)
    {e : α} (heC : e ∈ C) (heS : e ∈ S) : C ⊆ S :=
  (hsep.subset_or_disjoint_of_isCircuit hC).resolve_right fun hdj ↦
    hdj.notMem_of_mem_left heC heS

/-- Intersecting `X` with a separator `S` commutes with `K.closure` on `S`:
`K.closure (X ∩ S) ∩ S = K.closure X ∩ S`. -/
theorem closure_inter_separator_inter (hsep : K.IsSeparator S) (X : Set α) :
    K.closure (X ∩ S) ∩ S = K.closure X ∩ S := by
  refine Subset.antisymm
    (inter_subset_inter_left S (K.closure_subset_closure inter_subset_left)) ?_
  intro e ⟨hecl, heS⟩
  refine ⟨?_, heS⟩
  obtain ⟨B, hB⟩ := K.exists_isBasis (X ∩ K.E)
  have heclB : e ∈ K.closure B := by rwa [hB.closure_eq_closure, K.closure_inter_ground]
  by_cases heB : e ∈ B
  · exact K.mem_closure_of_mem' ⟨(hB.subset heB).1, heS⟩ (hsep.subset_ground heS)
  · have hC := hB.indep.fundCircuit_isCircuit heclB heB
    have hCS := isCircuit_subset_of_mem_separator hsep hC (K.mem_fundCircuit e B) heS
    have hsub : K.fundCircuit e B \ {e} ⊆ X ∩ S := fun z ⟨hzC, hze⟩ ↦
      ⟨(hB.subset ((K.fundCircuit_subset_insert e B hzC).resolve_left hze)).1, hCS hzC⟩
    exact K.closure_subset_closure hsub
      (hC.mem_closure_sdiff_singleton_of_mem (K.mem_fundCircuit e B))

/-- Specialization of `closure_inter_separator_inter` to `E₀`. -/
theorem closure_inter_left_inter (hsep : N.IsSeparator E₀) (X : Set α) :
    N.closure (X ∩ E₀) ∩ E₀ = N.closure X ∩ E₀ :=
  closure_inter_separator_inter hsep X

/-- Specialization of `closure_inter_separator_inter` to `E₁`. -/
theorem closure_inter_right_inter (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = N.E)
    (hsep : N.IsSeparator E₀) (X : Set α) :
    N.closure (X ∩ E₁) ∩ E₁ = N.closure X ∩ E₁ :=
  closure_inter_separator_inter (isSeparator_right_of_disjoint_union hdj hun hsep) X

/-- If `I ⊆ J` and `M.Indep J`, then `properClosure M I ⊆ properClosure M J`. -/
theorem properClosure_subset_of_subset_indep (hIJ : I ⊆ J) (hJM : M.Indep J) :
    properClosure M I ⊆ properClosure M J := by
  intro e he
  rw [mem_properClosure_iff] at he ⊢
  refine ⟨M.closure_subset_closure hIJ he.1, fun heJ ↦ ?_⟩
  rcases (hJM.subset hIJ).insert_indep_iff.mp (hJM.subset (insert_subset heJ hIJ)) with
      henot | heI
  · exact henot.2 he.1
  · exact he.2 heI

/-- Antitonicity of `IsDuallySafe` in the right-hand set `E₁`. -/
theorem IsDuallySafe.mono_of_subset (hsub : E₁' ⊆ E₁) (hsafe : IsDuallySafe M N E₁ F) :
    IsDuallySafe M N E₁' F := by
  rw [isDuallySafe_def] at hsafe ⊢
  exact (inter_subset_inter_right F hsub).trans hsafe

/-- Across a separator partition `E₀ ∪ E₁ = N.E`, `IsDuallySafe M N E₁ I` holds if and only if
`I ∩ E₁ ⊆ N✶.closure (properClosure M I ∩ E₁)`. -/
theorem isDuallySafe_iff_subset_dual_closure_inter (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = N.E)
    (hsep : N.IsSeparator E₀) :
    IsDuallySafe M N E₁ I ↔ I ∩ E₁ ⊆ N✶.closure (properClosure M I ∩ E₁) := by
  rw [isDuallySafe_def]
  have hsep_dual := dual_isSeparator_right_of_disjoint_union hdj hun hsep
  refine ⟨fun h x ⟨hxI, hxE₁⟩ ↦ ?_,
    fun h ↦ h.trans (N✶.closure_subset_closure inter_subset_left)⟩
  have hxcl : x ∈ N✶.closure (properClosure M I) ∩ E₁ := ⟨h ⟨hxI, hxE₁⟩, hxE₁⟩
  rw [← closure_inter_separator_inter hsep_dual (properClosure M I)] at hxcl
  exact hxcl.1

/-- Forward extraction of `I ∩ E₁ ⊆ N✶.closure (properClosure M I ∩ E₁)` from `IsDuallySafe`. -/
theorem IsDuallySafe.subset_dual_closure_inter (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = N.E)
    (hsep : N.IsSeparator E₀) (hsafe : IsDuallySafe M N E₁ I) :
    I ∩ E₁ ⊆ N✶.closure (properClosure M I ∩ E₁) :=
  (isDuallySafe_iff_subset_dual_closure_inter hdj hun hsep).mp hsafe

end SeparatorAndDualSafety

/-! ### 2. Extending by a Common Base at `maxWave` and `IE₁` Common Base (`§5.1`) -/

section Lemma51AndProp52

variable {α : Type*} {M N : Matroid α} {E₀ E₁ I B : Set α}

/-- **Lemma 5.1**: if `I` is a dually safe common independent set of
`M` and `N`, and `B ∈ commonBases (M ／ I) (N ／ I) ((M ／ I).maxWave (N ／ I))`, then `I ∪ B` is
nice feasible and dually safe. -/
theorem isNiceFeasible_duallySafe_union_of_mem_commonBases_maxWave (hE : M.E = N.E)
    (hIM : M.Indep I) (hIN : N.Indep I) (hsafe : IsDuallySafe M N E₁ I)
    (hB : B ∈ commonBases (M ／ I) (N ／ I) ((M ／ I).maxWave (N ／ I))) :
    M.IsNiceFeasible N (I ∪ B) ∧ IsDuallySafe M N E₁ (I ∪ B) := by
  have hIB := isNiceFeasible_union_of_mem_commonBases_maxWave hE hIM hIN hB
  refine ⟨hIB, ?_⟩
  rw [isDuallySafe_def]
  set W : Set α := (M ／ I).maxWave (N ／ I)
  obtain ⟨hBM, hBN⟩ := mem_commonBases_iff.mp hB
  have hW_M : W ⊆ (M ／ I).E := maxWave_subset_ground_left _ _
  have hW_N : W ⊆ (N ／ I).E := by rwa [contract_ground, ← hE, ← contract_ground]
  have hWN : W ⊆ N.E := hW_N.trans sdiff_subset
  have hBW : B ⊆ W := by simpa using hBM.subset_ground
  have hWB_sub : W \ B ⊆ properClosure M (I ∪ B) := by
    have hbasM : (M ／ I).IsBasis B W := (isBase_restrict_iff hW_M).mp hBM
    intro x ⟨hxW, hxB⟩
    have hxcl : x ∈ (M ／ I).closure B := hbasM.subset_closure hxW
    rw [contract_closure_eq, union_comm B I] at hxcl
    exact mem_properClosure_iff.mpr ⟨hxcl.1, fun hxIB ↦ hxIB.elim (hW_M hxW).2 hxB⟩
  have hbas_dual : (N✶ ↾ W).IsBase (W \ B) := by
    have h1 := (contractTo_isBase_iff_dual_restrict_isBase hW_N hBW).mp hBN
    have hW_del : W ⊆ N.E \ I := by simpa [contract_ground] using hW_N
    rwa [dual_contract, delete_eq_restrict, dual_ground, restrict_restrict_eq _ hW_del] at h1
  have hB_cl : B ⊆ N✶.closure (W \ B) :=
    hBW.trans ((isBase_restrict_iff (by simpa using hWN)).mp hbas_dual).subset_closure
  rw [isDuallySafe_def] at hsafe
  have hI_safe : I ∩ E₁ ⊆ N✶.closure (properClosure M (I ∪ B)) :=
    hsafe.trans (N✶.closure_subset_closure
      (properClosure_subset_of_subset_indep subset_union_left hIB.indep_left))
  have hB_safe : B ∩ E₁ ⊆ N✶.closure (properClosure M (I ∪ B)) :=
    inter_subset_left.trans (hB_cl.trans (N✶.closure_subset_closure hWB_sub))
  rw [union_inter_distrib_right]
  exact union_subset hI_safe hB_safe

/-- **Proposition 5.2**: for a dually safe feasible set `I`,
`properClosure M I ∩ E₁` is a base of `N✶ ↾ (M.closure I ∩ E₁)`. -/
theorem isBase_dual_restrict_properClosure_inter (hE : M.E = N.E) (hdj : Disjoint E₀ E₁)
    (hun : E₀ ∪ E₁ = M.E) (hsep : N.IsSeparator E₀) (hI : M.IsFeasible N I)
    (hsafe : IsDuallySafe M N E₁ I) :
    (N✶ ↾ (M.closure I ∩ E₁)).IsBase (properClosure M I ∩ E₁) := by
  have hcl_sub : M.closure I ∩ E₁ ⊆ N✶.E := by
    simpa [← hE] using inter_subset_right.trans (hun ▸ subset_union_right)
  rw [isBase_restrict_iff hcl_sub]
  have hcoind : N✶.Indep (properClosure M I ∩ E₁) :=
    (coindep_def.mp (coindep_properClosure_of_isFeasible hI)).subset inter_subset_left
  refine hcoind.isBasis_of_subset_of_subset_closure
    (fun _ ⟨hx, hxE₁⟩ ↦ ⟨(mem_properClosure_iff.mp hx).1, hxE₁⟩) fun x ⟨hxcl, hxE₁⟩ ↦ ?_
  by_cases hxI : x ∈ I
  · exact hsafe.subset_dual_closure_inter hdj (hun.trans hE) hsep ⟨hxI, hxE₁⟩
  · exact N✶.mem_closure_of_mem' ⟨mem_properClosure_iff.mpr ⟨hxcl, hxI⟩, hxE₁⟩
      (hcl_sub ⟨hxcl, hxE₁⟩)

end Lemma51AndProp52

/-! ### 3. Mixed Exchange Arcs and Augmenting Chain Invariants -/

section MixedChainInvariants

variable {α : Type*} {M N : Matroid α} {E₀ E₁ I : Set α}

/-- Every arc of `mixedExchangeArc` reverses membership in `I`. -/
theorem mixedExchangeArc.mem_iff_notMem {u v : α} (h : mixedExchangeArc M N E₀ E₁ I u v) :
    u ∈ I ↔ v ∉ I := by
  rw [mixedExchangeArc_def] at h
  rcases h with ⟨hu, -, hv⟩ | ⟨hu, hv, -, -⟩ | ⟨hu, -, hv⟩
  · exact iff_of_false hu.2
      (not_not.mpr ((M.fundCircuit_subset_insert u I hv.1).resolve_left hv.2))
  · exact iff_of_true hu.1 hv.2
  · have hvpc := (N✶.fundCircuit_subset_insert u (properClosure M I ∩ E₁) hv.1).resolve_left hv.2
    exact iff_of_true hu.1 (mem_properClosure_iff.mp hvpc.1).2

/-- Left endpoint of `mixedExchangeArc` lies in `M.E` whenever `I ⊆ M.E`. -/
theorem mixedExchangeArc.left_mem_ground (hIE : I ⊆ M.E) {u v : α}
    (h : mixedExchangeArc M N E₀ E₁ I u v) : u ∈ M.E := by
  rw [mixedExchangeArc_def] at h
  rcases h with ⟨hu, -, -⟩ | ⟨hu, -, -⟩ | ⟨hu, -, -⟩
  · exact hu.1
  · exact hIE hu.1
  · exact hIE hu.1

/-- Right endpoint of `mixedExchangeArc` lies in `M.E` whenever `M.E = N.E` and `I ⊆ M.E`. -/
theorem mixedExchangeArc.right_mem_ground (hE : M.E = N.E) (hIE : I ⊆ M.E) {u v : α}
    (h : mixedExchangeArc M N E₀ E₁ I u v) : v ∈ M.E := by
  rw [mixedExchangeArc_def] at h
  rcases h with ⟨-, -, hv⟩ | ⟨-, hv, -⟩ | ⟨-, -, hv⟩
  · exact hIE ((M.fundCircuit_subset_insert u I hv.1).resolve_left hv.2)
  · exact hE ▸ hv.1
  · have hvpc := (N✶.fundCircuit_subset_insert u (properClosure M I ∩ E₁) hv.1).resolve_left hv.2
    exact M.closure_subset_ground I (mem_properClosure_iff.mp hvpc.1).1

private lemma alternating_mem_iff_odd {m : ℕ} {z : Fin (m + 1) → α} (hz0 : z 0 ∉ I)
    (hstep : ∀ k : Fin m, z k.castSucc ∈ I ↔ z k.succ ∉ I) (i : Fin (m + 1)) :
    z i ∈ I ↔ Odd (i : ℕ) := by
  suffices ∀ t : ℕ, (ht : t < m + 1) → (z ⟨t, ht⟩ ∈ I ↔ Odd t) from this i.1 i.2
  intro t
  induction t with
  | zero => intro _; exact iff_of_false hz0 Nat.not_odd_zero
  | succ t ih =>
    intro ht
    have hiff := hstep ⟨t, by omega⟩
    dsimp only [Fin.castSucc_mk, Fin.succ_mk] at hiff
    rw [ih (by omega)] at hiff
    have hodd : Odd (t + 1) ↔ ¬ Odd t := by
      rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact iff_of_true ⟨k, by omega⟩ (Nat.not_odd_iff_even.mpr ⟨k, rfl⟩)
      · exact iff_of_false (Nat.not_odd_iff_even.mpr ⟨k + 1, by omega⟩) (not_not.mpr ⟨k, rfl⟩)
    tauto

/-- Injectivity of a mixed augmenting chain. -/
theorem IsMixedAugmentingChain.injective {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hx : IsMixedAugmentingChain M N E₀ E₁ I x) : Function.Injective x :=
  (isMixedAugmentingChain_def M N E₀ E₁ I x).mp hx |>.1

/-- Initial-vertex condition `x 0 ∈ E₀ \ N.closure I` of a mixed augmenting chain. -/
theorem IsMixedAugmentingChain.start_mem {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hx : IsMixedAugmentingChain M N E₀ E₁ I x) : x 0 ∈ E₀ \ N.closure I :=
  (isMixedAugmentingChain_def M N E₀ E₁ I x).mp hx |>.2.1

/-- Terminal-vertex condition `x ⟨2 * n, _⟩ ∈ E₀ \ M.closure I` of a mixed augmenting chain. -/
theorem IsMixedAugmentingChain.end_mem {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hx : IsMixedAugmentingChain M N E₀ E₁ I x) : x ⟨2 * n, by omega⟩ ∈ E₀ \ M.closure I :=
  (isMixedAugmentingChain_def M N E₀ E₁ I x).mp hx |>.2.2.1

/-- Consecutive `mixedExchangeArc` step of a mixed augmenting chain. -/
theorem IsMixedAugmentingChain.step {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hx : IsMixedAugmentingChain M N E₀ E₁ I x) (k : Fin (2 * n)) :
    mixedExchangeArc M N E₀ E₁ I (x k.castSucc) (x k.succ) :=
  (isMixedAugmentingChain_def M N E₀ E₁ I x).mp hx |>.2.2.2.1 k

/-- Absence of forward jumping arcs in a mixed augmenting chain. -/
theorem IsMixedAugmentingChain.not_arc_of_add_one_lt {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hx : IsMixedAugmentingChain M N E₀ E₁ I x) {k ℓ : Fin (2 * n + 1)}
    (hkℓ : (k : ℕ) + 1 < (ℓ : ℕ)) : ¬ mixedExchangeArc M N E₀ E₁ I (x k) (x ℓ) :=
  (isMixedAugmentingChain_def M N E₀ E₁ I x).mp hx |>.2.2.2.2 hkℓ

/-- Alternating parity membership in `I` along a mixed augmenting chain: `x k ∈ I ↔ Odd k`. -/
theorem IsMixedAugmentingChain.mem_iff_odd (hE : M.E = N.E) (hE₀ : E₀ ⊆ M.E)
    {n : ℕ} {x : Fin (2 * n + 1) → α} (hx : IsMixedAugmentingChain M N E₀ E₁ I x)
    (k : Fin (2 * n + 1)) : x k ∈ I ↔ Odd (k : ℕ) :=
  alternating_mem_iff_odd
    (fun hI ↦ hx.start_mem.2 (N.mem_closure_of_mem' hI (hE ▸ hE₀ hx.start_mem.1)))
    (fun j ↦ (hx.step j).mem_iff_notMem) k

/-- Even-index vertices of a mixed augmenting chain lie outside `I`. -/
theorem IsMixedAugmentingChain.notMem_iff_even (hE : M.E = N.E) (hE₀ : E₀ ⊆ M.E)
    {n : ℕ} {x : Fin (2 * n + 1) → α} (hx : IsMixedAugmentingChain M N E₀ E₁ I x)
    (k : Fin (2 * n + 1)) : x k ∉ I ↔ Even (k : ℕ) := by
  rw [hx.mem_iff_odd hE hE₀, Nat.not_odd_iff_even]

/-- Every vertex of a mixed augmenting chain belongs to `M.E`. -/
theorem IsMixedAugmentingChain.mem_ground (hE : M.E = N.E) (hE₀ : E₀ ⊆ M.E) (hIE : I ⊆ M.E)
    {n : ℕ} {x : Fin (2 * n + 1) → α} (hx : IsMixedAugmentingChain M N E₀ E₁ I x)
    (k : Fin (2 * n + 1)) : x k ∈ M.E := by
  rcases k with ⟨_ | m, hm⟩
  · exact hE₀ hx.start_mem.1
  · exact (hx.step ⟨m, by omega⟩).right_mem_ground hE hIE

/-- The range of a mixed augmenting chain is contained in `M.E`. -/
theorem IsMixedAugmentingChain.range_subset_ground (hE : M.E = N.E) (hE₀ : E₀ ⊆ M.E)
    (hIE : I ⊆ M.E) {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hx : IsMixedAugmentingChain M N E₀ E₁ I x) : range x ⊆ M.E := by
  rintro _ ⟨k, rfl⟩
  exact hx.mem_ground hE hE₀ hIE k

/-- If `x (2j + 1) ∈ E₁`, then `x (2j + 2) ∈ E₁` and `x (2j + 2) ∈ properClosure M I ∩ E₁`. -/
theorem IsMixedAugmentingChain.mem_properClosure_inter_of_step_mem_right
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hE₀ : E₀ ⊆ M.E)
    {n : ℕ} {x : Fin (2 * n + 1) → α} (hx : IsMixedAugmentingChain M N E₀ E₁ I x)
    (j : Fin n) (hj : x ⟨2 * j + 1, by omega⟩ ∈ E₁) :
    x ⟨2 * j + 2, by omega⟩ ∈ E₁ ∧ x ⟨2 * j + 2, by omega⟩ ∈ properClosure M I ∩ E₁ := by
  have hxI : x ⟨2 * j + 1, by omega⟩ ∈ I := (hx.mem_iff_odd hE hE₀ _).mpr ⟨j, rfl⟩
  have harc := (mixedExchangeArc_iff_of_mem_right hdj hxI hj).mp (hx.step ⟨2 * j + 1, by omega⟩)
  have hmem := (N✶.fundCircuit_subset_insert _ _ harc.2.1).resolve_left harc.2.2
  exact ⟨hmem.2, hmem⟩

/-- If `x (2j + 1) ∈ E₀`, then `x (2j + 2) ∈ E₀`. -/
theorem IsMixedAugmentingChain.mem_left_of_step_mem_left
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hE₀ : E₀ ⊆ M.E) (hIN : N.Indep I)
    (hsep : N.IsSeparator E₀) {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hx : IsMixedAugmentingChain M N E₀ E₁ I x) (j : Fin n)
    (hj : x ⟨2 * j + 1, by omega⟩ ∈ E₀) : x ⟨2 * j + 2, by omega⟩ ∈ E₀ := by
  have hxI : x ⟨2 * j + 1, by omega⟩ ∈ I := (hx.mem_iff_odd hE hE₀ _).mpr ⟨j, rfl⟩
  have harc := (mixedExchangeArc_iff_of_mem_left hdj hxI hj).mp (hx.step ⟨2 * j + 1, by omega⟩)
  have hC := hIN.fundCircuit_isCircuit harc.2.1 harc.1.2
  exact isCircuit_subset_of_mem_separator hsep hC harc.2.2 hj (N.mem_fundCircuit _ _)

end MixedChainInvariants

/-! ### 4. Augmentation Invariants -/

section PropAugpath

variable {α : Type*} {M N : Matroid α} {E₀ E₁ I P : Set α}

private noncomputable def filterList {N : ℕ} (p : Fin N → Prop) : List (Fin N) := by
  classical
  exact (List.finRange N).filter (fun i ↦ decide (p i))

private lemma mem_filterList_iff {N : ℕ} {p : Fin N → Prop} {i : Fin N} :
    i ∈ filterList p ↔ p i := by
  classical
  simp [filterList, List.mem_finRange]

private lemma filterList_strictMono {N : ℕ} (p : Fin N → Prop) :
    StrictMono (filterList p).get := by
  classical
  exact List.pairwise_iff_get.mp ((List.pairwise_lt_finRange N).filter _)

private lemma odd_ne_last {n : ℕ} {i : Fin (2 * n + 1)} (hodd : Odd (i : ℕ)) :
    (i : ℕ) < 2 * n := by
  obtain ⟨k, hk⟩ := hodd; omega

private lemma mem_properClosure_inter_of_even_mem_right {n : ℕ} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E) (hIN : N.Indep I)
    (hsep : N.IsSeparator E₀) (hx : IsMixedAugmentingChain M N E₀ E₁ I x)
    {i : Fin (2 * n + 1)} (hiI : x i ∉ I) (hiE₁ : x i ∈ E₁) :
    ∃ r : Fin n, i = ⟨2 * r.1 + 2, by omega⟩ ∧ x ⟨2 * r.1 + 1, by omega⟩ ∈ I ∩ E₁ ∧
      x i ∈ properClosure M I ∩ E₁ := by
  have hE₀ : E₀ ⊆ M.E := hun ▸ subset_union_left
  have hIE : I ⊆ M.E := hIN.subset_ground.trans_eq hE.symm
  obtain ⟨j, hj⟩ := (hx.notMem_iff_even hE hE₀ i).mp hiI
  have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦
    hdj.notMem_of_mem_left ((Fin.ext h0 : i = 0) ▸ hx.start_mem.1) hiE₁
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hrn : r < n := by omega
  have hi_eq : i = ⟨2 * r + 2, by omega⟩ := Fin.ext (by simp; omega)
  have hprev_I : x ⟨2 * r + 1, by omega⟩ ∈ I := (hx.mem_iff_odd hE hE₀ _).mpr ⟨r, rfl⟩
  have hprev_E₁ : x ⟨2 * r + 1, by omega⟩ ∈ E₁ := by
    rcases (hun.symm ▸ hx.mem_ground hE hE₀ hIE ⟨2 * r + 1, by omega⟩) with h0 | h1
    · exact False.elim (hdj.notMem_of_mem_left
        (hi_eq ▸ hx.mem_left_of_step_mem_left hE hdj hE₀ hIN hsep ⟨r, hrn⟩ h0) hiE₁)
    · exact h1
  exact ⟨⟨r, hrn⟩, hi_eq, ⟨hprev_I, hprev_E₁⟩,
    hi_eq ▸ (hx.mem_properClosure_inter_of_step_mem_right hE hdj hE₀ ⟨r, hrn⟩ hprev_E₁).2⟩

private def e0Prefix {n m : ℕ} (I E₀ : Set α) (x : Fin (2 * n + 1) → α)
    (idx : Fin m → Fin (2 * n + 1)) (hodd : ∀ s : Fin m, (idx s : ℕ) < 2 * n) : ℕ → Set α
  | 0 => insert (x 0) (I ∩ E₀)
  | k + 1 =>
    if hk : k < m then
      insert (x ⟨(idx ⟨k, hk⟩ : ℕ) + 1, by have := hodd ⟨k, hk⟩; omega⟩)
        (e0Prefix I E₀ x idx hodd k) \ {x (idx ⟨k, hk⟩)}
    else e0Prefix I E₀ x idx hodd k

private lemma mem_e0Prefix_iff {n m : ℕ} {I E₀ : Set α} {x : Fin (2 * n + 1) → α}
    {idx : Fin m → Fin (2 * n + 1)} {hodd : ∀ s : Fin m, (idx s : ℕ) < 2 * n}
    (hE : M.E = N.E) (hE₀ : E₀ ⊆ M.E) (hx : IsMixedAugmentingChain M N E₀ E₁ I x)
    (hidx_mem : ∀ s : Fin m, x (idx s) ∈ I ∩ E₀) {k : ℕ} (hk : k ≤ m) (z : α) :
    z ∈ e0Prefix I E₀ x idx hodd k ↔
      (z ∈ insert (x 0) (I ∩ E₀) ∨
        ∃ s : Fin m, (s : ℕ) < k ∧ x ⟨(idx s : ℕ) + 1, by have := hodd s; omega⟩ = z) ∧
      ¬ ∃ s : Fin m, (s : ℕ) < k ∧ x (idx s) = z := by
  have ha_notI : ∀ s : Fin m, x ⟨(idx s : ℕ) + 1, by have := hodd s; omega⟩ ∉ I := fun s ↦ by
    obtain ⟨r, hr⟩ := (hx.mem_iff_odd hE hE₀ _).mp (hidx_mem s).1
    exact (hx.notMem_iff_even hE hE₀ _).mpr ⟨r + 1, by simp only [hr]; omega⟩
  suffices h : ∀ k : ℕ, k ≤ m → ∀ z : α,
      z ∈ e0Prefix I E₀ x idx hodd k ↔
        (z ∈ insert (x 0) (I ∩ E₀) ∨
          ∃ s : Fin m, (s : ℕ) < k ∧ x ⟨(idx s : ℕ) + 1, by have := hodd s; omega⟩ = z) ∧
        ¬ ∃ s : Fin m, (s : ℕ) < k ∧ x (idx s) = z from h k hk z
  intro k
  induction k with
  | zero => intro _ z; simp [e0Prefix]
  | succ k ih =>
    intro hk z
    have hkm : k < m := by omega
    have h_step : e0Prefix I E₀ x idx hodd (k + 1) =
        insert (x ⟨(idx ⟨k, hkm⟩ : ℕ) + 1, by have := hodd ⟨k, hkm⟩; omega⟩)
          (e0Prefix I E₀ x idx hodd k) \ {x (idx ⟨k, hkm⟩)} := by
      simp [e0Prefix, hkm]
    rw [h_step]
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    rw [ih (by omega) z]
    set a := x ⟨(idx ⟨k, hkm⟩ : ℕ) + 1, by have := hodd ⟨k, hkm⟩; omega⟩
    set b := x (idx ⟨k, hkm⟩)
    constructor
    · rintro ⟨rfl | ⟨hzU, hz_not⟩, hzb⟩
      · exact ⟨Or.inr ⟨⟨k, hkm⟩, by simp, rfl⟩, fun ⟨s, _, hEq⟩ ↦
          ha_notI ⟨k, hkm⟩ (by change a ∈ I; rw [← hEq]; exact (hidx_mem s).1)⟩
      · refine ⟨hzU.imp_right fun ⟨s, hs, hEq⟩ ↦ ⟨s, by omega, hEq⟩, fun ⟨s, hs, hEq⟩ ↦ ?_⟩
        by_cases hsk : (s : ℕ) = k
        · exact hzb (by rw [← hEq]; exact congrArg (fun t ↦ x (idx t)) (Fin.ext hsk))
        · exact hz_not ⟨s, by omega, hEq⟩
    · rintro ⟨hzU, hz_not⟩
      have hzb : z ≠ b := fun hEq ↦ hz_not ⟨⟨k, hkm⟩, by simp, hEq.symm⟩
      refine ⟨?_, hzb⟩
      have hnotk : ¬ ∃ s : Fin m, (s : ℕ) < k ∧ x (idx s) = z :=
        fun ⟨s, hs, hEq⟩ ↦ hz_not ⟨s, by omega, hEq⟩
      rcases hzU with hzI | ⟨s, hs, rfl⟩
      · exact Or.inr ⟨Or.inl hzI, hnotk⟩
      · by_cases hsk : (s : ℕ) = k
        · exact Or.inl (congrArg (fun t ↦ x ⟨(idx t : ℕ) + 1, by have := hodd t; omega⟩)
            (Fin.ext hsk))
        · exact Or.inr ⟨Or.inr ⟨s, by omega, rfl⟩, hnotk⟩

private lemma e0Prefix_last_eq {n : ℕ} {I E₀ E₁ : Set α} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E) (hIN : N.Indep I)
    (hsep : N.IsSeparator E₀) (hx : IsMixedAugmentingChain M N E₀ E₁ I x)
    (l : List (Fin (2 * n + 1))) (hl : ∀ i : Fin (2 * n + 1), i ∈ l ↔ x i ∈ I ∩ E₀)
    (hodd : ∀ s : Fin l.length, (l.get s : ℕ) < 2 * n) :
    e0Prefix I E₀ x l.get hodd l.length = symmDiff I (range x) ∩ E₀ := by
  have hE₀ : E₀ ⊆ M.E := hun ▸ subset_union_left
  have hIE : I ⊆ M.E := hIN.subset_ground.trans_eq hE.symm
  have ha_mem : ∀ s : Fin l.length,
      x ⟨(l.get s : ℕ) + 1, by have := hodd s; omega⟩ ∈ (range x \ I) ∩ E₀ := fun s ↦ by
    have hs := (hl _).mp (l.get_mem s)
    have harc := (mixedExchangeArc_iff_of_mem_left hdj hs.1 hs.2).mp (hx.step ⟨l.get s, hodd s⟩)
    have hC := hIN.fundCircuit_isCircuit harc.2.1 harc.1.2
    exact ⟨⟨mem_range_self _, harc.1.2⟩,
      isCircuit_subset_of_mem_separator hsep hC harc.2.2 hs.2 (N.mem_fundCircuit _ _)⟩
  ext z
  rw [mem_e0Prefix_iff hE hE₀ hx (fun s ↦ (hl _).mp (l.get_mem s)) le_rfl]
  simp only [mem_inter_iff, Set.mem_symmDiff, mem_range, mem_insert_iff]
  constructor
  · rintro ⟨(rfl | hzI) | ⟨s, _, rfl⟩, hz_not⟩
    · exact ⟨Or.inr ⟨⟨0, rfl⟩, (hx.notMem_iff_even hE hE₀ 0).mpr ⟨0, rfl⟩⟩, hx.start_mem.1⟩
    · refine ⟨Or.inl ⟨hzI.1, ?_⟩, hzI.2⟩
      rintro ⟨i, rfl⟩
      obtain ⟨s, hs⟩ := List.get_of_mem ((hl i).mpr hzI)
      exact hz_not ⟨s, s.2, congrArg x hs⟩
    · exact ⟨Or.inr (ha_mem s).1, (ha_mem s).2⟩
  · rintro ⟨⟨hzI, hzP⟩ | ⟨⟨i, rfl⟩, hzI⟩, hzE₀⟩
    · exact ⟨Or.inl (Or.inr ⟨hzI, hzE₀⟩), fun ⟨s, _, hEq⟩ ↦ hzP ⟨l.get s, hEq⟩⟩
    · rcases eq_or_ne (i : ℕ) 0 with hi0 | hine
      · have hi' : i = 0 := Fin.ext hi0
        exact ⟨Or.inl (Or.inl (congrArg x hi')),
          fun ⟨s, _, hEq⟩ ↦ hzI (hEq ▸ ((hl _).mp (l.get_mem s)).1)⟩
      · obtain ⟨j, hj⟩ := (hx.notMem_iff_even hE hE₀ i).mp hzI
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hrn : r < n := by omega
        have hi_eq : i = ⟨2 * r + 2, by omega⟩ := Fin.ext (by simp; omega)
        have hprev_I : x ⟨2 * r + 1, by omega⟩ ∈ I := (hx.mem_iff_odd hE hE₀ _).mpr ⟨r, rfl⟩
        have hprev_E₀ : x ⟨2 * r + 1, by omega⟩ ∈ E₀ := by
          rcases (hun.symm ▸ hx.mem_ground hE hE₀ hIE ⟨2 * r + 1, by omega⟩) with h0 | h1
          · exact h0
          · exact False.elim (hdj.notMem_of_mem_left (hi_eq ▸ hzE₀)
              (hx.mem_properClosure_inter_of_step_mem_right hE hdj hE₀ ⟨r, hrn⟩ h1).1)
        obtain ⟨s, hs⟩ := List.get_of_mem ((hl _).mpr ⟨hprev_I, hprev_E₀⟩)
        have hstep_eq : x ⟨(l.get s : ℕ) + 1, by have := hodd s; omega⟩ = x i := by
          have hsi := congrArg Fin.val hs
          have hii := congrArg Fin.val hi_eq
          exact congrArg x (Fin.ext (by dsimp only at hsi hii ⊢; omega))
        exact ⟨Or.inr ⟨s, s.2, hstep_eq⟩,
          fun ⟨t, _, hEq⟩ ↦ hzI (hEq ▸ ((hl _).mp (l.get_mem t)).1)⟩

private lemma e0Prefix_step_data {n : ℕ} {I E₀ E₁ : Set α} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E) (hIN : N.Indep I)
    (hsep : N.IsSeparator E₀) (hx : IsMixedAugmentingChain M N E₀ E₁ I x)
    (l : List (Fin (2 * n + 1))) (hl : ∀ i : Fin (2 * n + 1), i ∈ l ↔ x i ∈ I ∩ E₀)
    (hodd : ∀ s : Fin l.length, (l.get s : ℕ) < 2 * n) (hmono : StrictMono l.get)
    {k : ℕ} (hk : k < l.length)
    (hAk : N.Indep (e0Prefix I E₀ x l.get hodd k)) :
    let sk : Fin l.length := ⟨k, hk⟩
    let a := x ⟨(l.get sk : ℕ) + 1, by have := hodd sk; omega⟩
    let b := x (l.get sk)
    a ∉ e0Prefix I E₀ x l.get hodd k ∧
      a ∈ N.closure (e0Prefix I E₀ x l.get hodd k) ∧
      N.fundCircuit a (e0Prefix I E₀ x l.get hodd k) = N.fundCircuit a I ∧
      b ∈ N.fundCircuit a (e0Prefix I E₀ x l.get hodd k) := by
  intro sk a b
  have hE₀ : E₀ ⊆ M.E := hun ▸ subset_union_left
  have hmem : ∀ s : Fin l.length, x (l.get s) ∈ I ∩ E₀ := fun s ↦ (hl _).mp (l.get_mem s)
  have ha_notI : a ∉ I := by
    obtain ⟨r, hr⟩ := (hx.mem_iff_odd hE hE₀ _).mp (hmem sk).1
    exact (hx.notMem_iff_even hE hE₀ _).mpr ⟨r + 1, by simp only [hr]; omega⟩
  have ha_not : a ∉ e0Prefix I E₀ x l.get hodd k := fun hmem_ak ↦ by
    rw [mem_e0Prefix_iff hE hE₀ hx hmem (by omega)] at hmem_ak
    rcases hmem_ak.1 with (h0 | haI) | ⟨s, hs, hEq⟩
    · have h1 := congrArg Fin.val (hx.injective h0)
      rw [Fin.val_zero] at h1; dsimp only at h1; omega
    · exact ha_notI haI.1
    · have h1 := congrArg Fin.val (hx.injective hEq)
      dsimp only at h1
      have h_eq : s = sk := hmono.injective (Fin.ext (by omega))
      have hks : (s : ℕ) = k := congrArg Fin.val h_eq
      omega
  have harc := (mixedExchangeArc_iff_of_mem_left hdj (hmem sk).1 (hmem sk).2).mp
    (hx.step ⟨l.get sk, hodd sk⟩)
  have hCa := hIN.fundCircuit_isCircuit harc.2.1 harc.1.2
  have hCa_E₀ : N.fundCircuit a I ⊆ E₀ :=
    isCircuit_subset_of_mem_separator hsep hCa harc.2.2 (hmem sk).2
  have hsub : N.fundCircuit a I \ {a} ⊆ e0Prefix I E₀ x l.get hodd k := by
    intro z ⟨hzC, hza⟩
    rw [mem_e0Prefix_iff hE hE₀ hx hmem (by omega)]
    have hzI := (N.fundCircuit_subset_insert a I hzC).resolve_left hza
    refine ⟨Or.inl (Or.inr ⟨hzI, hCa_E₀ hzC⟩), fun ⟨s, hs, hEq⟩ ↦ ?_⟩
    have hlt : (l.get s : ℕ) < (l.get sk : ℕ) := hmono (show s < sk from hs)
    have harc_jump : mixedExchangeArc M N E₀ E₁ I (x (l.get s)) a := by
      rw [mixedExchangeArc_iff_of_mem_left hdj (hmem s).1 (hmem s).2]
      exact ⟨harc.1, harc.2.1, hEq ▸ hzC⟩
    exact hx.not_arc_of_add_one_lt (k := l.get s)
      (ℓ := ⟨(l.get sk : ℕ) + 1, by have := hodd sk; omega⟩)
      (Nat.add_lt_add_right hlt 1) harc_jump
  obtain ⟨ha_cl, hCa_eq⟩ :=
    mem_closure_and_fundCircuit_eq_of_sdiff_subset hIN hAk harc.2.1 harc.1.2 hsub
  exact ⟨ha_not, ha_cl, hCa_eq, hCa_eq.symm ▸ harc.2.2⟩

private lemma e0Prefix_indep_and_closure {n : ℕ} {I E₀ E₁ : Set α} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E) (hIN : N.Indep I)
    (hsep : N.IsSeparator E₀) (hx : IsMixedAugmentingChain M N E₀ E₁ I x) :
    let l := filterList (fun i : Fin (2 * n + 1) ↦ x i ∈ I ∩ E₀)
    have hodd : ∀ s : Fin l.length, (l.get s : ℕ) < 2 * n := fun s ↦
      odd_ne_last ((hx.mem_iff_odd hE (hun ▸ subset_union_left) _).mp
        (mem_filterList_iff.mp (l.get_mem s)).1)
    ∀ k ≤ l.length,
      N.Indep (e0Prefix I E₀ x l.get hodd k) ∧
        N.closure (e0Prefix I E₀ x l.get hodd k) = N.closure (insert (x 0) (I ∩ E₀)) := by
  intro l hodd k
  have hE₀ : E₀ ⊆ M.E := hun ▸ subset_union_left
  induction k with
  | zero =>
    intro _
    have hx0_N : x 0 ∈ N.E \ N.closure I := ⟨hE ▸ hE₀ hx.start_mem.1, hx.start_mem.2⟩
    exact ⟨(hIN.insert_indep_iff.mpr (Or.inl hx0_N)).subset
      (insert_subset_insert inter_subset_left), rfl⟩
  | succ k ih =>
    intro hk
    have hkm : k < l.length := by omega
    obtain ⟨hAk_ind, hAk_cl⟩ := ih (by omega)
    obtain ⟨ha_not, ha_cl, _, hb_Ca⟩ := e0Prefix_step_data hE hdj hun hIN hsep hx l
      (fun _ ↦ mem_filterList_iff) hodd (filterList_strictMono _) hkm hAk_ind
    set sk : Fin l.length := ⟨k, hkm⟩
    set a := x ⟨(l.get sk : ℕ) + 1, by have := hodd sk; omega⟩
    set b := x (l.get sk)
    have hAk1_eq : e0Prefix I E₀ x l.get hodd (k + 1) =
        insert a (e0Prefix I E₀ x l.get hodd k) \ {b} := by
      simp [e0Prefix, hkm, sk, a, b]
    have hAk1_ind : N.Indep (e0Prefix I E₀ x l.get hodd (k + 1)) := by
      rw [hAk1_eq]; exact (hAk_ind.mem_fundCircuit_iff ha_cl ha_not).mp hb_Ca
    refine ⟨hAk1_ind, Subset.antisymm ?_ (hAk_cl ▸ ?_)⟩
    · rw [hAk1_eq, ← hAk_cl]
      exact (N.closure_subset_closure sdiff_subset).trans_eq
        (closure_insert_eq_of_mem_closure ha_cl)
    · have hC_k := hAk_ind.fundCircuit_isCircuit ha_cl ha_not
      have hC_sub : N.fundCircuit a (e0Prefix I E₀ x l.get hodd k) \ {b} ⊆
          e0Prefix I E₀ x l.get hodd (k + 1) := by
        rw [hAk1_eq]
        exact sdiff_subset_sdiff_left (N.fundCircuit_subset_insert a _)
      have hb_cl : b ∈ N.closure (e0Prefix I E₀ x l.get hodd (k + 1)) :=
        N.closure_subset_closure hC_sub (hC_k.mem_closure_sdiff_singleton_of_mem hb_Ca)
      refine closure_subset_closure_of_subset_closure fun z hz ↦ ?_
      rcases eq_or_ne z b with rfl | hzb
      · exact hb_cl
      · exact N.mem_closure_of_mem' (by rw [hAk1_eq]; exact ⟨Or.inr hz, hzb⟩)
          (hAk_ind.subset_ground hz)

private lemma e0Prefix_arc {n : ℕ} {I E₀ E₁ : Set α} {x : Fin (2 * n + 1) → α}
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E) (hIN : N.Indep I)
    (hsep : N.IsSeparator E₀) (hx : IsMixedAugmentingChain M N E₀ E₁ I x)
    {u v : α} (hu : u ∈ I ∩ E₀) (hv : v ∈ N.E \ I) (hv_notP : v ∉ range x)
    (hv_cl : v ∈ N.closure I) (hu_C : u ∈ N.fundCircuit v I)
    (hout : ∀ w, mixedExchangeArc M N E₀ E₁ I u w → w ∉ range x) :
    let l := filterList (fun i : Fin (2 * n + 1) ↦ x i ∈ I ∩ E₀)
    have hodd : ∀ s : Fin l.length, (l.get s : ℕ) < 2 * n := fun s ↦
      odd_ne_last ((hx.mem_iff_odd hE (hun ▸ subset_union_left) _).mp
        (mem_filterList_iff.mp (l.get_mem s)).1)
    ∀ k ≤ l.length,
      v ∈ N.closure (e0Prefix I E₀ x l.get hodd k) ∧
        u ∈ N.fundCircuit v (e0Prefix I E₀ x l.get hodd k) := by
  intro l hodd k
  have hE₀ : E₀ ⊆ M.E := hun ▸ subset_union_left
  have hAk_all := e0Prefix_indep_and_closure hE hdj hun hIN hsep hx
  have hv_not_Ak : ∀ k ≤ l.length, v ∉ e0Prefix I E₀ x l.get hodd k := fun k hk hv_mem ↦ by
    rw [mem_e0Prefix_iff hE hE₀ hx (fun s ↦ mem_filterList_iff.mp (l.get_mem s)) hk] at hv_mem
    rcases hv_mem.1 with (hv0 | hvI) | ⟨s, _, hEq⟩
    · exact hv_notP (hv0 ▸ mem_range_self 0)
    · exact hv.2 hvI.1
    · exact hv_notP (hEq ▸ mem_range_self _)
  induction k with
  | zero =>
    intro _
    have hA0_ind : N.Indep (insert (x 0) (I ∩ E₀)) := (hAk_all 0 (Nat.zero_le _)).1
    have hCv := hIN.fundCircuit_isCircuit hv_cl hv.2
    have hCv_E₀ := isCircuit_subset_of_mem_separator hsep hCv hu_C hu.2
    have hsub0 : N.fundCircuit v I \ {v} ⊆ insert (x 0) (I ∩ E₀) := fun z ⟨hzC, hzv⟩ ↦
      Or.inr ⟨(N.fundCircuit_subset_insert v I hzC).resolve_left hzv, hCv_E₀ hzC⟩
    obtain ⟨hv_cl0, hCeq0⟩ :=
      mem_closure_and_fundCircuit_eq_of_sdiff_subset hIN hA0_ind hv_cl hv.2 hsub0
    exact ⟨hv_cl0, hCeq0 ▸ hu_C⟩
  | succ k ih =>
    intro hk
    have hkm : k < l.length := by omega
    obtain ⟨hv_cl_k, hu_Ck⟩ := ih (by omega)
    have hk_le : k ≤ l.length := by omega
    have hAk_ind := (hAk_all k hk_le).1
    have hAk1_ind := (hAk_all (k + 1) hk).1
    obtain ⟨ha_not, ha_cl_k, hCa_eq, hb_Ca_k⟩ := e0Prefix_step_data hE hdj hun hIN hsep hx l
      (fun _ ↦ mem_filterList_iff) hodd (filterList_strictMono _) hkm hAk_ind
    set sk : Fin l.length := ⟨k, hkm⟩
    set a := x ⟨(l.get sk : ℕ) + 1, by have := hodd sk; omega⟩
    set b := x (l.get sk)
    have hAk1_eq : e0Prefix I E₀ x l.get hodd (k + 1) =
        insert a (e0Prefix I E₀ x l.get hodd k) \ {b} := by
      simp [e0Prefix, hkm, sk, a, b]
    by_cases hb_mem : b ∈ N.fundCircuit v (e0Prefix I E₀ x l.get hodd k)
    · have hC₁ := hAk_ind.fundCircuit_isCircuit hv_cl_k (hv_not_Ak k (by omega))
      have hC₂ := hAk_ind.fundCircuit_isCircuit ha_cl_k ha_not
      have hu_not_C₂ : u ∉ N.fundCircuit a (e0Prefix I E₀ x l.get hodd k) := by
        rw [hCa_eq]
        intro huCa
        have harc_ua : mixedExchangeArc M N E₀ E₁ I u a := by
          rw [mixedExchangeArc_iff_of_mem_left hdj hu.1 hu.2]
          have hs_mem := mem_filterList_iff.mp (l.get_mem sk)
          have harc_s := (mixedExchangeArc_iff_of_mem_left hdj hs_mem.1 hs_mem.2).mp
            (hx.step ⟨l.get sk, hodd sk⟩)
          exact ⟨harc_s.1, harc_s.2.1, huCa⟩
        exact hout a harc_ua (mem_range_self _)
      obtain ⟨C, hC_sub, hC_circ, huC'⟩ :=
        hC₁.strong_elimination hC₂ hb_mem hb_Ca_k hu_Ck hu_not_C₂
      have hC_ins : C ⊆ insert v (e0Prefix I E₀ x l.get hodd (k + 1)) := fun z hz ↦ by
        obtain ⟨hz12, hzb⟩ := hC_sub hz
        rw [hAk1_eq]
        rcases hz12 with hz1 | hz2
        · exact (N.fundCircuit_subset_insert v _ hz1).elim (fun h ↦ h ▸ mem_insert _ _)
            fun hzAk ↦ mem_insert_of_mem _ ⟨Or.inr hzAk, hzb⟩
        · exact mem_insert_of_mem _ ⟨N.fundCircuit_subset_insert a _ hz2, hzb⟩
      have hvC : v ∈ C := by_contra fun hvnot ↦ hC_circ.not_indep
        (hAk1_ind.subset fun z hz ↦ (hC_ins hz).resolve_left fun hzv ↦ hvnot (hzv ▸ hz))
      have hsub_C : C \ {v} ⊆ e0Prefix I E₀ x l.get hodd (k + 1) :=
        fun _ ⟨hzC, hzv⟩ ↦ (hC_ins hzC).resolve_left hzv
      exact ⟨N.closure_subset_closure hsub_C (hC_circ.mem_closure_sdiff_singleton_of_mem hvC),
        hC_circ.eq_fundCircuit_of_subset hAk1_ind hC_ins ▸ huC'⟩
    · have hsub_v : N.fundCircuit v (e0Prefix I E₀ x l.get hodd k) \ {v} ⊆
          e0Prefix I E₀ x l.get hodd (k + 1) := fun _ ⟨hzC, hzv⟩ ↦ by
        rw [hAk1_eq]
        exact ⟨Or.inr ((N.fundCircuit_subset_insert v _ hzC).resolve_left hzv),
          fun hzb ↦ hb_mem (mem_singleton_iff.mp hzb ▸ hzC)⟩
      obtain ⟨hv_cl1, hCeq1⟩ := mem_closure_and_fundCircuit_eq_of_sdiff_subset
        hAk_ind hAk1_ind hv_cl_k (hv_not_Ak k (by omega)) hsub_v
      exact ⟨hv_cl1, hCeq1 ▸ hu_Ck⟩

/-- **Proposition 5.3**: augmenting a dually safe feasible set `I` along a
mixed augmenting chain `x` preserves dual safety and common independence, and determines the
closures of `symmDiff I P` in `M`, in `N` on `E₀`, and of `symmDiff (properClosure M I ∩ E₁)
(P ∩ E₁)` in `N✶`. -/
theorem IsMixedAugmentingChain.duallySafe_and_indep_and_closures
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E)
    (hsep : N.IsSeparator E₀) (hI : M.IsFeasible N I) (hsafe : IsDuallySafe M N E₁ I)
    {n : ℕ} {x : Fin (2 * n + 1) → α} (hx : IsMixedAugmentingChain M N E₀ E₁ I x) :
    let P := range x
    IsDuallySafe M N E₁ (symmDiff I P) ∧
      M.Indep (symmDiff I P) ∧
      N.Indep (symmDiff I P) ∧
      M.closure (symmDiff I P) = M.closure (insert (x ⟨2 * n, by omega⟩) I) ∧
      N.closure (symmDiff I P) ∩ E₀ = N.closure (insert (x 0) I) ∩ E₀ ∧
      N✶.closure (properClosure M I ∩ E₁) =
        N✶.closure (symmDiff (properClosure M I ∩ E₁) (P ∩ E₁)) ∧
      N✶.Indep (symmDiff (properClosure M I ∩ E₁) (P ∩ E₁)) := by
  intro P
  have hE₀ : E₀ ⊆ M.E := hun ▸ subset_union_left
  have hE₁ : E₁ ⊆ M.E := hun ▸ subset_union_right
  have hIM := hI.indep_left
  have hIN := hI.indep_right
  have hIE : I ⊆ M.E := hIM.subset_ground
  -- Part A: M.Indep (symmDiff I P) and M.closure (symmDiff I P) = M.closure (insert x_{2n} I)
  set xlast := x ⟨2 * n, by omega⟩
  set I' := insert xlast I
  have hI' : M.Indep I' := hIM.insert_indep_iff.mpr (Or.inl ⟨hE₀ hx.end_mem.1, hx.end_mem.2⟩)
  let eM : Fin n → α := fun j ↦ x ⟨2 * j, by omega⟩
  let fM : Fin n → α := fun j ↦ x ⟨2 * j + 1, by omega⟩
  have heM_notI : ∀ j : Fin n, eM j ∉ I :=
    fun j ↦ (hx.notMem_iff_even hE hE₀ _).mpr ⟨j, by simp; omega⟩
  have heM_even : ∀ j : Fin n, eM j ∈ M.closure I' \ I' := fun j ↦ by
    have harc := (mixedExchangeArc_iff_of_notMem (heM_notI j)).mp (hx.step ⟨2 * j, by omega⟩)
    refine ⟨M.closure_subset_closure (subset_insert _ _) harc.2.1, fun hmem ↦ ?_⟩
    rcases mem_insert_iff.mp hmem with hlast | heI
    · have hval := congrArg Fin.val (hx.injective hlast)
      simp only at hval; omega
    · exact heM_notI j heI
  have hfM_mem : ∀ j : Fin n, fM j ∈ I' :=
    fun j ↦ mem_insert_of_mem _ ((hx.mem_iff_odd hE hE₀ _).mpr ⟨j, rfl⟩)
  have hfcM_eq : ∀ j : Fin n, M.fundCircuit (eM j) I' = M.fundCircuit (eM j) I := fun j ↦ by
    have harc := (mixedExchangeArc_iff_of_notMem (heM_notI j)).mp (hx.step ⟨2 * j, by omega⟩)
    have hC := hIM.fundCircuit_isCircuit harc.2.1 (heM_notI j)
    exact (hC.eq_fundCircuit_of_subset hI' ((M.fundCircuit_subset_insert _ I).trans
      (insert_subset_insert (subset_insert _ _)))).symm
  have hM_sim := simult_exchange_indep_and_closure hI' heM_even hfM_mem
    (fun j ↦ by
      rw [hfcM_eq j]
      exact ((mixedExchangeArc_iff_of_notMem (heM_notI j)).mp (hx.step ⟨2 * j, by omega⟩)).2.2.1)
    (fun k j hkj hmem ↦ by
      rw [hfcM_eq k] at hmem
      have hf_inI : fM j ∈ I := (hx.mem_iff_odd hE hE₀ _).mpr ⟨j, rfl⟩
      have harc_k := (mixedExchangeArc_iff_of_notMem (heM_notI k)).mp (hx.step ⟨2 * k, by omega⟩)
      have harc_kj : mixedExchangeArc M N E₀ E₁ I (eM k) (fM j) := by
        rw [mixedExchangeArc_iff_of_notMem (heM_notI k)]
        exact ⟨harc_k.1, harc_k.2.1, hmem, fun heq ↦ heM_notI k (heq ▸ hf_inI)⟩
      exact hx.not_arc_of_add_one_lt (k := ⟨2 * k, by omega⟩) (ℓ := ⟨2 * j + 1, by omega⟩)
        (by simp only; have : (k : ℕ) < (j : ℕ) := hkj; omega) harc_kj)
  have hM_set : (I' ∪ range eM) \ range fM = symmDiff I P := by
    ext z
    simp only [I', P, mem_sdiff, mem_union, mem_insert_iff, mem_range, Set.mem_symmDiff]
    constructor
    · rintro ⟨(rfl | hzI) | ⟨j, rfl⟩, hzf⟩
      · exact Or.inr ⟨⟨⟨2 * n, by omega⟩, rfl⟩,
          (hx.notMem_iff_even hE hE₀ _).mpr ⟨n, by simp; omega⟩⟩
      · refine Or.inl ⟨hzI, ?_⟩
        rintro ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := (hx.mem_iff_odd hE hE₀ i).mp hzI
        exact hzf ⟨⟨j, by omega⟩, congrArg x (Fin.ext (by simp only; omega))⟩
      · exact Or.inr ⟨⟨⟨2 * j, by omega⟩, rfl⟩, heM_notI j⟩
    · rintro (⟨hzI, hzP⟩ | ⟨⟨i, rfl⟩, hzI⟩)
      · exact ⟨Or.inl (Or.inr hzI), fun ⟨j, hj⟩ ↦ hzP ⟨⟨2 * j + 1, by omega⟩, hj⟩⟩
      · obtain ⟨j, hj⟩ := (hx.notMem_iff_even hE hE₀ i).mp hzI
        rcases eq_or_ne j n with rfl | hjn
        · exact ⟨Or.inl (Or.inl (congrArg x (Fin.ext (by simp; omega)))), fun ⟨k, hk⟩ ↦
            hzI (hk ▸ (hx.mem_iff_odd hE hE₀ _).mpr ⟨k, rfl⟩)⟩
        · exact ⟨Or.inr ⟨⟨j, by omega⟩, congrArg x (Fin.ext (by simp; omega))⟩,
            fun ⟨k, hk⟩ ↦ hzI (hk ▸ (hx.mem_iff_odd hE hE₀ _).mpr ⟨k, rfl⟩)⟩
  rw [hM_set] at hM_sim
  -- Part B: N.Indep (symmDiff I P ∩ E₀) and N.closure (symmDiff I P) ∩ E₀
  let l₀ := filterList (fun i : Fin (2 * n + 1) ↦ x i ∈ I ∩ E₀)
  have hodd₀ : ∀ s : Fin l₀.length, (l₀.get s : ℕ) < 2 * n := fun s ↦
    odd_ne_last ((hx.mem_iff_odd hE hE₀ _).mp (mem_filterList_iff.mp (l₀.get_mem s)).1)
  have hB_pre := e0Prefix_indep_and_closure hE hdj hun hIN hsep hx l₀.length le_rfl
  rw [e0Prefix_last_eq hE hdj hun hIN hsep hx l₀ (fun _ ↦ mem_filterList_iff) hodd₀] at hB_pre
  have hB_cl : N.closure (symmDiff I P) ∩ E₀ = N.closure (insert (x 0) I) ∩ E₀ := by
    have hins_eq : insert (x 0) (I ∩ E₀) = insert (x 0) I ∩ E₀ := by
      ext z; simp only [mem_insert_iff, mem_inter_iff]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨Or.inl h0, h0 ▸ hx.start_mem.1⟩)
          fun ⟨hzI, hzE₀⟩ ↦ ⟨Or.inr hzI, hzE₀⟩,
        fun ⟨h1, hzE₀⟩ ↦ h1.elim Or.inl fun hzI ↦ Or.inr ⟨hzI, hzE₀⟩⟩
    rw [← closure_inter_left_inter hsep (symmDiff I P), hB_pre.2, hins_eq,
      closure_inter_left_inter hsep (insert (x 0) I)]
  -- Part C: N✶.Indep Y₁ and N✶.closure Y₀ = N✶.closure Y₁
  set Y₀ := properClosure M I ∩ E₁
  set Y₁ := symmDiff Y₀ (P ∩ E₁)
  have hY₀_ind : N✶.Indep Y₀ :=
    (coindep_def.mp (coindep_properClosure_of_isFeasible hI)).subset inter_subset_left
  let l₁ := filterList (fun i : Fin (2 * n + 1) ↦ x i ∈ I ∩ E₁)
  have hodd₁ : ∀ s : Fin l₁.length, (l₁.get s : ℕ) < 2 * n := fun s ↦
    odd_ne_last ((hx.mem_iff_odd hE hE₀ _).mp (mem_filterList_iff.mp (l₁.get_mem s)).1)
  let eN : Fin l₁.length → α := fun s ↦ x (l₁.get s)
  let fN : Fin l₁.length → α := fun s ↦ x ⟨(l₁.get s : ℕ) + 1, by have := hodd₁ s; omega⟩
  have heN_mem : ∀ s : Fin l₁.length, eN s ∈ N✶.closure Y₀ \ Y₀ := fun s ↦ by
    have hs := mem_filterList_iff.mp (l₁.get_mem s)
    have harc :=
      (mixedExchangeArc_iff_of_mem_right hdj hs.1 hs.2).mp (hx.step ⟨l₁.get s, hodd₁ s⟩)
    exact ⟨harc.1, fun hy₀ ↦ (mem_properClosure_iff.mp hy₀.1).2 hs.1⟩
  have hfN_mem : ∀ s : Fin l₁.length, fN s ∈ Y₀ := fun s ↦ by
    have hs := mem_filterList_iff.mp (l₁.get_mem s)
    have harc :=
      (mixedExchangeArc_iff_of_mem_right hdj hs.1 hs.2).mp (hx.step ⟨l₁.get s, hodd₁ s⟩)
    exact (N✶.fundCircuit_subset_insert (eN s) Y₀ harc.2.1).resolve_left harc.2.2
  have hC_sim := simult_exchange_indep_and_closure hY₀_ind heN_mem hfN_mem
    (fun s ↦ ((mixedExchangeArc_iff_of_mem_right hdj
      (mem_filterList_iff.mp (l₁.get_mem s)).1
      (mem_filterList_iff.mp (l₁.get_mem s)).2).mp (hx.step ⟨l₁.get s, hodd₁ s⟩)).2.1)
    (fun s t hst hmem ↦ by
      have hs := mem_filterList_iff.mp (l₁.get_mem s)
      have harc_s := (mixedExchangeArc_iff_of_mem_right hdj hs.1 hs.2).mp
        (hx.step ⟨l₁.get s, hodd₁ s⟩)
      have hne : fN t ≠ eN s := fun heq ↦ (mem_properClosure_iff.mp (hfN_mem t).1).2 (heq ▸ hs.1)
      have harc_st : mixedExchangeArc M N E₀ E₁ I (eN s) (fN t) := by
        rw [mixedExchangeArc_iff_of_mem_right hdj hs.1 hs.2]
        exact ⟨harc_s.1, hmem, hne⟩
      have hlt : (l₁.get s : ℕ) < (l₁.get t : ℕ) := filterList_strictMono _ hst
      obtain ⟨r₁, hr₁⟩ := (hx.mem_iff_odd hE hE₀ _).mp hs.1
      obtain ⟨r₂, hr₂⟩ := (hx.mem_iff_odd hE hE₀ _).mp (mem_filterList_iff.mp (l₁.get_mem t)).1
      exact hx.not_arc_of_add_one_lt (k := l₁.get s) (ℓ := ⟨(l₁.get t : ℕ) + 1, by
        have := hodd₁ t; omega⟩) (by simp only; omega) harc_st)
  have hP1_sdiff : (P ∩ E₁) \ I ⊆ Y₀ := by
    rintro z ⟨⟨⟨i, rfl⟩, hzE₁⟩, hzI⟩
    obtain ⟨-, -, -, h⟩ :=
      mem_properClosure_inter_of_even_mem_right hE hdj hun hIN hsep hx hzI hzE₁
    exact h
  have hC_set : (Y₀ ∪ range eN) \ range fN = Y₁ := by
    ext z
    simp only [Y₁, P, mem_sdiff, mem_union, mem_range, Set.mem_symmDiff, mem_inter_iff]
    constructor
    · rintro ⟨hzY₀ | ⟨s, rfl⟩, hzf⟩
      · refine Or.inl ⟨hzY₀, ?_⟩
        rintro ⟨⟨i, rfl⟩, hzE₁⟩
        obtain ⟨r, hi_eq, hprev, -⟩ := mem_properClosure_inter_of_even_mem_right hE hdj hun hIN
          hsep hx (mem_properClosure_iff.mp hzY₀.1).2 hzE₁
        obtain ⟨s, hs⟩ := List.get_of_mem
          (show (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * n + 1)) ∈ l₁ from
            mem_filterList_iff.mpr hprev)
        refine hzf ⟨s, congrArg x (Fin.ext ?_)⟩
        have hsi := congrArg Fin.val hs
        have hii := congrArg Fin.val hi_eq
        dsimp only at hsi hii ⊢
        omega
      · have hs := mem_filterList_iff.mp (l₁.get_mem s)
        exact Or.inr ⟨⟨⟨l₁.get s, rfl⟩, hs.2⟩, fun hy₀ ↦ (mem_properClosure_iff.mp hy₀.1).2 hs.1⟩
    · rintro (⟨hy₀, hzP⟩ | ⟨⟨⟨i, rfl⟩, hzE₁⟩, hzy₀⟩)
      · exact ⟨Or.inl hy₀, fun ⟨s, hs⟩ ↦ hzP ⟨⟨_, hs⟩, hs ▸ (hfN_mem s).2⟩⟩
      · have hxI : x i ∈ I := by_contra fun hnot ↦ hzy₀ (hP1_sdiff ⟨⟨⟨i, rfl⟩, hzE₁⟩, hnot⟩)
        obtain ⟨s, hs⟩ := List.get_of_mem
          (show i ∈ l₁ from mem_filterList_iff.mpr ⟨hxI, hzE₁⟩)
        exact ⟨Or.inr ⟨s, congrArg x hs⟩, fun ⟨t, ht⟩ ↦
          (mem_properClosure_iff.mp (hfN_mem t).1).2 (ht ▸ hxI)⟩
  rw [hC_set] at hC_sim
  -- Combine Parts A, B, C
  have hY₁_sub_pc : Y₁ ⊆ properClosure M (symmDiff I P) ∩ E₁ := fun z hzY₁ ↦ by
    have hzE₁ : z ∈ E₁ := hzY₁.elim (fun h ↦ h.1.2) (fun h ↦ h.1.2)
    have hz_notJ : z ∉ symmDiff I P := fun hzJ ↦ by
      rcases hzY₁ with ⟨hzY₀, hzP₁⟩ | ⟨hzP₁, hzY₀⟩
      · exact hzJ.elim (fun h ↦ (mem_properClosure_iff.mp hzY₀.1).2 h.1)
          fun h ↦ hzP₁ ⟨h.1, hzE₁⟩
      · exact hzJ.elim (fun h ↦ h.2 hzP₁.1) fun h ↦ hzY₀ (hP1_sdiff ⟨hzP₁, h.2⟩)
    have hz_clM : z ∈ M.closure (symmDiff I P) := by
      rw [hM_sim.2]
      rcases hzY₁ with ⟨hzY₀, _⟩ | ⟨⟨⟨i, rfl⟩, hzE₁'⟩, _⟩
      · exact M.closure_subset_closure (subset_insert _ _) (mem_properClosure_iff.mp hzY₀.1).1
      · by_cases hxI : x i ∈ I
        · exact M.mem_closure_of_mem' (mem_insert_of_mem _ hxI) (hE₁ hzE₁')
        · have hne : (i : ℕ) ≠ 2 * n := fun hi ↦ hdj.notMem_of_mem_left
            ((Fin.ext hi : i = ⟨2 * n, by omega⟩) ▸ hx.end_mem.1) hzE₁'
          exact M.closure_subset_closure (subset_insert _ _)
            ((mixedExchangeArc_iff_of_notMem hxI).mp (hx.step ⟨i, by omega⟩)).2.1
    exact ⟨mem_properClosure_iff.mpr ⟨hz_clM, hz_notJ⟩, hzE₁⟩
  have hJ₁_cl : symmDiff I P ∩ E₁ ⊆ N✶.closure Y₁ := by
    have hbas : N✶.IsBasis Y₀ (M.closure I ∩ E₁) := (isBase_restrict_iff (by
      simpa [← hE] using inter_subset_right.trans hE₁)).mp
        (isBase_dual_restrict_properClosure_inter hE hdj hun hsep hI hsafe)
    intro z ⟨hzJ, hzE₁⟩
    refine (hC_sim.2 ▸ hbas.subset_closure) ⟨?_, hzE₁⟩
    rcases hzJ with ⟨hzI, _⟩ | ⟨⟨i, rfl⟩, hzI⟩
    · exact M.mem_closure_of_mem' hzI (hIE hzI)
    · have hne : (i : ℕ) ≠ 2 * n := fun hi ↦ hdj.notMem_of_mem_left
        ((Fin.ext hi : i = ⟨2 * n, by omega⟩) ▸ hx.end_mem.1) hzE₁
      exact ((mixedExchangeArc_iff_of_notMem hzI).mp (hx.step ⟨i, by omega⟩)).2.1
  have hsafe_J : IsDuallySafe M N E₁ (symmDiff I P) :=
    (isDuallySafe_iff_subset_dual_closure_inter hdj (hun.trans hE) hsep).mpr
      (hJ₁_cl.trans (N✶.closure_subset_closure hY₁_sub_pc))
  have hJ₁_ind : N.Indep (symmDiff I P ∩ E₁) := by
    set S : Set α := Y₁ ∪ (symmDiff I P ∩ E₁)
    have hSN : S ⊆ N.E := union_subset
      (hY₁_sub_pc.trans (inter_subset_right.trans (hE₁.trans_eq hE)))
      (inter_subset_right.trans (hE₁.trans_eq hE))
    have hY₁_sub_N : Y₁ ⊆ N✶.E := by
      simpa [← hE] using hY₁_sub_pc.trans (inter_subset_right.trans hE₁)
    have hbas_S : (N✶ ↾ S).IsBase Y₁ := by
      rw [isBase_restrict_iff (by simpa using hSN)]
      exact hC_sim.1.isBasis_of_subset_of_subset_closure subset_union_left
        (union_subset (N✶.subset_closure Y₁ hY₁_sub_N) hJ₁_cl)
    have hdj_Y₁J₁ : Disjoint Y₁ (symmDiff I P ∩ E₁) := disjoint_left.mpr fun _ hzY₁ hzJ₁ ↦
      (mem_properClosure_iff.mp (hY₁_sub_pc hzY₁).1).2 hzJ₁.1
    have hbas_con : (N.contractTo S).IsBase (symmDiff I P ∩ E₁) := by
      rw [contractTo_isBase_iff_dual_restrict_isBase hSN subset_union_right,
        union_sdiff_cancel_right hdj_Y₁J₁.inter_eq.subset]
      exact hbas_S
    exact hbas_con.indep.of_contractTo
  have hJ_sdiff : symmDiff I P \ E₀ = symmDiff I P ∩ E₁ := by
    ext z; simp only [mem_sdiff, mem_inter_iff]
    exact ⟨fun ⟨hzJ, hzE₀⟩ ↦ ⟨hzJ, (hun.symm ▸ hM_sim.1.subset_ground hzJ).resolve_left hzE₀⟩,
      fun ⟨hzJ, hzE₁⟩ ↦ ⟨hzJ, hdj.notMem_of_mem_right hzE₁⟩⟩
  exact ⟨hsafe_J, hM_sim.1, hsep.indep_iff.mpr ⟨hB_pre.1, hJ_sdiff ▸ hJ₁_ind⟩,
    hM_sim.2, hB_cl, hC_sim.2.symm, hC_sim.1⟩

/-- `IsMixedAugmentingPath` corollary of
`IsMixedAugmentingChain.duallySafe_and_indep_and_closures`: augmenting along a mixed augmenting
path `P` preserves dual safety and common independence. -/
theorem IsMixedAugmentingPath.duallySafe_and_indep
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E)
    (hsep : N.IsSeparator E₀) (hI : M.IsFeasible N I) (hsafe : IsDuallySafe M N E₁ I)
    {P : Set α} (hP : IsMixedAugmentingPath M N E₀ E₁ I P) :
    IsDuallySafe M N E₁ (symmDiff I P) ∧ M.Indep (symmDiff I P) ∧ N.Indep (symmDiff I P) := by
  obtain ⟨_, _, hx, rfl⟩ := (isMixedAugmentingPath_def M N E₀ E₁ I P).mp hP
  have hres := hx.duallySafe_and_indep_and_closures hE hdj hun hsep hI hsafe
  exact ⟨hres.1, hres.2.1, hres.2.2.1⟩

end PropAugpath

/-! ### 5. Extending `I ∆ P` to a Nice Dually Safe Feasible Set -/

section LemmaAugExtend

variable {α : Type*} {M N : Matroid α} {E₀ E₁ I P : Set α}

private lemma contract_restrict_eq_of_closure_eq {K : Matroid α} {X₀ X₁ W : Set α}
    (hcl : K.closure X₀ = K.closure X₁) (hdj₀ : Disjoint W X₀) (hdj₁ : Disjoint W X₁) :
    (K ／ X₀) ↾ W = (K ／ X₁) ↾ W := by
  refine ext_indep rfl fun S (hSW : S ⊆ W) ↦ ?_
  have hdj₀S := disjoint_of_subset_left hSW hdj₀
  have hdj₁S := disjoint_of_subset_left hSW hdj₁
  rw [restrict_indep_iff, restrict_indep_iff, and_congr_left fun _ ↦ ?_]
  rw [← K.contract_inter_ground_eq X₀, ← K.contract_inter_ground_eq X₁]
  obtain ⟨B₀, hB₀⟩ := K.exists_isBasis (X₀ ∩ K.E)
  obtain ⟨B₁, hB₁⟩ := K.exists_isBasis (X₁ ∩ K.E)
  have hU : K.closure B₀ = K.closure B₁ := by
    rw [hB₀.closure_eq_closure, K.closure_inter_ground, hcl, ← K.closure_inter_ground,
      ← hB₁.closure_eq_closure]
  set U := K.closure B₀
  have hB₀U : K.IsBasis B₀ U := hB₀.indep.isBasis_of_subset_of_subset_closure
    (K.subset_closure B₀ hB₀.indep.subset_ground) Subset.rfl
  have hB₁U : K.IsBasis B₁ U := hB₁.indep.isBasis_of_subset_of_subset_closure
    (hU ▸ K.subset_closure B₁ hB₁.indep.subset_ground) hU.subset
  rw [hB₀.contract_indep_iff, hB₁.contract_indep_iff,
    and_iff_left (hdj₀S.symm.mono_left inter_subset_left),
    and_iff_left (hdj₁S.symm.mono_left inter_subset_left)]
  by_cases hdjU : Disjoint U S
  · have h₀ := hB₀U.contract_indep_iff (J := S)
    have h₁ := hB₁U.contract_indep_iff (J := S)
    rw [and_iff_left hdjU] at h₀ h₁
    rw [← h₀, ← h₁]
  · obtain ⟨s, hsU, hsS⟩ := not_disjoint_iff.mp hdjU
    refine iff_of_false (fun h ↦ ?_) (fun h ↦ ?_)
    · have hsB₀ : s ∉ B₀ := fun hs ↦ (hdj₀S.notMem_of_mem_left hsS) (hB₀.subset hs).1
      exact ((hB₀.indep.insert_indep_iff_of_notMem hsB₀).mp
        (h.subset (insert_subset (Or.inl hsS) subset_union_right))).2 hsU
    · have hsB₁ : s ∉ B₁ := fun hs ↦ (hdj₁S.notMem_of_mem_left hsS) (hB₁.subset hs).1
      exact ((hB₁.indep.insert_indep_iff_of_notMem hsB₁).mp
        (h.subset (insert_subset (Or.inl hsS) subset_union_right))).2 (hU ▸ hsU)

/-- **Lemma 5.4 (`\label{l: aug extend}`, chain form)**: for a nice dually safe feasible set `I`
and mixed augmenting chain `x` with `P := range x`, there exists
`B ∈ commonBases (M ／ symmDiff I P) (N ／ symmDiff I P) ((M ／ symmDiff I P).maxWave
(N ／ symmDiff I P))` such that `symmDiff I P ∪ B` is nice feasible and dually safe, with
`Disjoint B (symmDiff I P)`. -/
theorem IsMixedAugmentingChain.exists_superset_symmDiff_isNiceFeasible_duallySafe
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E)
    (hsep : N.IsSeparator E₀) (hI : M.IsNiceFeasible N I) (hsafe : IsDuallySafe M N E₁ I)
    {n : ℕ} {x : Fin (2 * n + 1) → α} (hx : IsMixedAugmentingChain M N E₀ E₁ I x) :
    let P := range x
    ∃ B ∈ commonBases (M ／ symmDiff I P) (N ／ symmDiff I P)
        ((M ／ symmDiff I P).maxWave (N ／ symmDiff I P)),
      M.IsNiceFeasible N (symmDiff I P ∪ B) ∧
        IsDuallySafe M N E₁ (symmDiff I P ∪ B) ∧ Disjoint B (symmDiff I P) := by
  intro P
  obtain ⟨hX₁_safe, hX₁_M, hX₁_N, hclM, hclN₀, hclN₁, hY₁_ind⟩ :=
    hx.duallySafe_and_indep_and_closures hE hdj hun hsep hI.isFeasible hsafe
  set X₁ := symmDiff I P
  set xlast := x ⟨2 * n, by omega⟩
  set X₀ := insert xlast I
  set Y₀ := properClosure M I ∩ E₁
  set Y₁ := symmDiff Y₀ (P ∩ E₁)
  set L := (I ∩ P) ∩ E₀
  set M' := M ／ X₁
  set N' := N ／ X₁
  set W := M'.maxWave N'
  set W' := W \ (L ∪ Y₁)
  have hE_MN' : M'.E = N'.E := by simp [M', N', hE]
  have hW_wave : M'.IsWave N' W := maxWave_isWave M' N'
  have hW_sub : W ⊆ M.E \ X₁ := by simpa [M'] using hW_wave.subset_ground_left
  have hL_M : ∀ e ∈ L, M'.IsLoop e := fun e ⟨⟨heI, heP⟩, _⟩ ↦
    contract_isLoop_iff_mem_closure.mpr ⟨hclM.symm ▸
      M.mem_closure_of_mem' (mem_insert_of_mem _ heI) (hI.subset_ground_left heI),
      fun heX₁ ↦ heX₁.elim (fun h ↦ h.2 heP) fun h ↦ h.2 heI⟩
  have hL_N : ∀ e ∈ L, N'.IsLoop e := fun e ⟨⟨heI, heP⟩, heE₀⟩ ↦
    contract_isLoop_iff_mem_closure.mpr ⟨by
      have hmem : e ∈ N.closure (insert (x 0) I) ∩ E₀ :=
        ⟨N.mem_closure_of_mem' (mem_insert_of_mem _ heI) (hI.subset_ground_right heI), heE₀⟩
      rw [← hclN₀] at hmem; exact hmem.1,
      fun heX₁ ↦ heX₁.elim (fun h ↦ h.2 heP) fun h ↦ h.2 heI⟩
  have hstep1 := isWave_sdiff_common_loops_and_commonBases_eq hW_wave hL_M hL_N
  have hY₁_M : ∀ e ∈ Y₁, M'.IsLoop e := fun e heY₁ ↦ by
    rw [contract_isLoop_iff_mem_closure]
    have he_notX₁ : e ∉ X₁ := fun heX₁ ↦ by
      rcases heY₁ with ⟨⟨hepc, heE₁⟩, heP₁⟩ | ⟨⟨heP', heE₁⟩, heY₀⟩
      · exact heX₁.elim (fun h ↦ (mem_properClosure_iff.mp hepc).2 h.1)
          fun h ↦ heP₁ ⟨h.1, heE₁⟩
      · rcases heX₁ with ⟨heI, heP_not⟩ | ⟨_, heI⟩
        · exact heP_not heP'
        · obtain ⟨i, rfl⟩ := heP'
          have hne : (i : ℕ) ≠ 2 * n := fun hi ↦ hdj.notMem_of_mem_left
            ((Fin.ext hi : i = ⟨2 * n, by omega⟩) ▸ hx.end_mem.1) heE₁
          exact heY₀ ⟨mem_properClosure_iff.mpr ⟨((mixedExchangeArc_iff_of_notMem heI).mp
            (hx.step ⟨i, by omega⟩)).2.1, heI⟩, heE₁⟩
    have he_clM : e ∈ M.closure X₁ := by
      rw [hclM]
      rcases heY₁ with ⟨⟨hepc, _⟩, _⟩ | ⟨⟨⟨i, rfl⟩, heE₁⟩, _⟩
      · exact M.closure_subset_closure (subset_insert _ _) (mem_properClosure_iff.mp hepc).1
      · by_cases hxI : x i ∈ I
        · exact M.mem_closure_of_mem' (mem_insert_of_mem _ hxI) (hI.subset_ground_left hxI)
        · have hne : (i : ℕ) ≠ 2 * n := fun hi ↦ hdj.notMem_of_mem_left
            ((Fin.ext hi : i = ⟨2 * n, by omega⟩) ▸ hx.end_mem.1) heE₁
          exact M.closure_subset_closure (subset_insert _ _)
            ((mixedExchangeArc_iff_of_notMem hxI).mp (hx.step ⟨i, by omega⟩)).2.1
    exact ⟨he_clM, he_notX₁⟩
  have hY₁_WL : Y₁ ⊆ W \ L := fun e heY₁ ↦
    ⟨loops_subset_maxWave hE_MN' (isLoop_iff.mp (hY₁_M e heY₁)),
      fun heL ↦ hdj.notMem_of_mem_left heL.2 (heY₁.elim (fun h ↦ h.1.2) (fun h ↦ h.1.2))⟩
  have hdj_X₁Y₁ : Disjoint X₁ Y₁ := disjoint_left.mpr fun e heX₁ heY₁ ↦
    (contract_isLoop_iff_mem_closure.mp (hY₁_M e heY₁)).2 heX₁
  have hrN'_Y₁ : (N'.contractTo Y₁).eRank = 0 := by
    rw [contract_contractTo_of_disjoint hdj_X₁Y₁]
    have hY₁_N : Y₁ ⊆ N.E := fun e he ↦
      hE ▸ M.closure_subset_ground X₁ (contract_isLoop_iff_mem_closure.mp (hY₁_M e he)).1
    have hbas : (N.contractTo Y₁).IsBase ∅ := by
      rw [contractTo_isBase_iff_dual_restrict_isBase hY₁_N (empty_subset Y₁), sdiff_empty,
        isBase_restrict_iff (by simpa using hY₁_N)]
      exact hY₁_ind.isBasis_self
    simpa using hbas.encard_eq_eRank.symm
  have hstep2 := isWave_delete_and_commonBases_eq hstep1.1 hY₁_WL hY₁_M hrN'_Y₁
  have hW'_eq : (W \ L) \ Y₁ = W' := by ext z; simp only [W', mem_sdiff, mem_union]; tauto
  rw [hW'_eq] at hstep2
  have hdj_W'_X₁ : Disjoint W' X₁ :=
    disjoint_of_subset_left (sdiff_subset.trans hW_sub) disjoint_sdiff_left
  have hdj_W'_L : Disjoint W' L := disjoint_sdiff_left.mono_right subset_union_left
  have hdj_W'_Y₁ : Disjoint W' Y₁ := disjoint_sdiff_left.mono_right subset_union_right
  have hdj_W'_X₀ : Disjoint W' X₀ := disjoint_left.mpr fun z hzW' hzX₀ ↦ by
    rcases mem_insert_iff.mp hzX₀ with rfl | hzI
    · exact hdj_W'_X₁.notMem_of_mem_left hzW'
        (Or.inr ⟨mem_range_self _, (hx.notMem_iff_even hE (hun ▸ subset_union_left) _).mpr
          ⟨n, by simp; omega⟩⟩)
    · by_cases hzP : z ∈ P
      · rcases (hun.symm ▸ hI.subset_ground_left hzI) with hzE₀ | hzE₁
        · exact hdj_W'_L.notMem_of_mem_left hzW' ⟨⟨hzI, hzP⟩, hzE₀⟩
        · exact hdj_W'_Y₁.notMem_of_mem_left hzW'
            (Or.inr ⟨⟨hzP, hzE₁⟩, fun h ↦ (mem_properClosure_iff.mp h.1).2 hzI⟩)
      · exact hdj_W'_X₁.notMem_of_mem_left hzW' (Or.inl ⟨hzI, hzP⟩)
  have hdj_W'_Y₀ : Disjoint W' Y₀ := disjoint_left.mpr fun z hzW' ⟨hzpc, hzE₁⟩ ↦ by
    by_cases hzP : z ∈ P
    · exact hdj_W'_X₁.notMem_of_mem_left hzW' (Or.inr ⟨hzP, (mem_properClosure_iff.mp hzpc).2⟩)
    · exact hdj_W'_Y₁.notMem_of_mem_left hzW' (Or.inl ⟨⟨hzpc, hzE₁⟩, fun h ↦ hzP h.1⟩)
  have hdj_X₀Y₀ : Disjoint X₀ Y₀ := disjoint_left.mpr fun z hzX₀ ⟨hzpc, hzE₁⟩ ↦
    (mem_insert_iff.mp hzX₀).elim (fun h ↦ hdj.notMem_of_mem_left (h ▸ hx.end_mem.1) hzE₁)
      fun hzI ↦ (mem_properClosure_iff.mp hzpc).2 hzI
  have hW'_M'Y₁ : W' ⊆ (M' ＼ Y₁).E :=
    subset_sdiff.mpr ⟨sdiff_subset.trans hW_wave.subset_ground_left, hdj_W'_Y₁⟩
  have hW'_M₀ : W' ⊆ (M ／ X₀ ＼ Y₀).E := by
    rw [delete_ground, contract_ground, sdiff_sdiff]
    exact subset_sdiff.mpr ⟨sdiff_subset.trans (hW_sub.trans sdiff_subset),
      disjoint_union_right.mpr ⟨hdj_W'_X₀, hdj_W'_Y₀⟩⟩
  have hM_minor : (M' ＼ Y₁) ↾ W' = (M ／ X₀ ＼ Y₀) ↾ W' := by
    rw [delete_eq_restrict, restrict_restrict_eq _ (by simpa [delete_ground] using hW'_M'Y₁),
      delete_eq_restrict, restrict_restrict_eq _ (by simpa [delete_ground] using hW'_M₀)]
    exact contract_restrict_eq_of_closure_eq hclM hdj_W'_X₁ hdj_W'_X₀
  have hN_minor : (N' ＼ Y₁).contractTo W' = (N ／ X₀ ＼ Y₀).contractTo W' := by
    have hW'_N'Y₁ : W' ⊆ (N' ＼ Y₁).E := by simpa [M', N', hE] using hW'_M'Y₁
    have hW'_N₀ : W' ⊆ (N ／ X₀ ＼ Y₀).E := by simpa [hE] using hW'_M₀
    have hdual_eq : ((N' ＼ Y₁).contractTo W')✶ = ((N ／ X₀ ＼ Y₀).contractTo W')✶ := by
      rw [contractTo_dual_of_subset hW'_N'Y₁, contractTo_dual_of_subset hW'_N₀,
        dual_delete, dual_contract, dual_delete, dual_contract,
        ← N✶.contract_delete_comm hdj_X₁Y₁.symm, ← N✶.contract_delete_comm hdj_X₀Y₀.symm,
        delete_eq_restrict, restrict_restrict_eq _ (by
          rw [← delete_ground, N✶.contract_delete_comm hdj_X₁Y₁.symm, ← dual_contract,
            ← dual_delete]
          simpa [N', contract_ground] using hW'_N'Y₁),
        delete_eq_restrict, restrict_restrict_eq _ (by
          rw [← delete_ground, N✶.contract_delete_comm hdj_X₀Y₀.symm, ← dual_contract,
            ← dual_delete]
          simpa using hW'_N₀)]
      exact contract_restrict_eq_of_closure_eq hclN₁.symm hdj_W'_Y₁ hdj_W'_Y₀
    exact dual_inj.mp hdual_eq
  set M₀ := (M ／ I) ＼ Y₀
  set N₀ := (N ／ I) ＼ Y₀
  have hdj_lastY₀ : Disjoint {xlast} Y₀ :=
    disjoint_singleton_left.mpr fun h ↦ hdj.notMem_of_mem_left hx.end_mem.1 h.2
  have hM₀_eq : M ／ X₀ ＼ Y₀ = M₀ ／ {xlast} := by
    rw [show X₀ = I ∪ {xlast} by ext z; simp [X₀, or_comm], ← M.contract_contract I {xlast},
      (M ／ I).contract_delete_comm hdj_lastY₀]
  have hN₀_eq : N ／ X₀ ＼ Y₀ = N₀ ／ {xlast} := by
    rw [show X₀ = I ∪ {xlast} by ext z; simp [X₀, or_comm], ← N.contract_contract I {xlast},
      (N ／ I).contract_delete_comm hdj_lastY₀]
  have hW'_wave₀ : (M₀ ／ {xlast}).IsWave (N₀ ／ {xlast}) W' := by
    obtain ⟨B, hBM, hBN⟩ := hstep2.1.exists_isBase_indep
    rw [hM_minor, hM₀_eq] at hBM
    rw [hN_minor, hN₀_eq] at hBN
    refine ⟨?_, ?_, B, hBM, hBN⟩
    · rwa [← hM₀_eq]
    · simpa [← hN₀_eq, delete_ground, contract_ground, hE] using hW'_M₀
  have hY₀_loops : ∀ e ∈ Y₀, (M ／ I).IsLoop e := fun e ⟨hepc, _⟩ ↦
    contract_isLoop_iff_mem_closure.mpr (mem_properClosure_iff.mp hepc)
  have hcond₀ :=
    hasStrongWaveCondition_delete_of_loops hI.hasStrongWaveCondition_contract hY₀_loops
  obtain ⟨B, hBM₀, hBN₀⟩ := hcond₀.exists_isBase_of_isWave_contract_singleton hW'_wave₀
  have hB_mem : B ∈ commonBases M' N' W := by
    rw [hstep1.2, hstep2.2]
    exact mem_commonBases_iff.mpr ⟨by rwa [hM_minor, hM₀_eq], by rwa [hN_minor, hN₀_eq]⟩
  obtain ⟨hX₁B_nice, hX₁B_safe⟩ :=
    isNiceFeasible_duallySafe_union_of_mem_commonBases_maxWave hE hX₁_M hX₁_N hX₁_safe hB_mem
  have hBW : B ⊆ W := by simpa using (mem_commonBases_iff.mp hB_mem).1.subset_ground
  exact ⟨B, hB_mem, hX₁B_nice, hX₁B_safe,
    disjoint_of_subset_left (hBW.trans hW_sub) disjoint_sdiff_left⟩

/-- **Lemma 5.4 (`\label{l: aug extend}`, path form)**: for a nice dually safe feasible set `I`
and mixed augmenting path `P`, `symmDiff I P` extends by a common base `B` at `maxWave` to a nice
dually safe feasible set `symmDiff I P ∪ B` with `Disjoint B (symmDiff I P)`. -/
theorem IsMixedAugmentingPath.exists_superset_symmDiff_isNiceFeasible_duallySafe
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E)
    (hsep : N.IsSeparator E₀) (hI : M.IsNiceFeasible N I) (hsafe : IsDuallySafe M N E₁ I)
    {P : Set α} (hP : IsMixedAugmentingPath M N E₀ E₁ I P) :
    ∃ B ∈ commonBases (M ／ symmDiff I P) (N ／ symmDiff I P)
        ((M ／ symmDiff I P).maxWave (N ／ symmDiff I P)),
      M.IsNiceFeasible N (symmDiff I P ∪ B) ∧
        IsDuallySafe M N E₁ (symmDiff I P ∪ B) ∧ Disjoint B (symmDiff I P) := by
  obtain ⟨_, _, hx, rfl⟩ := (isMixedAugmentingPath_def M N E₀ E₁ I P).mp hP
  exact hx.exists_superset_symmDiff_isNiceFeasible_duallySafe hE hdj hun hsep hI hsafe

/-- Coindependence of `properClosure M (symmDiff I (range x))` in `N`. -/
theorem IsMixedAugmentingChain.coindep_properClosure_symmDiff
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E)
    (hsep : N.IsSeparator E₀) (hI : M.IsNiceFeasible N I) (hsafe : IsDuallySafe M N E₁ I)
    {n : ℕ} {x : Fin (2 * n + 1) → α} (hx : IsMixedAugmentingChain M N E₀ E₁ I x) :
    N✶.Indep (properClosure M (symmDiff I (range x))) := by
  obtain ⟨B, -, hX₁B, -, -⟩ :=
    hx.exists_superset_symmDiff_isNiceFeasible_duallySafe hE hdj hun hsep hI hsafe
  exact (coindep_def.mp (coindep_properClosure_of_isFeasible hX₁B.isFeasible)).subset
    (properClosure_subset_of_subset_indep subset_union_left hX₁B.indep_left)

/-- Coindependence of `properClosure M (symmDiff I P)` in `N` for a mixed augmenting path `P`. -/
theorem coindep_properClosure_symmDiff
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E)
    (hsep : N.IsSeparator E₀) (hI : M.IsNiceFeasible N I) (hsafe : IsDuallySafe M N E₁ I)
    {P : Set α} (hP : IsMixedAugmentingPath M N E₀ E₁ I P) :
    N✶.Indep (properClosure M (symmDiff I P)) := by
  obtain ⟨_, _, hx, rfl⟩ := (isMixedAugmentingPath_def M N E₀ E₁ I P).mp hP
  exact hx.coindep_properClosure_symmDiff hE hdj hun hsep hI hsafe

end LemmaAugExtend

/-! ### 6. Persistence of Mixed Exchange Arcs -/

section ArcPersistence

variable {α : Type*} {M N : Matroid α} {E₀ E₁ I J : Set α}

private lemma mixedExchangeArc_symmDiff_aux
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E)
    (hsep : N.IsSeparator E₀) (hI : M.IsNiceFeasible N I) (hsafe : IsDuallySafe M N E₁ I)
    {n : ℕ} {x : Fin (2 * n + 1) → α} (hx : IsMixedAugmentingChain M N E₀ E₁ I x)
    {u v : α} (hu : u ∉ range x)
    (hout : ∀ w, mixedExchangeArc M N E₀ E₁ I u w → w ∉ range x)
    (harc : mixedExchangeArc M N E₀ E₁ I u v) :
    mixedExchangeArc M N E₀ E₁ (symmDiff I (range x)) u v := by
  set P := range x
  set J := symmDiff I P
  have hv_notP : v ∉ P := hout v harc
  obtain ⟨-, hJM, hJN, hclM, -, -, -⟩ :=
    hx.duallySafe_and_indep_and_closures hE hdj hun hsep hI.isFeasible hsafe
  have hIM := hI.indep_left
  have hIN := hI.indep_right
  rw [mixedExchangeArc_def] at harc
  rcases harc with ⟨huM, hucl, hvC⟩ | ⟨huI, hvN, hvcl, huC⟩ | ⟨huI, hucl, hvC⟩
  · have huJ : u ∉ J := fun h ↦ h.elim (fun h1 ↦ huM.2 h1.1) fun h2 ↦ hu h2.1
    have hsub : M.fundCircuit u I \ {u} ⊆ J := fun w ⟨hwC, hwu⟩ ↦ by
      have hwI := (M.fundCircuit_subset_insert u I hwC).resolve_left hwu
      have harc_uw : mixedExchangeArc M N E₀ E₁ I u w :=
        (mixedExchangeArc_iff_of_notMem huM.2).mpr ⟨huM, hucl, hwC, hwu⟩
      exact Or.inl ⟨hwI, hout w harc_uw⟩
    obtain ⟨huclJ, hCeq⟩ :=
      mem_closure_and_fundCircuit_eq_of_sdiff_subset hIM hJM hucl huM.2 hsub
    exact (mixedExchangeArc_iff_of_notMem huJ).mpr ⟨⟨huM.1, huJ⟩, huclJ, hCeq ▸ hvC⟩
  · let l := filterList (fun i : Fin (2 * n + 1) ↦ x i ∈ I ∩ E₀)
    have hodd : ∀ s : Fin l.length, (l.get s : ℕ) < 2 * n := fun s ↦
      odd_ne_last ((hx.mem_iff_odd hE (hun ▸ subset_union_left) _).mp
        (mem_filterList_iff.mp (l.get_mem s)).1)
    have harc_pre := e0Prefix_arc hE hdj hun hIN hsep hx huI hvN hv_notP hvcl huC hout
      l.length le_rfl
    rw [e0Prefix_last_eq hE hdj hun hIN hsep hx l (fun _ ↦ mem_filterList_iff) hodd] at harc_pre
    have hvJ : v ∉ J := fun h ↦ h.elim (fun h1 ↦ hvN.2 h1.1) fun h2 ↦ hv_notP h2.1
    have hvJ₀ : v ∉ J ∩ E₀ := fun h ↦ hvJ h.1
    have hsub_v : N.fundCircuit v (J ∩ E₀) \ {v} ⊆ J := fun _ ⟨hzC, hzv⟩ ↦
      ((N.fundCircuit_subset_insert v (J ∩ E₀) hzC).resolve_left hzv).1
    obtain ⟨hv_clJ, hCeq⟩ :=
      mem_closure_and_fundCircuit_eq_of_sdiff_subset (hJN.inter_right E₀) hJN
        harc_pre.1 hvJ₀ hsub_v
    have huJ : u ∈ J := Or.inl ⟨huI.1, hu⟩
    rw [mixedExchangeArc_iff_of_mem_left hdj huJ huI.2]
    exact ⟨⟨hvN.1, hvJ⟩, hv_clJ, hCeq ▸ harc_pre.2⟩
  · have hYJ_ind : N✶.Indep (properClosure M J ∩ E₁) :=
      (hx.coindep_properClosure_symmDiff hE hdj hun hsep hI hsafe).subset inter_subset_left
    have hYI_ind : N✶.Indep (properClosure M I ∩ E₁) :=
      (coindep_def.mp (coindep_properClosure_of_isFeasible hI.isFeasible)).subset
        inter_subset_left
    have hu_notYI : u ∉ properClosure M I ∩ E₁ := fun h ↦ (mem_properClosure_iff.mp h.1).2 huI.1
    have hsub : N✶.fundCircuit u (properClosure M I ∩ E₁) \ {u} ⊆ properClosure M J ∩ E₁ := by
      intro w ⟨hwC, hwu⟩
      have hwYI := (N✶.fundCircuit_subset_insert u (properClosure M I ∩ E₁) hwC).resolve_left hwu
      have harc_uw : mixedExchangeArc M N E₀ E₁ I u w :=
        (mixedExchangeArc_iff_of_mem_right hdj huI.1 huI.2).mpr ⟨hucl, hwC, hwu⟩
      have hw_notJ : w ∉ J := fun h ↦
        h.elim (fun h1 ↦ (mem_properClosure_iff.mp hwYI.1).2 h1.1) fun h2 ↦ hout w harc_uw h2.1
      have hw_clJ : w ∈ M.closure J := by
        rw [hclM]
        exact M.closure_subset_closure (subset_insert _ _) (mem_properClosure_iff.mp hwYI.1).1
      exact ⟨mem_properClosure_iff.mpr ⟨hw_clJ, hw_notJ⟩, hwYI.2⟩
    obtain ⟨huclJ, hCeq⟩ :=
      mem_closure_and_fundCircuit_eq_of_sdiff_subset hYI_ind hYJ_ind hucl hu_notYI hsub
    rw [mixedExchangeArc_iff_of_mem_right hdj (Or.inl ⟨huI.1, hu⟩) huI.2]
    exact ⟨huclJ, hCeq ▸ hvC⟩

/-- **Lemma 5.5**: if a mixed augmenting chain `x` contains
neither `u` nor any out-neighbour of `u` in `mixedExchangeArc ... I`, then every outgoing arc from
`u` to `v` persists after augmenting `I` along `range x`. -/
theorem mixedExchangeArc_symmDiff_of_disjoint
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E)
    (hsep : N.IsSeparator E₀) (hI : M.IsNiceFeasible N I) (hsafe : IsDuallySafe M N E₁ I)
    {n : ℕ} {x : Fin (2 * n + 1) → α} (hx : IsMixedAugmentingChain M N E₀ E₁ I x)
    {u v : α} (hu : u ∉ range x)
    (hout : ∀ w, mixedExchangeArc M N E₀ E₁ I u w → w ∉ range x)
    (harc : mixedExchangeArc M N E₀ E₁ I u v) :
    mixedExchangeArc M N E₀ E₁ (symmDiff I (range x)) u v :=
  mixedExchangeArc_symmDiff_aux hE hdj hun hsep hI hsafe hx hu hout harc

/-- Path form of `mixedExchangeArc_symmDiff_of_disjoint`. -/
theorem IsMixedAugmentingPath.mixedExchangeArc_symmDiff_of_disjoint
    (hE : M.E = N.E) (hdj : Disjoint E₀ E₁) (hun : E₀ ∪ E₁ = M.E)
    (hsep : N.IsSeparator E₀) (hI : M.IsNiceFeasible N I) (hsafe : IsDuallySafe M N E₁ I)
    {P : Set α} (hP : IsMixedAugmentingPath M N E₀ E₁ I P)
    {u v : α} (hu : u ∉ P)
    (hout : ∀ w, mixedExchangeArc M N E₀ E₁ I u w → w ∉ P)
    (harc : mixedExchangeArc M N E₀ E₁ I u v) :
    mixedExchangeArc M N E₀ E₁ (symmDiff I P) u v := by
  obtain ⟨_, _, hx, rfl⟩ := (isMixedAugmentingPath_def M N E₀ E₁ I P).mp hP
  exact mixedExchangeArc_symmDiff_aux hE hdj hun hsep hI hsafe hx hu hout harc

/-- **Observation 5.6**: mixed exchange arcs persist under common
independent supersets `J ⊇ I` with `N✶.Indep (properClosure M J ∩ E₁)` whenever membership of
the two endpoints `{u, v}` is unchanged. -/
theorem mixedExchangeArc_of_subset (hJM : M.Indep J) (hJN : N.Indep J)
    (hYJ : N✶.Indep (properClosure M J ∩ E₁)) (hIJ : I ⊆ J)
    {u v : α} (hu : u ∈ J ↔ u ∈ I) (hv : v ∈ J ↔ v ∈ I)
    (harc : mixedExchangeArc M N E₀ E₁ I u v) :
    mixedExchangeArc M N E₀ E₁ J u v := by
  have hIM := hJM.subset hIJ
  have hIN := hJN.subset hIJ
  rw [mixedExchangeArc_def] at harc ⊢
  rcases harc with ⟨huM, hucl, hvC⟩ | ⟨huI, hvN, hvcl, huC⟩ | ⟨huI, hucl, hvC⟩
  · have hsub : M.fundCircuit u I \ {u} ⊆ J :=
      ((M.fundCircuit_sdiff_eq_inter huM.2).trans_subset inter_subset_right).trans hIJ
    obtain ⟨huclJ, hCeq⟩ := mem_closure_and_fundCircuit_eq_of_sdiff_subset hIM hJM hucl huM.2 hsub
    exact Or.inl ⟨⟨huM.1, hu.not.mpr huM.2⟩, huclJ, hCeq ▸ hvC⟩
  · have hsub : N.fundCircuit v I \ {v} ⊆ J :=
      ((N.fundCircuit_sdiff_eq_inter hvN.2).trans_subset inter_subset_right).trans hIJ
    obtain ⟨hvclJ, hCeq⟩ := mem_closure_and_fundCircuit_eq_of_sdiff_subset hIN hJN hvcl hvN.2 hsub
    exact Or.inr (Or.inl ⟨⟨hu.mpr huI.1, huI.2⟩, ⟨hvN.1, hv.not.mpr hvN.2⟩, hvclJ, hCeq ▸ huC⟩)
  · have hsub_YI : properClosure M I ∩ E₁ ⊆ properClosure M J ∩ E₁ :=
      inter_subset_inter_left E₁ (properClosure_subset_of_subset_indep hIJ hJM)
    have hYI_ind := hYJ.subset hsub_YI
    have hu_notYI : u ∉ properClosure M I ∩ E₁ := fun h ↦ (mem_properClosure_iff.mp h.1).2 huI.1
    have hsub : N✶.fundCircuit u (properClosure M I ∩ E₁) \ {u} ⊆ properClosure M J ∩ E₁ :=
      ((N✶.fundCircuit_sdiff_eq_inter hu_notYI).trans_subset inter_subset_right).trans hsub_YI
    obtain ⟨huclJ, hCeq⟩ :=
      mem_closure_and_fundCircuit_eq_of_sdiff_subset hYI_ind hYJ hucl hu_notYI hsub
    exact Or.inr (Or.inr ⟨⟨hu.mpr huI.1, huI.2⟩, huclJ, hCeq ▸ hvC⟩)

end ArcPersistence

/-! ### 7. Shortest-Walk Extraction from `ReflTransGen` Reachability -/

section Reachability

variable {α : Type*} {M N : Matroid α} {E₀ E₁ I : Set α}

private def IsMixedWalk (M N : Matroid α) (E₀ E₁ I : Set α) {m : ℕ} (z : Fin (m + 1) → α) :
    Prop :=
  ∀ k : Fin m, mixedExchangeArc M N E₀ E₁ I (z k.castSucc) (z k.succ)

private lemma exists_mixedWalk_of_reflTransGen {a b : α}
    (h : Relation.ReflTransGen (mixedExchangeArc M N E₀ E₁ I) a b) :
    ∃ (m : ℕ) (z : Fin (m + 1) → α),
      z 0 = a ∧ z ⟨m, by omega⟩ = b ∧ IsMixedWalk M N E₀ E₁ I z := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ a, rfl, rfl, fun k ↦ Fin.elim0 k⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, z, hz0, hzm, hwalk⟩ := ih
    let z' : Fin (m + 2) → α := fun i ↦ if hi : (i : ℕ) ≤ m then z ⟨i, by omega⟩ else c
    refine ⟨m + 1, z', by simp [z', hz0], by simp [z'], fun k ↦ ?_⟩
    by_cases hk : (k : ℕ) < m
    · have hc : z' k.castSucc = z (⟨k, hk⟩ : Fin m).castSucc := by simp [z', le_of_lt hk]
      have hs : z' k.succ = z (⟨k, hk⟩ : Fin m).succ := by
        simp [z', show (k : ℕ) + 1 ≤ m by omega]
      rw [hc, hs]; exact hwalk ⟨k, hk⟩
    · have hkeq : (k : ℕ) = m := by omega
      have hc : z' k.castSucc = b := by simp [z', hkeq, hzm]
      have hs : z' k.succ = c := by simp [z', show ¬ ((k : ℕ) + 1 ≤ m) by omega]
      rw [hc, hs]; exact hbc

private def spliceIdx {n d : ℕ} (hd : d ≤ n) (a : ℕ) (t : Fin (2 * (n - d) + 1)) :
    Fin (2 * n + 1) :=
  if (t : ℕ) ≤ a then ⟨t, by omega⟩ else ⟨t + 2 * d, by omega⟩

private lemma spliceIdx_val_of_le {n d : ℕ} (hd : d ≤ n) {a : ℕ} {t : Fin (2 * (n - d) + 1)}
    (ht : (t : ℕ) ≤ a) : (spliceIdx hd a t : ℕ) = t := by
  simp [spliceIdx, ht]

private lemma spliceIdx_val_of_gt {n d : ℕ} (hd : d ≤ n) {a : ℕ} {t : Fin (2 * (n - d) + 1)}
    (ht : a < (t : ℕ)) : (spliceIdx hd a t : ℕ) = t + 2 * d := by
  simp [spliceIdx, Nat.not_le.mpr ht]

/-- **Shortest-Walk Extraction**: if `u₀ ∈ E₀ \ N.closure I` reaches `w ∈ E₀ \ M.closure I` via
`mixedExchangeArc`, then a shortest walk yields an `IsMixedAugmentingChain` starting at `u₀` whose
vertices are all reachable from `u₀`. -/
theorem exists_isMixedAugmentingChain_of_reflTransGen
    (hE : M.E = N.E) (hE₀ : E₀ ⊆ M.E) {u₀ w : α}
    (hu₀ : u₀ ∈ E₀ \ N.closure I) (hw : w ∈ E₀ \ M.closure I)
    (hreach : Relation.ReflTransGen (mixedExchangeArc M N E₀ E₁ I) u₀ w) :
    ∃ (n : ℕ) (x : Fin (2 * n + 1) → α),
      IsMixedAugmentingChain M N E₀ E₁ I x ∧ x 0 = u₀ ∧
        range x ⊆ {z | Relation.ReflTransGen (mixedExchangeArc M N E₀ E₁ I) u₀ z} := by
  classical
  have hu₀_notI : u₀ ∉ I := fun hI ↦ hu₀.2 (N.mem_closure_of_mem' hI (hE ▸ hE₀ hu₀.1))
  have hw_notI : w ∉ I := fun hI ↦ hw.2 (M.mem_closure_of_mem' hI (hE₀ hw.1))
  obtain ⟨m, z, hz0, hzm, hwalk⟩ := exists_mixedWalk_of_reflTransGen hreach
  have hm_even : Even m := by
    rw [← Nat.not_odd_iff_even, ← alternating_mem_iff_odd (hz0.symm ▸ hu₀_notI)
      (fun k ↦ (hwalk k).mem_iff_notMem) ⟨m, by omega⟩, hzm]
    exact hw_notI
  obtain ⟨n₁, hn₁⟩ := hm_even
  have hex : ∃ n : ℕ, ∃ x : Fin (2 * n + 1) → α,
      x 0 = u₀ ∧ x ⟨2 * n, by omega⟩ ∈ E₀ \ M.closure I ∧ IsMixedWalk M N E₀ E₁ I x := by
    have hm_eq : m = 2 * n₁ := by omega
    subst hm_eq; exact ⟨n₁, z, hz0, hzm ▸ hw, hwalk⟩
  let n₀ := Nat.find hex
  obtain ⟨x, hx0, hxlast, hxwalk⟩ := Nat.find_spec hex
  have hx_odd : ∀ i : Fin (2 * n₀ + 1), x i ∈ I ↔ Odd (i : ℕ) :=
    alternating_mem_iff_odd (hx0.symm ▸ hu₀_notI) fun k ↦ (hxwalk k).mem_iff_notMem
  have hx_inj : Function.Injective x := by
    intro a b hab; by_contra hne
    wlog hlt : (a : ℕ) < (b : ℕ) generalizing a b
    · exact this hab.symm (Ne.symm hne) (by omega)
    have hpar : Odd (a : ℕ) ↔ Odd (b : ℕ) := by rw [← hx_odd a, ← hx_odd b, hab]
    have hdiff_even : Even ((b : ℕ) - (a : ℕ)) := by
      by_cases ha_odd : Odd (a : ℕ)
      · obtain ⟨r, hr⟩ := ha_odd; obtain ⟨s, hs⟩ := hpar.mp ⟨r, hr⟩; exact ⟨s - r, by omega⟩
      · obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp ha_odd
        obtain ⟨s, hs⟩ := Nat.not_odd_iff_even.mp (mt hpar.mpr ha_odd)
        exact ⟨s - r, by omega⟩
    obtain ⟨d, hd_eq⟩ := hdiff_even
    have hd_pos : 0 < d := by omega
    have hdn : d ≤ n₀ := by omega
    let idx := spliceIdx hdn (a : ℕ)
    let y : Fin (2 * (n₀ - d) + 1) → α := x ∘ idx
    have hy0 : y 0 = u₀ := by
      have h0 : idx 0 = 0 := Fin.ext (by rw [spliceIdx_val_of_le hdn (Nat.zero_le _)]; rfl)
      simpa [y, h0] using hx0
    have hylast : y ⟨2 * (n₀ - d), by omega⟩ ∈ E₀ \ M.closure I := by
      dsimp only [y, Function.comp_apply]
      by_cases hle : 2 * (n₀ - d) ≤ (a : ℕ)
      · have ha_eq : idx ⟨2 * (n₀ - d), by omega⟩ = a := Fin.ext (by
          rw [spliceIdx_val_of_le hdn (by simp [hle])]; simp; omega)
        have hb_eq : b = ⟨2 * n₀, by omega⟩ := Fin.ext (by simp; omega)
        rw [ha_eq, hab, hb_eq]; exact hxlast
      · have hlast_eq : idx ⟨2 * (n₀ - d), by omega⟩ = ⟨2 * n₀, by omega⟩ := Fin.ext (by
          rw [spliceIdx_val_of_gt hdn (by simp; omega)]; simp; omega)
        rw [hlast_eq]; exact hxlast
    have hywalk : IsMixedWalk M N E₀ E₁ I y := fun k ↦ by
      dsimp only [y, Function.comp_apply]
      by_cases hka : (k : ℕ) < (a : ℕ)
      · have hc : idx k.castSucc = (⟨k, by omega⟩ : Fin (2 * n₀)).castSucc :=
          Fin.ext (by rw [spliceIdx_val_of_le hdn (le_of_lt hka)]; rfl)
        have hs : idx k.succ = (⟨k, by omega⟩ : Fin (2 * n₀)).succ :=
          Fin.ext (by rw [spliceIdx_val_of_le hdn (by simp only [Fin.val_succ]; omega)]; rfl)
        rw [hc, hs]; exact hxwalk ⟨k, by omega⟩
      · by_cases hkeq : (k : ℕ) = (a : ℕ)
        · have hb_lt : (b : ℕ) < 2 * n₀ := by omega
          have hc : idx k.castSucc = a :=
            Fin.ext (by rw [spliceIdx_val_of_le hdn (by simp [hkeq])]; exact hkeq)
          have hs : idx k.succ = (⟨b, hb_lt⟩ : Fin (2 * n₀)).succ := Fin.ext (by
            rw [spliceIdx_val_of_gt hdn (by simp [hkeq])]; simp; omega)
          rw [hc, hs, show x a = x (⟨b, hb_lt⟩ : Fin (2 * n₀)).castSucc from hab]
          exact hxwalk ⟨b, hb_lt⟩
        · have hc : idx k.castSucc = (⟨k + 2 * d, by omega⟩ : Fin (2 * n₀)).castSucc :=
            Fin.ext (by rw [spliceIdx_val_of_gt hdn (by simp; omega)]; rfl)
          have hs : idx k.succ = (⟨k + 2 * d, by omega⟩ : Fin (2 * n₀)).succ := Fin.ext (by
            rw [spliceIdx_val_of_gt hdn (by simp only [Fin.val_succ]; omega)]; simp; omega)
          rw [hc, hs]; exact hxwalk ⟨k + 2 * d, by omega⟩
    exact Nat.find_min hex (show n₀ - d < n₀ by omega) ⟨y, hy0, hylast, hywalk⟩
  have hno_jump : ∀ ⦃i j : Fin (2 * n₀ + 1)⦄, (i : ℕ) + 1 < (j : ℕ) →
      ¬ mixedExchangeArc M N E₀ E₁ I (x i) (x j) := by
    intro i j hij harc
    have hpar : Odd (i : ℕ) ↔ ¬ Odd (j : ℕ) := by
      rw [← hx_odd i, ← hx_odd j]; exact harc.mem_iff_notMem
    have hdiff_odd : Odd ((j : ℕ) - (i : ℕ)) := by
      by_cases hi_odd : Odd (i : ℕ)
      · obtain ⟨a, ha⟩ := hi_odd
        obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp (hpar.mp ⟨a, ha⟩)
        exact ⟨b - a - 1, by omega⟩
      · obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp hi_odd
        have hj_odd : Odd (j : ℕ) := by_contra fun hnot ↦ hi_odd (hpar.mpr hnot)
        obtain ⟨b, hb⟩ := hj_odd
        exact ⟨b - a, by omega⟩
    obtain ⟨d, hd_eq⟩ := hdiff_odd
    have hd_pos : 0 < d := by omega
    have hdn : d ≤ n₀ := by omega
    let idx := spliceIdx hdn (i : ℕ)
    let y : Fin (2 * (n₀ - d) + 1) → α := x ∘ idx
    have hy0 : y 0 = u₀ := by
      have h0 : idx 0 = 0 := Fin.ext (by rw [spliceIdx_val_of_le hdn (Nat.zero_le _)]; rfl)
      simpa [y, h0] using hx0
    have hylast : y ⟨2 * (n₀ - d), by omega⟩ ∈ E₀ \ M.closure I := by
      have hlast_eq : idx ⟨2 * (n₀ - d), by omega⟩ = ⟨2 * n₀, by omega⟩ := Fin.ext (by
        rw [spliceIdx_val_of_gt hdn (by simp; omega)]; simp; omega)
      dsimp only [y, Function.comp_apply]; rw [hlast_eq]; exact hxlast
    have hywalk : IsMixedWalk M N E₀ E₁ I y := fun k ↦ by
      dsimp only [y, Function.comp_apply]
      by_cases hki : (k : ℕ) < (i : ℕ)
      · have hc : idx k.castSucc = (⟨k, by omega⟩ : Fin (2 * n₀)).castSucc :=
          Fin.ext (by rw [spliceIdx_val_of_le hdn (le_of_lt hki)]; rfl)
        have hs : idx k.succ = (⟨k, by omega⟩ : Fin (2 * n₀)).succ :=
          Fin.ext (by rw [spliceIdx_val_of_le hdn (by simp only [Fin.val_succ]; omega)]; rfl)
        rw [hc, hs]; exact hxwalk ⟨k, by omega⟩
      · by_cases hkeq : (k : ℕ) = (i : ℕ)
        · have hc : idx k.castSucc = i :=
            Fin.ext (by rw [spliceIdx_val_of_le hdn (by simp [hkeq])]; exact hkeq)
          have hs : idx k.succ = j := Fin.ext (by
            rw [spliceIdx_val_of_gt hdn (by simp [hkeq])]; simp only [Fin.val_succ]; omega)
          rw [hc, hs]; exact harc
        · have hc : idx k.castSucc = (⟨k + 2 * d, by omega⟩ : Fin (2 * n₀)).castSucc :=
            Fin.ext (by rw [spliceIdx_val_of_gt hdn (by simp; omega)]; rfl)
          have hs : idx k.succ = (⟨k + 2 * d, by omega⟩ : Fin (2 * n₀)).succ := Fin.ext (by
            rw [spliceIdx_val_of_gt hdn (by simp only [Fin.val_succ]; omega)]; simp; omega)
          rw [hc, hs]; exact hxwalk ⟨k + 2 * d, by omega⟩
    exact Nat.find_min hex (show n₀ - d < n₀ by omega) ⟨y, hy0, hylast, hywalk⟩
  have hchain : IsMixedAugmentingChain M N E₀ E₁ I x :=
    (isMixedAugmentingChain_def M N E₀ E₁ I x).mpr
      ⟨hx_inj, hx0.symm ▸ hu₀, hxlast, hxwalk, hno_jump⟩
  have hreach_all : ∀ k : ℕ, (hk : k ≤ 2 * n₀) →
      Relation.ReflTransGen (mixedExchangeArc M N E₀ E₁ I) u₀ (x ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; rw [show (⟨0, by omega⟩ : Fin (2 * n₀ + 1)) = 0 from rfl, hx0]
    | succ k ih => intro hk; exact (ih (by omega)).tail (hxwalk ⟨k, by omega⟩)
  refine ⟨n₀, x, hchain, hx0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact hreach_all k.1 (by omega)

end Reachability

end Papers.arxiv_2103_14881

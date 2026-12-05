module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bin Liu,
"Invariants and dualities of a certain parabolic group",
arXiv:2111.08281 (v1), https://arxiv.org/abs/2111.08281.
Original paper copyright (c) 2021 Bin Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Papers.arxiv_2111_08281.DDHARep

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Multilinear
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Finite-Dimensional DDHA, Levi Schur-Weyl Duality, and Parabolic Schur-Weyl Duality
(`arXiv:2111.08281v1`, §1.4)

This module formalizes the finite-dimensional degenerate double Hecke algebras $D(n,r)$
(`finiteDDHA`) and $D(n,r)_l$ (`finiteDDHALevel`), the internal direct sum decomposition
$D(n,r) = \bigoplus_{l=0}^r D(n,r)_l$ (`eq. (1.16)`), Levi Schur-Weyl duality (Theorem 1.3),
and parabolic Schur-Weyl duality (Theorem 1.4) from Section 1.4 of Bin Liu, *Invariants and
dualities of a certain parabolic group* (`arXiv:2111.08281v1`,
`main.tex`, lines 295–320).

## Main declarations

- `Papers.arxiv_2111_08281.finiteDDHA`,
  `Papers.arxiv_2111_08281.finiteDDHALevel`,
  `Papers.arxiv_2111_08281.directSum_isInternal_finiteDDHALevel`: subalgebras $D(n,r)$ and
  $D(n,r)_l$, and the decomposition $D(n,r) = \bigoplus_{l=0}^r D(n,r)_l$.
- `Papers.arxiv_2111_08281.centralizer_leviSubgroup_eq_finiteDDHA`,
  `Papers.arxiv_2111_08281.centralizer_finiteDDHA_eq_adjoin_leviSubgroup`: Levi Schur-Weyl
  duality (and characteristic-zero specializations).
- `Papers.arxiv_2111_08281.parabolicInvariantsDDHA`,
  `Papers.arxiv_2111_08281.centralizer_parabolicSubgroup_eq_parabolicInvariantsDDHA`:
  unipotent-invariant subalgebra $D(n,r)^V$ and parabolic Schur-Weyl duality (and
  characteristic-zero specialization).

## Source correspondence

- `main.tex` (`arXiv:2111.08281v1`, §1.4 lines 295–320):
  - Eq. `(1.16)` (`\label{sum}`, lines 295–300): `finiteDDHA`, `finiteDDHALevel`,
    `directSum_isInternal_finiteDDHALevel`.
  - Theorem 1.3 (`[BYY, Theorem 4.3]`, lines 304–312, eqs. `(1.17)`–`(1.18)`):
    `centralizer_leviSubgroup_eq_finiteDDHA`,
    `centralizer_finiteDDHA_eq_adjoin_leviSubgroup`.
  - Theorem 1.4 (`\label{A parabolic}`, `[BYY, Theorem 5.3]`, lines 314–320):
    `parabolicInvariantsDDHA`,
    `centralizer_parabolicSubgroup_eq_parabolicInvariantsDDHA`.
-/

@[expose] public section

open scoped _root_.TensorProduct Nat

namespace Papers.arxiv_2111_08281

/-! ### 1. Finite-Dimensional DDHA $D(n,r)$ and Decomposition `(1.16)` -/

section FiniteDDHA

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (r : ℕ)

/-- The finite-dimensional degenerate double Hecke algebra
$D(n,r) := \Xi(\mathcal{H}_r) \le \mathrm{End}_k(\underline{V}^{\otimes r})$. -/
noncomputable def finiteDDHA :
    Subalgebra k (Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) :=
  (ddhaRep k V r).range

/-- The level-$l$ summand $D(n,r)_l := \Xi^{(l)}(\mathcal{H}_r^l)$ inside
$\mathrm{End}_k(\underline{V}^{\otimes r})$ for $l \le r$. -/
noncomputable def finiteDDHALevel {r l : ℕ} (hl : l ≤ r) :
    NonUnitalSubalgebra k (Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) :=
  (levelDDHANonUnitalRep k V hl).range

variable {k V r}

/-- Every slot projection `setProj k V r I` belongs to `finiteDDHA k V r`. -/
theorem setProj_mem_finiteDDHA (I : Finset (Fin r)) :
    setProj k V r I ∈ finiteDDHA k V r := by
  let l : Fin (r + 1) := ⟨I.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ I)⟩
  let τ : Equiv.Perm (Fin r) :=
    shiftPerm (firstFinset r l.1) I (card_firstFinset_of_le (Nat.lt_succ_iff.mp l.2)) rfl
  refine ⟨DDHA.permHom τ * DDHA.x l 1 * DDHA.permHom τ⁻¹, ?_⟩
  rw [map_mul, map_mul]
  change ddhaRep k V r (DDHA.permHom τ) *
    (ddhaRep k V r (DDHA.x l 1) * ddhaRep k V r (DDHA.permHom τ⁻¹)) = setProj k V r I
  rw [ddhaRep_permHom, ddhaRep_x, subsetPermOp_one, ddhaRep_permHom, ← mul_assoc,
    psiRep_mul_setProj, map_shiftPerm, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- Every level projection `levelProj k V r l` belongs to `finiteDDHA k V r`. -/
theorem levelProj_mem_finiteDDHA (l : ℕ) :
    levelProj k V r l ∈ finiteDDHA k V r := by
  rw [levelProj_def]
  exact Subalgebra.sum_mem _ fun I _ ↦ setProj_mem_finiteDDHA I

/-- For $l \le r$, `levelProj k V r l` belongs to `finiteDDHALevel k V hl`. -/
theorem levelProj_mem_finiteDDHALevel {l : ℕ} (hl : l ≤ r) :
    levelProj k V r l ∈ finiteDDHALevel k V hl :=
  ⟨1, levelDDHANonUnitalRep_one hl⟩

/-- Every permutation operator `psiRep k V r σ` belongs to `finiteDDHA k V r`. -/
theorem psiRep_mem_finiteDDHA (σ : Equiv.Perm (Fin r)) :
    psiRep k V r σ ∈ finiteDDHA k V r :=
  ⟨DDHA.permHom σ, ddhaRep_permHom σ⟩

/-- The group-algebra image `k[Ψ(S_r)]` is contained in `finiteDDHA k V r`. -/
theorem psiRep_asAlgebraHom_range_le_finiteDDHA :
    (psiRep k V r).asAlgebraHom.range ≤ finiteDDHA k V r := by
  rintro _ ⟨a, rfl⟩
  rw [← ddhaRep_comp_symGroupHom]
  exact ⟨DDHA.symGroupHom a, rfl⟩

/-- Every level summand `finiteDDHALevel k V hl` is contained in `finiteDDHA k V r`. -/
theorem finiteDDHALevel_toSubmodule_le_finiteDDHA {l : ℕ} (hl : l ≤ r) :
    (finiteDDHALevel k V hl).toSubmodule ≤ (finiteDDHA k V r).toSubmodule := by
  rintro _ ⟨z, rfl⟩
  change levelDDHANonUnitalRep k V hl z ∈ finiteDDHA k V r
  have hz : z ∈ Algebra.adjoin k (Set.range (LevelDDHA.s : Fin (r - 1) → LevelDDHA k r l) ∪
      Set.range (LevelDDHA.x : Equiv.Perm (Fin l) → LevelDDHA k r l)) := by
    rw [LevelDDHA.adjoin_range_s_union_range_x]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩ | ⟨σ, rfl⟩
    · rw [levelDDHANonUnitalRep_s]
      exact Subalgebra.mul_mem _ (psiRep_mem_finiteDDHA _) (levelProj_mem_finiteDDHA l)
    · rw [levelDDHANonUnitalRep_x]
      let lf : Fin (r + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
      have hx : subsetPermOp k V (firstFinset r l) (card_firstFinset_of_le hl) σ =
          ddhaRep k V r (DDHA.x lf σ) := (ddhaRep_x lf σ).symm
      rw [hx]
      exact ⟨DDHA.x lf σ, rfl⟩
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, levelDDHANonUnitalRep_one]
    exact Subalgebra.smul_mem _ (levelProj_mem_finiteDDHA l) c
  | add _ _ _ _ ha hb =>
    rw [map_add]
    exact Subalgebra.add_mem _ ha hb
  | mul _ _ _ _ ha hb =>
    rw [map_mul (levelDDHANonUnitalRep k V hl)]
    exact Subalgebra.mul_mem _ ha hb

/-- The level summands `finiteDDHALevel` are linearly independent in `Module.End k`. -/
theorem iSupIndep_finiteDDHALevel :
    iSupIndep fun l : Fin (r + 1) ↦
      (finiteDDHALevel k V (Nat.lt_succ_iff.mp l.2)).toSubmodule := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv h0 m hm
  have hm0 := congrArg (fun f ↦ levelProj k V r m.1 * f) h0
  rw [mul_zero, Finset.mul_sum] at hm0
  have hterm : ∀ l ∈ s,
      levelProj k V r m.1 * v l = if l = m then v m else 0 := fun l hl ↦ by
    obtain ⟨z, hz⟩ := hv l hl
    rw [← hz]
    by_cases hlm : l = m
    · subst hlm
      rw [ite_eq_left rfl, ← hz]
      exact levelProj_mul_levelDDHANonUnitalRep z
    · simp only [hlm, ite_false]
      exact levelProj_mul_levelDDHANonUnitalRep_of_ne (fun heq ↦ hlm (Fin.ext heq.symm)) z
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hm] at hm0
  exact hm0

private lemma ddhaRep_mul_levelProj_mem_finiteDDHALevel (a : DDHA k r) (l : Fin (r + 1)) :
    ddhaRep k V r a * levelProj k V r l.1 ∈
      finiteDDHALevel k V (Nat.lt_succ_iff.mp l.2) := by
  have ha : a ∈ Algebra.adjoin k (Set.range (DDHA.s : Fin (r - 1) → DDHA k r) ∪
      {w : DDHA k r | ∃ (m : Fin (r + 1)) (σ : Equiv.Perm (Fin m.1)), DDHA.x m σ = w}) := by
    rw [DDHA.adjoin_s_union_x]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩ | ⟨m, σ, rfl⟩
    · rw [ddhaRep_s]
      exact ⟨LevelDDHA.s i, levelDDHANonUnitalRep_s (Nat.lt_succ_iff.mp l.2) i⟩
    · by_cases hml : m = l
      · subst m
        rw [ddhaRep_x, subsetPermOp_mul_levelProj]
        exact ⟨LevelDDHA.x σ, levelDDHANonUnitalRep_x (Nat.lt_succ_iff.mp l.2) σ⟩
      · rw [ddhaRep_x, subsetPermOp_mul_levelProj_of_ne _ _ (fun h ↦ hml (Fin.ext h.symm))]
        exact zero_mem _
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem (finiteDDHALevel k V (Nat.lt_succ_iff.mp l.2)).toSubmodule c
      (levelProj_mem_finiteDDHALevel (Nat.lt_succ_iff.mp l.2))
  | add x y _ _ hx hy =>
    rw [map_add, add_mul]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    have hmul : ddhaRep k V r (x * y) * levelProj k V r l.1 =
        (ddhaRep k V r x * levelProj k V r l.1) * (ddhaRep k V r y * levelProj k V r l.1) := by
      calc ddhaRep k V r (x * y) * levelProj k V r l.1
          = ddhaRep k V r x * (ddhaRep k V r y * (levelProj k V r l.1 * levelProj k V r l.1)) := by
              rw [map_mul, levelProj_mul_self, mul_assoc]
        _ = ddhaRep k V r x * ((ddhaRep k V r y * levelProj k V r l.1) * levelProj k V r l.1) := by
              rw [mul_assoc (ddhaRep k V r y)]
        _ = ddhaRep k V r x * ((levelProj k V r l.1 * ddhaRep k V r y) * levelProj k V r l.1) := by
              rw [(commute_ddhaRep_levelProj y l.1).eq]
        _ = (ddhaRep k V r x * levelProj k V r l.1) * (ddhaRep k V r y * levelProj k V r l.1) := by
              simp only [mul_assoc]
    rw [hmul]
    exact mul_mem hx hy

/-- As a submodule, `finiteDDHA k V r` equals the supremum of all `finiteDDHALevel`. -/
theorem iSup_finiteDDHALevel_eq_finiteDDHA :
    (⨆ l : Fin (r + 1), (finiteDDHALevel k V (Nat.lt_succ_iff.mp l.2)).toSubmodule) =
      (finiteDDHA k V r).toSubmodule := by
  refine le_antisymm (iSup_le fun l ↦ finiteDDHALevel_toSubmodule_le_finiteDDHA _) ?_
  rintro _ ⟨a, rfl⟩
  change ddhaRep k V r a ∈ ⨆ l : Fin (r + 1),
    (finiteDDHALevel k V (Nat.lt_succ_iff.mp l.2)).toSubmodule
  have hsum : ddhaRep k V r a = ∑ l : Fin (r + 1), ddhaRep k V r a * levelProj k V r l.1 := by
    rw [← Finset.mul_sum, sum_levelProj_fin, mul_one]
  rw [hsum]
  exact Submodule.sum_mem _ fun l _ ↦
    Submodule.mem_iSup_of_mem l (ddhaRep_mul_levelProj_mem_finiteDDHALevel a l)

/-- Equation `(1.16)` (`\label{sum}`): internal direct-sum decomposition
$D(n,r) = \bigoplus_{l=0}^r D(n,r)_l$. -/
theorem directSum_isInternal_finiteDDHALevel :
    DirectSum.IsInternal fun l : Fin (r + 1) ↦
      (finiteDDHALevel k V (Nat.lt_succ_iff.mp l.2)).toSubmodule.comap
        (finiteDDHA k V r).toSubmodule.subtype := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv h0 m hm
    apply Subtype.ext
    have h0' := congrArg Subtype.val h0
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero] at h0'
    have hind2 := iSupIndep_finiteDDHALevel (k := k) (V := V) (r := r)
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hind2
    exact hind2 s (fun l ↦ (v l : _)) (fun l hl ↦ hv l hl) h0' m hm
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    obtain ⟨a, ha⟩ := hx
    let comp : Fin (r + 1) → (finiteDDHA k V r).toSubmodule := fun l ↦
      ⟨ddhaRep k V r a * levelProj k V r l.1,
        Subalgebra.mul_mem _ ⟨a, rfl⟩ (levelProj_mem_finiteDDHA l.1)⟩
    have hsum : (⟨x, ⟨a, ha⟩⟩ : (finiteDDHA k V r).toSubmodule) = ∑ l : Fin (r + 1), comp l := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact ha.symm.trans (by rw [← Finset.mul_sum, sum_levelProj_fin, mul_one] :
        ddhaRep k V r a = ∑ l : Fin (r + 1), ddhaRep k V r a * levelProj k V r l.1)
    rw [hsum]
    refine Submodule.sum_mem _ fun l _ ↦ Submodule.mem_iSup_of_mem l ?_
    exact ddhaRep_mul_levelProj_mem_finiteDDHALevel a l

end FiniteDDHA

/-! ### 2. Levi Schur–Weyl Duality (Theorem 1.3) and Parabolic Schur–Weyl Duality (Theorem 1.4) -/

section CommRingHalf

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {r : ℕ}

/-- Every element of `finiteDDHA k V r` commutes with the Levi action
`phiRep k V r '' (leviSubgroup k V)`. -/
theorem finiteDDHA_le_centralizer_leviSubgroup :
    finiteDDHA k V r ≤
      Subalgebra.centralizer k (phiRep k V r '' (leviSubgroup k V : Set _)) := by
  rintro _ ⟨a, rfl⟩
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨ψ, hψ, rfl⟩
  obtain ⟨g, c, rfl⟩ := (mem_leviSubgroup_iff k V).mp hψ
  rw [map_mul]
  have ha : a ∈ Algebra.adjoin k (Set.range (DDHA.s : Fin (r - 1) → DDHA k r) ∪
      {w : DDHA k r | ∃ (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)), DDHA.x l σ = w}) := by
    rw [DDHA.adjoin_s_union_x]; trivial
  have hgl : Commute (ddhaRep k V r a) (phiRep k V r (glEmbed k V g)) := by
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩ | ⟨l, σ, rfl⟩
      · rw [ddhaRep_s]
        exact commute_permTensorRep_glTensorPowerRep k (EnhancedSpace k V) r _ (glEmbed k V g)
      · rw [ddhaRep_x]; exact (commute_phiRep_glEmbed_subsetPermOp _ _ _ _).symm
    | algebraMap d =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      exact Commute.smul_left (Commute.one_left _) d
    | add _ _ _ _ hx hy => rw [map_add]; exact hx.add_left hy
    | mul _ _ _ _ hx hy => rw [map_mul]; exact hx.mul_left hy
  have hgm : Commute (ddhaRep k V r a) (phiRep k V r (gmEmbed k V c)) := by
    clear hgl
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩ | ⟨l, σ, rfl⟩
      · rw [ddhaRep_s]
        exact commute_permTensorRep_glTensorPowerRep k (EnhancedSpace k V) r _ (gmEmbed k V c)
      · rw [ddhaRep_x]; exact (commute_phiRep_gmEmbed_subsetPermOp _ _ _ _).symm
    | algebraMap d =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      exact Commute.smul_left (Commute.one_left _) d
    | add _ _ _ _ hx hy => rw [map_add]; exact hx.add_left hy
    | mul _ _ _ _ hx hy => rw [map_mul]; exact hx.mul_left hy
  exact (hgl.mul_right hgm).symm

end CommRingHalf

section MultilinearSlot

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {r : ℕ}

private noncomputable def multilinearOnSetSlot {l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (f : Fin l → (V →ₗ[k] V)) (i : Fin r) : EnhancedSpace k V →ₗ[k] EnhancedSpace k V :=
  if hi : i ∈ I then
    (ofVec k V).comp ((f ((I.orderIsoOfFin hI).symm ⟨i, hi⟩)).comp (vecLinear k V))
  else projEta k V

private lemma multilinearOnSetSlot_mem {l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (f : Fin l → (V →ₗ[k] V)) {i : Fin r} (hi : i ∈ I) :
    multilinearOnSetSlot I hI f i =
      (ofVec k V).comp ((f ((I.orderIsoOfFin hI).symm ⟨i, hi⟩)).comp (vecLinear k V)) :=
  dite_eq_left hi

private lemma multilinearOnSetSlot_notMem {l : ℕ} (I : Finset (Fin r)) (hI : I.card = l)
    (f : Fin l → (V →ₗ[k] V)) {i : Fin r} (hi : i ∉ I) :
    multilinearOnSetSlot I hI f i = projEta k V :=
  dite_eq_right hi

private lemma multilinearOnSetSlot_update {l : ℕ} [DecidableEq (Fin l)] [DecidableEq (Fin r)]
    (I : Finset (Fin r)) (hI : I.card = l) (f : Fin l → (V →ₗ[k] V)) (j : Fin l)
    (g : V →ₗ[k] V) (x : Fin r → EnhancedSpace k V) (i : Fin r) :
    multilinearOnSetSlot I hI (Function.update f j g) i (x i) =
      Function.update (fun m ↦ multilinearOnSetSlot I hI f m (x m)) (I.orderEmbOfFin hI j)
        (((ofVec k V).comp (g.comp (vecLinear k V))) (x (I.orderEmbOfFin hI j))) i := by
  by_cases hii₀ : i = I.orderEmbOfFin hI j
  · subst hii₀
    have hi₀ : I.orderEmbOfFin hI j ∈ I := I.orderEmbOfFin_mem hI j
    have hsymm : (I.orderIsoOfFin hI).symm ⟨I.orderEmbOfFin hI j, hi₀⟩ = j :=
      (I.orderIsoOfFin hI).symm_apply_apply j
    rw [multilinearOnSetSlot_mem I hI _ hi₀, hsymm, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hii₀]
    by_cases hi : i ∈ I
    · have hne : (I.orderIsoOfFin hI).symm ⟨i, hi⟩ ≠ j := fun h ↦ by
        have := congrArg (fun a ↦ (I.orderIsoOfFin hI a : Fin r)) h
        rw [(I.orderIsoOfFin hI).apply_symm_apply, Finset.coe_orderIsoOfFin_apply] at this
        exact hii₀ this
      rw [multilinearOnSetSlot_mem I hI _ hi, multilinearOnSetSlot_mem I hI _ hi,
        Function.update_of_ne hne]
    · rw [multilinearOnSetSlot_notMem I hI _ hi, multilinearOnSetSlot_notMem I hI _ hi]

private noncomputable def multilinearOnSet {l : ℕ} (I : Finset (Fin r)) (hI : I.card = l) :
    MultilinearMap (RingHom.id k) (fun _ : Fin l ↦ (V →ₗ[k] V))
      (Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) where
  toFun f := PiTensorProduct.map (multilinearOnSetSlot I hI f)
  map_update_add' := fun f j g₁ g₂ ↦ by
    classical
    ext x
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.add_apply]
    have hfun : ∀ g : V →ₗ[k] V,
        (fun i ↦ multilinearOnSetSlot I hI (Function.update f j g) i (x i)) =
          Function.update (fun m ↦ multilinearOnSetSlot I hI f m (x m)) (I.orderEmbOfFin hI j)
            (((ofVec k V).comp (g.comp (vecLinear k V))) (x (I.orderEmbOfFin hI j))) :=
      fun g ↦ funext (multilinearOnSetSlot_update I hI f j g x)
    rw [hfun (g₁ + g₂), hfun g₁, hfun g₂]
    have hupd : ((ofVec k V).comp ((g₁ + g₂).comp (vecLinear k V)))
          (x (I.orderEmbOfFin hI j)) =
        ((ofVec k V).comp (g₁.comp (vecLinear k V))) (x (I.orderEmbOfFin hI j)) +
          ((ofVec k V).comp (g₂.comp (vecLinear k V))) (x (I.orderEmbOfFin hI j)) := by
      ext <;> simp
    rw [hupd, MultilinearMap.map_update_add]
  map_update_smul' := fun f j c g ↦ by
    classical
    ext x
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.smul_apply]
    have hfun : ∀ g' : V →ₗ[k] V,
        (fun i ↦ multilinearOnSetSlot I hI (Function.update f j g') i (x i)) =
          Function.update (fun m ↦ multilinearOnSetSlot I hI f m (x m)) (I.orderEmbOfFin hI j)
            (((ofVec k V).comp (g'.comp (vecLinear k V))) (x (I.orderEmbOfFin hI j))) :=
      fun g' ↦ funext (multilinearOnSetSlot_update I hI f j g' x)
    rw [hfun (c • g), hfun g]
    have hupd : ((ofVec k V).comp ((c • g).comp (vecLinear k V)))
          (x (I.orderEmbOfFin hI j)) =
        c • (((ofVec k V).comp (g.comp (vecLinear k V))) (x (I.orderEmbOfFin hI j))) := by
      ext <;> simp
    rw [hupd, MultilinearMap.map_update_smul]

private lemma multilinearOnSet_const (l : ℕ) (I : Finset (Fin r)) (hI : I.card = l)
    (f : EnhancedSpace k V →ₗ[k] EnhancedSpace k V) :
    setProj k V r I * PiTensorProduct.map (fun _ : Fin r ↦ f) * setProj k V r I =
      ((f (eta k V)).etaCoeff ^ (r - l)) •
        multilinearOnSet I hI
          (fun _ : Fin l ↦ (vecLinear k V).comp (f.comp (ofVec k V))) := by
  classical
  ext x
  simp only [LinearMap.compMultilinearMap_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    setProj_tprod, PiTensorProduct.map_tprod, multilinearOnSet, MultilinearMap.coe_mk]
  have hslot : ∀ i : Fin r,
      (if i ∈ I then projVec k V
        (f (if i ∈ I then projVec k V (x i) else projEta k V (x i)))
      else projEta k V
        (f (if i ∈ I then projVec k V (x i) else projEta k V (x i)))) =
      (if i ∈ I then (1 : k) else (f (eta k V)).etaCoeff) •
        multilinearOnSetSlot I hI (fun _ ↦ (vecLinear k V).comp (f.comp (ofVec k V))) i (x i) :=
    fun i ↦ by
      by_cases hi : i ∈ I
      · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, one_smul,
          multilinearOnSetSlot_mem I hI _ hi, LinearMap.comp_apply, LinearMap.comp_apply,
          vecLinear_apply]
        have hpv : projVec k V (x i) = ofVec k V (x i).vec := by
          ext <;> simp
        rw [hpv]
        ext <;> simp
      · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi,
          multilinearOnSetSlot_notMem I hI _ hi]
        have hproj : projEta k V (x i) = (x i).etaCoeff • eta k V := by
          ext <;> simp
        rw [hproj, map_smul, map_smul]
        ext <;> simp [mul_comm]
  conv_lhs => arg 2; ext i; rw [hslot i]
  rw [(PiTensorProduct.tprod k).map_smul_univ]
  congr 1
  simp_rw [RingHom.id_apply]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hcompl : Finset.univ.filter (fun i : Fin r ↦ i ∉ I) = Finset.univ \ I := by ext i; simp
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
    Fintype.card_fin, hI]

private lemma multilinearOnSet_gl (l : ℕ) (I : Finset (Fin r)) (hI : I.card = l)
    (g : LinearMap.GeneralLinearGroup k V) :
    multilinearOnSet I hI (fun _ : Fin l ↦ (g : V →ₗ[k] V)) =
      phiRep k V r (glEmbed k V g) * setProj k V r I := by
  classical
  ext x
  simp only [LinearMap.compMultilinearMap_apply, mul_apply_eq_comp, multilinearOnSet,
    MultilinearMap.coe_mk, setProj_tprod, glTensorPowerRep_apply, PiTensorProduct.map_tprod]
  congr 1; funext i
  by_cases hi : i ∈ I
  · rw [multilinearOnSetSlot_mem I hI _ hi, ite_eq_left hi, LinearMap.comp_apply,
      LinearMap.comp_apply, vecLinear_apply]
    ext <;> simp
  · rw [multilinearOnSetSlot_notMem I hI _ hi, ite_eq_right hi]
    ext <;> simp

end MultilinearSlot

section InfiniteField

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {r : ℕ}

private lemma exists_unit_pow_injOn_fin [Infinite k] (r : ℕ) :
    ∃ c : kˣ,
      Set.InjOn (fun m : Fin (r + 1) ↦ (c : k) ^ (r - m.1))
        (Finset.univ : Finset (Fin (r + 1))) := by
  classical
  let bad : Finset k :=
    insert (0 : k) ((Finset.Icc 1 r).biUnion fun d ↦
      (Polynomial.X ^ d - 1 : Polynomial k).roots.toFinset)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset bad
  have hx0 : x ≠ 0 := fun h ↦ hx (by simp [bad, h])
  let c : kˣ := Units.mk0 x hx0
  refine ⟨c, fun m₁ _ m₂ _ heq ↦ ?_⟩
  dsimp only at heq
  have hne_one : ∀ d : ℕ, 1 ≤ d → d ≤ r → (c : k) ^ d ≠ 1 := by
    intro d hd1 hdr hpow
    have hpoly : (Polynomial.X ^ d - (1 : Polynomial k)) ≠ 0 := by
      simpa only [map_one] using Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < d) (1 : k)
    have hroot : (Polynomial.X ^ d - (1 : Polynomial k)).IsRoot x := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      exact sub_eq_zero.mpr (by simpa [c] using hpow)
    have hmem : x ∈ (Polynomial.X ^ d - (1 : Polynomial k)).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpoly).mpr hroot)
    exact hx (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨d, Finset.mem_Icc.mpr ⟨hd1, hdr⟩, hmem⟩))
  have hm1 : m₁.1 ≤ r := Nat.lt_succ_iff.mp m₁.2
  have hm2 : m₂.1 ≤ r := Nat.lt_succ_iff.mp m₂.2
  have hsub : r - m₁.1 = r - m₂.1 := by
    rcases le_or_gt (r - m₁.1) (r - m₂.1) with hle | hlt
    · by_contra hne
      have hd1 : 1 ≤ (r - m₂.1) - (r - m₁.1) := by omega
      have hdr : (r - m₂.1) - (r - m₁.1) ≤ r := by omega
      have hmul : (c : k) ^ ((r - m₂.1) - (r - m₁.1)) * (c : k) ^ (r - m₁.1) =
          (c : k) ^ (r - m₂.1) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [← heq] at hmul
      have hpow1 : (c : k) ^ ((r - m₂.1) - (r - m₁.1)) = 1 :=
        mul_right_cancel₀ (pow_ne_zero _ c.ne_zero) (by simpa only [one_mul] using hmul)
      exact hne_one _ hd1 hdr hpow1
    · by_contra hne
      have hd1 : 1 ≤ (r - m₁.1) - (r - m₂.1) := by omega
      have hdr : (r - m₁.1) - (r - m₂.1) ≤ r := by omega
      have hmul : (c : k) ^ ((r - m₁.1) - (r - m₂.1)) * (c : k) ^ (r - m₂.1) =
          (c : k) ^ (r - m₁.1) := by
        rw [← pow_add, Nat.sub_add_cancel hlt.le]
      rw [heq] at hmul
      have hpow1 : (c : k) ^ ((r - m₁.1) - (r - m₂.1)) = 1 :=
        mul_right_cancel₀ (pow_ne_zero _ c.ne_zero) (by simpa only [one_mul] using hmul)
      exact hne_one _ hd1 hdr hpow1
  exact Fin.ext (by omega)

private lemma pow_phiRep_gmEmbed_mul_levelProj (c : kˣ) (n : ℕ) (m : Fin (r + 1)) :
    phiRep k V r (gmEmbed k V c) ^ n * levelProj k V r m.1 =
      (((c : k) ^ (r - m.1)) ^ n) • levelProj k V r m.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, phiRep_gmEmbed_mul_levelProj, mul_smul_comm, ih, smul_smul,
      ← pow_succ']

private lemma aeval_phiRep_gmEmbed_mul_levelProj (c : kˣ) (p : Polynomial k) (m : Fin (r + 1)) :
    Polynomial.aeval (phiRep k V r (gmEmbed k V c)) p * levelProj k V r m.1 =
      p.eval ((c : k) ^ (r - m.1)) • levelProj k V r m.1 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum]
  simp only [Polynomial.sum_def, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc,
    pow_phiRep_gmEmbed_mul_levelProj, smul_smul]

/-- Every level projection `levelProj k V r l` lies in the subalgebra generated by `gmEmbed`. -/
theorem levelProj_mem_adjoin_gmEmbed [Infinite k] (l : ℕ) :
    levelProj k V r l ∈
      Algebra.adjoin k (Set.range fun c : kˣ ↦ phiRep k V r (gmEmbed k V c)) := by
  classical
  by_cases hl : l ≤ r
  · obtain ⟨c, hc⟩ := exists_unit_pow_injOn_fin (k := k) r
    let v : Fin (r + 1) → k := fun m ↦ (c : k) ^ (r - m.1)
    let lfin : Fin (r + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
    let p : Polynomial k := Lagrange.basis Finset.univ v lfin
    have hact : Polynomial.aeval (phiRep k V r (gmEmbed k V c)) p = levelProj k V r l := by
      calc Polynomial.aeval (phiRep k V r (gmEmbed k V c)) p
          = Polynomial.aeval (phiRep k V r (gmEmbed k V c)) p *
              ∑ m : Fin (r + 1), levelProj k V r m.1 := by rw [sum_levelProj_fin, mul_one]
        _ = ∑ m : Fin (r + 1),
              Polynomial.aeval (phiRep k V r (gmEmbed k V c)) p * levelProj k V r m.1 := by
            rw [Finset.mul_sum]
        _ = ∑ m : Fin (r + 1), p.eval (v m) • levelProj k V r m.1 := by
            refine Finset.sum_congr rfl fun m _ ↦ aeval_phiRep_gmEmbed_mul_levelProj c p m
        _ = ∑ m : Fin (r + 1), (if m = lfin then (1 : k) else 0) • levelProj k V r m.1 := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            by_cases hm : m = lfin
            · rw [hm, ite_eq_left rfl, show p.eval (v lfin) = 1 from
                Lagrange.eval_basis_self hc (Finset.mem_univ _)]
            · rw [ite_eq_right hm, show p.eval (v m) = 0 from
                Lagrange.eval_basis_of_ne (Ne.symm hm) (Finset.mem_univ _)]
        _ = levelProj k V r l := by
            simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            rfl
    rw [← hact]
    have hp : Polynomial.aeval (phiRep k V r (gmEmbed k V c)) p ∈
        Algebra.adjoin k ({phiRep k V r (gmEmbed k V c)} :
          Set (Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V))) := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩
    refine Algebra.adjoin_mono (fun y hy ↦ ?_) hp
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨c, rfl⟩
  · have hzero : levelProj k V r l = 0 := by
      rw [levelProj_def]
      refine Finset.sum_eq_zero fun I hI ↦ ?_
      exfalso
      have hcard := (Finset.mem_powersetCard.mp hI).2
      have hle : I.card ≤ r := by simpa using Finset.card_le_univ I
      omega
    rw [hzero]
    exact Subalgebra.zero_mem _

/-- Every level projection `levelProj k V r l` lies in the subalgebra generated by
`leviSubgroup`. -/
theorem levelProj_mem_adjoin_leviSubgroup [Infinite k] (l : ℕ) :
    levelProj k V r l ∈
      Algebra.adjoin k (phiRep k V r '' (leviSubgroup k V : Set _)) := by
  refine Algebra.adjoin_mono ?_ (levelProj_mem_adjoin_gmEmbed l)
  rintro _ ⟨c, rfl⟩
  exact ⟨gmEmbed k V c, (mem_leviSubgroup_iff k V).mpr ⟨1, c, by simp⟩, rfl⟩

section DoubleCentralizer

/-- Levi Schur-Weyl duality (centralizer of the Levi subgroup): over an infinite field $k$ with
$(r!) \neq 0$ and finite-dimensional $V$,
$\mathrm{End}_{\mathrm{GL}(V) \times \mathbf{G}_m}(\underline{V}^{\otimes r}) = D(n,r)$. -/
theorem centralizer_leviSubgroup_eq_finiteDDHA
    [Infinite k] [FiniteDimensional k V] [NeZero (r ! : k)] :
    Subalgebra.centralizer k (phiRep k V r '' (leviSubgroup k V : Set _)) = finiteDDHA k V r := by
  refine le_antisymm ?_ finiteDDHA_le_centralizer_leviSubgroup
  intro T hT
  rw [Subalgebra.mem_centralizer_iff] at hT
  have hT_gl : ∀ g : LinearMap.GeneralLinearGroup k V,
      Commute T (phiRep k V r (glEmbed k V g)) := fun g ↦
    (hT _ ⟨glEmbed k V g, (mem_leviSubgroup_iff k V).mpr ⟨g, 1, by simp⟩, rfl⟩).symm
  have hT_gm : ∀ c : kˣ, Commute T (phiRep k V r (gmEmbed k V c)) := fun c ↦
    (hT _ ⟨gmEmbed k V c, (mem_leviSubgroup_iff k V).mpr ⟨1, c, by simp⟩, rfl⟩).symm
  have hcomm_adj : ∀ A,
      A ∈ Algebra.adjoin k (Set.range fun c : kˣ ↦ phiRep k V r (gmEmbed k V c)) →
        Commute T A := fun A hA ↦ by
    induction hA using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨c, rfl⟩ := hy; exact hT_gm c
    | algebraMap a => exact (Algebra.commutes a T).symm
    | add _ _ _ _ ha hb => exact ha.add_right hb
    | mul _ _ _ _ ha hb => exact ha.mul_right hb
  have hT_level : ∀ l : Fin (r + 1), Commute T (levelProj k V r l.1) := fun l ↦
    hcomm_adj _ (levelProj_mem_adjoin_gmEmbed l.1)
  have hsum : T = ∑ l : Fin (r + 1), levelProj k V r l.1 * T * levelProj k V r l.1 := by
    calc T = ∑ l : Fin (r + 1), T * levelProj k V r l.1 := by
          rw [← Finset.mul_sum, sum_levelProj_fin, mul_one]
      _ = ∑ l : Fin (r + 1), levelProj k V r l.1 * T * levelProj k V r l.1 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← (hT_level l).eq, mul_assoc, levelProj_mul_self]
  rw [hsum]
  refine Subalgebra.sum_mem _ fun l _ ↦ ?_
  rw [levelProj_def, Finset.sum_mul, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun I hI ↦ ?_
  rw [Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun J hJ ↦ ?_
  have hIcard : I.card = l.1 := (Finset.mem_powersetCard.mp hI).2
  have hJcard : J.card = l.1 := (Finset.mem_powersetCard.mp hJ).2
  have hl : l.1 ≤ r := Nat.lt_succ_iff.mp l.2
  let I₀ : Finset (Fin r) := firstFinset r l.1
  have hI₀card : I₀.card = l.1 := card_firstFinset_of_le hl
  let τI : Equiv.Perm (Fin r) := shiftPerm I₀ I hI₀card hIcard
  let τJ : Equiv.Perm (Fin r) := shiftPerm I₀ J hI₀card hJcard
  let S : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V) :=
    psiRep k V r τI⁻¹ * (setProj k V r I * T * setProj k V r J) * psiRep k V r τJ
  have hS_proj : setProj k V r I₀ * S * setProj k V r I₀ = S := by
    have hL : setProj k V r I₀ * psiRep k V r τI⁻¹ = psiRep k V r τI⁻¹ * setProj k V r I := by
      rw [psiRep_mul_setProj]
      congr 1; simp [τI]
    have hR : psiRep k V r τJ * setProj k V r I₀ = setProj k V r J * psiRep k V r τJ := by
      rw [psiRep_mul_setProj, map_shiftPerm]
    calc setProj k V r I₀ * S * setProj k V r I₀
        = (setProj k V r I₀ * psiRep k V r τI⁻¹) * (setProj k V r I * T * setProj k V r J) *
            (psiRep k V r τJ * setProj k V r I₀) := by simp only [S, mul_assoc]
      _ = (psiRep k V r τI⁻¹ * setProj k V r I) * (setProj k V r I * T * setProj k V r J) *
            (setProj k V r J * psiRep k V r τJ) := by rw [hL, hR]
      _ = psiRep k V r τI⁻¹ * ((setProj k V r I * setProj k V r I) * T *
            (setProj k V r J * setProj k V r J)) * psiRep k V r τJ := by simp only [mul_assoc]
      _ = S := by rw [setProj_mul_self, setProj_mul_self]
  have hS_comm : ∀ g : LinearMap.GeneralLinearGroup k V,
      Commute S (phiRep k V r (glEmbed k V g)) := fun g ↦ by
    refine Commute.mul_left ?_
      (commute_permTensorRep_glTensorPowerRep k (EnhancedSpace k V) r _ (glEmbed k V g))
    refine Commute.mul_left
      (commute_permTensorRep_glTensorPowerRep k (EnhancedSpace k V) r _ (glEmbed k V g)) ?_
    refine Commute.mul_left ?_ (commute_phiRep_glEmbed_setProj k V r g J).symm
    exact Commute.mul_left (commute_phiRep_glEmbed_setProj k V r g I).symm (hT_gl g)
  have hS_stab : ∀ v : setSubspace k V r I₀, S v.1 ∈ setSubspace k V r I₀ := fun v ↦ by
    rw [mem_setSubspace_iff_setProj_eq_self]
    have hmul : setProj k V r I₀ * S = S := by
      calc setProj k V r I₀ * S = setProj k V r I₀ * (setProj k V r I₀ * S * setProj k V r I₀) := by
            rw [hS_proj]
        _ = (setProj k V r I₀ * setProj k V r I₀) * S * setProj k V r I₀ := by simp only [mul_assoc]
        _ = S := by rw [setProj_mul_self, hS_proj]
    exact LinearMap.congr_fun hmul v.1
  let e := setSubspaceFirstEquiv k V r l.1 hl
  let S₀ : Module.End k (setSubspace k V r I₀) := S.restrict fun x hx ↦ hS_stab ⟨x, hx⟩
  let S_V : Module.End k (⨂[k] _ : Fin l.1, V) := e.conjAlgEquiv k |>.symm S₀
  have hS_V_comm : S_V ∈ Subalgebra.centralizer k (Set.range (glTensorPowerRep k V l.1)) := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨g, rfl⟩
    refine (e.conjAlgEquiv k).injective ?_
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
    ext t
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, S₀, LinearMap.restrict_apply]
    rw [coe_setSubspaceFirstEquiv_glTensorPowerRep, coe_setSubspaceFirstEquiv_glTensorPowerRep,
      e.apply_symm_apply, e.apply_symm_apply]
    exact (LinearMap.congr_fun (hS_comm g).eq t.1).symm
  have hl_ne : NeZero (l.1 ! : k) := by
    refine ⟨fun hz ↦ NeZero.ne (r ! : k) ?_⟩
    obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hl
    rw [hm, Nat.cast_mul, hz, zero_mul]
  rw [centralizer_glTensorPowerRep_eq_permRange] at hS_V_comm
  obtain ⟨a, ha⟩ := hS_V_comm
  change (permTensorRep k V l.1).asAlgebraHom a = S_V at ha
  have hS_eq : S = ∑ σ : Equiv.Perm (Fin l.1), a.coeff σ • subsetPermOp k V I₀ hI₀card σ := by
    refine LinearMap.ext fun t ↦ ?_
    have hsplit : t = setProj k V r I₀ t + (1 - setProj k V r I₀) t := by simp
    rw [hsplit, map_add, map_add]
    have hcompl1 : S ((1 - setProj k V r I₀) t) = 0 := by
      rw [← hS_proj, mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp, LinearMap.sub_apply,
        one_apply_eq_self, map_sub, ← mul_apply_eq_comp, setProj_mul_self, sub_self, map_zero]
    have hcompl2 : (∑ σ : Equiv.Perm (Fin l.1), a.coeff σ • subsetPermOp k V I₀ hI₀card σ)
        ((1 - setProj k V r I₀) t) = 0 := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      rw [← mul_apply_eq_comp, ← subsetPermOp_mul_setProj I₀ hI₀card σ, mul_sub, mul_one,
        mul_assoc, setProj_mul_self, sub_self, LinearMap.zero_apply, smul_zero]
    rw [hcompl1, hcompl2, add_zero, add_zero]
    have hmem : setProj k V r I₀ t ∈ setSubspace k V r I₀ := LinearMap.mem_range_self _ t
    obtain ⟨u, hu⟩ := e.surjective ⟨setProj k V r I₀ t, hmem⟩
    have htu : setProj k V r I₀ t = (e u : ⨂[k] _ : Fin r, EnhancedSpace k V) :=
      (congrArg Subtype.val hu).symm
    rw [htu]
    have hSu : S (e u : ⨂[k] _ : Fin r, EnhancedSpace k V) = (e (S_V u) : _) := by
      have h1 : (e.conjAlgEquiv k S_V) (e u) = S₀ (e u) :=
        congrFun (congrArg DFunLike.coe ((e.conjAlgEquiv k).apply_symm_apply S₀)) (e u)
      rw [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.symm_apply_apply] at h1
      exact congrArg Subtype.val h1.symm
    rw [hSu, ← ha, Representation.asAlgebraHom_eq_sum, LinearMap.sum_apply, map_sum,
      Submodule.coe_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [LinearMap.smul_apply, map_smul, Submodule.coe_smul,
      coe_setSubspaceFirstEquiv_subsetPermOp, LinearMap.smul_apply]
  have hIJT : setProj k V r I * T * setProj k V r J =
      psiRep k V r τI * S * psiRep k V r τJ⁻¹ := by
    simp only [S, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  rw [hIJT, hS_eq]
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (psiRep_mem_finiteDDHA τI) ?_)
    (psiRep_mem_finiteDDHA τJ⁻¹)
  refine Subalgebra.sum_mem _ fun σ _ ↦ Subalgebra.smul_mem _ ?_ (a.coeff σ)
  have hx : subsetPermOp k V I₀ hI₀card σ = ddhaRep k V r (DDHA.x l σ) := by
    rw [ddhaRep_x]
  rw [hx]
  exact ⟨DDHA.x l σ, rfl⟩

/-- Levi Schur-Weyl duality (centralizer of the finite-dimensional DDHA): over an infinite field
$k$ with $(r!) \neq 0$ and finite-dimensional $V$,
$\mathrm{End}_{D(n,r)}(\underline{V}^{\otimes r}) = k[\Phi(\mathrm{GL}(V) \times \mathbf{G}_m)]$. -/
theorem centralizer_finiteDDHA_eq_adjoin_leviSubgroup
    [Infinite k] [FiniteDimensional k V] [NeZero (r ! : k)] :
    Subalgebra.centralizer k (finiteDDHA k V r : Set _) =
      Algebra.adjoin k (phiRep k V r '' (leviSubgroup k V : Set _)) := by
  refine le_antisymm ?_ ?_
  · intro T hT
    rw [Subalgebra.mem_centralizer_iff] at hT
    have hT_perm : T ∈ (Subalgebra.centralizer k (Set.range (psiRep k V r)) :
        Set (Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V))) := by
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro _ ⟨σ, rfl⟩
      exact hT _ (psiRep_mem_finiteDDHA σ)
    rw [centralizer_permTensorRep_eq_span_map_const (k := k) (W := EnhancedSpace k V) (r := r)
      (isUnit_iff_ne_zero.mpr (NeZero.ne (r ! : k)))] at hT_perm
    have hT_set : ∀ I : Finset (Fin r), Commute T (setProj k V r I) := fun I ↦
      (hT _ (setProj_mem_finiteDDHA I)).symm
    have hsum : T = ∑ l : Fin (r + 1), ∑ I ∈ Finset.powersetCard l.1 Finset.univ,
        setProj k V r I * T * setProj k V r I := by
      calc T = ∑ I : Finset (Fin r), T * setProj k V r I := by
            rw [← Finset.mul_sum, sum_setProj, mul_one]
        _ = ∑ I : Finset (Fin r), setProj k V r I * T * setProj k V r I := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [← (hT_set I).eq, mul_assoc, setProj_mul_self]
        _ = ∑ l : Fin (r + 1), ∑ I ∈ Finset.powersetCard l.1 Finset.univ,
              setProj k V r I * T * setProj k V r I := by
            let g : Finset (Fin r) → Fin (r + 1) := fun I ↦
              ⟨I.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ I)⟩
            rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := g) (fun _ _ ↦ Finset.mem_univ _)
              (fun I ↦ setProj k V r I * T * setProj k V r I)]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext I; simp [g, Fin.ext_iff]
    rw [hsum]
    refine Subalgebra.sum_mem _ fun l _ ↦ ?_
    set A := Algebra.adjoin k (phiRep k V r '' (leviSubgroup k V : Set _))
    have hspan : ∀ T' ∈ Submodule.span k
          (Set.range fun f : EnhancedSpace k V →ₗ[k] EnhancedSpace k V ↦
            PiTensorProduct.map fun _ : Fin r ↦ f),
        (∑ I ∈ Finset.powersetCard l.1 Finset.univ,
          setProj k V r I * T' * setProj k V r I) ∈ A := by
      intro T' hT'
      induction hT' using Submodule.span_induction with
      | mem _ hf =>
        obtain ⟨f, rfl⟩ := hf
        let h : V →ₗ[k] V := (vecLinear k V).comp (f.comp (ofVec k V))
        let Θ : MultilinearMap (RingHom.id k) (fun _ : Fin l.1 ↦ (V →ₗ[k] V))
            (Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) :=
          ∑ I : {I : Finset (Fin r) // I ∈ Finset.powersetCard l.1 Finset.univ},
            multilinearOnSet I.1 (Finset.mem_powersetCard.mp I.2).2
        have hΘ_diag : (∑ I ∈ Finset.powersetCard l.1 Finset.univ,
            setProj k V r I * PiTensorProduct.map (fun _ : Fin r ↦ f) * setProj k V r I) =
            ((f (eta k V)).etaCoeff ^ (r - l.1)) • Θ (fun _ ↦ h) := by
          rw [sum_apply, Finset.smul_sum,
            ← Finset.sum_coe_sort (Finset.powersetCard l.1 Finset.univ)
              (fun I ↦ setProj k V r I * PiTensorProduct.map (fun _ : Fin r ↦ f) *
                setProj k V r I)]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          exact multilinearOnSet_const l.1 I.1 (Finset.mem_powersetCard.mp I.2).2 f
        rw [hΘ_diag]
        refine Subalgebra.smul_mem _ ?_ _
        let eV := Module.finBasis k V
        let qΘ : MultilinearMap (RingHom.id k)
            (fun _ : Fin l.1 ↦ Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k)
            (Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V) ⧸ A.toSubmodule) :=
          (A.toSubmodule.mkQ.compMultilinearMap Θ).compLinearMap
            fun _ ↦ (Matrix.toLinAlgEquiv eV).toLinearMap
        have hgl : ∀ g : Matrix.GeneralLinearGroup (Fin (Module.finrank k V)) k,
            qΘ (fun _ ↦ (g : Matrix _ _ k)) = 0 := by
          intro g
          obtain ⟨u, hu⟩ := g.isUnit.map (Matrix.toLinAlgEquiv eV)
          let ug : LinearMap.GeneralLinearGroup k V := u
          have hug : (ug : V →ₗ[k] V) = Matrix.toLinAlgEquiv eV (g : Matrix _ _ k) := hu
          change A.toSubmodule.mkQ (Θ (fun _ ↦ Matrix.toLinAlgEquiv eV (g : Matrix _ _ k))) = 0
          rw [← hug, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          change Θ (fun _ ↦ (ug : V →ₗ[k] V)) ∈ A
          have hΘ_eq : Θ (fun _ ↦ (ug : V →ₗ[k] V)) =
              phiRep k V r (glEmbed k V ug) * levelProj k V r l.1 := by
            rw [sum_apply]
            have hcongr : (∑ I : {I : Finset (Fin r) // I ∈ Finset.powersetCard l.1 Finset.univ},
                multilinearOnSet I.1 (Finset.mem_powersetCard.mp I.2).2
                  (fun _ : Fin l.1 ↦ (ug : V →ₗ[k] V))) =
                ∑ I : {I : Finset (Fin r) // I ∈ Finset.powersetCard l.1 Finset.univ},
                  phiRep k V r (glEmbed k V ug) * setProj k V r I.1 :=
              Finset.sum_congr rfl fun I _ ↦
                multilinearOnSet_gl l.1 I.1 (Finset.mem_powersetCard.mp I.2).2 ug
            rw [hcongr, Finset.sum_coe_sort (Finset.powersetCard l.1 Finset.univ)
              (fun I ↦ phiRep k V r (glEmbed k V ug) * setProj k V r I),
              ← Finset.mul_sum, levelProj_def]
          rw [hΘ_eq]
          exact Subalgebra.mul_mem _
            (Algebra.subset_adjoin ⟨glEmbed k V ug,
              (mem_leviSubgroup_iff k V).mpr ⟨ug, 1, by simp⟩, rfl⟩)
            (levelProj_mem_adjoin_leviSubgroup l.1)
        have hzero := qΘ.apply_const_eq_zero_of_eq_zero_on_gl hgl
          (LinearMap.toMatrixAlgEquiv eV h)
        have hY : Matrix.toLinAlgEquiv eV (LinearMap.toMatrixAlgEquiv eV h) = h :=
          Matrix.toLinAlgEquiv_toMatrixAlgEquiv eV h
        change A.toSubmodule.mkQ (Θ (fun _ ↦ Matrix.toLinAlgEquiv eV
          (LinearMap.toMatrixAlgEquiv eV h))) = 0 at hzero
        rw [hY, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
        exact hzero
      | zero => simp
      | add x y _ _ hx hy =>
        simp only [mul_add, add_mul, Finset.sum_add_distrib]
        exact Subalgebra.add_mem _ hx hy
      | smul a x _ hx =>
        simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
        exact Subalgebra.smul_mem _ hx a
    exact hspan T (SetLike.mem_coe.mp hT_perm)
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨ψ, hψ, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro x hx
    exact ((Subalgebra.mem_centralizer_iff _).mp
      (finiteDDHA_le_centralizer_leviSubgroup (SetLike.mem_coe.mp hx)) _ ⟨ψ, hψ, rfl⟩).symm

end DoubleCentralizer

section CharZeroDoubleCentralizer

/-- Characteristic-zero specialization of `centralizer_leviSubgroup_eq_finiteDDHA`. -/
theorem centralizer_leviSubgroup_eq_finiteDDHA_of_charZero
    [CharZero k] [FiniteDimensional k V] :
    Subalgebra.centralizer k (phiRep k V r '' (leviSubgroup k V : Set _)) = finiteDDHA k V r := by
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have : NeZero (r ! : k) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)⟩
  exact centralizer_leviSubgroup_eq_finiteDDHA

/-- Characteristic-zero specialization of `centralizer_finiteDDHA_eq_adjoin_leviSubgroup`. -/
theorem centralizer_finiteDDHA_eq_adjoin_leviSubgroup_of_charZero
    [CharZero k] [FiniteDimensional k V] :
    Subalgebra.centralizer k (finiteDDHA k V r : Set _) =
      Algebra.adjoin k (phiRep k V r '' (leviSubgroup k V : Set _)) := by
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have : NeZero (r ! : k) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)⟩
  exact centralizer_finiteDDHA_eq_adjoin_leviSubgroup

end CharZeroDoubleCentralizer

end InfiniteField

section ParabolicInvariants

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (r : ℕ)

/-- The subalgebra of unipotent-invariant DDHA operators
$D(n,r)^V = \{ \phi \in D(n,r) \mid \Phi(e^v) \circ \phi = \phi \circ \Phi(e^v),
\ \forall v \in V \}$. -/
noncomputable def parabolicInvariantsDDHA :
    Subalgebra k (Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)) :=
  finiteDDHA k V r ⊓ Subalgebra.centralizer k (Set.range fun v : V ↦ phiRep k V r (expGL k V v))

variable {k V r}

/-- Membership characterization for `parabolicInvariantsDDHA k V r`. -/
theorem mem_parabolicInvariantsDDHA_iff
    {ϕ : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)} :
    ϕ ∈ parabolicInvariantsDDHA k V r ↔
      ϕ ∈ finiteDDHA k V r ∧
        ∀ v : V, phiRep k V r (expGL k V v) * ϕ = ϕ * phiRep k V r (expGL k V v) := by
  change (ϕ ∈ finiteDDHA k V r ∧
      ϕ ∈ Subalgebra.centralizer k (Set.range fun v : V ↦ phiRep k V r (expGL k V v))) ↔ _
  rw [Subalgebra.mem_centralizer_iff]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun h v ↦ h _ ⟨v, rfl⟩, fun h _ ⟨v, hv⟩ ↦ hv ▸ h v⟩

/-- Centralizer of the parabolic group equals the intersection of the Levi centralizer with the
unipotent centralizer. -/
theorem centralizer_parabolicSubgroup_eq_centralizer_leviSubgroup_inf :
    Subalgebra.centralizer k (phiRep k V r '' (parabolicSubgroup k V : Set _)) =
      Subalgebra.centralizer k (phiRep k V r '' (leviSubgroup k V : Set _)) ⊓
        Subalgebra.centralizer k (Set.range fun v : V ↦ phiRep k V r (expGL k V v)) := by
  ext T
  change T ∈ Subalgebra.centralizer k _ ↔
    T ∈ Subalgebra.centralizer k _ ∧ T ∈ Subalgebra.centralizer k _
  simp only [Subalgebra.mem_centralizer_iff, Set.mem_image, Set.mem_range]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hL, hE⟩ g hg ↦ ?_⟩
  · intro g hg
    obtain ⟨ψ, hψ, rfl⟩ := hg
    refine h _ ⟨ψ, ?_, rfl⟩
    rw [← leviSubgroup_sup_closure_expGL_eq_parabolicSubgroup]
    exact Subgroup.mem_sup_left hψ
  · intro g hg
    obtain ⟨v, rfl⟩ := hg
    refine h _ ⟨expGL k V v, ?_, rfl⟩
    rw [← leviSubgroup_sup_closure_expGL_eq_parabolicSubgroup]
    exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨v, rfl⟩)
  · obtain ⟨ψ, hψ, rfl⟩ := hg
    rw [← leviSubgroup_sup_closure_expGL_eq_parabolicSubgroup, Subgroup.sup_eq_closure] at hψ
    induction hψ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hxL | hxE
      · exact hL _ ⟨x, hxL, rfl⟩
      · induction hxE using Subgroup.closure_induction with
        | mem v hv =>
          obtain ⟨u, rfl⟩ := hv
          exact hE _ ⟨u, rfl⟩
        | one => simp
        | mul x y _ _ hx hy =>
          rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
        | inv x _ hx =>
          calc phiRep k V r x⁻¹ * T
              = phiRep k V r x⁻¹ * (T * (phiRep k V r x * phiRep k V r x⁻¹)) := by
                  rw [← map_mul, mul_inv_cancel, map_one, mul_one]
            _ = phiRep k V r x⁻¹ * ((phiRep k V r x * T) * phiRep k V r x⁻¹) := by
                  rw [← mul_assoc T, ← hx]
            _ = (phiRep k V r x⁻¹ * phiRep k V r x) * (T * phiRep k V r x⁻¹) := by
                  simp only [mul_assoc]
            _ = T * phiRep k V r x⁻¹ := by rw [← map_mul, inv_mul_cancel, map_one, one_mul]
    | one => simp
    | mul x y _ _ hx hy =>
      rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
    | inv x _ hx =>
      calc phiRep k V r x⁻¹ * T
          = phiRep k V r x⁻¹ * (T * (phiRep k V r x * phiRep k V r x⁻¹)) := by
              rw [← map_mul, mul_inv_cancel, map_one, mul_one]
        _ = phiRep k V r x⁻¹ * ((phiRep k V r x * T) * phiRep k V r x⁻¹) := by
              rw [← mul_assoc T, ← hx]
        _ = (phiRep k V r x⁻¹ * phiRep k V r x) * (T * phiRep k V r x⁻¹) := by
              simp only [mul_assoc]
        _ = T * phiRep k V r x⁻¹ := by rw [← map_mul, inv_mul_cancel, map_one, one_mul]

end ParabolicInvariants

section ParabolicSchurWeyl

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {r : ℕ}

/-- Parabolic Schur-Weyl duality: over an infinite field $k$ with $(r!) \neq 0$ and
finite-dimensional $V$,
$\mathrm{End}_{\underline{\mathrm{GL}(V)} \rtimes \mathbf{G}_m}(\underline{V}^{\otimes r}) =
D(n,r)^V$. -/
theorem centralizer_parabolicSubgroup_eq_parabolicInvariantsDDHA
    [Infinite k] [FiniteDimensional k V] [NeZero (r ! : k)] :
    Subalgebra.centralizer k (phiRep k V r '' (parabolicSubgroup k V : Set _)) =
      parabolicInvariantsDDHA k V r := by
  rw [centralizer_parabolicSubgroup_eq_centralizer_leviSubgroup_inf,
    centralizer_leviSubgroup_eq_finiteDDHA]
  rfl

/-- Characteristic-zero specialization of
`centralizer_parabolicSubgroup_eq_parabolicInvariantsDDHA`. -/
theorem centralizer_parabolicSubgroup_eq_parabolicInvariantsDDHA_of_charZero
    [CharZero k] [FiniteDimensional k V] :
    Subalgebra.centralizer k (phiRep k V r '' (parabolicSubgroup k V : Set _)) =
      parabolicInvariantsDDHA k V r := by
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have : NeZero (r ! : k) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)⟩
  exact centralizer_parabolicSubgroup_eq_parabolicInvariantsDDHA

end ParabolicSchurWeyl

end Papers.arxiv_2111_08281

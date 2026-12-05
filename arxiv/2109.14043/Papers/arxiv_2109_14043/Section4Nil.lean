module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. Beachy, Mauricio Medina-Bárcenas,
   "The nilpotency of the prime radical of a Goldie module", arXiv:2109.14043,
   https://arxiv.org/abs/2109.14043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.OreLocalization.NonsingularModule.Annihilator
public import Papers.arxiv_2109_14043.Defs

import Papers.arxiv_2109_14043.Section3Basic
import Papers.arxiv_2109_14043.Section3Radical
import Papers.arxiv_2109_14043.Section4Ann

/-!
# Section 4 Nil-Submodule and Relative Annihilator Results for `arxiv-2109.14043`

This module formalizes the remaining Section 4 results of John A. Beachy and Mauricio
Medina-Bárcenas, *"The nilpotency of the prime radical of a Goldie module"* (`arXiv:2109.14043v1`),
together with Herstein–Small's Lemma 1 (1964), proved under standard Lean axioms:

1. **Herstein–Small (1964) Lemma 1 (`HasRightAnnihilatorACC.exists_sq_zero_of_nil_rightIdeal`)**:
   In a ring `S` satisfying ACC on right annihilators, every nonzero nil right ideal `J` contains
   a nonzero element `g ∈ J` such that `g * s * g = 0` for all `s : S` (hence `(gS)^2 = 0`).
2. **Lemma 4.3 (repaired, `nilpsubnil`)**:
   - `IsQuasiProjective.exists_nonzero_nilpotent_submodule_of_isNilSubmodule`:
     For a quasi-projective module `M` with ACC on annihilators, every nonzero nil-submodule `N`
     contains a nonzero nilpotent submodule `L` (in fact with `L_M L = ⊥`).
   - `IsQuasiProjective.exists_nonzero_nilpotent_submodule_quotient_of_hasAnnihilatorACC`:
     Quotient form when `K < N` with `K` fully invariant and `M ⧸ K` satisfying ACC on
     annihilators.
   - `IsQuasiProjective.exists_nonzero_nilpotent_submodule_quotient_of_isLocallyNilpotent`:
     Quotient form when `K < N` with `K` fully invariant and `N` locally nilpotent.
   - `IsCoprodProjective.exists_nonzero_nilpotent_submodule_quotient_of_le_primeRadical`:
     Sharp Baer-radical quotient form for any `M^(Λ)`-projective `M` when `K < N ≤ primeRadical R M`
     with `K` fully invariant.
3. **Lemma 4.12 (repaired, `rannncero`)**:
   `IsCoprodProjective.relRightAnn_self_ne_bot_of_isLocallyNilpotent`:
   For an `M^(Λ)`-projective module `M` with ACC on annihilators and a nonzero locally nilpotent
   submodule `N`, `relRightAnn N N ≠ ⊥`.
4. **Proposition 4.13 (repaired, `subm`)**:
   `IsCoprodProjective.exists_subm_seq_of_isLocallyNilpotent`:
   Inductive construction of a sequence `A : ℕ → Submodule R M` inside a nonzero fully invariant
   locally nilpotent submodule `N` satisfying `relLeftAnn N (N^j) = ⊥` (`j > 0`), such that
   `A_0 _M ⋯ _M A_k ≠ ⊥` for all `k` while `(A_0 _M ⋯ _M A_k) _M A_n = ⊥` whenever `n ≤ k`.
-/

public section

namespace Papers.arxiv_2109_14043

universe u v w

/-! ### Herstein–Small (1964) Lemma 1 -/

section HersteinSmall

variable {S : Type u} [Ring S]

private lemma pow_mul_mem_rightIdeal {J : Submodule Sᵐᵒᵖ S} {g : S} (hg : g ∈ J) (s : S) :
    ∀ k : ℕ, (g * s) ^ k * g ∈ J
  | 0 => by simpa using hg
  | k + 1 => by
      have ih : (g * s) ^ k * g ∈ J := pow_mul_mem_rightIdeal hg s k
      have hmul : (g * s) ^ (k + 1) * g = MulOpposite.op (s * g) • ((g * s) ^ k * g) := by
        rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, pow_succ]
        simp only [mul_assoc]
      rw [hmul]
      exact J.smul_mem (MulOpposite.op (s * g)) ih

/-- **Herstein–Small (1964) Lemma 1**: If a ring `S` satisfies ACC on right annihilators and
`J : Submodule Sᵐᵒᵖ S` is a nonzero nil right ideal of `S`, then there exists a nonzero element
`g ∈ J` such that `g * s * g = 0` for all `s : S`. -/
theorem HasRightAnnihilatorACC.exists_sq_zero_of_nil_rightIdeal
    (hacc : HasRightAnnihilatorACC S) {J : Submodule Sᵐᵒᵖ S}
    (hJ_ne : J ≠ ⊥) (hJ_nil : ∀ x ∈ J, IsNilpotent x) :
    ∃ g ∈ J, g ≠ 0 ∧ ∀ s : S, g * s * g = 0 := by
  classical
  have hJ_exists : ∃ x ∈ J, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hJ_ne
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot Sᵐᵒᵖ).mpr (h x hx)
  obtain ⟨x₀, hx₀J, hx₀_ne⟩ := hJ_exists
  let T : Set {I : Submodule Sᵐᵒᵖ S // IsRightAnnihilatorIdeal S I} :=
    {A | ∃ g ∈ J, g ≠ 0 ∧ A.1 = Ring.rightAnnihilator ({g} : Set S)}
  have hT_ne : T.Nonempty :=
    ⟨⟨Ring.rightAnnihilator ({x₀} : Set S),
      isRightAnnihilatorIdeal_iff.mpr ⟨{x₀}, rfl⟩⟩, x₀, hx₀J, hx₀_ne, rfl⟩
  have hwf : WellFounded
      (· > · : {I : Submodule Sᵐᵒᵖ S // IsRightAnnihilatorIdeal S I} → _ → Prop) :=
    (hasRightAnnihilatorACC_iff S).mp hacc
  obtain ⟨A, ⟨g, hgJ, hg0, hA⟩, hmax⟩ := hwf.has_min T hT_ne
  refine ⟨g, hgJ, hg0, fun s ↦ ?_⟩
  by_contra hgsg
  have hgsJ : g * s ∈ J := by
    have hsmul : MulOpposite.op s • g ∈ J := J.smul_mem (MulOpposite.op s) hgJ
    simpa [MulOpposite.smul_eq_mul_unop] using hsmul
  obtain ⟨n, hn⟩ := hJ_nil (g * s) hgsJ
  have hex : ∃ k : ℕ, (g * s) ^ k * g = 0 := ⟨n, by rw [hn, zero_mul]⟩
  let k : ℕ := Nat.find hex
  have hk_zero : (g * s) ^ k * g = 0 := Nat.find_spec hex
  have hk_ne : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hk_zero
    exact hg0 hk_zero
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  let h : S := (g * s) ^ m * g
  have hh0 : h ≠ 0 := Nat.find_min hex (by omega : m < k)
  have hhJ : h ∈ J := pow_mul_mem_rightIdeal hgJ s m
  let B : {I : Submodule Sᵐᵒᵖ S // IsRightAnnihilatorIdeal S I} :=
    ⟨Ring.rightAnnihilator ({h} : Set S), isRightAnnihilatorIdeal_iff.mpr ⟨{h}, rfl⟩⟩
  have hBT : B ∈ T := ⟨h, hhJ, hh0, rfl⟩
  have hAB : A ≤ B := by
    change A.1 ≤ Ring.rightAnnihilator ({h} : Set S)
    rw [hA]
    intro y hy
    rw [Ring.mem_rightAnnihilator] at hy ⊢
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    have hgy : g * y = 0 := hy g rfl
    change ((g * s) ^ m * g) * y = 0
    rw [mul_assoc, hgy, mul_zero]
  have hA_eq_B : A = B := by
    by_contra hne
    exact hmax B hBT (lt_of_le_of_ne hAB hne)
  have hsg_mem_B : s * g ∈ Ring.rightAnnihilator ({h} : Set S) := by
    rw [Ring.mem_rightAnnihilator]
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    change ((g * s) ^ m * g) * (s * g) = 0
    have hrew : ((g * s) ^ m * g) * (s * g) = (g * s) ^ (m + 1) * g := by
      rw [pow_succ]
      simp only [mul_assoc]
    have hmk : m + 1 = k := by omega
    rw [hrew, hmk]
    exact hk_zero
  have hsg_mem_A : s * g ∈ Ring.rightAnnihilator ({g} : Set S) := by
    rw [← hA]
    have hval : A.1 = Ring.rightAnnihilator ({h} : Set S) := congrArg Subtype.val hA_eq_B
    exact hval.symm ▸ hsg_mem_B
  have hzero : g * (s * g) = 0 := (Ring.mem_rightAnnihilator.mp hsg_mem_A) g rfl
  exact hgsg (by simpa [mul_assoc] using hzero)

end HersteinSmall

/-! ### Lemma 4.3 (Repaired): Nonzero Nilpotent Submodules -/

section Lemma43

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

private lemma map_mkQ_ne_bot_of_lt {K N : Submodule R M} (hKN : K < N) :
    N.map K.mkQ ≠ ⊥ := by
  have hnot : ¬ (N ≤ K) := not_le_of_gt hKN
  rw [IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨x, hxN, hxK⟩ := hnot
  intro hbot
  have hmem : K.mkQ x ∈ (⊥ : Submodule R (M ⧸ K)) := hbot ▸ Submodule.mem_map_of_mem hxN
  exact hxK ((Submodule.Quotient.mk_eq_zero K).mp hmem)

/-- **Lemma 4.3 (repaired, `K = ⊥` form)**: If `M` is quasi-projective and satisfies ACC on
annihilators, then every nonzero nil-submodule `N ≤ M` contains a nonzero nilpotent submodule
`L ≤ N` (in fact with `L_M L = ⊥`). -/
theorem IsQuasiProjective.exists_nonzero_nilpotent_submodule_of_isNilSubmodule
    (hM : IsQuasiProjective R M) (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_ne : N ≠ ⊥) (hN_nil : IsNilSubmodule N) :
    ∃ L : Submodule R M, L ≤ N ∧ L ≠ ⊥ ∧ IsNilpotentSubmodule L := by
  have hx_ex : ∃ x ∈ N, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hN_ne
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot R).mpr (h x hx)
  obtain ⟨x, hxN, hx0⟩ := hx_ex
  let S := Module.End R M
  let J : Submodule Sᵐᵒᵖ S :=
    { carrier := {f : S | LinearMap.range f ≤ Submodule.span R {x}}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg ↦ by
        rintro _ ⟨m, rfl⟩
        exact Submodule.add_mem _ (hf (LinearMap.mem_range_self f m))
          (hg (LinearMap.mem_range_self g m))
      smul_mem' := fun c {f} hf ↦ by
        rintro _ ⟨m, rfl⟩
        change (f * c.unop) m ∈ Submodule.span R {x}
        exact hf ⟨c.unop m, rfl⟩ }
  by_cases hJ : J = ⊥
  · refine ⟨Submodule.span R {x},
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxN), ?_, ?_⟩
    · intro hbot
      have hmem : x ∈ (⊥ : Submodule R M) := hbot ▸ Submodule.subset_span rfl
      exact hx0 ((Submodule.mem_bot R).mp hmem)
    · rw [isNilpotentSubmodule_iff]
      refine ⟨2, by omega, ?_⟩
      rw [submodulePow_succ_succ, submodulePow_one, eq_bot_iff, submoduleProd_le_iff]
      intro f hf
      have hfJ : f ∈ J := hf
      rw [hJ] at hfJ
      have hf0 : f = 0 := (Submodule.mem_bot Sᵐᵒᵖ).mp hfJ
      rw [hf0]
      simp
  · have hJ_nil : ∀ f ∈ J, IsNilpotent f := fun f hf ↦
      (isNilSubmodule_iff N).mp hN_nil x hxN f hf
    obtain ⟨g, hgJ, hg0, hgsg⟩ :=
      HasRightAnnihilatorACC.exists_sq_zero_of_nil_rightIdeal
        hacc.hasRightAnnihilatorACC_end hJ hJ_nil
    refine ⟨LinearMap.range g,
      hgJ.trans (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxN)), ?_, ?_⟩
    · intro hbot
      apply hg0
      ext m
      have hmem : g m ∈ (⊥ : Submodule R M) := hbot ▸ LinearMap.mem_range_self g m
      exact (Submodule.mem_bot R).mp hmem
    · rw [isNilpotentSubmodule_iff]
      refine ⟨2, by omega, ?_⟩
      rw [submodulePow_succ_succ, submodulePow_one, eq_bot_iff, submoduleProd_le_iff]
      intro h hh
      obtain ⟨t, ht⟩ := (isQuasiProjective_iff.mp hM).exists_lift_of_range_le g h hh
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      rw [Submodule.mem_bot, ← ht, LinearMap.comp_apply]
      have h0 : (g * t * g) m = 0 := by rw [hgsg t]; rfl
      simpa [mul_apply_eq_comp] using h0

/-- **Lemma 4.3 (repaired, `nilpsubnil` — ACC on quotient)**: If `M` is quasi-projective,
`K < N` are submodules of `M` with `K` fully invariant and `N` a nil-submodule, and `M ⧸ K`
satisfies ACC on annihilators, then `N.map K.mkQ` contains a nonzero nilpotent submodule of
`M ⧸ K`. -/
theorem IsQuasiProjective.exists_nonzero_nilpotent_submodule_quotient_of_hasAnnihilatorACC
    (hM : IsQuasiProjective R M) {K N : Submodule R M} (hK_fi : K.IsFullyInvariant)
    (hKN : K < N) (hN_nil : IsNilSubmodule N) (haccQ : HasAnnihilatorACC R (M ⧸ K)) :
    ∃ L : Submodule R (M ⧸ K), L ≤ N.map K.mkQ ∧ L ≠ ⊥ ∧ IsNilpotentSubmodule L :=
  (hM.quotient hK_fi).exists_nonzero_nilpotent_submodule_of_isNilSubmodule haccQ
    (map_mkQ_ne_bot_of_lt hKN) (hM.isNilSubmodule_map_mkQ hN_nil K)

/-- **Lemma 4.3 (repaired, `nilpsubnil` — locally nilpotent form)**: If `M` is quasi-projective
and `K < N` are submodules of `M` with `K` fully invariant and `N` locally nilpotent, then
`N.map K.mkQ` contains a nonzero nilpotent submodule of `M ⧸ K`. -/
theorem IsQuasiProjective.exists_nonzero_nilpotent_submodule_quotient_of_isLocallyNilpotent
    (hM : IsQuasiProjective R M) {K N : Submodule R M} (hK_fi : K.IsFullyInvariant)
    (hKN : K < N) (hN_loc : IsLocallyNilpotentSubmodule N) :
    ∃ L : Submodule R (M ⧸ K), L ≤ N.map K.mkQ ∧ L ≠ ⊥ ∧ IsNilpotentSubmodule L := by
  have hNbar_loc : IsLocallyNilpotentSubmodule (N.map K.mkQ) :=
    hM.isLocallyNilpotentSubmodule_map_mkQ hK_fi hN_loc
  have hnot : ¬ (N ≤ K) := not_le_of_gt hKN
  rw [IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨x, hxN, hxK⟩ := hnot
  let xbar : M ⧸ K := K.mkQ x
  have hxbar_mem : xbar ∈ N.map K.mkQ := Submodule.mem_map_of_mem hxN
  have hxbar_ne : xbar ≠ 0 := fun h0 ↦ hxK ((Submodule.Quotient.mk_eq_zero K).mp h0)
  refine ⟨Submodule.span R {xbar},
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxbar_mem), ?_,
    hNbar_loc.isNilpotentSubmodule_span_singleton hxbar_mem⟩
  intro hbot
  have hmem : xbar ∈ (⊥ : Submodule R (M ⧸ K)) := hbot ▸ Submodule.subset_span rfl
  exact hxbar_ne ((Submodule.mem_bot R).mp hmem)

/-- **Lemma 4.3 (repaired, `nilpsubnil` — Baer/prime-radical form)**: If `M` is `M^(Λ)`-projective
and `K < N` are submodules of `M` with `K` fully invariant and `N ≤ primeRadical R M`, then
`N.map K.mkQ` contains a nonzero nilpotent submodule of `M ⧸ K` (in fact a nonzero square-zero
cyclic submodule). -/
theorem IsCoprodProjective.exists_nonzero_nilpotent_submodule_quotient_of_le_primeRadical
    (hM : IsCoprodProjective R M) {K N : Submodule R M} (hK_fi : K.IsFullyInvariant)
    (hKN : K < N) (hN_rad : N ≤ primeRadical R M) :
    ∃ L : Submodule R (M ⧸ K), L ≤ N.map K.mkQ ∧ L ≠ ⊥ ∧ IsNilpotentSubmodule L := by
  classical
  by_contra hno
  push Not at hno
  have hnot : ¬ (N ≤ K) := not_le_of_gt hKN
  rw [IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨a, haN, haK⟩ := hnot
  have hstep : ∀ x : {y : M // y ∈ N ∧ y ∉ K},
      ∃ f : M →ₗ[R] M, LinearMap.range f ≤ Submodule.span R {x.1} ∧ f x.1 ∉ K := by
    intro x
    by_contra hall
    push Not at hall
    have hsq : submoduleProd (Submodule.span R {x.1}) (Submodule.span R {x.1}) ≤ K := by
      rw [submoduleProd_le_iff]
      intro f hf
      rw [Submodule.map_span, Set.image_singleton, Submodule.span_le, Set.singleton_subset_iff]
      exact hall f hf
    let L : Submodule R (M ⧸ K) := (Submodule.span R {x.1}).map K.mkQ
    have hLN : L ≤ N.map K.mkQ :=
      Submodule.map_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x.2.1))
    have hL_ne : L ≠ ⊥ := by
      intro hbot
      have hmem : K.mkQ x.1 ∈ (⊥ : Submodule R (M ⧸ K)) :=
        hbot ▸ Submodule.mem_map_of_mem (Submodule.subset_span rfl)
      exact x.2.2 ((Submodule.Quotient.mk_eq_zero K).mp hmem)
    have hL_nil : IsNilpotentSubmodule L := by
      rw [isNilpotentSubmodule_iff]
      refine ⟨2, by omega, ?_⟩
      rw [submodulePow_succ_succ, submodulePow_one, eq_bot_iff]
      rw [← hM.isQuasiProjective.map_mkQ_submoduleProd hK_fi]
      rintro _ ⟨z, hz, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero K).mpr (hsq hz)
    exact hno L hLN hL_ne hL_nil
  choose nextF hnextF_range hnextF_notMem using hstep
  let seqSub : ℕ → {y : M // y ∈ N ∧ y ∉ K} :=
    Nat.rec ⟨a, haN, haK⟩ fun _ x ↦
      ⟨nextF x x.1,
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x.2.1))
          (hnextF_range x (LinearMap.mem_range_self _ _)),
        hnextF_notMem x⟩
  let seq : ℕ → M := fun k ↦ (seqSub k).1
  have hspan_anti : ∀ {i j : ℕ}, i ≤ j →
      Submodule.span R {seq j} ≤ Submodule.span R {seq i} := by
    intro i j hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
        refine (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)).trans
          (ih (Nat.le_add_right i d))
        exact hnextF_range (seqSub (i + d)) (LinearMap.mem_range_self _ _)
  have hmul : ∀ i j : ℕ, ∃ k : ℕ,
      seq k ∈ submoduleProd (Submodule.span R {seq i}) (Submodule.span R {seq j}) := by
    intro i j
    let m := max i j
    refine ⟨m + 1, ?_⟩
    have hm_i : seq m ∈ Submodule.span R {seq i} :=
      hspan_anti (le_max_left i j) (Submodule.subset_span rfl)
    have hf_j : LinearMap.range (nextF (seqSub m)) ≤ Submodule.span R {seq j} :=
      (hnextF_range (seqSub m)).trans (hspan_anti (le_max_right i j))
    exact apply_mem_submoduleProd hf_j hm_i
  obtain ⟨Q, hQprime, _, hQdisj⟩ :=
    hM.exists_isPrimeSubmodule_disjoint_of_mSeq hK_fi seq (fun k ↦ (seqSub k).2.2) hmul
  have haQ : a ∈ Q := by
    have harad : a ∈ primeRadical R M := hN_rad haN
    rw [primeRadical_def, Submodule.mem_sInf] at harad
    exact harad Q hQprime
  exact hQdisj 0 haQ

end Lemma43

/-! ### Lemma 4.12 (Repaired): Nonvanishing Relative Right Annihilator -/

section Lemma412

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

private lemma relRightAnn_anti (N : Submodule R M) {K₁ K₂ : Submodule R M} (h : K₁ ≤ K₂) :
    relRightAnn N K₂ ≤ relRightAnn N K₁ := by
  rw [relRightAnn_def, relRightAnn_def]
  exact inf_le_inf_right N (rightAnnSubmodule_anti h)

private lemma iSup_span_singleton_eq_self (N : Submodule R M) :
    (⨆ n : N, Submodule.span R ({n.1} : Set M)) = N := by
  apply le_antisymm
  · exact iSup_le fun n ↦ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr n.2)
  · intro x hx
    exact le_iSup (fun n : N ↦ Submodule.span R ({n.1} : Set M)) ⟨x, hx⟩
      (Submodule.subset_span rfl)

/-- **Lemma 4.12 (repaired, `rannncero`)**: If `M` is `M^(Λ)`-projective and satisfies ACC on
annihilators, and `N ≤ M` is a nonzero locally nilpotent submodule, then `relRightAnn N N ≠ ⊥`. -/
theorem IsCoprodProjective.relRightAnn_self_ne_bot_of_isLocallyNilpotent
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_ne : N ≠ ⊥) (hN_loc : IsLocallyNilpotentSubmodule N) :
    relRightAnn N N ≠ ⊥ := by
  classical
  have hx_ex : ∃ x ∈ N, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hN_ne
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot R).mpr (h x hx)
  obtain ⟨x₀, hx₀N, hx₀_ne⟩ := hx_ex
  let Γ : Set {A : Submodule R M // ∃ K : Submodule R M, K ≤ N ∧ A = relRightAnn N K} :=
    {A | ∃ K : Submodule R M, K ≤ N ∧ K.FG ∧ K ≠ ⊥ ∧ A.1 = relRightAnn N K}
  have hΓ_ne : Γ.Nonempty := by
    let K₀ : Submodule R M := Submodule.span R {x₀}
    have hK₀N : K₀ ≤ N := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₀N)
    have hK₀_fg : K₀.FG := Submodule.fg_span_singleton x₀
    have hK₀_ne : K₀ ≠ ⊥ := fun hbot ↦
      hx₀_ne ((Submodule.mem_bot R).mp (hbot ▸ Submodule.subset_span rfl))
    exact ⟨⟨relRightAnn N K₀, K₀, hK₀N, rfl⟩, K₀, hK₀N, hK₀_fg, hK₀_ne, rfl⟩
  have hwf : WellFounded (· < · :
      {A : Submodule R M // ∃ K : Submodule R M, K ≤ N ∧ A = relRightAnn N K} → _ → Prop) :=
    hM.wellFoundedLT_relRightAnn hacc N
  obtain ⟨A, ⟨K, hKN, hK_fg, hK_ne, hA⟩, hmin⟩ := hwf.has_min Γ hΓ_ne
  have hK_le_N : relRightAnn N K ≤ relRightAnn N N := by
    rw [relRightAnn_def N N]
    refine le_inf ?_ (by rw [relRightAnn_def]; exact inf_le_right)
    conv_rhs => rw [← iSup_span_singleton_eq_self N, ← hM.iInf_rightAnnSubmodule]
    refine le_iInf fun n ↦ ?_
    let K' : Submodule R M := K ⊔ Submodule.span R {n.1}
    have hK'N : K' ≤ N :=
      sup_le hKN (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr n.2))
    have hK'_fg : K'.FG := hK_fg.sup (Submodule.fg_span_singleton n.1)
    have hK'_ne : K' ≠ ⊥ := fun hbot ↦ hK_ne (le_bot_iff.mp (le_sup_left.trans hbot.le))
    let B : {A : Submodule R M // ∃ L : Submodule R M, L ≤ N ∧ A = relRightAnn N L} :=
      ⟨relRightAnn N K', K', hK'N, rfl⟩
    have hBΓ : B ∈ Γ := ⟨K', hK'N, hK'_fg, hK'_ne, rfl⟩
    have hBA : B ≤ A := by
      change relRightAnn N K' ≤ A.1
      rw [hA]
      exact relRightAnn_anti N le_sup_left
    have hB_eq_A : B = A := by
      by_contra hne
      exact hmin B hBΓ (lt_of_le_of_ne hBA hne)
    have hEq : relRightAnn N K = relRightAnn N K' := by
      rw [← hA]
      exact (congrArg Subtype.val hB_eq_A).symm
    rw [hEq]
    exact (relRightAnn_anti N le_sup_right).trans
      (by rw [relRightAnn_def]; exact inf_le_left)
  have hK_nil : IsNilpotentSubmodule K :=
    hM.isNilpotentSubmodule_of_fg_of_isLocallyNilpotent hK_fg (hN_loc.mono hKN)
  have hex : ∃ l : ℕ, 0 < l ∧ submodulePow K l = ⊥ :=
    (isNilpotentSubmodule_iff K).mp hK_nil
  let l : ℕ := Nat.find hex
  have hl_spec : 0 < l ∧ submodulePow K l = ⊥ := Nat.find_spec hex
  have hl_ne_one : l ≠ 1 := by
    intro h1
    rw [h1, submodulePow_one] at hl_spec
    exact hK_ne hl_spec.2
  have hl_ge_two : 2 ≤ l := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, l = m + 1 := ⟨l - 1, by omega⟩
  have hm_pos : 0 < m := by omega
  have hKm_ne : submodulePow K m ≠ ⊥ := by
    intro hbot
    exact Nat.find_min hex (by omega : m < l) ⟨hm_pos, hbot⟩
  have hKm_le : submodulePow K m ≤ relRightAnn N K := by
    rw [relRightAnn_def]
    refine le_inf ?_ ((submodulePow_le_self K hm_pos).trans hKN)
    rw [hM.le_rightAnnSubmodule_iff]
    have hprod : submoduleProd K (submodulePow K m) = submodulePow K l := by
      have hadd : 1 + m = l := by omega
      rw [← hadd, hM.submodulePow_add K Nat.one_pos hm_pos, submodulePow_one]
    rw [hprod]
    exact hl_spec.2
  intro hbot
  exact hKm_ne (le_bot_iff.mp ((hKm_le.trans hK_le_N).trans hbot.le))

end Lemma412

/-! ### Proposition 4.13 (Repaired): Inductive Sequence of Submodules -/

section Proposition413

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

private def submSeq (N : Submodule R M) : ℕ → Submodule R M × Submodule R M
  | 0 => (relRightAnn N N, relRightAnn N N)
  | k + 1 =>
      let P := (submSeq N k).2
      let A := relRightAnn N (submoduleProd P N)
      (A, submoduleProd P A)

private lemma submSeq_fst_le (N : Submodule R M) : ∀ k : ℕ, (submSeq N k).1 ≤ N
  | 0 => by rw [submSeq, relRightAnn_def]; exact inf_le_right
  | k + 1 => by rw [submSeq, relRightAnn_def]; exact inf_le_right

private lemma submSeq_snd_le (N : Submodule R M) : ∀ k : ℕ, (submSeq N k).2 ≤ N
  | 0 => submSeq_fst_le N 0
  | k + 1 => (submoduleProd_le_right _ _).trans (submSeq_fst_le N (k + 1))

private lemma IsCoprodProjective.isFullyInvariant_submSeq_fst (hM : IsCoprodProjective R M)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) :
    ∀ k : ℕ, (submSeq N k).1.IsFullyInvariant
  | 0 => hM.isFullyInvariant_relRightAnn hN_fi N
  | _ + 1 => hM.isFullyInvariant_relRightAnn hN_fi _

private lemma IsCoprodProjective.isFullyInvariant_submSeq_snd (hM : IsCoprodProjective R M)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) :
    ∀ k : ℕ, (submSeq N k).2.IsFullyInvariant
  | 0 => hM.isFullyInvariant_submSeq_fst hN_fi 0
  | k + 1 => isFullyInvariant_submoduleProd_right _ (hM.isFullyInvariant_submSeq_fst hN_fi (k + 1))

private lemma IsCoprodProjective.submSeq_snd_anti (hM : IsCoprodProjective R M)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) :
    ∀ {a b : ℕ}, a ≤ b → (submSeq N b).2 ≤ (submSeq N a).2 := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep : (submSeq N (a + d + 1)).2 ≤ (submSeq N (a + d)).2 :=
        submoduleProd_le_left_of_isFullyInvariant
          (hM.isFullyInvariant_submSeq_snd hN_fi (a + d))
      exact hstep.trans (ih (Nat.le_add_right a d))

private lemma IsCoprodProjective.submSeq_snd_eq_listProd (hM : IsCoprodProjective R M)
    (N : Submodule R M) :
    ∀ k : ℕ,
      (submSeq N k).2 = submoduleListProd ((List.range (k + 1)).map (fun i ↦ (submSeq N i).1))
  | 0 => by simp [submSeq]
  | k + 1 => by
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hne : ((List.range (k + 1)).map (fun i ↦ (submSeq N i).1)) ≠ [] := by
        intro h0
        have hlen := congrArg List.length h0
        simp at hlen
      rw [hM.submoduleListProd_append hne (List.cons_ne_nil _ _), submoduleListProd_singleton,
        ← hM.submSeq_snd_eq_listProd N k]
      rfl

private lemma IsCoprodProjective.submSeq_snd_ne_bot (hM : IsCoprodProjective R M)
    (hacc : HasAnnihilatorACC R M) {N : Submodule R M} (hN_ne : N ≠ ⊥)
    (hN_loc : IsLocallyNilpotentSubmodule N)
    (hl1 : relLeftAnn N N = ⊥) :
    ∀ k : ℕ, (submSeq N k).2 ≠ ⊥
  | 0 => hM.relRightAnn_self_ne_bot_of_isLocallyNilpotent hacc hN_ne hN_loc
  | k + 1 => by
      let P : Submodule R M := (submSeq N k).2
      have hP_ne : P ≠ ⊥ := hM.submSeq_snd_ne_bot hacc hN_ne hN_loc hl1 k
      have hP_le : P ≤ N := submSeq_snd_le N k
      let K : Submodule R M := rightAnnSubmodule P
      have hK_fi : K.IsFullyInvariant := hM.isFullyInvariant_rightAnnSubmodule P
      have hMQ : IsCoprodProjective R (M ⧸ K) := hM.quotient hK_fi
      have haccQ : HasAnnihilatorACC R (M ⧸ K) :=
        hM.hasAnnihilatorACC_quotient_rightAnnSubmodule hacc P
      let Nbar : Submodule R (M ⧸ K) := N.map K.mkQ
      have hNbar_loc : IsLocallyNilpotentSubmodule Nbar :=
        hM.isQuasiProjective.isLocallyNilpotentSubmodule_map_mkQ hK_fi hN_loc
      have hNbar_ne : Nbar ≠ ⊥ := by
        intro hbot
        have hNK : N ≤ K := by
          intro x hx
          have hmem : K.mkQ x ∈ (⊥ : Submodule R (M ⧸ K)) :=
            hbot ▸ Submodule.mem_map_of_mem hx
          exact (Submodule.Quotient.mk_eq_zero K).mp hmem
        have hPN : submoduleProd P N = ⊥ := hM.le_rightAnnSubmodule_iff.mp hNK
        have hP_lN : P ≤ relLeftAnn N N := by
          rw [relLeftAnn_def]
          exact le_inf (le_leftAnnSubmodule_iff.mpr hPN) hP_le
        rw [hl1] at hP_lN
        exact hP_ne (le_bot_iff.mp hP_lN)
      let Tbar : Submodule R (M ⧸ K) := relRightAnn Nbar Nbar
      have hTbar_ne : Tbar ≠ ⊥ :=
        hMQ.relRightAnn_self_ne_bot_of_isLocallyNilpotent haccQ hNbar_ne hNbar_loc
      have hTbar_le_Nbar : Tbar ≤ Nbar := by
        dsimp only [Tbar]
        rw [relRightAnn_def]
        exact inf_le_right
      have hNbar_Tbar : submoduleProd Nbar Tbar = ⊥ :=
        hMQ.le_rightAnnSubmodule_iff.mp
          (by dsimp only [Tbar]; rw [relRightAnn_def]; exact inf_le_left)
      let T : Submodule R M := Tbar.comap K.mkQ
      have hKT : K ≤ T := by
        intro x hx
        rw [Submodule.mem_comap]
        have h0 : K.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hx
        rw [h0]
        exact Tbar.zero_mem
      have hT_map : T.map K.mkQ = Tbar := Submodule.map_comap_eq_self (by
        rw [LinearMap.range_eq_top.mpr K.mkQ_surjective]
        exact le_top)
      have hT_mod : T = (T ⊓ N) ⊔ K := by
        apply le_antisymm
        · intro t ht
          have htbar : K.mkQ t ∈ Nbar := hTbar_le_Nbar ht
          rcases Submodule.mem_map.mp htbar with ⟨n, hnN, hnt⟩
          have hsubK : t - n ∈ K := by
            rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hnt, sub_self]
          have hnT : n ∈ T := by
            have h1 : t - (t - n) ∈ T := T.sub_mem ht (hKT hsubK)
            simpa using h1
          have hdecomp : t = n + (t - n) := by abel
          rw [hdecomp]
          exact Submodule.add_mem_sup ⟨hnT, hnN⟩ hsubK
        · exact sup_le inf_le_left hKT
      have hNT_le_K : submoduleProd N T ≤ K := by
        have hmap : (submoduleProd N T).map K.mkQ = ⊥ := by
          rw [hM.isQuasiProjective.map_mkQ_submoduleProd hK_fi N T, hT_map]
          exact hNbar_Tbar
        intro z hz
        have hmem : K.mkQ z ∈ (⊥ : Submodule R (M ⧸ K)) :=
          hmap ▸ Submodule.mem_map_of_mem hz
        exact (Submodule.Quotient.mk_eq_zero K).mp hmem
      have hTN_le_A : T ⊓ N ≤ relRightAnn N (submoduleProd P N) := by
        rw [relRightAnn_def]
        refine le_inf ?_ inf_le_right
        rw [hM.le_rightAnnSubmodule_iff, hM.submoduleProd_assoc, eq_bot_iff]
        have h1 : submoduleProd N (T ⊓ N) ≤ K :=
          (submoduleProd_mono_right N inf_le_left).trans hNT_le_K
        exact (submoduleProd_mono_right P h1).trans (hM.submoduleProd_rightAnnSubmodule P).le
      have hPTN_ne : submoduleProd P (T ⊓ N) ≠ ⊥ := by
        intro hbot
        have hTN_le_K : T ⊓ N ≤ K := hM.le_rightAnnSubmodule_iff.mpr hbot
        have hT_le_K : T ≤ K := by
          rw [hT_mod]
          exact sup_le hTN_le_K le_rfl
        apply hTbar_ne
        rw [← hT_map, eq_bot_iff]
        rintro _ ⟨t, htT, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero K).mpr (hT_le_K htT)
      change submoduleProd P (relRightAnn N (submoduleProd P N)) ≠ ⊥
      intro hbot
      exact hPTN_ne (le_bot_iff.mp ((submoduleProd_mono_right P hTN_le_A).trans hbot.le))

/-- **Proposition 4.13 (repaired, `subm`)**: Let `M` be `M^(Λ)`-projective with ACC on annihilators,
and let `N ≤ M` be a nonzero fully invariant locally nilpotent submodule such that
`relLeftAnn N (submodulePow N j) = ⊥` for all `j > 0`. Then there exists a sequence
`A : ℕ → Submodule R M` of submodules of `N` such that:
1. `A_0 _M ⋯ _M A_k ≠ ⊥` for all `k : ℕ`, and
2. `(A_0 _M ⋯ _M A_k) _M A_n = ⊥` whenever `n ≤ k`. -/
theorem IsCoprodProjective.exists_subm_seq_of_isLocallyNilpotent
    (hM : IsCoprodProjective R M) (hacc : HasAnnihilatorACC R M)
    {N : Submodule R M} (hN_fi : N.IsFullyInvariant) (hN_ne : N ≠ ⊥)
    (hN_loc : IsLocallyNilpotentSubmodule N)
    (hl : ∀ j > 0, relLeftAnn N (submodulePow N j) = ⊥) :
    ∃ A : ℕ → Submodule R M,
      (∀ i, A i ≤ N) ∧
      (∀ k, submoduleListProd ((List.range (k + 1)).map A) ≠ ⊥) ∧
      (∀ k n, n ≤ k →
        submoduleProd (submoduleListProd ((List.range (k + 1)).map A)) (A n) = ⊥) := by
  have hl1 : relLeftAnn N N = ⊥ := by
    simpa [submodulePow_one] using hl 1 Nat.one_pos
  refine ⟨fun i ↦ (submSeq N i).1, fun i ↦ submSeq_fst_le N i, ?_, ?_⟩
  · intro k
    rw [← hM.submSeq_snd_eq_listProd N k]
    exact hM.submSeq_snd_ne_bot hacc hN_ne hN_loc hl1 k
  · intro k n hnk
    rw [← hM.submSeq_snd_eq_listProd N k]
    cases n with
    | zero =>
        rw [eq_bot_iff]
        have hA0 : (submSeq N 0).1 ≤ rightAnnSubmodule N := by
          rw [submSeq, relRightAnn_def]
          exact inf_le_left
        exact (submoduleProd_mono (submSeq_snd_le N k) hA0).trans
          (hM.submoduleProd_rightAnnSubmodule N).le
    | succ m =>
        rw [eq_bot_iff]
        have hPk_le : (submSeq N k).2 ≤ submoduleProd (submSeq N m).2 N := by
          have h1 : (submSeq N k).2 ≤ (submSeq N (m + 1)).2 :=
            hM.submSeq_snd_anti hN_fi hnk
          exact h1.trans (submoduleProd_mono_right (submSeq N m).2 (submSeq_fst_le N (m + 1)))
        have hAm : (submSeq N (m + 1)).1 ≤ rightAnnSubmodule (submoduleProd (submSeq N m).2 N) := by
          rw [submSeq, relRightAnn_def]
          exact inf_le_left
        exact (submoduleProd_mono hPk_le hAm).trans
          (hM.submoduleProd_rightAnnSubmodule (submoduleProd (submSeq N m).2 N)).le

end Proposition413

end Papers.arxiv_2109_14043

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan M S Shlaka, "Local Systems of Simple
   Locally Finite Associative Algebras", arXiv:2101.02276, https://arxiv.org/abs/2101.02276.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02276.LocalSystems
public import Papers.arxiv_2101_02276.MatrixLift

/-!
# Perfect Local Systems and Maximal Ideals

Formalizes Section 4 of `arXiv:2101.02276`:
- `exists_isPerfectLocalSystem`: **Theorem (`thm:Perfect local system`)** — every simple locally
  finite associative algebra `A` over an algebraically closed field `F` possesses a perfect local
  system `{A_α^∞}_{α ∈ Γ}`.
- `exists_le_inf_jacobson_eq_bot_of_isLocalSystem` &
  `exists_lt_inf_jacobson_eq_bot_of_isLocalSystem`: **Lemma (`lem:BavStr&BavRow`) part 1** —
  for every `α ∈ Γ`, there exists `ζ ∈ Γ` with `A_α ⊂ A_ζ` and `A_α ∩ rad A_ζ = 0`.
- `exists_forall_le_inf_jacobson_eq_bot`: **Lemma (`lem:BavStr&BavRow`) part 2** — for every
  `α ∈ Γ` in a perfect local system, there exists `α' ∈ Γ` such that `rad A_β ∩ A_α = 0` for all
  `β ≥ α'`.
- `exists_le_maximal_inf_eq_bot`: **Theorem (`thm:Maximal ideal`)** — for every `α ∈ Γ`, there
  exists `γ ∈ Γ` with `A_α ⊂ A_γ` and a maximal two-sided algebra ideal `M_γ` of `A_γ` such that
  `M_γ ∩ A_α = 0`.
- `exists_isPerfectLocalSystem_rank_ge`: **Theorem (`thm:simple has perfect local`)** — every
  infinite-dimensional simple locally finite associative algebra `A` over `F` has a perfect local
  system of arbitrarily large rank `≥ N`.

## Source correspondence

- `arXiv:2101.02276`, Section 4 (`thm:Perfect local system`, `lem:BavStr&BavRow`,
  `thm:Maximal ideal`, `thm:simple has perfect local`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02276

open Algebra (AlgebraIdeal)

section Section4

universe uF uA

variable {F : Type uF} {A : Type uA} [Field F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

private def jacobsonIdeal (B : NonUnitalSubalgebra F A) : AlgebraIdeal F B where
  toTwoSidedIdeal := TauCeti.nonUnitalJacobson F B
  smul_mem' c {x} hx := by
    have hx' : x ∈ TauCeti.nonUnitalJacobson F B := by simpa using hx
    have hgoal : c • x ∈ TauCeti.nonUnitalJacobson F B :=
      TauCeti.smul_mem_nonUnitalJacobson F B c hx'
    simpa using hgoal

private lemma subalgPow_eq_bot_of_le_jacobson
    {B₁ B₂ : NonUnitalSubalgebra F A} [FiniteDimensional F B₂]
    (hle : B₁ ≤ (jacobsonIdeal B₂).toNonUnitalSubalgebra.map
      (NonUnitalSubalgebraClass.subtype B₂)) :
    ∃ N : ℕ, 1 ≤ N ∧ subalgPow B₁ N = ⊥ := by
  obtain ⟨N, hN1, hnil⟩ := exists_nilpotent_nonUnitalJacobson (F := F) B₂
  have hspan : ∀ m : ℕ, 1 ≤ m → ∀ y ∈ subalgPow B₁ m,
      y ∈ Submodule.span F {z : A | ∃ (a : B₂) (l : List B₂), l.length + 1 = m ∧
        a ∈ TauCeti.nonUnitalJacobson F B₂ ∧
        (∀ w ∈ l, w ∈ TauCeti.nonUnitalJacobson F B₂) ∧
        z = ((nonUnitalChainProd a l : B₂) : A)} := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro y hy
      have hy₂ := hle hy
      rw [NonUnitalSubalgebra.mem_map] at hy₂
      rcases hy₂ with ⟨a, ha, rfl⟩
      refine Submodule.subset_span ⟨a, [], rfl, ha, ?_, rfl⟩
      intro _ h
      exact (List.not_mem_nil h).elim
    | succ k hk ih =>
      intro y hy
      rw [← NonUnitalSubalgebra.mem_toSubmodule, subalgPow_succ_toSubmodule B₁ hk] at hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨u, hu, v, hv, rfl⟩
        have hu₂ := hle hu
        rw [NonUnitalSubalgebra.mem_map] at hu₂
        rcases hu₂ with ⟨a, ha, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ (ih v hv)
        · rintro _ ⟨b, l, hl, hb, hbl, rfl⟩
          refine Submodule.subset_span ⟨a, b :: l, by simp [hl], ha, ?_, rfl⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hwl
          · exact hb
          · exact hbl w hwl
        · simp
        · intro x₁ x₂ _ _ hx₁ hx₂
          rw [mul_add]
          exact add_mem hx₁ hx₂
        · intro c x₁ _ hx₁
          rw [mul_smul_comm]
          exact Submodule.smul_mem _ c hx₁
      · exact zero_mem _
      · intro x₁ x₂ _ _ hx₁ hx₂
        exact add_mem hx₁ hx₂
      · intro c x₁ _ hx₁
        exact Submodule.smul_mem _ c hx₁
  refine ⟨N, hN1, ?_⟩
  ext y
  rw [NonUnitalAlgebra.mem_bot]
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ zero_mem _⟩
  have hy_span := hspan N hN1 y hy
  have hbot : Submodule.span F {z : A | ∃ (a : B₂) (l : List B₂), l.length + 1 = N ∧
      a ∈ TauCeti.nonUnitalJacobson F B₂ ∧
      (∀ w ∈ l, w ∈ TauCeti.nonUnitalJacobson F B₂) ∧
      z = ((nonUnitalChainProd a l : B₂) : A)} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨a, l, hl, ha, hbl, rfl⟩
    rw [hnil a l (by omega) ha hbl]
    rfl
  rw [hbot, Submodule.mem_bot] at hy_span
  exact hy_span

/-- Taking the stabilized power core `perfectCore (S i) = ⋂_{n ≥ 1} (S i)^n` of every member of a
local system of a simple locally finite algebra produces a perfect local system. -/
theorem isPerfectLocalSystem_perfectCore
    [IsAlgClosed F] [IsSimpleRing A]
    {ι : Type*} {S : ι → NonUnitalSubalgebra F A} (hS : IsLocalSystem S) :
    IsPerfectLocalSystem (fun i ↦ perfectCore (S i)) := by
  have hfin : ∀ i, FiniteDimensional F (perfectCore (S i)) := by
    intro i
    have hfin_i : FiniteDimensional F (S i).toSubmodule := hS.1 i
    have hle : (perfectCore (S i)).toSubmodule ≤ (S i).toSubmodule := perfectCore_le (S i) le_rfl
    exact FiniteDimensional.of_injective
      (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hdir : Directed (· ≤ ·) (fun i ↦ perfectCore (S i)) := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := hS.2.1 i j
    exact ⟨k, perfectCore_mono hik, perfectCore_mono hjk⟩
  have hnonempty_ι : Nonempty ι := by
    obtain ⟨x, _⟩ := exists_ne (0 : A)
    have hx : x ∈ (⋃ i, (S i : Set A)) := by rw [hS.2.2]; trivial
    rcases Set.mem_iUnion.mp hx with ⟨i₀, _⟩
    exact ⟨i₀⟩
  obtain ⟨i₀⟩ := hnonempty_ι
  let IU : AlgebraIdeal F A :=
    { toTwoSidedIdeal := TwoSidedIdeal.mk' (⋃ i, (perfectCore (S i) : Set A))
        (Set.mem_iUnion.mpr ⟨i₀, (perfectCore (S i₀)).zero_mem⟩)
        (fun hx hy ↦ by
          rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
          rcases Set.mem_iUnion.mp hy with ⟨j, hyj⟩
          obtain ⟨k, hik, hjk⟩ := hS.2.1 i j
          exact Set.mem_iUnion.mpr ⟨k,
            (perfectCore (S k)).add_mem (perfectCore_mono hik hxi) (perfectCore_mono hjk hyj)⟩)
        (fun hx ↦ by
          rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
          exact Set.mem_iUnion.mpr ⟨i, (perfectCore (S i)).neg_mem hxi⟩)
        (fun {a x} hx ↦ by
          rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
          have ha_mem : a ∈ (⋃ j, (S j : Set A)) := by rw [hS.2.2]; trivial
          rcases Set.mem_iUnion.mp ha_mem with ⟨j, haj⟩
          obtain ⟨k, hik, hjk⟩ := hS.2.1 i j
          have hak : a ∈ S k := hjk haj
          have hxk : x ∈ perfectCore (S k) := perfectCore_mono hik hxi
          have hfin_k : FiniteDimensional F (S k) := hS.1 k
          obtain ⟨N, hN1, hstab, hcore⟩ := exists_perfectCore_eq_subalgPow (S k)
          rw [hcore] at hxk
          have hmul : a * x ∈ subalgPow (S k) (N + 1) := by
            rw [← NonUnitalSubalgebra.mem_toSubmodule, subalgPow_succ_toSubmodule (S k) hN1]
            exact mul_mem_subalgMul hak hxk
          rw [hstab (N + 1) (Nat.le_succ N), ← hcore] at hmul
          exact Set.mem_iUnion.mpr ⟨k, hmul⟩)
        (fun {x a} hx ↦ by
          rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
          have ha_mem : a ∈ (⋃ j, (S j : Set A)) := by rw [hS.2.2]; trivial
          rcases Set.mem_iUnion.mp ha_mem with ⟨j, haj⟩
          obtain ⟨k, hik, hjk⟩ := hS.2.1 i j
          have hak : a ∈ S k := hjk haj
          have hxk : x ∈ perfectCore (S k) := perfectCore_mono hik hxi
          have hfin_k : FiniteDimensional F (S k) := hS.1 k
          obtain ⟨N, hN1, hstab, hcore⟩ := exists_perfectCore_eq_subalgPow (S k)
          rw [hcore] at hxk
          have hak1 : a ∈ subalgPow (S k) 1 := by rwa [subalgPow_one]
          have hmul : x * a ∈ subalgPow (S k) (N + 1) := by
            rw [← NonUnitalSubalgebra.mem_toSubmodule,
              ← subalgMul_subalgPow_eq (S k) hN1 le_rfl]
            exact mul_mem_subalgMul hxk hak1
          rw [hstab (N + 1) (Nat.le_succ N), ← hcore] at hmul
          exact Set.mem_iUnion.mpr ⟨k, hmul⟩)
      smul_mem' := fun c {x} hx ↦ by
        have hx' : x ∈ (⋃ i, (perfectCore (S i) : Set A)) := by simpa using hx
        have hgoal : c • x ∈ (⋃ i, (perfectCore (S i) : Set A)) := by
          rcases Set.mem_iUnion.mp hx' with ⟨i, hxi⟩
          exact Set.mem_iUnion.mpr ⟨i, (perfectCore (S i)).smul_mem c hxi⟩
        simpa using hgoal }
  have hIU_top : IU.toTwoSidedIdeal = ⊤ := by
    refine (IsSimpleRing.simple.eq_bot_or_eq_top _).resolve_left fun hbot ↦ ?_
    obtain ⟨i, hnot_rn⟩ := exists_not_isResiduallyNilpotent hS
    apply hnot_rn
    rw [isResiduallyNilpotentAlgebra_iff_perfectCore_eq_bot]
    ext x
    rw [NonUnitalAlgebra.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ zero_mem _⟩
    have hxIU : x ∈ IU.toTwoSidedIdeal := by
      simp only [IU, TwoSidedIdeal.mem_mk', Set.mem_iUnion]
      exact ⟨i, hx⟩
    rw [hbot, TwoSidedIdeal.mem_bot] at hxIU
    exact hxIU
  have huniv : (⋃ i, (perfectCore (S i) : Set A)) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    have hxIU : x ∈ IU.toTwoSidedIdeal := hIU_top ▸ TwoSidedIdeal.mem_top (R := A)
    simpa only [IU, TwoSidedIdeal.mem_mk'] using hxIU
  refine ⟨⟨hfin, hdir, huniv⟩, fun i ↦ ?_⟩
  have hfin_i : FiniteDimensional F (S i) := hS.1 i
  exact isPerfectAlgebra_perfectCore (S i)

/-- **Theorem 4.1 (`thm:Perfect local system`)**: Any simple locally finite associative algebra
over an algebraically closed field `F` possesses a perfect local system. -/
theorem exists_isPerfectLocalSystem
    [IsAlgClosed F] [IsSimpleRing A] (hA : IsLocallyFinite F A) :
    ∃ (ι : Type uA) (P : ι → NonUnitalSubalgebra F A), IsPerfectLocalSystem P :=
  ⟨{B : NonUnitalSubalgebra F A // FiniteDimensional F B}, _,
    isPerfectLocalSystem_perfectCore (isLocalSystem_finiteDimensionalSubalgebras (F := F) hA)⟩

/-- **Lemma 4.2(1) (`lem:BavStr&BavRow`, weak inclusion)**: In a local system `{A_α}_{α ∈ ι}` of
a simple locally finite algebra `A`, for each `α` there exists `ζ` with `A_α ≤ A_ζ` and
`A_α ∩ rad A_ζ = 0`. -/
theorem exists_le_inf_jacobson_eq_bot_of_isLocalSystem
    [IsAlgClosed F] [IsSimpleRing A]
    {ι : Type*} {S : ι → NonUnitalSubalgebra F A} (hS : IsLocalSystem S)
    (α : ι) :
    ∃ ζ : ι, ∃ hαζ : S α ≤ S ζ,
      ∀ x : A, ∀ hxα : x ∈ S α,
        (⟨x, hαζ hxα⟩ : S ζ) ∈ TauCeti.nonUnitalJacobson F (S ζ) → x = 0 := by
  classical
  have : FiniteDimensional F (S α).toSubmodule := hS.1 α
  let Sα := fun β : {j : ι // (S α).toSubmodule ≤ (S j).toSubmodule} ↦ S β.1
  have hSα : IsLocalSystem Sα := isLocalSystem_restrict_le hS (S α).toSubmodule
  have hrad_iInf :
      (⨅ β : {j : ι // (S α).toSubmodule ≤ (S j).toSubmodule},
        (jacobsonIdeal (S β.1)).toNonUnitalSubalgebra.map
          (NonUnitalSubalgebraClass.subtype (S β.1))) = ⊥ := by
    rcases iInf_algebraIdeal_eq_bot_or_exists_le hSα (fun β ↦ jacobsonIdeal (S β.1)) with
      hbot | hex
    · exact hbot
    · exfalso
      obtain ⟨k, hnot_rn⟩ := exists_not_isResiduallyNilpotent hSα
      apply hnot_rn
      obtain ⟨β, hkβ⟩ := hex k
      have hfin_β : FiniteDimensional F (S β.1) := hS.1 β.1
      obtain ⟨N, hN1, hpow_bot⟩ := subalgPow_eq_bot_of_le_jacobson hkβ
      rw [isResiduallyNilpotentAlgebra_iff_perfectCore_eq_bot]
      exact eq_bot_iff.mpr ((perfectCore_le (S k.1) hN1).trans (le_of_eq hpow_bot))
  let V (β : {j : ι // (S α).toSubmodule ≤ (S j).toSubmodule}) : Submodule F (S α) :=
    { carrier := {x : S α | (⟨(x : A), β.2 x.2⟩ : S β.1) ∈ TauCeti.nonUnitalJacobson F (S β.1)}
      zero_mem' := (TauCeti.nonUnitalJacobson F (S β.1)).zero_mem
      add_mem' := fun hx hy ↦ (TauCeti.nonUnitalJacobson F (S β.1)).add_mem hx hy
      smul_mem' := fun c _ hx ↦ TauCeti.smul_mem_nonUnitalJacobson F (S β.1) c hx }
  have hV_anti : ∀ {β₁ β₂ : {j : ι // (S α).toSubmodule ≤ (S j).toSubmodule}},
      S β₁.1 ≤ S β₂.1 → V β₂ ≤ V β₁ := by
    intro β₁ β₂ h₁₂ x hx₂
    have hfin₂ : FiniteDimensional F (S β₂.1) := hS.1 β₂.1
    exact nonUnitalJacobson_inf_le (F := F) h₁₂ (β₁.2 x.2) hx₂
  have hex_dim : ∃ d : ℕ, ∃ β : {j : ι // (S α).toSubmodule ≤ (S j).toSubmodule},
      Module.finrank F (V β) = d :=
    ⟨_, ⟨α, le_rfl⟩, rfl⟩
  obtain ⟨β₀, hβ₀_dim⟩ := Nat.find_spec hex_dim
  refine ⟨β₀.1, β₀.2, fun x hxα hxrad ↦ ?_⟩
  by_contra hx0
  have hx_not_all : ¬ ∀ β : {j : ι // (S α).toSubmodule ≤ (S j).toSubmodule},
      x ∈ (jacobsonIdeal (S β.1)).toNonUnitalSubalgebra.map
        (NonUnitalSubalgebraClass.subtype (S β.1)) := by
    intro hall
    have hx_iInf : x ∈ (⨅ β : {j : ι // (S α).toSubmodule ≤ (S j).toSubmodule},
        (jacobsonIdeal (S β.1)).toNonUnitalSubalgebra.map
          (NonUnitalSubalgebraClass.subtype (S β.1))) :=
      NonUnitalAlgebra.mem_iInf.mpr hall
    rw [hrad_iInf, NonUnitalAlgebra.mem_bot] at hx_iInf
    exact hx0 hx_iInf
  push Not at hx_not_all
  obtain ⟨β₁, hx_not_β₁⟩ := hx_not_all
  obtain ⟨ζ, h₀ζ, h₁ζ⟩ := hSα.2.1 β₀ β₁
  have hle_V₀ : V ζ ≤ V β₀ := hV_anti h₀ζ
  have hnot_mem_Vζ : (⟨x, hxα⟩ : S α) ∉ V ζ := by
    intro hxζ
    have hxβ₁ : (⟨x, hxα⟩ : S α) ∈ V β₁ := hV_anti h₁ζ hxζ
    exact hx_not_β₁ (NonUnitalSubalgebra.mem_map.mpr
      ⟨⟨x, β₁.2 hxα⟩, hxβ₁, rfl⟩)
  have hlt_V : V ζ < V β₀ :=
    lt_of_le_of_ne hle_V₀ fun heq ↦ hnot_mem_Vζ (heq ▸ hxrad)
  have hfin_α : FiniteDimensional F (S α) := hS.1 α
  have hlt_dim : Module.finrank F (V ζ) < Module.finrank F (V β₀) := by
    refine lt_of_le_of_ne (Submodule.finrank_mono hlt_V.le) fun heq ↦ hlt_V.ne ?_
    exact Submodule.eq_of_le_of_finrank_eq hlt_V.le heq
  rw [hβ₀_dim] at hlt_dim
  exact Nat.find_min hex_dim hlt_dim ⟨ζ, rfl⟩

/-- **Lemma 4.2(1) (`lem:BavStr&BavRow`, strict inclusion)**: For an infinite-dimensional simple
locally finite algebra `A`, for each `α` there exists `ζ` with `A_α < A_ζ` and
`A_α ∩ rad A_ζ = 0`. -/
theorem exists_lt_inf_jacobson_eq_bot_of_isLocalSystem
    [IsAlgClosed F] [IsSimpleRing A] (hinf : ¬ FiniteDimensional F A)
    {ι : Type*} {S : ι → NonUnitalSubalgebra F A} (hS : IsLocalSystem S)
    (α : ι) :
    ∃ ζ : ι, S α < S ζ ∧ ∃ hαζ : S α ≤ S ζ,
      ∀ x : A, ∀ hxα : x ∈ S α,
        (⟨x, hαζ hxα⟩ : S ζ) ∈ TauCeti.nonUnitalJacobson F (S ζ) → x = 0 := by
  obtain ⟨β₀, hαβ₀, hbot₀⟩ := exists_le_inf_jacobson_eq_bot_of_isLocalSystem hS α
  have hex_not : ∃ y : A, y ∉ S α := by
    by_contra hall
    push Not at hall
    have htop : (S α).toSubmodule = ⊤ :=
      Submodule.eq_top_iff'.mpr fun y ↦ hall y
    have : FiniteDimensional F (S α).toSubmodule := hS.1 α
    let e := (LinearEquiv.ofTop (S α).toSubmodule htop).symm
    exact hinf (FiniteDimensional.of_injective e.toLinearMap e.injective)
  obtain ⟨y, hy_not⟩ := hex_not
  have hy_mem : y ∈ (⋃ i, (S i : Set A)) := by rw [hS.2.2]; trivial
  rcases Set.mem_iUnion.mp hy_mem with ⟨δ, hyδ⟩
  obtain ⟨ζ, hβ₀ζ, hδζ⟩ := hS.2.1 β₀ δ
  have hαζ : S α ≤ S ζ := hαβ₀.trans hβ₀ζ
  have hfin_ζ : FiniteDimensional F (S ζ) := hS.1 ζ
  refine ⟨ζ, lt_of_le_of_ne hαζ fun heq ↦ hy_not (heq ▸ hδζ hyδ), hαζ, fun x hxα hxrad ↦ ?_⟩
  have hxβ₀ : (⟨x, hαβ₀ hxα⟩ : S β₀) ∈ TauCeti.nonUnitalJacobson F (S β₀) := by
    have hsub : (⟨((⟨x, hαβ₀ hxα⟩ : S β₀) : A), hβ₀ζ (hαβ₀ hxα)⟩ : S ζ) = ⟨x, hαζ hxα⟩ :=
      Subtype.ext rfl
    exact nonUnitalJacobson_inf_le (F := F) hβ₀ζ (hαβ₀ hxα) (hsub ▸ hxrad)
  exact hbot₀ x hxα hxβ₀

/-- **Lemma 4.2(2) (`lem:BavStr&BavRow` part 2)**: If `{A_α}_{α ∈ ι}` is a perfect local system
of `A`, then for each `α` there exists `α'` with `A_α ≤ A_{α'}` such that `rad A_β ∩ A_α = 0` for
all `β` with `A_{α'} ≤ A_β`. -/
theorem exists_forall_le_inf_jacobson_eq_bot
    [IsAlgClosed F] [IsSimpleRing A]
    {ι : Type*} {S : ι → NonUnitalSubalgebra F A} (hS : IsPerfectLocalSystem S)
    (α : ι) :
    ∃ α' : ι, S α ≤ S α' ∧
      ∀ (β : ι) (hαβ : S α ≤ S β), S α' ≤ S β →
        ∀ x : A, ∀ hxα : x ∈ S α,
          (⟨x, hαβ hxα⟩ : S β) ∈ TauCeti.nonUnitalJacobson F (S β) → x = 0 := by
  obtain ⟨α', hαα', hbot⟩ := exists_le_inf_jacobson_eq_bot_of_isLocalSystem hS.1 α
  refine ⟨α', hαα', fun β hαβ hα'β x hxα hxrad ↦ ?_⟩
  have hfin_β : FiniteDimensional F (S β) := hS.1.1 β
  have hsub : (⟨((⟨x, hαα' hxα⟩ : S α') : A), hα'β (hαα' hxα)⟩ : S β) = ⟨x, hαβ hxα⟩ :=
    Subtype.ext rfl
  have hxα' : (⟨x, hαα' hxα⟩ : S α') ∈ TauCeti.nonUnitalJacobson F (S α') :=
    nonUnitalJacobson_inf_le (F := F) hα'β (hαα' hxα) (hsub ▸ hxrad)
  exact hbot x hxα hxα'

/-- **Theorem 4.3 (`thm:Maximal ideal`)**: Let `{A_α}_{α ∈ ι}` be a local system of an
infinite-dimensional simple locally finite associative algebra `A` over `F`. Then for each
`α ∈ ι`, there exists `γ ∈ ι` with `A_α < A_γ` and a maximal two-sided algebra ideal `M_γ` of
`A_γ` such that `M_γ ∩ A_α = 0`. -/
theorem exists_le_maximal_inf_eq_bot
    [IsAlgClosed F] [IsSimpleRing A] (hinf : ¬ FiniteDimensional F A)
    {ι : Type*} {S : ι → NonUnitalSubalgebra F A} (hS : IsLocalSystem S)
    (α : ι) :
    ∃ γ : ι, S α < S γ ∧
      ∃ M : AlgebraIdeal F (S γ), IsMaximalAlgebraIdeal M ∧
        ∀ x : A, ∀ hxγ : x ∈ S γ, (⟨x, hxγ⟩ : S γ) ∈ M → x ∈ S α → x = 0 := by
  classical
  obtain ⟨ζ, hαζ_lt, hαζ, hα_rad⟩ := exists_lt_inf_jacobson_eq_bot_of_isLocalSystem hinf hS α
  have hfin_ζ : FiniteDimensional F (S ζ) := hS.1 ζ
  by_cases hα_bot : S α = ⊥
  · have hnt_ζ : Nontrivial (S ζ) := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      apply hαζ_lt.ne
      ext x
      rw [hα_bot, NonUnitalAlgebra.mem_bot]
      refine ⟨fun hx0 ↦ hx0 ▸ zero_mem _, fun hx ↦ ?_⟩
      exact congrArg (Subtype.val : S ζ → A) (Subsingleton.elim (⟨x, hx⟩ : S ζ) 0)
    have hbot_ne_top : (⊥ : AlgebraIdeal F (S ζ)) ≠ ⊤ := by
      intro htop
      obtain ⟨u, v, huv⟩ := exists_pair_ne (S ζ)
      have hu : u ∈ (⊥ : AlgebraIdeal F (S ζ)) := htop ▸ AlgebraIdeal.mem_top
      have hv : v ∈ (⊥ : AlgebraIdeal F (S ζ)) := htop ▸ AlgebraIdeal.mem_top
      simp only [AlgebraIdeal.mem_bot] at hu hv
      exact huv (hu.trans hv.symm)
    obtain ⟨M, hMmax, _⟩ := AlgebraIdeal.exists_maximal_ge hbot_ne_top
    refine ⟨ζ, hαζ_lt, M, hMmax, fun x _ _ hxα ↦ ?_⟩
    rw [hα_bot, NonUnitalAlgebra.mem_bot] at hxα
    exact hxα
  · let Dβ := fun β : {j : ι // (S ζ).toSubmodule ≤ (S j).toSubmodule} ↦
      @finiteAlgQuotData F _ _ (S β.1) _ _ _ _ (hS.1 β.1)
    by_cases hex_good :
        ∃ (β : {j : ι // (S ζ).toSubmodule ≤ (S j).toSubmodule}),
          ∃ j : Fin (Dβ β).blockCount,
            ∀ x : A, ∀ hxζ : x ∈ S ζ,
              (⟨x, β.2 hxζ⟩ : S β.1) ∈ (Dβ β).maxBlockIdeal j →
              (⟨x, hxζ⟩ : S ζ) ∈ TauCeti.nonUnitalJacobson F (S ζ)
    · rcases hex_good with ⟨β, j, hj⟩
      refine ⟨β.1, lt_of_lt_of_le hαζ_lt β.2, (Dβ β).maxBlockIdeal j,
        isMaximalAlgebraIdeal_maxBlockIdeal (Dβ β) j, fun x hxβ hxM hxα ↦ ?_⟩
      have hxζ : x ∈ S ζ := hαζ hxα
      have hxM' : (⟨x, β.2 hxζ⟩ : S β.1) ∈ (Dβ β).maxBlockIdeal j := hxM
      exact hα_rad x hxα (hj x hxζ hxM')
    · exfalso
      push Not at hex_good
      let Sζ := fun β : {j : ι // (S ζ).toSubmodule ≤ (S j).toSubmodule} ↦ S β.1
      have hSζ : IsLocalSystem Sζ := isLocalSystem_restrict_le hS (S ζ).toSubmodule
      let Dζ := finiteAlgQuotData (F := F) (S ζ)
      have hex_k : ∀ β : {j : ι // (S ζ).toSubmodule ≤ (S j).toSubmodule},
          ∃ (j : Fin (Dβ β).blockCount)
            (k : Fin Dζ.blockCount),
            (¬ ∀ x : A, ∀ hxζ : x ∈ S ζ,
              (⟨x, β.2 hxζ⟩ : S β.1) ∈ (Dβ β).maxBlockIdeal j) ∧
            (⟨(Dζ.blockIdem k : A), β.2 (Dζ.blockIdem k).2⟩ : S β.1) ∈
              (Dβ β).maxBlockIdeal j := by
        intro β
        have hex_j : ∃ j : Fin (Dβ β).blockCount,
            ¬ ∀ x : A, ∀ hxζ : x ∈ S ζ,
              (⟨x, β.2 hxζ⟩ : S β.1) ∈ (Dβ β).maxBlockIdeal j := by
          by_contra hall_j
          push Not at hall_j
          apply hα_bot
          ext x
          rw [NonUnitalAlgebra.mem_bot]
          refine ⟨fun hxα ↦ ?_, fun hx0 ↦ hx0 ▸ zero_mem _⟩
          have hxζ : x ∈ S ζ := hαζ hxα
          have hx_radβ : (⟨x, β.2 hxζ⟩ : S β.1) ∈ TauCeti.nonUnitalJacobson F (S β.1) := by
            rw [← (Dβ β).ker_quotHom]
            refine funext fun j ↦ ?_
            rw [Pi.zero_apply, ← mem_maxBlockIdeal_iff]
            exact hall_j j x hxζ
          exact hα_rad x hxα
            (@nonUnitalJacobson_inf_le F _ A _ _ _ _ (S ζ) (S β.1) (hS.1 β.1) β.2 x hxζ hx_radβ)
        obtain ⟨j₀, hj₀_not_all⟩ := hex_j
        obtain ⟨x₀, hx₀ζ, hx₀M, hx₀_not_rad⟩ := hex_good β j₀
        let K : AlgebraIdeal F (S ζ) :=
          ((Dβ β).maxBlockIdeal j₀).comap (NonUnitalSubalgebra.inclusion β.2)
        have hK_not_rad : ¬ (K.toTwoSidedIdeal ≤ TauCeti.nonUnitalJacobson F (S ζ)) := by
          intro hle
          apply hx₀_not_rad
          apply hle
          have hx₀K : (⟨x₀, hx₀ζ⟩ : S ζ) ∈ K := hx₀M
          exact hx₀K
        obtain ⟨k, hkK⟩ := exists_blockIdeal_le_of_not_le_jacobson Dζ hK_not_rad
        refine ⟨j₀, k, hj₀_not_all, ?_⟩
        have hidem_K : Dζ.blockIdem k ∈ K :=
          hkK (AlgebraIdeal.subset_span (Set.mem_singleton _))
        exact hidem_K
      let Γk (k : Fin Dζ.blockCount) :
          Set {j : ι // (S ζ).toSubmodule ≤ (S j).toSubmodule} :=
        {β | ∃ j : Fin (Dβ β).blockCount,
            (¬ ∀ x : A, ∀ hxζ : x ∈ S ζ,
              (⟨x, β.2 hxζ⟩ : S β.1) ∈ (Dβ β).maxBlockIdeal j) ∧
            (⟨(Dζ.blockIdem k : A), β.2 (Dζ.blockIdem k).2⟩ : S β.1) ∈
              (Dβ β).maxBlockIdeal j}
      obtain ⟨k₀, _, hSk₀⟩ := isLocalSystem_of_finite_iUnion hSζ Finset.univ Γk (by
        intro β
        obtain ⟨j, k, hj1, hj2⟩ := hex_k β
        exact ⟨k, Finset.mem_univ k, j, hj1, hj2⟩)
      have hex_j_k₀ : ∀ β : Γk k₀,
          ∃ j : Fin (Dβ β.1).blockCount,
            (¬ ∀ x : A, ∀ hxζ : x ∈ S ζ,
              (⟨x, β.1.2 hxζ⟩ : S β.1.1) ∈
                (Dβ β.1).maxBlockIdeal j) ∧
            (⟨(Dζ.blockIdem k₀ : A), β.1.2 (Dζ.blockIdem k₀).2⟩ : S β.1.1) ∈
              (Dβ β.1).maxBlockIdeal j :=
        fun β ↦ β.2
      choose j₀ hj₀_avoid hj₀_mem using hex_j_k₀
      let I (β : Γk k₀) : AlgebraIdeal F (S β.1.1) :=
        (Dβ β.1).maxBlockIdeal (j₀ β)
      have hinf_ne_bot :
          (⨅ β : Γk k₀, (I β).toNonUnitalSubalgebra.map
            (NonUnitalSubalgebraClass.subtype (S β.1.1))) ≠ ⊥ := by
        intro hbot
        have hidem_iInf : (Dζ.blockIdem k₀ : A) ∈
            (⨅ β : Γk k₀, (I β).toNonUnitalSubalgebra.map
              (NonUnitalSubalgebraClass.subtype (S β.1.1))) := by
          rw [NonUnitalAlgebra.mem_iInf]
          intro β
          have hfin_β : FiniteDimensional F (S β.1.1) := hS.1 β.1.1
          exact NonUnitalSubalgebra.mem_map.mpr ⟨_, hj₀_mem β, rfl⟩
        rw [hbot, NonUnitalAlgebra.mem_bot] at hidem_iInf
        have h0 : Dζ.blockIdem k₀ = 0 := Subtype.ext hidem_iInf
        have h1 : Dζ.quotHom (Dζ.blockIdem k₀) k₀ = 0 := by rw [h0, map_zero, Pi.zero_apply]
        rw [Dζ.quotHom_blockIdem k₀, Pi.single_eq_same] at h1
        exact one_ne_zero h1
      rcases iInf_algebraIdeal_eq_bot_or_exists_le hSk₀ I with hbot | hex_le
      · exact hinf_ne_bot hbot
      · have hex_β₀ : Nonempty (Γk k₀) := by
          obtain ⟨x, _⟩ := exists_ne (0 : A)
          have hx : x ∈ (⋃ β : Γk k₀, (S β.1.1 : Set A)) := by rw [hSk₀.2.2]; trivial
          rcases Set.mem_iUnion.mp hx with ⟨β₀, _⟩
          exact ⟨β₀⟩
        obtain ⟨β₀⟩ := hex_β₀
        obtain ⟨δ, hβ₀δ⟩ := hex_le β₀
        have hfin_δ : FiniteDimensional F (S δ.1.1) := hS.1 δ.1.1
        apply hj₀_avoid δ
        intro x hxζ
        have hxβ₀ : x ∈ S β₀.1.1 := β₀.1.2 hxζ
        have hxIδ := hβ₀δ hxβ₀
        rw [NonUnitalSubalgebra.mem_map] at hxIδ
        rcases hxIδ with ⟨y, hyI, hyx⟩
        have hy_eq : y = ⟨x, δ.1.2 hxζ⟩ := Subtype.ext hyx
        exact hy_eq ▸ hyI

omit [IsScalarTower F A A] [SMulCommClass F A A] in
private lemma exists_finrank_ge_subspace (hinf : ¬ FiniteDimensional F A) :
    ∀ m : ℕ, ∃ W : Submodule F A, FiniteDimensional F W ∧ m ≤ Module.finrank F W
  | 0 => ⟨⊥, inferInstance, Nat.zero_le _⟩
  | m + 1 => by
    obtain ⟨W, hWfin, hWm⟩ := exists_finrank_ge_subspace hinf m
    have hnot_top : W ≠ ⊤ := fun htop ↦ by
      have : FiniteDimensional F W := hWfin
      let e := (LinearEquiv.ofTop W htop).symm
      exact hinf (FiniteDimensional.of_injective e.toLinearMap e.injective)
    have hex_x : ∃ x : A, x ∉ W := by
      by_contra hall
      push Not at hall
      exact hnot_top (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨x, hxW⟩ := hex_x
    let W' : Submodule F A := W ⊔ Submodule.span F {x}
    have hW'fin : FiniteDimensional F W' :=
      Submodule.finiteDimensional_sup W (Submodule.span F {x})
    have hlt : W < W' :=
      lt_of_le_of_ne le_sup_left fun heq ↦
        hxW (heq ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x)))
    have hlt_dim : Module.finrank F W < Module.finrank F W' := by
      refine lt_of_le_of_ne (Submodule.finrank_mono hlt.le) fun heq ↦ hlt.ne ?_
      exact Submodule.eq_of_le_of_finrank_eq hlt.le heq
    exact ⟨W', hW'fin, by omega⟩

/-- If `K ≤ B` is a perfect subalgebra of `B`, then the two-sided algebra ideal `idealClosure B K`
generated by `K` in `B` is also a perfect algebra. -/
theorem isPerfectAlgebra_idealClosure_of_isPerfect
    {B K : NonUnitalSubalgebra F A} (hKB : K ≤ B) (hperfK : IsPerfectAlgebra K) :
    IsPerfectAlgebra (idealClosure B (K : Set A)) := by
  let J := idealClosure B (K : Set A)
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact J.mul_mem hx hy
  · let I : AlgebraIdeal F B :=
      { toTwoSidedIdeal := TwoSidedIdeal.mk' {b : B | (b : A) ∈ subalgMul J J}
          (by rw [Set.mem_ofPred_eq]; exact zero_mem _)
          (fun {x y} hx hy ↦ by
            rw [Set.mem_ofPred_eq] at hx hy ⊢
            exact add_mem hx hy)
          (fun {x} hx ↦ by
            rw [Set.mem_ofPred_eq] at hx ⊢
            exact neg_mem hx)
          (fun {a x} hx ↦ by
            rw [Set.mem_ofPred_eq] at hx ⊢
            refine Submodule.span_induction
              (p := fun w _ ↦ (a : A) * w ∈ subalgMul J J) ?_ ?_ ?_ ?_ hx
            · rintro _ ⟨u, hu, v, hv, rfl⟩
              rw [← mul_assoc]
              have hau : (a : A) * u ∈ J := by
                change u ∈ idealClosure B (K : Set A) at hu
                change (a : A) * u ∈ idealClosure B (K : Set A)
                rw [idealClosure_def, NonUnitalSubalgebra.mem_map] at hu ⊢
                rcases hu with ⟨u₀, hu₀, rfl⟩
                exact ⟨a * u₀, (idealInSubalgebra B (K : Set A)).mul_mem_left a hu₀, rfl⟩
              exact mul_mem_subalgMul hau hv
            · simp
            · intro w₁ w₂ _ _ hw₁ hw₂
              rw [mul_add]
              exact add_mem hw₁ hw₂
            · intro c w _ hw
              rw [mul_smul_comm]
              exact Submodule.smul_mem _ c hw)
          (fun {x a} hx ↦ by
            rw [Set.mem_ofPred_eq] at hx ⊢
            refine Submodule.span_induction
              (p := fun w _ ↦ w * (a : A) ∈ subalgMul J J) ?_ ?_ ?_ ?_ hx
            · rintro _ ⟨u, hu, v, hv, rfl⟩
              rw [mul_assoc]
              have hva : v * (a : A) ∈ J := by
                change v ∈ idealClosure B (K : Set A) at hv
                change v * (a : A) ∈ idealClosure B (K : Set A)
                rw [idealClosure_def, NonUnitalSubalgebra.mem_map] at hv ⊢
                rcases hv with ⟨v₀, hv₀, rfl⟩
                exact ⟨v₀ * a, (idealInSubalgebra B (K : Set A)).mul_mem_right a hv₀, rfl⟩
              exact mul_mem_subalgMul hu hva
            · simp
            · intro w₁ w₂ _ _ hw₁ hw₂
              rw [add_mul]
              exact add_mem hw₁ hw₂
            · intro c w _ hw
              rw [smul_mul_assoc]
              exact Submodule.smul_mem _ c hw)
        smul_mem' := fun c {x} hx ↦ by
          rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hx ⊢
          exact Submodule.smul_mem _ c hx }
    have hle_I : idealInSubalgebra B (K : Set A) ≤ I := by
      refine AlgebraIdeal.span_le.mpr ?_
      rintro k hkK
      change k ∈ I.toTwoSidedIdeal
      rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
      have hk_mul : (k : A) ∈ subalgMul K K := by
        rw [hperfK]
        exact hkK
      exact subalgMul_mono
        (NonUnitalSubalgebra.subset_idealClosure hKB)
        (NonUnitalSubalgebra.subset_idealClosure hKB) hk_mul
    intro x hxJ
    change x ∈ idealClosure B (K : Set A) at hxJ
    rw [idealClosure_def, NonUnitalSubalgebra.mem_map] at hxJ
    rcases hxJ with ⟨b, hb, rfl⟩
    have hbI : b ∈ I.toTwoSidedIdeal := hle_I hb
    rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hbI
    exact hbI

/-- If `K ≤ B` is a perfect subalgebra of `B`, then no maximal two-sided algebra ideal `M` of
`idealClosure B K` contains `K`. -/
theorem not_subset_maximal_of_idealClosure_perfect
    {B K : NonUnitalSubalgebra F A} (hKB : K ≤ B) (hperfK : IsPerfectAlgebra K)
    {M : AlgebraIdeal F (idealClosure B (K : Set A))} (hM : IsMaximalAlgebraIdeal M) :
    ¬ ((K : Set A) ⊆ Subtype.val '' (M : Set (idealClosure B (K : Set A)))) := by
  intro hsub
  let J := idealClosure B (K : Set A)
  have hmul_left_J : ∀ (a : B) (u : J), (a : A) * (u : A) ∈ J := by
    intro a u
    have hu : (u : A) ∈ idealClosure B (K : Set A) := u.2
    rw [idealClosure_def, NonUnitalSubalgebra.mem_map] at hu
    rcases hu with ⟨u₀, hu₀, hval⟩
    change (a : A) * (u : A) ∈ idealClosure B (K : Set A)
    rw [idealClosure_def, NonUnitalSubalgebra.mem_map]
    refine ⟨a * u₀, (idealInSubalgebra B (K : Set A)).mul_mem_left a hu₀, ?_⟩
    exact congrArg ((a : A) * ·) hval
  have hmul_right_J : ∀ (u : J) (a : B), (u : A) * (a : A) ∈ J := by
    intro u a
    have hu : (u : A) ∈ idealClosure B (K : Set A) := u.2
    rw [idealClosure_def, NonUnitalSubalgebra.mem_map] at hu
    rcases hu with ⟨u₀, hu₀, hval⟩
    change (u : A) * (a : A) ∈ idealClosure B (K : Set A)
    rw [idealClosure_def, NonUnitalSubalgebra.mem_map]
    refine ⟨u₀ * a, (idealInSubalgebra B (K : Set A)).mul_mem_right a hu₀, ?_⟩
    exact congrArg (· * (a : A)) hval
  let IM : AlgebraIdeal F B :=
    { toTwoSidedIdeal := TwoSidedIdeal.mk'
        {b : B | ∀ (u v : J),
          ∃ hmem : (u : A) * (b : A) * (v : A) ∈ J,
            (⟨(u : A) * (b : A) * (v : A), hmem⟩ : J) ∈ M}
        (fun u v ↦ ⟨by simp, by
          have h0 : (⟨(u : A) * ((0 : B) : A) * (v : A), by simp⟩ : J) = 0 :=
            Subtype.ext (by simp)
          rw [h0]
          exact M.zero_mem⟩)
        (fun {x y} hx hy u v ↦ by
          obtain ⟨hx1, hx2⟩ := hx u v
          obtain ⟨hy1, hy2⟩ := hy u v
          have hadd : (u : A) * ((x + y : B) : A) * (v : A) =
              ((u : A) * (x : A) * (v : A)) + ((u : A) * (y : A) * (v : A)) := by
            simp [mul_add, add_mul]
          refine ⟨hadd ▸ J.add_mem hx1 hy1, ?_⟩
          have heq : (⟨(u : A) * ((x + y : B) : A) * (v : A), hadd ▸ J.add_mem hx1 hy1⟩ : J) =
              ⟨(u : A) * (x : A) * (v : A), hx1⟩ + ⟨(u : A) * (y : A) * (v : A), hy1⟩ :=
            Subtype.ext hadd
          rw [heq]
          exact M.add_mem hx2 hy2)
        (fun {x} hx u v ↦ by
          obtain ⟨hx1, hx2⟩ := hx u v
          have hneg : (u : A) * ((-x : B) : A) * (v : A) =
              -((u : A) * (x : A) * (v : A)) := by simp
          refine ⟨hneg ▸ J.neg_mem hx1, ?_⟩
          have heq : (⟨(u : A) * ((-x : B) : A) * (v : A), hneg ▸ J.neg_mem hx1⟩ : J) =
              -⟨(u : A) * (x : A) * (v : A), hx1⟩ :=
            Subtype.ext hneg
          rw [heq]
          exact M.neg_mem hx2)
        (fun {a x} hx u v ↦ by
          obtain ⟨hx1, hx2⟩ := hx ⟨(u : A) * (a : A), hmul_right_J u a⟩ v
          have hassoc : (u : A) * ((a * x : B) : A) * (v : A) =
              ((u : A) * (a : A)) * (x : A) * (v : A) := by
            simp [mul_assoc]
          refine ⟨hassoc ▸ hx1, ?_⟩
          have heq : (⟨(u : A) * ((a * x : B) : A) * (v : A), hassoc ▸ hx1⟩ : J) =
              ⟨((u : A) * (a : A)) * (x : A) * (v : A), hx1⟩ :=
            Subtype.ext hassoc
          rw [heq]
          exact hx2)
        (fun {x a} hx u v ↦ by
          obtain ⟨hx1, hx2⟩ := hx u ⟨(a : A) * (v : A), hmul_left_J a v⟩
          have hassoc : (u : A) * ((x * a : B) : A) * (v : A) =
              (u : A) * (x : A) * ((a : A) * (v : A)) := by
            simp [mul_assoc]
          refine ⟨hassoc ▸ hx1, ?_⟩
          have heq : (⟨(u : A) * ((x * a : B) : A) * (v : A), hassoc ▸ hx1⟩ : J) =
              ⟨(u : A) * (x : A) * ((a : A) * (v : A)), hx1⟩ :=
            Subtype.ext hassoc
          rw [heq]
          exact hx2)
      smul_mem' := fun c {x} hx ↦ by
        have hx' : ∀ u v : J,
            ∃ hmem : (u : A) * (x : A) * (v : A) ∈ J,
              (⟨(u : A) * (x : A) * (v : A), hmem⟩ : J) ∈ M := by
          simpa using hx
        have hgoal : ∀ u v : J,
            ∃ hmem : (u : A) * ((c • x : B) : A) * (v : A) ∈ J,
              (⟨(u : A) * ((c • x : B) : A) * (v : A), hmem⟩ : J) ∈ M := by
          intro u v
          obtain ⟨hx1, hx2⟩ := hx' u v
          have hsmul : (u : A) * ((c • x : B) : A) * (v : A) =
              c • ((u : A) * (x : A) * (v : A)) := by
            simp [smul_mul_assoc, mul_smul_comm]
          refine ⟨hsmul ▸ J.smul_mem c hx1, ?_⟩
          have heq : (⟨(u : A) * ((c • x : B) : A) * (v : A), hsmul ▸ J.smul_mem c hx1⟩ : J) =
              c • ⟨(u : A) * (x : A) * (v : A), hx1⟩ :=
            Subtype.ext hsmul
          rw [heq]
          exact M.smul_mem' c hx2
        simpa using hgoal }
  have hle_IM : idealInSubalgebra B (K : Set A) ≤ IM := by
    refine AlgebraIdeal.span_le.mpr ?_
    rintro k hkK
    change k ∈ IM.toTwoSidedIdeal
    rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
    intro u v
    rcases hsub hkK with ⟨m, hmM, hmk⟩
    refine ⟨J.mul_mem (J.mul_mem u.2 (hmk ▸ m.2)) v.2, ?_⟩
    have heq : (⟨(u : A) * (k : A) * (v : A),
        J.mul_mem (J.mul_mem u.2 (hmk ▸ m.2)) v.2⟩ : J) = u * m * v :=
      Subtype.ext (by simp [hmk])
    rw [heq]
    exact M.mul_mem_right v (M.mul_mem_left u hmM)
  have hJ_IM : ∀ z : J, ∃ b : B, (b : A) = (z : A) ∧ b ∈ IM.toTwoSidedIdeal := by
    intro z
    have hz : (z : A) ∈ idealClosure B (K : Set A) := z.2
    rw [idealClosure_def, NonUnitalSubalgebra.mem_map] at hz
    rcases hz with ⟨b, hb, hbz⟩
    exact ⟨b, hbz, hle_IM hb⟩
  have hperfJ : IsPerfectAlgebra J := isPerfectAlgebra_idealClosure_of_isPerfect hKB hperfK
  have hmul_in_J : ∀ {z : A}, z ∈ subalgMul J J → z ∈ J := by
    intro z hz
    rw [← NonUnitalSubalgebra.mem_toSubmodule, ← hperfJ]
    exact hz
  apply hM.1
  ext z
  simp only [AlgebraIdeal.mem_top, iff_true]
  have hz2 : (z : A) ∈ subalgMul J J := by
    rw [hperfJ]
    exact z.2
  refine Submodule.span_induction
    (p := fun w hw ↦ (⟨w, hmul_in_J hw⟩ : J) ∈ M)
    ?_ ?_ ?_ ?_ hz2
  · rintro _ ⟨u, hu, y, hy, rfl⟩
    have hy2 : y ∈ subalgMul J J := by
      rw [hperfJ]
      exact hy
    refine Submodule.span_induction
      (p := fun t ht ↦ (⟨u * t, J.mul_mem hu (hmul_in_J ht)⟩ : J) ∈ M)
      ?_ ?_ ?_ ?_ hy2
    · rintro _ ⟨w, hw, v, hv, rfl⟩
      obtain ⟨bw, hbw_eq, hbw_IM⟩ := hJ_IM ⟨w, hw⟩
      rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hbw_IM
      obtain ⟨w_mem, hmem⟩ := hbw_IM ⟨u, hu⟩ ⟨v, hv⟩
      have heq : (⟨u * (w * v), J.mul_mem hu (hmul_in_J (mul_mem_subalgMul hw hv))⟩ : J) =
          ⟨(⟨u, hu⟩ : J).val * (bw : A) * (⟨v, hv⟩ : J).val, w_mem⟩ :=
        Subtype.ext (by simp [hbw_eq, mul_assoc])
      rw [heq]
      exact hmem
    · have h0 : (⟨u * 0, J.mul_mem hu (hmul_in_J (zero_mem _))⟩ : J) = 0 :=
        Subtype.ext (mul_zero _)
      rw [h0]
      exact M.zero_mem
    · intro t₁ t₂ ht₁ ht₂ ih₁ ih₂
      have hadd : (⟨u * (t₁ + t₂), J.mul_mem hu (hmul_in_J (add_mem ht₁ ht₂))⟩ : J) =
          ⟨u * t₁, J.mul_mem hu (hmul_in_J ht₁)⟩ +
          ⟨u * t₂, J.mul_mem hu (hmul_in_J ht₂)⟩ := by
        ext; simp [mul_add]
      rw [hadd]
      exact M.add_mem ih₁ ih₂
    · intro c t ht ih
      have hsmul : (⟨u * (c • t), J.mul_mem hu (hmul_in_J (Submodule.smul_mem _ c ht))⟩ : J) =
          c • ⟨u * t, J.mul_mem hu (hmul_in_J ht)⟩ := by
        ext; simp [mul_smul_comm]
      rw [hsmul]
      exact M.smul_mem' c ih
  · have h0 : (⟨(0 : A), hmul_in_J (zero_mem _)⟩ : J) = 0 := Subtype.ext rfl
    rw [h0]
    exact M.zero_mem
  · intro w₁ w₂ hw₁ hw₂ ih₁ ih₂
    have hadd : (⟨w₁ + w₂, hmul_in_J (add_mem hw₁ hw₂)⟩ : J) =
        ⟨w₁, hmul_in_J hw₁⟩ + ⟨w₂, hmul_in_J hw₂⟩ := by ext; rfl
    rw [hadd]
    exact M.add_mem ih₁ ih₂
  · intro c w hw ih
    have hsmul : (⟨c • w, hmul_in_J (Submodule.smul_mem _ c hw)⟩ : J) =
        c • ⟨w, hmul_in_J hw⟩ := by ext; rfl
    rw [hsmul]
    exact M.smul_mem' c ih

/-- **Theorem 4.5 (`thm:simple has perfect local`)**: Every infinite-dimensional simple locally
finite associative algebra `A` over an algebraically closed field `F` has a perfect local system
of arbitrarily large rank. -/
theorem exists_isPerfectLocalSystem_rank_ge
    [IsAlgClosed F] [IsSimpleRing A] (hinf : ¬ FiniteDimensional F A)
    (hA : IsLocallyFinite F A) (N : ℕ) :
    ∃ (ι : Type uA) (P : ι → NonUnitalSubalgebra F A),
      IsPerfectLocalSystem P ∧ ∀ i : ι, N ≤ algebraRank (P i) := by
  classical
  obtain ⟨ι, P, hP⟩ := exists_isPerfectLocalSystem (F := F) hA
  obtain ⟨W, hWfin, hWN⟩ := exists_finrank_ge_subspace (F := F) hinf (N ^ 2)
  obtain ⟨α, hWα⟩ := (isLocalSystem_iff_forall_finiteDimensional_le hP.1.1).mp hP.1 W hWfin
  have hfin_α : FiniteDimensional F (P α) := hP.1.1 α
  have hα_dim : N ^ 2 ≤ Module.finrank F (P α) :=
    hWN.trans (Submodule.finrank_mono hWα)
  obtain ⟨γ, hαγ_lt, Mγ, hMγ, hMγ_inf⟩ := exists_le_maximal_inf_eq_bot hinf hP.1 α
  have hfin_γ : FiniteDimensional F (P γ) := hP.1.1 γ
  let Dγ := finiteAlgQuotData (F := F) (P γ)
  obtain ⟨i, hMγ_eq⟩ := eq_maxBlockIdeal_of_isMaximal Dγ (hP.2 γ) hMγ
  let f : P α →ₗ[F] Matrix (Fin (Dγ.degree i)) (Fin (Dγ.degree i)) F :=
    { toFun := fun x ↦ Dγ.quotHom ⟨(x : A), hαγ_lt.le x.2⟩ i
      map_add' := fun x y ↦ by
        have heq : (⟨((x + y : P α) : A), hαγ_lt.le (x + y).2⟩ : P γ) =
            ⟨(x : A), hαγ_lt.le x.2⟩ + ⟨(y : A), hαγ_lt.le y.2⟩ := Subtype.ext rfl
        rw [heq, map_add, Pi.add_apply]
      map_smul' := fun c x ↦ by
        have heq : (⟨((c • x : P α) : A), hαγ_lt.le (c • x).2⟩ : P γ) =
            c • ⟨(x : A), hαγ_lt.le x.2⟩ := Subtype.ext rfl
        rw [heq, map_smul, Pi.smul_apply, RingHom.id_apply] }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hxM : (⟨(x : A), hαγ_lt.le x.2⟩ : P γ) ∈ Mγ := by
      rw [hMγ_eq, mem_maxBlockIdeal_iff]
      exact hx
    exact Subtype.ext (hMγ_inf (x : A) (hαγ_lt.le x.2) hxM x.2)
  have hdeg_sq : N ^ 2 ≤ (Dγ.degree i) ^ 2 := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hf_inj
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at h1
    exact hα_dim.trans h1
  have hN_deg : N ≤ Dγ.degree i := by
    have hz : (N : ℤ) ^ 2 ≤ (Dγ.degree i : ℤ) ^ 2 := by exact_mod_cast hdeg_sq
    nlinarith
  obtain ⟨K, hKγ, hKsimp, hKperf, hKfin, hKdim⟩ := exists_simple_subalgebra_of_block (P γ) Dγ i
  have hKne_bot : K ≠ ⊥ := by
    intro hbot
    obtain ⟨I, J, hIJ⟩ := hKsimp.simple.toNontrivial
    apply hIJ
    ext x
    have hxK : (x : A) ∈ (⊥ : NonUnitalSubalgebra F A) := by
      rw [← hbot]
      exact x.2
    have hx0 : x = 0 := Subtype.ext (NonUnitalAlgebra.mem_bot.mp hxK)
    subst hx0
    simp
  let Q := fun δ : {j : ι // K.toSubmodule ≤ (P j).toSubmodule} ↦
    idealClosure (P δ.1) (K : Set A)
  have hQ_ls : IsLocalSystem Q := isLocalSystem_idealClosure_subalgebra hP.1 K hKne_bot
  refine ⟨_, Q, ⟨hQ_ls, fun δ ↦ isPerfectAlgebra_idealClosure_of_isPerfect δ.2 hKperf⟩, fun δ ↦ ?_⟩
  have hfin_Qδ : FiniteDimensional F (Q δ) := hQ_ls.1 δ
  let Dδ := finiteAlgQuotData (F := F) (Q δ)
  have hpos_δ : 0 < Dδ.blockCount := by
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero] at h0
    have hKQ : K ≤ Q δ := NonUnitalSubalgebra.subset_idealClosure δ.2
    have hnt_Qδ : Nontrivial (Q δ) := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      apply hKne_bot
      ext x
      rw [NonUnitalAlgebra.mem_bot]
      refine ⟨fun hxK ↦ ?_, fun hx0 ↦ hx0 ▸ zero_mem _⟩
      have hxQ : x ∈ Q δ := hKQ hxK
      exact congrArg (Subtype.val : Q δ → A) (Subsingleton.elim (⟨x, hxQ⟩ : Q δ) 0)
    have hrad_Qδ : TauCeti.nonUnitalJacobson F (Q δ) = ⊤ := by
      ext x
      simp only [TwoSidedIdeal.mem_top, iff_true]
      rw [← Dδ.ker_quotHom]
      ext j
      exact Fin.elim0 (h0 ▸ j)
    exact nonUnitalJacobson_ne_top_of_isPerfectAlgebra (Q δ)
      (isPerfectAlgebra_idealClosure_of_isPerfect δ.2 hKperf) hrad_Qδ
  have hne_fin_δ : Nonempty (Fin Dδ.blockCount) := ⟨⟨0, hpos_δ⟩⟩
  obtain ⟨j₀, hj₀_eq⟩ := exists_degree_eq_algebraRank (Q δ) Dδ
  rw [← hj₀_eq]
  let Mδ := Dδ.maxBlockIdeal j₀
  have hMδ_max : IsMaximalAlgebraIdeal Mδ := isMaximalAlgebraIdeal_maxBlockIdeal Dδ j₀
  have hnot_sub : ¬ ((K : Set A) ⊆ Subtype.val '' (Mδ : Set (Q δ))) :=
    not_subset_maximal_of_idealClosure_perfect δ.2 hKperf hMδ_max
  have hKQ : K ≤ Q δ := NonUnitalSubalgebra.subset_idealClosure δ.2
  let g : K →ₗ[F] Matrix (Fin (Dδ.degree j₀)) (Fin (Dδ.degree j₀)) F :=
    { toFun := fun x ↦ Dδ.quotHom ⟨(x : A), hKQ x.2⟩ j₀
      map_add' := fun x y ↦ by
        have heq : (⟨((x + y : K) : A), hKQ (x + y).2⟩ : Q δ) =
            ⟨(x : A), hKQ x.2⟩ + ⟨(y : A), hKQ y.2⟩ := Subtype.ext rfl
        rw [heq, map_add, Pi.add_apply]
      map_smul' := fun c x ↦ by
        have heq : (⟨((c • x : K) : A), hKQ (c • x).2⟩ : Q δ) =
            c • ⟨(x : A), hKQ x.2⟩ := Subtype.ext rfl
        rw [heq, map_smul, Pi.smul_apply, RingHom.id_apply] }
  have hg_inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let IM_K : AlgebraIdeal F K := Mδ.comap (NonUnitalSubalgebra.inclusion hKQ)
    have hIM_ne_top : IM_K ≠ ⊤ := by
      intro htop
      apply hnot_sub
      intro y hyK
      have hy_mem : (⟨y, hyK⟩ : K) ∈ IM_K := htop ▸ AlgebraIdeal.mem_top
      exact ⟨⟨y, hKQ hyK⟩, hy_mem, rfl⟩
    have hIM_bot : IM_K.toTwoSidedIdeal = ⊥ :=
      (hKsimp.simple.eq_bot_or_eq_top _).resolve_right fun htop ↦
        hIM_ne_top (AlgebraIdeal.ext fun y ↦ by
          simp only [AlgebraIdeal.mem_top, iff_true]
          rw [← AlgebraIdeal.mem_toTwoSidedIdeal, htop]
          trivial)
    have hx_IM : x ∈ IM_K := by
      change (⟨(x : A), hKQ x.2⟩ : Q δ) ∈ Mδ
      rw [mem_maxBlockIdeal_iff]
      exact hx
    rw [← AlgebraIdeal.mem_toTwoSidedIdeal, hIM_bot, TwoSidedIdeal.mem_bot] at hx_IM
    exact hx_IM
  have hdeg_j₀ : (Dγ.degree i) ^ 2 ≤ (Dδ.degree j₀) ^ 2 := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hg_inj
    rw [hKdim, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at h1
    exact h1
  have hdeg_le : Dγ.degree i ≤ Dδ.degree j₀ := by
    have hz : (Dγ.degree i : ℤ) ^ 2 ≤ (Dδ.degree j₀ : ℤ) ^ 2 := by exact_mod_cast hdeg_j₀
    nlinarith
  exact hN_deg.trans hdeg_le

end Section4

end Papers.arxiv_2101_02276

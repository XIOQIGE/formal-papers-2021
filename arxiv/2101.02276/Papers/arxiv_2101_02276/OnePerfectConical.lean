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

public import Papers.arxiv_2101_02276.OnePerfectAlgebras

/-!
# `1`-Perfect and Conical Local Systems

Formalizes the main local-system existence theorems in Section 5 of `arXiv:2101.02276`:
- `isOnePerfectAlgebra_of_isPerfectAlgebra_of_two_le_algebraRank`: any finite-dimensional perfect
  subalgebra of rank `≥ 2` over an algebraically closed field `F` is `1`-perfect.
- `exists_isOnePerfectLocalSystem`: **Theorem (`thm:1-perfect local system`)** — every
  infinite-dimensional simple locally finite associative algebra over an algebraically closed field
  `F` possesses a `1`-perfect local system.
- `exists_isConicalLocalSystem_rank_ge`: **Theorem (`thm:Conical of large rank`)** — every
  infinite-dimensional simple locally finite associative algebra over `F` possesses a conical local
  system of arbitrarily large rank `≥ N`.
- `exists_isOnePerfect_isConicalLocalSystem`: **Theorem 5.9** — every infinite-dimensional
  simple locally finite associative algebra over `F` possesses a `1`-perfect conical local system.

## Source correspondence

- `arXiv:2101.02276`, Section 5 (`thm:1-perfect local system`, `thm:Conical of large rank`, and
  Theorem 5.9).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02276

open Algebra (AlgebraIdeal)

section Section5LocalSystems

universe uF uA

variable {F : Type uF} {A : Type uA} [Field F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- Any finite-dimensional perfect subalgebra `B ≤ A` over an algebraically closed field `F` with
`algebraRank B ≥ 2` is `1`-perfect. -/
theorem isOnePerfectAlgebra_of_isPerfectAlgebra_of_two_le_algebraRank
    [IsAlgClosed F] (B : NonUnitalSubalgebra F A) [FiniteDimensional F B]
    (hperf : IsPerfectAlgebra B) (hrank : 2 ≤ algebraRank B) :
    IsOnePerfectAlgebra F B := by
  let D := finiteAlgQuotData (F := F) B
  intro I hI1
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    rw [htop] at hI1
    have hsub : Subsingleton (B ⧸ (⊤ : AlgebraIdeal F B).toSubmodule) :=
      ⟨fun a b ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        rw [Submodule.Quotient.eq, AlgebraIdeal.mem_toSubmodule]
        exact AlgebraIdeal.mem_top⟩
    rw [Module.finrank_zero_of_subsingleton] at hI1
    omega
  have htop_fin : Module.finrank F (⊤ : Submodule F B) = Module.finrank F B := finrank_top F B
  have hI_max : IsMaximalAlgebraIdeal I := by
    refine ⟨hI_ne_top, fun J hIJ ↦ ?_⟩
    by_contra hJ_ne_top
    have hfinI : Module.finrank F I.toSubmodule < Module.finrank F B := by
      have hle : I.toSubmodule ≤ (⊤ : Submodule F B) := le_top
      rw [← htop_fin]
      refine lt_of_le_of_ne (Submodule.finrank_mono hle) fun heq ↦ hI_ne_top ?_
      have hsub := Submodule.eq_of_le_of_finrank_eq hle heq
      exact AlgebraIdeal.ext fun x ↦ by
        simp only [AlgebraIdeal.mem_top, iff_true]
        rw [← AlgebraIdeal.mem_toSubmodule, hsub]
        trivial
    have hfinIJ : Module.finrank F I.toSubmodule < Module.finrank F J.toSubmodule := by
      have hle : I.toSubmodule ≤ J.toSubmodule := fun _ hx ↦ hIJ.le hx
      refine lt_of_le_of_ne (Submodule.finrank_mono hle) fun heq ↦ hIJ.ne ?_
      have hsub := Submodule.eq_of_le_of_finrank_eq hle heq
      exact AlgebraIdeal.ext fun x ↦ by
        rw [← AlgebraIdeal.mem_toSubmodule, hsub, AlgebraIdeal.mem_toSubmodule]
    have hfinJB : Module.finrank F J.toSubmodule < Module.finrank F B := by
      have hle : J.toSubmodule ≤ (⊤ : Submodule F B) := le_top
      rw [← htop_fin]
      refine lt_of_le_of_ne (Submodule.finrank_mono hle) fun heq ↦ hJ_ne_top ?_
      have hsub := Submodule.eq_of_le_of_finrank_eq hle heq
      exact AlgebraIdeal.ext fun x ↦ by
        simp only [AlgebraIdeal.mem_top, iff_true]
        rw [← AlgebraIdeal.mem_toSubmodule, hsub]
        trivial
    have hsum := Submodule.finrank_quotient_add_finrank I.toSubmodule
    omega
  obtain ⟨i, hI_eq⟩ := eq_maxBlockIdeal_of_isMaximal D hperf hI_max
  let f : B →ₗ[F] Matrix (Fin (D.degree i)) (Fin (D.degree i)) F :=
    { toFun := fun b ↦ D.quotHom b i
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp }
  have hf_surj : Function.Surjective f := by
    intro M
    obtain ⟨b, hb⟩ := D.quotHom_surjective (Pi.single i M)
    refine ⟨b, ?_⟩
    change D.quotHom b i = M
    rw [hb, Pi.single_eq_same]
  have hker : LinearMap.ker f = I.toSubmodule := by
    ext b
    rw [LinearMap.mem_ker, AlgebraIdeal.mem_toSubmodule, hI_eq, mem_maxBlockIdeal_iff]
    rfl
  let e : (B ⧸ I.toSubmodule) ≃ₗ[F] Matrix (Fin (D.degree i)) (Fin (D.degree i)) F :=
    (Submodule.quotEquivOfEq I.toSubmodule (LinearMap.ker f) hker.symm).trans
      (f.quotKerEquivOfSurjective hf_surj)
  have hdim_eq : 1 = (D.degree i) ^ 2 := by
    rw [← hI1, e.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one, sq]
  have hdeg_le : D.degree i ≤ 1 := by
    have hz : (D.degree i : ℤ) ^ 2 ≤ 1 := by exact_mod_cast hdim_eq.ge
    nlinarith
  have hrank_le := algebraRank_le_degree B D i
  omega

/-- **Theorem 5.6 (`thm:1-perfect local system`)**: Any infinite-dimensional simple locally
finite associative algebra `A` over an algebraically closed field `F` possesses a `1`-perfect local
system. -/
theorem exists_isOnePerfectLocalSystem
    [IsAlgClosed F] [IsSimpleRing A] (hinf : ¬ FiniteDimensional F A)
    (hA : IsLocallyFinite F A) :
    ∃ (ι : Type uA) (P : ι → NonUnitalSubalgebra F A),
      IsLocalSystem P ∧ ∀ i : ι, IsOnePerfectAlgebra F (P i) := by
  obtain ⟨ι, P, hP, hrank⟩ := exists_isPerfectLocalSystem_rank_ge (F := F) hinf hA 2
  refine ⟨ι, P, hP.1, fun i ↦ ?_⟩
  have hfin_i : FiniteDimensional F (P i) := hP.1.1 i
  exact isOnePerfectAlgebra_of_isPerfectAlgebra_of_two_le_algebraRank (P i) (hP.2 i) (hrank i)

/-- **Theorem 5.8 (`thm:Conical of large rank`)**: Every infinite-dimensional simple locally
finite associative algebra `A` over an algebraically closed field `F` has a conical local system
of arbitrarily large rank. -/
theorem exists_isConicalLocalSystem_rank_ge
    [IsAlgClosed F] [IsSimpleRing A] (hinf : ¬ FiniteDimensional F A)
    (hA : IsLocallyFinite F A) (N : ℕ) :
    ∃ (ι : Type uA) (P : ι → NonUnitalSubalgebra F A),
      IsConicalLocalSystem P ∧ ∀ i : ι, N ≤ algebraRank (P i) := by
  classical
  obtain ⟨ι, P, hP, hrank⟩ := exists_isPerfectLocalSystem_rank_ge (F := F) hinf hA (max N 1)
  have hnonempty_ι : Nonempty ι := by
    obtain ⟨x, _⟩ := exists_ne (0 : A)
    have hx : x ∈ (⋃ i, (P i : Set A)) := by rw [hP.1.2.2]; trivial
    rcases Set.mem_iUnion.mp hx with ⟨i₀, _⟩
    exact ⟨i₀⟩
  obtain ⟨α₀⟩ := hnonempty_ι
  have hfin_α₀ : FiniteDimensional F (P α₀) := hP.1.1 α₀
  let D₀ := finiteAlgQuotData (F := F) (P α₀)
  have hpos₀ : 0 < D₀.blockCount := by
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero] at h0
    have hemp : Set.range D₀.degree = ∅ := by
      ext d
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro i
      exact Fin.elim0 (h0 ▸ i)
    have hge1 : 1 ≤ algebraRank (P α₀) := (le_max_right N 1).trans (hrank α₀)
    rw [algebraRank_eq_sInf_degree (P α₀) D₀, hemp, Nat.sInf_empty] at hge1
    omega
  let i₀ : Fin D₀.blockCount := ⟨0, hpos₀⟩
  obtain ⟨K, hKα₀, hKsimp, hKperf, hKfin, hKdim⟩ := exists_simple_subalgebra_of_block (P α₀) D₀ i₀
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
  have hN_deg₀ : N ≤ D₀.degree i₀ :=
    (le_max_left N 1).trans ((hrank α₀).trans (algebraRank_le_degree (P α₀) D₀ i₀))
  let Q := fun δ : {j : ι // K.toSubmodule ≤ (P j).toSubmodule} ↦
    idealClosure (P δ.1) (K : Set A)
  have hQ_ls : IsLocalSystem Q := isLocalSystem_idealClosure_subalgebra hP.1 K hKne_bot
  let C : Option {j : ι // K.toSubmodule ≤ (P j).toSubmodule} → NonUnitalSubalgebra F A
    | none => K
    | some δ => Q δ
  have hC_min : ∀ x, C none ≤ C x
    | none => le_rfl
    | some δ => NonUnitalSubalgebra.subset_idealClosure δ.2
  have hC_ls : IsLocalSystem C := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      cases x with
      | none => exact hKfin
      | some δ => exact hQ_ls.1 δ
    · intro x y
      cases x with
      | none => exact ⟨y, hC_min y, le_rfl⟩
      | some δ₁ =>
        cases y with
        | none => exact ⟨some δ₁, le_rfl, hC_min (some δ₁)⟩
        | some δ₂ =>
          obtain ⟨δ, h₁δ, h₂δ⟩ := hQ_ls.2.1 δ₁ δ₂
          exact ⟨some δ, h₁δ, h₂δ⟩
    · ext a
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have haQ : a ∈ (⋃ δ, (Q δ : Set A)) := by rw [hQ_ls.2.2]; trivial
      rcases Set.mem_iUnion.mp haQ with ⟨δ, haδ⟩
      exact ⟨some δ, haδ⟩
  have hC_perf : IsPerfectLocalSystem C := by
    refine ⟨hC_ls, fun x ↦ ?_⟩
    cases x with
    | none => exact hKperf
    | some δ => exact isPerfectAlgebra_idealClosure_of_isPerfect δ.2 hKperf
  have hC_avoid : ∀ (x : Option {j : ι // K.toSubmodule ≤ (P j).toSubmodule})
      (M : AlgebraIdeal F (C x)), IsMaximalAlgebraIdeal M →
      ¬ ((C none : Set A) ⊆ Subtype.val '' (M : Set (C x))) := by
    intro x M hM
    cases x with
    | none =>
      intro hsub
      have hMbot : M.toTwoSidedIdeal = ⊥ :=
        (hKsimp.simple.eq_bot_or_eq_top _).resolve_right fun htop ↦
          hM.1 (AlgebraIdeal.ext fun y ↦ by
            simp only [AlgebraIdeal.mem_top, iff_true]
            rw [← AlgebraIdeal.mem_toTwoSidedIdeal, htop]
            trivial)
      apply hKne_bot
      ext y
      rw [NonUnitalAlgebra.mem_bot]
      refine ⟨fun hyK ↦ ?_, fun hy0 ↦ hy0 ▸ zero_mem _⟩
      rcases hsub hyK with ⟨m, hmM, rfl⟩
      have hmM' : m ∈ M := hmM
      rw [← AlgebraIdeal.mem_toTwoSidedIdeal, hMbot, TwoSidedIdeal.mem_bot] at hmM'
      exact congrArg (Subtype.val : K → A) hmM'
    | some δ =>
      exact not_subset_maximal_of_idealClosure_perfect δ.2 hKperf hM
  have hC_rank : ∀ x, N ≤ algebraRank (C x) := by
    intro x
    cases x with
    | none =>
      have hsq := finrank_eq_sq_algebraRank_of_isSimpleRing K hKsimp hKperf
      rw [hKdim] at hsq
      have hz : (D₀.degree i₀ : ℤ) ^ 2 = (algebraRank K : ℤ) ^ 2 := by exact_mod_cast hsq
      have hrankK : algebraRank K = D₀.degree i₀ := by nlinarith
      rw [hrankK]
      exact hN_deg₀
    | some δ =>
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
          ext y
          rw [NonUnitalAlgebra.mem_bot]
          refine ⟨fun hyK ↦ ?_, fun hy0 ↦ hy0 ▸ zero_mem _⟩
          exact congrArg (Subtype.val : Q δ → A) (Subsingleton.elim (⟨y, hKQ hyK⟩ : Q δ) 0)
        have hrad_Qδ : TauCeti.nonUnitalJacobson F (Q δ) = ⊤ := by
          ext y
          simp only [TwoSidedIdeal.mem_top, iff_true]
          rw [← Dδ.ker_quotHom]
          ext j
          exact Fin.elim0 (h0 ▸ j)
        exact nonUnitalJacobson_ne_top_of_isPerfectAlgebra (Q δ)
          (isPerfectAlgebra_idealClosure_of_isPerfect δ.2 hKperf) hrad_Qδ
      have hne_fin_δ : Nonempty (Fin Dδ.blockCount) := ⟨⟨0, hpos_δ⟩⟩
      obtain ⟨j₀, hj₀_eq⟩ := exists_degree_eq_algebraRank (Q δ) Dδ
      change N ≤ algebraRank (Q δ)
      rw [← hj₀_eq]
      let Mδ := Dδ.maxBlockIdeal j₀
      have hMδ_max : IsMaximalAlgebraIdeal Mδ := isMaximalAlgebraIdeal_maxBlockIdeal Dδ j₀
      have hnot_sub : ¬ ((K : Set A) ⊆ Subtype.val '' (Mδ : Set (Q δ))) :=
        not_subset_maximal_of_idealClosure_perfect δ.2 hKperf hMδ_max
      have hKQ : K ≤ Q δ := NonUnitalSubalgebra.subset_idealClosure δ.2
      let g : K →ₗ[F] Matrix (Fin (Dδ.degree j₀)) (Fin (Dδ.degree j₀)) F :=
        { toFun := fun y ↦ Dδ.quotHom ⟨(y : A), hKQ y.2⟩ j₀
          map_add' := fun y₁ y₂ ↦ by
            have heq : (⟨((y₁ + y₂ : K) : A), hKQ (y₁ + y₂).2⟩ : Q δ) =
                ⟨(y₁ : A), hKQ y₁.2⟩ + ⟨(y₂ : A), hKQ y₂.2⟩ := Subtype.ext rfl
            rw [heq, map_add, Pi.add_apply]
          map_smul' := fun c y ↦ by
            have heq : (⟨((c • y : K) : A), hKQ (c • y).2⟩ : Q δ) =
                c • ⟨(y : A), hKQ y.2⟩ := Subtype.ext rfl
            rw [heq, map_smul, Pi.smul_apply, RingHom.id_apply] }
      have hg_inj : Function.Injective g := by
        rw [injective_iff_map_eq_zero]
        intro y hy
        let IM_K : AlgebraIdeal F K := Mδ.comap (NonUnitalSubalgebra.inclusion hKQ)
        have hIM_ne_top : IM_K ≠ ⊤ := by
          intro htop
          apply hnot_sub
          intro z hzK
          have hz_mem : (⟨z, hzK⟩ : K) ∈ IM_K := htop ▸ AlgebraIdeal.mem_top
          exact ⟨⟨z, hKQ hzK⟩, hz_mem, rfl⟩
        have hIM_bot : IM_K.toTwoSidedIdeal = ⊥ :=
          (hKsimp.simple.eq_bot_or_eq_top _).resolve_right fun htop ↦
            hIM_ne_top (AlgebraIdeal.ext fun z ↦ by
              simp only [AlgebraIdeal.mem_top, iff_true]
              rw [← AlgebraIdeal.mem_toTwoSidedIdeal, htop]
              trivial)
        have hy_IM : y ∈ IM_K := by
          change (⟨(y : A), hKQ y.2⟩ : Q δ) ∈ Mδ
          rw [mem_maxBlockIdeal_iff]
          exact hy
        rw [← AlgebraIdeal.mem_toTwoSidedIdeal, hIM_bot, TwoSidedIdeal.mem_bot] at hy_IM
        exact hy_IM
      have hdeg_j₀ : (D₀.degree i₀) ^ 2 ≤ (Dδ.degree j₀) ^ 2 := by
        have h1 := LinearMap.finrank_le_finrank_of_injective hg_inj
        rw [hKdim, Module.finrank_matrix, Fintype.card_fin,
          Module.finrank_self, mul_one, ← sq] at h1
        exact h1
      have hdeg_le : D₀.degree i₀ ≤ Dδ.degree j₀ := by
        have hz : (D₀.degree i₀ : ℤ) ^ 2 ≤ (Dδ.degree j₀ : ℤ) ^ 2 := by exact_mod_cast hdeg_j₀
        nlinarith
      exact hN_deg₀.trans hdeg_le
  exact ⟨_, C, ⟨hC_perf, none, hC_min, hKsimp, hC_avoid⟩, hC_rank⟩

/-- **Theorem 5.9 (Section 5)**: Every infinite-dimensional simple locally finite associative
algebra `A` over an algebraically closed field `F` possesses a `1`-perfect conical local system. -/
theorem exists_isOnePerfect_isConicalLocalSystem
    [IsAlgClosed F] [IsSimpleRing A] (hinf : ¬ FiniteDimensional F A)
    (hA : IsLocallyFinite F A) :
    ∃ (ι : Type uA) (P : ι → NonUnitalSubalgebra F A),
      IsConicalLocalSystem P ∧ ∀ i : ι, IsOnePerfectAlgebra F (P i) := by
  obtain ⟨ι, P, hP, hrank⟩ := exists_isConicalLocalSystem_rank_ge (F := F) hinf hA 2
  refine ⟨ι, P, hP, fun i ↦ ?_⟩
  have hfin_i : FiniteDimensional F (P i) := hP.1.1.1 i
  exact isOnePerfectAlgebra_of_isPerfectAlgebra_of_two_le_algebraRank (P i) (hP.1.2 i) (hrank i)

end Section5LocalSystems

end Papers.arxiv_2101_02276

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

public import Papers.arxiv_2101_02276.PerfectSystems

/-!
# `1`-Perfect Ideals and the `1`-Perfect Radical

Formalizes the structural lemmas and radical properties of `1`-perfect algebras in Section 5 of
`arXiv:2101.02276`:
- `isOnePerfectAlgebra_iSup` & `isOnePerfectAlgebra_sup`: **Lemma (`1p`) part (i)** — the sum of
  `1`-perfect ideals of an associative algebra is a `1`-perfect ideal.
- `isOnePerfectAlgebra_comap_quotient`: **Lemma (`1p`) part (ii)** — if `P` is a `1`-perfect
  ideal of `B` and `C` is a `1`-perfect ideal of `B ⧸ P`, then the full preimage of `C` in `B` is
  `1`-perfect.
- `isAlgebraIdeal_of_isPerfect_ideal`: **Lemma (`lem:ideal of sub is ideal`)** — if `P` is an
  ideal of `B` and `P'` is a perfect ideal of `P`, then `P'` is an ideal of `B`.
- `isPerfectAlgebra_onePerfectRadical`, `onePerfectRadical_onePerfectRadical`,
  `onePerfectRadical_quotient_eq_bot`, & `eq_onePerfectRadical_of_maximal_codimOne_chain`:
  **Proposition (`1pproperties`) parts (1)–(4)** — radical-like properties of `𝒫_B` and
  characterization via maximal chains of codimension-`1` ideals.

## Source correspondence

- `arXiv:2101.02276`, Section 5 (`1p`, `lem:ideal of sub is ideal`, and `1pproperties`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02276

open Algebra (AlgebraIdeal)

section OnePerfectHelpers

variable {F : Type*} [Field F]

private lemma mem_mk'_iff {α : Type*} [NonUnitalRing α] {s : Set α}
    {hz ha hn hml hmr} {x : α} :
    x ∈ TwoSidedIdeal.mk' s hz ha hn hml hmr ↔ x ∈ s :=
  TwoSidedIdeal.mem_mk' s hz ha hn hml hmr x

private lemma finrank_eq_one_of_injective_ne_zero
    {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (φ : U →ₗ[F] V) (hφ_inj : Function.Injective φ) (hφ_ne : φ ≠ 0)
    (hV : Module.finrank F V = 1) :
    Module.finrank F U = 1 := by
  have hfinV : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have hrange_ne : LinearMap.range φ ≠ ⊥ := by
    intro hbot
    apply hφ_ne
    ext u
    have hu : φ u ∈ (⊥ : Submodule F V) := hbot ▸ LinearMap.mem_range_self φ u
    exact (Submodule.mem_bot (R := F)).mp hu
  have hrange_le : Module.finrank F (LinearMap.range φ) ≤ 1 := by
    rw [← hV]
    exact Submodule.finrank_le _
  have hrange_ne0 : Module.finrank F (LinearMap.range φ) ≠ 0 := by
    intro h0
    exact hrange_ne (Submodule.finrank_eq_zero.mp h0)
  rw [← LinearMap.finrank_range_of_inj hφ_inj]
  omega

private lemma exists_codimOne_submodule
    {V : Type*} [AddCommGroup V] [Module F V] [Nontrivial V] :
    ∃ K : Submodule F V, Module.finrank F (V ⧸ K) = 1 := by
  obtain ⟨v, hv0⟩ := exists_ne (0 : V)
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (Submodule.span F {v})
  refine ⟨K, ?_⟩
  rw [(Submodule.quotientEquivOfIsCompl K (Submodule.span F {v}) hK.symm).finrank_eq]
  exact finrank_span_singleton hv0

end OnePerfectHelpers

section Section5Algebras

universe uF uA

variable {F : Type uF} {A : Type uA} [Field F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

private lemma iSup_algebraIdeal_toSubmodule {κ : Type*} (I : κ → AlgebraIdeal F A) :
    (⨆ k : κ, I k).toSubmodule = ⨆ k : κ, (I k).toSubmodule := by
  let Ssub : Submodule F A := ⨆ k : κ, (I k).toSubmodule
  let J₀ : AlgebraIdeal F A :=
    { toTwoSidedIdeal := TwoSidedIdeal.mk' (Ssub : Set A)
        Ssub.zero_mem
        (fun hx hy ↦ Ssub.add_mem hx hy)
        (fun hx ↦ Ssub.neg_mem hx)
        (fun {a x} hx ↦ by
          have hx' : x ∈ ⨆ k : κ, (I k).toSubmodule := hx
          have hmem : a * x ∈ Ssub := Submodule.mem_comap.mp
            ((Submodule.mem_iSup (p := fun k ↦ (I k).toSubmodule)).mp hx'
              (Ssub.comap (LinearMap.mulLeft F a)) fun k y hy ↦
                Submodule.mem_comap.mpr (Submodule.mem_iSup_of_mem k
                  ((AlgebraIdeal.mem_toSubmodule (I := I k)).mpr
                    ((LinearMap.mulLeft_apply F a y).symm ▸
                      (I k).mul_mem_left a ((AlgebraIdeal.mem_toSubmodule (I := I k)).mp hy)))))
          exact hmem)
        (fun {x a} hx ↦ by
          have hx' : x ∈ ⨆ k : κ, (I k).toSubmodule := hx
          have hmem : x * a ∈ Ssub := Submodule.mem_comap.mp
            ((Submodule.mem_iSup (p := fun k ↦ (I k).toSubmodule)).mp hx'
              (Ssub.comap (LinearMap.mulRight F a)) fun k y hy ↦
                Submodule.mem_comap.mpr (Submodule.mem_iSup_of_mem k
                  ((AlgebraIdeal.mem_toSubmodule (I := I k)).mpr
                    ((LinearMap.mulRight_apply F a y).symm ▸
                      (I k).mul_mem_right a ((AlgebraIdeal.mem_toSubmodule (I := I k)).mp hy)))))
          exact hmem)
      smul_mem' := fun c {x} hx ↦ by
        rw [TwoSidedIdeal.mem_mk'] at hx ⊢
        exact Ssub.smul_mem c hx }
  refine le_antisymm ?_ (iSup_le fun k ↦ fun _ hx ↦ (le_iSup I k : I k ≤ ⨆ j, I j) hx)
  have hle : (⨆ k : κ, I k) ≤ J₀ := iSup_le fun k x hx ↦ by
    change x ∈ J₀.toTwoSidedIdeal
    dsimp only [J₀]
    rw [TwoSidedIdeal.mem_mk']
    exact Submodule.mem_iSup_of_mem k hx
  intro x hx
  have hx' : x ∈ J₀.toTwoSidedIdeal := hle hx
  dsimp only [J₀] at hx'
  rw [TwoSidedIdeal.mem_mk'] at hx'
  exact hx'

private lemma mapQ_injective_of_ker {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    (p : Submodule F V) (q : Submodule F W) (f : V →ₗ[F] W) (h : p ≤ q.comap f)
    (hker : ∀ x : V, f x ∈ q → x ∈ p) :
    Function.Injective (Submodule.mapQ p q f h) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hy
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hker x hy)

private lemma mapQ_bijective_of_equiv {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    (p : Submodule F V) (q : Submodule F W) (e : V ≃ₗ[F] W)
    (hiff : ∀ x : V, e x ∈ q ↔ x ∈ p) :
    Function.Bijective (Submodule.mapQ p q e.toLinearMap fun x hx ↦
      Submodule.mem_comap.mpr ((hiff x).mpr hx)) := by
  refine ⟨mapQ_injective_of_ker _ _ _ _ fun x hq ↦ (hiff x).mp hq, fun y ↦ ?_⟩
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine ⟨Submodule.Quotient.mk (e.symm w), ?_⟩
  rw [Submodule.mapQ_apply]
  exact congrArg Submodule.Quotient.mk (e.apply_symm_apply w)

/-- **Lemma 5.2(i) (`1p`, arbitrary supremum)**: The supremum (sum) of any family of
`1`-perfect two-sided algebra ideals of `A` is a `1`-perfect two-sided algebra ideal of `A`. -/
theorem isOnePerfectAlgebra_iSup
    {κ : Type*} (I : κ → AlgebraIdeal F A)
    (hI : ∀ k : κ, IsOnePerfectAlgebra F (I k)) :
    IsOnePerfectAlgebra F (⨆ k : κ, I k : AlgebraIdeal F A) := by
  let J : AlgebraIdeal F A := ⨆ k : κ, I k
  intro M hM1
  have hex_not : ∃ k : κ, ¬ ∀ x : I k, (⟨x.1, le_iSup I k x.2⟩ : J) ∈ M := by
    by_contra hall
    push Not at hall
    have hMtop : M = ⊤ := by
      ext y
      simp only [AlgebraIdeal.mem_top, iff_true]
      have hy_sub : (y : A) ∈ ⨆ k : κ, (I k).toSubmodule := by
        rw [← iSup_algebraIdeal_toSubmodule]
        exact y.2
      let N : Submodule F A := M.toSubmodule.map J.toSubmodule.subtype
      have hyN : (y : A) ∈ N := (Submodule.mem_iSup (p := fun k ↦ (I k).toSubmodule)).mp hy_sub N
        fun k x hx ↦ ⟨⟨x, le_iSup I k hx⟩,
          (AlgebraIdeal.mem_toSubmodule (I := M)).mpr (hall k ⟨x, hx⟩), rfl⟩
      rcases hyN with ⟨z, hzM, hzy⟩
      have hzy' : z = y := Subtype.ext hzy
      subst hzy'
      exact (AlgebraIdeal.mem_toSubmodule (I := M)).mp hzM
    have hsub : Subsingleton (J ⧸ M.toSubmodule) :=
      ⟨fun a b ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        rw [Submodule.Quotient.eq, AlgebraIdeal.mem_toSubmodule, hMtop]
        exact AlgebraIdeal.mem_top⟩
    rw [Module.finrank_zero_of_subsingleton] at hM1
    omega
  obtain ⟨k, hnot_k⟩ := hex_not
  let incl : I k →ₗ[F] J :=
    { toFun := fun x ↦ ⟨x.1, le_iSup I k x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let M₀ : AlgebraIdeal F (I k) :=
    { toTwoSidedIdeal := TwoSidedIdeal.mk' {x : I k | incl x ∈ M}
        (by rw [Set.mem_ofPred_eq]; exact M.zero_mem)
        (fun {x y} hx hy ↦ by
          rw [Set.mem_ofPred_eq] at hx hy ⊢
          exact M.add_mem hx hy)
        (fun {x} hx ↦ by
          rw [Set.mem_ofPred_eq] at hx ⊢
          exact M.neg_mem hx)
        (fun {a x} hx ↦ by
          rw [Set.mem_ofPred_eq] at hx ⊢
          exact M.mul_mem_left (incl a) hx)
        (fun {x a} hx ↦ by
          rw [Set.mem_ofPred_eq] at hx ⊢
          exact M.mul_mem_right (incl a) hx)
      smul_mem' := fun c {x} hx ↦ by
        rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hx ⊢
        exact M.smul_mem' c hx }
  let φ : (I k ⧸ M₀.toSubmodule) →ₗ[F] (J ⧸ M.toSubmodule) :=
    Submodule.mapQ M₀.toSubmodule M.toSubmodule incl fun _ hx ↦ by
      have hx' : _ ∈ M₀.toTwoSidedIdeal := (AlgebraIdeal.mem_toSubmodule (I := M₀)).mp hx
      dsimp only [M₀] at hx'
      rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hx'
      exact Submodule.mem_comap.mpr ((AlgebraIdeal.mem_toSubmodule (I := M)).mpr hx')
  have hφ_inj : Function.Injective φ :=
    mapQ_injective_of_ker _ _ _ _ fun _ hq ↦ (AlgebraIdeal.mem_toSubmodule (I := M₀)).mpr <| by
      change _ ∈ M₀.toTwoSidedIdeal
      dsimp only [M₀]
      rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
      exact hq
  have hφ_ne : φ ≠ 0 := by
    intro h0
    apply hnot_k
    intro x
    have hx0 : φ (Submodule.Quotient.mk x) = 0 := congrFun (congrArg DFunLike.coe h0) _
    dsimp only [φ] at hx0
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, AlgebraIdeal.mem_toSubmodule] at hx0
    exact hx0
  exact hI k M₀ (finrank_eq_one_of_injective_ne_zero φ hφ_inj hφ_ne hM1)

/-- **Lemma 5.2(i) (`1p`, binary sum)**: The sum `I₁ ⊔ I₂` of two `1`-perfect two-sided algebra
ideals of `A` is a `1`-perfect two-sided algebra ideal of `A`. -/
theorem isOnePerfectAlgebra_sup
    {I₁ I₂ : AlgebraIdeal F A}
    (h₁ : IsOnePerfectAlgebra F I₁) (h₂ : IsOnePerfectAlgebra F I₂) :
    IsOnePerfectAlgebra F (I₁ ⊔ I₂ : AlgebraIdeal F A) := by
  have heq : I₁ ⊔ I₂ = ⨆ b : Bool, cond b I₁ I₂ := by
    rw [iSup_bool_eq]
    rfl
  rw [heq]
  exact isOnePerfectAlgebra_iSup (fun b : Bool ↦ cond b I₁ I₂) fun b ↦ by
    cases b <;> assumption

omit [IsScalarTower F A A] [SMulCommClass F A A] in
/-- **Lemma 5.2(ii) (`1p`)**: Let `P` be a `1`-perfect two-sided algebra ideal of `A` and let `C`
be a `1`-perfect two-sided algebra ideal of a quotient `π : A →ₙₐ[F] Q` with kernel `P`. Then the
full preimage `C.comap π` in `A` is `1`-perfect. -/
theorem isOnePerfectAlgebra_comap_quotient
    {Q : Type*} [NonUnitalRing Q] [Module F Q]
    (P : AlgebraIdeal F A) (hP : IsOnePerfectAlgebra F P)
    (π : A →ₙₐ[F] Q) (hπ_surj : Function.Surjective π) (hπ_ker : ∀ a : A, π a = 0 ↔ a ∈ P)
    (C : AlgebraIdeal F Q) (hC : IsOnePerfectAlgebra F C) :
    IsOnePerfectAlgebra F (C.comap π) := by
  let Ctilde : AlgebraIdeal F A := C.comap π
  have hPCtilde : P ≤ Ctilde := by
    intro a haP
    rw [AlgebraIdeal.mem_comap, (hπ_ker a).mpr haP]
    exact C.zero_mem
  intro M hM1
  by_cases hP_in_M : ∀ p : P, (⟨p.1, hPCtilde p.2⟩ : Ctilde) ∈ M
  · have hcompat : ∀ {a₁ a₂ : A} (ha₁ : a₁ ∈ Ctilde) (ha₂ : a₂ ∈ Ctilde),
        π a₁ = π a₂ → ((⟨a₁, ha₁⟩ : Ctilde) ∈ M ↔ (⟨a₂, ha₂⟩ : Ctilde) ∈ M) := by
      intro a₁ a₂ ha₁ ha₂ hπeq
      have hdiffP : a₁ - a₂ ∈ P := (hπ_ker (a₁ - a₂)).mp (by rw [map_sub, hπeq, sub_self])
      have hdiffM : (⟨a₁ - a₂, hPCtilde hdiffP⟩ : Ctilde) ∈ M := hP_in_M ⟨a₁ - a₂, hdiffP⟩
      constructor
      · intro h₁
        have heq : (⟨a₂, ha₂⟩ : Ctilde) = ⟨a₁, ha₁⟩ - ⟨a₁ - a₂, hPCtilde hdiffP⟩ :=
          Subtype.ext (by simp)
        rw [heq]
        exact M.sub_mem h₁ hdiffM
      · intro h₂
        have heq : (⟨a₁, ha₁⟩ : Ctilde) = ⟨a₂, ha₂⟩ + ⟨a₁ - a₂, hPCtilde hdiffP⟩ :=
          Subtype.ext (by simp)
        rw [heq]
        exact M.add_mem h₂ hdiffM
    let MC : AlgebraIdeal F C :=
      { toTwoSidedIdeal := TwoSidedIdeal.mk'
          {c : C | ∃ a : A, π a = c.1 ∧ ∃ ha : a ∈ Ctilde, (⟨a, ha⟩ : Ctilde) ∈ M}
          ⟨0, map_zero π, Ctilde.zero_mem, M.zero_mem⟩
          (fun {x y} hx hy ↦ by
            rcases hx with ⟨ax, hax, haxC, haxM⟩
            rcases hy with ⟨ay, hay, hayC, hayM⟩
            refine ⟨ax + ay, by rw [map_add, hax, hay]; rfl,
              Ctilde.add_mem haxC hayC, ?_⟩
            have heq : (⟨ax + ay, Ctilde.add_mem haxC hayC⟩ : Ctilde) =
                ⟨ax, haxC⟩ + ⟨ay, hayC⟩ := rfl
            rw [heq]
            exact M.add_mem haxM hayM)
          (fun {x} hx ↦ by
            rcases hx with ⟨ax, hax, haxC, haxM⟩
            refine ⟨-ax, by rw [map_neg, hax]; rfl, Ctilde.neg_mem haxC, ?_⟩
            have heq : (⟨-ax, Ctilde.neg_mem haxC⟩ : Ctilde) = -⟨ax, haxC⟩ := rfl
            rw [heq]
            exact M.neg_mem haxM)
          (fun {b x} hx ↦ by
            rcases hx with ⟨ax, hax, haxC, haxM⟩
            obtain ⟨ab, hab⟩ := hπ_surj b.1
            have habC : ab ∈ Ctilde := by rw [AlgebraIdeal.mem_comap, hab]; exact b.2
            refine ⟨ab * ax, by rw [map_mul, hab, hax]; rfl,
              Ctilde.mul_mem_left ab haxC, ?_⟩
            have heq : (⟨ab * ax, Ctilde.mul_mem_left ab haxC⟩ : Ctilde) =
                ⟨ab, habC⟩ * ⟨ax, haxC⟩ := rfl
            rw [heq]
            exact M.mul_mem_left ⟨ab, habC⟩ haxM)
          (fun {x b} hx ↦ by
            rcases hx with ⟨ax, hax, haxC, haxM⟩
            obtain ⟨ab, hab⟩ := hπ_surj b.1
            have habC : ab ∈ Ctilde := by rw [AlgebraIdeal.mem_comap, hab]; exact b.2
            refine ⟨ax * ab, by rw [map_mul, hax, hab]; rfl,
              Ctilde.mul_mem_right ab haxC, ?_⟩
            have heq : (⟨ax * ab, Ctilde.mul_mem_right ab haxC⟩ : Ctilde) =
                ⟨ax, haxC⟩ * ⟨ab, habC⟩ := rfl
            rw [heq]
            exact M.mul_mem_right ⟨ab, habC⟩ haxM)
        smul_mem' := fun r {x} hx ↦ by
          have hx' : ∃ ax : A, π ax = x.1 ∧ ∃ haxC : ax ∈ Ctilde, (⟨ax, haxC⟩ : Ctilde) ∈ M := by
            simpa using hx
          have hgoal : ∃ arx : A, π arx = (r • x).1 ∧
              ∃ harxC : arx ∈ Ctilde, (⟨arx, harxC⟩ : Ctilde) ∈ M := by
            rcases hx' with ⟨ax, hax, haxC, haxM⟩
            refine ⟨r • ax, by rw [map_smul, hax]; rfl, Ctilde.smul_mem' r haxC, ?_⟩
            have heq : (⟨r • ax, Ctilde.smul_mem' r haxC⟩ : Ctilde) = r • ⟨ax, haxC⟩ := rfl
            rw [heq]
            exact M.smul_mem' r haxM
          simpa using hgoal }
    let ψ : (Ctilde ⧸ M.toSubmodule) →ₗ[F] (C ⧸ MC.toSubmodule) :=
      Submodule.mapQ M.toSubmodule MC.toSubmodule
        { toFun := fun x ↦ ⟨π x.1, (AlgebraIdeal.mem_comap (I := C) (f := π)).mp x.2⟩
          map_add' := fun x y ↦ Subtype.ext (map_add π x.1 y.1)
          map_smul' := fun r x ↦ Subtype.ext (map_smul π r x.1) }
        fun x hxM ↦ by
          rw [Submodule.mem_comap, AlgebraIdeal.mem_toSubmodule]
          change _ ∈ MC.toTwoSidedIdeal
          rw [TwoSidedIdeal.mem_mk']
          exact ⟨x.1, rfl, x.2, AlgebraIdeal.mem_toSubmodule.mp hxM⟩
    have hψ_inj : Function.Injective ψ :=
      mapQ_injective_of_ker _ _ _ _ fun x hq ↦ by
        rw [AlgebraIdeal.mem_toSubmodule] at hq ⊢
        change _ ∈ MC.toTwoSidedIdeal at hq
        rw [TwoSidedIdeal.mem_mk'] at hq
        rcases hq with ⟨a, ha_eq, haC, haM⟩
        exact (hcompat x.2 haC ha_eq.symm).mpr haM
    have hψ_surj : Function.Surjective ψ := by
      intro q
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨a, ha⟩ := hπ_surj c.1
      have haC : a ∈ Ctilde := by rw [AlgebraIdeal.mem_comap, ha]; exact c.2
      refine ⟨Submodule.Quotient.mk ⟨a, haC⟩, ?_⟩
      dsimp only [ψ]
      rw [Submodule.mapQ_apply]
      congr 1
      exact Subtype.ext ha
    have hfin_eq : Module.finrank F (C ⧸ MC.toSubmodule) = 1 := by
      rw [← (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).finrank_eq, hM1]
    exact hC MC hfin_eq
  · push Not at hP_in_M
    let inclP : P →ₗ[F] Ctilde :=
      { toFun := fun p ↦ ⟨p.1, hPCtilde p.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let M₀ : AlgebraIdeal F P :=
      { toTwoSidedIdeal := TwoSidedIdeal.mk' {p : P | inclP p ∈ M}
          (by rw [Set.mem_ofPred_eq]; exact M.zero_mem)
          (fun {x y} hx hy ↦ by
            rw [Set.mem_ofPred_eq] at hx hy ⊢
            exact M.add_mem hx hy)
          (fun {x} hx ↦ by
            rw [Set.mem_ofPred_eq] at hx ⊢
            exact M.neg_mem hx)
          (fun {a x} hx ↦ by
            rw [Set.mem_ofPred_eq] at hx ⊢
            exact M.mul_mem_left (inclP a) hx)
          (fun {x a} hx ↦ by
            rw [Set.mem_ofPred_eq] at hx ⊢
            exact M.mul_mem_right (inclP a) hx)
        smul_mem' := fun c {x} hx ↦ by
          rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hx ⊢
          exact M.smul_mem' c hx }
    let φ : (P ⧸ M₀.toSubmodule) →ₗ[F] (Ctilde ⧸ M.toSubmodule) :=
      Submodule.mapQ M₀.toSubmodule M.toSubmodule inclP fun _ hp ↦ by
        have hp' : _ ∈ M₀.toTwoSidedIdeal := (AlgebraIdeal.mem_toSubmodule (I := M₀)).mp hp
        dsimp only [M₀] at hp'
        rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hp'
        exact Submodule.mem_comap.mpr ((AlgebraIdeal.mem_toSubmodule (I := M)).mpr hp')
    have hφ_inj : Function.Injective φ :=
      mapQ_injective_of_ker _ _ _ _ fun _ hq ↦ (AlgebraIdeal.mem_toSubmodule (I := M₀)).mpr <| by
        change _ ∈ M₀.toTwoSidedIdeal
        dsimp only [M₀]
        rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
        exact hq
    have hφ_ne : φ ≠ 0 := by
      intro h0
      rcases hP_in_M with ⟨p, hp⟩
      apply hp
      have hq0 : φ (Submodule.Quotient.mk p) = 0 := congrFun (congrArg DFunLike.coe h0) _
      dsimp only [φ] at hq0
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, AlgebraIdeal.mem_toSubmodule] at hq0
      exact hq0
    exact hP M₀ (finrank_eq_one_of_injective_ne_zero φ hφ_inj hφ_ne hM1)

/-- **Lemma 5.4 (`lem:ideal of sub is ideal`)**: Let `P` be a two-sided algebra ideal of `A` and
let `P'` be a two-sided algebra ideal of `P` satisfying `(P')^2 = P'`. Then `P'` is a two-sided
algebra ideal of `A`. -/
theorem isAlgebraIdeal_of_isPerfect_ideal
    (P : AlgebraIdeal F A) (P' : AlgebraIdeal F P)
    (hperf : IsPerfectAlgebra P'.toNonUnitalSubalgebra) :
    ∃ I : AlgebraIdeal F A, (I : Set A) = Subtype.val '' (P' : Set P) := by
  let J : NonUnitalSubalgebra F P := P'.toNonUnitalSubalgebra
  let IA : AlgebraIdeal F A :=
    { toTwoSidedIdeal := TwoSidedIdeal.mk' {a : A | ∃ ha : a ∈ P, (⟨a, ha⟩ : P) ∈ P'}
        ⟨P.zero_mem, P'.zero_mem⟩
        (fun {x y} hx hy ↦ by
          rcases hx with ⟨hxP, hxP'⟩
          rcases hy with ⟨hyP, hyP'⟩
          refine ⟨P.add_mem hxP hyP, ?_⟩
          have heq : (⟨x + y, P.add_mem hxP hyP⟩ : P) = ⟨x, hxP⟩ + ⟨y, hyP⟩ := rfl
          rw [heq]
          exact P'.add_mem hxP' hyP')
        (fun {x} hx ↦ by
          rcases hx with ⟨hxP, hxP'⟩
          refine ⟨P.neg_mem hxP, ?_⟩
          have heq : (⟨-x, P.neg_mem hxP⟩ : P) = -⟨x, hxP⟩ := rfl
          rw [heq]
          exact P'.neg_mem hxP')
        (fun {a x} hx ↦ by
          rcases hx with ⟨hxP, hxP'⟩
          refine ⟨P.mul_mem_left a hxP, ?_⟩
          have hx2 : (⟨x, hxP⟩ : P) ∈ subalgMul J J := by
            rw [hperf]
            exact hxP'
          refine Submodule.span_induction
            (p := fun w _ ↦ (⟨a * w.1, P.mul_mem_left a w.2⟩ : P) ∈ P')
            ?_ ?_ ?_ ?_ hx2
          · rintro _ ⟨u, _, v, hv, rfl⟩
            have heq : (⟨a * (u * v).1, P.mul_mem_left a (u * v).2⟩ : P) =
                (⟨a * u.1, P.mul_mem_left a u.2⟩ : P) * v :=
              Subtype.ext (mul_assoc a u.1 v.1).symm
            rw [heq]
            exact P'.mul_mem_left _ hv
          · have h0 : (⟨a * (0 : P).1, P.mul_mem_left a (0 : P).2⟩ : P) = 0 :=
              Subtype.ext (mul_zero a)
            rw [h0]
            exact P'.zero_mem
          · intro w₁ w₂ _ _ ih₁ ih₂
            have hadd : (⟨a * (w₁ + w₂).1, P.mul_mem_left a (w₁ + w₂).2⟩ : P) =
                ⟨a * w₁.1, P.mul_mem_left a w₁.2⟩ + ⟨a * w₂.1, P.mul_mem_left a w₂.2⟩ :=
              Subtype.ext (mul_add a w₁.1 w₂.1)
            rw [hadd]
            exact P'.add_mem ih₁ ih₂
          · intro c w _ ih
            have hsmul : (⟨a * (c • w).1, P.mul_mem_left a (c • w).2⟩ : P) =
                c • ⟨a * w.1, P.mul_mem_left a w.2⟩ :=
              Subtype.ext (mul_smul_comm c a w.1)
            rw [hsmul]
            exact P'.smul_mem' c ih)
        (fun {x a} hx ↦ by
          rcases hx with ⟨hxP, hxP'⟩
          refine ⟨P.mul_mem_right a hxP, ?_⟩
          have hx2 : (⟨x, hxP⟩ : P) ∈ subalgMul J J := by
            rw [hperf]
            exact hxP'
          refine Submodule.span_induction
            (p := fun w _ ↦ (⟨w.1 * a, P.mul_mem_right a w.2⟩ : P) ∈ P')
            ?_ ?_ ?_ ?_ hx2
          · rintro _ ⟨u, hu, v, _, rfl⟩
            have heq : (⟨(u * v).1 * a, P.mul_mem_right a (u * v).2⟩ : P) =
                u * (⟨v.1 * a, P.mul_mem_right a v.2⟩ : P) :=
              Subtype.ext (mul_assoc u.1 v.1 a)
            rw [heq]
            exact P'.mul_mem_right _ hu
          · have h0 : (⟨(0 : P).1 * a, P.mul_mem_right a (0 : P).2⟩ : P) = 0 :=
              Subtype.ext (zero_mul a)
            rw [h0]
            exact P'.zero_mem
          · intro w₁ w₂ _ _ ih₁ ih₂
            have hadd : (⟨(w₁ + w₂).1 * a, P.mul_mem_right a (w₁ + w₂).2⟩ : P) =
                ⟨w₁.1 * a, P.mul_mem_right a w₁.2⟩ + ⟨w₂.1 * a, P.mul_mem_right a w₂.2⟩ :=
              Subtype.ext (add_mul w₁.1 w₂.1 a)
            rw [hadd]
            exact P'.add_mem ih₁ ih₂
          · intro c w _ ih
            have hsmul : (⟨(c • w).1 * a, P.mul_mem_right a (c • w).2⟩ : P) =
                c • ⟨w.1 * a, P.mul_mem_right a w.2⟩ :=
              Subtype.ext (smul_mul_assoc c w.1 a)
            rw [hsmul]
            exact P'.smul_mem' c ih)
      smul_mem' := fun c {x} hx ↦ by
        have hx' : ∃ hxP : x ∈ P, (⟨x, hxP⟩ : P) ∈ P' := by simpa using hx
        have hgoal : ∃ hxP : c • x ∈ P, (⟨c • x, hxP⟩ : P) ∈ P' := by
          rcases hx' with ⟨hxP, hxP'⟩
          refine ⟨P.smul_mem' c hxP, ?_⟩
          have heq : (⟨c • x, P.smul_mem' c hxP⟩ : P) = c • ⟨x, hxP⟩ := rfl
          rw [heq]
          exact P'.smul_mem' c hxP'
        simpa using hgoal }
  refine ⟨IA, ?_⟩
  ext x
  simp only [SetLike.mem_coe, Set.mem_image]
  constructor
  · intro hx
    have hx' : x ∈ IA.toTwoSidedIdeal := hx
    rw [TwoSidedIdeal.mem_mk'] at hx'
    rcases hx' with ⟨hxP, hxP'⟩
    exact ⟨⟨x, hxP⟩, hxP', rfl⟩
  · rintro ⟨p, hpP', rfl⟩
    change p.1 ∈ IA.toTwoSidedIdeal
    rw [TwoSidedIdeal.mem_mk']
    exact ⟨p.2, hpP'⟩

private lemma isOnePerfectAlgebra_onePerfectRadical :
    IsOnePerfectAlgebra F (onePerfectRadical F A) := by
  rw [onePerfectRadical_def, sSup_eq_iSup']
  exact isOnePerfectAlgebra_iSup
    (fun I : {I : AlgebraIdeal F A // IsOnePerfectAlgebra F I} ↦ (I : AlgebraIdeal F A))
    fun I ↦ I.2

private lemma le_onePerfectRadical_of_isOnePerfect {I : AlgebraIdeal F A}
    (hI : IsOnePerfectAlgebra F I) : I ≤ onePerfectRadical F A :=
  le_sSup hI

/-- **Proposition 5.5(1) (`1pproperties`)**: The `1`-perfect radical `𝒫_A` is perfect:
`𝒫_A ^ 2 = 𝒫_A`. -/
theorem isPerfectAlgebra_onePerfectRadical :
    IsPerfectAlgebra (onePerfectRadical F A).toNonUnitalSubalgebra := by
  have h1p : IsOnePerfectAlgebra F (onePerfectRadical F A) :=
    isOnePerfectAlgebra_onePerfectRadical (F := F) (A := A)
  let P := onePerfectRadical F A
  let Psub := P.toNonUnitalSubalgebra
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Psub.mul_mem hx hy
  · by_contra hnot
    let P2 : AlgebraIdeal F P :=
      { toTwoSidedIdeal := TwoSidedIdeal.mk'
          {x : P | (x : A) ∈ subalgMul Psub Psub}
          (by rw [Set.mem_ofPred_eq]; exact zero_mem _)
          (fun {x y} hx hy ↦ by
            rw [Set.mem_ofPred_eq] at hx hy ⊢
            exact add_mem hx hy)
          (fun {x} hx ↦ by
            rw [Set.mem_ofPred_eq] at hx ⊢
            exact neg_mem hx)
          (fun {a x} _ ↦ by
            rw [Set.mem_ofPred_eq]
            exact mul_mem_subalgMul a.2 x.2)
          (fun {x a} _ ↦ by
            rw [Set.mem_ofPred_eq]
            exact mul_mem_subalgMul x.2 a.2)
        smul_mem' := fun c {x} hx ↦ by
          rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hx ⊢
          exact Submodule.smul_mem _ c hx }
    have hntQ : Nontrivial (P ⧸ P2.toSubmodule) := by
      rw [Submodule.Quotient.nontrivial_iff]
      intro htop
      apply hnot
      intro x hxP
      have hmem : (⟨x, hxP⟩ : P) ∈ P2.toSubmodule := htop ▸ Submodule.mem_top
      change (⟨x, hxP⟩ : P) ∈ P2.toTwoSidedIdeal at hmem
      rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hmem
      exact hmem
    obtain ⟨K, hK1⟩ := exists_codimOne_submodule (F := F) (V := P ⧸ P2.toSubmodule)
    let M : AlgebraIdeal F P :=
      { toTwoSidedIdeal := TwoSidedIdeal.mk'
          {x : P | Submodule.Quotient.mk x ∈ K}
          (by rw [Set.mem_ofPred_eq, Submodule.Quotient.mk_zero]; exact K.zero_mem)
          (fun {x y} hx hy ↦ by
            rw [Set.mem_ofPred_eq] at hx hy ⊢
            rw [Submodule.Quotient.mk_add]
            exact K.add_mem hx hy)
          (fun {x} hx ↦ by
            rw [Set.mem_ofPred_eq] at hx ⊢
            rw [Submodule.Quotient.mk_neg]
            exact K.neg_mem hx)
          (fun {a x} _ ↦ by
            rw [Set.mem_ofPred_eq]
            have ha_x : a * x ∈ P2.toSubmodule := by
              change a * x ∈ P2.toTwoSidedIdeal
              rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
              exact mul_mem_subalgMul a.2 x.2
            have hq0 : (Submodule.Quotient.mk (a * x) : P ⧸ P2.toSubmodule) = 0 :=
              (Submodule.Quotient.mk_eq_zero _).mpr ha_x
            rw [hq0]
            exact K.zero_mem)
          (fun {x a} _ ↦ by
            rw [Set.mem_ofPred_eq]
            have hx_a : x * a ∈ P2.toSubmodule := by
              change x * a ∈ P2.toTwoSidedIdeal
              rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
              exact mul_mem_subalgMul x.2 a.2
            have hq0 : (Submodule.Quotient.mk (x * a) : P ⧸ P2.toSubmodule) = 0 :=
              (Submodule.Quotient.mk_eq_zero _).mpr hx_a
            rw [hq0]
            exact K.zero_mem)
        smul_mem' := fun c {x} hx ↦ by
          rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hx ⊢
          rw [Submodule.Quotient.mk_smul]
          exact K.smul_mem c hx }
    let ψ : (P ⧸ M.toSubmodule) →ₗ[F] ((P ⧸ P2.toSubmodule) ⧸ K) :=
      Submodule.mapQ M.toSubmodule K P2.toSubmodule.mkQ fun _ hx ↦ by
        have hx' : _ ∈ M.toTwoSidedIdeal := (AlgebraIdeal.mem_toSubmodule (I := M)).mp hx
        dsimp only [M] at hx'
        rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hx'
        exact Submodule.mem_comap.mpr hx'
    have hψ_inj : Function.Injective ψ :=
      mapQ_injective_of_ker _ _ _ _ fun _ hq ↦ (AlgebraIdeal.mem_toSubmodule (I := M)).mpr <| by
        change _ ∈ M.toTwoSidedIdeal
        dsimp only [M]
        rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
        exact hq
    have hψ_surj : Function.Surjective ψ := by
      intro q
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨Submodule.Quotient.mk x, rfl⟩
    have hM_codim : Module.finrank F (P ⧸ M.toSubmodule) = 1 := by
      rw [(LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).finrank_eq, hK1]
    exact h1p M hM_codim

/-- **Proposition 5.5(2) (`1pproperties`)**: The `1`-perfect radical is idempotent:
`𝒫_{𝒫_A} = 𝒫_A`. -/
theorem onePerfectRadical_onePerfectRadical :
    onePerfectRadical F (onePerfectRadical F A) = ⊤ := by
  have h1p : IsOnePerfectAlgebra F (onePerfectRadical F A) :=
    isOnePerfectAlgebra_onePerfectRadical (F := F) (A := A)
  refine le_antisymm le_top (le_sSup ?_)
  let e : (⊤ : AlgebraIdeal F (onePerfectRadical F A)) ≃ₗ[F] onePerfectRadical F A :=
    Submodule.topEquiv
  intro I hI1
  let IA : AlgebraIdeal F (onePerfectRadical F A) :=
    { toTwoSidedIdeal := TwoSidedIdeal.mk' (I.toSubmodule.map e.toLinearMap : Set _)
        (zero_mem _)
        (fun hx hy ↦ add_mem hx hy)
        (fun hx ↦ neg_mem hx)
        (fun {a x} hx ↦ by
          rcases Submodule.mem_map.mp hx with ⟨y, hyI, rfl⟩
          exact Submodule.mem_map.mpr ⟨⟨a, trivial⟩ * y, I.mul_mem_left _ hyI, rfl⟩)
        (fun {x a} hx ↦ by
          rcases Submodule.mem_map.mp hx with ⟨y, hyI, rfl⟩
          exact Submodule.mem_map.mpr ⟨y * ⟨a, trivial⟩, I.mul_mem_right _ hyI, rfl⟩)
      smul_mem' := fun c {x} hx ↦ by
        rw [TwoSidedIdeal.mem_mk'] at hx ⊢
        exact Submodule.smul_mem _ c hx }
  have hIA1 : Module.finrank F (onePerfectRadical F A ⧸ IA.toSubmodule) = 1 := by
    have hbij := mapQ_bijective_of_equiv I.toSubmodule IA.toSubmodule e fun x ↦ by
      rw [AlgebraIdeal.mem_toSubmodule, AlgebraIdeal.mem_toSubmodule]
      change e x ∈ IA.toTwoSidedIdeal ↔ _
      rw [TwoSidedIdeal.mem_mk']
      refine ⟨fun hq ↦ ?_, fun hx ↦ Submodule.mem_map_of_mem hx⟩
      rcases Submodule.mem_map.mp hq with ⟨y, hyI, hyx⟩
      exact e.injective hyx.symm ▸ hyI
    rw [← (LinearEquiv.ofBijective _ hbij).finrank_eq, hI1]
  exact h1p IA hIA1

/-- **Proposition 5.5(3) (`1pproperties`)**: The quotient by the `1`-perfect radical has zero
`1`-perfect radical: `𝒫_{A / 𝒫_A} = 0`. -/
theorem onePerfectRadical_quotient_eq_bot :
    onePerfectRadical F (onePerfectRadical F A).Quotient = ⊥ := by
  let P := onePerfectRadical F A
  let Q := P.Quotient
  let π : A →ₙₐ[F] Q := P.mkQ
  have hP1p : IsOnePerfectAlgebra F P :=
    isOnePerfectAlgebra_onePerfectRadical (F := F) (A := A)
  have hC1p : IsOnePerfectAlgebra F (onePerfectRadical F Q) :=
    isOnePerfectAlgebra_onePerfectRadical (F := F) (A := Q)
  let Ctilde : AlgebraIdeal F A := (onePerfectRadical F Q).comap π
  have hCtilde_1p : IsOnePerfectAlgebra F Ctilde :=
    isOnePerfectAlgebra_comap_quotient P hP1p π P.mkQ_surjective
      (fun _ ↦ P.mkQ_eq_zero_iff) (onePerfectRadical F Q) hC1p
  have hle_P : Ctilde ≤ P := le_onePerfectRadical_of_isOnePerfect hCtilde_1p
  ext q
  simp only [AlgebraIdeal.mem_bot]
  refine ⟨fun hq ↦ ?_, fun h0 ↦ h0 ▸ zero_mem _⟩
  obtain ⟨a, rfl⟩ := P.mkQ_surjective q
  have haC : a ∈ Ctilde :=
    (AlgebraIdeal.mem_comap (I := onePerfectRadical F Q) (f := π)).mpr hq
  exact P.mkQ_eq_zero_iff.mpr (hle_P haC)

/-- **Proposition 5.5(4) (`1pproperties`)**: Any maximal descending chain
`A = A_0 ⊃ A_1 ⊃ ... ⊃ A_r` in which each `A_{i+1}` is an ideal of `A_i` of codimension `1`
terminates at `A_r = 𝒫_A`. -/
theorem eq_onePerfectRadical_of_maximal_codimOne_chain
    {r : ℕ} (S : Fin (r + 1) → NonUnitalSubalgebra F A)
    (h0 : S 0 = ⊤)
    (hstep : ∀ k : Fin r, ∃ (_ : S k.succ ≤ S k.castSucc) (Ik : AlgebraIdeal F (S k.castSucc)),
      (Ik : Set (S k.castSucc)) = {x : S k.castSucc | (x : A) ∈ S k.succ} ∧
      Module.finrank F (S k.castSucc ⧸ Ik.toSubmodule) = 1)
    (hmax : ∀ I : AlgebraIdeal F (S (Fin.last r)),
      Module.finrank F (S (Fin.last r) ⧸ I.toSubmodule) ≠ 1) :
    S (Fin.last r) = (onePerfectRadical F A).toNonUnitalSubalgebra := by
  let P := onePerfectRadical F A
  refine le_antisymm ?_ ?_
  · have hlast_perf : IsPerfectAlgebra (S (Fin.last r)) := by
      have hmem_top :
          (⊤ : AlgebraIdeal F (S (Fin.last r))) ∈
            {I : AlgebraIdeal F (S (Fin.last r)) | IsOnePerfectAlgebra F I} := by
        let e : (⊤ : AlgebraIdeal F (S (Fin.last r))) ≃ₗ[F] S (Fin.last r) :=
          Submodule.topEquiv
        intro I hI1
        let IA : AlgebraIdeal F (S (Fin.last r)) :=
          { toTwoSidedIdeal := TwoSidedIdeal.mk' (I.toSubmodule.map e.toLinearMap : Set _)
              (zero_mem _) (fun hx hy ↦ add_mem hx hy) (fun hx ↦ neg_mem hx)
              (fun {a x} hx ↦ by
                rcases Submodule.mem_map.mp hx with ⟨y, hyI, rfl⟩
                exact Submodule.mem_map.mpr ⟨⟨a, trivial⟩ * y, I.mul_mem_left _ hyI, rfl⟩)
              (fun {x a} hx ↦ by
                rcases Submodule.mem_map.mp hx with ⟨y, hyI, rfl⟩
                exact Submodule.mem_map.mpr ⟨y * ⟨a, trivial⟩, I.mul_mem_right _ hyI, rfl⟩)
            smul_mem' := fun c {x} hx ↦ by
              rw [TwoSidedIdeal.mem_mk'] at hx ⊢
              exact Submodule.smul_mem _ c hx }
        let ψ : ((⊤ : AlgebraIdeal F (S (Fin.last r))) ⧸ I.toSubmodule) →ₗ[F]
            (S (Fin.last r) ⧸ IA.toSubmodule) :=
          Submodule.mapQ I.toSubmodule IA.toSubmodule e.toLinearMap fun x hx ↦ by
            rw [Submodule.mem_comap, AlgebraIdeal.mem_toSubmodule]
            change e x ∈ IA.toTwoSidedIdeal
            rw [TwoSidedIdeal.mem_mk']
            exact Submodule.mem_map_of_mem hx
        have hψ_inj : Function.Injective ψ :=
          mapQ_injective_of_ker _ _ _ _ fun x hq ↦ by
            rw [AlgebraIdeal.mem_toSubmodule] at hq
            change e x ∈ IA.toTwoSidedIdeal at hq
            rw [TwoSidedIdeal.mem_mk', SetLike.mem_coe, Submodule.mem_map] at hq
            rcases hq with ⟨y, hyI, hyx⟩
            exact e.injective hyx.symm ▸ hyI
        have hψ_surj : Function.Surjective ψ := by
          intro q
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          refine ⟨Submodule.Quotient.mk (e.symm y), ?_⟩
          dsimp only [ψ]
          rw [Submodule.mapQ_apply]
          exact congrArg Submodule.Quotient.mk (e.apply_symm_apply y)
        have hIA1 : Module.finrank F (S (Fin.last r) ⧸ IA.toSubmodule) = 1 := by
          rw [← (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).finrank_eq, hI1]
        exact hmax IA hIA1
      have htop_r : onePerfectRadical F (S (Fin.last r)) = ⊤ :=
        le_antisymm le_top (le_onePerfectRadical_of_isOnePerfect hmem_top)
      have hp := isPerfectAlgebra_onePerfectRadical (F := F) (A := S (Fin.last r))
      rw [htop_r] at hp
      refine le_antisymm ?_ fun x hx ↦ ?_
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨u, hu, v, hv, rfl⟩
        exact (S (Fin.last r)).mul_mem hu hv
      · have hx_top : (⟨x, hx⟩ : S (Fin.last r)) ∈
            (⊤ : AlgebraIdeal F (S (Fin.last r))).toNonUnitalSubalgebra.toSubmodule := trivial
        rw [← hp] at hx_top
        refine Submodule.span_induction (R := F)
          (p := fun (w : S (Fin.last r)) _ ↦
            (w : A) ∈ subalgMul (S (Fin.last r)) (S (Fin.last r)))
          ?_ (zero_mem _) (fun _ _ _ _ hu hv ↦ add_mem hu hv)
          (fun c _ _ hu ↦ Submodule.smul_mem _ c hu) hx_top
        rintro _ ⟨u, _, v, _, hw⟩
        rw [hw, MulMemClass.coe_mul]
        exact mul_mem_subalgMul u.2 v.2
    have hind : ∀ (d : ℕ) (hd : d ≤ r),
        ∃ (hle : S (Fin.last r) ≤ S ⟨r - d, by omega⟩)
          (Id : AlgebraIdeal F (S ⟨r - d, by omega⟩)),
          (Id : Set (S ⟨r - d, by omega⟩)) =
            {x : S ⟨r - d, by omega⟩ | (x : A) ∈ S (Fin.last r)} := by
      intro d
      induction d with
      | zero =>
        intro _
        refine ⟨by simp [Fin.last], ⊤, ?_⟩
        ext x
        simp [Fin.last]
      | succ d ih =>
        intro hd
        obtain ⟨hle_prev, Id, hId⟩ := ih (by omega)
        let k : Fin r := ⟨r - (d + 1), by omega⟩
        have hk_succ : k.succ = ⟨r - d, by omega⟩ := by
          ext
          dsimp only [k, Fin.succ]
          omega
        obtain ⟨hk_le, Ik, hIk_set, _⟩ := hstep k
        have hle_succ : S (Fin.last r) ≤ S k.succ := hk_succ ▸ hle_prev
        have hle_cast : S (Fin.last r) ≤ S k.castSucc := hle_succ.trans hk_le
        let Id_Ik : AlgebraIdeal F Ik :=
          { toTwoSidedIdeal := TwoSidedIdeal.mk'
              {x : Ik | (x.1 : A) ∈ S (Fin.last r)}
              (zero_mem _) (fun hx hy ↦ add_mem hx hy) (fun hx ↦ neg_mem hx)
              (fun {a x} hx ↦ by
                have ha_succ : (a.1 : A) ∈ S k.succ := by
                  have haIk : a.1 ∈ (Ik : Set (S k.castSucc)) := a.2
                  rw [hIk_set] at haIk
                  exact haIk
                have hx_last : (x.1 : A) ∈ S (Fin.last r) := hx
                have hx_prev : (⟨(x.1 : A), hle_prev hx_last⟩ : S ⟨r - d, _⟩) ∈ Id := by
                  change (⟨(x.1 : A), hle_prev hx_last⟩ : S ⟨r - d, _⟩) ∈
                    (Id : Set (S ⟨r - d, _⟩))
                  rw [hId]
                  exact hx_last
                have hmul_mem :
                    ((⟨(a.1 : A), hk_succ ▸ ha_succ⟩ : S ⟨r - d, _⟩) *
                      ⟨(x.1 : A), hle_prev hx_last⟩ : S ⟨r - d, _⟩) ∈
                      (Id : Set (S ⟨r - d, _⟩)) :=
                  Id.mul_mem_left _ hx_prev
                rw [hId] at hmul_mem
                exact hmul_mem)
              (fun {x a} hx ↦ by
                have ha_succ : (a.1 : A) ∈ S k.succ := by
                  have haIk : a.1 ∈ (Ik : Set (S k.castSucc)) := a.2
                  rw [hIk_set] at haIk
                  exact haIk
                have hx_last : (x.1 : A) ∈ S (Fin.last r) := hx
                have hx_prev : (⟨(x.1 : A), hle_prev hx_last⟩ : S ⟨r - d, _⟩) ∈ Id := by
                  change (⟨(x.1 : A), hle_prev hx_last⟩ : S ⟨r - d, _⟩) ∈
                    (Id : Set (S ⟨r - d, _⟩))
                  rw [hId]
                  exact hx_last
                have hmul_mem :
                    ((⟨(x.1 : A), hle_prev hx_last⟩ : S ⟨r - d, _⟩) *
                      ⟨(a.1 : A), hk_succ ▸ ha_succ⟩ : S ⟨r - d, _⟩) ∈
                      (Id : Set (S ⟨r - d, _⟩)) :=
                  Id.mul_mem_right _ hx_prev
                rw [hId] at hmul_mem
                exact hmul_mem)
            smul_mem' := fun c {x} hx ↦ by
              rw [TwoSidedIdeal.mem_mk'] at hx ⊢
              exact (S (Fin.last r)).smul_mem c hx }
        have hId_Ik_perf : IsPerfectAlgebra Id_Ik.toNonUnitalSubalgebra := by
          refine le_antisymm ?_ fun x hx ↦ ?_
          · refine Submodule.span_le.mpr ?_
            rintro _ ⟨u, hu, v, hv, rfl⟩
            exact Id_Ik.toNonUnitalSubalgebra.mul_mem hu hv
          · have hx_in : x ∈ Id_Ik := hx
            change x ∈ Id_Ik.toTwoSidedIdeal at hx_in
            rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hx_in
            have hx_last : (x.1 : A) ∈ subalgMul (S (Fin.last r)) (S (Fin.last r)) := by
              rw [hlast_perf]
              exact hx_in
            refine (Submodule.span_induction
              (p := fun w _ ↦
                ∃ hwIk : ∃ hw_c : w ∈ S k.castSucc, (⟨w, hw_c⟩ : S k.castSucc) ∈ Ik,
                  (⟨⟨w, hwIk.1⟩, hwIk.2⟩ : Ik) ∈ subalgMul Id_Ik.toNonUnitalSubalgebra
                    Id_Ik.toNonUnitalSubalgebra)
              ?_ ?_ ?_ ?_ hx_last).2
            · rintro _ ⟨u, hu, v, hv, rfl⟩
              have huIk : (⟨u, hle_cast hu⟩ : S k.castSucc) ∈ Ik := by
                change (⟨u, hle_cast hu⟩ : S k.castSucc) ∈ (Ik : Set (S k.castSucc))
                rw [hIk_set]
                exact hle_succ hu
              have hvIk : (⟨v, hle_cast hv⟩ : S k.castSucc) ∈ Ik := by
                change (⟨v, hle_cast hv⟩ : S k.castSucc) ∈ (Ik : Set (S k.castSucc))
                rw [hIk_set]
                exact hle_succ hv
              refine ⟨⟨(S k.castSucc).mul_mem (hle_cast hu) (hle_cast hv),
                Ik.mul_mem_left ⟨u, hle_cast hu⟩ hvIk⟩, ?_⟩
              have hu_mem : (⟨⟨u, hle_cast hu⟩, huIk⟩ : Ik) ∈ Id_Ik.toNonUnitalSubalgebra := by
                change (⟨⟨u, hle_cast hu⟩, huIk⟩ : Ik) ∈ Id_Ik.toTwoSidedIdeal
                rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
                exact hu
              have hv_mem : (⟨⟨v, hle_cast hv⟩, hvIk⟩ : Ik) ∈ Id_Ik.toNonUnitalSubalgebra := by
                change (⟨⟨v, hle_cast hv⟩, hvIk⟩ : Ik) ∈ Id_Ik.toTwoSidedIdeal
                rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
                exact hv
              convert mul_mem_subalgMul hu_mem hv_mem using 1
            · refine ⟨⟨zero_mem _, Ik.zero_mem⟩, ?_⟩
              have h0 : (⟨⟨0, zero_mem _⟩, Ik.zero_mem⟩ : Ik) = 0 := rfl
              rw [h0]
              exact zero_mem _
            · rintro w₁ w₂ _ _ ⟨hw₁, ih₁⟩ ⟨hw₂, ih₂⟩
              refine ⟨⟨add_mem hw₁.1 hw₂.1, Ik.add_mem hw₁.2 hw₂.2⟩, ?_⟩
              have hadd : (⟨⟨w₁ + w₂, add_mem hw₁.1 hw₂.1⟩, Ik.add_mem hw₁.2 hw₂.2⟩ : Ik) =
                  ⟨⟨w₁, hw₁.1⟩, hw₁.2⟩ + ⟨⟨w₂, hw₂.1⟩, hw₂.2⟩ := rfl
              rw [hadd]
              exact add_mem ih₁ ih₂
            · rintro c w _ ⟨hw, ih⟩
              refine ⟨⟨(S k.castSucc).smul_mem c hw.1, Ik.smul_mem' c hw.2⟩, ?_⟩
              have hsmul : (⟨⟨c • w, (S k.castSucc).smul_mem c hw.1⟩,
                  Ik.smul_mem' c hw.2⟩ : Ik) = c • ⟨⟨w, hw.1⟩, hw.2⟩ := rfl
              rw [hsmul]
              exact Submodule.smul_mem _ c ih
        obtain ⟨I_cast, hI_cast⟩ := isAlgebraIdeal_of_isPerfect_ideal Ik Id_Ik hId_Ik_perf
        refine ⟨hle_cast, I_cast, ?_⟩
        ext x
        rw [hI_cast]
        simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨y, hy, rfl⟩
          change y ∈ Id_Ik.toTwoSidedIdeal at hy
          rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hy
          exact hy
        · intro hx
          have hxIk : x ∈ Ik := by
            change x ∈ (Ik : Set (S k.castSucc))
            rw [hIk_set]
            exact hle_succ hx
          refine ⟨⟨x, hxIk⟩, ?_, rfl⟩
          change (⟨x, hxIk⟩ : Ik) ∈ Id_Ik.toTwoSidedIdeal
          rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
          exact hx
    let idx0 : Fin (r + 1) := ⟨r - r, by omega⟩
    obtain ⟨hle0, I0, hI0⟩ := hind r le_rfl
    have hidx0 : idx0 = 0 := by
      ext
      simp [idx0]
    let IA : AlgebraIdeal F A :=
      { toTwoSidedIdeal := TwoSidedIdeal.mk' (S (Fin.last r) : Set A)
          (zero_mem _) (fun hx hy ↦ add_mem hx hy) (fun hx ↦ neg_mem hx)
          (fun {a x} hx ↦ by
            have ha0 : a ∈ S idx0 := by
              rw [hidx0, h0]
              exact NonUnitalAlgebra.mem_top
            have hx0 : (⟨x, hle0 hx⟩ : S idx0) ∈ (I0 : Set (S idx0)) := by
              rw [hI0]
              exact hx
            have hmul : ((⟨a, ha0⟩ : S idx0) * ⟨x, hle0 hx⟩ : S idx0) ∈
                (I0 : Set (S idx0)) := I0.mul_mem_left _ hx0
            rw [hI0] at hmul
            have hmul' : Subtype.val ((⟨a, ha0⟩ : S idx0) * ⟨x, hle0 hx⟩) ∈ S (Fin.last r) :=
              hmul
            rw [MulMemClass.coe_mul] at hmul'
            exact hmul')
          (fun {x a} hx ↦ by
            have ha0 : a ∈ S idx0 := by
              rw [hidx0, h0]
              exact NonUnitalAlgebra.mem_top
            have hx0 : (⟨x, hle0 hx⟩ : S idx0) ∈ (I0 : Set (S idx0)) := by
              rw [hI0]
              exact hx
            have hmul : ((⟨x, hle0 hx⟩ : S idx0) * ⟨a, ha0⟩ : S idx0) ∈
                (I0 : Set (S idx0)) := I0.mul_mem_right _ hx0
            rw [hI0] at hmul
            have hmul' : Subtype.val ((⟨x, hle0 hx⟩ : S idx0) * ⟨a, ha0⟩) ∈ S (Fin.last r) :=
              hmul
            rw [MulMemClass.coe_mul] at hmul'
            exact hmul')
        smul_mem' := fun c {x} hx ↦ by
          rw [TwoSidedIdeal.mem_mk'] at hx ⊢
          exact (S (Fin.last r)).smul_mem c hx }
    have hIA_1p : IsOnePerfectAlgebra F IA := by
      let e : IA ≃ₗ[F] S (Fin.last r) :=
        { toFun := fun x ↦ ⟨x.1, by
            have hx := x.2
            change x.1 ∈ IA.toTwoSidedIdeal at hx
            rw [TwoSidedIdeal.mem_mk'] at hx
            exact hx⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun x ↦ ⟨x.1, by
            change x.1 ∈ IA.toTwoSidedIdeal
            rw [TwoSidedIdeal.mem_mk']
            exact x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      intro I hI1
      let IS : AlgebraIdeal F (S (Fin.last r)) :=
        { toTwoSidedIdeal := TwoSidedIdeal.mk' {x : S (Fin.last r) | e.symm x ∈ I}
            (by rw [Set.mem_ofPred_eq]; exact I.zero_mem)
            (fun {x y} hx hy ↦ by
              rw [Set.mem_ofPred_eq] at hx hy ⊢
              exact I.add_mem hx hy)
            (fun {x} hx ↦ by
              rw [Set.mem_ofPred_eq] at hx ⊢
              exact I.neg_mem hx)
            (fun {a x} hx ↦ by
              rw [Set.mem_ofPred_eq] at hx ⊢
              exact I.mul_mem_left (e.symm a) hx)
            (fun {x a} hx ↦ by
              rw [Set.mem_ofPred_eq] at hx ⊢
              exact I.mul_mem_right (e.symm a) hx)
          smul_mem' := fun c {x} hx ↦ by
            rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hx ⊢
            exact I.smul_mem' c hx }
      have hIS1 : Module.finrank F (S (Fin.last r) ⧸ IS.toSubmodule) = 1 := by
        have hbij := mapQ_bijective_of_equiv I.toSubmodule IS.toSubmodule e fun x ↦ by
          rw [AlgebraIdeal.mem_toSubmodule, AlgebraIdeal.mem_toSubmodule]
          change e x ∈ IS.toTwoSidedIdeal ↔ _
          rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply]
        rw [← (LinearEquiv.ofBijective _ hbij).finrank_eq, hI1]
      exact hmax IS hIS1
    intro x hx
    have hxIA : x ∈ IA := by
      change x ∈ IA.toTwoSidedIdeal
      rw [TwoSidedIdeal.mem_mk']
      exact hx
    exact le_onePerfectRadical_of_isOnePerfect hIA_1p hxIA
  · have hP1p : IsOnePerfectAlgebra F (onePerfectRadical F A) :=
      isOnePerfectAlgebra_onePerfectRadical (F := F) (A := A)
    have hind_le : ∀ (m : ℕ) (hm : m ≤ r),
        (onePerfectRadical F A).toNonUnitalSubalgebra ≤ S ⟨m, by omega⟩ := by
      intro m
      induction m with
      | zero =>
        intro _
        have hS0 : S ⟨0, by omega⟩ = ⊤ := h0
        rw [hS0]
        exact le_top
      | succ m ih =>
        intro hm
        have hle_m := ih (by omega)
        let k : Fin r := ⟨m, by omega⟩
        have hk_succ : k.succ = ⟨m + 1, by omega⟩ := by
          ext
          dsimp only [k, Fin.succ]
        obtain ⟨_, Ik, hIk_set, hIk_codim⟩ := hstep k
        rw [← hk_succ]
        intro x hxP
        by_contra hx_not_succ
        let inclP : P →ₗ[F] S k.castSucc :=
          { toFun := fun p ↦ ⟨p.1, hle_m p.2⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        let M₀ : AlgebraIdeal F P :=
          { toTwoSidedIdeal := TwoSidedIdeal.mk' {p : P | inclP p ∈ Ik}
              (by rw [Set.mem_ofPred_eq]; exact Ik.zero_mem)
              (fun {u v} hu hv ↦ by
                rw [Set.mem_ofPred_eq] at hu hv ⊢
                exact Ik.add_mem hu hv)
              (fun {u} hu ↦ by
                rw [Set.mem_ofPred_eq] at hu ⊢
                exact Ik.neg_mem hu)
              (fun {a u} hu ↦ by
                rw [Set.mem_ofPred_eq] at hu ⊢
                exact Ik.mul_mem_left (inclP a) hu)
              (fun {u a} hu ↦ by
                rw [Set.mem_ofPred_eq] at hu ⊢
                exact Ik.mul_mem_right (inclP a) hu)
            smul_mem' := fun c {u} hu ↦ by
              rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hu ⊢
              exact Ik.smul_mem' c hu }
        let φ : (P ⧸ M₀.toSubmodule) →ₗ[F] (S k.castSucc ⧸ Ik.toSubmodule) :=
          Submodule.mapQ M₀.toSubmodule Ik.toSubmodule inclP fun _ hp ↦ by
            have hp' : _ ∈ M₀.toTwoSidedIdeal := (AlgebraIdeal.mem_toSubmodule (I := M₀)).mp hp
            dsimp only [M₀] at hp'
            rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at hp'
            exact Submodule.mem_comap.mpr ((AlgebraIdeal.mem_toSubmodule (I := Ik)).mpr hp')
        have hφ_inj : Function.Injective φ := by
          rw [injective_iff_map_eq_zero]
          intro q hq
          obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          dsimp only [φ] at hq
          rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero,
            AlgebraIdeal.mem_toSubmodule] at hq
          refine (Submodule.Quotient.mk_eq_zero _).mpr
            ((AlgebraIdeal.mem_toSubmodule (I := M₀)).mpr ?_)
          change _ ∈ M₀.toTwoSidedIdeal
          dsimp only [M₀]
          rw [TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
          exact hq
        have hφ_ne : φ ≠ 0 := by
          intro hφ0
          apply hx_not_succ
          have hxP' : x ∈ P := hxP
          have hq0 : φ (Submodule.Quotient.mk ⟨x, hxP'⟩) = 0 :=
            congrFun (congrArg DFunLike.coe hφ0) _
          dsimp only [φ] at hq0
          rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero,
            AlgebraIdeal.mem_toSubmodule] at hq0
          have hxIk : inclP ⟨x, hxP'⟩ ∈ (Ik : Set (S k.castSucc)) := hq0
          rw [hIk_set] at hxIk
          exact hxIk
        exact hP1p M₀ (finrank_eq_one_of_injective_ne_zero φ hφ_inj hφ_ne hIk_codim)
    have hlast_eq : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r := rfl
    rw [← hlast_eq]
    exact hind_le r le_rfl

end Section5Algebras

end Papers.arxiv_2101_02276

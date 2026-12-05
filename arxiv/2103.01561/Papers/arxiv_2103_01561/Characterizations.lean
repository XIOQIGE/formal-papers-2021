module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "Ideals in BIT speciale
   varieties", arXiv:2103.01561, https://arxiv.org/abs/2103.01561. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01561.SplitTerms
import Mathlib.GroupTheory.Perm.Fin

/-!
# Congruence and Subset Characterizations of Ideals in BIT Speciale Varieties

Complete formalization of Section 2 (lines 100–334) of Dali Zangurashvili, *Ideals in BIT speciale
varieties* (`arXiv:2103.01561`), under standard Lean axioms:

- Four-way characterization of the congruence associated with a `0`-ideal (`congruence_ideal_tfae`)
  and diagonal coset inclusion `alphaThetaDiagSub_of_isZeroIdeal`, together with a concrete
  non-normal subgroup counterexample in `Equiv.Perm (Fin 3)` showing the converse fails
  (`exists_group_alphaThetaDiagSub_not_isZeroIdeal`).
- Ursini coset lemmas: `evalTheta_evalZero`, `ursiniClass_subset_thetaSet`,
  `thetaSet_evalZero_eq`, `zero_mem_of_alphaThetaDiagSub`, and
  `alphaThetaDiagSub_iff_ursiniClass_eq_and_alpha_mem`.
- Seven-way characterization of `0`-ideals (`isZeroIdeal_tfae`) and its semi-abelian subalgebra
  replacement (`isZeroIdeal_semiAbelian_tfae`).
- Right-cancellable algebras: counterexample to the unrestricted prose claim on `Multiplicative ℤ`
  (`exists_rightCancellable_not_alphaThetaDiagSub`) and the repaired closure criterion
  `alphaThetaDiagSub_of_isRightCancellable`.

## Main declarations

- `Papers.«arxiv-2103.01561».congruence_ideal_tfae`,
  `Papers.«arxiv-2103.01561».alphaThetaDiagSub_of_isZeroIdeal`,
  `Papers.«arxiv-2103.01561».exists_group_alphaThetaDiagSub_not_isZeroIdeal`.
- `Papers.«arxiv-2103.01561».evalTheta_evalZero`,
  `Papers.«arxiv-2103.01561».ursiniClass_subset_thetaSet`,
  `Papers.«arxiv-2103.01561».thetaSet_evalZero_eq`,
  `Papers.«arxiv-2103.01561».zero_mem_of_alphaThetaDiagSub`,
  `Papers.«arxiv-2103.01561».alphaThetaDiagSub_iff_ursiniClass_eq_and_alpha_mem`.
- `Papers.«arxiv-2103.01561».isZeroIdeal_tfae`,
  `Papers.«arxiv-2103.01561».isZeroIdeal_semiAbelian_tfae`.
- `Papers.«arxiv-2103.01561».alphaThetaDiagSub_of_isRightCancellable`,
  `Papers.«arxiv-2103.01561».exists_rightCancellable_not_alphaThetaDiagSub`.

## Source correspondence

- `main.tex` (`arXiv:2103.01561`), Section 2:
  - Proposition 2.1 (lines 120–131): `congruence_ideal_tfae`.
  - Inclusion `(2.1)` and group counterexample remark (lines 135–141):
    `alphaThetaDiagSub_of_isZeroIdeal`, `exists_group_alphaThetaDiagSub_not_isZeroIdeal`.
  - Identity `(2.2)` and Lemmas 2.2–2.4 (lines 152–230): `evalTheta_evalZero`,
    `ursiniClass_subset_thetaSet`, `thetaSet_evalZero_eq`,
    `alphaThetaDiagSub_iff_ursiniClass_eq_and_alpha_mem`.
  - Theorem 2.5 and semi-abelian replacement (lines 233–328): `isZeroIdeal_tfae`,
    `isZeroIdeal_semiAbelian_tfae`.
  - Right-cancellable observation (lines 329–334): `alphaThetaDiagSub_of_isRightCancellable`,
    `exists_rightCancellable_not_alphaThetaDiagSub`.

## Formalization notes

In Section 2 (lines 329–334), the prose states that inclusion `(2.9)` holds for *any* subset `H` of
a right-cancellable `V`-algebra `A`. On the additive group `ℤ` (`Multiplicative ℤ` in
`groupVariety`), the non-negative submonoid `H = {n | 0 ≤ n}` is non-empty, contains `0`, and is
closed under `θ` and `α(-, 0)`, yet `α(θ(0, 0), θ(1, 0)) = -1 ∉ H`
(`exists_rightCancellable_not_alphaThetaDiagSub`). Inclusion `(2.9)` holds whenever `H` is
non-empty and closed under `θ` and `αᵢ` (`alphaThetaDiagSub_of_isRightCancellable`), in particular
for subalgebras. See `README.md#formalization-notes`.
-/

public section

universe u v w

namespace Papers.arxiv_2103_01561

open FirstOrder FirstOrder.Language

/-! ### 1. Congruence Characterization and Diagonal Inclusion -/

section Proposition21AndDiagonal
variable {L : Language.{u, v}} {V : L.Variety} {ut : L.UrsiniTerms}
  {M : Type w} [L.Structure M]

/-- Four-way equivalence characterizing the congruence `θ` with `0`-kernel `H` in a model of a
variety equipped with Ursini terms: `θ a b`, `∀ i, αᵢ(a, b) ∈ H`, `a ∈ θ(H, …, H, b)`, and
`b ∈ θ(H, …, H, a)`. -/
theorem congruence_ideal_tfae (hut : SatisfiesUrsiniTerms V ut) (hM : V.Models M)
    {H : Set M} {θ : L.Congruence M} (hker : θ.kerClass ut.zero = H) (a b : M) :
    List.TFAE [θ a b, ∀ i, ut.evalAlpha i a b ∈ H,
      a ∈ ut.thetaSet H b, b ∈ ut.thetaSet H a] := by
  have hU := hut.holdsIn hM
  have h12 : θ a b ↔ ∀ i, ut.evalAlpha i a b ∈ H := by
    rw [hU.congruence_iff_forall_evalAlpha_mem_kerClass θ a b, hker]
  have h13 : θ a b ↔ a ∈ ut.thetaSet H b := by
    rw [hU.congruence_iff_mem_thetaSet_kerClass θ a b, hker]
  have h14 : θ a b ↔ b ∈ ut.thetaSet H a := by
    rw [hU.congruence_iff_mem_thetaSet_kerClass_symm θ a b, hker]
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_have 1 ↔ 4 := h14
  tfae_finish

/-- Specialization of `congruence_ideal_tfae` to `ut.idealCongruence hut hM hH`. -/
theorem idealCongruence_tfae (hut : SatisfiesUrsiniTerms V ut) (hM : V.Models M)
    {H : Set M} (hH : V.IsZeroIdeal ut.zero H) (a b : M) :
    List.TFAE [ut.idealCongruence hut hM hH a b, ∀ i, ut.evalAlpha i a b ∈ H,
      a ∈ ut.thetaSet H b, b ∈ ut.thetaSet H a] :=
  congruence_ideal_tfae hut hM (ut.kerClass_idealCongruence hut hM hH) a b

/-- Every `0`-ideal `H` in a model of a variety with Ursini terms satisfies the diagonal coset
inclusion `αᵢ(θ(H, …, H, a), θ(H, …, H, a)) ⊆ H`. -/
theorem alphaThetaDiagSub_of_isZeroIdeal (hut : SatisfiesUrsiniTerms V ut) (hM : V.Models M)
    {H : Set M} (hH : V.IsZeroIdeal ut.zero H) : AlphaThetaDiagSub ut H := by
  rw [alphaThetaDiagSub_iff]
  intro a i z hz
  rcases Set.mem_image2.mp hz with ⟨x, hx, y, hy, rfl⟩
  let θ := ut.idealCongruence hut hM hH
  have hker := ut.kerClass_idealCongruence hut hM hH
  have hxa : θ x a := ((congruence_ideal_tfae hut hM hker x a).out 3 1).mp hx
  have hya : θ y a := ((congruence_ideal_tfae hut hM hker y a).out 3 1).mp hy
  have hxy : θ x y := θ.trans hxa (θ.symm hya)
  have himp : θ x y ↔ ∀ j, ut.evalAlpha j x y ∈ H :=
    (congruence_ideal_tfae hut hM hker x y).out 1 2
  exact himp.mp hxy i

end Proposition21AndDiagonal

section GroupCounterexampleRemark

/-- Canonical index `0 : Fin groupUrsiniTerms.arity`. -/
def groupUrsiniIdx : Fin groupUrsiniTerms.arity := ⟨0, Nat.zero_lt_one⟩

@[simp] theorem evalZero_ofGroupTerms {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (e : L.Term Empty) (inv : L.Term (Fin 1)) (mul : L.Term (Fin 2)) :
    (UrsiniTerms.ofGroupTerms e inv mul).evalZero M = closedEval e M := rfl

@[simp] theorem evalAlpha_ofGroupTerms {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (e : L.Term Empty) (inv : L.Term (Fin 1)) (mul : L.Term (Fin 2))
    (i : Fin (UrsiniTerms.ofGroupTerms e inv mul).arity) (x y : M) :
    (UrsiniTerms.ofGroupTerms e inv mul).evalAlpha i x y =
      mul.realize ![x, inv.realize ![y] ] := by
  change (mul.subst ![Term.var 0, inv.relabel (fun _ ↦ 1)]).realize ![x, y] = _
  rw [Term.realize_subst]
  congr 1; funext j; fin_cases j
  · rfl
  · change (inv.relabel (fun _ ↦ 1)).realize ![x, y] = inv.realize ![y]
    rw [Term.realize_relabel]
    congr 1; funext r; fin_cases r; rfl

@[simp] theorem evalTheta_ofGroupTerms {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (e : L.Term Empty) (inv : L.Term (Fin 1)) (mul : L.Term (Fin 2))
    (h : Fin (UrsiniTerms.ofGroupTerms e inv mul).arity → M) (b : M) :
    (UrsiniTerms.ofGroupTerms e inv mul).evalTheta h b =
      mul.realize ![h ⟨0, Nat.zero_lt_one⟩, b] := by
  change mul.realize (Fin.snoc h b) = mul.realize ![h ⟨0, Nat.zero_lt_one⟩, b]
  congr 1; funext j; fin_cases j <;> simp [Fin.snoc]

@[simp] theorem groupUrsiniTerms_evalZero (G : Type w) [Group G] :
    @UrsiniTerms.evalZero Language.group groupUrsiniTerms G
      (TauCeti.Group.structureOfGroup G) = 1 := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  simp [UrsiniTerms.evalZero_def, closedEval_def, TauCeti.Group.realize_one]

@[simp] theorem groupUrsiniTerms_evalAlpha (G : Type w) [Group G]
    (i : Fin groupUrsiniTerms.arity) (x y : G) :
    @UrsiniTerms.evalAlpha Language.group G (TauCeti.Group.structureOfGroup G)
      groupUrsiniTerms i x y = x * y⁻¹ := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  exact (evalAlpha_ofGroupTerms (1 : Language.group.Term Empty) (Term.var 0)⁻¹
    (Term.var 0 * Term.var 1) i x y).trans (by
      simp [TauCeti.Group.realize_mul, TauCeti.Group.realize_inv])

@[simp] theorem groupUrsiniTerms_evalTheta (G : Type w) [Group G]
    (h : Fin groupUrsiniTerms.arity → G) (b : G) :
    @UrsiniTerms.evalTheta Language.group G (TauCeti.Group.structureOfGroup G)
      groupUrsiniTerms h b = h groupUrsiniIdx * b := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  exact (evalTheta_ofGroupTerms (1 : Language.group.Term Empty) (Term.var 0)⁻¹
    (Term.var 0 * Term.var 1) h b).trans (by
      simp [TauCeti.Group.realize_mul]; rfl)

/-- In `groupVariety`, there exists a group `G` (`Equiv.Perm (Fin 3)`) and a non-empty subalgebra
`H` (`{1, swap 0 1}`) satisfying the diagonal coset inclusion `AlphaThetaDiagSub groupUrsiniTerms H`
that is not a `0`-ideal. -/
theorem exists_group_alphaThetaDiagSub_not_isZeroIdeal :
    ∃ (G : Type) (str : Language.group.Structure G) (H : Set G),
      @Variety.Models Language.group groupVariety G str ∧
      H.Nonempty ∧
      @IsSubalgebra Language.group G str H ∧
      @AlphaThetaDiagSub Language.group G str groupUrsiniTerms H ∧
      ¬ @Variety.IsZeroIdeal Language.group G str groupVariety groupUrsiniTerms.zero H := by
  let G := Equiv.Perm (Fin 3)
  let str : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  let _ : Language.group.Structure G := str
  let s01 : G := Equiv.swap 0 1
  let s12 : G := Equiv.swap 1 2
  let H : Set G := {1, s01}
  have hs01_sq : s01 * s01 = 1 := Equiv.swap_mul_self 0 1
  have hs01_inv : s01⁻¹ = s01 := inv_eq_iff_mul_eq_one.mpr hs01_sq
  have hmul : ∀ {x y : G}, x ∈ H → y ∈ H → x * y ∈ H := by
    rintro x y (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul s01)
    · exact Or.inr (mul_one s01)
    · exact Or.inl hs01_sq
  have hinv : ∀ {x : G}, x ∈ H → x⁻¹ ∈ H := by
    rintro x (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr hs01_inv
  refine ⟨G, str, H, models_groupVariety_of_group G, ⟨1, Or.inl rfl⟩, ?_, ?_, ?_⟩
  · rw [isSubalgebra_iff]
    intro k f x hx
    cases f with
    | one =>
        rw [TauCeti.Group.funMap_one]
        exact Or.inl rfl
    | inv =>
        rw [TauCeti.Group.funMap_inv]
        exact hinv (hx 0)
    | mul =>
        rw [TauCeti.Group.funMap_mul]
        exact hmul (hx 0) (hx 1)
  · rw [alphaThetaDiagSub_iff_forall]
    intro a i h h' hh hh'
    rw [groupUrsiniTerms_evalTheta, groupUrsiniTerms_evalTheta, groupUrsiniTerms_evalAlpha]
    have hcancel : (h groupUrsiniIdx * a) * (h' groupUrsiniIdx * a)⁻¹ =
        h groupUrsiniIdx * (h' groupUrsiniIdx)⁻¹ := by group
    rw [hcancel]
    exact hmul (hh groupUrsiniIdx) (hinv (hh' groupUrsiniIdx))
  · intro hIdeal
    let mulFunc : Language.group.Functions 2 := .mul
    let conj : Language.group.SplitTerm :=
      alphaFunSingleThetaSplitTerm groupUrsiniTerms mulFunc groupUrsiniIdx 1
    have hconjIdeal : groupVariety.IsIdealTerm groupUrsiniTerms.zero conj :=
      isIdealTerm_alphaFunSingleThetaSplitTerm groupVariety_satisfiesUrsiniTerms
        mulFunc groupUrsiniIdx 1
    have hclosed := (closedSet_alphaFunSingleThetaSplitTerm_iff groupUrsiniTerms
      mulFunc groupUrsiniIdx 1 H).mp (hIdeal.closed hconjIdeal)
    have hmem := hclosed ![s12, 1] (fun _ ↦ s01) fun _ ↦ Or.inr rfl
    rw [groupUrsiniTerms_evalTheta, groupUrsiniTerms_evalAlpha] at hmem
    have hfun1 : Structure.funMap mulFunc
        (Function.update ![s12, (1 : G)] 1 (s01 * ![s12, (1 : G)] 1)) = s12 * (s01 * 1) := by
      rw [TauCeti.Group.funMap_mul]; simp
    have hfun2 : Structure.funMap mulFunc ![s12, (1 : G)] = s12 * 1 := by
      rw [TauCeti.Group.funMap_mul]; simp
    rw [hfun1, hfun2, mul_one, mul_one] at hmem
    rcases hmem with hEq1 | hEqS
    · have h0 : (s12 * s01 * s12⁻¹) (0 : Fin 3) = (1 : G) (0 : Fin 3) :=
        congrArg (fun g : G ↦ g 0) hEq1
      revert h0; decide
    · have h0 : (s12 * s01 * s12⁻¹) (0 : Fin 3) = s01 (0 : Fin 3) :=
        congrArg (fun g : G ↦ g 0) hEqS
      revert h0; decide

end GroupCounterexampleRemark

/-! ### 2. Coset Lemmas (Identity `(2.2)` and Lemmas 2.2–2.4) -/

section CosetLemmas
variable {L : Language.{u, v}} {ut : L.UrsiniTerms} {M : Type w} [L.Structure M]

/-- Identity `θ(0, …, 0, a) = a` in any structure satisfying `ut : L.UrsiniTerms`. -/
theorem evalTheta_evalZero (hM : ut.HoldsIn M) (a : M) :
    ut.evalTheta (fun _ ↦ ut.evalZero M) a = a :=
  hM.theta_zero a

/-- If `0 ∈ H`, then every equivalence class `[a]` under `~_H` is contained in `θ(H, …, H, a)`. -/
theorem ursiniClass_subset_thetaSet (hM : ut.HoldsIn M) {H : Set M} (hz : ut.evalZero M ∈ H)
    (a : M) : ursiniClass ut H a ⊆ ut.thetaSet H a := by
  intro b hb
  rw [mem_ursiniClass_iff, ursiniEquiv_iff] at hb
  rw [hb, ut.mem_thetaSet_iff]
  exact ⟨fun _ ↦ ut.evalZero M, fun _ ↦ hz, hM.theta_zero b⟩

/-- If `0 ∈ H` and `H` is closed under `θ` and `αᵢ(-, 0)`, then `θ(H, …, H, 0) = H`. -/
theorem thetaSet_evalZero_eq (hM : ut.HoldsIn M) {H : Set M} (hz : ut.evalZero M ∈ H)
    (hθ : ClosedUnderTheta ut H) (hα0 : ClosedUnderAlphaZero ut H) :
    ut.thetaSet H (ut.evalZero M) = H := by
  ext b
  rw [ut.mem_thetaSet_iff]
  refine ⟨fun ⟨h, hh, hb⟩ ↦ hb ▸ (closedUnderTheta_iff ut H).mp hθ h (ut.evalZero M) hh hz,
    fun hb ↦ ⟨fun i ↦ ut.evalAlpha i b (ut.evalZero M),
      fun i ↦ (closedUnderAlphaZero_iff ut H).mp hα0 i hb,
      hM.theta_alpha b (ut.evalZero M)⟩⟩

private theorem subsingleton_of_arity_eq_zero (hM : ut.HoldsIn M) (hn : ut.arity = 0) :
    Subsingleton M :=
  ⟨fun a b ↦ by
    have hfn : (fun i : Fin ut.arity ↦ ut.evalAlpha i a b) =
        (fun i : Fin ut.arity ↦ ut.evalAlpha i b b) := funext fun i ↦ (hn ▸ i : Fin 0).elim0
    exact (hM.theta_alpha a b).symm.trans
      ((congrArg (fun f ↦ ut.evalTheta f b) hfn).trans (hM.theta_alpha b b))⟩

/-- Diagonal coset inclusion `AlphaThetaDiagSub ut H` for a non-empty subset `H` implies
`0 ∈ H`. -/
theorem zero_mem_of_alphaThetaDiagSub (hM : ut.HoldsIn M) {H : Set M} (hne : H.Nonempty)
    (hdiag : AlphaThetaDiagSub ut H) : ut.evalZero M ∈ H := by
  obtain ⟨h₀, hh₀⟩ := hne
  by_cases hn : ut.arity = 0
  · have hsub := subsingleton_of_arity_eq_zero hM hn
    rwa [hsub.elim (ut.evalZero M) h₀]
  · let i₀ : Fin ut.arity := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hmem := (alphaThetaDiagSub_iff_forall ut H).mp hdiag h₀ i₀
      (fun _ ↦ h₀) (fun _ ↦ h₀) (fun _ ↦ hh₀) (fun _ ↦ hh₀)
    rwa [hM.alpha_diag] at hmem

/-- For any non-empty subset `H`, diagonal coset inclusion `AlphaThetaDiagSub ut H` is equivalent
to `[a] = θ(H, …, H, a)` for all `a` together with `a ~_H b → ∀ i, αᵢ(a, b) ∈ H`. -/
theorem alphaThetaDiagSub_iff_ursiniClass_eq_and_alpha_mem (hM : ut.HoldsIn M) {H : Set M}
    (hne : H.Nonempty) :
    AlphaThetaDiagSub ut H ↔
      (∀ a : M, ursiniClass ut H a = ut.thetaSet H a) ∧
        ∀ a b : M, ursiniEquiv ut H a b → ∀ i : Fin ut.arity, ut.evalAlpha i a b ∈ H := by
  refine ⟨fun hdiag ↦ ?_, fun ⟨heq, hα⟩ ↦ ?_⟩
  · have hz : ut.evalZero M ∈ H := zero_mem_of_alphaThetaDiagSub hM hne hdiag
    have hforall := (alphaThetaDiagSub_iff_forall ut H).mp hdiag
    have hcoset_eq : ∀ (a : M) (h : Fin ut.arity → M), (∀ r, h r ∈ H) →
        ut.thetaSet H a = ut.thetaSet H (ut.evalTheta h a) := by
      intro a h hh
      let b := ut.evalTheta h a
      apply Set.Subset.antisymm
      · intro d hd
        rcases (ut.mem_thetaSet_iff).mp hd with ⟨h', hh', rfl⟩
        let c : Fin ut.arity → M := fun j ↦ ut.evalAlpha j (ut.evalTheta h' a) b
        have hc : ∀ j, c j ∈ H := fun j ↦ hforall a j h' h hh' hh
        exact (ut.mem_thetaSet_iff).mpr ⟨c, hc, hM.theta_alpha (ut.evalTheta h' a) b⟩
      · intro c hc
        rcases (ut.mem_thetaSet_iff).mp hc with ⟨h', hh', rfl⟩
        have hab : ∀ j, ut.evalAlpha j a b ∈ H := fun j ↦ by
          have h0 := hforall a j (fun _ ↦ ut.evalZero M) h (fun _ ↦ hz) hh
          rwa [hM.theta_zero a] at h0
        have hca : ∀ i, ut.evalAlpha i (ut.evalTheta h' b) a ∈ H := fun i ↦ by
          have h0 := hforall b i h' (fun j ↦ ut.evalAlpha j a b) hh' hab
          rwa [hM.theta_alpha a b] at h0
        exact (ut.mem_thetaSet_iff).mpr
          ⟨fun i ↦ ut.evalAlpha i (ut.evalTheta h' b) a, hca,
            hM.theta_alpha (ut.evalTheta h' b) a⟩
    have hclass : ∀ a : M, ursiniClass ut H a = ut.thetaSet H a := fun a ↦
      Set.Subset.antisymm (ursiniClass_subset_thetaSet hM hz a) fun b hb ↦ by
        rcases (ut.mem_thetaSet_iff).mp hb with ⟨h, hh, rfl⟩
        exact mem_ursiniClass_iff.mpr (ursiniEquiv_iff _ _ _ _ |>.mpr (hcoset_eq a h hh))
    refine ⟨hclass, fun a b hab i ↦ ?_⟩
    have hb : b ∈ ut.thetaSet H a := hclass a ▸ mem_ursiniClass_iff.mpr hab
    rcases (ut.mem_thetaSet_iff).mp hb with ⟨h, hh, rfl⟩
    have h0 := hforall a i (fun _ ↦ ut.evalZero M) h (fun _ ↦ hz) hh
    rwa [hM.theta_zero a] at h0
  · rw [alphaThetaDiagSub_iff_forall]
    intro a i h h' hh hh'
    have hx : ut.evalTheta h a ∈ ursiniClass ut H a :=
      heq a ▸ (ut.mem_thetaSet_iff).mpr ⟨h, hh, rfl⟩
    have hy : ut.evalTheta h' a ∈ ursiniClass ut H a :=
      heq a ▸ (ut.mem_thetaSet_iff).mpr ⟨h', hh', rfl⟩
    exact hα _ _ (ursiniEquiv_trans (ursiniEquiv_symm (mem_ursiniClass_iff.mp hx))
      (mem_ursiniClass_iff.mp hy)) i

/-- Under the equivalent conditions of `alphaThetaDiagSub_iff_ursiniClass_eq_and_alpha_mem`,
`0 ∈ H` also follows from the class-equality and `αᵢ`-membership condition. -/
theorem zero_mem_of_ursiniClass_eq_and_alpha_mem (hM : ut.HoldsIn M) {H : Set M}
    (hne : H.Nonempty) (heq : ∀ a : M, ursiniClass ut H a = ut.thetaSet H a)
    (hα : ∀ a b : M, ursiniEquiv ut H a b → ∀ i : Fin ut.arity, ut.evalAlpha i a b ∈ H) :
    ut.evalZero M ∈ H :=
  zero_mem_of_alphaThetaDiagSub hM hne
    ((alphaThetaDiagSub_iff_ursiniClass_eq_and_alpha_mem hM hne).mpr ⟨heq, hα⟩)

end CosetLemmas

/-! ### 3. Seven-Way Characterization of `0`-Ideals (Theorem 2.5) -/

section Theorem25
variable {L : Language.{u, v}} {V : L.Variety} {ut : L.UrsiniTerms}
  {M : Type w} [L.Structure M]

private theorem fun_ursiniEquiv_of_single {H : Set M} {k : ℕ} (f : L.Functions k)
    (hsingle : ∀ (j : Fin k) (c : Fin k → M) (b : M),
      ursiniEquiv ut H (c j) b →
        ursiniEquiv ut H (Structure.funMap f c) (Structure.funMap f (Function.update c j b))) :
    ∀ (m : ℕ) (_ : m ≤ k) (a b : Fin k → M), (∀ j : Fin k, ursiniEquiv ut H (a j) (b j)) →
      ursiniEquiv ut H
        (Structure.funMap f (fun r : Fin k ↦ if r.1 < m then b r else a r))
        (Structure.funMap f a)
  | 0, _, a, _, _ => by simp
  | m + 1, hm, a, b, hab => by
      let g : Fin k → M := fun r ↦ if r.1 < m then b r else a r
      let j₀ : Fin k := ⟨m, hm⟩
      have hgj₀ : g j₀ = a j₀ := by simp [g, j₀]
      have hupd : Function.update g j₀ (b j₀) =
          fun r : Fin k ↦ if r.1 < m + 1 then b r else a r := by
        funext r
        by_cases hr : r = j₀
        · subst hr; simp [j₀]
        · have hne : r.1 ≠ m := fun hval ↦ hr (Fin.ext hval)
          have hlt : (r.1 < m + 1) ↔ (r.1 < m) :=
            ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne, Nat.lt_succ_of_lt⟩
          simp [Function.update_of_ne hr, g, hlt]
      have hstep : ursiniEquiv ut H (Structure.funMap f g)
          (Structure.funMap f (Function.update g j₀ (b j₀))) :=
        hsingle j₀ g (b j₀) (hgj₀ ▸ hab j₀)
      rw [← hupd]
      exact ursiniEquiv_trans (ursiniEquiv_symm hstep)
        (fun_ursiniEquiv_of_single f hsingle m (Nat.le_of_succ_le hm) a b hab)

/-- Seven-way characterization of `0`-ideals for a non-empty subset `H` of an algebra `M` in a
variety `V` equipped with Ursini terms `ut`. -/
theorem isZeroIdeal_tfae (hut : SatisfiesUrsiniTerms V ut) (hM : V.Models M)
    {H : Set M} (hne : H.Nonempty) :
    List.TFAE [V.IsZeroIdeal ut.zero H,
      Thm25CondII ut H,
      Thm25CondIII ut H,
      Thm25CondIV ut H,
      Thm25CondV ut H,
      Thm25CondVI ut H,
      Thm25CondVII ut H] := by
  have hU := hut.holdsIn hM
  tfae_have 1 → 2 := fun hH ↦
    (forall_mem_idealTermSetI_closedSet_iff ut H).mp fun _ ht ↦
      hH.closed (isIdealTerm_of_mem_idealTermSetI hut ht)
  tfae_have 1 → 3 := fun hH ↦
    (forall_mem_idealTermSetII_closedSet_iff ut H).mp fun _ ht ↦
      hH.closed (isIdealTerm_of_mem_idealTermSetII hut ht)
  tfae_have 2 → 4 := by
    rw [thm25CondII_iff, thm25CondIV_iff]
    rintro ⟨hθ, hα, hf, hθop⟩
    have hz : ut.evalZero M ∈ H := hα.zero_mem hU hne
    refine ⟨hθ, hα.closedUnderAlphaZero hz, hf, ?_⟩
    rw [alphaThetaDiagSub_iff_forall]
    intro a i h h' hh hh'
    have hθeval := (alphaThetaOpSub_iff_evalTheta ut H).mp hθop
    have hmem := hθeval i h' a (fun r s ↦ ut.evalAlpha s (h r) (h' r))
      (fun _ ↦ ut.evalZero M)
      (fun r s ↦ (closedUnderAlpha_iff ut H).mp hα s (hh r) (hh' r)) (fun _ ↦ hz)
    have hrec : (fun r ↦ ut.evalTheta (fun s ↦ ut.evalAlpha s (h r) (h' r)) (h' r)) = h :=
      funext fun r ↦ hU.theta_alpha (h r) (h' r)
    rwa [hrec, hU.theta_zero a] at hmem
  tfae_have 3 → 4 := by
    rw [thm25CondIII_iff, thm25CondIV_iff]
    rintro ⟨hz, hθ, hα0, hf, _, hαop⟩
    refine ⟨hθ, hα0, hf, ?_⟩
    rw [alphaThetaDiagSub_iff_forall]
    intro a i h h' hh hh'
    have hαeval := (alphaAlphaOpSub_iff_evalAlpha ut H).mp hαop
    let z := ut.evalAlpha i (ut.evalTheta h a) (ut.evalTheta h' a)
    have hz_alpha : ∀ s : Fin ut.arity, ut.evalAlpha s z (ut.evalZero M) ∈ H := fun s ↦ by
      have h0 := hαeval i s a a h h' hh hh'
      rwa [hU.alpha_diag i a] at h0
    have hrec := (closedUnderTheta_iff ut H).mp hθ
      (fun s ↦ ut.evalAlpha s z (ut.evalZero M)) (ut.evalZero M) hz_alpha hz
    rwa [hU.theta_alpha z (ut.evalZero M)] at hrec
  tfae_have 4 → 5 := by
    rw [thm25CondIV_iff, thm25CondV_iff]
    rintro ⟨hθ, hα0, hf, hdiag⟩
    have hz : ut.evalZero M ∈ H := zero_mem_of_alphaThetaDiagSub hU hne hdiag
    refine ⟨hθ, hα0, hdiag, ?_⟩
    rw [alphaFunSingleThetaSub_iff_forall]
    intro k f i j a h hh
    let hm : Fin k → Fin ut.arity → M := fun r s ↦ if r = j then h s else ut.evalZero M
    have hmem := (alphaFunThetaSub_iff_forall ut H).mp hf f i a hm fun r s ↦ by
      dsimp [hm]; split_ifs; exacts [hh s, hz]
    have hupd : (fun r : Fin k ↦ ut.evalTheta (hm r) (a r)) =
        Function.update a j (ut.evalTheta h (a j)) := by
      funext r; by_cases hr : r = j
      · subst hr; simp [hm]
      · simp [hm, hr, hU.theta_zero]
    rwa [hupd] at hmem
  tfae_have 5 → 6 := by
    rw [thm25CondV_iff, thm25CondVI_iff]
    rintro ⟨hθ, hα0, hdiag, hsingle⟩
    exact ⟨zero_mem_of_alphaThetaDiagSub hU hne hdiag, hθ, hα0,
      ((alphaThetaDiagSub_iff_ursiniClass_eq_and_alpha_mem hU hne).mp hdiag).1, hsingle⟩
  tfae_have 6 → 7 := by
    rw [thm25CondVI_iff, thm25CondVII_iff]
    rintro ⟨hz, hθ, hα0, hclass, hsingle⟩
    have hsingle_equiv : ∀ {k : ℕ} (f : L.Functions k) (j : Fin k) (c : Fin k → M) (b : M),
        ursiniEquiv ut H (c j) b →
          ursiniEquiv ut H (Structure.funMap f c) (Structure.funMap f (Function.update c j b)) := by
      intro k f j c b hcb
      have hb : b ∈ ut.thetaSet H (c j) := hclass (c j) ▸ mem_ursiniClass_iff.mpr hcb
      rcases (ut.mem_thetaSet_iff).mp hb with ⟨h, hh, rfl⟩
      let u := Structure.funMap f (Function.update c j (ut.evalTheta h (c j)))
      have hαmem : ∀ i, ut.evalAlpha i u (Structure.funMap f c) ∈ H := fun i ↦
        (alphaFunSingleThetaSub_iff_forall ut H).mp hsingle f i j c h hh
      have hu : u ∈ ut.thetaSet H (Structure.funMap f c) :=
        (ut.mem_thetaSet_iff).mpr ⟨fun i ↦ ut.evalAlpha i u (Structure.funMap f c),
          hαmem, hU.theta_alpha u (Structure.funMap f c)⟩
      exact mem_ursiniClass_iff.mp (hclass (Structure.funMap f c) ▸ hu)
    let θ : L.Congruence M :=
      { r := ursiniEquiv ut H
        iseqv := equivalence_ursiniEquiv ut H
        fun_equiv' := fun {k} f {a b} hab ↦ by
          have h0 := fun_ursiniEquiv_of_single f (hsingle_equiv f) k le_rfl a b hab
          simpa [Fin.is_lt] using ursiniEquiv_symm h0 }
    refine ⟨θ, fun _ _ ↦ Iff.rfl, ?_⟩
    ext x
    rw [Congruence.mem_kerClass_iff]
    change ursiniEquiv ut H x (ut.evalZero M) ↔ x ∈ H
    rw [ursiniEquiv_comm, ← mem_ursiniClass_iff, hclass (ut.evalZero M),
      thetaSet_evalZero_eq hU hz hθ hα0]
  tfae_have 7 → 1 := by
    rw [thm25CondVII_iff]
    rintro ⟨θ, _, rfl⟩
    exact θ.isZeroIdeal_kerClass ut.zero hM
  tfae_finish

/-- In a pointed BIT speciale (i.e. semi-abelian) variety, the closure assumptions in Theorem 2.5
conditions `(ii)`–`(v)` can be replaced by `IsSubalgebra L H`. -/
theorem isZeroIdeal_semiAbelian_tfae (hut : SatisfiesUrsiniTerms V ut)
    (hc : V.IsPointed ut.zero) (hM : V.Models M) (H : Set M) :
    List.TFAE [V.IsZeroIdeal ut.zero H,
      Thm25SemiAbelianCondII ut H,
      Thm25SemiAbelianCondIII ut H,
      Thm25SemiAbelianCondIV ut H,
      Thm25SemiAbelianCondV ut H] := by
  have hSub_of_ideal : V.IsZeroIdeal ut.zero H → IsSubalgebra L H := fun hH ↦
    isSubalgebra_iff_exists_substructure.mpr (hH.exists_substructure_of_isPointed hc)
  have hne_of_sub : IsSubalgebra L H → H.Nonempty := fun hS ↦ ⟨ut.evalZero M, hS.zero_mem ut⟩
  tfae_have 1 → 2 := fun hH ↦ by
    have h2 := ((isZeroIdeal_tfae hut hM hH.nonempty).out 1 2).mp hH
    rcases (thm25CondII_iff ut H).mp h2 with ⟨_, _, hf, hθop⟩
    exact (thm25SemiAbelianCondII_iff ut H).mpr ⟨hSub_of_ideal hH, hf, hθop⟩
  tfae_have 2 → 1 := fun h2 ↦ by
    rcases (thm25SemiAbelianCondII_iff ut H).mp h2 with ⟨hS, hf, hθop⟩
    exact ((isZeroIdeal_tfae hut hM (hne_of_sub hS)).out 2 1).mp
      ((thm25CondII_iff ut H).mpr ⟨hS.closedUnderTheta ut, hS.closedUnderAlpha ut, hf, hθop⟩)
  tfae_have 1 → 3 := fun hH ↦ by
    have h3 := ((isZeroIdeal_tfae hut hM hH.nonempty).out 1 3).mp hH
    rcases (thm25CondIII_iff ut H).mp h3 with ⟨_, _, _, hf, hθop, hαop⟩
    exact (thm25SemiAbelianCondIII_iff ut H).mpr ⟨hSub_of_ideal hH, hf, hθop, hαop⟩
  tfae_have 3 → 1 := fun h3 ↦ by
    rcases (thm25SemiAbelianCondIII_iff ut H).mp h3 with ⟨hS, hf, hθop, hαop⟩
    exact ((isZeroIdeal_tfae hut hM (hne_of_sub hS)).out 3 1).mp
      ((thm25CondIII_iff ut H).mpr
        ⟨hS.zero_mem ut, hS.closedUnderTheta ut, hS.closedUnderAlphaZero ut, hf, hθop, hαop⟩)
  tfae_have 1 → 4 := fun hH ↦ by
    have h4 := ((isZeroIdeal_tfae hut hM hH.nonempty).out 1 4).mp hH
    rcases (thm25CondIV_iff ut H).mp h4 with ⟨_, _, hf, hdiag⟩
    exact (thm25SemiAbelianCondIV_iff ut H).mpr ⟨hSub_of_ideal hH, hf, hdiag⟩
  tfae_have 4 → 1 := fun h4 ↦ by
    rcases (thm25SemiAbelianCondIV_iff ut H).mp h4 with ⟨hS, hf, hdiag⟩
    exact ((isZeroIdeal_tfae hut hM (hne_of_sub hS)).out 4 1).mp
      ((thm25CondIV_iff ut H).mpr ⟨hS.closedUnderTheta ut, hS.closedUnderAlphaZero ut, hf, hdiag⟩)
  tfae_have 1 → 5 := fun hH ↦ by
    have h5 := ((isZeroIdeal_tfae hut hM hH.nonempty).out 1 5).mp hH
    rcases (thm25CondV_iff ut H).mp h5 with ⟨_, _, hdiag, hsingle⟩
    exact (thm25SemiAbelianCondV_iff ut H).mpr ⟨hSub_of_ideal hH, hdiag, hsingle⟩
  tfae_have 5 → 1 := fun h5 ↦ by
    rcases (thm25SemiAbelianCondV_iff ut H).mp h5 with ⟨hS, hdiag, hsingle⟩
    exact ((isZeroIdeal_tfae hut hM (hne_of_sub hS)).out 5 1).mp
      ((thm25CondV_iff ut H).mpr ⟨hS.closedUnderTheta ut, hS.closedUnderAlphaZero ut,
        hdiag, hsingle⟩)
  tfae_finish

end Theorem25

/-! ### 4. Right-Cancellable Algebras: Repaired Criterion and Counterexample -/

section RightCancellable
variable {L : Language.{u, v}} {ut : L.UrsiniTerms} {M : Type w} [L.Structure M]

/-- In a right-cancellable `L`-structure `M` satisfying `ut`, any non-empty subset `H` closed under
`θ` and `αᵢ` satisfies diagonal coset inclusion `AlphaThetaDiagSub ut H`. -/
theorem alphaThetaDiagSub_of_isRightCancellable (hM : ut.HoldsIn M)
    (hrc : IsRightCancellable ut M) {H : Set M} (hne : H.Nonempty)
    (hθ : ClosedUnderTheta ut H) (hα : ClosedUnderAlpha ut H) :
    AlphaThetaDiagSub ut H := by
  have hz : ut.evalZero M ∈ H := hα.zero_mem hM hne
  rw [alphaThetaDiagSub_iff_forall]
  intro a i h h' hh hh'
  rw [(isRightCancellable_iff ut M).mp hrc h h' a (ut.evalZero M) i]
  exact (closedUnderAlpha_iff ut H).mp hα i
    ((closedUnderTheta_iff ut H).mp hθ h (ut.evalZero M) hh hz)
    ((closedUnderTheta_iff ut H).mp hθ h' (ut.evalZero M) hh' hz)

/-- In a right-cancellable `L`-structure `M` satisfying `ut`, every subalgebra `H` satisfies
`AlphaThetaDiagSub ut H`. -/
theorem IsSubalgebra.alphaThetaDiagSub_of_isRightCancellable (hM : ut.HoldsIn M)
    (hrc : IsRightCancellable ut M) {H : Set M} (hS : IsSubalgebra L H) :
    AlphaThetaDiagSub ut H :=
  Papers.arxiv_2103_01561.alphaThetaDiagSub_of_isRightCancellable hM hrc
    ⟨ut.evalZero M, hS.zero_mem ut⟩ (hS.closedUnderTheta ut) (hS.closedUnderAlpha ut)

/-- Counterexample to the unrestricted right-cancellability prose claim (Section 2, lines 329–334):
`Multiplicative ℤ` in `groupVariety` is right-cancellable, and `H = {x | 0 ≤ toAdd x}` is
non-empty, contains `0`, and is closed under `θ` and `αᵢ(-, 0)`, yet fails `AlphaThetaDiagSub`. -/
theorem exists_rightCancellable_not_alphaThetaDiagSub :
    ∃ (G : Type) (str : Language.group.Structure G) (H : Set G),
      @Variety.Models Language.group groupVariety G str ∧
      @IsRightCancellable Language.group groupUrsiniTerms G str ∧
      H.Nonempty ∧
      @UrsiniTerms.evalZero Language.group groupUrsiniTerms G str ∈ H ∧
      @ClosedUnderTheta Language.group G str groupUrsiniTerms H ∧
      @ClosedUnderAlphaZero Language.group G str groupUrsiniTerms H ∧
      ¬ @AlphaThetaDiagSub Language.group G str groupUrsiniTerms H := by
  let G := Multiplicative ℤ
  let str : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  let _ : Language.group.Structure G := str
  let H : Set G := {x : G | 0 ≤ Multiplicative.toAdd x}
  refine ⟨G, str, H, models_groupVariety_of_group G, ?_, ⟨1, by simp [H]⟩,
    by simp [H], ?_, ?_, ?_⟩
  · rw [isRightCancellable_iff]
    intro a a' b b' i
    rw [groupUrsiniTerms_evalTheta, groupUrsiniTerms_evalTheta,
      groupUrsiniTerms_evalTheta, groupUrsiniTerms_evalTheta,
      groupUrsiniTerms_evalAlpha, groupUrsiniTerms_evalAlpha]
    group
  · rw [closedUnderTheta_iff]
    intro h y hh hy
    rw [groupUrsiniTerms_evalTheta]
    change 0 ≤ Multiplicative.toAdd (h groupUrsiniIdx * y)
    rw [toAdd_mul]
    exact add_nonneg (hh groupUrsiniIdx) hy
  · rw [closedUnderAlphaZero_iff]
    intro i x hx
    rw [groupUrsiniTerms_evalZero, groupUrsiniTerms_evalAlpha, inv_one, mul_one]
    exact hx
  · intro hdiag
    have hmem := (alphaThetaDiagSub_iff_forall groupUrsiniTerms H).mp hdiag
      (1 : G) groupUrsiniIdx (fun _ ↦ Multiplicative.ofAdd 0) (fun _ ↦ Multiplicative.ofAdd 1)
      (fun _ ↦ by simp [H]) (fun _ ↦ by simp [H])
    rw [groupUrsiniTerms_evalTheta, groupUrsiniTerms_evalTheta, groupUrsiniTerms_evalAlpha] at hmem
    change (0 : ℤ) ≤ (0 + 0) - (1 + 0) at hmem
    omega

end RightCancellable

end Papers.arxiv_2103_01561

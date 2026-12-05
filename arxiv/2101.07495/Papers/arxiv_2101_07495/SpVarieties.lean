module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grosshans, Pierre Mckenzie, Luc
   Segoufin, "Tameness and the power of programs over monoids in DA", arXiv:2101.07495,
   https://arxiv.org/abs/2101.07495, DOI: https://doi.org/10.46298/lmcs-18(3:14)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07495.Defs

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod

/-!
# `p`-Varieties, `sp`-Varieties, and Proposition 3.3 (`arXiv:2101.07495`, Section 3.1)

Under standard Lean axioms, this module formalizes the word-problem and `sp`-variety foundations
of Section 3.1:

* `monoidWordProblems_subset_progVariety`: `M ∈ V → W(M) ⊆ P(V)` (Section 3.1, p. 6).
* `IsSpVariety.isPVariety`: every `sp`-variety of monoids is a `p`-variety of monoids (p. 6).
* **Proposition 3.3 (`\label{prop-spv-quasi}`)**:
  * Boundary counterexample at `V = I` (`MonoidVariety.trivial`): `isSpVariety_trivial` proves
    `IsSpVariety MonoidVariety.trivial`, while `not_prog_inter_reg_subset_quasi_trivial` proves
    `{[]} ∈ P(I) ∩ Reg \ L(QI)` over `Bool`.
  * Sharp repair `prog_inter_reg_subset_quasi_of_isSpVariety`: for every non-trivial `sp`-variety
    `V ≠ MonoidVariety.trivial`, `P(V) ∩ Reg ⊆ L(QV)`.
* `not_isLocal_trivial`, `ne_trivial_of_isLocal`: the trivial variety `I` is not local, so every
  local variety of finite monoids satisfies `V ≠ MonoidVariety.trivial`.
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib Cslib Cslib.BranchingPrograms

/-! ### 1. Basic Word-Problem Inclusion and `sp`-Variety Implies `p`-Variety -/

private lemma freeMonoid_lift_id_ofList {M : Type*} [Monoid M] :
    ∀ w : List M, FreeMonoid.lift (id : M → M) (FreeMonoid.ofList w) = w.prod
  | [] => by simp
  | a :: w => by
    have hhead : FreeMonoid.ofList [a] = FreeMonoid.of a := rfl
    rw [← List.singleton_append, FreeMonoid.ofList_append, map_mul, hhead, FreeMonoid.lift_eval_of,
      freeMonoid_lift_id_ofList w, List.singleton_append, List.prod_cons, id]

/-- If `M` is a finite monoid in `V`, then `W(M) ⊆ P(V)` (Section 3.1, p. 6). -/
theorem monoidWordProblems_subset_progVariety {V : MonoidVariety} {M : Type} [Monoid M] [Finite M]
    (hM : V.Contains M) : monoidWordProblems M ⊆ ProgVariety M V := by
  rintro L ⟨F, rfl⟩
  let L₀ : _root_.Language M := (FreeMonoid.lift (id : M → M) ∘ FreeMonoid.ofList) ⁻¹' F
  change L₀ ∈ ProgVariety M V
  refine ⟨M, inferInstance, inferInstance, hM, id,
    polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n ↦ by simp⟩, fun n ↦ ?_⟩
  let P : MonoidProgram (Fin n) M M :=
    FreeMonoid.ofList (List.ofFn fun i : Fin n ↦ (⟨i, id⟩ : Instruction (Fin n) M M))
  refine ⟨P, F, fun x ↦ ?_, by simp [P]⟩
  have heval : P.eval x = (List.ofFn x).prod := by
    rw [MonoidProgram.eval_eq_prod]
    simp [P, Function.comp_def]
  rw [Language.slice_eq_true_iff]
  change FreeMonoid.lift (id : M → M) (FreeMonoid.ofList (List.ofFn x)) ∈ F ↔ P.eval x ∈ F
  rw [freeMonoid_lift_id_ofList, heval]

/-- Every `sp`-variety of finite monoids is a `p`-variety of finite monoids (Section 3.1, p. 6). -/
theorem IsSpVariety.isPVariety {V : MonoidVariety} (hsp : IsSpVariety V) : IsPVariety V := by
  intro M _ _ hWM
  have _ : Nonempty M := ⟨1⟩
  let e : M ≃* SemigroupWithOne M := SemigroupWithOne.mulEquivSelf M
  have hhom : e.toMonoidHom.comp (FreeMonoid.lift id) = SemigroupWithOne.evalMorph M :=
    FreeMonoid.hom_eq fun m ↦ by
      change e (FreeMonoid.lift id (FreeMonoid.of m)) =
        SemigroupWithOne.evalMorph M (FreeMonoid.of m)
      rw [FreeMonoid.lift_eval_of, SemigroupWithOne.evalMorph_of, id]
      rfl
  have hWS : semigroupWordProblems M ⊆ ProgVariety M V := by
    rintro L ⟨F, rfl⟩
    refine hWM ⟨e ⁻¹' F, ?_⟩
    ext w
    change FreeMonoid.lift id (FreeMonoid.ofList w) ∈ e ⁻¹' F ↔
      SemigroupWithOne.evalMorph M (FreeMonoid.ofList w) ∈ F
    rw [← hhom]
    rfl
  exact V.contains_of_divides (hsp M hWS) (MonoidDivides.of_mulEquiv e)

/-! ### 2. Proposition 3.3: Trivial-Variety Counterexample and Sharp Repair -/

/-- Any language in `P(I)` (`MonoidVariety.trivial`) has constant slices at every length `n`. -/
theorem progVariety_trivial_slice_const {α : Type*} {L : _root_.Language α}
    (hL : L ∈ ProgVariety α MonoidVariety.trivial) (n : ℕ) (x y : Fin n → α) :
    L.slice n x = L.slice n y := by
  rcases hL with ⟨M, _, _, hVM, _, _, hP⟩
  have _ : Subsingleton M := (MonoidVariety.contains_trivial_iff M).mp hVM
  obtain ⟨P, S, hPS, _⟩ := hP n
  apply Bool.eq_iff_iff.mpr
  rw [hPS x, hPS y, Subsingleton.elim (P.eval x) (P.eval y)]

/-- **Proposition 3.3 boundary witness (part 1)**: the trivial variety `MonoidVariety.trivial` (`I`)
satisfies Definition 3.2 (`IsSpVariety`). -/
theorem isSpVariety_trivial : IsSpVariety MonoidVariety.trivial := by
  intro S _ hne _ hWS
  have hsubS : Subsingleton S := ⟨fun a b ↦ by
    let La : _root_.Language S :=
      (SemigroupWithOne.evalMorph S ∘ FreeMonoid.ofList) ⁻¹' {SemigroupWithOne.coeHom S a}
    have hLa : La ∈ ProgVariety S MonoidVariety.trivial := hWS ⟨{SemigroupWithOne.coeHom S a}, rfl⟩
    have hslice := progVariety_trivial_slice_const hLa 1 (fun _ ↦ a) (fun _ ↦ b)
    have ha_mem : La.slice 1 (fun _ ↦ a) = true := by
      rw [Language.slice_eq_true_iff]
      change SemigroupWithOne.evalMorph S (FreeMonoid.ofList [a]) = SemigroupWithOne.coeHom S a
      exact SemigroupWithOne.evalMorph_of a
    have hb_mem : La.slice 1 (fun _ ↦ b) = true := hslice ▸ ha_mem
    rw [Language.slice_eq_true_iff] at hb_mem
    have hb_eq : SemigroupWithOne.evalMorph S (FreeMonoid.ofList [b]) =
        SemigroupWithOne.coeHom S a := hb_mem
    rw [show FreeMonoid.ofList [b] = FreeMonoid.of b from rfl,
      SemigroupWithOne.evalMorph_of] at hb_eq
    exact (SemigroupWithOne.coeHom_injective hb_eq).symm⟩
  obtain ⟨e⟩ := hne
  have hId : HasIdentity S := ⟨e, fun x ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  rw [MonoidVariety.contains_trivial_iff]
  refine ⟨fun x y ↦ ?_⟩
  rcases Option.ne_none_iff_exists'.mp (x.valid hId) with ⟨sx, hsx⟩
  rcases Option.ne_none_iff_exists'.mp (y.valid hId) with ⟨sy, hsy⟩
  ext
  rw [hsx, hsy, Subsingleton.elim sx sy]

/-- **Proposition 3.3 boundary counterexample (part 2)**: over `Bool`, `P(I) ∩ Reg` is **not**
contained in `L(QI)` (witnessed by `{[]} = (1 : Language Bool)`). -/
theorem not_prog_inter_reg_subset_quasi_trivial :
    ¬ (ProgVariety Bool MonoidVariety.trivial ∩ {L | L.IsRegular} ⊆
      QuasiLang Bool MonoidVariety.trivial) := by
  intro hsub
  let L : _root_.Language Bool := 1
  have hreg : L.IsRegular := Cslib.Language.IsRegular.one
  have hprog : L ∈ ProgVariety Bool MonoidVariety.trivial := by
    refine ⟨Unit, inferInstance, inferInstance,
      MonoidVariety.trivial.contains_of_subsingleton Unit, fun _ ↦ 0,
      polynomiallyBounded_iff_le.mpr ⟨0, 0, fun _ ↦ Nat.zero_le _⟩, fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, Set.univ, fun x ↦ ?_, Nat.zero_le _⟩
      simp [L, Language.slice_eq_true_iff]
    · refine ⟨1, ∅, fun x ↦ ?_, Nat.zero_le _⟩
      rw [Language.slice_eq_true_iff]
      simp only [L, _root_.Language.mem_one, MonoidProgram.eval_one, Set.mem_empty_iff_false,
        iff_false]
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_ofFn, List.length_nil] at hlen
      omega
  obtain ⟨_, hQuasi⟩ := hsub ⟨hprog, hreg⟩
  let _ : Finite L.SyntacticMonoid :=
    (_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  have hsubStab : Subsingleton (syntacticStamp L).stableSubmonoid :=
    (MonoidVariety.contains_trivial_iff _).mp hQuasi
  let s := (syntacticStamp L).stabilityIndex
  have hs : 0 < s := (syntacticStamp L).stabilityIndex_pos
  let w : List Bool := List.replicate s true
  have hw_mem : (syntacticStamp L).evalList w ∈ (syntacticStamp L).stableSubmonoid := by
    rw [Stamp.mem_stableSubmonoid_iff]
    exact Or.inl ⟨w, List.length_replicate, rfl⟩
  have hEqSub : (⟨(syntacticStamp L).evalList w, hw_mem⟩ :
      (syntacticStamp L).stableSubmonoid) = 1 :=
    Subsingleton.elim _ _
  have hEqSyn : L.homSyntacticMonoid (FreeMonoid.ofList w) =
      L.homSyntacticMonoid (FreeMonoid.ofList []) :=
    (congrArg Subtype.val hEqSub).trans (map_one L.homSyntacticMonoid).symm
  have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp hEqSyn) [] []
  simp only [List.nil_append, List.append_nil] at hmy
  have hw_in : w ∈ L := hmy.mpr (by simp [L])
  have hw_nil : w = [] := by simpa [L] using hw_in
  have hlen := congrArg List.length hw_nil
  simp only [w, List.length_replicate, List.length_nil] at hlen
  omega

/-- Every variety `V ≠ MonoidVariety.trivial` contains a finite monoid with an element `z ≠ 1`. -/
theorem exists_ne_one_of_ne_trivial {V : MonoidVariety} (hV : V ≠ MonoidVariety.trivial) :
    ∃ (M₀ : Type) (_ : Monoid M₀) (_ : Finite M₀), V.Contains M₀ ∧ ∃ z : M₀, z ≠ 1 := by
  by_contra hall
  have hall' : ∀ (M₀ : Type) [Monoid M₀] [Finite M₀], V.Contains M₀ → ∀ z : M₀, z = 1 := by
    intro M₀ instM instF hM z
    by_contra hz
    exact hall ⟨M₀, instM, instF, hM, z, hz⟩
  apply hV
  apply le_antisymm
  · refine MonoidVariety.le_of_contains fun M _ _ hM ↦ ?_
    rw [MonoidVariety.contains_trivial_iff]
    exact ⟨fun a b ↦ (hall' M hM a).trans (hall' M hM b).symm⟩
  · refine MonoidVariety.le_of_contains fun M _ _ hM ↦ ?_
    have _ : Subsingleton M := (MonoidVariety.contains_trivial_iff M).mp hM
    exact V.contains_of_subsingleton M

/-- Modifying a language in `ProgMonoid β M` only at the empty word `[]` preserves membership in
`ProgMonoid β M`. -/
theorem progMonoid_modify_nil {β M : Type*} [Monoid M] {K K' : _root_.Language β}
    (hK : K ∈ ProgMonoid β M) (hEq : ∀ w : List β, w ≠ [] → (w ∈ K' ↔ w ∈ K)) :
    K' ∈ ProgMonoid β M := by
  rcases hK with ⟨s, hs, hP⟩
  refine ⟨s, hs, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, {_m | K'.slice 0 isEmptyElim = true}, MonoidProgram.decides_one _, Nat.zero_le _⟩
  · obtain ⟨P, S, hPS, hlen⟩ := hP n
    refine ⟨P, S, fun x ↦ ?_, hlen⟩
    have hne : List.ofFn x ≠ [] := by
      intro hnil
      have hlen_x := congrArg List.length hnil
      simp only [List.length_ofFn, List.length_nil] at hlen_x
      omega
    rw [Language.slice_eq_true_iff, hEq (List.ofFn x) hne, ← Language.slice_eq_true_iff, hPS x]

/-- Finite indexed intersection closure of `ProgVariety α V`. -/
theorem progVariety_iInf {V : MonoidVariety} {α ι : Type*} [Finite ι]
    {K : ι → _root_.Language α} (hK : ∀ i, K i ∈ ProgVariety α V) :
    (⨅ i, K i) ∈ ProgVariety α V := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcl := lemma_simple_closure_P V
  have htop : (⊤ : _root_.Language α) ∈ ProgVariety α V := by
    have hEq : (0 : _root_.Language α)ᶜ = ⊤ :=
      Set.ext fun x ↦ iff_of_true (_root_.Language.notMem_zero x) trivial
    exact hEq ▸ hcl.2.1 α (hcl.1 α)
  rw [← Finset.inf_univ_eq_iInf]
  refine Finset.univ.induction_on htop fun i _ _ ih ↦ ?_
  rw [Finset.inf_insert]
  exact hcl.2.2.2.1 α (hK i) ih

/-- Finite indexed union closure of `ProgVariety α V`. -/
theorem progVariety_iSup {V : MonoidVariety} {α ι : Type*} [Finite ι]
    {K : ι → _root_.Language α} (hK : ∀ i, K i ∈ ProgVariety α V) :
    (⨆ i, K i) ∈ ProgVariety α V := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcl := lemma_simple_closure_P V
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.univ.induction_on (hcl.1 α) fun i _ _ ih ↦ ?_
  rw [Finset.sup_insert]
  exact hcl.2.2.1 α (hK i) ih

/-- By Pin's lemma and Lemma 2.1, for any regular `L ∈ ProgVariety α V`, every syntactic singleton
fiber `(L.homSyntacticMonoid ∘ ofList) ⁻¹' {q}` belongs to `ProgVariety α V`. -/
theorem progVariety_preimage_homSyntacticMonoid_singleton {V : MonoidVariety} {α : Type}
    {L : _root_.Language α} (hprog : L ∈ ProgVariety α V) (hreg : L.IsRegular)
    (q : L.SyntacticMonoid) :
    ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' {q} : _root_.Language α) ∈
      ProgVariety α V := by
  classical
  have _ : Finite L.SyntacticMonoid :=
    (_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  have hsurj : Function.Surjective (L.homSyntacticMonoid ∘ FreeMonoid.ofList) := fun m ↦ by
    obtain ⟨w, rfl⟩ := Con.mk'_surjective m
    exact ⟨w.toList, by simp [FreeMonoid.ofList_toList]⟩
  obtain ⟨w₀, hw₀⟩ := hsurj q
  rw [← hw₀]
  change ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹'
    {L.homSyntacticMonoid (FreeMonoid.ofList w₀)} : _root_.Language α) ∈ ProgVariety α V
  let rep : L.SyntacticMonoid → List α := fun m ↦ Classical.choose (hsurj m)
  have hrep : ∀ m, L.homSyntacticMonoid (FreeMonoid.ofList (rep m)) = m := fun m ↦
    Classical.choose_spec (hsurj m)
  rw [PaperLib.Language.preimage_homSyntacticMonoid_singleton_eq L w₀ rep hrep]
  have hcl := lemma_simple_closure_P V
  refine progVariety_iInf fun p ↦ ?_
  split_ifs
  · exact hcl.2.2.2.2.1 α (rep p.1) (rep p.2) hprog
  · exact hcl.2.1 α (hcl.2.2.2.2.1 α (rep p.1) (rep p.2) hprog)

/-- 2-element left-zero semigroup `L₂` (`a * b = a`). -/
@[ext]
structure LeftZeroBool where
  /-- Underlying Boolean bit. -/
  val : Bool
  deriving DecidableEq

namespace LeftZeroBool

instance instSemigroup : Semigroup LeftZeroBool where
  mul a _ := a
  mul_assoc _ _ _ := rfl

instance instFinite : Finite LeftZeroBool :=
  Finite.of_injective LeftZeroBool.val fun _ _ h ↦ LeftZeroBool.ext h

instance instNonempty : Nonempty LeftZeroBool := ⟨⟨true⟩⟩

end LeftZeroBool

/-- 2-element idempotent reset monoid `U₁` (`(Bool, &&, true)`). -/
@[ext]
structure BoolAnd where
  /-- Underlying Boolean bit (`true = 1`, `false = 0`). -/
  val : Bool
  deriving DecidableEq

namespace BoolAnd

instance instMonoid : Monoid BoolAnd where
  mul a b := ⟨a.val && b.val⟩
  one := ⟨true⟩
  mul_assoc a b c := BoolAnd.ext (Bool.and_assoc a.val b.val c.val)
  one_mul a := BoolAnd.ext (Bool.true_and a.val)
  mul_one a := BoolAnd.ext (Bool.and_true a.val)

instance instFinite : Finite BoolAnd :=
  Finite.of_injective BoolAnd.val fun _ _ h ↦ BoolAnd.ext h

end BoolAnd

/-- Every non-trivial `sp`-variety `V ≠ MonoidVariety.trivial` contains `L₂¹`
(`SemigroupWithOne LeftZeroBool`) and `U₁` (`BoolAnd`). -/
theorem contains_leftZeroBool_and_boolAnd_of_isSpVariety {V : MonoidVariety}
    (hsp : IsSpVariety V) (hV : V ≠ MonoidVariety.trivial) :
    V.Contains (SemigroupWithOne LeftZeroBool) ∧ V.Contains BoolAnd := by
  obtain ⟨M₀, _, _, hVM₀, z, hz⟩ := exists_ne_one_of_ne_trivial hV
  have hNoId : ¬HasIdentity LeftZeroBool := by
    rintro ⟨e, he⟩
    have hbad := (he ⟨!e.val⟩).1
    have hval : e.val = !e.val := congrArg LeftZeroBool.val hbad
    cases h : e.val <;> rw [h] at hval <;> exact Bool.noConfusion hval
  have hevalLZ : ∀ (b : LeftZeroBool) (u : List LeftZeroBool),
      SemigroupWithOne.evalMorph LeftZeroBool (FreeMonoid.ofList (b :: u)) =
        SemigroupWithOne.coeHom LeftZeroBool b := by
    intro b u
    induction u generalizing b with
    | nil => exact SemigroupWithOne.evalMorph_of b
    | cons c u ih =>
      have h1 : FreeMonoid.ofList (b :: c :: u) =
          FreeMonoid.of b * FreeMonoid.ofList (c :: u) := rfl
      rw [h1, map_mul, SemigroupWithOne.evalMorph_of, ih c,
        ← map_mul (SemigroupWithOne.coeHom LeftZeroBool)]
      rfl
  have hWS : semigroupWordProblems LeftZeroBool ⊆ ProgVariety LeftZeroBool V := by
    rintro L ⟨F, rfl⟩
    let L₀ : _root_.Language LeftZeroBool :=
      (SemigroupWithOne.evalMorph LeftZeroBool ∘ FreeMonoid.ofList) ⁻¹' F
    change L₀ ∈ ProgVariety LeftZeroBool V
    classical
    refine ⟨M₀, inferInstance, inferInstance, hVM₀, fun _ ↦ 1,
      polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ ↦ by simp⟩, fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, {_m | L₀.slice 0 isEmptyElim = true}, MonoidProgram.decides_one _,
        Nat.zero_le _⟩
    · let i₀ : Fin n := ⟨0, hn⟩
      let P : MonoidProgram (Fin n) LeftZeroBool M₀ :=
        FreeMonoid.of ⟨i₀, fun b ↦ if b.val then z else 1⟩
      let S : Set M₀ :=
        {m | (m = z ∧ SemigroupWithOne.coeHom LeftZeroBool ⟨true⟩ ∈ F) ∨
          (m = 1 ∧ SemigroupWithOne.coeHom LeftZeroBool ⟨false⟩ ∈ F)}
      refine ⟨P, S, fun x ↦ ?_, by simp [P]⟩
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      rw [Language.slice_eq_true_iff, List.ofFn_succ]
      change SemigroupWithOne.evalMorph LeftZeroBool
        (FreeMonoid.ofList (x 0 :: List.ofFn (fun i ↦ x i.succ))) ∈ F ↔ P.eval x ∈ S
      rw [hevalLZ]
      have hPeval : P.eval x = if (x 0).val then z else 1 := by simp [P, i₀]
      rw [hPeval]
      rcases x 0 with ⟨b₀⟩
      cases b₀
      · simp [S, hz.symm]
      · simp [S, hz]
  have hS1 : V.Contains (SemigroupWithOne LeftZeroBool) := hsp LeftZeroBool hWS
  refine ⟨hS1, ?_⟩
  let eWO : SemigroupWithOne LeftZeroBool ≃* WithOne LeftZeroBool :=
    SemigroupWithOne.mulEquivWithOne hNoId
  have hWO : V.Contains (WithOne LeftZeroBool) :=
    V.contains_of_divides hS1 (MonoidDivides.of_mulEquiv eWO.symm)
  let emb : BoolAnd →* WithOne LeftZeroBool :=
    { toFun := fun b ↦ if b.val then 1 else WithOne.coe ⟨false⟩
      map_one' := rfl
      map_mul' := fun ⟨a⟩ ⟨b⟩ ↦ by
        cases a <;> cases b
        · change WithOne.coe (⟨false⟩ : LeftZeroBool) =
            WithOne.coe ⟨false⟩ * WithOne.coe ⟨false⟩
          rw [← WithOne.coe_mul]
          rfl
        · change WithOne.coe (⟨false⟩ : LeftZeroBool) = WithOne.coe ⟨false⟩ * 1
          rw [mul_one]
        · change WithOne.coe (⟨false⟩ : LeftZeroBool) = 1 * WithOne.coe ⟨false⟩
          rw [one_mul]
        · change (1 : WithOne LeftZeroBool) = 1 * 1
          rw [mul_one] }
  have hemb_inj : Function.Injective emb := by
    rintro ⟨a⟩ ⟨b⟩ hab
    cases a <;> cases b
    · rfl
    · exact absurd hab (by change WithOne.coe (⟨false⟩ : LeftZeroBool) ≠ 1; simp)
    · exact absurd hab (by change (1 : WithOne LeftZeroBool) ≠ WithOne.coe ⟨false⟩; simp)
    · rfl
  exact V.contains_of_divides hWO (MonoidDivides.of_injective emb hemb_inj)

/-- **Proposition 3.3 (`\label{prop-spv-quasi}`, sharp repair)**: for every non-trivial `sp`-variety
of finite monoids `V` (`V ≠ MonoidVariety.trivial`) and every finite alphabet `α`,
`P(V) ∩ Reg ⊆ L(QV)`. -/
theorem prog_inter_reg_subset_quasi_of_isSpVariety {V : MonoidVariety} (hsp : IsSpVariety V)
    (hV : V ≠ MonoidVariety.trivial) (α : Type) :
    ProgVariety α V ∩ {L | L.IsRegular} ⊆ QuasiLang α V := by
  rintro L ⟨hprog, hreg⟩
  refine ⟨hreg, ?_⟩
  let _ : Finite L.SyntacticMonoid :=
    (_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  by_cases hα : Nonempty α
  · have _ : Nonempty α := hα
    let η := syntacticStamp L
    let s := η.stabilityIndex
    let S := η.stableSubsemigroup
    have _ : Nonempty S := inferInstance
    have _ : Finite S := Subtype.finite
    classical
    have hrepS : ∀ x : S, ∃ u : List α, u.length = s ∧ η.evalList u = x.1 := fun x ↦ by
      have hx : x.1 ∈ η.imageLength s := (Stamp.mem_stableSubsemigroup_iff η x.1).mp x.2
      rcases hx with ⟨u, hu, hEq⟩
      exact ⟨u, hu, hEq⟩
    let uOf : S → List α := fun x ↦ Classical.choose (hrepS x)
    have huOf_len : ∀ x : S, (uOf x).length = s := fun x ↦ (Classical.choose_spec (hrepS x)).1
    have huOf_val : ∀ x : S, η.evalList (uOf x) = x.1 := fun x ↦
      (Classical.choose_spec (hrepS x)).2
    let f : _root_.Language.Hom S α := _root_.Language.Hom.lift uOf
    have hf_lm : IsLmMorphism f := ⟨s, fun x ↦ by
      change (uOf x ++ []).length = s
      rw [List.append_nil]
      exact huOf_len x⟩
    have hf_memS : ∀ {w : List S}, w ≠ [] → η.evalList (f w) ∈ S := by
      intro w hw
      induction w with
      | nil => exact absurd rfl hw
      | cons x rest ih =>
        rcases rest with _ | ⟨y, rest'⟩
        · change η.evalList (uOf x ++ []) ∈ S
          rw [List.append_nil, huOf_val x]
          exact x.2
        · rw [← List.singleton_append, _root_.Language.Hom.map_append, Stamp.evalList_append]
          have hx1 : f [x] = uOf x := List.append_nil (uOf x)
          rw [hx1, huOf_val x]
          exact S.mul_mem x.2 (ih (List.cons_ne_nil y rest'))
    have hf_eval : ∀ {w : List S} (hw : w ≠ []),
        SemigroupWithOne.evalMorph S (FreeMonoid.ofList w) =
          SemigroupWithOne.coeHom S ⟨η.evalList (f w), hf_memS hw⟩ := by
      intro w hw
      induction w with
      | nil => exact absurd rfl hw
      | cons x rest ih =>
        rcases rest with _ | ⟨y, rest'⟩
        · have h1 : FreeMonoid.ofList [x] = FreeMonoid.of x := rfl
          rw [h1, SemigroupWithOne.evalMorph_of]
          congr 1
          ext
          change x.1 = η.evalList (uOf x ++ [])
          rw [List.append_nil, huOf_val x]
        · have hne : y :: rest' ≠ [] := List.cons_ne_nil y rest'
          have h1 : FreeMonoid.ofList (x :: y :: rest') =
              FreeMonoid.of x * FreeMonoid.ofList (y :: rest') := rfl
          rw [h1, map_mul, SemigroupWithOne.evalMorph_of, ih hne,
            ← map_mul (SemigroupWithOne.coeHom S)]
          congr 1
          ext
          change x.1 * η.evalList (f (y :: rest')) = η.evalList (f ([x] ++ (y :: rest')))
          rw [_root_.Language.Hom.map_append, Stamp.evalList_append]
          have hx1 : f [x] = uOf x := List.append_nil (uOf x)
          rw [hx1, huOf_val x]
    have hWS : semigroupWordProblems S ⊆ ProgVariety S V := by
      rintro K ⟨F, rfl⟩
      let Fpos : Set S := {x : S | SemigroupWithOne.coeHom S x ∈ F}
      have _ : Finite Fpos := Set.toFinite Fpos
      let Kfam : Fpos → _root_.Language α := fun x ↦
        ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' {x.1.1} : _root_.Language α)
      have hKunion : (⨆ x : Fpos, Kfam x) ∈ ProgVariety α V :=
        progVariety_iSup fun x ↦
          progVariety_preimage_homSyntacticMonoid_singleton hprog hreg x.1.1
      have hcl := lemma_simple_closure_P V
      have hpre : (⨆ x : Fpos, Kfam x).preimage f ∈ ProgVariety S V :=
        hcl.2.2.2.2.2 S α hf_lm hKunion
      rcases hpre with ⟨M, _, _, hVM, hpreM⟩
      refine ⟨M, inferInstance, inferInstance, hVM, progMonoid_modify_nil hpreM fun w hw ↦ ?_⟩
      change SemigroupWithOne.evalMorph S (FreeMonoid.ofList w) ∈ F ↔
        f w ∈ (⨆ x : Fpos, Kfam x)
      have hiSup : (f w ∈ (⨆ x : Fpos, Kfam x)) ↔
          ∃ x : Fpos, η.evalList (f w) = x.1.1 := Set.mem_iUnion
      rw [hiSup, hf_eval hw]
      constructor
      · intro hmem
        exact ⟨⟨⟨η.evalList (f w), hf_memS hw⟩, hmem⟩, rfl⟩
      · rintro ⟨⟨x, hxF⟩, hEq⟩
        have hxEq : (⟨η.evalList (f w), hf_memS hw⟩ : S) = x := Subtype.ext hEq
        rwa [hxEq]
    have hS1 : V.Contains (SemigroupWithOne S) := hsp S hWS
    have hU1 : V.Contains BoolAnd :=
      (contains_leftZeroBool_and_boolAnd_of_isSpVariety hsp hV).2
    have hProd : V.Contains (SemigroupWithOne S × BoolAnd) := V.contains_prod hS1 hU1
    let embWO : WithOne S →* SemigroupWithOne S × BoolAnd :=
      { toFun := WithOne.recOneCoe (1 : SemigroupWithOne S × BoolAnd)
          fun x ↦ (SemigroupWithOne.coeHom S x, ⟨false⟩)
        map_one' := rfl
        map_mul' := fun a b ↦ by
          induction a using WithOne.recOneCoe with
          | one => rw [one_mul, WithOne.recOneCoe_one, one_mul]
          | coe x =>
            induction b using WithOne.recOneCoe with
            | one => rw [mul_one, WithOne.recOneCoe_one, mul_one]
            | coe y =>
              rw [← WithOne.coe_mul, WithOne.recOneCoe_coe, WithOne.recOneCoe_coe,
                WithOne.recOneCoe_coe]
              exact Prod.ext (map_mul (SemigroupWithOne.coeHom S) x y) rfl }
    have hembWO_inj : Function.Injective embWO := by
      intro a b hab
      induction a using WithOne.recOneCoe with
      | one =>
        induction b using WithOne.recOneCoe with
        | one => rfl
        | coe y =>
          have hbad : true = false := congrArg (fun p ↦ p.2.val) hab
          exact Bool.noConfusion hbad
      | coe x =>
        induction b using WithOne.recOneCoe with
        | one =>
          have hbad : false = true := congrArg (fun p ↦ p.2.val) hab
          exact Bool.noConfusion hbad
        | coe y =>
          have hfst : SemigroupWithOne.coeHom S x = SemigroupWithOne.coeHom S y :=
            congrArg Prod.fst hab
          exact congrArg WithOne.coe (SemigroupWithOne.coeHom_injective hfst)
    let surjStab : WithOne S →* η.stableSubmonoid :=
      { toFun := WithOne.recOneCoe 1 fun x ↦
          ⟨x.1, (Stamp.mem_stableSubmonoid_iff η x.1).mpr
            (Or.inl ((Stamp.mem_stableSubsemigroup_iff η x.1).mp x.2))⟩
        map_one' := rfl
        map_mul' := fun a b ↦ by
          induction a using WithOne.recOneCoe with
          | one => rw [one_mul, WithOne.recOneCoe_one, one_mul]
          | coe x =>
            induction b using WithOne.recOneCoe with
            | one => rw [mul_one, WithOne.recOneCoe_one, mul_one]
            | coe y =>
              rw [← WithOne.coe_mul, WithOne.recOneCoe_coe, WithOne.recOneCoe_coe,
                WithOne.recOneCoe_coe]
              rfl }
    have hsurjStab : Function.Surjective surjStab := by
      rintro ⟨m, hm⟩
      rcases (Stamp.mem_stableSubmonoid_iff η m).mp hm with hmS | rfl
      · exact ⟨WithOne.coe ⟨m, (Stamp.mem_stableSubsemigroup_iff η m).mpr hmS⟩,
          Subtype.ext rfl⟩
      · exact ⟨1, rfl⟩
    exact V.contains_of_divides hProd
      (MonoidDivides.trans (MonoidDivides.of_surjective surjStab hsurjStab)
        (MonoidDivides.of_injective embWO hembWO_inj))
  · have hEmpty : IsEmpty α := not_nonempty_iff.mp hα
    have hsubSyn : Subsingleton L.SyntacticMonoid := ⟨fun q₁ q₂ ↦ by
      obtain ⟨w₁, rfl⟩ := Con.mk'_surjective q₁
      obtain ⟨w₂, rfl⟩ := Con.mk'_surjective q₂
      have hw₁ : w₁.toList = [] := List.eq_nil_iff_forall_not_mem.mpr fun a _ ↦ hEmpty.false a
      have hw₂ : w₂.toList = [] := List.eq_nil_iff_forall_not_mem.mpr fun a _ ↦ hEmpty.false a
      have h1 : w₁ = 1 := FreeMonoid.toListEquiv.injective hw₁
      have h2 : w₂ = 1 := FreeMonoid.toListEquiv.injective hw₂
      rw [h1, h2]⟩
    have _ : Subsingleton (syntacticStamp L).stableSubmonoid :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    exact V.contains_of_subsingleton _

/-! ### 3. Non-Locality of the Trivial Variety -/

private lemma lastLetters_mono {α : Type*} {k m : ℕ} (hkm : k ≤ m) {u v : List α}
    (h : lastLetters m u = lastLetters m v) : lastLetters k u = lastLetters k v := by
  have hval : u.drop (u.length - m) = v.drop (v.length - m) := congrArg Subtype.val h
  apply Subtype.ext
  have hdrop : ∀ w : List α, w.drop (w.length - k) =
      (w.drop (w.length - m)).drop ((w.drop (w.length - m)).length - k) := fun w ↦ by
    rw [List.length_drop, List.drop_drop]
    congr 1
    omega
  dsimp only [val_lastLetters]
  rw [hdrop u, hdrop v, hval]

private lemma delayWreath_trivial_suffix_inv {α : Type} {L : _root_.Language α}
    (h : DelayWreathLang α MonoidVariety.trivial L) :
    ∃ k : ℕ, ∀ u v : List α, lastLetters k u = lastLetters k v → (u ∈ L ↔ v ∈ L) := by
  induction h with
  | of_last_letters k S =>
    exact ⟨k, fun u v huv ↦ by change lastLetters k u ∈ S ↔ lastLetters k v ∈ S; rw [huv]⟩
  | @of_tagged k L' hreg hV =>
    refine ⟨0, fun u v _ ↦ ?_⟩
    have _ : Finite L'.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L').mp hreg
    have _ : Subsingleton L'.SyntacticMonoid :=
      (MonoidVariety.contains_trivial_iff _).mp hV
    have hEq : L'.homSyntacticMonoid (FreeMonoid.ofList (tagPrev k u)) =
        L'.homSyntacticMonoid (FreeMonoid.ofList (tagPrev k v)) := Subsingleton.elim _ _
    have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp hEq) [] []
    simp only [List.nil_append, List.append_nil] at hmy
    exact hmy
  | @union L₁ L₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, hk₁⟩
    rcases ih₂ with ⟨k₂, hk₂⟩
    refine ⟨max k₁ k₂, fun u v huv ↦ ?_⟩
    have h₁ := hk₁ u v (lastLetters_mono (Nat.le_max_left k₁ k₂) huv)
    have h₂ := hk₂ u v (lastLetters_mono (Nat.le_max_right k₁ k₂) huv)
    exact Iff.trans (_root_.Language.mem_add L₁ L₂ u)
      (Iff.trans (or_congr h₁ h₂) (_root_.Language.mem_add L₁ L₂ v).symm)
  | @inter L₁ L₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, hk₁⟩
    rcases ih₂ with ⟨k₂, hk₂⟩
    refine ⟨max k₁ k₂, fun u v huv ↦ ?_⟩
    have h₁ := hk₁ u v (lastLetters_mono (Nat.le_max_left k₁ k₂) huv)
    have h₂ := hk₂ u v (lastLetters_mono (Nat.le_max_right k₁ k₂) huv)
    exact and_congr h₁ h₂

/-- The trivial variety `MonoidVariety.trivial` (`I`) is **not** local (Tilson, 1987, p. 134). -/
theorem not_isLocal_trivial : ¬IsLocal MonoidVariety.trivial := by
  intro hloc
  let L : _root_.Language LeftZeroBool := {w | ∃ rest, w = ⟨true⟩ :: rest}
  let f : FreeMonoid LeftZeroBool →* WithOne LeftZeroBool := FreeMonoid.lift WithOne.coe
  have hf_ne : ∀ (b : LeftZeroBool) (rest : List LeftZeroBool),
      f (FreeMonoid.ofList (b :: rest)) = WithOne.coe b := by
    intro b rest
    induction rest generalizing b with
    | nil => exact FreeMonoid.lift_eval_of _ b
    | cons c rest ih =>
      have h1 : FreeMonoid.ofList (b :: c :: rest) =
          FreeMonoid.of b * FreeMonoid.ofList (c :: rest) := rfl
      rw [h1, map_mul, FreeMonoid.lift_eval_of, ih c, ← WithOne.coe_mul]
      rfl
  have hrec : ((f ∘ FreeMonoid.ofList) ⁻¹' {WithOne.coe ⟨true⟩} :
      _root_.Language LeftZeroBool) = L := by
    ext w
    cases w with
    | nil =>
      change f 1 = WithOne.coe ⟨true⟩ ↔ ∃ rest, ([] : List LeftZeroBool) = ⟨true⟩ :: rest
      simp [map_one]
    | cons b rest =>
      change f (FreeMonoid.ofList (b :: rest)) = WithOne.coe ⟨true⟩ ↔
        ∃ rest', b :: rest = ⟨true⟩ :: rest'
      rw [hf_ne b rest]
      rcases b with ⟨bval⟩
      cases bval <;> simp
  have _ : Finite (WithOne LeftZeroBool) := SemigroupWithOne.finite_withOne LeftZeroBool
  have hreg : L.IsRegular := by
    rw [← hrec]
    exact _root_.Language.IsRegular.of_finite_monoid f {WithOne.coe ⟨true⟩}
  have hdivS : SemigroupDivides (SyntacticSemigroup L) LeftZeroBool := by
    let g : LeftZeroBool →ₙ* SyntacticSemigroup L :=
      { toFun := fun b ↦ ⟨L.homSyntacticMonoid (FreeMonoid.ofList [b]),
          [b], List.cons_ne_nil b [], rfl⟩
        map_mul' := fun a b ↦ by
          apply Subtype.ext
          change L.homSyntacticMonoid (FreeMonoid.ofList [a]) =
            L.homSyntacticMonoid (FreeMonoid.ofList [a, b])
          rw [_root_.Language.homSyntacticMonoid_iff_myhillCongruence]
          intro x y
          rw [← hrec]
          change f (FreeMonoid.ofList (x ++ [a] ++ y)) = WithOne.coe ⟨true⟩ ↔
            f (FreeMonoid.ofList (x ++ [a, b] ++ y)) = WithOne.coe ⟨true⟩
          have hab : f (FreeMonoid.ofList [a]) = f (FreeMonoid.ofList [a, b]) := by
            rw [hf_ne a [], hf_ne a [b]]
          simp only [FreeMonoid.ofList_append, map_mul, hab] }
    refine SemigroupDivides.of_surjective g ?_
    rintro ⟨q, w, hw, rfl⟩
    cases w with
    | nil => exact absurd rfl hw
    | cons b rest =>
      refine ⟨b, ?_⟩
      apply Subtype.ext
      change L.homSyntacticMonoid (FreeMonoid.ofList [b]) =
        L.homSyntacticMonoid (FreeMonoid.ofList (b :: rest))
      rw [_root_.Language.homSyntacticMonoid_iff_myhillCongruence]
      intro x y
      rw [← hrec]
      change f (FreeMonoid.ofList (x ++ [b] ++ y)) = WithOne.coe ⟨true⟩ ↔
        f (FreeMonoid.ofList (x ++ (b :: rest) ++ y)) = WithOne.coe ⟨true⟩
      have hbr : f (FreeMonoid.ofList [b]) = f (FreeMonoid.ofList (b :: rest)) := by
        rw [hf_ne b [], hf_ne b rest]
      simp only [FreeMonoid.ofList_append, map_mul, hbr]
  have hLZ_loc : MonoidVariety.trivial.IsLocally LeftZeroBool := by
    intro e he
    have _ : Subsingleton (Semigroup.Corner e he) :=
      ⟨fun a b ↦ Semigroup.Corner.ext (by
        rw [← a.mul_left, ← b.mul_left]
        rfl)⟩
    exact MonoidVariety.trivial.contains_of_subsingleton _
  have hLV : MonoidVariety.trivial.localSemigroupVariety.Contains (SyntacticSemigroup L) :=
    MonoidVariety.trivial.localSemigroupVariety.contains_of_divides
      ((MonoidVariety.contains_localSemigroupVariety_iff MonoidVariety.trivial
        LeftZeroBool).mpr hLZ_loc) hdivS
  have hmemSem : L ∈ SemigroupVarietyLang LeftZeroBool
      MonoidVariety.trivial.localSemigroupVariety :=
    ⟨hreg, hLV⟩
  rw [← hloc LeftZeroBool] at hmemSem
  obtain ⟨k, hk⟩ := delayWreath_trivial_suffix_inv hmemSem
  let u : List LeftZeroBool := ⟨true⟩ :: List.replicate k ⟨false⟩
  let v : List LeftZeroBool := ⟨false⟩ :: List.replicate k ⟨false⟩
  have hlast : lastLetters k u = lastLetters k v := by
    apply Subtype.ext
    simp [val_lastLetters, u, v]
  have huv := hk u v hlast
  have hu_in : u ∈ L := ⟨List.replicate k ⟨false⟩, rfl⟩
  have hv_in : v ∈ L := huv.mp hu_in
  rcases hv_in with ⟨_, hbad⟩
  exact Bool.noConfusion (congrArg LeftZeroBool.val (List.cons.inj hbad).1)

/-- Every local variety of finite monoids is non-trivial (`V ≠ MonoidVariety.trivial`). -/
theorem ne_trivial_of_isLocal {V : MonoidVariety} (hloc : IsLocal V) :
    V ≠ MonoidVariety.trivial :=
  fun hEq ↦ not_isLocal_trivial (hEq ▸ hloc)

end Papers.arxiv_2101_07495

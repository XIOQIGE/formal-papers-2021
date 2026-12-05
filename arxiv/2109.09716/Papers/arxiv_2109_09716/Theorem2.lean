module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgenii Reznichenko, "Functions on products
   of pseudocompact spaces", arXiv:2109.09716, https://arxiv.org/abs/2109.09716, DOI:
   https://doi.org/10.1016/j.topol.2021.107935. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09716.Assertion1

/-!
# Assertion 2 (``), Assertion 4 (``), and Theorem 2 (``)

Formalizes unconditionally under standard Lean axioms:

1. **Assertion 2 (``, `scfps.tex`, lines 414–430)**: for any family of pseudocompact
   spaces $X_\alpha$ ($\alpha \in A$), every $2$-$\beta$-extendable function
   $\Phi : \prod_{\alpha \in A} X_\alpha \to \mathbb{R}$ is $3$-$\beta$-extendable
   (`assertion_a2`).
2. **Assertion 4 (``, `scfps.tex`, lines 505–523)**: replacing a single coordinate
   $\gamma \in A$ by $\beta X_\gamma$ extends any $2$-$\beta$-extendable function on a product of
   pseudocompact spaces to a $2$-$\beta$-extendable function (`assertion_a4`).
3. **Theorem 2 (``, `scfps.tex`, lines 527–563)**: for pseudocompact spaces
   $X_1, \dots, X_n$, any $2$-$\beta$-extendable function $\Phi : \prod_{i=1}^n X_i \to \mathbb{R}$
   extends to a separately continuous function $\hat{\Phi} : \prod_{i=1}^n \beta X_i \to
   \mathbb{R}$ (`theorem_t1`).

## Main declarations

- `Papers.arxiv_2109_09716.assertion_a2`: Section 3 Assertion 2 (``).
- `Papers.arxiv_2109_09716.assertion_a4`: Section 3 Assertion 4 (``).
- `Papers.arxiv_2109_09716.theorem_t1`: Section 4 Theorem 2 (``).

## Source correspondence

- `scfps.tex`:
  - Section 3 Assertion 2 (``, lines 414–430): `assertion_a2`.
  - Section 3 Assertion 4 (``, lines 505–523): `assertion_a4`.
  - Section 4 Theorem 2 (``, lines 527–563): `theorem_t1`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped Topology

namespace Papers.arxiv_2109_09716

section Assertions2And4

private lemma isNBetaExtendable_fiberRestrict {A : Type*} {X : A → Type*}
    [∀ α, TopologicalSpace (X α)] {m : ℕ} {Φ : (∀ α, X α) → ℝ} (hΦ : IsNBetaExtendable m Φ)
    (B : Set A) (y : ∀ c : (Bᶜ : Set A), X c.1) :
    IsNBetaExtendable m (fiberRestrict B Φ y) := by
  classical
  intro C hCfin hCcard w
  let C' : Set A := Subtype.val '' C
  have hC'sub : C' ⊆ B := by
    rintro _ ⟨c, _, rfl⟩
    exact c.2
  have hC'fin : C'.Finite := hCfin.image Subtype.val
  have hC'card : C'.ncard ≤ m := by
    rw [Set.ncard_image_of_injective C Subtype.val_injective]
    exact hCcard
  let eC : C ≃ C' :=
    { toFun := fun c ↦ ⟨c.1.1, ⟨c, c.2, rfl⟩⟩
      invFun := fun c' ↦ ⟨⟨c'.1, hC'sub c'.2⟩, by
        obtain ⟨b, hb, hbeq⟩ := c'.2
        have hsub : b = ⟨c'.1, hC'sub c'.2⟩ := Subtype.ext hbeq
        exact hsub ▸ hb⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let w' : ∀ d : ({d : B | d.1 ∉ C'} : Set B), X d.1.1 := fun d ↦
    w ⟨d.1, fun hdC ↦ d.2 ⟨d.1, hdC, rfl⟩⟩
  obtain ⟨y'', hy''⟩ := fiberRestrict_subset_eq hC'sub Φ y w'
  obtain ⟨g, hg_sc, hg_ext⟩ := hΦ C' hC'fin hC'card y''
  let toC' : (∀ c : C, StoneCech (X c.1.1)) → ∀ c' : C', StoneCech (X c'.1) := fun z c' ↦
    z (eC.symm c')
  refine ⟨fun z ↦ g (toC' z), fun c z ↦ ?_, fun x ↦ ?_⟩
  · have heq : (fun u : StoneCech (X c.1.1) ↦ g (toC' (singleUpdate z c u))) =
        fun u ↦ g (singleUpdate (toC' z) (eC c) u) := by
      ext u
      congr 1
      ext c'
      by_cases hcc' : c' = eC c
      · subst hcc'
        change singleUpdate z c u c = singleUpdate (toC' z) (eC c) u (eC c)
        rw [singleUpdate_self, singleUpdate_self]
      · have hne : eC.symm c' ≠ c := fun h ↦ hcc' (eC.symm_apply_eq.mp h)
        change singleUpdate z c u (eC.symm c') = singleUpdate (toC' z) (eC c) u c'
        rw [singleUpdate_of_ne z hne, singleUpdate_of_ne (toC' z) hcc']
    change Continuous fun u ↦ g (toC' (singleUpdate z c u))
    rw [heq]
    exact hg_sc (eC c) (toC' z)
  · let xC' : ∀ c' : C', X c'.1 := fun c' ↦ x (eC.symm c')
    have htoC' : toC' (fun c ↦ stoneCechUnit (x c)) = fun c' ↦ stoneCechUnit (xC' c') := rfl
    dsimp only
    rw [htoC', hg_ext xC']
    have hspec := hy'' xC'
    have hspl : spliceSet (X := fun d : B ↦ X d.1) {d : B | d.1 ∈ C'} w'
          (fun c : {d : B | d.1 ∈ C'} ↦ xC' ⟨c.1.1, c.2⟩) =
        spliceSet (X := fun d : B ↦ X d.1) C w x := by
      ext ⟨α, hαB⟩
      by_cases hαC : (⟨α, hαB⟩ : B) ∈ C
      · have hαC'_B : (⟨α, hαB⟩ : B) ∈ {d : B | d.1 ∈ C'} := ⟨⟨α, hαB⟩, hαC, rfl⟩
        rw [spliceSet_apply_of_mem hαC'_B, spliceSet_apply_of_mem hαC]
        rfl
      · have hαC'_not : (⟨α, hαB⟩ : B) ∉ {d : B | d.1 ∈ C'} := by
          rintro ⟨⟨β, hβB⟩, hβC, hβα⟩
          have hsub : (⟨β, hβB⟩ : B) = ⟨α, hαB⟩ := Subtype.ext hβα
          exact hαC (hsub ▸ hβC)
        rw [spliceSet_apply_of_notMem hαC'_not, spliceSet_apply_of_notMem hαC]
    change fiberRestrict C' Φ y'' xC' = fiberRestrict B Φ y (spliceSet C w x)
    rw [← hspl]
    exact hspec.symm

/-- **Assertion 2 (``, `scfps.tex`, lines 414–430)**: given a set $A$ and pseudocompact
spaces $X_\alpha$ for $\alpha \in A$, any $2$-$\beta$-extendable function
$\Phi : \prod_{\alpha \in A} X_\alpha \to \mathbb{R}$ is $3$-$\beta$-extendable. -/
theorem assertion_a2 {A : Type*} {X : A → Type*} [∀ α, TopologicalSpace (X α)]
    [∀ α, TopologicalSpace.IsPseudocompact (X α)] {Φ : (∀ α, X α) → ℝ}
    (hΦ : IsNBetaExtendable 2 Φ) : IsNBetaExtendable 3 Φ := by
  intro B hBfin hBcard y
  let _ : Finite B := hBfin.to_subtype
  have hcardB : Nat.card B ≤ 3 := by
    rw [Nat.card_coe_set_eq B]
    exact hBcard
  exact assertion_a1_pi hcardB (isNBetaExtendable_fiberRestrict hΦ B y)

/-- **Assertion 4 (``, `scfps.tex`, lines 505–523)**: given a set $A$, pseudocompact
spaces $X_\alpha$ for $\alpha \in A$, and $\gamma \in A$, any $2$-$\beta$-extendable function
$\Phi : \prod_{\alpha \in A} X_\alpha \to \mathbb{R}$ extends to a $2$-$\beta$-extendable
function $\Psi : \prod_{\alpha \in A} Y_\alpha \to \mathbb{R}$, where $Y_\gamma = \beta X_\gamma$
and $Y_\alpha = X_\alpha$ for $\alpha \neq \gamma$. -/
theorem assertion_a4 {A : Type*} {X : A → Type*} [∀ α, TopologicalSpace (X α)]
    [∀ α, TopologicalSpace.IsPseudocompact (X α)] (γ : A) {Φ : (∀ α, X α) → ℝ}
    (hΦ : IsNBetaExtendable 2 Φ) :
    ∃ Ψ : (∀ α, betaFactor X {γ} α) → ℝ,
      IsNBetaExtendable 2 Ψ ∧
        ∀ x : ∀ α, X α, Ψ (fun α ↦ toBetaFactor (X := X) {γ} α (x α)) = Φ x :=
  corollary_c2 γ (assertion_a2 hΦ)

end Assertions2And4

section Theorem2

private lemma isPseudocompact_of_compactSpace {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    TopologicalSpace.IsPseudocompact X :=
  TopologicalSpace.isPseudocompact_iff.mpr fun f ↦
    (isCompact_range f.continuous).isBounded

private lemma isPseudocompact_betaFactor {A : Type*} {X : A → Type*}
    [∀ α, TopologicalSpace (X α)] [∀ α, TopologicalSpace.IsPseudocompact (X α)]
    (B : Set A) (α : A) : TopologicalSpace.IsPseudocompact (betaFactor X B α) := by
  classical
  by_cases h : α ∈ B
  · have : CompactSpace (betaFactor X B α) := (betaFactorHomeomorphOfMem X h).symm.compactSpace
    exact isPseudocompact_of_compactSpace
  · exact (betaFactorHomeomorphOfNotMem X h).isPseudocompact_iff.mpr inferInstance

private lemma isNBetaExtendable_congr {A : Type*} {X Y : A → Type*}
    [∀ α, TopologicalSpace (X α)] [∀ α, TopologicalSpace (Y α)]
    (e : ∀ α, X α ≃ₜ Y α) {m : ℕ} {f : (∀ α, X α) → ℝ} (hf : IsNBetaExtendable m f) :
    IsNBetaExtendable m (fun y : ∀ α, Y α ↦ f (fun α ↦ (e α).symm (y α))) := by
  classical
  intro B hBfin hBcard y
  let yX : ∀ c : (Bᶜ : Set A), X c.1 := fun c ↦ (e c.1).symm (y c)
  obtain ⟨g, hg_sc, hg_ext⟩ := hf B hBfin hBcard yX
  let b : ∀ b : B, StoneCech (Y b.1) ≃ₜ StoneCech (X b.1) := fun b ↦
    TopologicalSpace.stoneCechCongr (e b.1).symm
  refine ⟨fun z ↦ g (fun u ↦ b u (z u)), fun u z ↦ ?_, fun x ↦ ?_⟩
  · have heq : (fun v ↦ g (fun u' ↦ b u' (singleUpdate z u v u'))) =
        fun v ↦ g (singleUpdate (fun u' ↦ b u' (z u')) u (b u v)) := by
      ext v
      congr 1
      ext u'
      by_cases hu' : u' = u
      · subst hu'
        simp
      · simp [hu']
    change Continuous fun v ↦ g (fun u' ↦ b u' (singleUpdate z u v u'))
    rw [heq]
    exact (hg_sc u _).comp (b u).continuous
  · have hb_eq : (fun u : B ↦ b u (stoneCechUnit (x u))) =
        fun u : B ↦ stoneCechUnit ((e u.1).symm (x u)) := by
      ext u
      exact TopologicalSpace.stoneCechCongr_stoneCechUnit (e u.1).symm (x u)
    dsimp only
    rw [hb_eq, hg_ext (fun u ↦ (e u.1).symm (x u))]
    simp only [fiberRestrict_apply]
    congr 1
    ext α
    by_cases hα : α ∈ B
    · simp [hα]
    · simp [hα, yX]

private lemma isSeparatelyContinuousPi_of_isNBetaExtendable_one {A : Type*} {X : A → Type*}
    [∀ α, TopologicalSpace (X α)] {f : (∀ α, X α) → ℝ} (hf : IsNBetaExtendable 1 f) :
    IsSeparatelyContinuousPi f := by
  classical
  rw [← isNSeparatelyContinuous_one_iff_isSeparatelyContinuousPi]
  intro B hBfin hBcard y
  obtain ⟨g, hg_sc, hg_ext⟩ := hf B hBfin hBcard y
  have hg_cont : Continuous fun x : ∀ b : B, X b.1 ↦ g (fun b ↦ stoneCechUnit (x b)) := by
    rcases (Set.ncard_le_one_iff_eq hBfin).mp hBcard with rfl | ⟨α, rfl⟩
    · exact continuous_of_discreteTopology
    · let p : (∀ b : ({α} : Set A), X b.1) → X α := fun x ↦ x ⟨α, Set.mem_singleton α⟩
      by_cases hne : Nonempty (X α)
      · have : Nonempty (X α) := hne
        let z₀ : ∀ b : ({α} : Set A), StoneCech (X b.1) := fun b ↦
          stoneCechUnit ((Set.mem_singleton_iff.mp b.2).symm ▸ Classical.arbitrary (X α))
        have heq : (fun x : ∀ b : ({α} : Set A), X b.1 ↦ g (fun b ↦ stoneCechUnit (x b))) =
            fun x ↦ g (singleUpdate z₀ ⟨α, Set.mem_singleton α⟩
              (stoneCechUnit (x ⟨α, Set.mem_singleton α⟩))) := by
          ext x
          congr 1
          ext ⟨β, hβ⟩
          have hβα : β = α := Set.mem_singleton_iff.mp hβ
          subst hβα
          simp
        rw [heq]
        exact (hg_sc ⟨α, Set.mem_singleton α⟩ z₀).comp
          (continuous_stoneCechUnit.comp
            (continuous_apply (⟨α, Set.mem_singleton α⟩ : ({α} : Set A))))
      · have : IsEmpty (X α) := not_nonempty_iff.mp hne
        have : IsEmpty (∀ b : ({α} : Set A), X b.1) :=
          ⟨fun x ↦ IsEmpty.false (x ⟨α, Set.mem_singleton α⟩)⟩
        exact continuous_of_discreteTopology
  have heq : fiberRestrict B f y = fun x : ∀ b : B, X b.1 ↦ g (fun b ↦ stoneCechUnit (x b)) := by
    ext x
    exact (hg_ext x).symm
  rw [heq]
  exact hg_cont

private noncomputable def betaFactorEqHomeomorph {A : Type*} (X : A → Type*)
    [∀ α, TopologicalSpace (X α)] {B₁ B₂ : Set A} (h : B₁ = B₂) (α : A) :
    betaFactor X B₁ α ≃ₜ betaFactor X B₂ α :=
  h ▸ Homeomorph.refl _

private lemma betaFactorEqHomeomorph_toBetaFactor {A : Type*} {X : A → Type*}
    [∀ α, TopologicalSpace (X α)] {B₁ B₂ : Set A} (h : B₁ = B₂) (α : A) (x : X α) :
    betaFactorEqHomeomorph X h α (toBetaFactor (X := X) B₁ α x) =
      toBetaFactor (X := X) B₂ α x := by
  subst h
  rfl

/-- **Theorem 2 (``, `scfps.tex`, lines 527–563)**: let $X_1, \dots, X_n$ be
pseudocompact spaces and let $\Phi : \prod_{i=1}^n X_i \to \mathbb{R}$ be a $2$-$\beta$-extendable
function. Then $\Phi$ extends to a separately continuous function
$\hat{\Phi} : \prod_{i=1}^n \beta X_i \to \mathbb{R}$. -/
theorem theorem_t1 {n : ℕ} {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, TopologicalSpace.IsPseudocompact (X i)] {Φ : (∀ i, X i) → ℝ}
    (hΦ : IsNBetaExtendable 2 Φ) : ExtendsSeparatelyContinuousPi Φ := by
  classical
  by_cases hle3 : n ≤ 3
  · have hcard : Nat.card (Fin n) ≤ 3 := by simpa using hle3
    exact assertion_a1_pi hcard hΦ
  · have hstep : ∀ l ≤ n, ∃ Ψ : (∀ i, betaFactor X {m : Fin n | m.1 < l} i) → ℝ,
        IsNBetaExtendable 2 Ψ ∧
          ∀ x : ∀ i, X i, Ψ (fun i ↦ toBetaFactor {m : Fin n | m.1 < l} i (x i)) = Φ x := by
      intro l
      induction l with
      | zero =>
        intro _
        let e : ∀ i : Fin n, X i ≃ₜ betaFactor X {m : Fin n | m.1 < 0} i := fun i ↦
          (betaFactorHomeomorphOfNotMem X (by simp : i ∉ {m : Fin n | m.1 < 0})).symm
        have hΨ : IsNBetaExtendable 2
            (fun y : ∀ i, betaFactor X {m : Fin n | m.1 < 0} i ↦
              Φ (fun i ↦ (e i).symm (y i))) :=
          isNBetaExtendable_congr e hΦ
        refine ⟨_, hΨ, fun x ↦ ?_⟩
        dsimp only
        congr 1
        ext i
        change (betaFactorHomeomorphOfNotMem X (by simp : i ∉ {m : Fin n | m.1 < 0}))
            (toBetaFactor {m : Fin n | m.1 < 0} i (x i)) = x i
        exact betaFactorHomeomorphOfNotMem_toBetaFactor (by simp) (x i)
      | succ l ih =>
        intro hln
        obtain ⟨Ψl, hΨl_ext2, hΨl_eq⟩ := ih (Nat.le_of_succ_le hln)
        let Bl : Set (Fin n) := {m : Fin n | m.1 < l}
        let γ : Fin n := ⟨l, hln⟩
        have hγ_not : γ ∉ Bl := by simp [Bl, γ]
        have : ∀ i, TopologicalSpace.IsPseudocompact (betaFactor X Bl i) :=
          fun i ↦ isPseudocompact_betaFactor Bl i
        obtain ⟨Ψ', hΨ'_ext2, hΨ'_eq⟩ := assertion_a4 γ hΨl_ext2
        have hins : insert γ Bl = {m : Fin n | m.1 < l + 1} := by
          ext m
          simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Bl]
          constructor
          · rintro (rfl | hm)
            · simp [γ]
            · omega
          · intro hm
            rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext heq)
        let e : ∀ i : Fin n,
            betaFactor (betaFactor X Bl) {γ} i ≃ₜ
              betaFactor X {m : Fin n | m.1 < l + 1} i := fun i ↦
          (betaFactorInsertHomeomorph X hγ_not i).trans (betaFactorEqHomeomorph X hins i)
        have hΨnext : IsNBetaExtendable 2
            (fun y : ∀ i, betaFactor X {m : Fin n | m.1 < l + 1} i ↦
              Ψ' (fun i ↦ (e i).symm (y i))) :=
          isNBetaExtendable_congr e hΨ'_ext2
        refine ⟨_, hΨnext, fun x ↦ ?_⟩
        have he_to : (fun i : Fin n ↦
              (e i).symm (toBetaFactor (X := X) {m : Fin n | m.1 < l + 1} i (x i))) =
            fun i ↦ toBetaFactor (X := betaFactor X Bl) {γ} i
              (toBetaFactor (X := X) Bl i (x i)) := by
          ext i
          apply (e i).injective
          rw [(e i).apply_symm_apply]
          dsimp only [e, Homeomorph.trans_apply]
          rw [betaFactorInsertHomeomorph_toBetaFactor hγ_not i (x i)]
          exact (betaFactorEqHomeomorph_toBetaFactor hins i (x i)).symm
        dsimp only
        rw [he_to, hΨ'_eq (fun i ↦ toBetaFactor Bl i (x i)), hΨl_eq x]
    obtain ⟨Ψn, hΨn_ext2, hΨn_eq⟩ := hstep n le_rfl
    have huniv : ({m : Fin n | m.1 < n} : Set (Fin n)) = Set.univ := by
      ext m
      simp
    let e : ∀ i : Fin n, betaFactor X {m : Fin n | m.1 < n} i ≃ₜ StoneCech (X i) := fun i ↦
      (betaFactorEqHomeomorph X huniv i).trans (betaFactorHomeomorphOfMem X (Set.mem_univ i))
    let hatΦ : (∀ i, StoneCech (X i)) → ℝ := fun z ↦ Ψn (fun i ↦ (e i).symm (z i))
    have hhatΦ_ext2 : IsNBetaExtendable 2 hatΦ := isNBetaExtendable_congr e hΨn_ext2
    have hhatΦ_sc : IsSeparatelyContinuousPi hatΦ :=
      isSeparatelyContinuousPi_of_isNBetaExtendable_one (hhatΦ_ext2.anti (by omega))
    refine ⟨hatΦ, hhatΦ_sc, fun x ↦ ?_⟩
    have he_to : (fun i : Fin n ↦ (e i).symm (stoneCechUnit (x i))) =
        fun i ↦ toBetaFactor (X := X) {m : Fin n | m.1 < n} i (x i) := by
      ext i
      apply (e i).injective
      rw [(e i).apply_symm_apply]
      dsimp only [e, Homeomorph.trans_apply]
      rw [betaFactorEqHomeomorph_toBetaFactor huniv i (x i)]
      exact (betaFactorHomeomorphOfMem_toBetaFactor (Set.mem_univ i) (x i)).symm
    dsimp only [hatΦ]
    rw [he_to, hΨn_eq x]

end Theorem2

end Papers.arxiv_2109_09716

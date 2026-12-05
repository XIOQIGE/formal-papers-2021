module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Balan, Alexander Kurz, "An
   equational approach to enriched distributivity", arXiv:2112.13290,
   https://arxiv.org/abs/2112.13290. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13290.EquationalTheory

/-!
# Eq. (19), Constructive vs. Non-Constructive Distributivity, and Counterexamples

Formalization of the closing subsection of Section 3 (`main.tex:1220–1328`) together with
associated remarks and joint non-vacuity checks for Adriana Balan and Alexander Kurz,
*"An equational approach to enriched distributivity"* (`arXiv:2112.13290v1`):

* Dual adjunction `[-, V] ⊣ [-, V]` (`main.tex:184–200`).
* Lax preservation of meets and cotensors in `V-Sup` and strictness failure
  (Remark 2.7, `main.tex:693–704`).
* Finite semilinear (subdirect chain-product) quantales satisfying Assumptions (1)–(2)
  (Remark 3.6(2), `main.tex:925–926`).
* Comparison Eq. `(19)` (`eq:Vcd-versus-Vccd`) and the positive constructive inequality
  (`main.tex:1220–1251`) under Assumptions (1)–(2), plus joint non-vacuity witnesses.
* Example 3.11 (`main.tex:1254–1328`) on `QuantaleM3` (`M₃`) and `QuantaleN5` (`N₅`),
  including exact `G(0)^↓` and `G(1)^↓` tables and failures of Eq. `(13)` and the constructive
  inequality (`L1246–1250`).

## Main declarations

* `Papers.arxiv_2112_13290.dualAdjunctionEquiv`: contravariant self-dualization adjunction
  `EnrichedFunctor V A (EnrichedFunctor V B V) ≃ EnrichedFunctor V B (EnrichedFunctor V A V)`
  together with enriched hom-object equality `dualAdjunctionEquiv_hom`.
* `Papers.arxiv_2112_13290.QuantaleModuleHom.map_sInf_le`,
  `Papers.arxiv_2112_13290.QuantaleModuleHom.map_cotensor_le`,
  `Papers.arxiv_2112_13290.IsEnrichedCocontinuous.lax_meets_cotensors`,
  `Papers.arxiv_2112_13290.vsup_hom_not_preserve_cotensor`: Remark 2.7 lax preservation of
  meets and cotensors by `V-Sup` morphisms.
* `Papers.arxiv_2112_13290.subdirect_chain_assumptions`: finite subdirect products of linearly
  ordered quantales satisfy Assumptions (1) and (2) (Remark 3.6(2)).
* `Papers.arxiv_2112_13290.eq19_comparison_of_assumptions` and
  `Papers.arxiv_2112_13290.vcdConstructiveInequality_of_isCompletelyDistributive`: Eq. `(19)`
  and the positive constructive inequality under Assumptions (1)–(2).
* `Papers.arxiv_2112_13290.lukasiewicz3_joint_nonvacuity` and
  `Papers.arxiv_2112_13290.lawvereQuantale_joint_nonvacuity`: joint satisfaction of all
  Theorem 3.7 hypotheses on non-degenerate `V`-CD categories.
* `Papers.arxiv_2112_13290.ex311_m3_eq16`,
  `Papers.arxiv_2112_13290.ex311_m3_not_assumptions`,
  `Papers.arxiv_2112_13290.ex311_m3_not_equationalCD`,
  `Papers.arxiv_2112_13290.ex311_m3_not_constructiveIneq`,
  `Papers.arxiv_2112_13290.ex311_m3_downClosure_tables`: Example 3.11 on `QuantaleM3`.
* `Papers.arxiv_2112_13290.ex311_n5_eq16`,
  `Papers.arxiv_2112_13290.ex311_n5_not_assumptions`,
  `Papers.arxiv_2112_13290.ex311_n5_not_equationalCD`,
  `Papers.arxiv_2112_13290.ex311_n5_not_constructiveIneq`: Example 3.11 on `QuantaleN5`.

## Source correspondence

* `main.tex` (`arXiv:2112.13290v1`), Section 1 (`L184–200`),
  Remark 2.7 (`L693–704`), Remark 3.6(2) (`L925–926`), Eq. `(19)` (`eq:Vcd-versus-Vccd`,
  `L1220–1251`), and Example 3.11 (`L1254–1328`).
-/

public section

namespace Papers.arxiv_2112_13290

universe v u u₁ u₂

open CategoryTheory Opposite
open CategoryTheory.QuantaleEnriched
open scoped CategoryTheory.QuantaleEnriched CategoryTheory.EnrichedFunctor MonoidalClosed Quantale

section DualAdjunctionAndLaxPreservation

/-- **Section 1 (`main.tex:184–200`)**: contravariant self-dualization adjunction
`[-, V] ⊣ [-, V]` (`V-catᵒᵖ → V-cat`) realized as the flip equivalence
`[A, [B, V]] ≃ [B, [A, V]]`. -/
noncomputable def dualAdjunctionEquiv (V : Type v) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] (A : Type u₁) [EnrichedCategory V A] (B : Type u₂) [EnrichedCategory V B] :
    EnrichedFunctor V A (EnrichedFunctor V B V) ≃
      EnrichedFunctor V B (EnrichedFunctor V A V) where
  toFun F :=
    enrichedFunctorMk
      (fun b ↦ enrichedFunctorMk (fun a ↦ (F.obj a).obj b) fun a₁ a₂ ↦ by
        have hF := eHom_le_map F a₁ a₂
        change (a₁ ⟶[V] a₂) ≤ (F.obj a₁ ⟶[V] F.obj a₂) at hF
        rw [enrichedFunctor_hom_eq_iInf] at hF
        exact hF.trans (iInf_le _ b))
      fun b₁ b₂ ↦ by
        change (b₁ ⟶[V] b₂) ≤
          (enrichedFunctorMk (fun a ↦ (F.obj a).obj b₁) _ ⟶[V]
            enrichedFunctorMk (fun a ↦ (F.obj a).obj b₂) _)
        rw [enrichedFunctor_hom_eq_iInf]
        refine le_iInf fun a ↦ ?_
        simp only [enrichedFunctorMk_obj]
        exact eHom_le_map (F.obj a) b₁ b₂
  invFun G :=
    enrichedFunctorMk
      (fun a ↦ enrichedFunctorMk (fun b ↦ (G.obj b).obj a) fun b₁ b₂ ↦ by
        have hG := eHom_le_map G b₁ b₂
        change (b₁ ⟶[V] b₂) ≤ (G.obj b₁ ⟶[V] G.obj b₂) at hG
        rw [enrichedFunctor_hom_eq_iInf] at hG
        exact hG.trans (iInf_le _ a))
      fun a₁ a₂ ↦ by
        change (a₁ ⟶[V] a₂) ≤
          (enrichedFunctorMk (fun b ↦ (G.obj b).obj a₁) _ ⟶[V]
            enrichedFunctorMk (fun b ↦ (G.obj b).obj a₂) _)
        rw [enrichedFunctor_hom_eq_iInf]
        refine le_iInf fun b ↦ ?_
        simp only [enrichedFunctorMk_obj]
        exact eHom_le_map (G.obj b) a₁ a₂
  left_inv F := by
    refine enrichedFunctor_ext_obj fun a ↦ enrichedFunctor_ext_obj fun b ↦ ?_
    simp only [enrichedFunctorMk_obj]
  right_inv G := by
    refine enrichedFunctor_ext_obj fun b ↦ enrichedFunctor_ext_obj fun a ↦ ?_
    simp only [enrichedFunctorMk_obj]

/-- `dualAdjunctionEquiv` preserves `V`-enriched hom-objects `[A, [B, V]](F₁, F₂)`. -/
theorem dualAdjunctionEquiv_hom (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u₁) [EnrichedCategory V A] (B : Type u₂) [EnrichedCategory V B]
    (F₁ F₂ : EnrichedFunctor V A (EnrichedFunctor V B V)) :
    (F₁ ⟶[V] F₂) = (dualAdjunctionEquiv V A B F₁ ⟶[V] dualAdjunctionEquiv V A B F₂) := by
  rw [enrichedFunctor_hom_eq_iInf, enrichedFunctor_hom_eq_iInf]
  simp_rw [enrichedFunctor_hom_eq_iInf]
  rw [iInf_comm]
  refine iInf_congr fun a ↦ iInf_congr fun b ↦ ?_
  simp only [dualAdjunctionEquiv, Equiv.coe_fn_mk, enrichedFunctorMk_obj]

/-- **Remark 2.7 (`rem:eq-pres-vsup`, `main.tex:702–703`)**: every `V-Sup` morphism
(`QuantaleModuleHom`) laxly preserves arbitrary meets: `f (sInf S) ≤ sInf (f '' S)`. -/
theorem QuantaleModuleHom.map_sInf_le {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u₁} {B : Type u₂} [CompleteLattice A] [CompleteLattice B]
    [QuantaleModule V A] [QuantaleModule V B] (f : QuantaleModuleHom V A B) (S : Set A) :
    f (sInf S) ≤ sInf (f '' S) := by
  refine le_sInf ?_
  rintro _ ⟨a, ha, rfl⟩
  exact OrderHomClass.mono f (sInf_le ha)

/-- **Remark 2.7 (`rem:eq-pres-vsup`, `main.tex:702–703`)**: every `V-Sup` morphism laxly
preserves cotensors: `f (v ▷ a) ≤ v ▷ f a`. -/
theorem QuantaleModuleHom.map_cotensor_le {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u₁} {B : Type u₂} [CompleteLattice A] [CompleteLattice B]
    [QuantaleModule V A] [QuantaleModule V B] (f : QuantaleModuleHom V A B) (v : V) (a : A) :
    f (QuantaleModule.cotensor V v a) ≤ QuantaleModule.cotensor V v (f a) := by
  rw [← QuantaleModule.tensor_le_iff_le_cotensor, ← f.map_tensor]
  exact OrderHomClass.mono f (QuantaleModule.tensor_le_iff_le_cotensor.mpr le_rfl)

/-- **Remark 2.7 (`rem:eq-pres-vsup`, `main.tex:702–703`)**: every cocontinuous `V`-functor
laxly preserves meets and cotensors. -/
theorem IsEnrichedCocontinuous.lax_meets_cotensors {V : Type v} [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] {A : Type u₁} [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] (hA : Skeletal (ForgetEnrichment V A)) {B : Type u₂}
    [EnrichedCategory V B] [IsEnrichedCocomplete V B] (hB : Skeletal (ForgetEnrichment V B))
    {F : EnrichedFunctor V A B} (hF : IsEnrichedCocontinuous F) :
    let _ := completeLatticeOfEnrichedCocomplete V A hA
    let _ := completeLatticeOfEnrichedCocomplete V B hB
    (∀ S : Set A, F.obj (sInf S) ≤ sInf (F.obj '' S)) ∧
      (∀ (v : V) (a : A), F.obj (cotensorV V A v a) ≤ cotensorV V B v (F.obj a)) := by
  let _ := completeLatticeOfEnrichedCocomplete V A hA
  let _ := completeLatticeOfEnrichedCocomplete V B hB
  refine ⟨fun S ↦ le_sInf ?_, fun v a ↦ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    change 1 ≤ (F.obj (sInf S) ⟶[V] F.obj a)
    have hle : 1 ≤ (sInf S ⟶[V] a) := sInf_le ha
    exact hle.trans (eHom_le_map F (sInf S) a)
  · change 1 ≤ (F.obj (cotensorV V A v a) ⟶[V] cotensorV V B v (F.obj a))
    rw [hom_cotensorV_eq, ← tensorV_hom_eq, ← hF.map_tensorV hB v (cotensorV V A v a)]
    have hle : 1 ≤ (tensorV V A v (cotensorV V A v a) ⟶[V] a) := by
      rw [tensorV_hom_eq, one_le_rightMulResiduation_iff]
      have h1 := one_le_eHom_self V (cotensorV V A v a)
      rw [hom_cotensorV_eq, one_le_rightMulResiduation_iff] at h1
      exact h1
    exact hle.trans (eHom_le_map F _ a)

/-- Strictness failure in Remark 2.7 (`main.tex:702–703`): the trivial `V-Sup` homomorphism
`⊥ : BoolQuantale → BoolQuantale` fails to preserve both empty meets (`sInf ∅ = ⊤`) and
cotensors `⊥ ▷ ⊥ = ⊤`. -/
theorem vsup_hom_not_preserve_cotensor :
    let _ := quantaleModuleSelf BoolQuantale
    ∃ f : QuantaleModuleHom BoolQuantale BoolQuantale BoolQuantale,
      f (QuantaleModule.cotensor BoolQuantale ⊥ ⊥) ≠
        QuantaleModule.cotensor BoolQuantale ⊥ (f ⊥) ∧
      f (sInf ∅) ≠ sInf (f '' (∅ : Set BoolQuantale)) := by
  let _ := quantaleModuleSelf BoolQuantale
  let f : QuantaleModuleHom BoolQuantale BoolQuantale BoolQuantale :=
    { toFun := fun _ ↦ ⊥
      map_sSup' := fun _ ↦ (bot_unique (sSup_le (by rintro _ ⟨_, _, rfl⟩; exact le_rfl))).symm
      map_tensor' := fun _ _ ↦ (QuantaleModule.tensor_bot _).symm }
  refine ⟨f, ?_, ?_⟩
  · simp only [QuantaleModule.bot_cotensor, ne_eq]
    intro hbot
    have h := congrArg (MultiplicativeLattice.OfFrame.orderIso (L := Bool)) hbot
    cases h
  · simp only [sInf_empty, Set.image_empty, ne_eq]
    intro hbot
    have h := congrArg (MultiplicativeLattice.OfFrame.orderIso (L := Bool)) hbot
    cases h

end DualAdjunctionAndLaxPreservation

section SemilinearAssumptions

/-- **Remark 3.6(2) (`main.tex:925–926`)**: any commutative unital quantale `V` admitting an
injective lattice-and-residuation embedding into a product of finite linearly ordered quantales
(in particular every finite semilinear commutative residuated lattice / MTL-algebra) satisfies
Assumptions (1) and (2). -/
theorem subdirect_chain_assumptions {V : Type v} [CommMonoid V] [CompleteLattice V]
    {ι : Type u} (C : ι → Type u₁) [∀ i, CommMonoid (C i)]
    [∀ i, CompleteLinearOrder (C i)] [∀ i, IsQuantale (C i)] [∀ i, Finite (C i)]
    (φ : V → ∀ i, C i) (hinj : Function.Injective φ)
    (hsSup : ∀ (S : Set V) (i : ι), φ (sSup S) i = ⨆ x ∈ S, φ x i)
    (hsInf : ∀ (S : Set V) (i : ι), φ (sInf S) i = ⨅ x ∈ S, φ x i)
    (hres : ∀ (v w : V) (i : ι), φ (v ⇨ᵣ w) i = φ v i ⇨ᵣ φ w i) :
    Nonempty (CompletelyDistribLattice.MinimalAxioms V) ∧
      ∀ (v : V) (S : Set V), S.Nonempty → v ⇨ᵣ sSup S = ⨆ w ∈ S, v ⇨ᵣ w := by
  have hpi_cd : Nonempty (CompletelyDistribLattice.MinimalAxioms (∀ i : ι, C i)) := by
    refine ⟨⟨fun {α κ} f ↦ funext fun i ↦ ?_⟩⟩
    have hci : Nonempty (CompletelyDistribLattice.MinimalAxioms (C i)) :=
      ⟨@CompletelyDistribLattice.MinimalAxioms.of (C i) _⟩
    simp only [iInf_apply, iSup_apply]
    exact completelyDistrib_iInf_iSup_eq hci (fun a b ↦ f a b i)
  obtain ⟨axPi⟩ := hpi_cd
  refine ⟨⟨Function.Injective.completelyDistribLatticeMinimalAxioms axPi φ hinj
    (fun S ↦ funext fun i ↦ by simpa only [iSup_apply] using hsSup S i)
    (fun S ↦ funext fun i ↦ by simpa only [iInf_apply] using hsInf S i)⟩,
    fun v S hS ↦ hinj (funext fun i ↦ ?_)⟩
  have hchain : ∀ (a : C i) (T : Set (C i)), T.Nonempty →
      a ⇨ᵣ sSup T = ⨆ b ∈ T, a ⇨ᵣ b := fun a T hT ↦ by
    let _ := Classical.propDecidable
    let _ : Fintype (C i) := Fintype.ofFinite (C i)
    have hne : T.toFinset.Nonempty := Set.toFinset_nonempty.mpr hT
    have hex : ∀ s : Finset (C i), s.Nonempty → ∃ m ∈ s, ∀ x ∈ s, x ≤ m := by
      intro s hs
      induction s using Finset.induction with
      | empty => exact absurd hs Finset.not_nonempty_empty
      | @insert x s _ ih =>
        by_cases hse : s.Nonempty
        · obtain ⟨m, hm, hmax⟩ := ih hse
          rcases le_total x m with hxm | hmx
          · exact ⟨m, Finset.mem_insert_of_mem hm, fun y hy ↦ by
              rcases Finset.mem_insert.mp hy with rfl | hys
              · exact hxm
              · exact hmax y hys⟩
          · exact ⟨x, Finset.mem_insert_self x s, fun y hy ↦ by
              rcases Finset.mem_insert.mp hy with rfl | hys
              · exact le_rfl
              · exact (hmax y hys).trans hmx⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hse
          subst hse
          exact ⟨x, Finset.mem_insert_self x ∅, fun y hy ↦ by rw [Finset.mem_singleton.mp hy]⟩
    obtain ⟨m, hm_fin, hmax⟩ := hex T.toFinset hne
    have hmT : m ∈ T := Set.mem_toFinset.mp hm_fin
    have hsup : sSup T = m :=
      le_antisymm (sSup_le fun x hx ↦ hmax x (Set.mem_toFinset.mpr hx)) (le_sSup hmT)
    rw [hsup]
    exact le_antisymm (le_iSup₂_of_le m hmT le_rfl)
      (iSup₂_le fun b hb ↦ rightMulResiduation_mono_right a (hmax b (Set.mem_toFinset.mpr hb)))
  have hL : φ (v ⇨ᵣ sSup S) i = φ v i ⇨ᵣ sSup (Set.range fun w : S ↦ φ w.1 i) := by
    rw [hres, hsSup S i]
    congr 1
    apply le_antisymm
    · refine iSup₂_le fun w hw ↦ ?_
      exact le_sSup ⟨⟨w, hw⟩, rfl⟩
    · refine sSup_le ?_
      rintro _ ⟨⟨w, hw⟩, rfl⟩
      exact le_iSup₂_of_le w hw le_rfl
  have hR : φ (⨆ w ∈ S, v ⇨ᵣ w) i = ⨆ x ∈ (Set.range fun w : S ↦ φ w.1 i), φ v i ⇨ᵣ x := by
    rw [← sSup_image, hsSup ((fun w : V ↦ v ⇨ᵣ w) '' S) i]
    apply le_antisymm
    · refine iSup₂_le ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [hres]
      exact le_iSup₂_of_le (φ w i) ⟨⟨w, hw⟩, rfl⟩ le_rfl
    · refine iSup₂_le ?_
      rintro _ ⟨⟨w, hw⟩, rfl⟩
      rw [← hres]
      exact le_iSup₂_of_le (v ⇨ᵣ w) ⟨w, hw, rfl⟩ le_rfl
  obtain ⟨w₀, hw₀⟩ := hS
  have hTne : (Set.range fun w : S ↦ φ w.1 i).Nonempty := ⟨φ w₀ i, ⟨⟨w₀, hw₀⟩, rfl⟩⟩
  exact hL.trans ((hchain (φ v i) _ hTne).trans hR.symm)

end SemilinearAssumptions

section Eq19AndJointNonVacuity

/-- **Comparison Eq. `(19)` (`eq:Vcd-versus-Vccd`, `main.tex:1220–1240`) and constructive
inequality (`L1246–1250`)**: under Assumptions (1)–(2) on `V`, any `V`-CD `QuantaleModule V A`
simultaneously satisfies Eq. `(16)`, Eq. `(13)`, and the constructive inequality comparing the
constructive RHS of `(16)` against the choice-function RHS of `(13)`. -/
theorem eq19_comparison_of_assumptions {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] (hcdV : Nonempty (CompletelyDistribLattice.MinimalAxioms V))
    (hcotV : ∀ (v : V) (S : Set V), S.Nonempty → v ⇨ᵣ sSup S = ⨆ w ∈ S, v ⇨ᵣ w)
    {A : Type u} [CompleteLattice A] [QuantaleModule V A]
    (hcd : let _ := QuantaleModule.toEnrichedCategory V A
      let _ := QuantaleModule.toEnrichedCategory_isEnrichedCocomplete (V := V) (A := A)
      IsCompletelyDistributive V A)
    {K : Type u₁} (ψ : K → V) (G : K → A → V) :
    let _ := QuantaleModule.toEnrichedCategory V A
    ((⨅ k : K, QuantaleModule.cotensor V (ψ k) (⨆ a : A, QuantaleModule.tensor (G k a) a)) =
        ⨆ a : A, QuantaleModule.tensor
          (⨅ k : K, ψ k ⇨ᵣ ⨆ b : A, G k b * (a ⟶[V] b)) a) ∧
      ((⨅ k : K, QuantaleModule.cotensor V (ψ k) (⨆ a : A, QuantaleModule.tensor (G k a) a)) =
        ⨆ f : K → A, ⨅ k : K,
          QuantaleModule.cotensor V (ψ k) (QuantaleModule.tensor (G k (f k)) (f k))) ∧
      ((⨆ a : A, QuantaleModule.tensor
          (⨅ k : K, ψ k ⇨ᵣ (downClosure V (G k)).obj (op a)) a) ≤
        ⨆ f : K → A, ⨅ k : K,
          QuantaleModule.cotensor V (ψ k) (QuantaleModule.tensor (G k (f k)) (f k))) := by
  let _ := QuantaleModule.toEnrichedCategory V A
  have h16 := (eq_ccd1_and_eq_ccd2_of_isCompletelyDistributive hcd ψ G).2
  have h13 := equationalCD_of_quantaleModule hcdV hcotV hcd ψ G
  have hineq :
      (⨆ a : A, QuantaleModule.tensor (⨅ k : K, ψ k ⇨ᵣ (downClosure V (G k)).obj (op a)) a) ≤
        ⨆ f : K → A, ⨅ k : K,
          QuantaleModule.cotensor V (ψ k) (QuantaleModule.tensor (G k (f k)) (f k)) := by
    simp_rw [downClosure_obj]
    exact h16.trans_le h13.le
  exact ⟨h16.symm, h13, hineq⟩

/-- **Constructive vs. non-constructive inequality (`main.tex:1246–1250`)** directly on any
skeletal `V`-completely distributive category `A` over a quantale `V` satisfying Assumptions
(1)–(2). -/
theorem vcdConstructiveInequality_of_isCompletelyDistributive {V : Type v} [CommMonoid V]
    [CompleteLattice V] [IsQuantale V]
    (hcdV : Nonempty (CompletelyDistribLattice.MinimalAxioms V))
    (hcotV : ∀ (v : V) (S : Set V), S.Nonempty → v ⇨ᵣ sSup S = ⨆ w ∈ S, v ⇨ᵣ w)
    {A : Type u} [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (hA : Skeletal (ForgetEnrichment V A)) (hcdA : IsCompletelyDistributive V A)
    {K : Type u₁} (ψ : K → V) (G : K → A → V) :
    let _ := completeLatticeOfEnrichedCocomplete V A hA
    (⨆ a : A, tensorV V A (⨅ k : K, ψ k ⇨ᵣ (downClosure V (G k)).obj (op a)) a) ≤
      ⨆ f : K → A, ⨅ k : K, cotensorV V A (ψ k) (tensorV V A (G k (f k)) (f k)) := by
  let _ := completeLatticeOfEnrichedCocomplete V A hA
  have h13 := equationalCD_of_isCompletelyDistributive hcdV hcotV hA hcdA ψ G
  refine le_trans ?_ h13.le
  refine iSup_le fun a ↦ ?_
  calc
    tensorV V A (⨅ k : K, ψ k ⇨ᵣ (downClosure V (G k)).obj (op a)) a
        = tensorV V A (⨅ k : K, ψ k ⇨ᵣ ⨆ b : A, G k b * (a ⟶[V] b)) a := by
          simp_rw [downClosure_obj]
    _ ≤ ⨅ k : K, cotensorV V A (ψ k) (tensorV V A (⨆ b : A, G k b * (a ⟶[V] b)) a) := by
          refine le_iInf fun k ↦ ?_
          change 1 ≤ (tensorV V A (⨅ j : K, ψ j ⇨ᵣ ⨆ b : A, G j b * (a ⟶[V] b)) a ⟶[V]
            cotensorV V A (ψ k) (tensorV V A (⨆ b : A, G k b * (a ⟶[V] b)) a))
          rw [tensorV_hom_eq, hom_cotensorV_eq, one_le_rightMulResiduation_iff,
            Quantale.le_rightMulResiduation_iff]
          calc
            ψ k * (⨅ j : K, ψ j ⇨ᵣ ⨆ b : A, G j b * (a ⟶[V] b))
                ≤ ψ k * (ψ k ⇨ᵣ ⨆ b : A, G k b * (a ⟶[V] b)) :=
                  mul_le_mul_right (iInf_le _ k) _
            _ ≤ ⨆ b : A, G k b * (a ⟶[V] b) := mul_rightMulResiduation_le _ _
            _ ≤ (a ⟶[V] tensorV V A (⨆ b : A, G k b * (a ⟶[V] b)) a) := by
                have h1 : 1 ≤ (tensorV V A (⨆ b : A, G k b * (a ⟶[V] b)) a ⟶[V]
                    tensorV V A (⨆ b : A, G k b * (a ⟶[V] b)) a) := one_le_eHom_self V _
                rw [tensorV_hom_eq, one_le_rightMulResiduation_iff] at h1
                exact h1
    _ = ⨅ k : K, cotensorV V A (ψ k) (⨆ b : A, tensorV V A (G k b) (tensorV V A (a ⟶[V] b) a)) := by
          let qm := IsEnrichedCocomplete.toQuantaleModule A hA
          have hten_iSup : ∀ (v : A → V) (x : A),
              tensorV V A (⨆ b, v b) x = ⨆ b, tensorV V A (v b) x := fun v x ↦
            @QuantaleModule.iSup_tensor V _ _ _ A _ qm A v x
          have hmul : ∀ (v w : V) (x : A),
              tensorV V A (v * w) x = tensorV V A v (tensorV V A w x) := qm.mul_tensor
          refine iInf_congr fun k ↦ congrArg (cotensorV V A (ψ k)) ?_
          rw [hten_iSup (fun b ↦ G k b * (a ⟶[V] b)) a]
          exact iSup_congr fun b ↦ hmul (G k b) (a ⟶[V] b) a
    _ ≤ ⨅ k : K, cotensorV V A (ψ k) (⨆ b : A, tensorV V A (G k b) b) := by
          let qm := IsEnrichedCocomplete.toQuantaleModule A hA
          have hten_mono : ∀ (v : V) {x y : A}, x ≤ y → tensorV V A v x ≤ tensorV V A v y :=
            @QuantaleModule.tensor_mono_right V _ _ _ A _ qm
          have hcot_mono : ∀ (v : V) {x y : A}, x ≤ y → cotensorV V A v x ≤ cotensorV V A v y := by
            intro v x y hxy
            change 1 ≤ (cotensorV V A v x ⟶[V] cotensorV V A v y)
            have hle : tensorV V A v (cotensorV V A v x) ≤ x := by
              change 1 ≤ (tensorV V A v (cotensorV V A v x) ⟶[V] x)
              rw [tensorV_hom_eq, one_le_rightMulResiduation_iff]
              have h1 := one_le_eHom_self V (cotensorV V A v x)
              rw [hom_cotensorV_eq, one_le_rightMulResiduation_iff] at h1
              exact h1
            have hle' : 1 ≤ (tensorV V A v (cotensorV V A v x) ⟶[V] y) := hle.trans hxy
            exact (tensorV_le_iff_le_cotensorV v _ _).mp hle'
          have hhom_ten : ∀ b : A, tensorV V A (a ⟶[V] b) a ≤ b := by
            intro b
            change 1 ≤ (tensorV V A (a ⟶[V] b) a ⟶[V] b)
            rw [tensorV_hom_eq]; exact rightMulResiduation_self _
          refine iInf_mono fun k ↦
            hcot_mono (ψ k) (iSup_mono fun b ↦ hten_mono (G k b) (hhom_ten b))

/-- Joint non-vacuity check on `Lukasiewicz3` with non-trivial `V`-CD category `Downset
Lukasiewicz3 (DiscreteV Bool)`: all hypotheses of Theorem 3.7 hold simultaneously and
Eq. `(13)` is verified. -/
theorem lukasiewicz3_joint_nonvacuity {K : Type u₁} (ψ : K → Lukasiewicz3)
    (G : K → Downset Lukasiewicz3 (DiscreteV Bool) → Lukasiewicz3) :
    let A := Downset Lukasiewicz3 (DiscreteV Bool)
    let _ := completeLatticeOfEnrichedCocomplete Lukasiewicz3 A
      (downset_skeletal Lukasiewicz3 (DiscreteV Bool))
    (⨅ k : K, cotensorV Lukasiewicz3 A (ψ k) (⨆ a : A, tensorV Lukasiewicz3 A (G k a) a)) =
      ⨆ f : K → A, ⨅ k : K,
        cotensorV Lukasiewicz3 A (ψ k) (tensorV Lukasiewicz3 A (G k (f k)) (f k)) :=
  equationalCD_of_isCompletelyDistributive lukasiewicz3_assumptions.1
    lukasiewicz3_assumptions.2 (downset_skeletal Lukasiewicz3 (DiscreteV Bool))
    (isCompletelyDistributive_downset Lukasiewicz3 (DiscreteV Bool)) ψ G

/-- Joint non-vacuity check on `LawvereQuantale` with non-trivial `V`-CD category
`EnrichedFunctor LawvereQuantale (DiscreteV Bool) LawvereQuantale` (metric-valued presheaves). -/
theorem lawvereQuantale_joint_nonvacuity {K : Type u₁} (ψ : K → LawvereQuantale)
    (G : K → EnrichedFunctor LawvereQuantale (DiscreteV Bool) LawvereQuantale → LawvereQuantale) :
    let A := EnrichedFunctor LawvereQuantale (DiscreteV Bool) LawvereQuantale
    let _ := completeLatticeOfEnrichedCocomplete LawvereQuantale A
      (skeletal_forgetEnrichment_enrichedFunctor (V := LawvereQuantale)
        skeletal_forgetEnrichment_self)
    (⨅ k : K, cotensorV LawvereQuantale A (ψ k) (⨆ a : A, tensorV LawvereQuantale A (G k a) a)) =
      ⨆ f : K → A, ⨅ k : K,
        cotensorV LawvereQuantale A (ψ k) (tensorV LawvereQuantale A (G k (f k)) (f k)) :=
  equationalCD_of_isCompletelyDistributive lawvereQuantale_assumptions.1
    lawvereQuantale_assumptions.2
    (skeletal_forgetEnrichment_enrichedFunctor (V := LawvereQuantale)
      skeletal_forgetEnrichment_self)
    (isCompletelyDistributive_discretePower LawvereQuantale Bool) ψ G

end Eq19AndJointNonVacuity

private lemma iInf_fin_two {α : Type*} [CompleteLattice α] (f : Fin 2 → α) :
    (⨅ k : Fin 2, f k) = f 0 ⊓ f 1 := by
  refine le_antisymm (le_inf (iInf_le f 0) (iInf_le f 1)) (le_iInf fun k ↦ ?_)
  fin_cases k
  · exact inf_le_left
  · exact inf_le_right

section Example311M3

/-- Weight `ψ(0) = ψ(1) = e` (`1 = ⟨.b⟩`) in Example 3.11 (`main.tex:1262`). -/
def ex311M3Weight (_ : Fin 2) : QuantaleM3 := 1

private lemma ex311M3Weight_eq (k : Fin 2) : ex311M3Weight k = 1 := rfl

/-- `K`-indexed family `G` of `M₃`-subsets in Example 3.11 (`main.tex:1263–1270`):
`G(0)(e) = e`, `G(1)(a) = G(1)(b) = e`, and `⊥` otherwise. -/
def ex311M3Subset : Fin 2 → QuantaleM3 → QuantaleM3
  | 0, x => if x.val = .b then 1 else ⊥
  | 1, x => if x.val = .a ∨ x.val = .c then 1 else ⊥

private lemma ex311M3Subset_0 (x : DiamondM3) :
    ex311M3Subset 0 ⟨x⟩ = if x = .b then ⟨.b⟩ else ⟨.bot⟩ := by
  cases x <;> rfl

private lemma ex311M3Subset_1 (x : DiamondM3) :
    ex311M3Subset 1 ⟨x⟩ = if x = .a ∨ x = .c then ⟨.b⟩ else ⟨.bot⟩ := by
  cases x <;> rfl

private lemma ex311M3_iSup_G0 :
    (⨆ x : QuantaleM3, ex311M3Subset 0 x * x) = ⟨.b⟩ := by
  apply le_antisymm
  · refine iSup_le fun ⟨x⟩ ↦ ?_
    cases x <;>
      simp only [ex311M3Subset_0, QuantaleM3.mul_table, QuantaleM3.le_iff] <;>
      decide
  · refine le_iSup_of_le ⟨.b⟩ ?_
    simp only [ex311M3Subset_0, ↓reduceIte, QuantaleM3.mul_table, le_rfl]

private lemma ex311M3_iSup_G1 :
    (⨆ x : QuantaleM3, ex311M3Subset 1 x * x) = ⊤ := by
  apply le_antisymm le_top
  refine le_trans ?_ (sup_le (le_iSup (fun x ↦ ex311M3Subset 1 x * x) ⟨.a⟩)
    (le_iSup (fun x ↦ ex311M3Subset 1 x * x) ⟨.c⟩))
  simp only [ex311M3Subset_1, QuantaleM3.mul_table, QuantaleM3.sup_eq, QuantaleM3.top_eq,
    QuantaleM3.le_iff]
  decide

private lemma ex311M3_lhs_eq :
    (⨅ k : Fin 2, ex311M3Weight k ⇨ᵣ (⨆ x : QuantaleM3, ex311M3Subset k x * x)) = ⟨.b⟩ := by
  rw [iInf_fin_two, ex311M3_iSup_G0, ex311M3_iSup_G1]
  simp_rw [ex311M3Weight_eq, Quantale.one_rightMulResiduation]
  rw [QuantaleM3.top_eq, QuantaleM3.inf_eq]
  ext; decide

private lemma ex311M3_rhs_eq :
    (⨆ f : Fin 2 → QuantaleM3, ⨅ k : Fin 2,
        ex311M3Weight k ⇨ᵣ (ex311M3Subset k (f k) * f k)) = ⊥ := by
  refine le_bot_iff.mp (iSup_le fun f ↦ ?_)
  rw [iInf_fin_two]
  simp_rw [ex311M3Weight_eq, Quantale.one_rightMulResiduation]
  rcases h0 : f 0 with ⟨x0⟩
  rcases h1 : f 1 with ⟨x1⟩
  cases x0 <;> cases x1 <;>
    simp only [ex311M3Subset_0, ex311M3Subset_1, QuantaleM3.bot_eq, QuantaleM3.mul_table,
      QuantaleM3.inf_eq, QuantaleM3.le_iff] <;>
    decide

/-- **Example 3.11 (`main.tex:1257`) on `M₃`**: `QuantaleM3` satisfies constructive Eq. `(16)`
(`eq:eq-ccd2`) for every `(K, ψ, G)`. -/
theorem ex311_m3_eq16 {K : Type u₁} (ψ : K → QuantaleM3) (G : K → QuantaleM3 → QuantaleM3) :
    let _ := MonoidalClosed.enrichedCategorySelf QuantaleM3
    (⨆ a : QuantaleM3,
        (⨅ k : K, ψ k ⇨ᵣ ⨆ b : QuantaleM3,
          G k b * EnrichedCategory.Hom (V := QuantaleM3) a b) * a) =
      ⨅ k : K, ψ k ⇨ᵣ ⨆ a : QuantaleM3, G k a * a := by
  let _ := MonoidalClosed.enrichedCategorySelf QuantaleM3
  let _ := quantaleModuleSelf QuantaleM3
  have hcd_qm :
      let _ := QuantaleModule.toEnrichedCategory QuantaleM3 QuantaleM3
      let _ := QuantaleModule.toEnrichedCategory_isEnrichedCocomplete
        (V := QuantaleM3) (A := QuantaleM3)
      IsCompletelyDistributive QuantaleM3 QuantaleM3 :=
    @isCompletelyDistributive_of_homEquiv QuantaleM3 _ _ _ _
      (@QuantaleModule.toEnrichedCategory QuantaleM3 _ _ _ QuantaleM3 _
        (quantaleModuleSelf QuantaleM3))
      (@QuantaleModule.toEnrichedCategory_isEnrichedCocomplete QuantaleM3 _ _ _ QuantaleM3 _
        (quantaleModuleSelf QuantaleM3))
      QuantaleM3 (MonoidalClosed.enrichedCategorySelf QuantaleM3) instIsEnrichedCocompleteSelf
      (Equiv.refl QuantaleM3)
      (fun a₁ a₂ ↦ by
        rw [QuantaleModule.toEnrichedCategory_hom, quantaleModuleSelf_hom,
          self_hom_eq_rightMulResiduation]; rfl)
      (isCompletelyDistributive_self QuantaleM3)
  have h16 := (eq_ccd1_and_eq_ccd2_of_isCompletelyDistributive (V := QuantaleM3)
    (A := QuantaleM3) hcd_qm ψ G).2
  simp_rw [quantaleModuleSelf_tensor, quantaleModuleSelf_cotensor] at h16
  refine Eq.trans ?_ h16
  congr 1
  funext a
  refine congrArg (· * a) ?_
  refine iInf_congr fun k ↦ congrArg (ψ k ⇨ᵣ ·) (iSup_congr fun b ↦ ?_)
  rw [QuantaleModule.toEnrichedCategory_hom, quantaleModuleSelf_hom,
    self_hom_eq_rightMulResiduation]

/-- **Example 3.11 (`main.tex:1254–1257`)**: `QuantaleM3` fails BOTH Assumption (1) (lattice
complete distributivity) and Assumption (2) (cotensor preservation of nonempty joins:
`a ▷ (e ⊔ b) = ⊤ ≠ b = (a ▷ e) ⊔ (a ▷ b)`). -/
theorem ex311_m3_not_assumptions :
    ¬ Nonempty (CompletelyDistribLattice.MinimalAxioms QuantaleM3) ∧
      ∃ (v : QuantaleM3) (S : Set QuantaleM3),
        S.Nonempty ∧ v ⇨ᵣ sSup S ≠ ⨆ w ∈ S, v ⇨ᵣ w := by
  refine ⟨fun ⟨minAx⟩ ↦ QuantaleM3.not_isDistribLattice ?_, ⟨⟨.a⟩, {⟨.b⟩, ⟨.c⟩}, ?_, ?_⟩⟩
  · let cdl := CompletelyDistribLattice.ofMinimalAxioms minAx
    exact @IsDistribLattice.of_inf_sup_le QuantaleM3 _ fun a b c ↦
      (@_root_.inf_sup_left QuantaleM3 cdl.toDistribLattice a b c).le
  · exact ⟨⟨.b⟩, Or.inl rfl⟩
  · have hsup : sSup ({⟨.b⟩, ⟨.c⟩} : Set QuantaleM3) = ⊤ := by
      rw [sSup_pair, QuantaleM3.sup_eq, QuantaleM3.top_eq, QuantaleM3.ext_iff]
      decide
    have hiSup : (⨆ w ∈ ({⟨.b⟩, ⟨.c⟩} : Set QuantaleM3), (⟨.a⟩ : QuantaleM3) ⇨ᵣ w) = ⟨.c⟩ := by
      rw [← sSup_image, Set.image_pair, sSup_pair, QuantaleM3.rightMulResiduation_table,
        QuantaleM3.rightMulResiduation_table, QuantaleM3.sup_eq, QuantaleM3.ext_iff]
      decide
    rw [hsup, hiSup, QuantaleM3.top_eq, QuantaleM3.rightMulResiduation_table, ne_eq,
      QuantaleM3.ext_iff]
    decide

/-- Exact formula `G(0)^↓(x) = [x, e]` and `G(1)^↓(x) = [x, a] ⊔ [x, b]` together with the full
`5`-row tables in `main.tex:1300–1326`. -/
theorem ex311_m3_downClosure_tables :
    let _ := MonoidalClosed.enrichedCategorySelf QuantaleM3
    let φ0 := downClosure QuantaleM3 (ex311M3Subset 0)
    let φ1 := downClosure QuantaleM3 (ex311M3Subset 1)
    (∀ x : QuantaleM3, φ0.obj (op x) = x ⇨ᵣ ⟨.b⟩) ∧
      (φ0.obj (op ⟨.bot⟩) = ⊤ ∧ φ0.obj (op ⟨.a⟩) = ⟨.c⟩ ∧ φ0.obj (op ⟨.b⟩) = ⟨.b⟩ ∧
        φ0.obj (op ⟨.c⟩) = ⟨.a⟩ ∧ φ0.obj (op ⟨.top⟩) = ⊥) ∧
      (∀ x : QuantaleM3, φ1.obj (op x) = (x ⇨ᵣ ⟨.a⟩) ⊔ (x ⇨ᵣ ⟨.c⟩)) ∧
      (∀ x : QuantaleM3, φ1.obj (op x) = ⊤) ∧
      (φ1.obj (op ⟨.b⟩) = (⟨.b⟩ ⇨ᵣ ⟨.a⟩) ⊔ (⟨.b⟩ ⇨ᵣ ⟨.c⟩) ∧
        φ1.obj (op (⊤ : QuantaleM3)) =
          ((⊤ : QuantaleM3) ⇨ᵣ ⟨.a⟩) ⊔ ((⊤ : QuantaleM3) ⇨ᵣ ⟨.c⟩)) := by
  let _ := MonoidalClosed.enrichedCategorySelf QuantaleM3
  have h0 : ∀ x : QuantaleM3,
      (downClosure QuantaleM3 (ex311M3Subset 0)).obj (op x) = x ⇨ᵣ ⟨.b⟩ := by
    intro x
    rw [downClosure_obj, unop_op]
    simp_rw [self_hom_eq_rightMulResiduation]
    apply le_antisymm
    · refine iSup_le fun ⟨y⟩ ↦ ?_
      cases y
      · simp [ex311M3Subset, Quantale.bot_mul]
      · simp [ex311M3Subset, Quantale.bot_mul]
      · simp [ex311M3Subset, one_mul]
      · simp [ex311M3Subset, Quantale.bot_mul]
      · simp [ex311M3Subset, Quantale.bot_mul]
    · refine le_iSup_of_le ⟨.b⟩ ?_
      change x ⇨ᵣ ⟨.b⟩ ≤ ex311M3Subset 0 ⟨.b⟩ * (x ⇨ᵣ ⟨.b⟩)
      simp [ex311M3Subset, one_mul]
  have h1 : ∀ x : QuantaleM3,
      (downClosure QuantaleM3 (ex311M3Subset 1)).obj (op x) = (x ⇨ᵣ ⟨.a⟩) ⊔ (x ⇨ᵣ ⟨.c⟩) := by
    intro x
    rw [downClosure_obj, unop_op]
    simp_rw [self_hom_eq_rightMulResiduation]
    apply le_antisymm
    · refine iSup_le fun ⟨y⟩ ↦ ?_
      cases y
      · simp [ex311M3Subset, Quantale.bot_mul]
      · simp [ex311M3Subset, one_mul, le_sup_left]
      · simp [ex311M3Subset, Quantale.bot_mul]
      · simp [ex311M3Subset, one_mul, le_sup_right]
      · simp [ex311M3Subset, Quantale.bot_mul]
    · refine sup_le (le_iSup_of_le ⟨.a⟩ ?_) (le_iSup_of_le ⟨.c⟩ ?_)
      · change x ⇨ᵣ ⟨.a⟩ ≤ ex311M3Subset 1 ⟨.a⟩ * (x ⇨ᵣ ⟨.a⟩)
        simp [ex311M3Subset, one_mul]
      · change x ⇨ᵣ ⟨.c⟩ ≤ ex311M3Subset 1 ⟨.c⟩ * (x ⇨ᵣ ⟨.c⟩)
        simp [ex311M3Subset, one_mul]
  have h1_top : ∀ x : QuantaleM3, (downClosure QuantaleM3 (ex311M3Subset 1)).obj (op x) = ⊤ := by
    intro ⟨x⟩
    rw [h1, QuantaleM3.rightMulResiduation_table, QuantaleM3.rightMulResiduation_table,
      QuantaleM3.sup_eq, QuantaleM3.top_eq, QuantaleM3.ext_iff]
    cases x <;> decide
  refine ⟨h0, ⟨?_, ?_, ?_, ?_, ?_⟩, h1, h1_top, h1 ⟨.b⟩, h1 ⊤⟩
  · rw [h0, QuantaleM3.rightMulResiduation_table, QuantaleM3.top_eq]
  · rw [h0, QuantaleM3.rightMulResiduation_table]
  · rw [h0, QuantaleM3.rightMulResiduation_table]
  · rw [h0, QuantaleM3.rightMulResiduation_table]
  · rw [h0, QuantaleM3.rightMulResiduation_table, QuantaleM3.bot_eq]

/-- **Example 3.11 (`main.tex:1257–1275`) on `M₃`**: Eq. `(13)` (`eq:V-eq-ccd`) fails for
`ex311M3Weight`, `ex311M3Subset` (since `e ⊓ (a ⊔ b) = e ≠ ⊥ = (e ⊓ a) ⊔ (e ⊓ b)`). -/
theorem ex311_m3_not_equationalCD :
    (⨅ k : Fin 2, ex311M3Weight k ⇨ᵣ (⨆ x : QuantaleM3, ex311M3Subset k x * x)) ≠
      ⨆ f : Fin 2 → QuantaleM3, ⨅ k : Fin 2,
        ex311M3Weight k ⇨ᵣ (ex311M3Subset k (f k) * f k) := by
  rw [ex311M3_lhs_eq, ex311M3_rhs_eq, QuantaleM3.bot_eq, ne_eq, QuantaleM3.ext_iff]
  decide

/-- **Example 3.11 (`main.tex:1251–1328`) on `M₃`**: the constructive inequality `(L1246–1250)`
fails strictly (`¬ (LHS ≤ RHS)`), since LHS evaluates to `e = ⟨.b⟩` while RHS evaluates to `⊥`. -/
theorem ex311_m3_not_constructiveIneq :
    let _ := MonoidalClosed.enrichedCategorySelf QuantaleM3
    ¬ ((⨆ x : QuantaleM3,
          (⨅ k : Fin 2, ex311M3Weight k ⇨ᵣ
            (downClosure QuantaleM3 (ex311M3Subset k)).obj (op x)) * x) ≤
        ⨆ f : Fin 2 → QuantaleM3, ⨅ k : Fin 2,
          ex311M3Weight k ⇨ᵣ (ex311M3Subset k (f k) * f k)) := by
  dsimp only
  intro hle
  let _ := MonoidalClosed.enrichedCategorySelf QuantaleM3
  have hL :
      (⨆ x : QuantaleM3,
          (⨅ k : Fin 2, ex311M3Weight k ⇨ᵣ
            (downClosure QuantaleM3 (ex311M3Subset k)).obj (op x)) * x) = ⟨.b⟩ := by
    have h0 := ex311_m3_downClosure_tables.1
    have h1 := ex311_m3_downClosure_tables.2.2.2.1
    calc
      (⨆ x : QuantaleM3,
          (⨅ k : Fin 2, ex311M3Weight k ⇨ᵣ
            (downClosure QuantaleM3 (ex311M3Subset k)).obj (op x)) * x)
          = ⨆ x : QuantaleM3, ((ex311M3Weight 0 ⇨ᵣ (x ⇨ᵣ ⟨.b⟩)) ⊓
              (ex311M3Weight 1 ⇨ᵣ ⊤)) * x := by
            refine iSup_congr fun x ↦ congrArg (· * x) ?_
            rw [iInf_fin_two, h0 x, h1 x]
      _ = ⨆ x : QuantaleM3, (x ⇨ᵣ ⟨.b⟩) * x := by
            refine iSup_congr fun x ↦ congrArg (· * x) ?_
            simp_rw [ex311M3Weight_eq, Quantale.one_rightMulResiduation, inf_top_eq]
      _ = ⟨.b⟩ := by
            apply le_antisymm
            · refine iSup_le fun ⟨x⟩ ↦ ?_
              rw [QuantaleM3.rightMulResiduation_table]
              cases x <;> simp only [QuantaleM3.mul_table, QuantaleM3.le_iff] <;> decide
            · refine le_iSup_of_le ⟨.b⟩ ?_
              rw [QuantaleM3.rightMulResiduation_table, QuantaleM3.mul_table, QuantaleM3.le_iff]
  rw [hL, ex311M3_rhs_eq, QuantaleM3.bot_eq, QuantaleM3.le_iff] at hle
  exact absurd hle (by decide)

end Example311M3

section Example311N5

private local instance instDecidableLEPentagonN5 :
    DecidableRel ((· ≤ ·) : PentagonN5 → PentagonN5 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (PentagonN5.supFun x y = y))

/-- Weight `ψ(0) = ψ(1) = e` (`1 = ⟨.c⟩`) on `QuantaleN5` (`main.tex:1255–1257`). -/
def ex311N5Weight (_ : Fin 2) : QuantaleN5 := 1

private lemma ex311N5Weight_eq (k : Fin 2) : ex311N5Weight k = 1 := rfl

/-- `K`-indexed family of `N₅`-subsets refuting Eq. `(13)` and `(L1246–1250)` on `QuantaleN5`
(`main.tex:1255–1257`): `G(0)(b) = e`, `G(1)(a) = G(1)(e) = e`, and `⊥` otherwise. -/
def ex311N5Subset : Fin 2 → QuantaleN5 → QuantaleN5
  | 0, x => if x.val = .b then 1 else ⊥
  | 1, x => if x.val = .a ∨ x.val = .c then 1 else ⊥

private lemma ex311N5Subset_0 (x : PentagonN5) :
    ex311N5Subset 0 ⟨x⟩ = if x = .b then ⟨.c⟩ else ⟨.bot⟩ := by
  cases x <;> rfl

private lemma ex311N5Subset_1 (x : PentagonN5) :
    ex311N5Subset 1 ⟨x⟩ = if x = .a ∨ x = .c then ⟨.c⟩ else ⟨.bot⟩ := by
  cases x <;> rfl

private lemma ex311N5_iSup_G0 :
    (⨆ x : QuantaleN5, ex311N5Subset 0 x * x) = ⟨.b⟩ := by
  apply le_antisymm
  · refine iSup_le fun ⟨x⟩ ↦ ?_
    cases x <;>
      simp only [ex311N5Subset_0, QuantaleN5.mul_table, QuantaleN5.le_iff] <;>
      decide
  · refine le_iSup_of_le ⟨.b⟩ ?_
    simp only [ex311N5Subset_0, ↓reduceIte, QuantaleN5.mul_table, le_rfl]

private lemma ex311N5_iSup_G1 :
    (⨆ x : QuantaleN5, ex311N5Subset 1 x * x) = ⊤ := by
  apply le_antisymm le_top
  refine le_trans ?_ (sup_le (le_iSup (fun x ↦ ex311N5Subset 1 x * x) ⟨.a⟩)
    (le_iSup (fun x ↦ ex311N5Subset 1 x * x) ⟨.c⟩))
  simp only [ex311N5Subset_1, QuantaleN5.mul_table, QuantaleN5.sup_eq, QuantaleN5.top_eq,
    QuantaleN5.le_iff]
  decide

private lemma ex311N5_lhs_eq :
    (⨅ k : Fin 2, ex311N5Weight k ⇨ᵣ (⨆ x : QuantaleN5, ex311N5Subset k x * x)) = ⟨.b⟩ := by
  rw [iInf_fin_two, ex311N5_iSup_G0, ex311N5_iSup_G1]
  simp_rw [ex311N5Weight_eq, Quantale.one_rightMulResiduation]
  rw [QuantaleN5.top_eq, QuantaleN5.inf_eq]
  ext; decide

private lemma ex311N5_rhs_eq :
    (⨆ f : Fin 2 → QuantaleN5, ⨅ k : Fin 2,
        ex311N5Weight k ⇨ᵣ (ex311N5Subset k (f k) * f k)) = ⟨.a⟩ := by
  apply le_antisymm
  · refine iSup_le fun f ↦ ?_
    rw [iInf_fin_two]
    simp_rw [ex311N5Weight_eq, Quantale.one_rightMulResiduation]
    rcases h0 : f 0 with ⟨x0⟩
    rcases h1 : f 1 with ⟨x1⟩
    cases x0 <;> cases x1 <;>
      simp only [ex311N5Subset_0, ex311N5Subset_1, QuantaleN5.mul_table, QuantaleN5.inf_eq,
        QuantaleN5.le_iff] <;>
      decide
  · refine le_iSup_of_le (fun | 0 => ⟨.b⟩ | 1 => ⟨.a⟩) ?_
    rw [iInf_fin_two]
    simp_rw [ex311N5Weight_eq, Quantale.one_rightMulResiduation]
    simp only [ex311N5Subset_0, ex311N5Subset_1, QuantaleN5.mul_table, QuantaleN5.inf_eq,
      QuantaleN5.le_iff]
    decide

/-- **Example 3.11 (`main.tex:1257`) on `N₅`**: `QuantaleN5` satisfies constructive Eq. `(16)`
(`eq:eq-ccd2`) for every `(K, ψ, G)`. -/
theorem ex311_n5_eq16 {K : Type u₁} (ψ : K → QuantaleN5) (G : K → QuantaleN5 → QuantaleN5) :
    let _ := MonoidalClosed.enrichedCategorySelf QuantaleN5
    (⨆ a : QuantaleN5,
        (⨅ k : K, ψ k ⇨ᵣ ⨆ b : QuantaleN5,
          G k b * EnrichedCategory.Hom (V := QuantaleN5) a b) * a) =
      ⨅ k : K, ψ k ⇨ᵣ ⨆ a : QuantaleN5, G k a * a := by
  let _ := MonoidalClosed.enrichedCategorySelf QuantaleN5
  let _ := quantaleModuleSelf QuantaleN5
  have hcd_qm :
      let _ := QuantaleModule.toEnrichedCategory QuantaleN5 QuantaleN5
      let _ := QuantaleModule.toEnrichedCategory_isEnrichedCocomplete
        (V := QuantaleN5) (A := QuantaleN5)
      IsCompletelyDistributive QuantaleN5 QuantaleN5 :=
    @isCompletelyDistributive_of_homEquiv QuantaleN5 _ _ _ _
      (@QuantaleModule.toEnrichedCategory QuantaleN5 _ _ _ QuantaleN5 _
        (quantaleModuleSelf QuantaleN5))
      (@QuantaleModule.toEnrichedCategory_isEnrichedCocomplete QuantaleN5 _ _ _ QuantaleN5 _
        (quantaleModuleSelf QuantaleN5))
      QuantaleN5 (MonoidalClosed.enrichedCategorySelf QuantaleN5) instIsEnrichedCocompleteSelf
      (Equiv.refl QuantaleN5)
      (fun a₁ a₂ ↦ by
        rw [QuantaleModule.toEnrichedCategory_hom, quantaleModuleSelf_hom,
          self_hom_eq_rightMulResiduation]; rfl)
      (isCompletelyDistributive_self QuantaleN5)
  have h16 := (eq_ccd1_and_eq_ccd2_of_isCompletelyDistributive (V := QuantaleN5)
    (A := QuantaleN5) hcd_qm ψ G).2
  simp_rw [quantaleModuleSelf_tensor, quantaleModuleSelf_cotensor] at h16
  refine Eq.trans ?_ h16
  congr 1
  funext a
  refine congrArg (· * a) ?_
  refine iInf_congr fun k ↦ congrArg (ψ k ⇨ᵣ ·) (iSup_congr fun b ↦ ?_)
  rw [QuantaleModule.toEnrichedCategory_hom, quantaleModuleSelf_hom,
    self_hom_eq_rightMulResiduation]

/-- **Example 3.11 (`main.tex:1254–1257`)**: `QuantaleN5` fails BOTH Assumption (1) (lattice
complete distributivity) and Assumption (2) (`b ▷ (a ⊔ e) = ⊤ ≠ a = (b ▷ a) ⊔ (b ▷ e)`). -/
theorem ex311_n5_not_assumptions :
    ¬ Nonempty (CompletelyDistribLattice.MinimalAxioms QuantaleN5) ∧
      ∃ (v : QuantaleN5) (S : Set QuantaleN5),
        S.Nonempty ∧ v ⇨ᵣ sSup S ≠ ⨆ w ∈ S, v ⇨ᵣ w := by
  refine ⟨fun ⟨minAx⟩ ↦ QuantaleN5.not_isDistribLattice ?_, ⟨⟨.b⟩, {⟨.a⟩, ⟨.c⟩}, ?_, ?_⟩⟩
  · let cdl := CompletelyDistribLattice.ofMinimalAxioms minAx
    exact @IsDistribLattice.of_inf_sup_le QuantaleN5 _ fun a b c ↦
      (@_root_.inf_sup_left QuantaleN5 cdl.toDistribLattice a b c).le
  · exact ⟨⟨.a⟩, Or.inl rfl⟩
  · have hsup : sSup ({⟨.a⟩, ⟨.c⟩} : Set QuantaleN5) = ⊤ := by
      rw [sSup_pair, QuantaleN5.sup_eq, QuantaleN5.top_eq, QuantaleN5.ext_iff]
      decide
    have hiSup : (⨆ w ∈ ({⟨.a⟩, ⟨.c⟩} : Set QuantaleN5), (⟨.b⟩ : QuantaleN5) ⇨ᵣ w) = ⟨.a⟩ := by
      rw [← sSup_image, Set.image_pair, sSup_pair, QuantaleN5.rightMulResiduation_table,
        QuantaleN5.rightMulResiduation_table, QuantaleN5.sup_eq, QuantaleN5.ext_iff]
      decide
    rw [hsup, hiSup, QuantaleN5.top_eq, QuantaleN5.rightMulResiduation_table, ne_eq,
      QuantaleN5.ext_iff]
    decide

/-- **Example 3.11 (`main.tex:1257`) on `N₅`**: Eq. `(13)` (`eq:V-eq-ccd`) fails on `QuantaleN5`
(since `b ⊓ (a ⊔ e) = b ≠ a = (b ⊓ a) ⊔ (b ⊓ e)`). -/
theorem ex311_n5_not_equationalCD :
    (⨅ k : Fin 2, ex311N5Weight k ⇨ᵣ (⨆ x : QuantaleN5, ex311N5Subset k x * x)) ≠
      ⨆ f : Fin 2 → QuantaleN5, ⨅ k : Fin 2,
        ex311N5Weight k ⇨ᵣ (ex311N5Subset k (f k) * f k) := by
  rw [ex311N5_lhs_eq, ex311N5_rhs_eq, ne_eq, QuantaleN5.ext_iff]
  decide

/-- **Example 3.11 (`main.tex:1251–1257`) on `N₅`**: the constructive inequality `(L1246–1250)`
fails strictly (`¬ (LHS ≤ RHS)`), since LHS evaluates via Eq. `(16)` to `⟨.b⟩` while RHS evaluates
to `⟨.a⟩`. -/
theorem ex311_n5_not_constructiveIneq :
    let _ := MonoidalClosed.enrichedCategorySelf QuantaleN5
    ¬ ((⨆ x : QuantaleN5,
          (⨅ k : Fin 2, ex311N5Weight k ⇨ᵣ
            (downClosure QuantaleN5 (ex311N5Subset k)).obj (op x)) * x) ≤
        ⨆ f : Fin 2 → QuantaleN5, ⨅ k : Fin 2,
          ex311N5Weight k ⇨ᵣ (ex311N5Subset k (f k) * f k)) := by
  dsimp only
  intro hle
  let _ := MonoidalClosed.enrichedCategorySelf QuantaleN5
  have h16 := ex311_n5_eq16 ex311N5Weight ex311N5Subset
  have hL :
      (⨆ x : QuantaleN5,
          (⨅ k : Fin 2, ex311N5Weight k ⇨ᵣ
            (downClosure QuantaleN5 (ex311N5Subset k)).obj (op x)) * x) = ⟨.b⟩ := by
    have hL' :
        (⨆ x : QuantaleN5,
            (⨅ k : Fin 2, ex311N5Weight k ⇨ᵣ
              (⨆ b : QuantaleN5, ex311N5Subset k b *
                EnrichedCategory.Hom (V := QuantaleN5) x b)) * x) = ⟨.b⟩ := by
      exact h16.trans ex311N5_lhs_eq
    refine Eq.trans ?_ hL'
    refine iSup_congr fun x ↦ congrArg (· * x) (iInf_congr fun k ↦ congrArg (_ ⇨ᵣ ·) ?_)
    rw [downClosure_obj, unop_op]
  rw [hL, ex311N5_rhs_eq, QuantaleN5.le_iff] at hle
  exact absurd hle (by decide)

end Example311N5

end Papers.arxiv_2112_13290

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McCarthy, Kalle Mikkola, Teruji
   Thomas, "Expected utility theory on mixture spaces without the completeness axiom",
   arXiv:2102.06898 (v1), https://arxiv.org/abs/2102.06898. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06898.ArchimedeanFaces
public import Papers.arxiv_2102_06898.EfficientEmbedding
public import Papers.arxiv_2102_06898.MixturePreorder
public import Papers.arxiv_2102_06898.MixtureSpace
public import Papers.arxiv_2102_06898.PositiveCone

/-!
# Pointwise Function-Space Mixture Preorder

This module formalizes the pointwise mixture preorder on finitely supported real-valued
functions `S →₀ ℝ` (`FinsuppPointwise S`) from McCarthy, Mikkola, and Thomas
(`arXiv:2102.06898v1`, Section 3.1, Examples `\ref{ex:CDnotSD}` and `\ref{ex:arch}`):
1. Vector-space, `MixtureSpace.ofModule`, `IsModuleMixtureSpace`, and pointwise
   `IsMixturePreorder` instances, together with `MC` (`isMixtureContinuous`).
2. Weak-domination characterization (`supp(f - g) ⊇ supp(h - k)`), indicator functions `1_A`,
   and the order isomorphism `ArchimedeanClass (FinsuppPointwise S) ≃o (Finset S)ᵒᵈ`.
3. Characterizations of `Ar` (`Subsingleton S`), `SD` (`Finite S`), and `CD` (`Countable S`), plus
   countable-infinite separation witnesses (`countable_infinite_cd_not_sd_not_ar`).
4. Regular faces `F_A = {f ∈ C | supp(f) ⊆ A}` of `C = positiveCone (EfficientEmbedding.self _)`,
   `smallestFace` characterization, `A ⊆ B ↔ F_A ⊆ F_B`, and `RegularFace C ≃o Finset S`.

## Source correspondence

* `main.tex`:
  * Section 3.1 (lines 1142–1154): `Example \ref{ex:CDnotSD}`.
  * Section 3.1 (lines 1217–1229): `Example \ref{ex:arch}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set unitInterval

/-- Pointwise-ordered finitely supported functions `S →₀ ℝ` (`Example \ref{ex:CDnotSD}`). -/
@[ext]
structure FinsuppPointwise (S : Type*) where
  /-- Underlying finitely supported function `S →₀ ℝ`. -/
  toFinsupp : S →₀ ℝ

namespace FinsuppPointwise

section Core

variable {S : Type*}

instance instFunLike : FunLike (FinsuppPointwise S) S ℝ where
  coe f := f.toFinsupp
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h

instance instZero : Zero (FinsuppPointwise S) := ⟨⟨0⟩⟩
noncomputable instance instAdd : Add (FinsuppPointwise S) :=
  ⟨fun f g ↦ ⟨f.toFinsupp + g.toFinsupp⟩⟩
noncomputable instance instNeg : Neg (FinsuppPointwise S) := ⟨fun f ↦ ⟨-f.toFinsupp⟩⟩
noncomputable instance instSub : Sub (FinsuppPointwise S) :=
  ⟨fun f g ↦ ⟨f.toFinsupp - g.toFinsupp⟩⟩
noncomputable instance instSMulNat : SMul ℕ (FinsuppPointwise S) :=
  ⟨fun n f ↦ ⟨n • f.toFinsupp⟩⟩
noncomputable instance instSMulInt : SMul ℤ (FinsuppPointwise S) :=
  ⟨fun z f ↦ ⟨z • f.toFinsupp⟩⟩
noncomputable instance instSMulReal : SMul ℝ (FinsuppPointwise S) :=
  ⟨fun c f ↦ ⟨c • f.toFinsupp⟩⟩

@[simp] theorem toFinsupp_zero : (0 : FinsuppPointwise S).toFinsupp = 0 := rfl
@[simp] theorem toFinsupp_add (f g : FinsuppPointwise S) :
    (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := rfl
@[simp] theorem toFinsupp_neg (f : FinsuppPointwise S) : (-f).toFinsupp = -f.toFinsupp := rfl
@[simp] theorem toFinsupp_sub (f g : FinsuppPointwise S) :
    (f - g).toFinsupp = f.toFinsupp - g.toFinsupp := rfl
@[simp] theorem toFinsupp_smul (c : ℝ) (f : FinsuppPointwise S) :
    (c • f).toFinsupp = c • f.toFinsupp := rfl

@[simp] theorem mk_apply (f : S →₀ ℝ) (s : S) : (⟨f⟩ : FinsuppPointwise S) s = f s := rfl
@[simp] theorem zero_apply (s : S) : (0 : FinsuppPointwise S) s = 0 := rfl
@[simp] theorem add_apply (f g : FinsuppPointwise S) (s : S) : (f + g) s = f s + g s := rfl
@[simp] theorem neg_apply (f : FinsuppPointwise S) (s : S) : (-f) s = -f s := rfl
@[simp] theorem sub_apply (f g : FinsuppPointwise S) (s : S) : (f - g) s = f s - g s := rfl
@[simp] theorem smul_apply (c : ℝ) (f : FinsuppPointwise S) (s : S) :
    (c • f) s = c * f s := rfl

noncomputable instance instAddCommGroup : AddCommGroup (FinsuppPointwise S) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModule : Module ℝ (FinsuppPointwise S) :=
  DFunLike.coe_injective.module ℝ
    { toFun := fun f s ↦ f s, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

noncomputable instance instMixtureSpace : MixtureSpace (FinsuppPointwise S) :=
  MixtureSpace.ofModule

instance instIsModuleMixtureSpace :
    MixtureSpace.IsModuleMixtureSpace (FinsuppPointwise S) :=
  MixtureSpace.isModuleMixtureSpace_ofModule (FinsuppPointwise S)

theorem mix_apply (x y : FinsuppPointwise S) (α : unitInterval) (s : S) :
    MixtureSpace.mix x y α s = (α : ℝ) * x s + (1 - (α : ℝ)) * y s := by
  rw [MixtureSpace.module_mix_eq]; rfl

instance instPreorder : Preorder (FinsuppPointwise S) where
  le g f := ∀ s : S, g s ≤ f s
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 s := (h1 s).trans (h2 s)

theorem le_def {g f : FinsuppPointwise S} : g ≤ f ↔ ∀ s : S, g s ≤ f s := Iff.rfl

instance instIsMixturePreorder : IsMixturePreorder (FinsuppPointwise S) where
  mix_le_mix_iff x y z α h0 _ := by
    have hα : (0 : ℝ) < α := h0
    rw [le_def, le_def]
    constructor
    · intro hyx s; simp only [mix_apply]; nlinarith [hyx s]
    · intro hmix s; have hs := hmix s; simp only [mix_apply] at hs; nlinarith

end Core

/-! ### Mixture Continuity and Weak Dominance (`Example \ref{ex:CDnotSD}`, `\ref{ex:arch}`) -/

section WeakDomination

/-- `FinsuppPointwise S` satisfies mixture continuity `MC` (`Example \ref{ex:CDnotSD}`). -/
theorem isMixtureContinuous (S : Type*) : IsMixtureContinuous (FinsuppPointwise S) := by
  rw [isMixtureContinuous_iff]
  intro x y z hlt
  rw [le_def]
  intro s
  by_contra! hyz
  have hpos : 0 < (z s - y s) / (2 * (|x s - y s| + 1)) := by positivity
  let α₀ : ℝ := min 1 ((z s - y s) / (2 * (|x s - y s| + 1)))
  have hα₀_pos : 0 < α₀ := lt_min one_pos hpos
  let α : unitInterval := ⟨α₀, hα₀_pos.le, min_le_left _ _⟩
  have hstrict := hlt α hα₀_pos
  have hp : 0 < |x s - y s| + 1 := by positivity
  have h1 : α₀ * (x s - y s) ≤ (z s - y s) / 2 := calc
    α₀ * (x s - y s) ≤ α₀ * (|x s - y s| + 1) :=
      mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (by linarith)) hα₀_pos.le
    _ ≤ ((z s - y s) / (2 * (|x s - y s| + 1))) * (|x s - y s| + 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le
    _ = (z s - y s) / 2 := by field_simp [hp.ne']
  have hlt_s : MixtureSpace.mix x y α s < z s := by simp only [mix_apply]; linarith
  exact absurd (le_def.mp hstrict.1 s) hlt_s.not_ge

/-- On `FinsuppPointwise S`, `(f, g)` weakly dominates `(h, k)` iff `supp(f - g) ⊇ supp(h - k)`
(`Example \ref{ex:arch}`). -/
theorem weaklyDominates_iff {S : Type*} {f g h k : FinsuppPointwise S}
    (hfg : g ≤ f) (hhk : k ≤ h) :
    WeaklyDominates (FinsuppPointwise S) (f, g) (h, k) ↔
      (f - g).toFinsupp.support ⊇ (h - k).toFinsupp.support := by
  have hmem_sub : ∀ {u v : FinsuppPointwise S} {s : S},
      s ∈ (u - v).toFinsupp.support ↔ u s ≠ v s := fun {u v s} ↦ by
    rw [Finsupp.mem_support_iff, toFinsupp_sub, Finsupp.coe_sub, Pi.sub_apply, sub_ne_zero]
    rfl
  have hsub_pos : ∀ {u v : FinsuppPointwise S}, v ≤ u →
      ∀ {s}, s ∈ (u - v).toFinsupp.support → 0 < u s - v s :=
    fun {u v} huv {s} hs ↦ sub_pos.mpr (lt_of_le_of_ne (huv s) (Ne.symm (hmem_sub.mp hs)))
  constructor
  · rw [Papers.arxiv_2102_06898.weaklyDominates_iff]
    rintro ⟨α, hα0, hα1, hmix⟩ s hs
    rw [hmem_sub] at hs ⊢
    have hhk_s : k s < h s := lt_of_le_of_ne (hhk s) (Ne.symm hs)
    have hmix_s := hmix s
    simp only [mix_apply] at hmix_s
    have hα0' : (0 : ℝ) < α := hα0
    have h1α : (0 : ℝ) < 1 - (α : ℝ) := sub_pos.mpr hα1
    exact (by nlinarith : g s < f s).ne'
  · intro hsub
    classical
    let supp := (h - k).toFinsupp.support
    by_cases hne : supp.Nonempty
    · rw [Papers.arxiv_2102_06898.weaklyDominates_iff]
      let ratio : S → ℝ := fun s ↦ (h s - k s) / (f s - g s)
      let M0 : ℝ := supp.sup' hne ratio
      have hM0_pos : 0 < M0 := by
        rcases hne with ⟨s₀, hs₀⟩
        exact lt_of_lt_of_le (div_pos (hsub_pos hhk hs₀) (hsub_pos hfg (hsub hs₀)))
          (Finset.le_sup' ratio hs₀)
      let α : unitInterval := ⟨M0 / (1 + M0),
        ⟨div_nonneg hM0_pos.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩⟩
      refine ⟨α, by change (0 : ℝ) < M0 / (1 + M0); positivity,
        by change M0 / (1 + M0) < 1; rw [div_lt_one (by linarith)]; linarith, fun s ↦ ?_⟩
      have hmul : h s - k s ≤ M0 * (f s - g s) := by
        by_cases hs : s ∈ supp
        · exact (div_le_iff₀ (hsub_pos hfg (hsub hs))).mp (Finset.le_sup' ratio hs)
        · have hhk_eq : h s = k s := by_contra fun hne_s ↦ hs (hmem_sub.mpr hne_s)
          rw [hhk_eq, sub_self]
          exact mul_nonneg hM0_pos.le (sub_nonneg.mpr (hfg s))
      have hαval : (α : ℝ) = M0 / (1 + M0) := rfl
      have h1α : 1 - (α : ℝ) = 1 / (1 + M0) := by
        rw [hαval]; field_simp [show (1 + M0) ≠ 0 by linarith]; ring
      have hinv := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 1 / (1 + M0))
      have hdiv : (1 - (α : ℝ)) * (h s - k s) ≤ (α : ℝ) * (f s - g s) := by
        rw [hαval, h1α]
        linarith [show (1 / (1 + M0)) * (M0 * (f s - g s)) = (M0 / (1 + M0)) * (f s - g s) by
          ring]
      simp only [mix_apply]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have heq : h = k := by
        ext s; by_contra hne_s; exact (hne ▸ Finset.notMem_empty s) (hmem_sub.mpr hne_s)
      subst heq
      exact weaklyDominates_diag ⟨(f, g), hfg⟩ h

end WeakDomination

/-! ### Characteristic Functions and Archimedean Structure (`Example \ref{ex:arch}`) -/

section IndicatorsAndArchimedean

/-- Characteristic function `1_A` of a finite subset `A : Finset S` in `FinsuppPointwise S`
(`Example \ref{ex:CDnotSD}`). -/
noncomputable def indicator {S : Type*} (A : Finset S) : FinsuppPointwise S :=
  ⟨Finsupp.indicator A fun _ _ ↦ (1 : ℝ)⟩

@[simp] theorem indicator_apply_of_mem {S : Type*} {A : Finset S} {s : S} (hs : s ∈ A) :
    indicator A s = 1 := Finsupp.indicator_of_mem hs _

@[simp] theorem indicator_apply_of_notMem {S : Type*} {A : Finset S} {s : S} (hs : s ∉ A) :
    indicator A s = 0 := Finsupp.indicator_of_notMem hs _

theorem indicator_nonneg {S : Type*} (A : Finset S) :
    (0 : FinsuppPointwise S) ≤ indicator A := by
  classical
  intro s
  by_cases hs : s ∈ A <;> simp [hs]

@[simp]
theorem support_indicator_eq {S : Type*} (A : Finset S) :
    (indicator A).toFinsupp.support = A := by
  classical
  ext s
  rw [Finsupp.mem_support_iff]
  change indicator A s ≠ 0 ↔ s ∈ A
  by_cases hs : s ∈ A <;> simp [hs]

/-- Example `\ref{ex:arch}`: on `FinsuppPointwise S`, `ArchimedeanClass` is order-isomorphic to
`(Finset S)ᵒᵈ` via `[(f, g)] ↦ OrderDual.toDual (f - g).toFinsupp.support`. -/
noncomputable def archimedeanClassOrderIsoFinsetDual (S : Type*) :
    ArchimedeanClass (FinsuppPointwise S) ≃o (Finset S)ᵒᵈ where
  toFun a := Quotient.liftOn a
    (fun p ↦ OrderDual.toDual (p.1.1 - p.1.2).toFinsupp.support)
    (fun p q ⟨hpq, hqp⟩ ↦ congrArg OrderDual.toDual <|
      Finset.Subset.antisymm ((weaklyDominates_iff q.2 p.2).mp hqp)
        ((weaklyDominates_iff p.2 q.2).mp hpq))
  invFun A := archimedeanClassMk ⟨(indicator (OrderDual.ofDual A), 0),
    indicator_nonneg (OrderDual.ofDual A)⟩
  left_inv a := by
    induction a using ArchimedeanClass.ind with
    | h p =>
      let A := (p.1.1 - p.1.2).toFinsupp.support
      have hsupp : (indicator A - 0).toFinsupp.support = A := by
        rw [sub_zero, support_indicator_eq]
      exact archimedeanClassMk_sound
        ((weaklyDominates_iff (indicator_nonneg A) p.2).mpr hsupp.ge)
        ((weaklyDominates_iff p.2 (indicator_nonneg A)).mpr hsupp.le)
  right_inv A := OrderDual.toDual.injective <| by
    change (indicator (OrderDual.ofDual A) - 0).toFinsupp.support = OrderDual.ofDual A
    rw [sub_zero, support_indicator_eq]
  map_rel_iff' {a b} := by
    induction a using ArchimedeanClass.ind with
    | h p =>
      induction b using ArchimedeanClass.ind with
      | h q =>
        change OrderDual.toDual (p.1.1 - p.1.2).toFinsupp.support ≤
          OrderDual.toDual (q.1.1 - q.1.2).toFinsupp.support ↔
          archimedeanClassMk p ≤ archimedeanClassMk q
        rw [archimedeanClassMk_le_iff]
        exact (weaklyDominates_iff p.2 q.2).symm

end IndicatorsAndArchimedean

/-! ### Characterizations of `Ar`, `SD`, and `CD` (`Example \ref{ex:CDnotSD}`) -/

section DominationAxioms

/-- On `FinsuppPointwise S` with `S` nonempty, `Ar` holds iff `|S| = 1`
(`Example \ref{ex:CDnotSD}`). -/
theorem isArchimedeanDom_iff (S : Type*) [Nonempty S] :
    IsArchimedeanDom (FinsuppPointwise S) ↔ Subsingleton S := by
  classical
  rw [isArchimedeanDom_iff_mk_archimedeanClass_le_two]
  have hmk : Cardinal.mk (ArchimedeanClass (FinsuppPointwise S)) = Cardinal.mk (Finset S) :=
    Cardinal.mk_congr ((archimedeanClassOrderIsoFinsetDual S).toEquiv.trans
      (OrderDual.ofDual : (Finset S)ᵒᵈ ≃ Finset S))
  rw [hmk]
  constructor
  · intro hle
    refine ⟨fun a b ↦ ?_⟩
    by_contra hab
    let f : ULift (Fin 3) → Finset S := fun i ↦
      match i.down with | ⟨0, _⟩ => ∅ | ⟨1, _⟩ => {a} | ⟨2, _⟩ => {a, b}
    have hinj : Function.Injective f := by
      intro ⟨i⟩ ⟨j⟩ hij
      congr 1
      fin_cases i <;> fin_cases j <;> (try rfl) <;> dsimp only [f] at hij
      · exact False.elim (Finset.singleton_ne_empty a hij.symm)
      · exact False.elim (Finset.insert_ne_empty a {b} hij.symm)
      · exact False.elim (Finset.singleton_ne_empty a hij)
      · exact False.elim (hab (Finset.mem_singleton.mp
          (hij ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).symm)
      · exact False.elim (Finset.insert_ne_empty a {b} hij)
      · exact False.elim (hab (Finset.mem_singleton.mp
          (hij.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).symm)
    have h3 : (3 : Cardinal) ≤ 2 := by simpa using (Cardinal.mk_le_of_injective hinj).trans hle
    norm_num at h3
  · intro hsub
    let s₀ := Classical.arbitrary S
    let f : ULift Bool → Finset S := fun b ↦ if b.down then {s₀} else ∅
    have hsurj : Function.Surjective f := fun A ↦ by
      by_cases hne : A.Nonempty
      · rcases hne with ⟨s, hs⟩
        refine ⟨⟨true⟩, ?_⟩
        ext t; simp [f, Subsingleton.elim t s₀, Subsingleton.elim s s₀ ▸ hs]
      · exact ⟨⟨false⟩, by simp [f, Finset.not_nonempty_iff_eq_empty.mp hne]⟩
    exact (Cardinal.mk_le_of_surjective hsurj).trans (by simp)

/-- On `FinsuppPointwise S`, `SD` holds iff `S` is finite (`Example \ref{ex:CDnotSD}`). -/
theorem hasSingletonDomination_iff (S : Type*) :
    HasSingletonDomination (FinsuppPointwise S) ↔ Finite S := by
  rw [hasSingletonDomination_iff_exists_min_archimedeanClass]
  let iso := archimedeanClassOrderIsoFinsetDual S
  constructor
  · rintro ⟨m, hm⟩
    have huniv : ∀ s : S, s ∈ OrderDual.ofDual (iso m) := fun s ↦ by
      have hle := hm (iso.symm (OrderDual.toDual ({s} : Finset S)))
      rw [← iso.map_rel_iff, iso.apply_symm_apply] at hle
      exact hle (Finset.mem_singleton_self s)
    exact Set.finite_univ_iff.mp
      ((Set.eq_univ_of_forall huniv) ▸ (OrderDual.ofDual (iso m)).finite_toSet)
  · intro hfin
    let _ := Fintype.ofFinite S
    refine ⟨iso.symm (OrderDual.toDual Finset.univ), fun c ↦ ?_⟩
    rw [← iso.map_rel_iff, iso.apply_symm_apply]
    exact Finset.subset_univ _

/-- Explicit dominating family `D = {(1_A, 0) | A finite}` showing `CD` for countable `S`
(`Example \ref{ex:CDnotSD}`). -/
theorem hasCountableDomination_via_indicators {S : Type*} [Countable S] :
    let D : Set (FinsuppPointwise S × FinsuppPointwise S) :=
      Set.range fun A : Finset S ↦ (indicator A, 0)
    D ⊆ PreorderGraph (FinsuppPointwise S) ∧ D.Countable ∧
      ∀ q ∈ PreorderGraph (FinsuppPointwise S),
        ∃ p ∈ D, WeaklyDominates (FinsuppPointwise S) p q := by
  refine ⟨fun _ ⟨A, hA⟩ ↦ hA ▸ indicator_nonneg A, Set.countable_range _, fun q hq ↦ ?_⟩
  refine ⟨(indicator (q.1 - q.2).toFinsupp.support, 0), ⟨_, rfl⟩, ?_⟩
  refine (weaklyDominates_iff (indicator_nonneg _) hq).mpr ?_
  rw [sub_zero, support_indicator_eq]

/-- On `FinsuppPointwise S`, `CD` holds iff `S` is countable (`Example \ref{ex:CDnotSD}`). -/
theorem hasCountableDomination_iff (S : Type*) :
    HasCountableDomination (FinsuppPointwise S) ↔ Countable S := by
  classical
  constructor
  · rw [hasCountableDomination_iff_exists_countable_coinitial]
    let iso := archimedeanClassOrderIsoFinsetDual S
    rintro ⟨T, hTcount, hcoinit⟩
    have huniv : (⋃ c ∈ T, ((OrderDual.ofDual (iso c) : Finset S) : Set S)) = Set.univ :=
      Set.eq_univ_of_forall fun s ↦ by
        rcases hcoinit (iso.symm (OrderDual.toDual ({s} : Finset S))) with ⟨d, hdT, hdc⟩
        rw [← iso.map_rel_iff, iso.apply_symm_apply] at hdc
        exact Set.mem_biUnion hdT (hdc (Finset.mem_singleton_self s))
    rw [← countable_univ_iff, ← huniv]
    exact hTcount.biUnion fun c _ ↦ Finset.countable_toSet _
  · intro hcount
    have : Countable S := hcount
    rw [Papers.arxiv_2102_06898.hasCountableDomination_iff]
    exact ⟨_, hasCountableDomination_via_indicators⟩

/-- For any countable infinite set `S`, `FinsuppPointwise S` satisfies `CD` but neither `SD` nor
`Ar` (`Example \ref{ex:CDnotSD}`). -/
theorem countable_infinite_cd_not_sd_not_ar (S : Type*) [Countable S] [Infinite S] :
    HasCountableDomination (FinsuppPointwise S) ∧
      ¬ HasSingletonDomination (FinsuppPointwise S) ∧
      ¬ IsArchimedeanDom (FinsuppPointwise S) := by
  refine ⟨(hasCountableDomination_iff S).mpr inferInstance, ?_, ?_⟩
  · rw [hasSingletonDomination_iff]; exact Finite.false
  · rw [isArchimedeanDom_iff]; exact not_subsingleton S

/-- Explicit countable infinite witness on `ℕ`: `CD` holds, while `SD` and `Ar` fail
(`Example \ref{ex:CDnotSD}`). -/
example :
    HasCountableDomination (FinsuppPointwise ℕ) ∧
      ¬ HasSingletonDomination (FinsuppPointwise ℕ) ∧
      ¬ IsArchimedeanDom (FinsuppPointwise ℕ) :=
  countable_infinite_cd_not_sd_not_ar ℕ

end DominationAxioms

/-! ### Positive Cone and Regular Faces (`Example \ref{ex:arch}`) -/

section RegularFaces

variable {S : Type*}

/-- Membership in `positiveCone (EfficientEmbedding.self (FinsuppPointwise S))` coincides with
coordinatewise nonnegativity `0 ≤ f` (`Example \ref{ex:arch}`). -/
theorem mem_positiveCone_self_iff (f : FinsuppPointwise S) :
    f ∈ positiveCone (EfficientEmbedding.self (FinsuppPointwise S)) ↔
      (0 : FinsuppPointwise S) ≤ f := by
  rw [le_iff_sub_mem_positiveCone (EfficientEmbedding.self (FinsuppPointwise S)) f 0]
  simp

theorem indicator_mem_positiveCone (A : Finset S) :
    indicator A ∈ positiveCone (EfficientEmbedding.self (FinsuppPointwise S)) :=
  (mem_positiveCone_self_iff (indicator A)).mpr (indicator_nonneg A)

/-- The face `F_A = {f ∈ C | supp(f) ⊆ A}` of `C = positiveCone (EfficientEmbedding.self _)`
associated to a finite subset `A : Finset S` (`Example \ref{ex:arch}`). -/
noncomputable def faceOfFinset (A : Finset S) :
    PointedCone.Face (positiveCone (EfficientEmbedding.self (FinsuppPointwise S))) where
  carrier := {f |
    f ∈ positiveCone (EfficientEmbedding.self (FinsuppPointwise S)) ∧ f.toFinsupp.support ⊆ A}
  zero_mem' := ⟨(positiveCone _).zero_mem, by simp⟩
  add_mem' {f g} hf hg := by
    classical
    refine ⟨(positiveCone _).add_mem hf.1 hg.1, ?_⟩
    rw [toFinsupp_add]
    exact Finsupp.support_add.trans (Finset.union_subset hf.2 hg.2)
  smul_mem' c f hf := ⟨(positiveCone _).smul_mem c.2 hf.1, by
    change ((c : ℝ) • f).toFinsupp.support ⊆ A
    rw [toFinsupp_smul]
    exact Finsupp.support_smul.trans hf.2⟩
  isFaceOf := by
    refine PointedCone.IsFaceOf.of_mem_of_add_mem_left (fun _ hf ↦ hf.1) fun {f g} hfC hgC h ↦ ?_
    refine ⟨hfC, fun s hs ↦ h.2 ?_⟩
    rw [Finsupp.mem_support_iff] at hs ⊢
    have hf_pos : 0 < f s :=
      lt_of_le_of_ne ((mem_positiveCone_self_iff f).mp hfC s) (Ne.symm hs)
    have hg_nonneg : 0 ≤ g s := (mem_positiveCone_self_iff g).mp hgC s
    exact (add_apply f g s ▸ (add_pos_of_pos_of_nonneg hf_pos hg_nonneg).ne')

@[simp]
theorem mem_faceOfFinset_iff (A : Finset S) (f : FinsuppPointwise S) :
    f ∈ faceOfFinset A ↔
      f ∈ positiveCone (EfficientEmbedding.self (FinsuppPointwise S)) ∧
        f.toFinsupp.support ⊆ A :=
  Iff.rfl

/-- For `f ∈ C`, `g ∈ smallestFace C hf` iff `g ∈ C` and `supp(g) ⊆ supp(f)`
(`Example \ref{ex:arch}`). -/
theorem mem_smallestFace_iff_support_subset {f g : FinsuppPointwise S}
    (hf : f ∈ positiveCone (EfficientEmbedding.self (FinsuppPointwise S))) :
    g ∈ smallestFace (positiveCone (EfficientEmbedding.self (FinsuppPointwise S))) hf ↔
      g ∈ positiveCone (EfficientEmbedding.self (FinsuppPointwise S)) ∧
        g.toFinsupp.support ⊆ f.toFinsupp.support := by
  let e := EfficientEmbedding.self (FinsuppPointwise S)
  let C := positiveCone e
  have hf0 : (0 : FinsuppPointwise S) ≤ f := (mem_positiveCone_self_iff f).mp hf
  have hcongr : ∀ {x y : FinsuppPointwise S} (hx : x ∈ C) (hy : y ∈ C),
      x = y → smallestFace C hx = smallestFace C hy := by rintro x y hx hy rfl; rfl
  constructor
  · intro hg_face
    have hg : g ∈ C := (smallestFace C hf).isFaceOf.le hg_face
    have hg0 : (0 : FinsuppPointwise S) ≤ g := (mem_positiveCone_self_iff g).mp hg
    have hsf_le : smallestFace C (mem_positiveCone_of_le e hg0) ≤
        smallestFace C (mem_positiveCone_of_le e hf0) := by
      rw [hcongr (mem_positiveCone_of_le e hg0) hg (by simp [e]),
        hcongr (mem_positiveCone_of_le e hf0) hf (by simp [e])]
      exact smallestFace_le_of_mem hg hg_face
    have hsupp := (weaklyDominates_iff hf0 hg0).mp
      ((weaklyDominates_iff_smallestFace_le e hf0 hg0).mpr hsf_le)
    exact ⟨hg, by simpa using hsupp⟩
  · rintro ⟨hg, hsub⟩
    have hg0 : (0 : FinsuppPointwise S) ≤ g := (mem_positiveCone_self_iff g).mp hg
    have hsf_le := (weaklyDominates_iff_smallestFace_le e hf0 hg0).mp
      ((weaklyDominates_iff hf0 hg0).mpr (by simpa using hsub))
    rw [hcongr (mem_positiveCone_of_le e hf0) hf (by simp [e])] at hsf_le
    exact hsf_le (by simpa [e] using mem_smallestFace_self C (mem_positiveCone_of_le e hg0))

/-- The carrier of `smallestFace C hf` is `{g ∈ C | supp(g) ⊆ supp(f)}`
(`Example \ref{ex:arch}`). -/
theorem smallestFace_carrier_eq {f : FinsuppPointwise S}
    (hf : f ∈ positiveCone (EfficientEmbedding.self (FinsuppPointwise S))) :
    (smallestFace (positiveCone (EfficientEmbedding.self (FinsuppPointwise S))) hf :
      Set (FinsuppPointwise S)) =
      {g | g ∈ positiveCone (EfficientEmbedding.self (FinsuppPointwise S)) ∧
        g.toFinsupp.support ⊆ f.toFinsupp.support} :=
  Set.ext fun _ ↦ mem_smallestFace_iff_support_subset hf

/-- For `f ∈ C`, `F_{supp(f)}` is the smallest face containing `f` (`Example \ref{ex:arch}`). -/
theorem smallestFace_eq_faceOfFinset {f : FinsuppPointwise S}
    (hf : f ∈ positiveCone (EfficientEmbedding.self (FinsuppPointwise S))) :
    smallestFace (positiveCone (EfficientEmbedding.self (FinsuppPointwise S))) hf =
      faceOfFinset f.toFinsupp.support :=
  PointedCone.Face.ext fun g ↦
    (mem_smallestFace_iff_support_subset hf).trans (mem_faceOfFinset_iff _ g).symm

/-- `A ⊆ B` iff `F_A ⊆ F_B` (`Example \ref{ex:arch}`). -/
theorem faceOfFinset_subset_iff (A B : Finset S) :
    (faceOfFinset A : Set (FinsuppPointwise S)) ⊆ faceOfFinset B ↔ A ⊆ B := by
  refine ⟨fun hsub ↦ ?_, fun hAB f hf ↦ ⟨hf.1, hf.2.trans hAB⟩⟩
  rw [← support_indicator_eq A]
  exact (hsub ⟨indicator_mem_positiveCone A, (support_indicator_eq A).le⟩).2

theorem faceOfFinset_isRegular (A : Finset S) :
    ∃ (f : FinsuppPointwise S)
      (hf : f ∈ positiveCone (EfficientEmbedding.self (FinsuppPointwise S))),
      faceOfFinset A = smallestFace _ hf :=
  ⟨indicator A, indicator_mem_positiveCone A,
    ((smallestFace_eq_faceOfFinset (indicator_mem_positiveCone A)).trans
      (by rw [support_indicator_eq])).symm⟩

/-- Order isomorphism between regular faces of `C = positiveCone (EfficientEmbedding.self _)` and
`Finset S` (`Example \ref{ex:arch}`). -/
noncomputable def regularFaceOrderIsoFinset (S : Type*) :
    RegularFace (positiveCone (EfficientEmbedding.self (FinsuppPointwise S))) ≃o Finset S :=
  let isoRF :=
    (archimedeanClassOrderIsoRegularFaceDual (EfficientEmbedding.self (FinsuppPointwise S))).symm
  (OrderIso.dualDual _).trans
    ((isoRF.trans (archimedeanClassOrderIsoFinsetDual S)).dual.trans (OrderIso.dualDual _).symm)

/-- The whole cone `C` is a regular face iff `S` is finite (`Example \ref{ex:arch}`). -/
theorem isRegular_top_positiveCone_iff (S : Type*) :
    (∃ (f : FinsuppPointwise S)
      (hf : f ∈ positiveCone (EfficientEmbedding.self (FinsuppPointwise S))),
      (⊤ : PointedCone.Face (positiveCone (EfficientEmbedding.self (FinsuppPointwise S)))) =
        smallestFace _ hf) ↔ Finite S := by
  refine ⟨fun ⟨f, hf, htop⟩ ↦ ?_, fun hfin ↦ ?_⟩
  · have huniv : ∀ s : S, s ∈ f.toFinsupp.support := fun s ↦ by
      have hm : indicator {s} ∈ smallestFace _ hf := htop ▸ indicator_mem_positiveCone {s}
      simpa [support_indicator_eq] using ((mem_smallestFace_iff_support_subset hf).mp hm).2
    exact Set.finite_univ_iff.mp
      ((Set.eq_univ_of_forall huniv) ▸ f.toFinsupp.support.finite_toSet)
  · let _ := Fintype.ofFinite S
    refine ⟨indicator Finset.univ, indicator_mem_positiveCone Finset.univ,
      PointedCone.Face.ext fun g ↦ ?_⟩
    rw [mem_smallestFace_iff_support_subset, support_indicator_eq]
    exact ⟨fun hg ↦ ⟨hg, Finset.subset_univ _⟩, fun hg ↦ hg.1⟩

end RegularFaces

end FinsuppPointwise

end Papers.arxiv_2102_06898

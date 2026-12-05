module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Paulson, "The Relative
   Consistency of the Axiom of Choice Mechanized Using Isabelle/ZF", arXiv:2104.12674,
   https://arxiv.org/abs/2104.12674, DOI: https://doi.org/10.1112/S1461157000000449. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12674.ConstructibleUniverse

/-!
# Absoluteness of Recursive Datatypes and Recursion (`arxiv-2104.12674`, §7)

This module formalizes Section 7 of Paulson (*"The Relative Consistency of the Axiom of Choice
Mechanized Using Isabelle/ZF"*, `arXiv:2104.12674`, `paper.tex` lines 2635–3154):

* **§7.1 Domain theory & fixed points**: `zfLfp`, `zfBndMono`, `zfDirected`, `zfContin`,
  `zfLfp_eq_iUnion_iterate`, continuity combinators, `zfList_eq_iUnion_iterate`,
  `zfFormula_eq_iUnion_iterate`.
* **§7.2 Function iteration**: `zfIterates`, `zfIterates_eq_wfrec`, `isNatCase`, `natCase_abs`,
  `iteratesMH`, `isIterates`, `iteratesReplacement`, `iterates_abs`, `zfIterates_mem`.
* **§7.3 Lists, formulae, `nth`, & `IsMDatatypes`**: `isListFunctor`, `isListN`, `memList`,
  `isList`, `isFormulaFunctor`, `isFormulaN`, `memFormula`, `isFormula`, `isHd`, `isTl`, `isNth`,
  `IsMDatatypes` (extending `IsMBasic`), closure/absoluteness theorems, `instIsMDatatypesUniv`.
* **§7.4–§7.5 `∈`-closure & `transrec`**: bridges to `ZFSet.transitiveClosure`, `memEclose`,
  `isEclose`, `IsMEclose`, `eclose_mem`, `eclose_abs`, `instIsMEcloseUniv`, `isTransrec`,
  `transrecReplacement`, `transrec_abs`, `transrec_mem`.
* **§7.6 Depth & `formula_rec`**: `isDepth`, `depth_abs`, `isMember`/`isEqual`/`isNand`/`isForall`,
  `formulaCase`, `isFormulaCase`, `formulaCase_abs`, `formulaRecCase`, `zfFormulaRec`,
  `zfFormulaRec_eq_transrec`, `isFormulaRecMH`, `isFormulaRec`, `formulaRec_mem`, `formulaRec_abs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_12674

open ZFSet

universe u

/-! ### 1. Least fixed points and domain theory (§7.1) -/

section DomainTheory

/-- Least fixed point `lfp(D, h) = ⋂ {X ∈ Pow(D) | h(X) ⊆ X}` (`§7.1`). -/
noncomputable def zfLfp (D : ZFSet.{u}) (h : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  ⋂₀ (D.powerset.sep fun X ↦ h X ⊆ X)

/-- Bounded monotonicity `bnd_mono(D, h)` on subsets of `D` (`§7.1`). -/
def zfBndMono (D : ZFSet.{u}) (h : ZFSet.{u} → ZFSet.{u}) : Prop :=
  h D ⊆ D ∧ ∀ W X : ZFSet.{u}, W ⊆ X → X ⊆ D → h W ⊆ h X

/-- Directedness `directed(A)`: `A` is nonempty and closed under binary union (`§7.1`). -/
def zfDirected (A : ZFSet.{u}) : Prop :=
  A ≠ ∅ ∧ ∀ x ∈ A, ∀ y ∈ A, x ∪ y ∈ A

/-- Continuity `contin(h)`: `h` preserves unions of directed sets (`§7.1`). -/
def zfContin (h : ZFSet.{u} → ZFSet.{u}) : Prop :=
  ∀ A : ZFSet.{u}, zfDirected A → h (⋃₀ A) = ⋃ X : A, h X.1

/-- Every continuous operator on `ZFSet` is globally monotone. -/
theorem zfMono_of_zfContin {h : ZFSet.{u} → ZFSet.{u}} (hc : zfContin h)
    {W X : ZFSet.{u}} (hWX : W ⊆ X) : h W ⊆ h X := by
  let A : ZFSet.{u} := {W, X}
  have hself : ∀ S : ZFSet.{u}, S ∪ S = S := fun _ ↦ ZFSet.ext fun _ ↦ by simp
  have hWX_eq : W ∪ X = X := ZFSet.ext fun _ ↦ by
    simp only [ZFSet.mem_union]; exact ⟨fun h ↦ h.elim (hWX ·) id, .inr⟩
  have hXW_eq : X ∪ W = X := ZFSet.ext fun _ ↦ by
    simp only [ZFSet.mem_union]; exact ⟨fun h ↦ h.elim id (hWX ·), .inl⟩
  have hdir : zfDirected A := by
    refine ⟨fun h0 ↦ ZFSet.notMem_empty W (h0 ▸ ZFSet.mem_insert W _), fun x hx y hy ↦ ?_⟩
    rcases ZFSet.mem_insert_iff.mp hx with rfl | hx' <;>
      rcases ZFSet.mem_insert_iff.mp hy with rfl | hy'
    · rw [hself]; exact ZFSet.mem_insert _ _
    · rw [ZFSet.mem_singleton.mp hy', hWX_eq]; exact ZFSet.mem_insert_of_mem _ (by simp)
    · rw [ZFSet.mem_singleton.mp hx', hXW_eq]; exact ZFSet.mem_insert_of_mem _ (by simp)
    · rw [ZFSet.mem_singleton.mp hx', ZFSet.mem_singleton.mp hy', hself]
      exact ZFSet.mem_insert_of_mem _ (by simp)
  have hsU : ⋃₀ A = X := ZFSet.ext fun _ ↦ by
    simp only [A, ZFSet.mem_sUnion, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    exact ⟨fun ⟨_, hY, hz⟩ ↦ hY.elim (fun h ↦ hWX (h ▸ hz)) (· ▸ hz), fun hz ↦ ⟨X, .inr rfl, hz⟩⟩
  have hEq := hc A hdir; rw [hsU] at hEq
  intro z hz; rw [hEq, ZFSet.mem_iUnion]; exact ⟨⟨W, ZFSet.mem_insert W _⟩, hz⟩

private lemma iterate_subset_of_zfBndMono {D : ZFSet.{u}} {h : ZFSet.{u} → ZFSet.{u}}
    (hbnd : zfBndMono D h) {X : ZFSet.{u}} (hXD : X ⊆ D) (hX : h X ⊆ X) :
    ∀ n : ℕ, h^[n] ∅ ⊆ X
  | 0 => ZFSet.empty_subset X
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (hbnd.2 _ X (iterate_subset_of_zfBndMono hbnd hXD hX n) hXD).trans hX

private lemma iterate_mono_of_zfBndMono {D : ZFSet.{u}} {h : ZFSet.{u} → ZFSet.{u}}
    (hbnd : zfBndMono D h) : ∀ {m n : ℕ}, m ≤ n → h^[m] ∅ ⊆ h^[n] ∅ := by
  have hstep : ∀ k : ℕ, h^[k] ∅ ⊆ h^[k + 1] ∅ := fun k ↦ by
    induction k with
    | zero => exact ZFSet.empty_subset _
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hbnd.2 _ _ ih (iterate_subset_of_zfBndMono hbnd (fun _ hw ↦ hw) hbnd.1 (k + 1))
  intro m n hmn
  induction hmn with
  | refl => exact fun _ hz ↦ hz
  | @step _ _ ih => exact ih.trans (hstep _)

/-- Least fixedpoint theorem for bounded-monotone continuous functions (`§7.1`):
`lfp(D, h) = ⋃ n ∈ ω, h^n(∅)`. -/
theorem zfLfp_eq_iUnion_iterate {D : ZFSet.{u}} {h : ZFSet.{u} → ZFSet.{u}}
    (hbnd : zfBndMono D h) (hcont : zfContin h) :
    zfLfp D h = ⋃ n : ULift.{u} ℕ, h^[n.down] ∅ := by
  let U : ZFSet.{u} := ⋃ n : ULift.{u} ℕ, h^[n.down] ∅
  have hFne : (D.powerset.sep fun X ↦ h X ⊆ X).Nonempty :=
    ⟨D, ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun _ hx ↦ hx, hbnd.1⟩⟩
  have hsub1 : U ⊆ zfLfp D h := fun z hz ↦ by
    rw [zfLfp, ZFSet.mem_sInter hFne]; intro X hXF
    obtain ⟨hXD, hXX⟩ := ZFSet.mem_sep.mp hXF; obtain ⟨⟨n⟩, hzn⟩ := ZFSet.mem_iUnion.mp hz
    exact iterate_subset_of_zfBndMono hbnd (ZFSet.mem_powerset.mp hXD) hXX n hzn
  have hUD : U ⊆ D := fun z hz ↦ by
    obtain ⟨⟨n⟩, hzn⟩ := ZFSet.mem_iUnion.mp hz
    exact iterate_subset_of_zfBndMono hbnd (fun _ hw ↦ hw) hbnd.1 n hzn
  let A : ZFSet.{u} := ZFSet.range fun n : ULift.{u} ℕ ↦ h^[n.down] ∅
  have hsA : ⋃₀ A = U := ZFSet.ext fun z ↦ by
    simp only [A, U, ZFSet.mem_sUnion, ZFSet.mem_range, ZFSet.mem_iUnion]
    exact ⟨fun ⟨_, ⟨n, rfl⟩, hzn⟩ ↦ ⟨n, hzn⟩, fun ⟨n, hzn⟩ ↦ ⟨h^[n.down] ∅, ⟨n, rfl⟩, hzn⟩⟩
  have hdir : zfDirected A := by
    refine ⟨fun h0 ↦ ZFSet.notMem_empty _ (by rw [← h0]; exact ZFSet.mem_range.mpr ⟨⟨0⟩, rfl⟩),
        fun x hx y hy ↦ ?_⟩
    obtain ⟨⟨m⟩, rfl⟩ := ZFSet.mem_range.mp hx; obtain ⟨⟨n⟩, rfl⟩ := ZFSet.mem_range.mp hy
    refine ZFSet.mem_range.mpr ⟨⟨max m n⟩, ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_union]; refine ⟨fun hz ↦ ?_, fun hz ↦ hz.elim
        (fun h ↦ iterate_mono_of_zfBndMono hbnd (le_max_left m n) h)
        (fun h ↦ iterate_mono_of_zfBndMono hbnd (le_max_right m n) h)⟩
      rcases le_total m n with hmn | hnm
      · exact .inr (Nat.max_eq_right hmn ▸ hz)
      · exact .inl (Nat.max_eq_left hnm ▸ hz)⟩
  have hhU : h U ⊆ U := by
    conv_lhs => rw [← hsA, hcont A hdir]
    intro z hz; obtain ⟨⟨X, hXA⟩, hzX⟩ := ZFSet.mem_iUnion.mp hz
    obtain ⟨⟨n⟩, rfl⟩ := ZFSet.mem_range.mp hXA; rw [ZFSet.mem_iUnion]
    exact ⟨⟨n + 1⟩, by simpa [Function.iterate_succ_apply'] using hzX⟩
  exact le_antisymm (b := U) (fun _ hz ↦ ZFSet.mem_of_mem_sInter hz
    (ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr hUD, hhU⟩)) hsub1

/-- Constant functions are continuous (`§7.1`). -/
theorem zfContin_const (c : ZFSet.{u}) : zfContin (fun _ ↦ c) := fun A hdir ↦ by
  obtain ⟨x, hx⟩ := (ZFSet.eq_empty_or_nonempty A).resolve_left hdir.1
  ext z; rw [ZFSet.mem_iUnion]; exact ⟨fun h ↦ ⟨⟨x, hx⟩, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- The identity function is continuous (`§7.1`). -/
theorem zfContin_id : zfContin (id : ZFSet.{u} → ZFSet.{u}) := fun _ _ ↦ ZFSet.ext fun _ ↦ by
  simp only [id_eq, ZFSet.mem_sUnion, ZFSet.mem_iUnion, Subtype.exists, exists_prop]

/-- Disjoint sums preserve continuity (`§7.1`). -/
theorem zfContin_zfSum {F G : ZFSet.{u} → ZFSet.{u}} (hF : zfContin F) (hG : zfContin G) :
    zfContin (fun X ↦ zfSum (F X) (G X)) := fun A hdir ↦ by
  dsimp only; rw [hF A hdir, hG A hdir]; ext z
  simp only [mem_zfSum_iff, ZFSet.mem_iUnion, Subtype.exists, exists_prop]; constructor
  · rintro (⟨a, ⟨X, hXA, ha⟩, rfl⟩ | ⟨b, ⟨X, hXA, hb⟩, rfl⟩)
    exacts [⟨X, hXA, .inl ⟨a, ha, rfl⟩⟩, ⟨X, hXA, .inr ⟨b, hb, rfl⟩⟩]
  · rintro ⟨X, hXA, ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩⟩
    exacts [.inl ⟨a, ⟨X, hXA, ha⟩, rfl⟩, .inr ⟨b, ⟨X, hXA, hb⟩, rfl⟩]

/-- Cartesian products preserve continuity (`§7.1`). -/
theorem zfContin_prod {F G : ZFSet.{u} → ZFSet.{u}} (hF : zfContin F) (hG : zfContin G) :
    zfContin (fun X ↦ (F X).prod (G X)) := fun A hdir ↦ by
  dsimp only; rw [hF A hdir, hG A hdir]; ext p
  simp only [ZFSet.mem_prod, ZFSet.mem_iUnion, Subtype.exists, exists_prop]; constructor
  · rintro ⟨a, ⟨X₁, hX1, ha⟩, b, ⟨X₂, hX2, hb⟩, rfl⟩
    exact ⟨X₁ ∪ X₂, hdir.2 X₁ hX1 X₂ hX2, a,
      zfMono_of_zfContin hF (fun _ h ↦ ZFSet.mem_union.mpr (.inl h)) ha, b,
      zfMono_of_zfContin hG (fun _ h ↦ ZFSet.mem_union.mpr (.inr h)) hb, rfl⟩
  · rintro ⟨X, hXA, a, ha, b, hb, rfl⟩; exact ⟨a, ⟨X, hXA, ha⟩, b, ⟨X, hXA, hb⟩, rfl⟩

/-- The one-step list functor `X ↦ {∅} + A × X` is continuous (`§7.3`). -/
theorem listFunctor_contin (A : ZFSet.{u}) : zfContin (listFunctor A) := by
  change zfContin (fun X ↦ zfSum {(∅ : ZFSet.{u})} (A.prod X))
  exact zfContin_zfSum (zfContin_const _) (zfContin_prod (zfContin_const A) zfContin_id)

/-- The one-step formula functor is continuous (`§7.3`). -/
theorem formulaFunctor_contin : zfContin (formulaFunctor.{u}) := by
  change zfContin (fun X ↦
    zfSum (zfSum (ZFSet.omega.prod ZFSet.omega) (ZFSet.omega.prod ZFSet.omega))
      (zfSum (X.prod X) X))
  exact zfContin_zfSum (zfContin_const _)
    (zfContin_zfSum (zfContin_prod zfContin_id zfContin_id) zfContin_id)

/-- Equivalence between `listN A n` and the `n`-th iterate of `listFunctor A` on `∅`. -/
theorem listN_eq_iterate (A : ZFSet.{u}) : ∀ n : ℕ, listN A n = (listFunctor A)^[n] ∅
  | 0 => rfl
  | n + 1 => by rw [listN_succ, Function.iterate_succ_apply', listN_eq_iterate A n]

/-- Characterization of `zfList A` as `⋃ n, (listFunctor A)^n(∅)` (`§7.3`). -/
theorem zfList_eq_iUnion_iterate (A : ZFSet.{u}) :
    zfList A = ⋃ n : ULift.{u} ℕ, (listFunctor A)^[n.down] ∅ := ZFSet.ext fun _ ↦ by
  simp only [mem_zfList_iff_exists_listN, ZFSet.mem_iUnion, listN_eq_iterate]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨⟨n⟩, hn⟩, fun ⟨⟨n⟩, hn⟩ ↦ ⟨n, hn⟩⟩

/-- `listFunctor A` is bounded-monotone on `zfList A`. -/
theorem zfBndMono_listFunctor (A : ZFSet.{u}) : zfBndMono (zfList A) (listFunctor A) := by
  refine ⟨fun _ hz ↦ ?_, fun _ _ hWX _ ↦ zfMono_of_zfContin (listFunctor_contin A) hWX⟩
  rcases mem_listFunctor_iff.mp hz with rfl | ⟨_, ha, _, hl, rfl⟩
  exacts [zfNil_mem_zfList A, zfCons_mem_zfList_iff.mpr ⟨ha, hl⟩]

/-- Least fixedpoint bridge for `zfList A` (`§7.3`). -/
theorem zfLfp_listFunctor_eq_zfList {A D : ZFSet.{u}} (hbnd : zfBndMono D (listFunctor A)) :
    zfLfp D (listFunctor A) = zfList A := by
  rw [zfLfp_eq_iUnion_iterate hbnd (listFunctor_contin A), zfList_eq_iUnion_iterate]

/-- Equivalence between `formulaN n` and the `n`-th iterate of `formulaFunctor` on `∅`. -/
theorem formulaN_eq_iterate : ∀ n : ℕ, formulaN.{u} n = formulaFunctor^[n] ∅
  | 0 => rfl
  | n + 1 => by rw [formulaN_succ, Function.iterate_succ_apply', formulaN_eq_iterate n]

/-- Characterization of `zfFormula` as `⋃ n, formulaFunctor^n(∅)` (`§7.3`). -/
theorem zfFormula_eq_iUnion_iterate :
    zfFormula.{u} = ⋃ n : ULift.{u} ℕ, formulaFunctor.{u}^[n.down] (∅ : ZFSet.{u}) :=
  ZFSet.ext fun _ ↦ by
    simp only [mem_zfFormula_iff_exists_formulaN, ZFSet.mem_iUnion, formulaN_eq_iterate]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨⟨n⟩, hn⟩, fun ⟨⟨n⟩, hn⟩ ↦ ⟨n, hn⟩⟩

/-- `formulaFunctor` is bounded-monotone on `zfFormula`. -/
theorem zfBndMono_formulaFunctor : zfBndMono (zfFormula.{u}) formulaFunctor := by
  refine ⟨fun _ hz ↦ ?_, fun _ _ hWX _ ↦ zfMono_of_zfContin formulaFunctor_contin hWX⟩
  rcases mem_formulaFunctor_iff.mp hz with
    ⟨_, hx, _, hy, rfl⟩ | ⟨_, hx, _, hy, rfl⟩ | ⟨_, hp, _, hq, rfl⟩ | ⟨_, hp, rfl⟩
  exacts [zfMember_mem_zfFormula hx hy, zfEqual_mem_zfFormula hx hy,
    zfNand_mem_zfFormula hp hq, zfForall_mem_zfFormula hp]

/-- Least fixedpoint bridge for `zfFormula` (`§7.3`). -/
theorem zfLfp_formulaFunctor_eq_zfFormula {D : ZFSet.{u}} (hbnd : zfBndMono D formulaFunctor) :
    zfLfp D formulaFunctor = zfFormula := by
  rw [zfLfp_eq_iUnion_iterate hbnd formulaFunctor_contin, zfFormula_eq_iUnion_iterate]

end DomainTheory

/-! ### 2. Function iteration and `nat_case` absoluteness (§7.2) -/

section FunctionIteration

/-- Decode a finite von Neumann ordinal `n ∈ ω` to `ℕ` (totalized to `0` off `ω`). -/
noncomputable def zfToNat (n : ZFSet.{u}) : ℕ := by
  classical exact if h : ∃ k : ℕ, n = ZFSet.zfNat k then Classical.choose h else 0

/-- Decoding `ZFSet.zfNat k` via `zfToNat` recovers `k`. -/
@[simp] theorem zfToNat_zfNat (k : ℕ) : zfToNat (ZFSet.zfNat.{u} k) = k := by
  classical
  have h : ∃ j : ℕ, ZFSet.zfNat.{u} k = ZFSet.zfNat j := ⟨k, rfl⟩
  simp only [zfToNat, h, ↓reduceDIte]
  exact (ZFSet.zfNat_injective (Classical.choose_spec h)).symm

/-- Re-encoding `zfToNat n` for `n ∈ ω` recovers `n`. -/
theorem zfNat_zfToNat {n : ZFSet.{u}} (hn : n ∈ ZFSet.omega) :
    ZFSet.zfNat (zfToNat n) = n := by
  obtain ⟨k, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hn; rw [zfToNat_zfNat]

/-- Set-level function iteration `iterates(F, n, v)` (`§7.2`), defaulting to `∅` off `ω`. -/
noncomputable def zfIterates (F : ZFSet.{u} → ZFSet.{u}) (n v : ZFSet.{u}) : ZFSet.{u} := by
  classical exact if n ∈ ZFSet.omega then F^[zfToNat n] v else ∅

/-- `zfIterates F (zfNat k) v` equals `F^[k] v`. -/
theorem zfIterates_zfNat (F : ZFSet.{u} → ZFSet.{u}) (k : ℕ) (v : ZFSet.{u}) :
    zfIterates F (ZFSet.zfNat k) v = F^[k] v := by
  classical simp only [zfIterates, ZFSet.zfNat_mem_omega, ↓reduceIte, zfToNat_zfNat]

/-- For `n ∈ ω`, `zfIterates F n v` equals `F^[zfToNat n] v`. -/
theorem zfIterates_eq_iterate {F : ZFSet.{u} → ZFSet.{u}} {n v : ZFSet.{u}}
    (hn : n ∈ ZFSet.omega) : zfIterates F n v = F^[zfToNat n] v := by
  classical simp only [zfIterates, hn, ↓reduceIte]

/-- Zero-step unfolding `zfIterates F ∅ v = v`. -/
@[simp] theorem zfIterates_zero (F : ZFSet.{u} → ZFSet.{u}) (v : ZFSet.{u}) :
    zfIterates F ∅ v = v := by
  rw [← ZFSet.zfNat_zero, zfIterates_zfNat, Function.iterate_zero_apply]

/-- Successor-step unfolding for `zfIterates` on `n ∈ ω`. -/
theorem zfIterates_succ {F : ZFSet.{u} → ZFSet.{u}} {n v : ZFSet.{u}}
    (hn : n ∈ ZFSet.omega) : zfIterates F (zfSucc n) v = F (zfIterates F n v) := by
  obtain ⟨k, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hn
  rw [zfSucc_zfNat, zfIterates_zfNat, zfIterates_zfNat, Function.iterate_succ_apply']

/-- Totalized set-level natural-number case analysis `nat_case(a, b, n)` (`§7.2`). -/
noncomputable def zfNatCase (a : ZFSet.{u}) (b : ZFSet.{u} → ZFSet.{u})
    (n : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if n = ∅ then a
    else if h : ∃ m : ZFSet.{u}, n = zfSucc m then b (Classical.choose h) else ∅

/-- Injectivity of the von Neumann successor `zfSucc`. -/
theorem zfSucc_injective : Function.Injective (zfSucc : ZFSet.{u} → ZFSet.{u}) := by
  intro m k h; by_contra hne
  have hm : m ∈ zfSucc k := by rw [← h]; exact ZFSet.mem_insert m m
  have hk : k ∈ zfSucc m := by rw [h]; exact ZFSet.mem_insert k k
  rw [mem_zfSucc_iff] at hm hk
  exact ZFSet.mem_asymm (hm.resolve_left hne) (hk.resolve_left (Ne.symm hne))

/-- Zero case of `zfNatCase`. -/
@[simp] theorem zfNatCase_zero (a : ZFSet.{u}) (b : ZFSet.{u} → ZFSet.{u}) :
    zfNatCase a b ∅ = a := by classical simp [zfNatCase]

/-- Successor case of `zfNatCase`. -/
@[simp] theorem zfNatCase_succ (a : ZFSet.{u}) (b : ZFSet.{u} → ZFSet.{u}) (m : ZFSet.{u}) :
    zfNatCase a b (zfSucc m) = b m := by
  classical
  have hne : zfSucc m ≠ ∅ := fun h0 ↦ ZFSet.notMem_empty m (h0 ▸ ZFSet.mem_insert m m)
  have hex : ∃ k : ZFSet.{u}, zfSucc m = zfSucc k := ⟨m, rfl⟩
  simp only [zfNatCase, hne, ↓reduceIte, hex, ↓reduceDIte]
  exact congrArg b (zfSucc_injective (Classical.choose_spec hex).symm)

/-- Default case of `zfNatCase` off `∅` and successors. -/
theorem zfNatCase_eq_empty {a : ZFSet.{u}} {b : ZFSet.{u} → ZFSet.{u}} {n : ZFSet.{u}}
    (h0 : n ≠ ∅) (hs : ¬ ∃ m : ZFSet.{u}, n = zfSucc m) : zfNatCase a b n = ∅ := by
  classical simp only [zfNatCase, h0, ↓reduceIte, hs, ↓reduceDIte]

private lemma zfWellfounded_zfMemrel (A : ZFSet.{u}) : zfWellfounded (zfMemrel A) :=
  ZFSet.mem_wf.mono fun _ _ h ↦ (pair_mem_zfMemrel_iff.mp h).2.2

private lemma zfTransitiveRel_zfMemrel_of_isOrdinal {A : ZFSet.{u}} (hA : A.IsOrdinal) :
    zfTransitiveRel (zfMemrel A) := fun _ _ z hxy hyz ↦ by
  obtain ⟨hxA, _, hxy'⟩ := pair_mem_zfMemrel_iff.mp hxy
  obtain ⟨_, hzA, hyz'⟩ := pair_mem_zfMemrel_iff.mp hyz
  exact pair_mem_zfMemrel_iff.mpr ⟨hxA, hzA, (hA.mem hzA).isTransitive.mem_trans hxy' hyz'⟩

/-- Expression of `zfIterates` as a well-founded recursion on `Memrel(succ(n))` (`§7.2`). -/
theorem zfIterates_eq_wfrec {F : ZFSet.{u} → ZFSet.{u}} {n v : ZFSet.{u}}
    (hn : n ∈ ZFSet.omega) :
    zfIterates F n v = zfWfrec (zfMemrel (zfSucc n)) n
      (fun m g ↦ zfNatCase v (fun k ↦ F (zfApply g k)) m) := by
  obtain ⟨N, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hn
  let r := zfMemrel (zfSucc (ZFSet.zfNat.{u} N))
  let H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} := fun m g ↦ zfNatCase v (fun k ↦ F (zfApply g k)) m
  have hwf : zfWellfounded r := zfWellfounded_zfMemrel _
  have hsub : ∀ k ≤ N, zfWfrec r (ZFSet.zfNat k) H = F^[k] v := fun k hk ↦ by
    induction k with
    | zero =>
      rw [zfWfrec_eq hwf, ZFSet.zfNat_zero, Function.iterate_zero_apply]; exact zfNatCase_zero v _
    | succ k ih =>
      rw [zfWfrec_eq hwf, ← zfSucc_zfNat]; dsimp only [H]; rw [zfNatCase_succ]
      have hkm : ZFSet.zfNat.{u} k ∈ zfPreImage r {zfSucc (ZFSet.zfNat k)} := by
        rw [mem_zfPreImage_iff]
        refine ⟨_, ZFSet.mem_singleton.mpr rfl, pair_mem_zfMemrel_iff.mpr ⟨?_, ?_, ?_⟩⟩
        · rw [zfSucc_zfNat]; exact zfNat_mem_iff_lt.mpr (by omega)
        · rw [zfSucc_zfNat, zfSucc_zfNat]; exact zfNat_mem_iff_lt.mpr (by omega)
        · rw [zfSucc_zfNat]; exact zfNat_mem_iff_lt.mpr (Nat.lt_succ_self k)
      rw [zfApply_mkFn hkm, ih (Nat.le_of_succ_le hk), Function.iterate_succ_apply']
  rw [zfIterates_zfNat, hsub N le_rfl]

/-- Relativized natural-number case analysis `is_nat_case(M, a, isb, n, z)` (`§7.2`). -/
def isNatCase (M : ZFClass.{u}) (a : ZFSet.{u}) (isb : ZFSet.{u} → ZFSet.{u} → Prop)
    (n z : ZFSet.{u}) : Prop :=
  (isEmpty M n → z = a) ∧ (∀ m ∈ M, isSuccessor M m n → isb m z) ∧
  (isEmpty M n ∨ (∃ m ∈ M, isSuccessor M m n) ∨ isEmpty M z)

/-- Relativized recursion step `iterates_MH(M, isF, v, n, g, z)` for `iterates` (`§7.2`). -/
def iteratesMH (M : ZFClass.{u}) (isF : ZFSet.{u} → ZFSet.{u} → Prop)
    (v n g z : ZFSet.{u}) : Prop :=
  isNatCase M v (fun m u ↦ ∃ gm ∈ M, isFunApply M g m gm ∧ isF gm u) n z

/-- Relativized function iteration `is_iterates(M, isF, v, n, Z)` (`§7.2`). -/
def isIterates (M : ZFClass.{u}) (isF : ZFSet.{u} → ZFSet.{u} → Prop)
    (v n Z : ZFSet.{u}) : Prop :=
  ∃ sn ∈ M, ∃ msn ∈ M, isSuccessor M n sn ∧ isMemrel M sn msn ∧
    isWfrec M (iteratesMH M isF v) msn n Z

/-- Well-founded replacement schema `iterates_replacement(M, isF, v)` (`§7.2`). -/
def iteratesReplacement (M : ZFClass.{u}) (isF : ZFSet.{u} → ZFSet.{u} → Prop)
    (v : ZFSet.{u}) : Prop :=
  ∀ n ∈ M, n ∈ ZFSet.omega → wfrecReplacement M (iteratesMH M isF v) (zfMemrel (zfSucc n))

section IteratesAbs

variable {M : ZFClass.{u}} [hMB : IsMBasic M]

/-- Absoluteness of `isNatCase` inside `IsMTrivial` / `IsMBasic` models (`§7.2`). -/
theorem natCase_abs {a : ZFSet.{u}} {isb : ZFSet.{u} → ZFSet.{u} → Prop}
    {b : ZFSet.{u} → ZFSet.{u}} {n z : ZFSet.{u}}
    (hn : n ∈ M) (hz : z ∈ M) (hrel : relation1 M isb b) :
    isNatCase M a isb n z ↔ z = zfNatCase a b n := by
  by_cases h0 : n = ∅
  · subst h0
    have hns : ¬ ∃ m ∈ M, isSuccessor M m ∅ := fun ⟨m, hmM, hsm⟩ ↦ ZFSet.notMem_empty m
      (((successor_abs hmM empty_mem).mp hsm).symm ▸ (ZFSet.mem_insert m m : m ∈ zfSucc m))
    simp only [isNatCase, empty_abs empty_mem, forall_const, zfNatCase_zero]
    exact ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, fun m hmM hsm ↦ (hns ⟨m, hmM, hsm⟩).elim, .inl trivial⟩⟩
  · have hnemp : ¬ isEmpty M n := fun h ↦ h0 ((empty_abs hn).mp h)
    by_cases hs : ∃ m : ZFSet.{u}, n = zfSucc m
    · obtain ⟨m, rfl⟩ := hs; have hmM : m ∈ M := transM hn (ZFSet.mem_insert m m)
      have hex : ∃ m' ∈ M, isSuccessor M m' (zfSucc m) := ⟨m, hmM, (successor_abs hmM hn).mpr rfl⟩
      simp only [isNatCase, hnemp, false_imp_iff, true_and, hex, true_or, or_true, and_true,
        zfNatCase_succ]
      refine ⟨fun h ↦ (hrel m hmM z hz).mp (h m hmM ((successor_abs hmM hn).mpr rfl)), ?_⟩
      rintro rfl m' hm'M hsm'
      have hm'eq := zfSucc_injective ((successor_abs hm'M hn).mp hsm').symm
      subst hm'eq; exact (hrel m' hm'M _ hz).mpr rfl
    · have hns : ¬ ∃ m ∈ M, isSuccessor M m n := fun ⟨m, hmM, hsm⟩ ↦
        hs ⟨m, (successor_abs hmM hn).mp hsm⟩
      simp only [isNatCase, hnemp, false_imp_iff, true_and, false_or]
      rw [zfNatCase_eq_empty h0 hs, empty_abs hz]
      exact ⟨fun ⟨_, h⟩ ↦ h.resolve_left hns,
        fun h ↦ ⟨fun m hmM hsm ↦ (hns ⟨m, hmM, hsm⟩).elim, .inr h⟩⟩

private lemma zfNatCase_mem {a : ZFSet.{u}} {b : ZFSet.{u} → ZFSet.{u}} {n : ZFSet.{u}}
    (ha : a ∈ M) (hn : n ∈ M) (hb : ∀ m ∈ M, m ∈ n → b m ∈ M) : zfNatCase a b n ∈ M := by
  by_cases h0 : n = ∅
  · rw [h0, zfNatCase_zero]; exact ha
  · by_cases hs : ∃ m : ZFSet.{u}, n = zfSucc m
    · obtain ⟨m, rfl⟩ := hs; rw [zfNatCase_succ]
      exact hb m (transM hn (ZFSet.mem_insert m m)) (ZFSet.mem_insert m m)
    · rw [zfNatCase_eq_empty h0 hs]; exact empty_mem

private lemma iteratesMH_relation2 {isF : ZFSet.{u} → ZFSet.{u} → Prop} {F : ZFSet.{u} → ZFSet.{u}}
    {v : ZFSet.{u}} (hrel : relation1 M isF F) :
    relation2 M (iteratesMH M isF v) (fun m g ↦ zfNatCase v (fun k ↦ F (zfApply g k)) m) :=
  fun _ hm _ hg _ hz ↦ natCase_abs hm hz fun _ hk u hu ↦
    ⟨fun ⟨_, hgkM, hgk, hFu⟩ ↦ (funApply_abs hg hk hgkM).mp hgk ▸ (hrel _ hgkM u hu).mp hFu,
     fun heq ↦ have hgkM := funApply_mem hg hk
       ⟨_, hgkM, (funApply_abs hg hk hgkM).mpr rfl, (hrel _ hgkM _ hu).mpr heq⟩⟩

/-- Absoluteness of `isIterates` for `n ∈ ω` (`§7.2`). -/
theorem iterates_abs {isF : ZFSet.{u} → ZFSet.{u} → Prop} {F : ZFSet.{u} → ZFSet.{u}}
    {v n z : ZFSet.{u}} (hrep : iteratesReplacement M isF v) (hrel : relation1 M isF F)
    (hn : n ∈ ZFSet.omega) (hv : v ∈ M) (hz : z ∈ M) (hF : ∀ x ∈ M, F x ∈ M) :
    isIterates M isF v n z ↔ z = zfIterates F n v := by
  have hnM := transM hMB.omegaMem hn; have hsnM := succ_mem hnM; have hmsnM := zfMemrel_mem hsnM
  have hwf := zfWellfounded_zfMemrel (zfSucc n)
  have htr :=
    zfTransitiveRel_zfMemrel_of_isOrdinal (ZFSet.isOrdinal_succ (ZFSet.isOrdinal_omega.mem hn))
  have hH : ∀ x ∈ M, ∀ g ∈ M, zfFunction g → zfNatCase v (fun k ↦ F (zfApply g k)) x ∈ M :=
    fun _ hxM _ hgM _ ↦ zfNatCase_mem hv hxM fun _ hmM _ ↦ hF _ (funApply_mem hgM hmM)
  rw [zfIterates_eq_wfrec hn]; constructor
  · rintro ⟨_, hsnM', _, hmsnM', hsucc, hmem, hwfrec⟩
    rw [successor_abs hnM hsnM'] at hsucc; subst hsucc
    rw [memrel_abs hsnM hmsnM'] at hmem; subst hmem
    exact (wfrec_abs hwf htr hmsnM hnM hz (hrep n hnM hn) (iteratesMH_relation2 hrel) hH).mp hwfrec
  · exact fun heq ↦ ⟨_, hsnM, _, hmsnM, (successor_abs hnM hsnM).mpr rfl,
      (memrel_abs hsnM hmsnM).mpr rfl,
      (wfrec_abs hwf htr hmsnM hnM hz (hrep n hnM hn) (iteratesMH_relation2 hrel) hH).mpr heq⟩

/-- Closure of `IsMBasic` models under `zfIterates` for `n ∈ ω` (`§7.2`). -/
theorem zfIterates_mem {isF : ZFSet.{u} → ZFSet.{u} → Prop} {F : ZFSet.{u} → ZFSet.{u}}
    {v n : ZFSet.{u}} (hrep : iteratesReplacement M isF v) (hrel : relation1 M isF F)
    (hn : n ∈ ZFSet.omega) (hv : v ∈ M) (hF : ∀ x ∈ M, F x ∈ M) :
    zfIterates F n v ∈ M := by
  have hnM := transM hMB.omegaMem hn; rw [zfIterates_eq_wfrec hn]
  exact wfrec_mem (zfWellfounded_zfMemrel _)
    (zfTransitiveRel_zfMemrel_of_isOrdinal (ZFSet.isOrdinal_succ (ZFSet.isOrdinal_omega.mem hn)))
    (zfMemrel_mem (succ_mem hnM)) hnM (hrep n hnM hn) (iteratesMH_relation2 hrel)
    fun _ hxM _ hgM _ ↦ zfNatCase_mem hv hxM fun _ hmM _ ↦ hF _ (funApply_mem hgM hmM)

end IteratesAbs

end FunctionIteration

/-! ### 3. Lists, formulae, `hd`/`tl`/`nth`, and `IsMDatatypes` (§7.3) -/

section Datatypes

/-- Relativized list functor `is_list_functor(M, A, X, Z)` (`§7.3`). -/
def isListFunctor (M : ZFClass.{u}) (A X Z : ZFSet.{u}) : Prop :=
  ∃ n1 ∈ M, ∃ ax ∈ M, isNumber1 M n1 ∧ isCartProd M A X ax ∧ isSum M n1 ax Z

/-- Relativized finite list stage `is_list_N(M, A, n, Z)` (`§7.3`). -/
def isListN (M : ZFClass.{u}) (A n Z : ZFSet.{u}) : Prop :=
  ∃ zero ∈ M, isEmpty M zero ∧ isIterates M (isListFunctor M A) zero n Z

/-- Relativized membership in `list(A)` (`mem_list(M, A, l)`, `§7.3`). -/
def memList (M : ZFClass.{u}) (A l : ZFSet.{u}) : Prop :=
  ∃ n ∈ M, ∃ listn ∈ M, isFiniteOrdinal M n ∧ isListN M A n listn ∧ l ∈ listn

/-- Relativized `list(A)` (`is_list(M, A, Z)`, `§7.3`). -/
def isList (M : ZFClass.{u}) (A Z : ZFSet.{u}) : Prop :=
  ∀ l ∈ M, l ∈ Z ↔ memList M A l

/-- Relativized formula functor `is_formula_functor(M, X, Z)` (`§7.3`). -/
def isFormulaFunctor (M : ZFClass.{u}) (X Z : ZFSet.{u}) : Prop :=
  ∃ nat' ∈ M, ∃ nat2 ∈ M, ∃ nat22 ∈ M, ∃ xx ∈ M, ∃ xxx ∈ M,
    isOmega M nat' ∧ isCartProd M nat' nat' nat2 ∧ isSum M nat2 nat2 nat22 ∧
    isCartProd M X X xx ∧ isSum M xx X xxx ∧ isSum M nat22 xxx Z

/-- Relativized finite formula stage `is_formula_N(M, n, Z)` (`§7.3`). -/
def isFormulaN (M : ZFClass.{u}) (n Z : ZFSet.{u}) : Prop :=
  ∃ zero ∈ M, isEmpty M zero ∧ isIterates M (isFormulaFunctor M) zero n Z

/-- Relativized membership in `formula` (`mem_formula(M, p)`, `§7.3`). -/
def memFormula (M : ZFClass.{u}) (p : ZFSet.{u}) : Prop :=
  ∃ n ∈ M, ∃ formn ∈ M, isFiniteOrdinal M n ∧ isFormulaN M n formn ∧ p ∈ formn

/-- Relativized `formula` (`is_formula(M, Z)`, `§7.3`). -/
def isFormula (M : ZFClass.{u}) (Z : ZFSet.{u}) : Prop :=
  ∀ p ∈ M, p ∈ Z ↔ memFormula M p

/-- Relativized extended head `is_hd(M, x, z)` (`§7.3`). -/
def isHd (M : ZFClass.{u}) (x z : ZFSet.{u}) : Prop :=
  (∃ a ∈ M, ∃ l ∈ M, ∃ p ∈ M, isPair M a l p ∧ isInr M p x ∧ z = a) ∨
  ((¬ ∃ a ∈ M, ∃ l ∈ M, ∃ p ∈ M, isPair M a l p ∧ isInr M p x) ∧ isEmpty M z)

/-- Relativized extended tail `is_tl(M, x, z)` (`§7.3`). -/
def isTl (M : ZFClass.{u}) (x z : ZFSet.{u}) : Prop :=
  (∃ a ∈ M, ∃ l ∈ M, ∃ p ∈ M, isPair M a l p ∧ isInr M p x ∧ z = l) ∨
  ((¬ ∃ a ∈ M, ∃ l ∈ M, ∃ p ∈ M, isPair M a l p ∧ isInr M p x) ∧ isEmpty M z)

/-- Relativized `nth(n, l)` (`is_nth(M, n, l, Z)`, `§7.3`). -/
def isNth (M : ZFClass.{u}) (n l Z : ZFSet.{u}) : Prop :=
  ∃ X ∈ M, isIterates M (isTl M) l n X ∧ isHd M X Z

/-- Paulson's `M_datatypes` locale extending `IsMBasic` with the five strong replacement instances
for lists, formulae, and `nth` (`§7.3`). -/
class IsMDatatypes (M : ZFClass.{u}) : Prop extends IsMBasic M where
  /-- Iterated list-functor well-founded recursion replacement (`list_replacement1`). -/
  listIterRep : ∀ A ∈ M, iteratesReplacement M (isListFunctor M A) ∅
  /-- Sequence replacement for finite list stages (`list_replacement2`). -/
  listSeqRep : ∀ A ∈ M, StrongReplacementAx M (fun n z ↦ n ∈ ZFSet.omega ∧ isListN M A n z)
  /-- Iterated formula-functor well-founded recursion replacement (`formula_replacement1`). -/
  formulaIterRep : iteratesReplacement M (isFormulaFunctor M) ∅
  /-- Sequence replacement for finite formula stages (`formula_replacement2`). -/
  formulaSeqRep : StrongReplacementAx M (fun n z ↦ n ∈ ZFSet.omega ∧ isFormulaN M n z)
  /-- Iterated tail replacement for list indexing `nth` (`nth_replacement`). -/
  nthIterRep : ∀ l ∈ M, iteratesReplacement M (isTl M) l

section MBasicDatatypeHelpers

variable {M : ZFClass.{u}} [hMB : IsMBasic M]

private lemma zfSum_zfNat_one_eq_listFunctor (A X : ZFSet.{u}) :
    zfSum (ZFSet.zfNat 1) (A.prod X) = listFunctor A X := by
  ext z; rw [mem_zfSum_iff, mem_listFunctor_iff, zfNat_one_eq_singleton_empty]
  simp only [ZFSet.mem_singleton, ZFSet.mem_prod]; constructor
  · rintro (⟨_, rfl, rfl⟩ | ⟨_, ⟨a, ha, l, hl, rfl⟩, rfl⟩)
    exacts [.inl rfl, .inr ⟨a, ha, l, hl, rfl⟩]
  · rintro (rfl | ⟨a, ha, l, hl, rfl⟩)
    exacts [.inl ⟨∅, rfl, rfl⟩, .inr ⟨ZFSet.pair a l, ⟨a, ha, l, hl, rfl⟩, rfl⟩]

/-- Closure of `IsMBasic` models under `listFunctor A X`. -/
theorem listFunctor_mem {A X : ZFSet.{u}} (hA : A ∈ M) (hX : X ∈ M) : listFunctor A X ∈ M :=
  zfSum_mem singleton_empty_mem (prod_mem hA hX)

/-- Absoluteness of `isListFunctor` inside `IsMBasic` models (`§7.3`). -/
@[simp] theorem listFunctor_abs {A X Z : ZFSet.{u}} (hA : A ∈ M) (hX : X ∈ M) (hZ : Z ∈ M) :
    isListFunctor M A X Z ↔ Z = listFunctor A X := by
  refine ⟨?_, fun h ↦ ⟨_, zfNat_mem 1, _, prod_mem hA hX, (number1_abs (zfNat_mem 1)).mpr rfl,
      (cartprod_abs hA hX (prod_mem hA hX)).mpr rfl,
      by rwa [sum_abs (zfNat_mem 1) (prod_mem hA hX) hZ, zfSum_zfNat_one_eq_listFunctor]⟩⟩
  rintro ⟨_, hn1M, _, haxM, hn1, hax, hsum⟩
  rw [number1_abs hn1M] at hn1; subst hn1; rw [cartprod_abs hA hX haxM] at hax; subst hax
  rwa [sum_abs (zfNat_mem 1) (prod_mem hA hX) hZ, zfSum_zfNat_one_eq_listFunctor] at hsum

/-- Closure of `IsMBasic` models under `formulaFunctor X`. -/
theorem formulaFunctor_mem {X : ZFSet.{u}} (hX : X ∈ M) : formulaFunctor X ∈ M :=
  zfSum_mem (zfSum_mem (prod_mem hMB.omegaMem hMB.omegaMem) (prod_mem hMB.omegaMem hMB.omegaMem))
    (zfSum_mem (prod_mem hX hX) hX)

/-- Absoluteness of `isFormulaFunctor` inside `IsMBasic` models (`§7.3`). -/
@[simp] theorem formulaFunctor_abs {X Z : ZFSet.{u}} (hX : X ∈ M) (hZ : Z ∈ M) :
    isFormulaFunctor M X Z ↔ Z = formulaFunctor X := by
  have h2M := prod_mem hMB.omegaMem hMB.omegaMem; have h22M := zfSum_mem h2M h2M
  have hxxM := prod_mem hX hX; have hxxxM := zfSum_mem hxxM hX
  refine ⟨?_, fun h ↦ ⟨_, hMB.omegaMem, _, h2M, _, h22M, _, hxxM, _, hxxxM,
      (omega_abs hMB.omegaMem).mpr rfl, (cartprod_abs hMB.omegaMem hMB.omegaMem h2M).mpr rfl,
      (sum_abs h2M h2M h22M).mpr rfl, (cartprod_abs hX hX hxxM).mpr rfl,
      (sum_abs hxxM hX hxxxM).mpr rfl, by rwa [sum_abs h22M hxxxM hZ]⟩⟩
  rintro ⟨_, hnatM, _, hnat2M, _, hnat22M, _, hxxM', _, hxxxM', hnat, h2, h22, hx2, hx3, hsum⟩
  rw [omega_abs hnatM] at hnat; subst hnat
  rw [cartprod_abs hMB.omegaMem hMB.omegaMem hnat2M] at h2; subst h2
  rw [sum_abs h2M h2M hnat22M] at h22; subst h22; rw [cartprod_abs hX hX hxxM'] at hx2; subst hx2
  rw [sum_abs hxxM hX hxxxM'] at hx3; subst hx3; rwa [sum_abs h22M hxxxM hZ] at hsum

private lemma exists_pair_inr_iff {x : ZFSet.{u}} (hx : x ∈ M) :
    (∃ a ∈ M, ∃ l ∈ M, ∃ p ∈ M, isPair M a l p ∧ isInr M p x) ↔
      ∃ a l : ZFSet.{u}, x = zfCons a l := by
  refine ⟨fun ⟨a, _, l, _, p, hpM, hpair, hinr⟩ ↦ ?_, fun ⟨a, l, h⟩ ↦ ?_⟩
  · rw [inr_abs hx] at hinr; rw [pair_abs hpM] at hpair
    exact ⟨a, l, hinr.trans (congrArg zfInr hpair)⟩
  · subst h; have hpM := (pair_mem_iff.mp hx).2; obtain ⟨haM, hlM⟩ := pair_mem_iff.mp hpM
    exact ⟨a, haM, l, hlM, _, hpM, (pair_abs hpM).mpr rfl, (inr_abs hx).mpr rfl⟩

private lemma zfHd'_of_not_zfCons {x : ZFSet.{u}} (h : ¬ ∃ a l : ZFSet.{u}, x = zfCons a l) :
    zfHd' x = ∅ := by
  classical change (if ∃ a l : ZFSet.{u}, x = zfCons a l then _ else ∅) = ∅; simp [h]

private lemma zfTl'_of_not_zfCons {x : ZFSet.{u}} (h : ¬ ∃ a l : ZFSet.{u}, x = zfCons a l) :
    zfTl' x = ∅ := by
  classical change (if ∃ a l : ZFSet.{u}, x = zfCons a l then _ else ∅) = ∅; simp [h]

/-- Closure of `IsMTrivial` / `IsMBasic` models under `zfHd'`. -/
theorem zfHd'_mem {x : ZFSet.{u}} (hx : x ∈ M) : zfHd' x ∈ M := by
  classical by_cases h : ∃ a l : ZFSet.{u}, x = zfCons a l
  · obtain ⟨a, l, rfl⟩ := h; rw [zfHd'_zfCons]; exact (pair_mem_iff.mp (pair_mem_iff.mp hx).2).1
  · exact (zfHd'_of_not_zfCons h) ▸ empty_mem

/-- Absoluteness of `isHd` inside `IsMBasic` models (`§7.3`). -/
@[simp] theorem hd_abs {x z : ZFSet.{u}} (hx : x ∈ M) (hz : z ∈ M) :
    isHd M x z ↔ z = zfHd' x := by
  classical by_cases h : ∃ a l : ZFSet.{u}, x = zfCons a l
  · obtain ⟨a, l, rfl⟩ := h; have hex := (exists_pair_inr_iff hx).mpr ⟨a, l, rfl⟩
    rw [zfHd'_zfCons]; simp only [isHd, hex, not_true_eq_false, false_and, or_false]
    refine ⟨fun ⟨_, _, _, _, _, hpM, hp, hinr, hza⟩ ↦ ?_, fun hza ↦ ?_⟩
    · rw [inr_abs hx] at hinr; rw [pair_abs hpM] at hp
      exact hza.trans (zfCons_inj.mp (hinr.trans (congrArg zfInr hp))).1.symm
    · have hpM := (pair_mem_iff.mp hx).2; obtain ⟨haM, hlM⟩ := pair_mem_iff.mp hpM
      exact ⟨a, haM, l, hlM, _, hpM, (pair_abs hpM).mpr rfl, (inr_abs hx).mpr rfl, hza⟩
  · have hnex : ¬ ∃ a ∈ M, ∃ l ∈ M, ∃ p ∈ M, isPair M a l p ∧ isInr M p x :=
      fun hh ↦ h ((exists_pair_inr_iff hx).mp hh)
    rw [zfHd'_of_not_zfCons h]; simp only [isHd, hnex, not_false_eq_true, true_and, empty_abs hz]
    exact ⟨fun hh ↦ hh.elim (fun ⟨a, ha, l, hl, p, hp, h1, h2, _⟩ ↦
      (hnex ⟨a, ha, l, hl, p, hp, h1, h2⟩).elim) id, .inr⟩

/-- Closure of `IsMTrivial` / `IsMBasic` models under `zfTl'`. -/
theorem zfTl'_mem {x : ZFSet.{u}} (hx : x ∈ M) : zfTl' x ∈ M := by
  classical by_cases h : ∃ a l : ZFSet.{u}, x = zfCons a l
  · obtain ⟨a, l, rfl⟩ := h; rw [zfTl'_zfCons]; exact (pair_mem_iff.mp (pair_mem_iff.mp hx).2).2
  · exact (zfTl'_of_not_zfCons h) ▸ empty_mem

/-- Absoluteness of `isTl` inside `IsMBasic` models (`§7.3`). -/
@[simp] theorem tl_abs {x z : ZFSet.{u}} (hx : x ∈ M) (hz : z ∈ M) :
    isTl M x z ↔ z = zfTl' x := by
  classical by_cases h : ∃ a l : ZFSet.{u}, x = zfCons a l
  · obtain ⟨a, l, rfl⟩ := h; have hex := (exists_pair_inr_iff hx).mpr ⟨a, l, rfl⟩
    rw [zfTl'_zfCons]; simp only [isTl, hex, not_true_eq_false, false_and, or_false]
    refine ⟨fun ⟨_, _, _, _, _, hpM, hp, hinr, hzl⟩ ↦ ?_, fun hzl ↦ ?_⟩
    · rw [inr_abs hx] at hinr; rw [pair_abs hpM] at hp
      exact hzl.trans (zfCons_inj.mp (hinr.trans (congrArg zfInr hp))).2.symm
    · have hpM := (pair_mem_iff.mp hx).2; obtain ⟨haM, hlM⟩ := pair_mem_iff.mp hpM
      exact ⟨a, haM, l, hlM, _, hpM, (pair_abs hpM).mpr rfl, (inr_abs hx).mpr rfl, hzl⟩
  · have hnex : ¬ ∃ a ∈ M, ∃ l ∈ M, ∃ p ∈ M, isPair M a l p ∧ isInr M p x :=
      fun hh ↦ h ((exists_pair_inr_iff hx).mp hh)
    rw [zfTl'_of_not_zfCons h]; simp only [isTl, hnex, not_false_eq_true, true_and, empty_abs hz]
    exact ⟨fun hh ↦ hh.elim (fun ⟨a, ha, l, hl, p, hp, h1, h2, _⟩ ↦
      (hnex ⟨a, ha, l, hl, p, hp, h1, h2⟩).elim) id, .inr⟩

end MBasicDatatypeHelpers

section MDatatypesTheory

variable {M : ZFClass.{u}} [hMD : IsMDatatypes M]

/-- Closure of `IsMDatatypes` models under `listN A n` (`§7.3`). -/
theorem listN_mem {A : ZFSet.{u}} (hA : A ∈ M) (n : ℕ) : listN A n ∈ M := by
  rw [listN_eq_iterate, ← zfIterates_zfNat (listFunctor A) n ∅]
  exact zfIterates_mem (hMD.listIterRep A hA) (fun _ hXM _ hZM ↦ listFunctor_abs hA hXM hZM)
    (ZFSet.zfNat_mem_omega n) empty_mem fun _ hXM ↦ listFunctor_mem hA hXM

/-- Absoluteness of `isListN` inside `IsMDatatypes` models (`§7.3`). -/
@[simp] theorem listN_abs {A n Z : ZFSet.{u}} (hA : A ∈ M) (hn : n ∈ ZFSet.omega)
    (hZ : Z ∈ M) : isListN M A n Z ↔ Z = listN A (zfToNat n) := by
  have hrel : relation1 M (isListFunctor M A) (listFunctor A) :=
    fun _ hXM _ hYM ↦ listFunctor_abs hA hXM hYM
  have hF : ∀ X ∈ M, listFunctor A X ∈ M := fun _ hXM ↦ listFunctor_mem hA hXM
  refine ⟨fun ⟨_, hzeroM, hzero, hiter⟩ ↦ ?_, fun heq ↦
    ⟨∅, empty_mem, (empty_abs empty_mem).mpr rfl, by
      rwa [iterates_abs (hMD.listIterRep A hA) hrel hn empty_mem hZ hF,
        zfIterates_eq_iterate hn, ← listN_eq_iterate]⟩⟩
  rw [empty_abs hzeroM] at hzero; subst hzero
  rwa [iterates_abs (hMD.listIterRep A hA) hrel hn empty_mem hZ hF,
    zfIterates_eq_iterate hn, ← listN_eq_iterate] at hiter

/-- Absoluteness of `memList` inside `IsMDatatypes` models (`§7.3`). -/
@[simp] theorem memList_abs {A l : ZFSet.{u}} (hA : A ∈ M) : memList M A l ↔ l ∈ zfList A := by
  refine ⟨fun ⟨n, hnM, _, hlistnM, hfin, hln, hl⟩ ↦ ?_, fun hl ↦ ?_⟩
  · rw [finiteOrdinal_abs hnM] at hfin; rw [listN_abs hA hfin hlistnM] at hln; subst hln
    exact mem_zfList_iff_exists_listN.mpr ⟨zfToNat n, hl⟩
  · obtain ⟨k, hlk⟩ := mem_zfList_iff_exists_listN.mp hl
    have hnM := zfNat_mem (M := M) k; have hlnM := listN_mem hA k
    refine ⟨_, hnM, _, hlnM, (finiteOrdinal_abs hnM).mpr (ZFSet.zfNat_mem_omega k), ?_, hlk⟩
    rw [listN_abs hA (ZFSet.zfNat_mem_omega k) hlnM, zfToNat_zfNat]

/-- Closure of `IsMDatatypes` models under `zfList A` (`§7.3`). -/
theorem zfList_mem {A : ZFSet.{u}} (hA : A ∈ M) : zfList A ∈ M := by
  obtain ⟨Y, hYM, hY⟩ := hMD.listSeqRep A hA ZFSet.omega hMD.toIsMBasic.omegaMem
    fun _ _ _ _ hz1M _ hz2M ⟨hn, h1⟩ ⟨_, h2⟩ ↦
      ((listN_abs hA hn hz1M).mp h1).trans ((listN_abs hA hn hz2M).mp h2).symm
  have heq : zfList A = ⋃₀ Y := ZFSet.ext fun l ↦ by
    rw [mem_zfList_iff_exists_listN, ZFSet.mem_sUnion]; constructor
    · rintro ⟨k, hlk⟩; have hlnM := listN_mem hA k; have hkO := ZFSet.zfNat_mem_omega.{u} k
      exact ⟨_, (hY _ hlnM).mpr ⟨_, zfNat_mem k, hkO, hkO,
        (listN_abs hA hkO hlnM).mpr (by rw [zfToNat_zfNat])⟩, hlk⟩
    · rintro ⟨S, hSY, hlS⟩; have hSM := transM hYM hSY
      obtain ⟨n, _, hn, _, hln⟩ := (hY S hSM).mp hSY
      exact ⟨zfToNat n, (listN_abs hA hn hSM).mp hln ▸ hlS⟩
  exact heq ▸ sUnion_mem hYM

/-- Absoluteness of `isList` inside `IsMDatatypes` models (`§7.3`). -/
@[simp] theorem list_abs {A Z : ZFSet.{u}} (hA : A ∈ M) (hZ : Z ∈ M) :
    isList M A Z ↔ Z = zfList A := by
  refine ⟨fun h ↦ ZFSet.ext fun l ↦ ⟨fun hlZ ↦ (memList_abs hA).mp ((h l (transM hZ hlZ)).mp hlZ),
    fun hl ↦ (h l (transM (zfList_mem hA) hl)).mpr ((memList_abs hA).mpr hl)⟩, ?_⟩
  rintro rfl l _; exact (memList_abs hA).symm

/-- Closure of `IsMDatatypes` models under `formulaN n` (`§7.3`). -/
theorem formulaN_mem (n : ℕ) : formulaN.{u} n ∈ M := by
  rw [formulaN_eq_iterate, ← zfIterates_zfNat formulaFunctor n ∅]
  exact zfIterates_mem hMD.formulaIterRep (fun _ hXM _ hZM ↦ formulaFunctor_abs hXM hZM)
    (ZFSet.zfNat_mem_omega n) empty_mem fun _ hXM ↦ formulaFunctor_mem hXM

/-- Absoluteness of `isFormulaN` inside `IsMDatatypes` models (`§7.3`). -/
@[simp] theorem formulaN_abs {n Z : ZFSet.{u}} (hn : n ∈ ZFSet.omega) (hZ : Z ∈ M) :
    isFormulaN M n Z ↔ Z = formulaN (zfToNat n) := by
  have hrel : relation1 M (isFormulaFunctor M) formulaFunctor :=
    fun _ hXM _ hYM ↦ formulaFunctor_abs hXM hYM
  have hF : ∀ X ∈ M, formulaFunctor X ∈ M := fun _ hXM ↦ formulaFunctor_mem hXM
  refine ⟨fun ⟨_, hzeroM, hzero, hiter⟩ ↦ ?_, fun heq ↦
    ⟨∅, empty_mem, (empty_abs empty_mem).mpr rfl, by
      rwa [iterates_abs hMD.formulaIterRep hrel hn empty_mem hZ hF,
        zfIterates_eq_iterate hn, ← formulaN_eq_iterate]⟩⟩
  rw [empty_abs hzeroM] at hzero; subst hzero
  rwa [iterates_abs hMD.formulaIterRep hrel hn empty_mem hZ hF,
    zfIterates_eq_iterate hn, ← formulaN_eq_iterate] at hiter

/-- Absoluteness of `memFormula` inside `IsMDatatypes` models (`§7.3`). -/
@[simp] theorem memFormula_abs {p : ZFSet.{u}} : memFormula M p ↔ p ∈ zfFormula := by
  refine ⟨fun ⟨n, hnM, _, hfnM, hfin, hfn, hp⟩ ↦ ?_, fun hp ↦ ?_⟩
  · rw [finiteOrdinal_abs hnM] at hfin; rw [formulaN_abs hfin hfnM] at hfn; subst hfn
    exact mem_zfFormula_iff_exists_formulaN.mpr ⟨zfToNat n, hp⟩
  · obtain ⟨k, hpk⟩ := mem_zfFormula_iff_exists_formulaN.mp hp
    have hnM := zfNat_mem (M := M) k; have hfnM := formulaN_mem (M := M) k
    refine ⟨_, hnM, _, hfnM, (finiteOrdinal_abs hnM).mpr (ZFSet.zfNat_mem_omega k), ?_, hpk⟩
    rw [formulaN_abs (ZFSet.zfNat_mem_omega k) hfnM, zfToNat_zfNat]

/-- Closure of `IsMDatatypes` models under `zfFormula` (`§7.3`). -/
theorem zfFormula_mem : (zfFormula.{u}) ∈ M := by
  obtain ⟨Y, hYM, hY⟩ := hMD.formulaSeqRep ZFSet.omega hMD.toIsMBasic.omegaMem
    fun _ _ _ _ hz1M _ hz2M ⟨hn, h1⟩ ⟨_, h2⟩ ↦
      ((formulaN_abs hn hz1M).mp h1).trans ((formulaN_abs hn hz2M).mp h2).symm
  have heq : zfFormula.{u} = ⋃₀ Y := ZFSet.ext fun p ↦ by
    rw [mem_zfFormula_iff_exists_formulaN, ZFSet.mem_sUnion]; constructor
    · rintro ⟨k, hpk⟩; have hfnM := formulaN_mem (M := M) k; have hkO := ZFSet.zfNat_mem_omega.{u} k
      exact ⟨_, (hY _ hfnM).mpr ⟨_, zfNat_mem k, hkO, hkO,
        (formulaN_abs hkO hfnM).mpr (by rw [zfToNat_zfNat])⟩, hpk⟩
    · rintro ⟨S, hSY, hpS⟩; have hSM := transM hYM hSY
      obtain ⟨n, _, hn, _, hfn⟩ := (hY S hSM).mp hSY
      exact ⟨zfToNat n, (formulaN_abs hn hSM).mp hfn ▸ hpS⟩
  exact heq ▸ sUnion_mem hYM

/-- Absoluteness of `isFormula` inside `IsMDatatypes` models (`§7.3`). -/
@[simp] theorem formula_abs {Z : ZFSet.{u}} (hZ : Z ∈ M) : isFormula M Z ↔ Z = zfFormula := by
  refine ⟨fun h ↦ ZFSet.ext fun p ↦ ⟨fun hpZ ↦ memFormula_abs.mp ((h p (transM hZ hpZ)).mp hpZ),
    fun hp ↦ (h p (transM zfFormula_mem hp)).mpr (memFormula_abs.mpr hp)⟩, ?_⟩
  rintro rfl p _; exact memFormula_abs.symm

/-- Express `zfNth` on `n ∈ ω` via `zfIterates zfTl'` and `zfHd'` (`§7.3`). -/
theorem zfNth_eq_zfIterates_zfTl' {n l : ZFSet.{u}} (hn : n ∈ ZFSet.omega) :
    zfNth n l = zfHd' (zfIterates zfTl' n l) := by
  obtain ⟨k, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hn; rw [zfNth_zfNat, zfIterates_zfNat]

/-- Closure of `IsMDatatypes` models under `zfNth` (`§7.3`). -/
theorem zfNth_mem {n l : ZFSet.{u}} (hn : n ∈ ZFSet.omega) (hl : l ∈ M) : zfNth n l ∈ M := by
  rw [zfNth_eq_zfIterates_zfTl' hn]
  exact zfHd'_mem (zfIterates_mem (hMD.nthIterRep l hl) (fun _ hx _ hz ↦ tl_abs hx hz) hn hl
    fun _ hx ↦ zfTl'_mem hx)

/-- Absoluteness of `isNth` for arbitrary `l ∈ M` (`§7.3`). -/
theorem nth_abs_of_mem {n l Z : ZFSet.{u}} (hn : n ∈ ZFSet.omega) (hl : l ∈ M) (hZ : Z ∈ M) :
    isNth M n l Z ↔ Z = zfNth n l := by
  have hrel : relation1 M (isTl M) zfTl' := fun _ hx _ hy ↦ tl_abs hx hy
  have hF : ∀ x ∈ M, zfTl' x ∈ M := fun _ hx ↦ zfTl'_mem hx
  rw [zfNth_eq_zfIterates_zfTl' hn]; constructor
  · rintro ⟨_, hXM, hiter, hhd⟩
    rw [iterates_abs (hMD.nthIterRep l hl) hrel hn hl hXM hF] at hiter
    rw [hd_abs hXM hZ] at hhd; rw [hhd, hiter]
  · intro heq; have hXM := zfIterates_mem (hMD.nthIterRep l hl) hrel hn hl hF
    exact ⟨_, hXM, (iterates_abs (hMD.nthIterRep l hl) hrel hn hl hXM hF).mpr rfl,
      (hd_abs hXM hZ).mpr heq⟩

/-- Absoluteness of `isNth` on `l ∈ zfList A` (`§7.3`). -/
theorem nth_abs {A n l Z : ZFSet.{u}} (hA : A ∈ M) (hn : n ∈ ZFSet.omega)
    (hl : l ∈ zfList A) (hZ : Z ∈ M) : isNth M n l Z ↔ Z = zfNth n l :=
  nth_abs_of_mem hn (transM (zfList_mem hA) hl) hZ

end MDatatypesTheory

private lemma univ_strongReplacementAx (P : ZFSet.{u} → ZFSet.{u} → Prop) :
    StrongReplacementAx (Set.univ : ZFClass.{u}) P :=
  strongReplacementAx_of_replacement_of_separation (instIsMBasicUniv.replacement P) fun A _ z _ ↦
    ⟨z.sep (fun b ↦ ∃ x ∈ (Set.univ : ZFClass.{u}), x ∈ A ∧ P x b), Set.mem_univ _,
      fun _ _ ↦ ZFSet.mem_sep⟩

/-- The ambient universe `Set.univ` satisfies `IsMDatatypes`. -/
instance instIsMDatatypesUniv : IsMDatatypes (Set.univ : ZFClass.{u}) where
  listIterRep _ _ _ _ _ := univ_strongReplacementAx _
  listSeqRep _ _ := univ_strongReplacementAx _
  formulaIterRep _ _ _ := univ_strongReplacementAx _
  formulaSeqRep := univ_strongReplacementAx _
  nthIterRep _ _ _ _ _ := univ_strongReplacementAx _

end Datatypes

/-! ### 4. Absoluteness of `∈`-closure and `transrec` (§7.4–§7.5) -/

section EcloseAndTransrec

/-- `ZFSet.iteratedSUnion n A` equals `zfIterates ZFSet.sUnion (ZFSet.zfNat n) A` (`§7.4`). -/
theorem iteratedSUnion_eq_zfIterates (n : ℕ) (A : ZFSet.{u}) :
    ZFSet.iteratedSUnion n A = zfIterates ZFSet.sUnion (ZFSet.zfNat n) A := by
  rw [ZFSet.iteratedSUnion_def, zfIterates_zfNat]

/-- Bridge between `ZFSet.transitiveClosure` and `zfIterates ZFSet.sUnion` (`§7.4`). -/
theorem transitiveClosure_eq_iUnion_zfIterates (A : ZFSet.{u}) :
    A.transitiveClosure = ⋃ n : ULift.{u} ℕ, zfIterates ZFSet.sUnion (ZFSet.zfNat n.down) A := by
  rw [ZFSet.transitiveClosure_def]; ext z
  simp only [ZFSet.mem_iUnion, iteratedSUnion_eq_zfIterates]

/-- Relativized membership in the `∈`-closure `mem_eclose(M, A, u)` (`§7.4`). -/
def memEclose (M : ZFClass.{u}) (A u : ZFSet.{u}) : Prop :=
  ∃ n ∈ M, ∃ en ∈ M, isFiniteOrdinal M n ∧ isIterates M (isBigUnion M) A n en ∧ u ∈ en

/-- Relativized `∈`-closure `is_eclose(M, A, Z)` (`§7.4`). -/
def isEclose (M : ZFClass.{u}) (A Z : ZFSet.{u}) : Prop :=
  ∀ u ∈ M, u ∈ Z ↔ memEclose M A u

/-- Paulson's `M_eclose` extension adding the two strong replacement instances for `∈`-closure
(`§7.4`). -/
class IsMEclose (M : ZFClass.{u}) : Prop extends IsMDatatypes M where
  /-- Iterated union replacement for `eclose` (`eclose_replacement1`). -/
  ecloseIterRep : ∀ A ∈ M, iteratesReplacement M (isBigUnion M) A
  /-- Sequence replacement for finite union stages of `eclose` (`eclose_replacement2`). -/
  ecloseSeqRep : ∀ A ∈ M,
    StrongReplacementAx M (fun n z ↦ n ∈ ZFSet.omega ∧ isIterates M (isBigUnion M) A n z)

/-- The ambient universe `Set.univ` satisfies `IsMEclose`. -/
instance instIsMEcloseUniv : IsMEclose (Set.univ : ZFClass.{u}) where
  ecloseIterRep _ _ _ _ _ := univ_strongReplacementAx _
  ecloseSeqRep _ _ := univ_strongReplacementAx _

section MEcloseTheory

variable {M : ZFClass.{u}} [hME : IsMEclose M]

private lemma bigUnion_relation1 : relation1 M (isBigUnion M) ZFSet.sUnion :=
  fun _ hx _ hz ↦ bigUnion_abs hx hz

private lemma iteratedSUnion_mem {A : ZFSet.{u}} (hA : A ∈ M) (k : ℕ) :
    ZFSet.iteratedSUnion k A ∈ M := by
  rw [iteratedSUnion_eq_zfIterates]
  exact zfIterates_mem (hME.ecloseIterRep A hA) bigUnion_relation1 (ZFSet.zfNat_mem_omega k) hA
    fun _ hx ↦ sUnion_mem hx

/-- Absoluteness of `memEclose` inside `IsMEclose` models (`§7.4`). -/
@[simp] theorem memEclose_abs {A u : ZFSet.{u}} (hA : A ∈ M) :
    memEclose M A u ↔ u ∈ A.transitiveClosure := by
  refine ⟨fun ⟨n, hnM, en, henM, hfin, hiter, hu⟩ ↦ ?_, fun hu ↦ ?_⟩
  · rw [finiteOrdinal_abs hnM] at hfin
    rw [iterates_abs (hME.ecloseIterRep A hA) bigUnion_relation1 hfin hA henM
      fun _ hx ↦ sUnion_mem hx, zfIterates_eq_iterate hfin, ← ZFSet.iteratedSUnion_def] at hiter
    subst hiter; exact ZFSet.mem_transitiveClosure_iff.mpr ⟨zfToNat n, hu⟩
  · obtain ⟨k, huk⟩ := ZFSet.mem_transitiveClosure_iff.mp hu
    have hnM := zfNat_mem (M := M) k; have henM := iteratedSUnion_mem hA k
    refine ⟨_, hnM, _, henM, (finiteOrdinal_abs hnM).mpr (ZFSet.zfNat_mem_omega k), ?_, huk⟩
    rw [iterates_abs (hME.ecloseIterRep A hA) bigUnion_relation1 (ZFSet.zfNat_mem_omega k) hA
      henM fun _ hx ↦ sUnion_mem hx, iteratedSUnion_eq_zfIterates]

/-- Closure of `IsMEclose` models under `ZFSet.transitiveClosure` (`§7.4`). -/
theorem eclose_mem {A : ZFSet.{u}} (hA : A ∈ M) : A.transitiveClosure ∈ M := by
  obtain ⟨Y, hYM, hY⟩ := hME.ecloseSeqRep A hA ZFSet.omega hME.toIsMDatatypes.omegaMem
    fun _ _ _ _ hz1M _ hz2M ⟨hn, h1⟩ ⟨_, h2⟩ ↦
      ((iterates_abs (hME.ecloseIterRep A hA) bigUnion_relation1 hn hA hz1M
          fun _ hx ↦ sUnion_mem hx).mp h1).trans
        ((iterates_abs (hME.ecloseIterRep A hA) bigUnion_relation1 hn hA hz2M
          fun _ hx ↦ sUnion_mem hx).mp h2).symm
  have heq : A.transitiveClosure = ⋃₀ Y := ZFSet.ext fun u ↦ by
    rw [ZFSet.mem_transitiveClosure_iff, ZFSet.mem_sUnion]; constructor
    · rintro ⟨k, huk⟩; have hSM := iteratedSUnion_mem hA k; have hkO := ZFSet.zfNat_mem_omega.{u} k
      exact ⟨_, (hY _ hSM).mpr ⟨_, zfNat_mem k, hkO, hkO, (iterates_abs (hME.ecloseIterRep A hA)
        bigUnion_relation1 hkO hA hSM fun _ hx ↦ sUnion_mem hx).mpr
        (iteratedSUnion_eq_zfIterates k A)⟩, huk⟩
    · rintro ⟨S, hSY, huS⟩; have hSM := transM hYM hSY
      obtain ⟨n, _, hn, _, hiter⟩ := (hY S hSM).mp hSY
      rw [iterates_abs (hME.ecloseIterRep A hA) bigUnion_relation1 hn hA hSM
        fun _ hx ↦ sUnion_mem hx, zfIterates_eq_iterate hn, ← ZFSet.iteratedSUnion_def] at hiter
      exact ⟨zfToNat n, hiter ▸ huS⟩
  exact heq ▸ sUnion_mem hYM

/-- Absoluteness of `isEclose` inside `IsMEclose` models (`§7.4`). -/
@[simp] theorem eclose_abs {A Z : ZFSet.{u}} (hA : A ∈ M) (hZ : Z ∈ M) :
    isEclose M A Z ↔ Z = A.transitiveClosure := by
  refine ⟨fun h ↦ ZFSet.ext fun u ↦
      ⟨fun huZ ↦ (memEclose_abs hA).mp ((h u (transM hZ huZ)).mp huZ),
       fun hu ↦ (h u (transM (eclose_mem hA) hu)).mpr ((memEclose_abs hA).mpr hu)⟩, ?_⟩
  rintro rfl u _; exact (memEclose_abs hA).symm

/-- Relativized `∈`-recursion `is_transrec(M, MH, a, z)` (`§7.5`). -/
def isTransrec (M : ZFClass.{u}) (MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (a z : ZFSet.{u}) : Prop :=
  ∃ sa ∈ M, ∃ esa ∈ M, ∃ mesa ∈ M,
    isUpair M a a sa ∧ isEclose M sa esa ∧ isMemrel M esa mesa ∧ isWfrec M MH mesa a z

/-- Well-founded replacement instance `transrec_replacement(M, MH, a)` (`§7.5`). -/
def transrecReplacement (M : ZFClass.{u})
    (MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) (a : ZFSet.{u}) : Prop :=
  wfrecReplacement M MH (zfMemrel (ZFSet.transitiveClosure {a}))

private lemma isOrdinal_transitiveClosure_singleton {i : ZFSet.{u}} (hi : i.IsOrdinal) :
    (ZFSet.transitiveClosure ({i} : ZFSet.{u})).IsOrdinal := by
  rw [ZFSet.transitiveClosure_singleton, hi.isTransitive.transitiveClosure_eq]
  exact ZFSet.isOrdinal_succ hi

/-- Absoluteness of `isTransrec` for ordinals inside `IsMEclose` models (`§7.5`). -/
theorem transrec_abs {MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {i z : ZFSet.{u}}
    (hrep : transrecReplacement M MH i)
    (hrel : ∀ x ∈ M, ∀ g ∈ M, ∀ y ∈ M, MH x g y ↔ y = H x g)
    (hi : i.IsOrdinal) (hiM : i ∈ M) (hzM : z ∈ M)
    (hH : ∀ x ∈ M, ∀ g ∈ M, zfFunction g → H x g ∈ M) :
    isTransrec M MH i z ↔ z = zfTransrec i H := by
  let S := ZFSet.transitiveClosure ({i} : ZFSet.{u}); let r := zfMemrel S
  have hsiM : ({i} : ZFSet.{u}) ∈ M := singleton_mem hiM
  have hSM := eclose_mem hsiM; have hrM := zfMemrel_mem hSM
  have hwf := zfWellfounded_zfMemrel S
  have htr := zfTransitiveRel_zfMemrel_of_isOrdinal (isOrdinal_transitiveClosure_singleton hi)
  have heq : ({i, i} : ZFSet.{u}) = {i} := by ext; simp
  constructor
  · rintro ⟨_, hsaM, _, hesaM, _, hmesaM, hsa, hesa, hmesa, hwfrec⟩
    rw [upair_abs hsaM, heq] at hsa; subst hsa; rw [eclose_abs hsiM hesaM] at hesa; subst hesa
    rw [memrel_abs hSM hmesaM] at hmesa; subst hmesa
    exact (wfrec_abs hwf htr hrM hiM hzM hrep hrel hH).mp hwfrec
  · exact fun hz ↦ ⟨{i}, hsiM, S, hSM, r, hrM, (upair_abs hsiM).mpr heq.symm,
      (eclose_abs hsiM hSM).mpr rfl, (memrel_abs hSM hrM).mpr rfl,
      (wfrec_abs hwf htr hrM hiM hzM hrep hrel hH).mpr hz⟩

/-- Closure of `IsMEclose` models under `zfTransrec` for ordinals (`§7.5`). -/
theorem transrec_mem {MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {i : ZFSet.{u}}
    (hrep : transrecReplacement M MH i)
    (hrel : ∀ x ∈ M, ∀ g ∈ M, ∀ y ∈ M, MH x g y ↔ y = H x g)
    (hi : i.IsOrdinal) (hiM : i ∈ M)
    (hH : ∀ x ∈ M, ∀ g ∈ M, zfFunction g → H x g ∈ M) :
    zfTransrec i H ∈ M :=
  wfrec_mem (zfWellfounded_zfMemrel _)
    (zfTransitiveRel_zfMemrel_of_isOrdinal (isOrdinal_transitiveClosure_singleton hi))
    (zfMemrel_mem (eclose_mem (singleton_mem hiM))) hiM hrep hrel hH

end MEcloseTheory

end EcloseAndTransrec

/-! ### 5. Formula depth and `formula_rec` absoluteness (§7.6) -/

section FormulaRecAbsoluteness

/-- Relativized formula depth `is_depth(M, p, n)` (`§7.6`). -/
def isDepth (M : ZFClass.{u}) (p n : ZFSet.{u}) : Prop :=
  ∃ sn ∈ M, ∃ fn ∈ M, ∃ fsn ∈ M,
    isFormulaN M n fn ∧ p ∉ fn ∧ isSuccessor M n sn ∧ isFormulaN M sn fsn ∧ p ∈ fsn

/-- Relativized `Member(x, y)` constructor (`§7.6`). -/
def isMember (M : ZFClass.{u}) (x y z : ZFSet.{u}) : Prop :=
  ∃ p ∈ M, ∃ u ∈ M, isPair M x y p ∧ isInl M p u ∧ isInl M u z

/-- Relativized `Equal(x, y)` constructor (`§7.6`). -/
def isEqual (M : ZFClass.{u}) (x y z : ZFSet.{u}) : Prop :=
  ∃ p ∈ M, ∃ u ∈ M, isPair M x y p ∧ isInr M p u ∧ isInl M u z

/-- Relativized `Nand(p, q)` constructor (`§7.6`). -/
def isNand (M : ZFClass.{u}) (p q z : ZFSet.{u}) : Prop :=
  ∃ pq ∈ M, ∃ u ∈ M, isPair M p q pq ∧ isInl M pq u ∧ isInr M u z

/-- Relativized `Forall(p)` constructor (`§7.6`). -/
def isForall (M : ZFClass.{u}) (p z : ZFSet.{u}) : Prop :=
  ∃ u ∈ M, isInr M p u ∧ isInr M u z

/-- Totalized set-level case analysis `formula_case(a, b, c, d, p)` (`§7.6`). -/
noncomputable def formulaCase (a b c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (d : ZFSet.{u} → ZFSet.{u}) (p : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h1 : ∃ x y : ZFSet.{u}, p = zfMember x y then
      a (Classical.choose h1) (Classical.choose (Classical.choose_spec h1))
    else if h2 : ∃ x y : ZFSet.{u}, p = zfEqual x y then
      b (Classical.choose h2) (Classical.choose (Classical.choose_spec h2))
    else if h3 : ∃ q r : ZFSet.{u}, p = zfNand q r then
      c (Classical.choose h3) (Classical.choose (Classical.choose_spec h3))
    else if h4 : ∃ q : ZFSet.{u}, p = zfForall q then d (Classical.choose h4) else ∅

/-- `Member` case of `formulaCase`. -/
@[simp] theorem formulaCase_member (a b c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (d : ZFSet.{u} → ZFSet.{u}) (x y : ZFSet.{u}) :
    formulaCase a b c d (zfMember x y) = a x y := by
  classical have h1 : ∃ x' y' : ZFSet.{u}, zfMember x y = zfMember x' y' := ⟨x, y, rfl⟩
  simp only [formulaCase, h1, ↓reduceDIte]
  have hspec := zfMember_inj.mp (Classical.choose_spec (Classical.choose_spec h1))
  exact congrArg₂ a hspec.1.symm hspec.2.symm

/-- `Equal` case of `formulaCase`. -/
@[simp] theorem formulaCase_equal (a b c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (d : ZFSet.{u} → ZFSet.{u}) (x y : ZFSet.{u}) :
    formulaCase a b c d (zfEqual x y) = b x y := by
  classical
  have h1 : ¬ ∃ x' y' : ZFSet.{u}, zfEqual x y = zfMember x' y' :=
    fun ⟨_, _, h⟩ ↦ zfMember_ne_zfEqual _ _ x y h.symm
  have h2 : ∃ x' y' : ZFSet.{u}, zfEqual x y = zfEqual x' y' := ⟨x, y, rfl⟩
  simp only [formulaCase, h1, ↓reduceDIte, h2]
  have hspec := zfEqual_inj.mp (Classical.choose_spec (Classical.choose_spec h2))
  exact congrArg₂ b hspec.1.symm hspec.2.symm

/-- `Nand` case of `formulaCase`. -/
@[simp] theorem formulaCase_nand (a b c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (d : ZFSet.{u} → ZFSet.{u}) (p q : ZFSet.{u}) :
    formulaCase a b c d (zfNand p q) = c p q := by
  classical
  have h1 : ¬ ∃ x' y' : ZFSet.{u}, zfNand p q = zfMember x' y' :=
    fun ⟨_, _, h⟩ ↦ zfMember_ne_zfNand _ _ p q h.symm
  have h2 : ¬ ∃ x' y' : ZFSet.{u}, zfNand p q = zfEqual x' y' :=
    fun ⟨_, _, h⟩ ↦ zfEqual_ne_zfNand _ _ p q h.symm
  have h3 : ∃ p' q' : ZFSet.{u}, zfNand p q = zfNand p' q' := ⟨p, q, rfl⟩
  simp only [formulaCase, h1, ↓reduceDIte, h2, h3]
  have hspec := zfNand_inj.mp (Classical.choose_spec (Classical.choose_spec h3))
  exact congrArg₂ c hspec.1.symm hspec.2.symm

/-- `Forall` case of `formulaCase`. -/
@[simp] theorem formulaCase_forall (a b c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (d : ZFSet.{u} → ZFSet.{u}) (p : ZFSet.{u}) :
    formulaCase a b c d (zfForall p) = d p := by
  classical
  have h1 : ¬ ∃ x' y' : ZFSet.{u}, zfForall p = zfMember x' y' :=
    fun ⟨_, _, h⟩ ↦ zfMember_ne_zfForall _ _ p h.symm
  have h2 : ¬ ∃ x' y' : ZFSet.{u}, zfForall p = zfEqual x' y' :=
    fun ⟨_, _, h⟩ ↦ zfEqual_ne_zfForall _ _ p h.symm
  have h3 : ¬ ∃ p' q' : ZFSet.{u}, zfForall p = zfNand p' q' :=
    fun ⟨_, _, h⟩ ↦ zfNand_ne_zfForall _ _ p h.symm
  have h4 : ∃ p' : ZFSet.{u}, zfForall p = zfForall p' := ⟨p, rfl⟩
  simp only [formulaCase, h1, ↓reduceDIte, h2, h3, h4]
  exact congrArg d (zfForall_inj.mp (Classical.choose_spec h4)).symm

/-- Relativized case analysis `is_formula_case(M, isA, isB, isC, isD, p, z)` (`§7.6`). -/
def isFormulaCase (M : ZFClass.{u}) (isA isB isC : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (isD : ZFSet.{u} → ZFSet.{u} → Prop) (p z : ZFSet.{u}) : Prop :=
  (∃ x ∈ M, ∃ y ∈ M, isMember M x y p ∧ isA x y z) ∨
  (∃ x ∈ M, ∃ y ∈ M, isEqual M x y p ∧ isB x y z) ∨
  (∃ q ∈ M, ∃ r ∈ M, isNand M q r p ∧ isC q r z) ∨ (∃ q ∈ M, isForall M q p ∧ isD q z) ∨
  ((¬ ∃ x ∈ M, ∃ y ∈ M, isMember M x y p) ∧ (¬ ∃ x ∈ M, ∃ y ∈ M, isEqual M x y p) ∧
   (¬ ∃ q ∈ M, ∃ r ∈ M, isNand M q r p) ∧ (¬ ∃ q ∈ M, isForall M q p) ∧ isEmpty M z)

/-- Case-split body `formula_rec_case(a, b, c, d, h)` for formula recursion via depth (`§7.6`).
-/
noncomputable def formulaRecCase (a b : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (d : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (h : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  formulaCase a b
    (fun u v ↦ c u v (zfApply (zfApply h (zfSucc (zfDepth u))) u)
      (zfApply (zfApply h (zfSucc (zfDepth v))) v))
    (fun u ↦ d u (zfApply (zfApply h (zfSucc (zfDepth u))) u))

/-- Auxiliary structural recursion over `ZFFormula` used to define `zfFormulaRec`. -/
noncomputable def zfFormulaRecAux (a b : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (d : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) : ZFFormula → ZFSet.{u}
  | .member x y => a (ZFSet.zfNat x) (ZFSet.zfNat y)
  | .equal x y => b (ZFSet.zfNat x) (ZFSet.zfNat y)
  | .nand p q => c p.toZFSet q.toZFSet (zfFormulaRecAux a b c d p) (zfFormulaRecAux a b c d q)
  | .forall' p => d p.toZFSet (zfFormulaRecAux a b c d p)

/-- Structural recursion `formula_rec(a, b, c, d, p)` over internalized formulae `zfFormula`
(`§7.6`), defaulting to `∅` off `zfFormula`. -/
noncomputable def zfFormulaRec (a b : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (d : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (p : ZFSet.{u}) : ZFSet.{u} := by
  classical exact if p ∈ zfFormula then zfFormulaRecAux a b c d (ofZFSet p) else ∅

/-- `Member` recursion equation for `zfFormulaRec`. -/
@[simp] theorem zfFormulaRec_member {a b : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {d : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {x y : ZFSet.{u}}
    (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) :
    zfFormulaRec a b c d (zfMember x y) = a x y := by
  obtain ⟨_, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  obtain ⟨_, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
  rw [← ZFFormula.toZFSet_member]; classical simp only [zfFormulaRec,
    ZFFormula.toZFSet_mem_zfFormula, ↓reduceIte, ofZFSet_toZFSet, zfFormulaRecAux]

/-- `Equal` recursion equation for `zfFormulaRec`. -/
@[simp] theorem zfFormulaRec_equal {a b : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {d : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {x y : ZFSet.{u}}
    (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) :
    zfFormulaRec a b c d (zfEqual x y) = b x y := by
  obtain ⟨_, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  obtain ⟨_, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
  rw [← ZFFormula.toZFSet_equal]; classical simp only [zfFormulaRec,
    ZFFormula.toZFSet_mem_zfFormula, ↓reduceIte, ofZFSet_toZFSet, zfFormulaRecAux]

/-- `Nand` recursion equation for `zfFormulaRec`. -/
@[simp] theorem zfFormulaRec_nand {a b : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {d : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {p q : ZFSet.{u}}
    (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfFormulaRec a b c d (zfNand p q) =
      c p q (zfFormulaRec a b c d p) (zfFormulaRec a b c d q) := by
  obtain ⟨_, rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  obtain ⟨_, rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hq
  rw [← ZFFormula.toZFSet_nand]; classical simp only [zfFormulaRec,
    ZFFormula.toZFSet_mem_zfFormula, ↓reduceIte, ofZFSet_toZFSet, zfFormulaRecAux]

/-- `Forall` recursion equation for `zfFormulaRec`. -/
@[simp] theorem zfFormulaRec_forall {a b : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {d : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {p : ZFSet.{u}} (hp : p ∈ zfFormula) :
    zfFormulaRec a b c d (zfForall p) = d p (zfFormulaRec a b c d p) := by
  obtain ⟨_, rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  rw [← ZFFormula.toZFSet_forall]; classical simp only [zfFormulaRec,
    ZFFormula.toZFSet_mem_zfFormula, ↓reduceIte, ofZFSet_toZFSet, zfFormulaRecAux]

private lemma zfDepth_toZFSet :
    ∀ q : ZFFormula, zfDepth (q.toZFSet : ZFSet.{u}) = ZFSet.zfNat q.depth
  | .member i j => by
    rw [ZFFormula.toZFSet_member, zfDepth_member _ _ (ZFSet.zfNat_mem_omega i)
      (ZFSet.zfNat_mem_omega j), ← ZFSet.zfNat_zero]; rfl
  | .equal i j => by
    rw [ZFFormula.toZFSet_equal, zfDepth_equal _ _ (ZFSet.zfNat_mem_omega i)
      (ZFSet.zfNat_mem_omega j), ← ZFSet.zfNat_zero]; rfl
  | .nand p q => by
    rw [ZFFormula.toZFSet_nand, zfDepth_nand p.toZFSet_mem_zfFormula q.toZFSet_mem_zfFormula,
      zfDepth_toZFSet p, zfDepth_toZFSet q, ← zfNat_max, zfSucc_zfNat]; rfl
  | .forall' p => by
    rw [ZFFormula.toZFSet_forall, zfDepth_forall p.toZFSet_mem_zfFormula, zfDepth_toZFSet p,
      zfSucc_zfNat]; rfl

/-- Expression of `zfFormulaRec` via `zfTransrec` up to `succ(depth(p))` (`§7.6`). -/
theorem zfFormulaRec_eq_transrec (a b : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (d : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) {p : ZFSet.{u}} (hp : p ∈ zfFormula) :
    zfFormulaRec a b c d p = zfApply (zfTransrec (zfSucc (zfDepth p))
      (fun _ h ↦ ZFSet.mkFn zfFormula (formulaRecCase a b c d h))) p := by
  let H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} :=
    fun _ h ↦ ZFSet.mkFn zfFormula (formulaRecCase a b c d h)
  have hsd : ∀ q : ZFFormula, zfSucc (zfDepth (q.toZFSet : ZFSet.{u})) =
      ZFSet.zfNat (q.depth + 1) := fun q ↦ by rw [zfDepth_toZFSet, zfSucc_zfNat]
  have hclaim : ∀ q : ZFFormula, ∀ m : ℕ, q.depth < m →
      zfApply (zfTransrec (ZFSet.zfNat m) H) q.toZFSet = zfFormulaRec a b c d q.toZFSet := by
    intro q; induction q with
    | member i j =>
      intro _ _
      rw [zfTransrec_eq, zfApply_mkFn (ZFFormula.toZFSet_mem_zfFormula _),
        ZFFormula.toZFSet_member, formulaRecCase, formulaCase_member,
        zfFormulaRec_member (ZFSet.zfNat_mem_omega i) (ZFSet.zfNat_mem_omega j)]
    | equal i j =>
      intro _ _
      rw [zfTransrec_eq, zfApply_mkFn (ZFFormula.toZFSet_mem_zfFormula _),
        ZFFormula.toZFSet_equal, formulaRecCase, formulaCase_equal,
        zfFormulaRec_equal (ZFSet.zfNat_mem_omega i) (ZFSet.zfNat_mem_omega j)]
    | nand q₁ q₂ ih₁ ih₂ =>
      intro m hm; change max q₁.depth q₂.depth + 1 < m at hm
      have hm1 : q₁.depth + 1 < m := lt_of_le_of_lt (Nat.succ_le_succ (le_max_left _ _)) hm
      have hm2 : q₂.depth + 1 < m := lt_of_le_of_lt (Nat.succ_le_succ (le_max_right _ _)) hm
      rw [zfTransrec_eq, zfApply_mkFn (ZFFormula.toZFSet_mem_zfFormula _), ZFFormula.toZFSet_nand,
        formulaRecCase, formulaCase_nand, hsd q₁, hsd q₂, zfApply_mkFn (zfNat_mem_iff_lt.mpr hm1),
        zfApply_mkFn (zfNat_mem_iff_lt.mpr hm2), ih₁ (q₁.depth + 1) (Nat.lt_succ_self _),
        ih₂ (q₂.depth + 1) (Nat.lt_succ_self _),
        zfFormulaRec_nand q₁.toZFSet_mem_zfFormula q₂.toZFSet_mem_zfFormula]
    | forall' q₁ ih =>
      intro m hm; change q₁.depth + 1 < m at hm
      rw [zfTransrec_eq, zfApply_mkFn (ZFFormula.toZFSet_mem_zfFormula _),
        ZFFormula.toZFSet_forall, formulaRecCase, formulaCase_forall, hsd q₁,
        zfApply_mkFn (zfNat_mem_iff_lt.mpr hm), ih (q₁.depth + 1) (Nat.lt_succ_self _),
        zfFormulaRec_forall q₁.toZFSet_mem_zfFormula]
  obtain ⟨q, rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  rw [hsd q]; exact (hclaim q (q.depth + 1) (Nat.lt_succ_self _)).symm

/-- Recursion step predicate `isFormulaRecMH` for `formula_rec` (`§7.6`). -/
def isFormulaRecMH (M : ZFClass.{u})
    (isA isB : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (isC : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (isD : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) (_u f z : ZFSet.{u}) : Prop :=
  ∀ fml ∈ M, isFormula M fml → isLambda M fml (isFormulaCase M isA isB (isC f) (isD f)) z

/-- Relativized formula recursion `is_formula_rec(M, MH, p, z)` (`§7.6`). -/
def isFormulaRec (M : ZFClass.{u})
    (MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) (p z : ZFSet.{u}) : Prop :=
  ∃ dp ∈ M, isFiniteOrdinal M dp ∧ isDepth M p dp ∧ ∃ sdp ∈ M, isSuccessor M dp sdp ∧
    ∃ f ∈ M, isTransrec M MH sdp f ∧ isFunApply M f p z

section ConstructorAbs

variable {M : ZFClass.{u}} [IsMTrivial M]

/-- Absoluteness of `isMember` inside `IsMTrivial` models (`§7.6`). -/
@[simp] theorem member_abs {x y z : ZFSet.{u}} (hz : z ∈ M) :
    isMember M x y z ↔ z = zfMember x y := by
  refine ⟨fun ⟨_, hpM, _, huM, hp, hu, hz'⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [inl_abs hz] at hz'; rw [inl_abs huM] at hu; rw [pair_abs hpM] at hp
    exact hz'.trans (congrArg zfInl (hu.trans (congrArg zfInl hp)))
  · subst h; have huM := (pair_mem_iff.mp hz).2; have hpM := (pair_mem_iff.mp huM).2
    exact ⟨_, hpM, _, huM, (pair_abs hpM).mpr rfl, (inl_abs huM).mpr rfl, (inl_abs hz).mpr rfl⟩

/-- Absoluteness of `isEqual` inside `IsMTrivial` models (`§7.6`). -/
@[simp] theorem equal_abs {x y z : ZFSet.{u}} (hz : z ∈ M) :
    isEqual M x y z ↔ z = zfEqual x y := by
  refine ⟨fun ⟨_, hpM, _, huM, hp, hu, hz'⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [inl_abs hz] at hz'; rw [inr_abs huM] at hu; rw [pair_abs hpM] at hp
    exact hz'.trans (congrArg zfInl (hu.trans (congrArg zfInr hp)))
  · subst h; have huM := (pair_mem_iff.mp hz).2; have hpM := (pair_mem_iff.mp huM).2
    exact ⟨_, hpM, _, huM, (pair_abs hpM).mpr rfl, (inr_abs huM).mpr rfl, (inl_abs hz).mpr rfl⟩

/-- Absoluteness of `isNand` inside `IsMTrivial` models (`§7.6`). -/
@[simp] theorem nand_abs {p q z : ZFSet.{u}} (hz : z ∈ M) :
    isNand M p q z ↔ z = zfNand p q := by
  refine ⟨fun ⟨_, hpqM, _, huM, hpq, hu, hz'⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [inr_abs hz] at hz'; rw [inl_abs huM] at hu; rw [pair_abs hpqM] at hpq
    exact hz'.trans (congrArg zfInr (hu.trans (congrArg zfInl hpq)))
  · subst h; have huM := (pair_mem_iff.mp hz).2; have hpqM := (pair_mem_iff.mp huM).2
    exact ⟨_, hpqM, _, huM, (pair_abs hpqM).mpr rfl, (inl_abs huM).mpr rfl, (inr_abs hz).mpr rfl⟩

/-- Absoluteness of `isForall` inside `IsMTrivial` models (`§7.6`). -/
@[simp] theorem forall_abs {p z : ZFSet.{u}} (hz : z ∈ M) :
    isForall M p z ↔ z = zfForall p := by
  refine ⟨fun ⟨_, huM, hu, hz'⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [inr_abs hz] at hz'; rw [inr_abs huM] at hu; exact hz'.trans (congrArg zfInr hu)
  · subst h; have huM := (pair_mem_iff.mp hz).2
    exact ⟨_, huM, (inr_abs huM).mpr rfl, (inr_abs hz).mpr rfl⟩

/-- Absoluteness of `isFormulaCase` on `zfFormula` inside `IsMTrivial` models (`§7.6`). -/
theorem formulaCase_abs {isA isB isC : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {isD : ZFSet.{u} → ZFSet.{u} → Prop}
    {a b c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {d : ZFSet.{u} → ZFSet.{u}}
    {p z : ZFSet.{u}} (hp : p ∈ zfFormula) (hz : z ∈ M)
    (ha : Relation2 M ZFSet.omega ZFSet.omega isA a)
    (hb : Relation2 M ZFSet.omega ZFSet.omega isB b)
    (hc : Relation2 M zfFormula zfFormula isC c) (hd : Relation1 M zfFormula isD d) :
    isFormulaCase M isA isB isC isD p z ↔ z = formulaCase a b c d p := by
  have hpM := zfFormula_mem_of_mem (M := M) hp
  obtain ⟨q₀, rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp; cases q₀ with
  | member i j =>
    rw [ZFFormula.toZFSet_member] at hpM ⊢; rw [formulaCase_member]
    have hiO := ZFSet.zfNat_mem_omega.{u} i; have hjO := ZFSet.zfNat_mem_omega.{u} j
    refine ⟨?_, fun h ↦ .inl ⟨_, zfNat_mem i, _, zfNat_mem j, (member_abs hpM).mpr rfl,
      (ha _ (zfNat_mem i) _ (zfNat_mem j) z hz hiO hjO).mpr h⟩⟩
    rintro (⟨_, hxM, _, hyM, hm, hA⟩ | ⟨_, _, _, _, he, _⟩ | ⟨_, _, _, _, hn, _⟩ |
        ⟨_, _, hf, _⟩ | ⟨hnm, _⟩)
    · obtain ⟨rfl, rfl⟩ := zfMember_inj.mp ((member_abs hpM).mp hm)
      exact (ha _ hxM _ hyM z hz hiO hjO).mp hA
    exacts [(zfMember_ne_zfEqual _ _ _ _ ((equal_abs hpM).mp he)).elim,
      (zfMember_ne_zfNand _ _ _ _ ((nand_abs hpM).mp hn)).elim,
      (zfMember_ne_zfForall _ _ _ ((forall_abs hpM).mp hf)).elim,
      (hnm ⟨_, zfNat_mem i, _, zfNat_mem j, (member_abs hpM).mpr rfl⟩).elim]
  | equal i j =>
    rw [ZFFormula.toZFSet_equal] at hpM ⊢; rw [formulaCase_equal]
    have hiO := ZFSet.zfNat_mem_omega.{u} i; have hjO := ZFSet.zfNat_mem_omega.{u} j
    refine ⟨?_, fun h ↦ .inr (.inl ⟨_, zfNat_mem i, _, zfNat_mem j, (equal_abs hpM).mpr rfl,
      (hb _ (zfNat_mem i) _ (zfNat_mem j) z hz hiO hjO).mpr h⟩)⟩
    rintro (⟨_, _, _, _, hm, _⟩ | ⟨_, hxM, _, hyM, he, hB⟩ | ⟨_, _, _, _, hn, _⟩ |
        ⟨_, _, hf, _⟩ | ⟨_, hne, _⟩)
    · exact (zfMember_ne_zfEqual _ _ _ _ ((member_abs hpM).mp hm).symm).elim
    · obtain ⟨rfl, rfl⟩ := zfEqual_inj.mp ((equal_abs hpM).mp he)
      exact (hb _ hxM _ hyM z hz hiO hjO).mp hB
    exacts [(zfEqual_ne_zfNand _ _ _ _ ((nand_abs hpM).mp hn)).elim,
      (zfEqual_ne_zfForall _ _ _ ((forall_abs hpM).mp hf)).elim,
      (hne ⟨_, zfNat_mem i, _, zfNat_mem j, (equal_abs hpM).mpr rfl⟩).elim]
  | nand q₁ q₂ =>
    rw [ZFFormula.toZFSet_nand] at hpM ⊢; rw [formulaCase_nand]
    have h1F := ZFFormula.toZFSet_mem_zfFormula.{u} q₁
    have h2F := ZFFormula.toZFSet_mem_zfFormula.{u} q₂
    have h1M := zfFormula_mem_of_mem (M := M) h1F; have h2M := zfFormula_mem_of_mem (M := M) h2F
    refine ⟨?_, fun h ↦ .inr (.inr (.inl ⟨_, h1M, _, h2M, (nand_abs hpM).mpr rfl,
      (hc _ h1M _ h2M z hz h1F h2F).mpr h⟩))⟩
    rintro (⟨_, _, _, _, hm, _⟩ | ⟨_, _, _, _, he, _⟩ | ⟨_, hqM, _, hrM, hn, hC⟩ |
        ⟨_, _, hf, _⟩ | ⟨_, _, hnn, _⟩)
    · exact (zfMember_ne_zfNand _ _ _ _ ((member_abs hpM).mp hm).symm).elim
    · exact (zfEqual_ne_zfNand _ _ _ _ ((equal_abs hpM).mp he).symm).elim
    · obtain ⟨rfl, rfl⟩ := zfNand_inj.mp ((nand_abs hpM).mp hn)
      exact (hc _ hqM _ hrM z hz h1F h2F).mp hC
    exacts [(zfNand_ne_zfForall _ _ _ ((forall_abs hpM).mp hf)).elim,
      (hnn ⟨_, h1M, _, h2M, (nand_abs hpM).mpr rfl⟩).elim]
  | forall' q₁ =>
    rw [ZFFormula.toZFSet_forall] at hpM ⊢; rw [formulaCase_forall]
    have h1F := ZFFormula.toZFSet_mem_zfFormula.{u} q₁
    have h1M := zfFormula_mem_of_mem (M := M) h1F
    refine ⟨?_, fun h ↦ .inr (.inr (.inr (.inl ⟨_, h1M, (forall_abs hpM).mpr rfl,
      (hd _ h1M z hz h1F).mpr h⟩)))⟩
    rintro (⟨_, _, _, _, hm, _⟩ | ⟨_, _, _, _, he, _⟩ | ⟨_, _, _, _, hn, _⟩ |
        ⟨_, hqM, hf, hD⟩ | ⟨_, _, _, hnf, _⟩)
    · exact (zfMember_ne_zfForall _ _ _ ((member_abs hpM).mp hm).symm).elim
    · exact (zfEqual_ne_zfForall _ _ _ ((equal_abs hpM).mp he).symm).elim
    · exact (zfNand_ne_zfForall _ _ _ ((nand_abs hpM).mp hn).symm).elim
    · obtain rfl := zfForall_inj.mp ((forall_abs hpM).mp hf)
      exact (hd _ hqM z hz h1F).mp hD
    · exact (hnf ⟨_, h1M, (forall_abs hpM).mpr rfl⟩).elim

end ConstructorAbs

section DepthAbs

variable {M : ZFClass.{u}} [hMD : IsMDatatypes M]

/-- Absoluteness of `isDepth` on `zfFormula` inside `IsMDatatypes` models (`§7.6`). -/
@[simp] theorem depth_abs {p n : ZFSet.{u}} (hp : p ∈ zfFormula) (hn : n ∈ ZFSet.omega) :
    isDepth M p n ↔ n = zfDepth p := by
  obtain ⟨k, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hn
  have hnM := zfNat_mem (M := M) k; have hsnM := succ_mem hnM
  have hfnM := formulaN_mem (M := M) k; have hfsnM := formulaN_mem (M := M) (k + 1)
  have heq : (zfDepth p = ZFSet.zfNat k) ↔ (ZFSet.zfNat k = zfDepth p) := eq_comm
  rw [← heq, ← mem_formulaN_succ_sdiff_formulaN_iff hp k]; constructor
  · rintro ⟨_, hsnM', _, hfnM', _, hfsnM', hfn, hpn, hsucc, hfsn, hpfsn⟩
    rw [formulaN_abs (ZFSet.zfNat_mem_omega k) hfnM', zfToNat_zfNat] at hfn; subst hfn
    rw [successor_abs hnM hsnM'] at hsucc; subst hsucc; rw [zfSucc_zfNat] at hfsn
    rw [formulaN_abs (ZFSet.zfNat_mem_omega (k + 1)) hfsnM', zfToNat_zfNat] at hfsn; subst hfsn
    exact ⟨hpfsn, hpn⟩
  · exact fun ⟨hp1, hp0⟩ ↦ ⟨_, hsnM, _, hfnM, _, hfsnM,
      (formulaN_abs (ZFSet.zfNat_mem_omega k) hfnM).mpr (by rw [zfToNat_zfNat]), hp0,
      (successor_abs hnM hsnM).mpr rfl,
      by rw [zfSucc_zfNat, formulaN_abs (ZFSet.zfNat_mem_omega (k + 1)) hfsnM, zfToNat_zfNat], hp1⟩

end DepthAbs

section FormulaRecTheory

variable {M : ZFClass.{u}} [hME : IsMEclose M]

omit hME in
private lemma formulaRecCase_mem {a b : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {d : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {h p : ZFSet.{u}} (hh : h ∈ M) (hp : p ∈ zfFormula)
    (ha_mem : ∀ x ∈ ZFSet.omega, ∀ y ∈ ZFSet.omega, a x y ∈ M)
    (hb_mem : ∀ x ∈ ZFSet.omega, ∀ y ∈ ZFSet.omega, b x y ∈ M)
    (hc_mem : ∀ h ∈ M, ∀ u ∈ zfFormula, ∀ v ∈ zfFormula,
      c u v (zfApply (zfApply h (zfSucc (zfDepth u))) u)
        (zfApply (zfApply h (zfSucc (zfDepth v))) v) ∈ M)
    (hd_mem : ∀ h ∈ M, ∀ u ∈ zfFormula, d u (zfApply (zfApply h (zfSucc (zfDepth u))) u) ∈ M) :
    formulaRecCase a b c d h p ∈ M := by
  obtain ⟨q₀, rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp; cases q₀ with
  | member i j =>
    rw [ZFFormula.toZFSet_member, formulaRecCase, formulaCase_member]
    exact ha_mem _ (ZFSet.zfNat_mem_omega i) _ (ZFSet.zfNat_mem_omega j)
  | equal i j =>
    rw [ZFFormula.toZFSet_equal, formulaRecCase, formulaCase_equal]
    exact hb_mem _ (ZFSet.zfNat_mem_omega i) _ (ZFSet.zfNat_mem_omega j)
  | nand q₁ q₂ =>
    rw [ZFFormula.toZFSet_nand, formulaRecCase, formulaCase_nand]
    exact hc_mem h hh _ q₁.toZFSet_mem_zfFormula _ q₂.toZFSet_mem_zfFormula
  | forall' q₁ =>
    rw [ZFFormula.toZFSet_forall, formulaRecCase, formulaCase_forall]
    exact hd_mem h hh _ q₁.toZFSet_mem_zfFormula

private lemma isFormulaRecMH_relation2
    {isA isB : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {isC : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {isD : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {a b : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {d : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (ha_rel : Relation2 M ZFSet.omega ZFSet.omega isA a)
    (ha_mem : ∀ x ∈ ZFSet.omega, ∀ y ∈ ZFSet.omega, a x y ∈ M)
    (hb_rel : Relation2 M ZFSet.omega ZFSet.omega isB b)
    (hb_mem : ∀ x ∈ ZFSet.omega, ∀ y ∈ ZFSet.omega, b x y ∈ M)
    (hc_rel : ∀ h ∈ M, Relation2 M zfFormula zfFormula (isC h) (fun u v ↦ c u v
      (zfApply (zfApply h (zfSucc (zfDepth u))) u) (zfApply (zfApply h (zfSucc (zfDepth v))) v)))
    (hc_mem : ∀ h ∈ M, ∀ u ∈ zfFormula, ∀ v ∈ zfFormula, c u v
      (zfApply (zfApply h (zfSucc (zfDepth u))) u) (zfApply (zfApply h (zfSucc (zfDepth v))) v) ∈ M)
    (hd_rel : ∀ h ∈ M, Relation1 M zfFormula (isD h)
      (fun u ↦ d u (zfApply (zfApply h (zfSucc (zfDepth u))) u)))
    (hd_mem : ∀ h ∈ M, ∀ u ∈ zfFormula, d u (zfApply (zfApply h (zfSucc (zfDepth u))) u) ∈ M) :
    ∀ u ∈ M, ∀ h ∈ M, ∀ z ∈ M, isFormulaRecMH M isA isB isC isD u h z ↔
      z = ZFSet.mkFn zfFormula (formulaRecCase a b c d h) :=
  fun _ _ h hhM _ hzM ↦
    have hrel1 : Relation1 M zfFormula (isFormulaCase M isA isB (isC h) (isD h))
        (formulaRecCase a b c d h) := fun _ _ _ hyM hpF ↦
      formulaCase_abs hpF hyM ha_rel hb_rel (hc_rel h hhM) (hd_rel h hhM)
    have hiff : isFormulaRecMH M isA isB isC isD h h _ ↔
        isLambda M zfFormula (isFormulaCase M isA isB (isC h) (isD h)) _ :=
      ⟨fun hall ↦ hall zfFormula zfFormula_mem ((formula_abs zfFormula_mem).mpr rfl),
        fun hlam _ hfmlM hfml ↦ (formula_abs hfmlM).mp hfml ▸ hlam⟩
    hiff.trans (lambda_abs hrel1 zfFormula_mem
      (fun _ _ hpF ↦ formulaRecCase_mem hhM hpF ha_mem hb_mem hc_mem hd_mem) hzM)

/-- Closure of `IsMEclose` models under `zfFormulaRec` (`§7.6`). -/
theorem formulaRec_mem {isA isB : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {isC : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {isD : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {a b : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {d : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {p : ZFSet.{u}} (hp : p ∈ zfFormula)
    (ha_rel : Relation2 M ZFSet.omega ZFSet.omega isA a)
    (ha_mem : ∀ x ∈ ZFSet.omega, ∀ y ∈ ZFSet.omega, a x y ∈ M)
    (hb_rel : Relation2 M ZFSet.omega ZFSet.omega isB b)
    (hb_mem : ∀ x ∈ ZFSet.omega, ∀ y ∈ ZFSet.omega, b x y ∈ M)
    (hc_rel : ∀ h ∈ M, Relation2 M zfFormula zfFormula (isC h) (fun u v ↦ c u v
      (zfApply (zfApply h (zfSucc (zfDepth u))) u) (zfApply (zfApply h (zfSucc (zfDepth v))) v)))
    (hc_mem : ∀ h ∈ M, ∀ u ∈ zfFormula, ∀ v ∈ zfFormula, c u v
      (zfApply (zfApply h (zfSucc (zfDepth u))) u) (zfApply (zfApply h (zfSucc (zfDepth v))) v) ∈ M)
    (hd_rel : ∀ h ∈ M, Relation1 M zfFormula (isD h)
      (fun u ↦ d u (zfApply (zfApply h (zfSucc (zfDepth u))) u)))
    (hd_mem : ∀ h ∈ M, ∀ u ∈ zfFormula, d u (zfApply (zfApply h (zfSucc (zfDepth u))) u) ∈ M)
    (htrans : transrecReplacement M (isFormulaRecMH M isA isB isC isD) (zfSucc (zfDepth p)))
    (hlam : ∀ h ∈ M, StrongReplacementAx M
      (fun x y ↦ x ∈ zfFormula ∧ y = ZFSet.pair x (formulaRecCase a b c d h x))) :
    zfFormulaRec a b c d p ∈ M := by
  have hdpO : zfDepth p ∈ ZFSet.omega := ZFSet.zfNat_mem_omega _
  have hsdpM := succ_mem (transM hME.omegaMem hdpO)
  have htrM := transrec_mem htrans
    (isFormulaRecMH_relation2 ha_rel ha_mem hb_rel hb_mem hc_rel hc_mem hd_rel hd_mem)
    (ZFSet.isOrdinal_succ (ZFSet.isOrdinal_omega.mem hdpO)) hsdpM fun _ _ h hhM _ ↦
      lambda_mem (hlam h hhM) zfFormula_mem
        fun _ _ hxF ↦ formulaRecCase_mem hhM hxF ha_mem hb_mem hc_mem hd_mem
  rw [zfFormulaRec_eq_transrec a b c d hp]; exact funApply_mem htrM (zfFormula_mem_of_mem hp)

/-- Absoluteness of `isFormulaRec` on `zfFormula` inside `IsMEclose` models (`§7.6`). -/
theorem formulaRec_abs {isA isB : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {isC : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {isD : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {a b : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {c : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {d : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {p z : ZFSet.{u}} (hp : p ∈ zfFormula) (hz : z ∈ M)
    (ha_rel : Relation2 M ZFSet.omega ZFSet.omega isA a)
    (ha_mem : ∀ x ∈ ZFSet.omega, ∀ y ∈ ZFSet.omega, a x y ∈ M)
    (hb_rel : Relation2 M ZFSet.omega ZFSet.omega isB b)
    (hb_mem : ∀ x ∈ ZFSet.omega, ∀ y ∈ ZFSet.omega, b x y ∈ M)
    (hc_rel : ∀ h ∈ M, Relation2 M zfFormula zfFormula (isC h) (fun u v ↦ c u v
      (zfApply (zfApply h (zfSucc (zfDepth u))) u) (zfApply (zfApply h (zfSucc (zfDepth v))) v)))
    (hc_mem : ∀ h ∈ M, ∀ u ∈ zfFormula, ∀ v ∈ zfFormula, c u v
      (zfApply (zfApply h (zfSucc (zfDepth u))) u) (zfApply (zfApply h (zfSucc (zfDepth v))) v) ∈ M)
    (hd_rel : ∀ h ∈ M, Relation1 M zfFormula (isD h)
      (fun u ↦ d u (zfApply (zfApply h (zfSucc (zfDepth u))) u)))
    (hd_mem : ∀ h ∈ M, ∀ u ∈ zfFormula, d u (zfApply (zfApply h (zfSucc (zfDepth u))) u) ∈ M)
    (htrans : transrecReplacement M (isFormulaRecMH M isA isB isC isD) (zfSucc (zfDepth p)))
    (hlam : ∀ h ∈ M, StrongReplacementAx M
      (fun x y ↦ x ∈ zfFormula ∧ y = ZFSet.pair x (formulaRecCase a b c d h x))) :
    isFormulaRec M (isFormulaRecMH M isA isB isC isD) p z ↔ z = zfFormulaRec a b c d p := by
  have hrel2 := isFormulaRecMH_relation2 ha_rel ha_mem hb_rel hb_mem hc_rel hc_mem hd_rel hd_mem
  have hH : ∀ u ∈ M, ∀ h ∈ M, zfFunction h →
      ZFSet.mkFn zfFormula (formulaRecCase a b c d h) ∈ M := fun _ _ h hhM _ ↦
    lambda_mem (hlam h hhM) zfFormula_mem
      fun _ _ hxF ↦ formulaRecCase_mem hhM hxF ha_mem hb_mem hc_mem hd_mem
  have hpM := zfFormula_mem_of_mem (M := M) hp
  have hdpO : zfDepth p ∈ ZFSet.omega := ZFSet.zfNat_mem_omega _
  have hdpM := transM hME.omegaMem hdpO; have hsdpM := succ_mem hdpM
  have hsdpOrd := ZFSet.isOrdinal_succ (ZFSet.isOrdinal_omega.mem hdpO)
  rw [zfFormulaRec_eq_transrec a b c d hp]; constructor
  · rintro ⟨_, hdpM', hfin, hdepth, _, hsdpM', hsucc, f, hfM, htr, happ⟩
    rw [finiteOrdinal_abs hdpM'] at hfin; rw [depth_abs hp hfin] at hdepth; subst hdepth
    rw [successor_abs hdpM hsdpM'] at hsucc; subst hsucc
    rw [transrec_abs htrans hrel2 hsdpOrd hsdpM hfM hH] at htr; subst htr
    exact (funApply_abs hfM hpM hz).mp happ
  · intro heq; have hfM := transrec_mem htrans hrel2 hsdpOrd hsdpM hH
    exact ⟨_, hdpM, (finiteOrdinal_abs hdpM).mpr hdpO, (depth_abs hp hdpO).mpr rfl, _, hsdpM,
      (successor_abs hdpM hsdpM).mpr rfl, _, hfM,
      (transrec_abs htrans hrel2 hsdpOrd hsdpM hfM hH).mpr rfl, (funApply_abs hfM hpM hz).mpr heq⟩

end FormulaRecTheory

end FormulaRecAbsoluteness

end Papers.arxiv_2104_12674

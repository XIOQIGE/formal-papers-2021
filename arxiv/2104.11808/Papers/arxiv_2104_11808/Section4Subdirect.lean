module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Libor Barto, Zarathustra Brady, Andrei
   Bulatov, Marcin Kozik, Dmitriy Zhuk, "Unifying the Three Algebraic Approaches to the CSP via
   Minimal Taylor Algebras", arXiv:2104.11808, https://arxiv.org/abs/2104.11808, DOI:
   https://doi.org/10.46298/theoretics.24.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11808.Section4PP

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.FinCases

/-!
# Section 4 (Part 2): Subdirect Irredundant Relations (Lemma B.10 and Theorem 4.7)

Formalizes Lemma B.10 (`fl:long`) and Theorem 4.7 (`ff:subdirect`) of *Unifying the Three
Algebraic Approaches to the CSP via Minimal Taylor Algebras*.

## Main results

* `Papers.arxiv_2104_11808.lem_fl_long` (Lemma B.10): for any subdirect relation `R ⊆_sd A^n`
  and any maximal coordinate set `I` with full projection `proj_I(R) = A^|I|`, either `I`
  uniquely determines every tuple in `R` or `R` pp-defines a proper irredundant subdirect binary
  relation.
* `Papers.arxiv_2104_11808.thm_subdirect` (Theorem 4.7): any proper irredundant subdirect
  relation `R ⊆_sd A^n` either pp-defines a proper irredundant subdirect binary relation or is
  inter-pp-definable with a finite family of strongly functional ternary relations.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

public section

namespace Papers.arxiv_2104_11808

open Cslib.Logic

universe v

private def snocFun {A : Type*} {l : ℕ} (x : Fin l → A) (y : A) : Fin (l + 1) → A :=
  Fin.snoc (α := fun _ => A) x y

private theorem snocFun_castSucc {A : Type*} {l : ℕ} (x : Fin l → A) (y : A) (i : Fin l) :
    snocFun x y i.castSucc = x i :=
  Fin.snoc_castSucc (α := fun _ => A) y x i

private theorem snocFun_last {A : Type*} {l : ℕ} (x : Fin l → A) (y : A) :
    snocFun x y (Fin.last l) = y :=
  Fin.snoc_last (α := fun _ => A) y x

/-! ### Coordinate Subset Embeddings and Full Projections -/

/-- Canonical bijection `Fin I.card → I` viewed into `Fin n`. -/
@[expose] noncomputable def idxEmb {n : ℕ} (I : Finset (Fin n)) : Fin I.card → Fin n :=
  fun k => ((Fintype.equivFin I).symm (k.cast (Fintype.card_coe I).symm)).1

/-- `idxEmb I` is injective. -/
theorem idxEmb_injective {n : ℕ} (I : Finset (Fin n)) : Function.Injective (idxEmb I) := by
  intro k₁ k₂ h
  have hsub : (Fintype.equivFin I).symm (k₁.cast (Fintype.card_coe I).symm) =
      (Fintype.equivFin I).symm (k₂.cast (Fintype.card_coe I).symm) := Subtype.ext h
  exact Fin.ext (by simpa using congrArg Fin.val ((Fintype.equivFin I).symm.injective hsub))

/-- Every value of `idxEmb I` lies in `I`. -/
theorem idxEmb_mem {n : ℕ} (I : Finset (Fin n)) (k : Fin I.card) : idxEmb I k ∈ I :=
  ((Fintype.equivFin I).symm (k.cast (Fintype.card_coe I).symm)).2

/-- Every element of `I` is in the range of `idxEmb I`. -/
theorem idxEmb_surj {n : ℕ} (I : Finset (Fin n)) {i : Fin n} (hi : i ∈ I) :
    ∃ k : Fin I.card, idxEmb I k = i := by
  let idx := Fintype.equivFin I ⟨i, hi⟩
  refine ⟨idx.cast (Fintype.card_coe I), ?_⟩
  simp only [idxEmb]
  have hcast : (idx.cast (Fintype.card_coe I)).cast (Fintype.card_coe I).symm = idx := Fin.ext rfl
  rw [hcast, Equiv.symm_apply_apply]

/-- Fullness of projection onto a coordinate set `I ⊆ Fin n`. -/
@[expose] def HasFullProj {A : Type v} {n : ℕ} (R : Set (Fin n → A)) (I : Finset (Fin n)) :
    Prop :=
  ∀ u : Fin n → A, ∃ x ∈ R, ∀ i ∈ I, x i = u i

/-- `HasFullProj R I` is equivalent to `relProj (idxEmb I) R = Set.univ` when `A` is nonempty. -/
theorem hasFullProj_iff_relProj_univ {A : Type v} [Nonempty A] {n : ℕ}
    (R : Set (Fin n → A)) (I : Finset (Fin n)) :
    HasFullProj R I ↔ relProj (idxEmb I) R = Set.univ := by
  classical
  constructor
  · intro hfull
    ext y
    simp only [Set.mem_univ, iff_true, mem_relProj_iff]
    obtain ⟨a₀⟩ := ‹Nonempty A›
    let u : Fin n → A := fun i =>
      if h : ∃ k : Fin I.card, idxEmb I k = i then y h.choose else a₀
    obtain ⟨x, hxR, hxu⟩ := hfull u
    refine ⟨x, hxR, funext fun k => ?_⟩
    change x (idxEmb I k) = y k
    rw [hxu _ (idxEmb_mem I k)]
    have hex : ∃ k' : Fin I.card, idxEmb I k' = idxEmb I k := ⟨k, rfl⟩
    simp only [u, hex, ↓reduceDIte]
    exact congrArg y (idxEmb_injective I hex.choose_spec)
  · intro huniv u
    have hmem : (u ∘ idxEmb I) ∈ relProj (idxEmb I) R := huniv ▸ Set.mem_univ _
    obtain ⟨x, hxR, hxeq⟩ := hmem
    refine ⟨x, hxR, fun i hi => ?_⟩
    obtain ⟨k, rfl⟩ := idxEmb_surj I hi
    exact congrFun hxeq k

/-- `HasFullProj` is downward-closed in `I`. -/
theorem HasFullProj.subset {A : Type v} {n : ℕ} {R : Set (Fin n → A)} {I J : Finset (Fin n)}
    (hI : HasFullProj R I) (hJI : J ⊆ I) : HasFullProj R J :=
  fun u => by
    obtain ⟨x, hxR, hxu⟩ := hI u
    exact ⟨x, hxR, fun i hi => hxu i (hJI hi)⟩

/-- `I` is a maximal coordinate set with full projection in `R`. -/
@[expose] def IsMaximalFullProj {A : Type v} {n : ℕ} (R : Set (Fin n → A))
    (I : Finset (Fin n)) : Prop :=
  HasFullProj R I ∧ ∀ J : Finset (Fin n), I ⊂ J → ¬ HasFullProj R J

/-- Any `HasFullProj` set extends to a maximal one (since `Fin n` is finite). -/
theorem exists_maximalFullProj {A : Type v} {n : ℕ} {R : Set (Fin n → A)}
    {I₀ : Finset (Fin n)} (hI₀ : HasFullProj R I₀) :
    ∃ I : Finset (Fin n), I₀ ⊆ I ∧ IsMaximalFullProj R I := by
  classical
  suffices ∀ k : ℕ, ∀ I : Finset (Fin n), HasFullProj R I → n - I.card ≤ k →
      ∃ I' : Finset (Fin n), I ⊆ I' ∧ IsMaximalFullProj R I' by
    exact this n I₀ hI₀ (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro I hI hle
    refine ⟨I, Finset.Subset.refl I, hI, fun J hIJ _ => ?_⟩
    have h1 : I.card < J.card := Finset.card_lt_card hIJ
    have h2 : J.card ≤ n := by simpa using Finset.card_le_univ J
    omega
  | succ k ih =>
    intro I hI hle
    by_cases hmax : ∀ J : Finset (Fin n), I ⊂ J → ¬ HasFullProj R J
    · exact ⟨I, Finset.Subset.refl I, hI, hmax⟩
    · push Not at hmax
      obtain ⟨J, hIJ, hJfull⟩ := hmax
      have h1 : I.card < J.card := Finset.card_lt_card hIJ
      have h2 : J.card ≤ n := by simpa using Finset.card_le_univ J
      obtain ⟨I', hJI', hI'max⟩ := ih J hJfull (by omega)
      exact ⟨I', hIJ.le.trans hJI', hI'max⟩

/-- Fixing coordinates in `F` to values of `a` and projecting to `p` is pp-definable. -/
private theorem ppDef_fix_and_proj {A : Type v} {ℱ : RelFamily A} {n m : ℕ}
    {R : Set (Fin n → A)} (hR : PPDef ℱ n R) (F : Finset (Fin n)) (a : Fin n → A)
    (p : Fin m → Fin n) :
    PPDef ℱ m {y : Fin m → A | ∃ x ∈ R, (∀ i ∈ F, x i = a i) ∧ x ∘ p = y} := by
  let S : Set (Fin n → A) := R ∩ ⋂ i ∈ F, {x : Fin n → A | x i = a i}
  have hS : PPDef ℱ n S :=
    PPDef.inter hR (ppDef_finset_iInter F fun i _ => PPDef.const i (a i))
  have heq : {y : Fin m → A | ∃ x ∈ R, (∀ i ∈ F, x i = a i) ∧ x ∘ p = y} = relProj p S := by
    ext y
    simp only [mem_relProj_iff, S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
  rw [heq]
  exact PPDef.project p hS

/-! ### Lemma B.10 (`fl:long`) -/

/-- Lemma B.10: for any subdirect relation `R ⊆_sd A^n` and any maximal full-projection
coordinate set `I ⊆ Fin n`, either every tuple in `R` is determined by its projection to `I`,
or `R` pp-defines a proper irredundant subdirect binary relation `R' ⊆_sd A²`. -/
theorem lem_fl_long {A : Type v} {n : ℕ} {R : Set (Fin n → A)}
    (hsub : IsSubdirect R) {I : Finset (Fin n)} (hI : IsMaximalFullProj R I) :
    (∀ x ∈ R, ∀ y ∈ R, (∀ i ∈ I, x i = y i) → x = y) ∨
      ∃ R' : Set (Fin 2 → A),
        PPDef {⟨n, R⟩} 2 R' ∧ IsSubdirect R' ∧ IsIrredundant R' ∧ IsProper R' := by
  classical
  -- Strong induction on the arity `n`
  suffices hstrong : ∀ m : ℕ, ∀ (k : ℕ), k ≤ m → ∀ (S : Set (Fin k → A)),
      IsSubdirect S → ∀ (J : Finset (Fin k)), IsMaximalFullProj S J →
        (∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ J, x i = y i) → x = y) ∨
        ∃ R' : Set (Fin 2 → A),
          PPDef {⟨k, S⟩} 2 R' ∧ IsSubdirect R' ∧ IsIrredundant R' ∧ IsProper R' by
    exact hstrong n n le_rfl R hsub I hI
  intro m
  induction m with
  | zero =>
    intro k hk S _ J _
    left
    intro x _ y _ _
    funext i
    exact (Nat.not_lt_zero i.1 (Nat.lt_of_lt_of_le i.2 hk)).elim
  | succ m ih =>
    intro k hk S hSsub J hJmax
    by_cases hkn : k ≤ m
    · exact ih k hkn S hSsub J hJmax
    have hkeq : k = m + 1 := by omega
    -- Assume `S` does NOT pp-define a proper irredundant subdirect binary relation
    by_cases hbin : ∃ R' : Set (Fin 2 → A),
        PPDef {⟨k, S⟩} 2 R' ∧ IsSubdirect R' ∧ IsIrredundant R' ∧ IsProper R'
    · exact Or.inr hbin
    left
    -- Helper: lift IH from any pp-definable `S'` of arity `< k`
    have hIH_pp : ∀ {k' : ℕ}, k' < k → ∀ {S' : Set (Fin k' → A)},
        PPDef {⟨k, S⟩} k' S' → IsSubdirect S' → ∀ {J' : Finset (Fin k')},
          IsMaximalFullProj S' J' →
          ∀ x ∈ S', ∀ y ∈ S', (∀ i ∈ J', x i = y i) → x = y := by
      intro k' hk' S' hS'pp hS'sub J' hJ'max
      rcases ih k' (by omega) S' hS'sub J' hJ'max with hdet | ⟨R', hR'pp, hR'sub, hR'irr, hR'prop⟩
      · exact hdet
      · exfalso
        apply hbin
        refine ⟨R', hR'pp.trans fun p hp => ?_, hR'sub, hR'irr, hR'prop⟩
        rw [Set.mem_singleton_iff.mp hp]
        exact hS'pp
    -- If `A` is subsingleton, every tuple is trivially determined
    by_cases hsubA : Subsingleton A
    · intro x _ y _ _
      exact funext fun i => Subsingleton.elim (x i) (y i)
    have hntA : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsubA
    have : Nonempty A := hntA.to_nonempty
    -- If `S = univ`, then `J = univ`, trivial
    by_cases hSuniv : S = Set.univ
    · have hJall : J = Finset.univ := by
        by_contra hne
        have hss : J ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
        exact hJmax.2 Finset.univ hss fun u => ⟨u, hSuniv ▸ Set.mem_univ _, fun _ _ => rfl⟩
      intro x _ y _ hxy
      exact funext fun i => hxy i (hJall ▸ Finset.mem_univ i)
    -- Step 1: If `S` is redundant, drop one redundant coordinate outside `J` and apply IH
    by_cases hred : IsRedundant S
    · obtain ⟨i₀, j₀, hne, e, he⟩ := hred
      have hnotboth : ¬ (i₀ ∈ J ∧ j₀ ∈ J) := by
        rintro ⟨hiJ, hjJ⟩
        obtain ⟨a, b, hab⟩ := hntA
        let u : Fin k → A := fun r => if r = i₀ then a else if r = j₀ then b else a
        -- Need `(a, b)` where `b ≠ e a`
        obtain ⟨b', hb'⟩ : ∃ b' : A, b' ≠ e a := by
          by_cases h1 : a = e a
          · exact ⟨b, fun h => hab (h1.trans h.symm)⟩
          · exact ⟨a, h1⟩
        let u' : Fin k → A := fun r => if r = i₀ then a else if r = j₀ then b' else a
        obtain ⟨x, hxS, hxu⟩ := hJmax.1 u'
        have hx1 : x i₀ = a := by simpa [u'] using hxu i₀ hiJ
        have hx2 : x j₀ = b' := by simpa [u', hne.symm] using hxu j₀ hjJ
        exact hb' ((he a b').mp ⟨x, hxS, hx1, hx2⟩)
      -- WLOG `j₀ ∉ J` (swap if `i₀ ∉ J`)
      have hex_drop : ∃ i₁ j₁ : Fin k, i₁ ≠ j₁ ∧ j₁ ∉ J ∧
          ∃ e' : A ≃ A, ∀ x ∈ S, x j₁ = e' (x i₁) := by
        by_cases hjJ : j₀ ∈ J
        · have hiJ : i₀ ∉ J := fun hi => hnotboth ⟨hi, hjJ⟩
          refine ⟨j₀, i₀, hne.symm, hiJ, e.symm, fun x hxS => ?_⟩
          have h := (he (x i₀) (x j₀)).mp ⟨x, hxS, rfl, rfl⟩
          rw [h, e.symm_apply_apply]
        · refine ⟨i₀, j₀, hne, hjJ, e, fun x hxS => (he (x i₀) (x j₀)).mp ⟨x, hxS, rfl, rfl⟩⟩
      obtain ⟨i₁, j₁, hne1, hj₁J, e', he'⟩ := hex_drop
      let K : Finset (Fin k) := Finset.univ.erase j₁
      have hKcard : K.card < k := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin]
        omega
      let S' : Set (Fin K.card → A) := relProj (idxEmb K) S
      have hS'pp : PPDef {⟨k, S⟩} K.card S' :=
        PPDef.project (idxEmb K) (PPDef.basic (Set.mem_singleton _))
      have hS'sub : IsSubdirect S' := fun r a => by
        obtain ⟨x, hxS, hxr⟩ := hSsub (idxEmb K r) a
        exact ⟨x ∘ idxEmb K, ⟨x, hxS, rfl⟩, hxr⟩
      let J' : Finset (Fin K.card) := Finset.univ.filter fun r => idxEmb K r ∈ J
      have hJ'full : HasFullProj S' J' := by
        intro u
        let u' : Fin k → A := fun i =>
          if h : ∃ r : Fin K.card, idxEmb K r = i then u h.choose else (Classical.arbitrary A)
        obtain ⟨x, hxS, hxu⟩ := hJmax.1 u'
        refine ⟨x ∘ idxEmb K, ⟨x, hxS, rfl⟩, fun r hr => ?_⟩
        have hrJ : idxEmb K r ∈ J := (Finset.mem_filter.mp hr).2
        change x (idxEmb K r) = u r
        rw [hxu _ hrJ]
        have hex : ∃ r' : Fin K.card, idxEmb K r' = idxEmb K r := ⟨r, rfl⟩
        simp only [u', hex, ↓reduceDIte]
        exact congrArg u (idxEmb_injective K hex.choose_spec)
      have hJ'max : IsMaximalFullProj S' J' := by
        refine ⟨hJ'full, fun L hJ'L hLfull => ?_⟩
        let L' : Finset (Fin k) := L.image (idxEmb K)
        have hJL' : J ⊂ L' := by
          rw [Finset.ssubset_iff_of_subset]
          · obtain ⟨r, hrL, hrJ'⟩ := Finset.exists_of_ssubset hJ'L
            refine ⟨idxEmb K r, Finset.mem_image_of_mem _ hrL, ?_⟩
            intro hmem
            exact hrJ' (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩)
          · intro i hiJ
            have hiK : i ∈ K := Finset.mem_erase.mpr ⟨fun h => hj₁J (h ▸ hiJ), Finset.mem_univ i⟩
            obtain ⟨r, rfl⟩ := idxEmb_surj K hiK
            exact Finset.mem_image_of_mem _ (hJ'L.le (Finset.mem_filter.mpr ⟨Finset.mem_univ r,
              hiJ⟩))
        apply hJmax.2 L' hJL'
        intro u
        obtain ⟨y, ⟨x, hxS, rfl⟩, hyu⟩ := hLfull (u ∘ idxEmb K)
        refine ⟨x, hxS, fun i hi => ?_⟩
        obtain ⟨r, hrL, rfl⟩ := Finset.mem_image.mp hi
        exact hyu r hrL
      have hdet' := hIH_pp hKcard hS'pp hS'sub hJ'max
      intro x hxS y hyS hxy
      have hxy' : x ∘ idxEmb K = y ∘ idxEmb K :=
        hdet' (x ∘ idxEmb K) ⟨x, hxS, rfl⟩ (y ∘ idxEmb K) ⟨y, hyS, rfl⟩ fun r hr =>
          hxy (idxEmb K r) (Finset.mem_filter.mp hr).2
      funext i
      by_cases hi : i = j₁
      · subst hi
        rw [he' x hxS, he' y hyS]
        have hi₁K : i₁ ∈ K := Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ i₁⟩
        obtain ⟨r, hr⟩ := idxEmb_surj K hi₁K
        have := congrFun hxy' r
        simp only [Function.comp_apply, hr] at this
        rw [this]
      · have hiK : i ∈ K := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        obtain ⟨r, rfl⟩ := idxEmb_surj K hiK
        exact congrFun hxy' r
    -- Step 2: Now `S` is irredundant and proper!
    -- If `k = 2`, `S` itself is a proper irredundant subdirect binary relation!
    by_cases hk2 : k ≤ 2
    · exfalso
      by_cases hk1 : k ≤ 1
      · have hJall : J = Finset.univ := by
          by_contra hne
          have hcard0 : J.card = 0 := by
            have hlt : J.card < k := by
              simpa [Fintype.card_fin] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
            omega
          have hJempty : J = ∅ := Finset.card_eq_zero.mp hcard0
          have hk1' : k = 1 := by omega
          subst hk1'
          apply hJmax.2 Finset.univ (Finset.ssubset_univ_iff.mpr hne)
          intro u
          obtain ⟨x, hxS, hx0⟩ := hSsub 0 (u 0)
          exact ⟨x, hxS, fun i _ => by fin_cases i; exact hx0⟩
        have hfull : S = Set.univ := by
          ext u
          simp only [Set.mem_univ, iff_true]
          obtain ⟨x, hxS, hxu⟩ := hJmax.1 u
          have : x = u := funext fun i => hxu i (hJall ▸ Finset.mem_univ i)
          rwa [← this]
        exact hSuniv hfull
      · have hk2eq : k = 2 := by omega
        subst hk2eq
        exact hbin ⟨S, PPDef.basic (Set.mem_singleton _), hSsub, hred, hSuniv⟩
    -- So `k ≥ 3`!
    -- Step 3: If `J.card < k - 1`, project onto `J ∪ {q}` for each `q ∉ J` and apply IH!
    by_cases hJlt : J.card < k - 1
    · intro x hxS y hyS hxy
      funext q
      by_cases hqJ : q ∈ J
      · exact hxy q hqJ
      · let K : Finset (Fin k) := insert q J
        have hKcard : K.card < k := by
          rw [Finset.card_insert_of_notMem hqJ]; omega
        let S' : Set (Fin K.card → A) := relProj (idxEmb K) S
        have hS'pp : PPDef {⟨k, S⟩} K.card S' :=
          PPDef.project (idxEmb K) (PPDef.basic (Set.mem_singleton _))
        have hS'sub : IsSubdirect S' := fun r a => by
          obtain ⟨z, hzS, hzr⟩ := hSsub (idxEmb K r) a
          exact ⟨z ∘ idxEmb K, ⟨z, hzS, rfl⟩, hzr⟩
        let J' : Finset (Fin K.card) := Finset.univ.filter fun r => idxEmb K r ∈ J
        have hJ'full : HasFullProj S' J' := by
          intro u
          let u' : Fin k → A := fun i =>
            if h : ∃ r : Fin K.card, idxEmb K r = i then u h.choose else (Classical.arbitrary A)
          obtain ⟨z, hzS, hzu⟩ := hJmax.1 u'
          refine ⟨z ∘ idxEmb K, ⟨z, hzS, rfl⟩, fun r hr => ?_⟩
          have hrJ : idxEmb K r ∈ J := (Finset.mem_filter.mp hr).2
          change z (idxEmb K r) = u r
          rw [hzu _ hrJ]
          have hex : ∃ r' : Fin K.card, idxEmb K r' = idxEmb K r := ⟨r, rfl⟩
          simp only [u', hex, ↓reduceDIte]
          exact congrArg u (idxEmb_injective K hex.choose_spec)
        have hJ'max : IsMaximalFullProj S' J' := by
          refine ⟨hJ'full, fun L hJ'L hLfull => ?_⟩
          let L' : Finset (Fin k) := L.image (idxEmb K)
          have hJL' : J ⊂ L' := by
            rw [Finset.ssubset_iff_of_subset]
            · obtain ⟨r, hrL, hrJ'⟩ := Finset.exists_of_ssubset hJ'L
              refine ⟨idxEmb K r, Finset.mem_image_of_mem _ hrL, ?_⟩
              intro hmem; exact hrJ' (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩)
            · intro i hiJ
              obtain ⟨r, rfl⟩ := idxEmb_surj K (Finset.mem_insert_of_mem hiJ)
              exact Finset.mem_image_of_mem _
                (hJ'L.le (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hiJ⟩))
          apply hJmax.2 L' hJL'
          intro u
          obtain ⟨z', ⟨z, hzS, rfl⟩, hzu⟩ := hLfull (u ∘ idxEmb K)
          refine ⟨z, hzS, fun i hi => ?_⟩
          obtain ⟨r, hrL, rfl⟩ := Finset.mem_image.mp hi
          exact hzu r hrL
        have hdet' := hIH_pp hKcard hS'pp hS'sub hJ'max
        have hxy' : x ∘ idxEmb K = y ∘ idxEmb K :=
          hdet' (x ∘ idxEmb K) ⟨x, hxS, rfl⟩ (y ∘ idxEmb K) ⟨y, hyS, rfl⟩ fun r hr =>
            hxy (idxEmb K r) (Finset.mem_filter.mp hr).2
        obtain ⟨rq, hrq⟩ := idxEmb_surj K (Finset.mem_insert_self q J)
        have := congrFun hxy' rq
        simpa only [Function.comp_apply, hrq] using this
    -- Step 4: `J.card = k - 1`, `k ≥ 3`!
    have hJlt_k : J.card < k := by
      have hne : J ≠ Finset.univ := fun hall => hSuniv <| by
        ext u; simp only [Set.mem_univ, iff_true]
        obtain ⟨x, hxS, hxu⟩ := hJmax.1 u
        have : x = u := funext fun i => hxu i (hall ▸ Finset.mem_univ i)
        rwa [← this]
      simpa [Fintype.card_fin] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
    have hJcard : J.card = k - 1 := by omega
    obtain ⟨q₀, hq₀J⟩ : ∃ q₀ : Fin k, q₀ ∉ J := by
      by_contra hall
      push Not at hall
      have hcard : J.card = k := by
        have := Finset.eq_univ_iff_forall.mpr hall
        simp [this]
      omega
    have hJeq_erase : J = Finset.univ.erase q₀ := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        exact Finset.mem_erase.mpr ⟨fun h => hq₀J (h ▸ hi), Finset.mem_univ i⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ, Fintype.card_fin]
        omega
    -- Assume for contradiction `x, y ∈ S` agree on `J` but differ at `q₀`
    by_contra hnodet
    push Not at hnodet
    obtain ⟨x, hxS, y, hyS, hxyJ, hxyne⟩ := hnodet
    have hxq₀ne : x q₀ ≠ y q₀ := by
      intro heq
      apply hxyne
      funext i
      by_cases hi : i = q₀
      · subst hi; exact heq
      · exact hxyJ i (hJeq_erase ▸ Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    -- Pick any `j₀ ∈ J` (exists since `J.card = k - 1 ≥ 2`)
    have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀J⟩ := hJne
    have hj₀ne : j₀ ≠ q₀ := fun h => hq₀J (h ▸ hj₀J)
    let K : Finset (Fin k) := insert q₀ (J.erase j₀)
    have hKcard : K.card = k - 1 := by
      have h1 : q₀ ∉ J.erase j₀ := fun h => hq₀J (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem h1, Finset.card_erase_of_mem hj₀J]; omega
    -- Claim: `HasFullProj S K`!
    have hKfull : HasFullProj S K := by
      by_contra hnotfull
      let S' : Set (Fin K.card → A) := relProj (idxEmb K) S
      have hS'pp : PPDef {⟨k, S⟩} K.card S' :=
        PPDef.project (idxEmb K) (PPDef.basic (Set.mem_singleton _))
      have hS'sub : IsSubdirect S' := fun r a => by
        obtain ⟨z, hzS, hzr⟩ := hSsub (idxEmb K r) a
        exact ⟨z ∘ idxEmb K, ⟨z, hzS, rfl⟩, hzr⟩
      let J' : Finset (Fin K.card) := Finset.univ.filter fun r => idxEmb K r ∈ J.erase j₀
      have hJ'full : HasFullProj S' J' := by
        intro u
        let u' : Fin k → A := fun i =>
          if h : ∃ r : Fin K.card, idxEmb K r = i then u h.choose else (Classical.arbitrary A)
        obtain ⟨z, hzS, hzu⟩ := (hJmax.1.subset (Finset.erase_subset j₀ J)) u'
        refine ⟨z ∘ idxEmb K, ⟨z, hzS, rfl⟩, fun r hr => ?_⟩
        have hrJ : idxEmb K r ∈ J.erase j₀ := (Finset.mem_filter.mp hr).2
        change z (idxEmb K r) = u r
        rw [hzu _ hrJ]
        have hex : ∃ r' : Fin K.card, idxEmb K r' = idxEmb K r := ⟨r, rfl⟩
        simp only [u', hex, ↓reduceDIte]
        exact congrArg u (idxEmb_injective K hex.choose_spec)
      have hJ'max : IsMaximalFullProj S' J' := by
        refine ⟨hJ'full, fun L hJ'L hLfull => ?_⟩
        -- Since `|J'| = |K| - 1`, any strict superset `L` of `J'` must equal `univ`!
        have hJ'card : J'.card = K.card - 1 := by
          have hqK : q₀ ∈ K := Finset.mem_insert_self q₀ _
          obtain ⟨rq₀, hrq₀⟩ := idxEmb_surj K hqK
          have hJ'eq : J' = Finset.univ.erase rq₀ := by
            ext r
            simp only [J', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
            constructor
            · rintro ⟨_, hJ⟩ heq
              subst heq
              rw [hrq₀] at hJ
              exact hq₀J hJ
            · intro hne_r
              have hmem := idxEmb_mem K r
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · exact (hne_r (idxEmb_injective K (h1.trans hrq₀.symm))).elim
              · exact Finset.mem_erase.mp h2
          rw [hJ'eq, Finset.card_erase_of_mem (Finset.mem_univ rq₀), Finset.card_univ,
            Fintype.card_fin]
        have hLall : L = Finset.univ := by
          apply Finset.eq_univ_of_card
          have hlt := Finset.card_lt_card hJ'L
          have hle := Finset.card_le_univ L
          rw [Fintype.card_fin] at hle ⊢
          omega
        apply hnotfull
        intro u
        obtain ⟨z', ⟨z, hzS, rfl⟩, hzu⟩ := hLfull (u ∘ idxEmb K)
        refine ⟨z, hzS, fun i hi => ?_⟩
        obtain ⟨r, rfl⟩ := idxEmb_surj K hi
        exact hzu r (hLall ▸ Finset.mem_univ r)
      have hdet' := hIH_pp (by omega : K.card < k) hS'pp hS'sub hJ'max
      have hxy' : x ∘ idxEmb K = y ∘ idxEmb K :=
        hdet' (x ∘ idxEmb K) ⟨x, hxS, rfl⟩ (y ∘ idxEmb K) ⟨y, hyS, rfl⟩ fun r hr =>
          hxyJ (idxEmb K r) (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).2)
      obtain ⟨rq₀, hrq₀⟩ := idxEmb_surj K (Finset.mem_insert_self q₀ _)
      have heq := congrFun hxy' rq₀
      simp only [Function.comp_apply, hrq₀] at heq
      exact hxq₀ne heq
    -- Now pick `c ∉ S`, fix `q₀` to `c q₀`, and project to `J` to get `T` of arity `k - 1`
    obtain ⟨c, hcS⟩ : ∃ c : Fin k → A, c ∉ S := by
      by_contra hall
      push Not at hall
      exact hSuniv (Set.eq_univ_iff_forall.mpr hall)
    -- Auxiliary binary relation `B₂ = {(a, b) | ∃ z ∈ S, z|_{J \ {j₀}} = x|_{J \ {j₀}} ∧ z j₀ = a ∧
    -- z q₀ = b}`
    let B₂ : Set (Fin 2 → A) :=
      {w | ∃ z ∈ S, (∀ i ∈ J.erase j₀, z i = x i) ∧ z ∘ (![j₀, q₀] : Fin 2 → Fin k) = w}
    have hB₂pp : PPDef {⟨k, S⟩} 2 B₂ :=
      ppDef_fix_and_proj (PPDef.basic (Set.mem_singleton _)) (J.erase j₀) x ![j₀, q₀]
    have hB₂sub : IsSubdirect B₂ := by
      intro idx a
      fin_cases idx
      · let u : Fin k → A := Function.update x j₀ a
        obtain ⟨z, hzS, hzu⟩ := hJmax.1 u
        refine ⟨![z j₀, z q₀], ⟨z, hzS, fun i hi => ?_, ?_⟩, ?_⟩
        · have hne_ij : i ≠ j₀ := Finset.ne_of_mem_erase hi
          rw [hzu i (Finset.mem_of_mem_erase hi)]
          simp [u, hne_ij]
        · ext r; fin_cases r <;> rfl
        · simpa [u] using hzu j₀ hj₀J
      · let u : Fin k → A := Function.update x q₀ a
        obtain ⟨z, hzS, hzu⟩ := hKfull u
        refine ⟨![z j₀, z q₀], ⟨z, hzS, fun i hi => ?_, ?_⟩, ?_⟩
        · have hne_iq : i ≠ q₀ := fun h => hq₀J (h ▸ Finset.mem_of_mem_erase hi)
          rw [hzu i (Finset.mem_insert_of_mem hi)]
          simp [u, hne_iq]
        · ext r; fin_cases r <;> rfl
        · simpa [u] using hzu q₀ (Finset.mem_insert_self q₀ _)
    have hB₂irr : IsIrredundant B₂ := by
      rintro ⟨i₁, i₂, hne12, e, he⟩
      have hxB : ![x j₀, x q₀] ∈ B₂ :=
        ⟨x, hxS, fun _ _ => rfl, by ext r; fin_cases r <;> rfl⟩
      have hyB : ![x j₀, y q₀] ∈ B₂ :=
        ⟨y, hyS, fun i hi => (hxyJ i (Finset.mem_of_mem_erase hi)).symm, by
          ext r; fin_cases r
          · exact (hxyJ j₀ hj₀J).symm
          · rfl⟩
      fin_cases i₁ <;> fin_cases i₂
      · exact hne12 rfl
      · have h1 := (he (x j₀) (x q₀)).mp ⟨![x j₀, x q₀], hxB, rfl, rfl⟩
        have h2 := (he (x j₀) (y q₀)).mp ⟨![x j₀, y q₀], hyB, rfl, rfl⟩
        exact hxq₀ne (h1.trans h2.symm)
      · have h1 := (he (x q₀) (x j₀)).mp ⟨![x j₀, x q₀], hxB, rfl, rfl⟩
        have h2 := (he (y q₀) (x j₀)).mp ⟨![x j₀, y q₀], hyB, rfl, rfl⟩
        exact hxq₀ne (e.injective (h1.symm.trans h2))
      · exact hne12 rfl
    have hB₂full : B₂ = Set.univ := by
      by_contra hprop
      exact hbin ⟨B₂, hB₂pp, hB₂sub, hB₂irr, hprop⟩
    -- Now define `T` of arity `J.card = k - 1` by fixing `q₀` to `c q₀` and projecting to `J`
    let T : Set (Fin J.card → A) :=
      {w | ∃ z ∈ S, (∀ i ∈ ({q₀} : Finset (Fin k)), z i = c i) ∧ z ∘ idxEmb J = w}
    have hTpp : PPDef {⟨k, S⟩} J.card T :=
      ppDef_fix_and_proj (PPDef.basic (Set.mem_singleton _)) {q₀} c (idxEmb J)
    have hTprop : T ≠ Set.univ := by
      intro hall
      have hcT : (c ∘ idxEmb J) ∈ T := hall ▸ Set.mem_univ _
      obtain ⟨z, hzS, hzq₀, hzeq⟩ := hcT
      have hzc : z = c := by
        funext i
        by_cases hi : i = q₀
        · rw [hi]; exact hzq₀ q₀ (Finset.mem_singleton_self q₀)
        · have hiJ : i ∈ J := hJeq_erase ▸ Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
          obtain ⟨r, rfl⟩ := idxEmb_surj J hiJ
          exact congrFun hzeq r
      exact hcS (hzc ▸ hzS)
    -- `J' = {r | idxEmb J r ≠ j₀}` has full projection in `T`
    obtain ⟨rj₀, hrj₀⟩ := idxEmb_surj J hj₀J
    let J' : Finset (Fin J.card) := Finset.univ.erase rj₀
    have hTfullJ' : HasFullProj T J' := by
      intro u
      let u' : Fin k → A := fun i =>
        if hi : i = q₀ then c q₀
        else if h : ∃ r : Fin J.card, idxEmb J r = i then u h.choose else (Classical.arbitrary A)
      obtain ⟨z, hzS, hzu⟩ := hKfull u'
      have hzq₀ : z q₀ = c q₀ := by simpa [u'] using hzu q₀ (Finset.mem_insert_self q₀ _)
      refine ⟨z ∘ idxEmb J, ⟨z, hzS, fun i hi => by
          rw [Finset.mem_singleton.mp hi]; exact hzq₀, rfl⟩, fun r hr => ?_⟩
      have hrne : r ≠ rj₀ := Finset.ne_of_mem_erase hr
      have hmem : idxEmb J r ∈ J.erase j₀ :=
        Finset.mem_erase.mpr ⟨fun h => hrne (idxEmb_injective J (h.trans hrj₀.symm)),
          idxEmb_mem J r⟩
      have hneq : idxEmb J r ≠ q₀ := fun h => hq₀J (h ▸ idxEmb_mem J r)
      change z (idxEmb J r) = u r
      rw [hzu _ (Finset.mem_insert_of_mem hmem)]
      have hex : ∃ r' : Fin J.card, idxEmb J r' = idxEmb J r := ⟨r, rfl⟩
      simp only [u', hneq, ↓reduceDIte, hex]
      exact congrArg u (idxEmb_injective J hex.choose_spec)
    -- `T` is subdirect (on `J'` by `hTfullJ'`, on `rj₀` by `B₂ = univ`)!
    have hTsub : IsSubdirect T := by
      intro r a
      by_cases hr : r = rj₀
      · have haB : ![a, c q₀] ∈ B₂ := hB₂full ▸ Set.mem_univ _
        obtain ⟨z, hzS, _, hzeq⟩ := haB
        have hzq₀ : z q₀ = c q₀ := congrFun hzeq 1
        have hzj₀ : z j₀ = a := congrFun hzeq 0
        refine ⟨z ∘ idxEmb J, ⟨z, hzS, fun i hi => by
            rw [Finset.mem_singleton.mp hi]; exact hzq₀, rfl⟩, ?_⟩
        change z (idxEmb J r) = a
        rw [hr, hrj₀, hzj₀]
      · obtain ⟨w, hwT, hwu⟩ := hTfullJ' (fun _ => a)
        exact ⟨w, hwT, hwu r (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)⟩
    have hTJ'max : IsMaximalFullProj T J' := by
      refine ⟨hTfullJ', fun L hJ'L hLfull => ?_⟩
      have hLall : L = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hlt := Finset.card_lt_card hJ'L
        have hle := Finset.card_le_univ L
        rw [Finset.card_erase_of_mem (Finset.mem_univ rj₀), Finset.card_univ,
          Fintype.card_fin] at hlt
        rw [Fintype.card_fin] at hle ⊢
        omega
      apply hTprop
      ext u
      simp only [Set.mem_univ, iff_true]
      obtain ⟨w, hwT, hwu⟩ := hLfull u
      have : w = u := funext fun r => hwu r (hLall ▸ Finset.mem_univ r)
      rwa [← this]
    -- Apply IH to `T` (`J.card = k - 1 < k`): `J'` determines `rj₀` in `T`
    have hdetT := hIH_pp (by omega : J.card < k) hTpp hTsub hTJ'max
    -- Contradiction from `B₂ = univ`: pick `a ≠ b ∈ A`, both `(a, c q₀)` and `(b, c q₀)` are in
    -- `B₂`!
    obtain ⟨a, b, hab⟩ := hntA
    have haB : ![a, c q₀] ∈ B₂ := hB₂full ▸ Set.mem_univ _
    have hbB : ![b, c q₀] ∈ B₂ := hB₂full ▸ Set.mem_univ _
    obtain ⟨z₁, hz₁S, hz₁x, hz₁eq⟩ := haB
    obtain ⟨z₂, hz₂S, hz₂x, hz₂eq⟩ := hbB
    have hz₁T : z₁ ∘ idxEmb J ∈ T :=
      ⟨z₁, hz₁S, fun i hi => by rw [Finset.mem_singleton.mp hi]; exact congrFun hz₁eq 1, rfl⟩
    have hz₂T : z₂ ∘ idxEmb J ∈ T :=
      ⟨z₂, hz₂S, fun i hi => by rw [Finset.mem_singleton.mp hi]; exact congrFun hz₂eq 1, rfl⟩
    have heqT : z₁ ∘ idxEmb J = z₂ ∘ idxEmb J := hdetT _ hz₁T _ hz₂T fun r hr => by
      have hrne : r ≠ rj₀ := Finset.ne_of_mem_erase hr
      have hmem : idxEmb J r ∈ J.erase j₀ :=
        Finset.mem_erase.mpr ⟨fun h => hrne (idxEmb_injective J (h.trans hrj₀.symm)),
          idxEmb_mem J r⟩
      change z₁ (idxEmb J r) = z₂ (idxEmb J r)
      rw [hz₁x _ hmem, hz₂x _ hmem]
    have hcontra := congrFun heqT rj₀
    simp only [Function.comp_apply, hrj₀] at hcontra
    have h1 : z₁ j₀ = a := congrFun hz₁eq 0
    have h2 : z₂ j₀ = b := congrFun hz₂eq 0
    exact hab (h1.symm.trans (hcontra.trans h2))

/-! ### Theorem 4.7 (`ff:subdirect`) -/

/-- Helper: if `S ⊆_sd A³` is proper, irredundant, and pp-defines no proper irredundant subdirect
binary relation, then `S` is strongly functional. -/
private theorem isStronglyFunctional_of_ternary {A : Type v} {S : Set (Fin 3 → A)}
    (hsub : IsSubdirect S) (hirr : IsIrredundant S) (hprop : IsProper S)
    (hnobin : ¬ ∃ R' : Set (Fin 2 → A),
      PPDef {⟨3, S⟩} 2 R' ∧ IsSubdirect R' ∧ IsIrredundant R' ∧ IsProper R') :
    FinAlg.IsStronglyFunctional S := by
  classical
  have hbin_full : ∀ i j : Fin 3, i ≠ j → ∀ a b : A, ∃ x ∈ S, x i = a ∧ x j = b := by
    intro i j hij a b
    let B : Set (Fin 2 → A) := relProj (![i, j] : Fin 2 → Fin 3) S
    have hBpp : PPDef {⟨3, S⟩} 2 B := PPDef.project ![i, j] (PPDef.basic (Set.mem_singleton _))
    have hBsub : IsSubdirect B := fun r c => by
      obtain ⟨x, hxS, hxc⟩ := hsub (![i, j] r) c
      exact ⟨x ∘ ![i, j], ⟨x, hxS, rfl⟩, hxc⟩
    have hBirr : IsIrredundant B := by
      rintro ⟨r₁, r₂, hne, e, he⟩
      apply hirr
      refine ⟨![i, j] r₁, ![i, j] r₂, ?_, e, fun u v => ?_⟩
      · fin_cases r₁ <;> fin_cases r₂ <;> simp_all [hij.symm]
      · constructor
        · rintro ⟨x, hxS, h1, h2⟩
          exact (he u v).mp ⟨x ∘ ![i, j], ⟨x, hxS, rfl⟩, h1, h2⟩
        · intro huv
          obtain ⟨w, ⟨x, hxS, rfl⟩, h1, h2⟩ := (he u v).mpr huv
          exact ⟨x, hxS, h1, h2⟩
    have hBfull : B = Set.univ := by
      by_contra hBprop
      exact hnobin ⟨B, hBpp, hBsub, hBirr, hBprop⟩
    have hmem : ![a, b] ∈ B := hBfull ▸ Set.mem_univ _
    obtain ⟨x, hxS, hxeq⟩ := hmem
    exact ⟨x, hxS, congrFun hxeq 0, congrFun hxeq 1⟩
  refine ⟨hbin_full, fun x hxS y hyS i j hij hxi hxj => ?_⟩
  let I : Finset (Fin 3) := {i, j}
  have hIfull : HasFullProj S I := fun u => by
    obtain ⟨z, hzS, hzi, hzj⟩ := hbin_full i j hij (u i) (u j)
    refine ⟨z, hzS, fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hzi
    · rw [Finset.mem_singleton.mp hr']; exact hzj
  have hImax : IsMaximalFullProj S I := by
    refine ⟨hIfull, fun J hIJ hJfull => ?_⟩
    have hIcard : I.card = 2 := Finset.card_pair hij
    have hJall : J = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hlt := Finset.card_lt_card hIJ
      have hle := Finset.card_le_univ J
      rw [Fintype.card_fin] at hle ⊢
      omega
    apply hprop
    ext u
    simp only [Set.mem_univ, iff_true]
    obtain ⟨z, hzS, hzu⟩ := hJfull u
    have : z = u := funext fun r => hzu r (hJall ▸ Finset.mem_univ r)
    rwa [← this]
  rcases lem_fl_long hsub hImax with hdet | hbad
  · exact hdet x hxS y hyS fun r hr => by
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact hxi
      · rw [Finset.mem_singleton.mp hr']; exact hxj
  · exact absurd hbad hnobin

/-- Theorem 4.7 (`ff:subdirect`): let `R ⊆_sd A^n` (`n > 0`) be an irredundant proper relation on a
finite set `A`. Then either `R` pp-defines an irredundant proper subdirect binary relation
`R' ⊆_sd A²`, or there exists a finite set of strongly functional ternary relations
`{R₁, ..., Rₘ}` that is inter-pp-definable with `{R}`. -/
theorem thm_subdirect {A : Type v} [Finite A] {n : ℕ} (hn : 0 < n) {R : Set (Fin n → A)}
    (hsub : IsSubdirect R) (hirr : IsIrredundant R) (hprop : IsProper R) :
    (∃ R' : Set (Fin 2 → A),
      PPDef {⟨n, R⟩} 2 R' ∧ IsSubdirect R' ∧ IsIrredundant R' ∧ IsProper R') ∨
    ∃ (m : ℕ) (Rs : Fin m → Set (Fin 3 → A)),
      (∀ i, IsSubdirect (Rs i) ∧ FinAlg.IsStronglyFunctional (Rs i)) ∧
      InterPPDef {⟨n, R⟩} (Set.range fun i => (⟨3, Rs i⟩ : Σ k, Set (Fin k → A))) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  by_cases hbin : ∃ R' : Set (Fin 2 → A),
      PPDef {⟨n, R⟩} 2 R' ∧ IsSubdirect R' ∧ IsIrredundant R' ∧ IsProper R'
  · exact Or.inl hbin
  right
  let SF : Finset (Set (Fin 3 → A)) :=
    Finset.univ.filter fun T : Set (Fin 3 → A) =>
      PPDef {⟨n, R⟩} 3 T ∧ FinAlg.IsStronglyFunctional T
  let eSF : Fin SF.card ≃ SF :=
    (Fin.castOrderIso (Fintype.card_coe SF).symm).toEquiv.trans (Fintype.equivFin SF).symm
  let Rs : Fin SF.card → Set (Fin 3 → A) := fun i => (eSF i).1
  let 𝒢 : RelFamily A := Set.range fun i => (⟨3, Rs i⟩ : Σ k, Set (Fin k → A))
  have hRs_spec : ∀ i, PPDef {⟨n, R⟩} 3 (Rs i) ∧ FinAlg.IsStronglyFunctional (Rs i) :=
    fun i => (Finset.mem_filter.mp (eSF i).2).2
  have hRs_sub : ∀ i, IsSubdirect (Rs i) := fun i coord a => by
    have hsf := (hRs_spec i).2
    let other : Fin 3 := if coord = 0 then 1 else 0
    have hne : coord ≠ other := by fin_cases coord <;> decide
    obtain ⟨x, hxR, h1, _⟩ := hsf.1 coord other hne a a
    exact ⟨x, hxR, h1⟩
  have hSF_in_𝒢 : ∀ T : Set (Fin 3 → A),
      PPDef {⟨n, R⟩} 3 T → FinAlg.IsStronglyFunctional T → PPDef 𝒢 3 T := by
    intro T hTpp hTsf
    have hmem : T ∈ SF := Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTpp, hTsf⟩
    exact PPDef.basic ⟨eSF.symm ⟨T, hmem⟩, by
      change (⟨3, (eSF (eSF.symm ⟨T, hmem⟩)).1⟩ : Σ k, Set (Fin k → A)) = ⟨3, T⟩
      rw [eSF.apply_symm_apply]⟩
  -- Helper: any `S` pp-definable from `R` cannot pp-define a proper irredundant subdirect binary
  -- rel
  have hno_bin_of_pp : ∀ {l : ℕ} {S : Set (Fin l → A)}, PPDef {⟨n, R⟩} l S →
      ¬ ∃ R' : Set (Fin 2 → A),
        PPDef {⟨l, S⟩} 2 R' ∧ IsSubdirect R' ∧ IsIrredundant R' ∧ IsProper R' := by
    rintro l S hSpp ⟨R', hR'pp, hR'sub, hR'irr, hR'prop⟩
    exact hbin ⟨R', hR'pp.trans fun p hp => by rw [Set.mem_singleton_iff.mp hp]; exact hSpp,
      hR'sub, hR'irr, hR'prop⟩
  -- Helper: if `S` is irredundant, any injective projection `relProj p S` is irredundant
  have hirr_proj : ∀ {l m : ℕ} {S : Set (Fin l → A)} {p : Fin m → Fin l},
      Function.Injective p → IsIrredundant S → IsIrredundant (relProj p S) := by
    rintro l m S p hp hirrS ⟨r₁, r₂, hne, e, he⟩
    apply hirrS
    refine ⟨p r₁, p r₂, fun h => hne (hp h), e, fun a b => ?_⟩
    constructor
    · rintro ⟨x, hxS, h1, h2⟩
      exact (he a b).mp ⟨x ∘ p, ⟨x, hxS, rfl⟩, h1, h2⟩
    · intro hab
      obtain ⟨y, ⟨x, hxS, rfl⟩, h1, h2⟩ := (he a b).mpr hab
      exact ⟨x, hxS, h1, h2⟩
  -- Main strong induction on arity `l ≥ 1`
  have hind : ∀ M : ℕ, ∀ (l : ℕ), 0 < l → l ≤ M → ∀ (S : Set (Fin l → A)),
      PPDef {⟨n, R⟩} l S → IsSubdirect S → IsIrredundant S → IsProper S → PPDef 𝒢 l S := by
    intro M
    induction M with
    | zero => intro l hl h0; omega
    | succ M ih =>
      intro l hlpos hle S hSpp hSsub hSirr hSprop
      by_cases hlM : l ≤ M
      · exact ih l hlpos hlM S hSpp hSsub hSirr hSprop
      have hleq : l = M + 1 := by omega
      -- Deduce `Nontrivial A` from `0 < l`, `IsSubdirect S`, `IsProper S`
      have hntA : Nontrivial A := by
        by_contra hsubA
        rw [not_nontrivial_iff_subsingleton] at hsubA
        apply hSprop
        ext u
        simp only [Set.mem_univ, iff_true]
        obtain ⟨x, hxS, _⟩ := hSsub ⟨0, hlpos⟩ (u ⟨0, hlpos⟩)
        have : x = u := funext fun i => Subsingleton.elim (x i) (u i)
        rwa [← this]
      have : Nonempty A := hntA.to_nonempty
      -- Arity `l = 1` impossible (subdirect ⇒ full)
      by_cases hl1 : l = 1
      · exfalso
        subst hl1
        apply hSprop
        ext u
        simp only [Set.mem_univ, iff_true]
        obtain ⟨x, hxS, hx0⟩ := hSsub 0 (u 0)
        have : x = u := funext fun i => by fin_cases i; exact hx0
        rwa [← this]
      -- Arity `l = 2` impossible by `hbin`
      by_cases hl2 : l = 2
      · exfalso
        subst hl2
        exact hbin ⟨S, hSpp, hSsub, hSirr, hSprop⟩
      -- Arity `l = 3`: `S` is strongly functional, so `S ∈ 𝒢`!
      by_cases hl3 : l = 3
      · subst hl3
        exact hSF_in_𝒢 S hSpp (isStronglyFunctional_of_ternary hSsub hSirr hSprop
          (hno_bin_of_pp hSpp))
      -- Now `l ≥ 4`!
      have hl4 : 4 ≤ l := by omega
      -- Take a maximal full coordinate set `I ⊆ Fin l`
      have h0full : HasFullProj S ∅ := fun _ => by
        obtain ⟨a₀⟩ := ‹Nonempty A›
        obtain ⟨x, hxS, _⟩ := hSsub ⟨0, hlpos⟩ a₀
        exact ⟨x, hxS, fun _ h => (Finset.notMem_empty _ h).elim⟩
      obtain ⟨I, _, hImax⟩ := exists_maximalFullProj h0full
      have hIdet : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ I, x i = y i) → x = y :=
        (lem_fl_long hSsub hImax).resolve_right (hno_bin_of_pp hSpp)
      have hIlt_l : I.card < l := by
        have hne : I ≠ Finset.univ := fun hall => hSprop <| by
          ext u; simp only [Set.mem_univ, iff_true]
          obtain ⟨x, hxS, hxu⟩ := hImax.1 u
          have : x = u := funext fun i => hxu i (hall ▸ Finset.mem_univ i)
          rwa [← this]
        simpa [Fintype.card_fin] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
      -- Case A: `I.card < l - 1`: `S` is the intersection of projections onto `I ∪ {j}` (`j ∉ I`)
      by_cases hIsmall : I.card < l - 1
      · let compI : Finset (Fin l) := Finset.univ \ I
        have hSj_pp : ∀ j ∈ compI,
            PPDef 𝒢 l {x : Fin l →
              A | x ∘ idxEmb (insert j I) ∈ relProj (idxEmb (insert j I)) S} := by
          intro j hj
          have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
          let K := insert j I
          have hKcard : K.card < l := by rw [Finset.card_insert_of_notMem hjI]; omega
          have hKpos : 0 < K.card := Finset.card_pos.mpr ⟨j, Finset.mem_insert_self j I⟩
          let Sj : Set (Fin K.card → A) := relProj (idxEmb K) S
          have hSj_ppR : PPDef {⟨n, R⟩} K.card Sj := PPDef.project (idxEmb K) hSpp
          have hSj_sub : IsSubdirect Sj := fun r a => by
            obtain ⟨x, hxS, hxr⟩ := hSsub (idxEmb K r) a
            exact ⟨x ∘ idxEmb K, ⟨x, hxS, rfl⟩, hxr⟩
          have hSj_irr : IsIrredundant Sj := hirr_proj (idxEmb_injective K) hSirr
          have hSj_𝒢 : PPDef 𝒢 K.card Sj := by
            by_cases hfull : Sj = Set.univ
            · rw [hfull]; exact PPDef.univ
            · exact ih K.card hKpos (by omega) Sj hSj_ppR hSj_sub hSj_irr hfull
          exact PPDef.subst (idxEmb K) hSj_𝒢
        have hSeq : S = ⋂ j ∈ compI,
            {x : Fin l → A | x ∘ idxEmb (insert j I) ∈ relProj (idxEmb (insert j I)) S} := by
          ext x
          simp only [Set.mem_iInter, Set.mem_ofPred_eq, compI, Finset.mem_sdiff, Finset.mem_univ,
            true_and]
          constructor
          · intro hxS j _
            exact ⟨x, hxS, rfl⟩
          · intro hall
            obtain ⟨z, hzS, hzx⟩ := hImax.1 x
            have hzeq : z = x := by
              funext j
              by_cases hjI : j ∈ I
              · exact hzx j hjI
              · obtain ⟨y, hyS, hyx⟩ := hall j hjI
                have hzy : z = y := hIdet z hzS y hyS fun i hi => by
                  rw [hzx i hi]
                  obtain ⟨r, hr⟩ := idxEmb_surj (insert j I) (Finset.mem_insert_of_mem hi)
                  have := congrFun hyx r
                  simp only [Function.comp_apply, hr] at this
                  exact this.symm
                obtain ⟨r, hr⟩ := idxEmb_surj (insert j I) (Finset.mem_insert_self j I)
                have := congrFun hyx r
                simp only [Function.comp_apply, hr] at this
                rw [hzy, this]
            rwa [← hzeq]
        rw [hSeq]
        exact ppDef_finset_iInter compI hSj_pp
      -- Case B: `I.card = l - 1`
      have hIcard : I.card = l - 1 := by omega
      obtain ⟨q₀, hq₀I⟩ : ∃ q₀ : Fin l, q₀ ∉ I := by
        by_contra hall
        push Not at hall
        have hcard : I.card = l := by simp [Finset.eq_univ_iff_forall.mpr hall]
        omega
      have hIeq_erase : I = Finset.univ.erase q₀ := by
        apply Finset.eq_of_subset_of_card_le
        · intro i hi; exact Finset.mem_erase.mpr ⟨fun h => hq₀I (h ▸ hi), Finset.mem_univ i⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ, Fintype.card_fin]
          omega
      -- Subcase B1: some `(l - 1)`-subset `J` has proper projection `proj_J(S)`!
      by_cases hex_propJ : ∃ J : Finset (Fin l), J.card = l - 1 ∧ ¬ HasFullProj S J
      · obtain ⟨J, hJcard, hJnotfull⟩ := hex_propJ
        have hq₀J : q₀ ∈ J := by
          by_contra hq
          have hJI : J ⊆ I := fun i hi =>
            hIeq_erase ▸ Finset.mem_erase.mpr ⟨fun h => hq (h ▸ hi), Finset.mem_univ i⟩
          have hJeqI : J = I := Finset.eq_of_subset_of_card_le hJI (by omega)
          exact hJnotfull (hJeqI ▸ hImax.1)
        let S' : Set (Fin J.card → A) := relProj (idxEmb J) S
        have hS'ppR : PPDef {⟨n, R⟩} J.card S' := PPDef.project (idxEmb J) hSpp
        have hS'sub : IsSubdirect S' := fun r a => by
          obtain ⟨x, hxS, hxr⟩ := hSsub (idxEmb J r) a
          exact ⟨x ∘ idxEmb J, ⟨x, hxS, rfl⟩, hxr⟩
        have hS'irr : IsIrredundant S' := hirr_proj (idxEmb_injective J) hSirr
        have hS'prop : IsProper S' := fun huniv =>
          hJnotfull ((hasFullProj_iff_relProj_univ S J).mpr huniv)
        have hS'𝒢 : PPDef 𝒢 J.card S' :=
          ih J.card (by omega) (by omega) S' hS'ppR hS'sub hS'irr hS'prop
        -- In `S'`, `J \ {q₀}` is maximal full, so by `lem_fl_long` it determines `q₀`!
        obtain ⟨rq₀, hrq₀⟩ := idxEmb_surj J hq₀J
        let J' : Finset (Fin J.card) := Finset.univ.erase rq₀
        have hJ'full : HasFullProj S' J' := by
          intro u
          let u' : Fin l → A := fun i =>
            if h : ∃ r : Fin J.card, idxEmb J r = i then u h.choose else (Classical.arbitrary A)
          have hsubI : J.erase q₀ ⊆ I := fun i hi =>
            hIeq_erase ▸ Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hi, Finset.mem_univ i⟩
          obtain ⟨x, hxS, hxu⟩ := (hImax.1.subset hsubI) u'
          refine ⟨x ∘ idxEmb J, ⟨x, hxS, rfl⟩, fun r hr => ?_⟩
          have hrne : r ≠ rq₀ := Finset.ne_of_mem_erase hr
          have hmem : idxEmb J r ∈ J.erase q₀ :=
            Finset.mem_erase.mpr
              ⟨fun h => hrne (idxEmb_injective J (h.trans hrq₀.symm)), idxEmb_mem J r⟩
          change x (idxEmb J r) = u r
          rw [hxu _ hmem]
          have hex : ∃ r' : Fin J.card, idxEmb J r' = idxEmb J r := ⟨r, rfl⟩
          simp only [u', hex, ↓reduceDIte]
          exact congrArg u (idxEmb_injective J hex.choose_spec)
        have hJ'max : IsMaximalFullProj S' J' := by
          refine ⟨hJ'full, fun L hJ'L hLfull => ?_⟩
          have hLall : L = Finset.univ := by
            apply Finset.eq_univ_of_card
            have hlt := Finset.card_lt_card hJ'L
            have hle := Finset.card_le_univ L
            rw [Finset.card_erase_of_mem (Finset.mem_univ rq₀), Finset.card_univ,
              Fintype.card_fin] at hlt
            rw [Fintype.card_fin] at hle ⊢
            omega
          apply hS'prop
          ext u
          simp only [Set.mem_univ, iff_true]
          obtain ⟨w, hwS', hwu⟩ := hLfull u
          have : w = u := funext fun r => hwu r (hLall ▸ Finset.mem_univ r)
          rwa [← this]
        have hdet' : ∀ u ∈ S', ∀ v ∈ S', (∀ r ∈ J', u r = v r) → u = v :=
          (lem_fl_long hS'sub hJ'max).resolve_right (hno_bin_of_pp hS'ppR)
        -- Now `S = {x | x ∘ idxEmb J ∈ S'}`!
        have hSeq : S = {x : Fin l → A | x ∘ idxEmb J ∈ S'} := by
          ext x
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro hxS; exact ⟨x, hxS, rfl⟩
          · rintro ⟨y, hyS, hyx⟩
            obtain ⟨z, hzS, hzx⟩ := hImax.1 x
            have hzy' : z ∘ idxEmb J = y ∘ idxEmb J :=
              hdet' _ ⟨z, hzS, rfl⟩ _ ⟨y, hyS, rfl⟩ fun r hr => by
                have hrne : r ≠ rq₀ := Finset.ne_of_mem_erase hr
                have hne_q₀ : idxEmb J r ≠ q₀ :=
                  fun h => hrne (idxEmb_injective J (h.trans hrq₀.symm))
                have hiI : idxEmb J r ∈ I :=
                  hIeq_erase ▸ Finset.mem_erase.mpr ⟨hne_q₀, Finset.mem_univ _⟩
                change z (idxEmb J r) = y (idxEmb J r)
                rw [hzx _ hiI]
                exact (congrFun hyx r).symm
            have hzeq : z = x := by
              funext i
              by_cases hi : i = q₀
              · subst hi
                have h1 := congrFun hzy' rq₀
                have h2 := congrFun hyx rq₀
                simp only [Function.comp_apply, hrq₀] at h1 h2
                exact h1.trans h2
              · exact hzx i (hIeq_erase ▸ Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
            rwa [← hzeq]
        rw [hSeq]
        exact PPDef.subst (idxEmb J) hS'𝒢
      -- Subcase B2: EVERY `(l - 1)`-subset of `Fin l` has full projection in `S` (`l ≥ 4`)!
      push Not at hex_propJ
      have hfull_lt : ∀ K : Finset (Fin l), K.card < l → HasFullProj S K := by
        intro K hKlt
        -- Extend `K` to a subset `J` of size `l - 1`
        obtain ⟨q, hqK⟩ : ∃ q : Fin l, q ∉ K := by
          by_contra hall
          push Not at hall
          have := Finset.eq_univ_iff_forall.mpr hall
          simp [this] at hKlt
        have hKJ : K ⊆ Finset.univ.erase q := fun i hi =>
          Finset.mem_erase.mpr ⟨fun h => hqK (h ▸ hi), Finset.mem_univ i⟩
        have hJcard : (Finset.univ.erase q).card = l - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, Fintype.card_fin]
        exact (hex_propJ (Finset.univ.erase q) hJcard).subset hKJ
      -- Pick `c ∉ S` and define ternary `T` by fixing the first `l - 3` coordinates to `c`
      obtain ⟨c, hcS⟩ : ∃ c : Fin l → A, c ∉ S := by
        by_contra hall
        push Not at hall
        exact hSprop (Set.eq_univ_iff_forall.mpr hall)
      let iA : Fin l := ⟨l - 3, by omega⟩
      let iB : Fin l := ⟨l - 2, by omega⟩
      let iC : Fin l := ⟨l - 1, by omega⟩
      let F : Finset (Fin l) := Finset.univ.filter fun i => i.1 < l - 3
      let T : Set (Fin 3 → A) :=
        {w | ∃ x ∈ S, (∀ i ∈ F, x i = c i) ∧ x ∘ (![iA, iB, iC] : Fin 3 → Fin l) = w}
      have hTppR : PPDef {⟨n, R⟩} 3 T :=
        (ppDef_fix_and_proj (PPDef.basic (Set.mem_singleton _)) F c ![iA, iB, iC]).trans
          fun p hp => by rw [Set.mem_singleton_iff.mp hp]; exact hSpp
      have hTprop : IsProper T := by
        intro hall
        have hcT : ![c iA, c iB, c iC] ∈ T := hall ▸ Set.mem_univ _
        obtain ⟨x, hxS, hxF, hxeq⟩ := hcT
        have hxc : x = c := by
          funext i
          by_cases hlt : i.1 < l - 3
          · exact hxF i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
          · have hcases : i = iA ∨ i = iB ∨ i = iC := by
              have : i.1 = l - 3 ∨ i.1 = l - 2 ∨ i.1 = l - 1 := by omega
              rcases this with h | h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Or.inl (Fin.ext h))
              · exact Or.inr (Or.inr (Fin.ext h))
            rcases hcases with rfl | rfl | rfl
            · exact congrFun hxeq 0
            · exact congrFun hxeq 1
            · exact congrFun hxeq 2
        exact hcS (hxc ▸ hxS)
      have hTbin_full : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → ∀ a b : A, ∃ w ∈ T, w r₁ = a ∧ w r₂ = b := by
        intro r₁ r₂ hne a b
        let p : Fin 3 → Fin l := ![iA, iB, iC]
        have hp_inj : Function.Injective p := by
          intro x y h
          fin_cases x <;> fin_cases y <;> simp [p, iA, iB, iC, Fin.ext_iff] at h ⊢ <;> omega
        have hp_notF : ∀ r : Fin 3, p r ∉ F := by
          intro r hr
          have hlt := (Finset.mem_filter.mp hr).2
          fin_cases r <;> dsimp [p, iA, iB, iC] at hlt <;> omega
        let K : Finset (Fin l) := insert (p r₁) (insert (p r₂) F)
        have hFcard : F.card = l - 3 := by
          let eF : Fin (l - 3) ≃ F :=
            { toFun := fun k => ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
              invFun := fun i => ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
          have h := Fintype.card_congr eF
          simpa only [Fintype.card_fin, Fintype.card_coe] using h.symm
        have hKlt : K.card < l := by
          have h1 : p r₂ ∉ F := hp_notF r₂
          have h2 : p r₁ ∉ insert (p r₂) F := by
            intro hm
            rcases Finset.mem_insert.mp hm with heq | hf
            · exact hne (hp_inj heq)
            · exact hp_notF r₁ hf
          rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, hFcard]
          omega
        let u : Fin l → A := fun i => if i = p r₁ then a else if i = p r₂ then b else c i
        obtain ⟨x, hxS, hxu⟩ := hfull_lt K hKlt u
        refine ⟨x ∘ p, ⟨x, hxS, fun i hi => ?_, rfl⟩, ?_, ?_⟩
        · have hne1 : i ≠ p r₁ := fun h => hp_notF r₁ (h ▸ hi)
          have hne2 : i ≠ p r₂ := fun h => hp_notF r₂ (h ▸ hi)
          rw [hxu i (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))]
          simp [u, hne1, hne2]
        · change x (p r₁) = a
          rw [hxu (p r₁) (Finset.mem_insert_self _ _)]
          simp [u]
        · change x (p r₂) = b
          have hne21 : p r₂ ≠ p r₁ := fun h => hne (hp_inj h.symm)
          rw [hxu (p r₂) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))]
          simp [u, hne21]
      have hTsub : IsSubdirect T := fun r a => by
        let other : Fin 3 := if r = 0 then 1 else 0
        have hne : r ≠ other := by fin_cases r <;> decide
        obtain ⟨w, hwT, h1, _⟩ := hTbin_full r other hne a a
        exact ⟨w, hwT, h1⟩
      have hTirr : IsIrredundant T := by
        rintro ⟨r₁, r₂, hne, e, he⟩
        obtain ⟨a, b, hab⟩ := hntA
        obtain ⟨b', hb'⟩ : ∃ b' : A, b' ≠ e a := by
          by_cases h1 : a = e a
          · exact ⟨b, fun h => hab (h1.trans h.symm)⟩
          · exact ⟨a, h1⟩
        obtain ⟨w, hwT, h1, h2⟩ := hTbin_full r₁ r₂ hne a b'
        exact hb' ((he a b').mp ⟨w, hwT, h1, h2⟩)
      have hTsf : FinAlg.IsStronglyFunctional T :=
        isStronglyFunctional_of_ternary hTsub hTirr hTprop (hno_bin_of_pp hTppR)
      have hT𝒢 : PPDef 𝒢 3 T := hSF_in_𝒢 T hTppR hTsf
      -- Define `U(x₀, ..., x_{l-1}, y) := S(x) ∧ T(y, x_{l-2}, x_{l-1})` (arity `l + 1`)
      -- and its `(l - 1)`-ary projection `U''(x₀, ..., x_{l-3}, y)`!
      let U : Set (Fin (l + 1) → A) :=
        {z | (fun i : Fin l => z (Fin.castSucc i)) ∈ S ∧
          ![z (Fin.last l), z (Fin.castSucc iB), z (Fin.castSucc iC)] ∈ T}
      have hUppR : PPDef {⟨n, R⟩} (l + 1) U := by
        have h1 : PPDef {⟨n, R⟩} (l + 1) {z : Fin (l + 1) → A | z ∘ Fin.castSucc ∈ S} :=
          PPDef.subst Fin.castSucc hSpp
        have h2 : PPDef {⟨n, R⟩} (l + 1)
            {z : Fin (l + 1) → A |
              z ∘ (![Fin.last l, Fin.castSucc iB, Fin.castSucc iC] : Fin 3 → Fin (l + 1)) ∈ T} :=
          PPDef.subst ![Fin.last l, Fin.castSucc iB, Fin.castSucc iC] hTppR
        have heq : U = {z | z ∘ Fin.castSucc ∈ S} ∩
            {z | z ∘ (![Fin.last l, Fin.castSucc iB, Fin.castSucc iC] : Fin 3 →
              Fin (l + 1)) ∈ T} := by
          ext z
          simp only [U, Set.mem_ofPred_eq, Set.mem_inter_iff]
          constructor
          · rintro ⟨hS', hT'⟩
            refine ⟨hS', ?_⟩
            convert hT' using 1; ext r; fin_cases r <;> rfl
          · rintro ⟨hS', hT'⟩
            refine ⟨hS', ?_⟩
            convert hT' using 1; ext r; fin_cases r <;> rfl
        rw [heq]
        exact PPDef.inter h1 h2
      let projU : Fin (l - 1) → Fin (l + 1) := fun k =>
        if h : k.1 < l - 2 then ⟨k.1, by omega⟩ else Fin.last l
      let U'' : Set (Fin (l - 1) → A) := relProj projU U
      have hU''ppR : PPDef {⟨n, R⟩} (l - 1) U'' := PPDef.project projU hUppR
      -- `U''` has full projection on the first `l - 2` coordinates!
      let headU : Finset (Fin (l - 1)) := Finset.univ.erase ⟨l - 2, by omega⟩
      have hU''full_head : HasFullProj U'' headU := by
        intro u
        let K : Finset (Fin l) := Finset.univ.filter fun i => i.1 < l - 2
        have hKlt : K.card < l := by
          have hq : iC ∉ K := by
            simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, iC]; omega
          have hsub : K ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hall =>
            hq (hall ▸ Finset.mem_univ iC)
          simpa [Fintype.card_fin] using Finset.card_lt_card hsub
        let u' : Fin l → A := fun i =>
          if h : i.1 < l - 2 then u ⟨i.1, by omega⟩ else (Classical.arbitrary A)
        obtain ⟨x, hxS, hxu⟩ := hfull_lt K hKlt u'
        obtain ⟨t, htT, ht1, ht2⟩ := hTsf.1 1 2 (by decide) (x iB) (x iC)
        let z : Fin (l + 1) → A := snocFun x (t 0)
        have hzU : z ∈ U := by
          refine ⟨?_, ?_⟩
          · convert hxS using 1; funext i; exact snocFun_castSucc x (t 0) i
          · have hteq : ![z (Fin.last l), z (Fin.castSucc iB), z (Fin.castSucc iC)] = t := by
              ext r; fin_cases r
              · exact snocFun_last x (t 0)
              · exact (snocFun_castSucc x (t 0) iB).trans ht1.symm
              · exact (snocFun_castSucc x (t 0) iC).trans ht2.symm
            rw [hteq]; exact htT
        refine ⟨z ∘ projU, ⟨z, hzU, rfl⟩, fun r hr => ?_⟩
        have hrlt : r.1 < l - 2 := by
          have hne := Finset.ne_of_mem_erase hr
          have hne_val : r.1 ≠ l - 2 := fun h => hne (Fin.ext h)
          omega
        change z (projU r) = u r
        simp only [projU, hrlt, ↓reduceDIte]
        have hcast : (⟨r.1, by omega⟩ : Fin (l + 1)) = Fin.castSucc ⟨r.1, by omega⟩ := rfl
        rw [hcast]; dsimp only [z]; rw [snocFun_castSucc]
        have hmemK : (⟨r.1, by omega⟩ : Fin l) ∈ K :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrlt⟩
        rw [hxu _ hmemK]
        simp [u', hrlt]
      -- On `c₀, ..., c_{l-4}, a, y ∈ U''`, we must have `y = a`!
      have hU''diag : ∀ w ∈ U'', (∀ r : Fin (l - 1), r.1 < l - 3 → w r = c ⟨r.1, by omega⟩) →
          w ⟨l - 2, by omega⟩ = w ⟨l - 3, by omega⟩ := by
        rintro w ⟨z, ⟨hxS, hzT⟩, rfl⟩ hwc
        let x : Fin l → A := fun i => z (Fin.castSucc i)
        have hxF : ∀ i ∈ F, x i = c i := by
          intro i hi
          have hlt : i.1 < l - 3 := (Finset.mem_filter.mp hi).2
          have h := hwc ⟨i.1, by omega⟩ hlt
          have hlt2 : i.1 < l - 2 := by omega
          simp only [Function.comp_apply, projU, hlt2, ↓reduceDIte] at h
          exact h
        have hxT : ![x iA, x iB, x iC] ∈ T := ⟨x, hxS, hxF, by ext r; fin_cases r <;> rfl⟩
        have heqT := hTsf.2 _ hzT _ hxT 1 2 (by decide) rfl rfl
        have h0 := congrFun heqT 0
        have hlast : (z ∘ projU) ⟨l - 2, by omega⟩ = z (Fin.last l) := by
          simp only [Function.comp_apply, projU, Nat.lt_irrefl, ↓reduceDIte]
        have hprev : (z ∘ projU) ⟨l - 3, by omega⟩ = x iA := by
          have hlt2 : l - 3 < l - 2 := by omega
          simp only [Function.comp_apply, projU, hlt2, ↓reduceDIte]
          rfl
        rw [hlast, hprev]
        exact h0
      -- Hence `U''` is proper
      have hU''prop : IsProper U'' := by
        intro hall
        obtain ⟨a, b, hab⟩ := hntA
        let w : Fin (l - 1) → A := fun r =>
          if h : r.1 < l - 3 then c ⟨r.1, by omega⟩
          else if r.1 = l - 3 then a else b
        have hw := hU''diag w (hall ▸ Set.mem_univ w) fun r hr => by simp [w, hr]
        have h1 : w ⟨l - 2, by omega⟩ = b := by
          have h1' : ¬ (l - 2 < l - 3) := by omega
          have h2' : ¬ (l - 2 = l - 3) := by omega
          simp [w, h1', h2']
        have h2 : w ⟨l - 3, by omega⟩ = a := by simp [w]
        rw [h1, h2] at hw
        exact hab hw.symm
      -- `U''` is subdirect
      have hU''sub : IsSubdirect U'' := by
        intro r a
        by_cases hr : r = ⟨l - 2, by omega⟩
        · subst hr
          obtain ⟨t, htT, ht0⟩ := hTsub 0 a
          let K : Finset (Fin l) := {iB, iC}
          have hKlt : K.card < l := by
            have hle : K.card ≤ 2 := Finset.card_le_two
            omega
          let u : Fin l → A := fun i => if i = iB then t 1 else t 2
          obtain ⟨x, hxS, hxu⟩ := hfull_lt K hKlt u
          have hneBC : iC ≠ iB := by
            intro h; have := congrArg Fin.val h; dsimp [iB, iC] at this; omega
          have hxB : x iB = t 1 := by simpa [u] using hxu iB (Finset.mem_insert_self _ _)
          have hxC : x iC = t 2 := by
            simpa [u, hneBC] using hxu iC (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          let z : Fin (l + 1) → A := snocFun x a
          have hzU : z ∈ U := by
            refine ⟨?_, ?_⟩
            · convert hxS using 1; funext i; exact snocFun_castSucc x a i
            · have hteq : ![z (Fin.last l), z (Fin.castSucc iB), z (Fin.castSucc iC)] = t := by
                ext idx; fin_cases idx
                · exact (snocFun_last x a).trans ht0.symm
                · exact (snocFun_castSucc x a iB).trans hxB
                · exact (snocFun_castSucc x a iC).trans hxC
              rw [hteq]; exact htT
          refine ⟨z ∘ projU, ⟨z, hzU, rfl⟩, ?_⟩
          simp only [Function.comp_apply, projU, Nat.lt_irrefl, ↓reduceDIte]
          exact snocFun_last x a
        · obtain ⟨w, hwU'', hwu⟩ := hU''full_head (fun _ => a)
          exact ⟨w, hwU'', hwu r (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)⟩
      -- `headU` is maximal full in `U''`, so `headU` determines the last coordinate in `U''`!
      have hU''max : IsMaximalFullProj U'' headU := by
        refine ⟨hU''full_head, fun L hL hLfull => ?_⟩
        have hLall : L = Finset.univ := by
          apply Finset.eq_univ_of_card
          have hlt := Finset.card_lt_card hL
          have hle := Finset.card_le_univ L
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin] at hlt
          rw [Fintype.card_fin] at hle ⊢
          omega
        apply hU''prop
        ext u
        simp only [Set.mem_univ, iff_true]
        obtain ⟨w, hw, hwu⟩ := hLfull u
        have : w = u := funext fun r => hwu r (hLall ▸ Finset.mem_univ r)
        rwa [← this]
      have hU''det : ∀ w₁ ∈ U'', ∀ w₂ ∈ U'', (∀ r ∈ headU, w₁ r = w₂ r) → w₁ = w₂ :=
        (lem_fl_long hU''sub hU''max).resolve_right (hno_bin_of_pp hU''ppR)
      -- Show `PPDef 𝒢 (l - 1) U''` (either irredundant ⇒ IH, or redundant ⇒ `w (l-2) = w (l-3)`!)
      have hU''𝒢 : PPDef 𝒢 (l - 1) U'' := by
        by_cases hU''irr : IsIrredundant U''
        · exact ih (l - 1) (by omega) (by omega) U'' hU''ppR hU''sub hU''irr hU''prop
        · obtain ⟨r₁, r₂, hne12, e, he⟩ := of_not_not hU''irr
          -- Neither `r₁` nor `r₂` can BOTH lie in `headU` (since `headU` has full projection!)
          have hnotboth : ¬ (r₁ ∈ headU ∧ r₂ ∈ headU) := by
            rintro ⟨h1, h2⟩
            obtain ⟨a, b, hab⟩ := hntA
            obtain ⟨b', hb'⟩ : ∃ b' : A, b' ≠ e a := by
              by_cases h : a = e a
              · exact ⟨b, fun h' => hab (h.trans h'.symm)⟩
              · exact ⟨a, h⟩
            let u : Fin (l - 1) → A := fun r => if r = r₁ then a else b'
            obtain ⟨w, hwU'', hwu⟩ := hU''full_head u
            have hw1 : w r₁ = a := by simpa [u] using hwu r₁ h1
            have hw2 : w r₂ = b' := by simpa [u, hne12.symm] using hwu r₂ h2
            exact hb' ((he a b').mp ⟨w, hwU'', hw1, hw2⟩)
          let rLast : Fin (l - 1) := ⟨l - 2, by omega⟩
          let rPrev : Fin (l - 1) := ⟨l - 3, by omega⟩
          -- One of `r₁, r₂` is `rLast`, the other is `r₀ ∈ headU` with `w rLast = e' (w r₀)`
          have hex_func : ∃ (r₀ : Fin (l - 1)) (e' : A ≃ A),
              r₀ ∈ headU ∧ ∀ w ∈ U'', w rLast = e' (w r₀) := by
            by_cases hr₂ : r₂ = rLast
            · have hr₁ : r₁ ∈ headU :=
                Finset.mem_erase.mpr ⟨fun h => hne12 (h.trans hr₂.symm), Finset.mem_univ r₁⟩
              refine ⟨r₁, e, hr₁, fun w hw => ?_⟩
              rw [← hr₂]
              exact (he (w r₁) (w r₂)).mp ⟨w, hw, rfl, rfl⟩
            · have hr₂h : r₂ ∈ headU := Finset.mem_erase.mpr ⟨hr₂, Finset.mem_univ r₂⟩
              have hr₁ : r₁ = rLast := by
                by_contra hne
                exact hnotboth ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₁⟩, hr₂h⟩
              refine ⟨r₂, e.symm, hr₂h, fun w hw => ?_⟩
              have h := (he (w r₁) (w r₂)).mp ⟨w, hw, rfl, rfl⟩
              rw [← hr₁, h, e.symm_apply_apply]
          obtain ⟨r₀, e', hr₀h, he'⟩ := hex_func
          -- Test on `w_a` with `w_a r = c r` (`r < l - 3`) and `w_a rPrev = a`: `w_a rLast = a`!
          have htest : ∀ a : A, ∃ w ∈ U'',
              (∀ r : Fin (l - 1), r.1 < l - 3 → w r = c ⟨r.1, by omega⟩) ∧
              w rPrev = a ∧ w rLast = a := by
            intro a
            let u : Fin (l - 1) → A := fun r =>
              if h : r.1 < l - 3 then c ⟨r.1, by omega⟩ else a
            obtain ⟨w, hwU'', hwu⟩ := hU''full_head u
            have hwc : ∀ r : Fin (l - 1), r.1 < l - 3 → w r = c ⟨r.1, by omega⟩ := by
              intro r hr
              have hrh : r ∈ headU :=
                Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                  Finset.mem_univ r⟩
              rw [hwu r hrh]; simp [u, hr]
            have hwprev : w rPrev = a := by
              have hph : rPrev ∈ headU := Finset.mem_erase.mpr
                ⟨fun h => by
                  have hv := congrArg Fin.val h; dsimp [rPrev] at hv; omega,
                 Finset.mem_univ rPrev⟩
              rw [hwu rPrev hph]; simp [u, rPrev]
            have hwlast : w rLast = a := (hU''diag w hwU'' hwc).trans hwprev
            exact ⟨w, hwU'', hwc, hwprev, hwlast⟩
          have hr₀_eq : r₀ = rPrev := by
            by_contra hne
            have hr₀lt : r₀.1 < l - 3 := by
              have h1 : r₀.1 ≠ l - 2 := fun h => (Finset.ne_of_mem_erase hr₀h) (Fin.ext h)
              have h2 : r₀.1 ≠ l - 3 := fun h => hne (Fin.ext h)
              omega
            obtain ⟨a, b, hab⟩ := hntA
            obtain ⟨w₁, hw₁, hw₁c, _, hw₁last⟩ := htest a
            obtain ⟨w₂, hw₂, hw₂c, _, hw₂last⟩ := htest b
            have h1 := he' w₁ hw₁
            have h2 := he' w₂ hw₂
            rw [hw₁last, hw₁c r₀ hr₀lt] at h1
            rw [hw₂last, hw₂c r₀ hr₀lt] at h2
            exact hab (h1.trans h2.symm)
          subst hr₀_eq
          have he'_id : ∀ a : A, e' a = a := by
            intro a
            obtain ⟨w, hw, _, hwprev, hwlast⟩ := htest a
            have h := he' w hw
            rw [hwlast, hwprev] at h
            exact h.symm
          -- Hence `U'' = {w | w rLast = w rPrev}`!
          have hU''eq : U'' = {w : Fin (l - 1) → A | w rLast = w rPrev} := by
            ext w
            simp only [Set.mem_ofPred_eq]
            constructor
            · intro hw; rw [he' w hw, he'_id]
            · intro heqw
              obtain ⟨w', hw'U'', hw'w⟩ := hU''full_head w
              have hweq : w' = w := by
                funext r
                by_cases hr : r = rLast
                · subst hr
                  rw [he' w' hw'U'', he'_id, heqw]
                  exact hw'w rPrev (Finset.mem_erase.mpr
                    ⟨fun h => by have := congrArg Fin.val h; dsimp [rPrev] at this; omega,
                     Finset.mem_univ rPrev⟩)
                · exact hw'w r (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
              rwa [← hweq]
          rw [hU''eq]
          exact PPDef.eq rLast rPrev
      -- Finally, show `U = U'` where `U'(x, y) := U''(x₀..x_{l-3}, y) ∧ T(y, x_{l-2}, x_{l-1})`
      -- and `S = relProj Fin.castSucc U'`!
      let U' : Set (Fin (l + 1) → A) :=
        {z | z ∘ projU ∈ U''} ∩
        {z | z ∘ (![Fin.last l, Fin.castSucc iB, Fin.castSucc iC] : Fin 3 → Fin (l + 1)) ∈ T}
      have hU'𝒢 : PPDef 𝒢 (l + 1) U' :=
        PPDef.inter (PPDef.subst projU hU''𝒢)
          (PPDef.subst ![Fin.last l, Fin.castSucc iB, Fin.castSucc iC] hT𝒢)
      have hSeq : S = relProj Fin.castSucc U' := by
        ext x
        simp only [mem_relProj_iff, U', Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · intro hxS
          obtain ⟨t, htT, ht1, ht2⟩ := hTsf.1 1 2 (by decide) (x iB) (x iC)
          let z : Fin (l + 1) → A := snocFun x (t 0)
          have hzU : z ∈ U := by
            refine ⟨?_, ?_⟩
            · convert hxS using 1; funext i; exact snocFun_castSucc x (t 0) i
            · have hteq : ![z (Fin.last l), z (Fin.castSucc iB), z (Fin.castSucc iC)] = t := by
                ext r; fin_cases r
                · exact snocFun_last x (t 0)
                · exact (snocFun_castSucc x (t 0) iB).trans ht1.symm
                · exact (snocFun_castSucc x (t 0) iC).trans ht2.symm
              rw [hteq]; exact htT
          refine ⟨z, ⟨⟨z, hzU, rfl⟩, ?_⟩, funext fun i => snocFun_castSucc x (t 0) i⟩
          convert hzU.2 using 1; ext r; fin_cases r <;> rfl
        · rintro ⟨z, ⟨hzU'', hzT⟩, hzx⟩
          -- `proj_{0..l-2}(S)` is full, so `∃ x' ∈ S` agreeing with `x` on `0..l-2`
          let K : Finset (Fin l) := Finset.univ.erase iC
          have hKlt : K.card < l := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ iC), Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨x', hx'S, hx'x⟩ := hfull_lt K hKlt x
          obtain ⟨t', ht'T, ht'1, ht'2⟩ := hTsf.1 1 2 (by decide) (x' iB) (x' iC)
          let z' : Fin (l + 1) → A := snocFun x' (t' 0)
          have hz'U : z' ∈ U := by
            refine ⟨?_, ?_⟩
            · convert hx'S using 1; funext i; exact snocFun_castSucc x' (t' 0) i
            · have hteq : ![z' (Fin.last l), z' (Fin.castSucc iB), z' (Fin.castSucc iC)] = t' := by
                ext r; fin_cases r
                · exact snocFun_last x' (t' 0)
                · exact (snocFun_castSucc x' (t' 0) iB).trans ht'1.symm
                · exact (snocFun_castSucc x' (t' 0) iC).trans ht'2.symm
              rw [hteq]; exact ht'T
          -- Compare `z' ∘ projU` and `z ∘ projU` in `U''`: they agree on `headU`, so `t' 0 = z
          -- (Fin.last l)`!
          have heq_proj : z' ∘ projU = z ∘ projU :=
            hU''det (z' ∘ projU) ⟨z', hz'U, rfl⟩ (z ∘ projU) hzU'' fun r hr => by
              have hrlt : r.1 < l - 2 := by
                have hne := Finset.ne_of_mem_erase hr
                have : r.1 ≠ l - 2 := fun h => hne (Fin.ext h)
                omega
              change z' (projU r) = z (projU r)
              simp only [projU, hrlt, ↓reduceDIte]
              have hcast : (⟨r.1, by omega⟩ : Fin (l + 1)) = Fin.castSucc ⟨r.1, by omega⟩ := rfl
              rw [hcast]; dsimp only [z']; rw [snocFun_castSucc]
              have hneC : (⟨r.1, by omega⟩ : Fin l) ≠ iC := by
                intro h; have := congrArg Fin.val h; dsimp [iC] at this; omega
              rw [hx'x _ (Finset.mem_erase.mpr ⟨hneC, Finset.mem_univ _⟩)]
              exact (congrFun hzx ⟨r.1, by omega⟩).symm
          have hlast_eq : t' 0 = z (Fin.last l) := by
            have h := congrFun heq_proj ⟨l - 2, by omega⟩
            simp only [Function.comp_apply, projU, Nat.lt_irrefl, ↓reduceDIte] at h
            exact (snocFun_last x' (t' 0)).symm.trans h
          have hneBC : iB ≠ iC := by
            intro h; have := congrArg Fin.val h; dsimp [iB, iC] at this; omega
          have hx'B : x' iB = x iB := hx'x iB (Finset.mem_erase.mpr ⟨hneBC, Finset.mem_univ iB⟩)
          have hzt : ![z (Fin.last l), x iB, x iC] ∈ T := by
            convert hzT using 1
            ext r; fin_cases r
            · rfl
            · exact (congrFun hzx iB).symm
            · exact (congrFun hzx iC).symm
          have hzt' : ![z (Fin.last l), x iB, x' iC] ∈ T := by
            convert ht'T using 1
            ext r; fin_cases r
            · exact hlast_eq.symm
            · rw [← hx'B]; exact ht'1.symm
            · exact ht'2.symm
          have hx'C : x' iC = x iC :=
            congrFun (hTsf.2 _ hzt' _ hzt 0 1 (by decide) rfl rfl) 2
          have hx'eq : x' = x := by
            funext i
            by_cases hi : i = iC
            · subst hi; exact hx'C
            · exact hx'x i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
          rwa [← hx'eq]
      rw [hSeq]
      exact PPDef.project Fin.castSucc hU'𝒢
  refine ⟨SF.card, Rs, fun i => ⟨hRs_sub i, (hRs_spec i).2⟩, ?_, ?_⟩
  · rintro ⟨k, T⟩ ⟨i, hi⟩
    cases hi
    exact (hRs_spec i).1
  · rintro ⟨k, T⟩ hT
    rw [Set.mem_singleton_iff] at hT
    cases hT
    exact hind n n hn le_rfl R (PPDef.basic (Set.mem_singleton _)) hsub hirr hprop

end Papers.arxiv_2104_11808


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

public import Papers.arxiv_2104_11808.Defs
import Papers.arxiv_2104_11808.CloneTransfer
import Papers.arxiv_2104_11808.AppendixA
import Papers.arxiv_2104_11808.Section4Abs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Loop Lemma, 6-ary Siggers Terms, and Abelian Taylor Algebras (FTA)

This module proves three core results supporting Theorem 3.2 (Cyclic Terms) and Theorem 3.4
(Fundamental Theorem of Abelian Taylor Algebras) in `arXiv:2104.11808`:

1. **Loop Lemma (`linked_loop_lemma`)**: every smooth linked binary subuniverse `E ≤_sd 𝒜 × 𝒜`
   of a finite idempotent Taylor algebra contains a loop `(a, a) ∈ E`, yielding a 6-ary Siggers
   term (`exists_siggers6_of_isTaylor`).
2. **Abelian Term Condition & Mal'cev ⇒ Affine Module**: from the diagonal-block congruence
   definition of abelianness (`IsAbelian`), we derive the term condition, rule out nontrivial
   2-absorbing subuniverses (`not_absorbs2_of_isAbelian`), build a Mal'cev term from any `p`-ary
   cyclic term (`p ≥ 3`), and prove that every finite idempotent abelian algebra with a Mal'cev
   term is an affine module (`isAffineModule_of_isAbelian_malcev`).
3. **Simple Abelian Strongly Functional Case (`isAffineModule_of_simple_abelian_sf`)**: every
   simple finite idempotent abelian Taylor algebra with a strongly functional ternary subpower
   is an affine module, hence has a `p`-ary cyclic term for every prime `p > |A|`.
-/

namespace Papers.arxiv_2104_11808

universe u v

public section

/-! ### Part 1: Loop Lemma and 6-ary Siggers Term -/

private theorem absorbsBy_inter {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B C : Set A} {n : ℕ} {t : (Fin n → A) → A}
    (hB : 𝒜.AbsorbsBy B t) (hC : 𝒜.AbsorbsBy C t) : 𝒜.AbsorbsBy (B ∩ C) t :=
  ⟨hB.1, fun a ha =>
    ⟨hB.2 a fun i j hij => (ha i j hij).imp And.left And.left,
     hC.2 a fun i j hij => (ha i j hij).imp And.right And.right⟩⟩

private theorem setImage_relComp_eq {A B C : Type*} (X : Set A)
    (R : Set (A × B)) (S : Set (B × C)) :
    setImage X (relComp R S) = setImage (setImage X R) S := by
  ext z
  simp only [mem_setImage_iff, mem_relComp_iff]
  constructor
  · rintro ⟨x, hx, y, hxy, hyz⟩; exact ⟨y, ⟨x, hx, hxy⟩, hyz⟩
  · rintro ⟨y, ⟨x, hx, hxy⟩, hyz⟩; exact ⟨x, hx, y, hxy, hyz⟩

private theorem subset_setImage_relSub_self {A B : Type*} {X : Set A} {E : Set (A × B)}
    (hsub : ∀ a : A, ∃ b : B, (a, b) ∈ E) : X ⊆ setImage X (relSub E E) := by
  intro a ha
  obtain ⟨b, hab⟩ := hsub a
  exact ⟨a, ha, b, hab, hab⟩

private theorem setImage_relIterComp_succ {A : Type*} (X : Set A) (R : Set (A × A)) (k : ℕ) :
    setImage X (relIterComp R (k + 1)) = setImage (setImage X (relIterComp R k)) R :=
  setImage_relComp_eq X (relIterComp R k) R

private theorem exists_cycle_subset_of_succ {A : Type v} [Finite A]
    {D : Set A} (hDne : D.Nonempty) {R : Set (A × A)}
    (hstep : ∀ x ∈ D, ∃ y ∈ D, (x, y) ∈ R) :
    ∃ Z : Set A, Z.Nonempty ∧ Z ⊆ D ∧
      (∀ z ∈ Z, ∃ z' ∈ Z, (z, z') ∈ R) ∧ (∀ z ∈ Z, ∃ z' ∈ Z, (z', z) ∈ R) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  choose f hfD hfR using hstep
  obtain ⟨x₀, hx₀⟩ := hDne
  let seq : ℕ → {a : A // a ∈ D} := fun k =>
    Nat.rec ⟨x₀, hx₀⟩ (fun _ cur => ⟨f cur.1 cur.2, hfD cur.1 cur.2⟩) k
  have hseq_R : ∀ k : ℕ, ((seq k).1, (seq (k + 1)).1) ∈ R := fun k => hfR (seq k).1 (seq k).2
  have hnotinj : ¬ Function.Injective (fun k : Fin (Fintype.card A + 1) => (seq k.1).1) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hle
    omega
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt.mp (fun h => hij_ne (Fin.ext h))
  have hex : ∃ a b : ℕ, a < b ∧ (seq a).1 = (seq b).1 := by
    rcases hlt_or with h | h
    · exact ⟨i.1, j.1, h, hij_eq⟩
    · exact ⟨j.1, i.1, h, hij_eq.symm⟩
  obtain ⟨a, b, hab, hseq_ab⟩ := hex
  let Z : Set A := {x | ∃ k : ℕ, a ≤ k ∧ k < b ∧ (seq k).1 = x}
  refine ⟨Z, ⟨(seq a).1, a, le_rfl, hab, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨k, _, _, rfl⟩; exact (seq k).2
  · rintro _ ⟨k, hka, hkb, rfl⟩
    by_cases hlast : k + 1 < b
    · exact ⟨(seq (k + 1)).1, ⟨k + 1, by omega, hlast, rfl⟩, hseq_R k⟩
    · have hkb' : k + 1 = b := by omega
      exact ⟨(seq a).1, ⟨a, le_rfl, hab, rfl⟩, by rw [hseq_ab, ← hkb']; exact hseq_R k⟩
  · rintro _ ⟨k, hka, hkb, rfl⟩
    by_cases hfirst : a < k
    · refine ⟨(seq (k - 1)).1, ⟨k - 1, by omega, by omega, rfl⟩, ?_⟩
      have hsucc : k - 1 + 1 = k := by omega
      rw [← hsucc]; exact hseq_R (k - 1)
    · have hka' : k = a := by omega
      subst hka'
      refine ⟨(seq (b - 1)).1, ⟨b - 1, by omega, by omega, rfl⟩, ?_⟩
      have hsucc : b - 1 + 1 = b := by omega
      rw [hseq_ab, ← hsucc]; exact hseq_R (b - 1)

private theorem exists_smooth_absorbing_sub {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} {E : Set (A × A)} (hEsub : (𝒜.prod 𝒜).IsSubuniverse E)
    (hEsd : IsSubdirect₂ E) {D : Set A} (hDne : D.Nonempty) (hDprop : IsProper D)
    (hDsub : 𝒜.IsSubuniverse D) {m : ℕ} {t : (Fin m → A) → A} (ht : 𝒜.AbsorbsBy D t)
    (hdir : (∀ x ∈ D, ∃ y ∈ D, (x, y) ∈ E) ∨ (∀ x ∈ D, ∃ y ∈ D, (y, x) ∈ E)) :
    ∃ C : Set A, C.Nonempty ∧ IsProper C ∧ 𝒜.IsSubuniverse C ∧ 𝒜.AbsorbsBy C t ∧
      (∀ c ∈ C, ∃ d ∈ C, (c, d) ∈ E) ∧ (∀ c ∈ C, ∃ d ∈ C, (d, c) ∈ E) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hZ : ∃ Z : Set A, Z.Nonempty ∧ Z ⊆ D ∧
      (∀ z ∈ Z, ∃ z' ∈ Z, (z, z') ∈ E) ∧ (∀ z ∈ Z, ∃ z' ∈ Z, (z', z) ∈ E) := by
    rcases hdir with hfwd | hbwd
    · exact exists_cycle_subset_of_succ hDne hfwd
    · obtain ⟨Z, hZne, hZD, h1, h2⟩ := exists_cycle_subset_of_succ (R := relInv E) hDne hbwd
      exact ⟨Z, hZne, hZD, h2, h1⟩
  obtain ⟨Z, hZne, hZD, hZfwd, hZbwd⟩ := hZ
  let F : Set A → Set A := fun S => S ∩ setImage S E ∩ setImage S (relInv E)
  let seq : ℕ → Set A := fun k => Nat.rec D (fun _ S => F S) k
  have hseq_sub_prev : ∀ k, seq (k + 1) ⊆ seq k := fun k x hx => hx.1.1
  have hseq_mono : ∀ {i j}, i ≤ j → seq j ⊆ seq i := by
    intro i j hij
    induction hij with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (hseq_sub_prev _).trans ih
  have hZ_sub : ∀ k, Z ⊆ seq k := by
    intro k
    induction k with
    | zero => exact hZD
    | succ k ih =>
      intro z hz
      obtain ⟨z₁, hz₁Z, hz₁E⟩ := hZbwd z hz
      obtain ⟨z₂, hz₂Z, hz₂E⟩ := hZfwd z hz
      exact ⟨⟨ih hz, z₁, ih hz₁Z, hz₁E⟩, z₂, ih hz₂Z, hz₂E⟩
  have hEinv_sub : (𝒜.prod 𝒜).IsSubuniverse (relInv E) := isSubuniverse_relInv hEsub
  have hEinv_sd : IsSubdirect₂ (relInv E) := ⟨hEsd.2, hEsd.1⟩
  have hseq_subalg : ∀ k, 𝒜.IsSubuniverse (seq k) := by
    intro k
    induction k with
    | zero => exact hDsub
    | succ k ih =>
      exact (ih.inter (isSubuniverse_setImage ih hEsub)).inter
        (isSubuniverse_setImage ih hEinv_sub)
  have hseq_abs : ∀ k, 𝒜.AbsorbsBy (seq k) t := by
    intro k
    induction k with
    | zero => exact ht
    | succ k ih =>
      exact absorbsBy_inter (absorbsBy_inter ih (absorbsBy_setImage hEsub hEsd ih))
        (absorbsBy_setImage hEinv_sub hEinv_sd ih)
  let seqFin : ℕ → Finset A :=
    fun k => @Finset.filter A (fun x => x ∈ seq k) (Classical.decPred _) Finset.univ
  have hfix : ∃ k ≤ Fintype.card A, seq (k + 1) = seq k := by
    by_contra hno
    push Not at hno
    have hlt : ∀ k ≤ Fintype.card A, (seqFin (k + 1)).card < (seqFin k).card := by
      intro k hk
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [seqFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hseq_sub_prev k hx
      · intro heq
        apply hno k hk
        ext x
        have := Finset.ext_iff.mp heq x
        simpa only [seqFin, Finset.mem_filter, Finset.mem_univ, true_and] using this
    have hdec : ∀ k ≤ Fintype.card A + 1, (seqFin k).card + k ≤ (seqFin 0).card := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hlt k (by omega)
        omega
    have hcard0 : (seqFin 0).card ≤ Fintype.card A := Finset.card_le_univ _
    have hfin := hdec (Fintype.card A + 1) le_rfl
    omega
  obtain ⟨k, _, hkeq⟩ := hfix
  refine ⟨seq k, hZne.mono (hZ_sub k), fun hall => hDprop ?_, hseq_subalg k, hseq_abs k, ?_, ?_⟩
  · exact Set.eq_univ_of_subset (hseq_mono (Nat.zero_le k)) hall
  · intro c hc
    have hc' : c ∈ seq (k + 1) := hkeq.symm ▸ hc
    obtain ⟨d, hd, hcd⟩ := hc'.2
    exact ⟨d, hd, hcd⟩
  · intro c hc
    have hc' : c ∈ seq (k + 1) := hkeq.symm ▸ hc
    obtain ⟨d, hd, hdc⟩ := hc'.1.2
    exact ⟨d, hd, hdc⟩

private theorem relIterComp_mem_iff_chain {A : Type v} {R : Set (A × A)} :
    ∀ {k : ℕ} {a b : A},
      (a, b) ∈ relIterComp R k ↔
        ∃ w : Fin (k + 2) → A, w 0 = a ∧ w (Fin.last (k + 1)) = b ∧
          ∀ i : Fin (k + 1), (w (Fin.castSucc i), w i.succ) ∈ R := by
  intro k
  induction k with
  | zero =>
    intro a b
    constructor
    · intro h
      refine ⟨![a, b], rfl, rfl, fun i => ?_⟩
      fin_cases i; exact h
    · rintro ⟨w, h0, h1, hw⟩
      have hlast : (0 : Fin 1).succ = Fin.last 1 := rfl
      have hcast : Fin.castSucc (0 : Fin 1) = (0 : Fin 2) := rfl
      have hstep := hw 0
      rw [hcast, h0, hlast, h1] at hstep
      exact hstep
  | succ k ih =>
    intro a b
    constructor
    · rintro ⟨c, hac, hcb⟩
      obtain ⟨w, hw0, hwl, hw⟩ := ih.mp hac
      refine ⟨Fin.snoc (α := fun _ => A) w b, ?_, by simp, fun i => ?_⟩
      · change Fin.snoc (α := fun _ => A) w b (Fin.castSucc 0) = a
        rw [Fin.snoc_castSucc]; exact hw0
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · have h1 : Fin.castSucc (Fin.last (k + 1)) = Fin.castSucc (Fin.last (k + 1)) := rfl
          rw [Fin.snoc_castSucc, hwl, Fin.succ_last, Fin.snoc_last]
          exact hcb
        · have hsucc_eq : (Fin.castSucc j).succ = Fin.castSucc j.succ := rfl
          rw [Fin.snoc_castSucc, hsucc_eq, Fin.snoc_castSucc]
          exact hw j
    · rintro ⟨w, h0, hlast, hw⟩
      refine ⟨w (Fin.castSucc (Fin.last (k + 1))), ?_, ?_⟩
      · refine ih.mpr ⟨w ∘ Fin.castSucc, h0, rfl, fun j => ?_⟩
        exact hw (Fin.castSucc j)
      · have := hw (Fin.last (k + 1))
        rwa [Fin.succ_last, hlast] at this

/-- Loop Lemma (Barto–Kozik 2012, Theorem 3.2): every smooth linked binary subuniverse of a finite
idempotent Taylor algebra contains a loop `(a, a) ∈ E`. -/
theorem linked_loop_lemma {σ : AlgSignature.{u}} {A : Type v} [Finite A] [Nonempty A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hT : 𝒜.IsTaylor)
    {E : Set (A × A)} (hEsub : (𝒜.prod 𝒜).IsSubuniverse E)
    (hEsd : IsSubdirect₂ E) (hElink : IsLinked E) :
    ∃ a : A, (a, a) ∈ E := by
  classical
  have hind : ∀ (n : ℕ) (B : Type v) [Fintype B] [Nonempty B] (ℬ : FinAlg σ B),
      Fintype.card B ≤ n → ℬ.IsIdempotent → ℬ.IsTaylor →
      ∀ (E : Set (B × B)), (ℬ.prod ℬ).IsSubuniverse E → IsSubdirect₂ E → IsLinked E →
        ∃ a : B, (a, a) ∈ E := by
    intro n
    induction n with
    | zero =>
      intro B _ _ _ hle
      have hpos : 0 < Fintype.card B := Fintype.card_pos
      omega
    | succ n ih =>
      intro B _ _ ℬ hcard hBid hBT E hEsub hEsd hElink
      by_cases huniv : E = Set.univ
      · obtain ⟨b⟩ := ‹Nonempty B›
        exact ⟨b, huniv ▸ Set.mem_univ (b, b)⟩
      · obtain ⟨B₀, ⟨hB₀ne, hB₀prop⟩, hB₀sub, m, t, ht_mem, ht_abs⟩ :=
          thm_AT hBid hBT hEsub hEsd huniv hElink
        have hmpos : 0 < m := ℬ.clone.arity_pos ht_mem
        have hht : ℬ.AbsorbsBy B₀ t := ⟨ht_mem, ht_abs⟩
        let S : Set (B × B) := relSub E E
        have hSsub : (ℬ.prod ℬ).IsSubuniverse S := isSubuniverse_relSub hEsub hEsub
        have hSsd : IsSubdirect₂ S :=
          ⟨fun a => by obtain ⟨y, hay⟩ := hEsd.1 a; exact ⟨a, y, hay, hay⟩,
           fun a => by obtain ⟨y, hay⟩ := hEsd.1 a; exact ⟨a, y, hay, hay⟩⟩
        let seqB : ℕ → Set B := fun k => Nat.rec B₀ (fun _ X => setImage X S) k
        have hseq_sub : ∀ k, ℬ.IsSubuniverse (seqB k) := by
          intro k
          induction k with
          | zero => exact hB₀sub
          | succ k ihk => exact isSubuniverse_setImage ihk hSsub
        have hseq_abs : ∀ k, ℬ.AbsorbsBy (seqB k) t := by
          intro k
          induction k with
          | zero => exact hht
          | succ k ihk => exact absorbsBy_setImage hSsub hSsd ihk
        have hseq_ne : ∀ k, (seqB k).Nonempty := by
          intro k
          induction k with
          | zero => exact hB₀ne
          | succ k ihk =>
            obtain ⟨x, hx⟩ := ihk
            exact ⟨x, subset_setImage_relSub_self hEsd.1 hx⟩
        have hseq_iter : ∀ k, seqB (k + 1) = setImage B₀ (relIterComp S k) := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk =>
            change setImage (seqB (k + 1)) S = setImage B₀ (relIterComp S (k + 1))
            rw [ihk, setImage_relIterComp_succ]
        obtain ⟨N, hN⟩ := hElink
        have hfst : Prod.fst '' E = Set.univ := by
          ext a
          simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Set.mem_univ,
            iff_true]
          exact hEsd.1 a
        have hSN : relIterComp S N = Set.univ := by
          change relIterComp (relSub E E) N = Set.univ
          rw [hN, hfst, Set.univ_prod_univ]
        have hseq_univ : seqB (N + 1) = Set.univ := by
          rw [hseq_iter N, hSN]
          ext b
          simp only [mem_setImage_iff, Set.mem_univ, iff_true]
          obtain ⟨b₀, hb₀⟩ := hB₀ne
          exact ⟨b₀, hb₀, trivial⟩
        have hex_univ : ∃ k, seqB k = Set.univ := ⟨N + 1, hseq_univ⟩
        let k₁ := @Nat.find (fun k => seqB k = Set.univ) (Classical.decPred _) hex_univ
        have hk₁_spec : seqB k₁ = Set.univ :=
          @Nat.find_spec (fun k => seqB k = Set.univ) (Classical.decPred _) hex_univ
        have hk₁_pos : 0 < k₁ := by
          by_contra h0
          have hk0 : k₁ = 0 := by omega
          rw [hk0] at hk₁_spec
          exact hB₀prop hk₁_spec
        let X : Set B := seqB (k₁ - 1)
        have hXne : X.Nonempty := hseq_ne (k₁ - 1)
        have hXprop : IsProper X :=
          @Nat.find_min (fun k => seqB k = Set.univ) (Classical.decPred _) hex_univ (k₁ - 1)
            (by omega)
        have hXsub : ℬ.IsSubuniverse X := hseq_sub (k₁ - 1)
        have hXabs : ℬ.AbsorbsBy X t := hseq_abs (k₁ - 1)
        have hXS : setImage X S = Set.univ := by
          have hk : k₁ - 1 + 1 = k₁ := by omega
          change seqB (k₁ - 1 + 1) = Set.univ
          rwa [hk]
        let D : Set B := setImage X E
        have hC_exists : ∃ C : Set B, C.Nonempty ∧ IsProper C ∧ ℬ.IsSubuniverse C ∧
            ℬ.AbsorbsBy C t ∧ (∀ c ∈ C, ∃ d ∈ C, (c, d) ∈ E) ∧
            (∀ c ∈ C, ∃ d ∈ C, (d, c) ∈ E) := by
          by_cases hD : D = Set.univ
          · refine exists_smooth_absorbing_sub hEsub hEsd hXne hXprop hXsub hXabs (Or.inr ?_)
            intro x _
            have hx : x ∈ D := hD ▸ Set.mem_univ x
            exact hx
          · have hDne : D.Nonempty := by
              obtain ⟨x, hx⟩ := hXne
              obtain ⟨y, hxy⟩ := hEsd.1 x
              exact ⟨y, x, hx, hxy⟩
            have hDsub : ℬ.IsSubuniverse D := isSubuniverse_setImage hXsub hEsub
            have hDabs : ℬ.AbsorbsBy D t := absorbsBy_setImage hEsub hEsd hXabs
            refine exists_smooth_absorbing_sub hEsub hEsd hDne hD hDsub hDabs (Or.inl ?_)
            intro x _
            have hx : x ∈ setImage D (relInv E) := by
              rw [← setImage_relComp_eq]; exact hXS ▸ Set.mem_univ x
            obtain ⟨y, hyD, hyx⟩ := hx
            exact ⟨y, hyD, hyx⟩
        obtain ⟨C, hCne, hCprop, hCsub, hCabs, hCfwd, hCbwd⟩ := hC_exists
        have hCcard : Fintype.card C ≤ n := by
          have hlt : Fintype.card C < Fintype.card B := by
            rw [Fintype.card_subtype]
            have hne_u : Finset.univ.filter (· ∈ C) ≠ Finset.univ := by
              intro h
              apply hCprop
              ext x
              have := Finset.ext_iff.mp h x
              simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ] using this
            exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_u)
          omega
        let 𝒞 := ℬ.restrict C hCsub
        have : Nonempty C := hCne.to_subtype
        have hCid : 𝒞.IsIdempotent := fun s c => Subtype.ext (hBid s c.1)
        have hCT : 𝒞.IsTaylor := hBT.restrict hCsub
        let E_C : Set (C × C) := {p | (p.1.1, p.2.1) ∈ E}
        have hECsub : (𝒞.prod 𝒞).IsSubuniverse E_C := fun s x hx =>
          hEsub s (fun i => ((x i).1.1, (x i).2.1)) hx
        have hECsd : IsSubdirect₂ E_C :=
          ⟨fun c => by obtain ⟨d, hd, hcd⟩ := hCfwd c.1 c.2; exact ⟨⟨d, hd⟩, hcd⟩,
           fun c => by obtain ⟨d, hd, hdc⟩ := hCbwd c.1 c.2; exact ⟨⟨d, hd⟩, hdc⟩⟩
        have hEClink : IsLinked E_C := by
          let L : ℕ := m * (N + 1)
          have hLpos : 0 < L := Nat.mul_pos hmpos (Nat.succ_pos N)
          refine ⟨L - 1, ?_⟩
          have hfstC : Prod.fst '' E_C = Set.univ := by
            ext c
            simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Set.mem_univ,
              iff_true]
            exact hECsd.1 c
          rw [hfstC, Set.univ_prod_univ]
          ext ⟨c₁, c₂⟩
          simp only [Set.mem_univ, iff_true]
          obtain ⟨q₁, hq₁C, hq₁E⟩ := hCfwd c₁.1 c₁.2
          obtain ⟨q₂, hq₂C, hq₂E⟩ := hCfwd c₂.1 c₂.2
          have hchain : (c₁.1, c₂.1) ∈ relIterComp S N := hSN ▸ Set.mem_univ _
          obtain ⟨w, hw0, hwl, hw⟩ := relIterComp_mem_iff_chain.mp hchain
          choose y hy1 hy2 using hw
          have hrmul : ∀ r : Fin m, (r.1 + 1) * (N + 1) = r.1 * (N + 1) + (N + 1) := fun r => by
            rw [Nat.add_mul, Nat.one_mul]
          let W : Fin m → ℕ → B := fun r u =>
            if u ≤ r.1 * (N + 1) then c₁.1
            else if h : u < (r.1 + 1) * (N + 1) then
              w ⟨u - r.1 * (N + 1), by have := hrmul r; omega⟩
            else c₂.1
          let Y : Fin m → ℕ → B := fun r u =>
            if u < r.1 * (N + 1) then q₁
            else if h : u < (r.1 + 1) * (N + 1) then
              y ⟨u - r.1 * (N + 1), by have := hrmul r; omega⟩
            else q₂
          have hWY : ∀ (r : Fin m) (u : ℕ), u < L →
              (W r u, Y r u) ∈ E ∧ (W r (u + 1), Y r u) ∈ E := by
            intro r u _
            have hrm := hrmul r
            by_cases h1 : u < r.1 * (N + 1)
            · have hle1 : u ≤ r.1 * (N + 1) := by omega
              have hle2 : u + 1 ≤ r.1 * (N + 1) := by omega
              simp only [W, Y, h1, hle1, hle2, ↓reduceIte]
              exact ⟨hq₁E, hq₁E⟩
            · by_cases h2 : u < (r.1 + 1) * (N + 1)
              · have hY : Y r u = y ⟨u - r.1 * (N + 1), by omega⟩ := by
                  simp only [Y, h1, h2, ↓reduceIte, ↓reduceDIte]
                have hWu : W r u = w ⟨u - r.1 * (N + 1), by omega⟩ := by
                  by_cases heq : u = r.1 * (N + 1)
                  · simp only [W, heq, le_rfl, ↓reduceIte]
                    have hzero : (⟨r.1 * (N + 1) - r.1 * (N + 1), by omega⟩ : Fin (N + 2)) = 0 := by
                      apply Fin.ext; simp
                    rw [hzero, hw0]
                  · have hnotle : ¬ u ≤ r.1 * (N + 1) := by omega
                    simp only [W, hnotle, h2, ↓reduceIte, ↓reduceDIte]
                have hWu1 : W r (u + 1) = w ⟨u - r.1 * (N + 1) + 1, by omega⟩ := by
                  have hnotle : ¬ u + 1 ≤ r.1 * (N + 1) := by omega
                  by_cases h2' : u + 1 < (r.1 + 1) * (N + 1)
                  · simp only [W, hnotle, h2', ↓reduceIte, ↓reduceDIte]
                    congr 1; apply Fin.ext; dsimp only; omega
                  · simp only [W, hnotle, h2', ↓reduceIte, ↓reduceDIte]
                    have hlast : (⟨u - r.1 * (N + 1) + 1, by omega⟩ : Fin (N + 2)) =
                        Fin.last (N + 1) := by
                      apply Fin.ext; dsimp [Fin.last]; omega
                    rw [hlast, hwl]
                rw [hY, hWu, hWu1]
                exact ⟨hy1 ⟨u - r.1 * (N + 1), by omega⟩, hy2 ⟨u - r.1 * (N + 1), by omega⟩⟩
              · have hnotle1 : ¬ u ≤ r.1 * (N + 1) := by omega
                have hnotle2 : ¬ u + 1 ≤ r.1 * (N + 1) := by omega
                have hnot2' : ¬ u + 1 < (r.1 + 1) * (N + 1) := by omega
                simp only [W, Y, h1, h2, hnotle1, hnotle2, hnot2', ↓reduceIte, ↓reduceDIte]
                exact ⟨hq₂E, hq₂E⟩
          have hvC : ∀ u : ℕ, t (fun r => W r u) ∈ C := by
            intro u
            refine hCabs.2 (fun r => W r u) fun r₁ r₂ hne => ?_
            by_cases h1 : r₁.1 * (N + 1) < u ∧ u < (r₁.1 + 1) * (N + 1)
            · right
              have hnot2 : ¬ (r₂.1 * (N + 1) < u ∧ u < (r₂.1 + 1) * (N + 1)) := by
                intro h2
                have hlt1 : r₁.1 < r₂.1 + 1 := by nlinarith
                have hlt2 : r₂.1 < r₁.1 + 1 := by nlinarith
                exact hne (Fin.ext (by omega))
              by_cases ha : u ≤ r₂.1 * (N + 1)
              · simp only [W, ha, ↓reduceIte]; exact c₁.2
              · have hb : ¬ u < (r₂.1 + 1) * (N + 1) := by omega
                simp only [W, ha, hb, ↓reduceIte, ↓reduceDIte]; exact c₂.2
            · left
              by_cases ha : u ≤ r₁.1 * (N + 1)
              · simp only [W, ha, ↓reduceIte]; exact c₁.2
              · have hb : ¬ u < (r₁.1 + 1) * (N + 1) := by omega
                simp only [W, ha, hb, ↓reduceIte, ↓reduceDIte]; exact c₂.2
          have hzC : ∀ u : ℕ, t (fun r => Y r u) ∈ C := by
            intro u
            refine hCabs.2 (fun r => Y r u) fun r₁ r₂ hne => ?_
            by_cases h1 : r₁.1 * (N + 1) ≤ u ∧ u < (r₁.1 + 1) * (N + 1)
            · right
              have hnot2 : ¬ (r₂.1 * (N + 1) ≤ u ∧ u < (r₂.1 + 1) * (N + 1)) := by
                intro h2
                have hlt1 : r₁.1 < r₂.1 + 1 := by nlinarith
                have hlt2 : r₂.1 < r₁.1 + 1 := by nlinarith
                exact hne (Fin.ext (by omega))
              by_cases ha : u < r₂.1 * (N + 1)
              · simp only [Y, ha, ↓reduceIte]; exact hq₁C
              · have hb : ¬ u < (r₂.1 + 1) * (N + 1) := by omega
                simp only [Y, ha, hb, ↓reduceIte, ↓reduceDIte]; exact hq₂C
            · left
              by_cases ha : u < r₁.1 * (N + 1)
              · simp only [Y, ha, ↓reduceIte]; exact hq₁C
              · have hb : ¬ u < (r₁.1 + 1) * (N + 1) := by omega
                simp only [Y, ha, hb, ↓reduceIte, ↓reduceDIte]; exact hq₂C
          rw [relIterComp_mem_iff_chain]
          refine ⟨fun u => ⟨t (fun r => W r u.1), hvC u.1⟩, ?_, ?_, fun u => ?_⟩
          · apply Subtype.ext
            have h0 : ∀ r : Fin m, W r 0 = c₁.1 := fun r => by simp [W]
            change t (fun r => W r 0) = c₁.1
            simp_rw [h0]
            exact (FinAlg.mem_clone_iff.mp ht_mem).idempotent hBid c₁.1
          · apply Subtype.ext
            have hL : ∀ r : Fin m, W r (L - 1 + 1) = c₂.1 := fun r => by
              have hge : (r.1 + 1) * (N + 1) ≤ L - 1 + 1 := by
                have hle : r.1 + 1 ≤ m := r.2
                have : (r.1 + 1) * (N + 1) ≤ m * (N + 1) := Nat.mul_le_mul_right _ hle
                omega
              have hnot1 : ¬ L - 1 + 1 ≤ r.1 * (N + 1) := by nlinarith
              have hnot2 : ¬ L - 1 + 1 < (r.1 + 1) * (N + 1) := by omega
              simp only [W, hnot1, hnot2, ↓reduceIte, ↓reduceDIte]
            change t (fun r => W r (L - 1 + 1)) = c₂.1
            simp_rw [hL]
            exact (FinAlg.mem_clone_iff.mp ht_mem).idempotent hBid c₂.1
          · refine ⟨⟨t (fun r => Y r u.1), hzC u.1⟩, ?_, ?_⟩
            · exact ((isSubpower_binToRel2_iff ℬ E).mpr hEsub).isPolymorphism_termOp
                (FinAlg.mem_clone_iff.mp ht_mem)
                (fun r => ![W r u.1, Y r u.1]) (fun r => (hWY r u.1 (by omega)).1)
            · exact ((isSubpower_binToRel2_iff ℬ E).mpr hEsub).isPolymorphism_termOp
                (FinAlg.mem_clone_iff.mp ht_mem)
                (fun r => ![W r (u.1 + 1), Y r u.1]) (fun r => (hWY r u.1 (by omega)).2)
        obtain ⟨c, hc⟩ := ih C 𝒞 hCcard hCid hCT E_C hECsub hECsd hEClink
        exact ⟨c.1, hc⟩
  have : Fintype A := Fintype.ofFinite A
  exact hind (Fintype.card A) A 𝒜 le_rfl hid hT E hEsub hEsd hElink

/-- Every finite idempotent Taylor algebra has a 6-ary Siggers term operation satisfying
`s(x, y, x, z, y, z) = s(y, x, z, x, z, y)`. -/
theorem exists_siggers6_of_isTaylor {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hT : 𝒜.IsTaylor) :
    ∃ s : (Fin 6 → A) → A, s ∈ 𝒜.clone.ops 6 ∧
      ∀ x y z : A, s ![x, y, x, z, y, z] = s ![y, x, z, x, z, y] := by
  classical
  by_cases hne : IsEmpty A
  · exact ⟨fun x => x 0, 𝒜.clone.proj 0, fun x => isEmptyElim x⟩
  · have : Nonempty A := not_isEmpty_iff.mp hne
    have : Fintype A := Fintype.ofFinite A
    let eIdx : (Fin 3 → A) ≃ Fin (Fintype.card (Fin 3 → A)) := Fintype.equivFin (Fin 3 → A)
    let powA := 𝒜.pow (Fin (Fintype.card (Fin 3 → A)))
    let V : Set (Fin (Fintype.card (Fin 3 → A)) → A) := {g | (g ∘ eIdx) ∈ 𝒜.clone.ops 3}
    have hVsub : powA.IsSubuniverse V := fun s f hf =>
      𝒜.clone.comp (σ.arity_pos s) (by decide) (𝒜.interp_mem_clone s) hf
    let 𝒱 := powA.restrict V hVsub
    have hVid : 𝒱.IsIdempotent := fun s v => Subtype.ext (funext fun k => hid s (v.1 k))
    have hVT : 𝒱.IsTaylor := (hT.pow_fin (Fintype.card (Fin 3 → A))).restrict hVsub
    let projV : Fin 3 → V := fun i =>
      ⟨fun k => eIdx.symm k i, by
        change (fun x : Fin 3 → A => eIdx.symm (eIdx x) i) ∈ 𝒜.clone.ops 3
        simpa using 𝒜.clone.proj (n := 3) i⟩
    have : Nonempty V := ⟨projV 0⟩
    have hVgen : 𝒱.Sg (Set.range projV) = Set.univ := by
      ext ⟨f, hf⟩
      simp only [Set.mem_univ, iff_true]
      have hterm_mem : ∀ {n : ℕ} {t : (Fin n → A) → A}, 𝒜.TermOp n t →
          ∀ (gs : Fin n → V), (∀ i, gs i ∈ 𝒱.Sg (Set.range projV)) →
            ∃ hmem : (fun k => t (fun i => (gs i).1 k)) ∈ V,
              (⟨fun k => t (fun i => (gs i).1 k), hmem⟩ : V) ∈ 𝒱.Sg (Set.range projV) := by
        intro n t ht
        induction ht with
        | proj i =>
          intro gs hgs
          exact ⟨(gs i).2, hgs i⟩
        | @comp sym _ _ g _ ih =>
          intro gs hgs
          have hsub : ∀ r, ∃ hmem : (fun k => g r (fun i => (gs i).1 k)) ∈ V,
              (⟨fun k => g r (fun i => (gs i).1 k), hmem⟩ : V) ∈ 𝒱.Sg (Set.range projV) :=
            fun r => ih r gs hgs
          choose hmem hsg using hsub
          exact ⟨hVsub sym _ hmem, (𝒱.sg_isSubuniverse _) sym (fun r => ⟨_, hmem r⟩) hsg⟩
      obtain ⟨hmem, hsg⟩ := hterm_mem (FinAlg.mem_clone_iff.mp hf) projV
        (fun i => 𝒱.subset_sg _ ⟨i, rfl⟩)
      convert hsg using 1
      apply Subtype.ext; funext k
      change f k = (f ∘ eIdx) (fun i => (projV i).1 k)
      have heq : (fun i : Fin 3 => (projV i).1 k) = eIdx.symm k := rfl
      rw [heq]; simp
    let gen : Fin 6 → V × V :=
      ![(projV 0, projV 1), (projV 1, projV 0), (projV 0, projV 2),
        (projV 2, projV 0), (projV 1, projV 2), (projV 2, projV 1)]
    let E : Set (V × V) := (𝒱.prod 𝒱).Sg (Set.range gen)
    have hEsub : (𝒱.prod 𝒱).IsSubuniverse E := (𝒱.prod 𝒱).sg_isSubuniverse _
    have hEsd : IsSubdirect₂ E := by
      constructor
      · intro v
        let P₁ : Set V := {u | ∃ w, (u, w) ∈ E}
        have hP₁sub : 𝒱.IsSubuniverse P₁ := fun s xs hxs => by
          choose ws hws using hxs
          exact ⟨𝒱.interp s ws, hEsub s (fun i => (xs i, ws i)) hws⟩
        have hP₁gen : Set.range projV ⊆ P₁ := by
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · exact ⟨projV 1, (𝒱.prod 𝒱).subset_sg _ ⟨0, rfl⟩⟩
          · exact ⟨projV 0, (𝒱.prod 𝒱).subset_sg _ ⟨1, rfl⟩⟩
          · exact ⟨projV 0, (𝒱.prod 𝒱).subset_sg _ ⟨3, rfl⟩⟩
        have hv : v ∈ 𝒱.Sg (Set.range projV) := hVgen ▸ Set.mem_univ v
        exact 𝒱.sg_min hP₁sub hP₁gen hv
      · intro v
        let P₂ : Set V := {w | ∃ u, (u, w) ∈ E}
        have hP₂sub : 𝒱.IsSubuniverse P₂ := fun s xs hxs => by
          choose us hus using hxs
          exact ⟨𝒱.interp s us, hEsub s (fun i => (us i, xs i)) hus⟩
        have hP₂gen : Set.range projV ⊆ P₂ := by
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · exact ⟨projV 1, (𝒱.prod 𝒱).subset_sg _ ⟨1, rfl⟩⟩
          · exact ⟨projV 0, (𝒱.prod 𝒱).subset_sg _ ⟨0, rfl⟩⟩
          · exact ⟨projV 0, (𝒱.prod 𝒱).subset_sg _ ⟨2, rfl⟩⟩
        have hv : v ∈ 𝒱.Sg (Set.range projV) := hVgen ▸ Set.mem_univ v
        exact 𝒱.sg_min hP₂sub hP₂gen hv
    have hElink : IsLinked E := by
      let θ := linkedCongruence hEsub hEsd.1
      have h01 : θ.rel (projV 0) (projV 1) :=
        (relIterComp_relSub_eq_eqvGen hEsd.1 _ _).mpr (Relation.ReflTransGen.single
          ⟨projV 2, (𝒱.prod 𝒱).subset_sg _ ⟨2, rfl⟩, (𝒱.prod 𝒱).subset_sg _ ⟨4, rfl⟩⟩)
      have h02 : θ.rel (projV 0) (projV 2) :=
        (relIterComp_relSub_eq_eqvGen hEsd.1 _ _).mpr (Relation.ReflTransGen.single
          ⟨projV 1, (𝒱.prod 𝒱).subset_sg _ ⟨0, rfl⟩, (𝒱.prod 𝒱).subset_sg _ ⟨5, rfl⟩⟩)
      have hall : ∀ v : V, θ.rel (projV 0) v := by
        intro v
        have hblk : 𝒱.IsSubuniverse (θ.block (projV 0)) := θ.block_isSubuniverse hVid (projV 0)
        have hgen : Set.range projV ⊆ θ.block (projV 0) := by
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · exact θ.iseqv.refl _
          · exact h01
          · exact h02
        exact 𝒱.sg_min hblk hgen (hVgen ▸ Set.mem_univ v)
      refine ⟨Fintype.card V, ?_⟩
      have hfst : Prod.fst '' E = Set.univ := by
        ext v
        simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Set.mem_univ,
          iff_true]
        exact hEsd.1 v
      rw [hfst, Set.univ_prod_univ]
      ext ⟨u, v⟩
      simp only [Set.mem_univ, iff_true]
      exact θ.iseqv.trans (θ.iseqv.symm (hall u)) (hall v)
    obtain ⟨h, hhE⟩ := linked_loop_lemma hVid hVT hEsub hEsd hElink
    rw [(𝒱.prod 𝒱).mem_sg_range_iff (g := gen) (by decide : 0 < 6)] at hhE
    obtain ⟨g, hg, hgeq⟩ := hhE
    have hg_term : ∀ {k' : ℕ} {g' : (Fin k' → V × V) → V × V}, (𝒱.prod 𝒱).TermOp k' g' →
        ∃ s : (Fin k' → A) → A, 𝒜.TermOp k' s ∧
          ∀ (ps : Fin k' → V × V) (k : Fin (Fintype.card (Fin 3 → A))),
            ((g' ps).1.1 k = s (fun i => (ps i).1.1 k)) ∧
            ((g' ps).2.1 k = s (fun i => (ps i).2.1 k)) := by
      intro k' g' hg'
      induction hg' with
      | proj i => exact ⟨fun x => x i, FinAlg.TermOp.proj i, fun _ _ => ⟨rfl, rfl⟩⟩
      | comp sym hn _ ih =>
        choose ts hts hteq using ih
        refine ⟨fun x => 𝒜.interp sym (fun r => ts r x), FinAlg.TermOp.comp sym hn hts,
          fun ps k => ⟨?_, ?_⟩⟩
        · change 𝒜.interp sym (fun r => _) = _
          congr 1; funext r; exact (hteq r ps k).1
        · change 𝒜.interp sym (fun r => _) = _
          congr 1; funext r; exact (hteq r ps k).2
    obtain ⟨s, hs, hseq⟩ := hg_term hg
    refine ⟨s, FinAlg.mem_clone_iff.mpr hs, fun x y z => ?_⟩
    let k := eIdx ![x, y, z]
    have h1 := (hseq gen k).1
    have h2 := (hseq gen k).2
    rw [hgeq] at h1 h2
    have h12 : s (fun i => (gen i).1.1 k) = s (fun i => (gen i).2.1 k) :=
      h1.symm.trans h2
    convert h12 using 2
    · ext i; fin_cases i <;> simp [gen, projV, k]
    · ext i; fin_cases i <;> simp [gen, projV, k]

/-! ### Part 2: Abelian Term Condition, No 2-Absorption, and Mal'cev ⇒ Affine Module -/

/-- The Term Condition for an abelian algebra: if `f u = f v` and on each coordinate either
`(u i = x i ∧ v i = y i)` or `(u i = v i ∧ x i = y i)`, then `f x = f y`. -/
theorem isAbelian_term_condition {σ : AlgSignature.{u}} {A : Type v}
    {𝒜 : FinAlg σ A} (hab : 𝒜.IsAbelian) {n : ℕ} {f : (Fin n → A) → A}
    (hf : f ∈ 𝒜.clone.ops n) {u v x y : Fin n → A}
    (hcoord : ∀ i : Fin n, (u i = x i ∧ v i = y i) ∨ (u i = v i ∧ x i = y i))
    (huv : f u = f v) : f x = f y := by
  obtain ⟨θ, hdiag, hblock⟩ := hab
  have hrel : ∀ i : Fin n, θ.rel (u i, v i) (x i, y i) := by
    intro i
    rcases hcoord i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact θ.iseqv.refl _
    · rw [h1, h2]; exact hdiag (v i) (y i)
  have hprod : (𝒜.prod 𝒜).TermOp n (fun p => (f (fun i => (p i).1), f (fun i => (p i).2))) := by
    have ht := FinAlg.mem_clone_iff.mp hf
    clear hf hcoord huv hrel u v x y
    induction ht with
    | proj i => exact FinAlg.TermOp.proj i
    | comp s hn _ ih => exact FinAlg.TermOp.comp s hn ih
  have hres := θ.compat_termOp hprod (x := fun i => (u i, v i)) (y := fun i => (x i, y i)) hrel
  change θ.rel (f u, f v) (f x, f y) at hres
  rw [huv] at hres
  exact hblock (f x) (f y) (f v) (θ.iseqv.symm hres)

/-- No finite idempotent abelian algebra has a nontrivial 2-absorbing subuniverse. -/
theorem not_absorbs2_of_isAbelian {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hab : 𝒜.IsAbelian)
    {B : Set A} (hB2 : 𝒜.Absorbs 2 B) : ¬ IsNontrivial B := by
  classical
  have : Fintype A := Fintype.ofFinite A
  rintro ⟨⟨b, hb⟩, hBprop⟩
  have hex_out : ∃ a : A, a ∉ B := by
    by_contra hall; push Not at hall
    exact hBprop (Set.eq_univ_of_forall hall)
  obtain ⟨a, ha⟩ := hex_out
  obtain ⟨_, f, hf, hfabs⟩ := hB2
  let fIter : ℕ → (Fin 2 → A) → A := fun k =>
    Nat.rec (fun p => p 0) (fun _ g p => f ![g p, p 1]) k
  have hfIter_mem : ∀ k, fIter k ∈ 𝒜.clone.ops 2 := by
    intro k
    induction k with
    | zero => exact 𝒜.clone.proj 0
    | succ k ih =>
      exact 𝒜.clone.comp (by decide) (by decide) hf
        (fun i => by
          fin_cases i
          · exact ih
          · exact 𝒜.clone.proj 1)
  have hfIter_B : ∀ k ≥ 1, ∀ x : A, fIter k ![x, b] ∈ B := by
    intro k hk x
    cases k with
    | zero => omega
    | succ k =>
      exact hfabs ![fIter k ![x, b], b] fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp_all
  have hiter_eq : ∀ k x, fIter k ![x, b] = (fun z => f ![z, b])^[k] x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      change f ![fIter k ![x, b], b] = _
      rw [ih x, Function.iterate_succ_apply']
  have hnotinj : ¬ Function.Injective
      (fun k : Fin (Fintype.card A + 1) => fIter (k.1 + 1) ![a, b]) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hle; omega
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  have hex : ∃ p q : ℕ, 1 ≤ p ∧ p < q ∧ fIter p ![a, b] = fIter q ![a, b] := by
    rcases Nat.lt_or_gt.mp (fun h => hij_ne (Fin.ext h)) with h | h
    · exact ⟨i.1 + 1, j.1 + 1, by omega, by omega, hij_eq⟩
    · exact ⟨j.1 + 1, i.1 + 1, by omega, by omega, hij_eq.symm⟩
  obtain ⟨p, q, hp1, hpq, hpq_eq⟩ := hex
  let d : ℕ := q - p
  have hd_pos : 0 < d := by omega
  let k : ℕ := p * d
  have hk_pos : 1 ≤ k := Nat.mul_pos (by omega) hd_pos
  let b' : A := fIter k ![a, b]
  have hb'B : b' ∈ B := hfIter_B k hk_pos a
  have hbb' : fIter k ![b', b] = b' := by
    change fIter k ![fIter k ![a, b], b] = fIter k ![a, b]
    rw [hiter_eq, hiter_eq, ← Function.iterate_add_apply, ← hiter_eq]
    have hstep_ge : ∀ m ≥ p, fIter (m + d) ![a, b] = fIter m ![a, b] := by
      intro m hm
      rw [show m + d = (m - p) + q by omega, hiter_eq, Function.iterate_add_apply,
        ← hiter_eq q a, ← hpq_eq, hiter_eq p a, ← Function.iterate_add_apply, ← hiter_eq,
        show m - p + p = m by omega]
    have hstep_mul : ∀ r : ℕ, ∀ m ≥ p, fIter (m + r * d) ![a, b] = fIter m ![a, b] := by
      intro r
      induction r with
      | zero => intro m _; simp
      | succ r ihr =>
        intro m hm
        rw [show m + (r + 1) * d = (m + r * d) + d by rw [Nat.add_mul, Nat.one_mul]; omega]
        rw [hstep_ge (m + r * d) (by omega), ihr m hm]
    have hkge : p ≤ k := Nat.le_mul_of_pos_right p hd_pos
    rw [← hiter_eq k a]
    exact hstep_mul p k hkge
  have htc := isAbelian_term_condition hab (hfIter_mem k)
    (u := ![b', b]) (v := ![a, b]) (x := ![b', a]) (y := ![a, a])
    (fun r => by fin_cases r <;> simp) hbb'
  have haa : fIter k ![a, a] = a := by
    have hfun : (![a, a] : Fin 2 → A) = fun _ => a := by ext i; fin_cases i <;> rfl
    rw [hfun]; exact (FinAlg.mem_clone_iff.mp (hfIter_mem k)).idempotent hid a
  rw [haa] at htc
  have hb'aB : fIter k ![b', a] ∈ B := by
    have hb'_in : b' ∈ B := hb'B
    have hrec : ∀ r : ℕ, fIter r ![b', a] ∈ B := by
      intro r
      induction r with
      | zero => exact hb'_in
      | succ m ihm =>
        exact hfabs ![fIter m ![b', a], a] fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp_all
    exact hrec k
  exact ha (htc ▸ hb'aB)

/-- Every finite idempotent abelian algebra with a `p`-ary cyclic term (`p ≥ 3`) has a Mal'cev
term operation. -/
theorem exists_malcev_of_isAbelian_cyclic {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hab : 𝒜.IsAbelian)
    {p : ℕ} (hp : 3 ≤ p) {t : (Fin p → A) → A} (ht : t ∈ 𝒜.clone.ops p)
    (hcyc : IsCyclic t) :
    ∃ m : (Fin 3 → A) → A, m ∈ 𝒜.clone.ops 3 ∧ IsMalcevOp m := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hp0 : 0 < p := by omega
  let h : (Fin 3 → A) → A := fun q =>
    t (fun i : Fin p => if i.1 = 0 then q 0 else if i.1 = 1 then q 1 else q 2)
  have hh_mem : h ∈ 𝒜.clone.ops 3 := by
    convert 𝒜.clone.minor hp0 (by decide : 0 < 3) ht
      (fun i : Fin p => if i.1 = 0 then (0 : Fin 3) else if i.1 = 1 then 1 else 2) using 1
    funext q; dsimp only [h]; congr 1; funext i; dsimp; split_ifs <;> rfl
  have hshift : ∀ (u : Fin p → A) (k : ℕ),
      t (fun i : Fin p => u ⟨(i.1 + k) % p, Nat.mod_lt _ hp0⟩) = t u := by
    intro u k
    induction k with
    | zero =>
      congr 1; funext i; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.2]
    | succ k ih =>
      have h1 := hcyc (fun i : Fin p => u ⟨(i.1 + k) % p, Nat.mod_lt _ hp0⟩)
      rw [← ih, h1]
      congr 1; funext i; congr 1; apply Fin.ext
      dsimp only
      rw [cycShift_val, Nat.mod_add_mod]
      congr 1; omega
  have h1inj : ∀ (a : A),
      Function.Injective (fun x : A => t (Function.update (fun _ => a) ⟨0, hp0⟩ x)) := by
    intro a x y hxy
    have hxy_shift : ∀ r : Fin p,
        t (Function.update (fun _ => a) r x) = t (Function.update (fun _ => a) r y) := by
      intro r
      have hrot : ∀ z : A, t (Function.update (fun _ => a) r z) =
          t (Function.update (fun _ => a) ⟨0, hp0⟩ z) := by
        intro z
        rw [← hshift (Function.update (fun _ => a) r z) r.1]
        congr 1; funext i
        by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, hp0⟩ := Fin.ext hi
          have hmod : (⟨(i.1 + r.1) % p, Nat.mod_lt _ hp0⟩ : Fin p) = r := by
            apply Fin.ext; simp [hi, Nat.mod_eq_of_lt r.2]
          rw [hmod, hi0, Function.update_self, Function.update_self]
        · have hi0 : i ≠ ⟨0, hp0⟩ := fun heq => hi (congrArg Fin.val heq)
          have hne : (⟨(i.1 + r.1) % p, Nat.mod_lt _ hp0⟩ : Fin p) ≠ r := by
            intro heq
            have hval := congrArg Fin.val heq
            dsimp at hval
            have hlt1 : i.1 < p := i.2
            have hlt2 : r.1 < p := r.2
            by_cases hsum : i.1 + r.1 < p
            · rw [Nat.mod_eq_of_lt hsum] at hval; omega
            · have : (i.1 + r.1) % p = i.1 + r.1 - p := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [this] at hval; omega
          rw [Function.update_of_ne hne, Function.update_of_ne hi0]
      rw [hrot x, hrot y]; exact hxy
    have hchain : ∀ k ≤ p,
        t (fun i : Fin p => if i.1 < k then x else a) =
        t (fun i : Fin p => if i.1 < k then y else a) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep1 :
            t (fun i : Fin p => if i.1 < k then x else if i.1 = k then x else a) =
            t (fun i : Fin p => if i.1 < k then x else if i.1 = k then y else a) := by
          apply isAbelian_term_condition hab ht
            (u := Function.update (fun _ => a) ⟨k, by omega⟩ x)
            (v := Function.update (fun _ => a) ⟨k, by omega⟩ y)
          · intro i
            by_cases hik : i.1 = k
            · left
              have hi : i = ⟨k, by omega⟩ := Fin.ext hik
              simp [hi]
            · right
              have hi : i ≠ ⟨k, by omega⟩ := fun h => hik (congrArg Fin.val h)
              simp [Function.update_of_ne hi, hik]
          · exact hxy_shift ⟨k, by omega⟩
        have hstep2 :
            t (fun i : Fin p => if i.1 < k then x else if i.1 = k then y else a) =
            t (fun i : Fin p => if i.1 < k then y else if i.1 = k then y else a) := by
          apply isAbelian_term_condition hab ht
            (u := fun i : Fin p => if i.1 < k then x else a)
            (v := fun i : Fin p => if i.1 < k then y else a)
          · intro i
            by_cases hik : i.1 < k
            · left; simp [hik]
            · right; simp [hik]
          · exact hprev
        have heq1 : (fun i : Fin p => if i.1 < k + 1 then x else a) =
            (fun i : Fin p => if i.1 < k then x else if i.1 = k then x else a) := by
          funext i; by_cases h1 : i.1 < k <;> by_cases h2 : i.1 = k <;> simp [h1, h2] <;> omega
        have heq2 : (fun i : Fin p => if i.1 < k + 1 then y else a) =
            (fun i : Fin p => if i.1 < k then y else if i.1 = k then y else a) := by
          funext i; by_cases h1 : i.1 < k <;> by_cases h2 : i.1 = k <;> simp [h1, h2] <;> omega
        rw [heq1, heq2]
        exact hstep1.trans hstep2
    have hfinal := hchain p le_rfl
    have hxall : (fun i : Fin p => if i.1 < p then x else a) = fun _ => x := by
      funext i; simp [i.2]
    have hyall : (fun i : Fin p => if i.1 < p then y else a) = fun _ => y := by
      funext i; simp [i.2]
    rw [hxall, hyall, (FinAlg.mem_clone_iff.mp ht).idempotent hid x,
      (FinAlg.mem_clone_iff.mp ht).idempotent hid y] at hfinal
    exact hfinal
  have hh_inj1 : ∀ (y w : A), Function.Injective (fun x : A => h ![x, y, w]) := by
    intro y w x₁ x₂ h12
    apply h1inj w
    apply isAbelian_term_condition hab ht
      (u := fun i : Fin p => if i.1 = 0 then x₁ else if i.1 = 1 then y else w)
      (v := fun i : Fin p => if i.1 = 0 then x₂ else if i.1 = 1 then y else w)
    · intro i
      by_cases h0 : i.1 = 0
      · left
        have hi : i = ⟨0, hp0⟩ := Fin.ext h0
        simp [hi]
      · right
        have hi : i ≠ ⟨0, hp0⟩ := fun heq => h0 (congrArg Fin.val heq)
        simp [Function.update_of_ne hi, h0]
    · exact h12
  have hh_inj2 : ∀ (x w : A), Function.Injective (fun y : A => h ![x, y, w]) := by
    intro x w y₁ y₂ h12
    have hshift1 : t (Function.update (fun _ => w) ⟨1, by omega⟩ y₁) =
        t (Function.update (fun _ => w) ⟨1, by omega⟩ y₂) := by
      apply isAbelian_term_condition hab ht
        (u := fun i : Fin p => if i.1 = 0 then x else if i.1 = 1 then y₁ else w)
        (v := fun i : Fin p => if i.1 = 0 then x else if i.1 = 1 then y₂ else w)
      · intro i
        by_cases h1 : i.1 = 1
        · left
          have hi : i = ⟨1, by omega⟩ := Fin.ext h1
          simp [hi]
        · right
          have hi : i ≠ ⟨1, by omega⟩ := fun heq => h1 (congrArg Fin.val heq)
          simp [Function.update_of_ne hi, h1]
      · exact h12
    apply h1inj w
    have hrot : ∀ z : A, t (Function.update (fun _ => w) ⟨1, by omega⟩ z) =
        t (Function.update (fun _ => w) ⟨0, hp0⟩ z) := by
      intro z
      rw [← hshift (Function.update (fun _ => w) ⟨1, by omega⟩ z) 1]
      congr 1; funext i
      by_cases hi : i.1 = 0
      · have hi0 : i = ⟨0, hp0⟩ := Fin.ext hi
        have hmod : (⟨(i.1 + 1) % p, Nat.mod_lt _ hp0⟩ : Fin p) = ⟨1, by omega⟩ := by
          apply Fin.ext; simp [hi, Nat.mod_eq_of_lt (by omega : 1 < p)]
        rw [hmod, hi0, Function.update_self, Function.update_self]
      · have hi0 : i ≠ ⟨0, hp0⟩ := fun heq => hi (congrArg Fin.val heq)
        have hne : (⟨(i.1 + 1) % p, Nat.mod_lt _ hp0⟩ : Fin p) ≠ ⟨1, by omega⟩ := by
          intro heq
          have hval := congrArg Fin.val heq
          dsimp at hval
          have hlt : i.1 < p := i.2
          by_cases hsum : i.1 + 1 < p
          · rw [Nat.mod_eq_of_lt hsum] at hval; omega
          · have : i.1 + 1 = p := by omega
            rw [this, Nat.mod_self] at hval; omega
        rw [Function.update_of_ne hne, Function.update_of_ne hi0]
    rwa [hrot y₁, hrot y₂] at hshift1
  let K : ℕ := (Fintype.card A).factorial
  have hKpos : 0 < K := Nat.factorial_pos _
  let L : ℕ → (Fin 3 → A) → A := fun k =>
    Nat.rec (fun q => q 0) (fun _ g q => h ![g q, q 1, q 2]) k
  let R : ℕ → (Fin 3 → A) → A := fun k =>
    Nat.rec (fun q => q 2) (fun _ g q => h ![q 0, g q, q 1]) k
  have hL_mem : ∀ k, L k ∈ 𝒜.clone.ops 3 := by
    intro k
    induction k with
    | zero => exact 𝒜.clone.proj 0
    | succ k ih =>
      exact 𝒜.clone.comp (by decide) (by decide) hh_mem
        (fun i => by
          fin_cases i
          · exact ih
          · exact 𝒜.clone.proj 1
          · exact 𝒜.clone.proj 2)
  have hR_mem : ∀ k, R k ∈ 𝒜.clone.ops 3 := by
    intro k
    induction k with
    | zero => exact 𝒜.clone.proj 2
    | succ k ih =>
      exact 𝒜.clone.comp (by decide) (by decide) hh_mem
        (fun i => by
          fin_cases i
          · exact 𝒜.clone.proj 0
          · exact ih
          · exact 𝒜.clone.proj 1)
  have hperm_pow : ∀ (e : Equiv.Perm A), e ^ K = 1 := by
    intro e
    have hdvd : orderOf e ∣ K := by
      have h1 : orderOf e ∣ Fintype.card (Equiv.Perm A) := orderOf_dvd_card
      rwa [Fintype.card_perm] at h1
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd
  have hL_iter : ∀ k x y w, L k ![x, y, w] = (fun z => h ![z, y, w])^[k] x := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro x y w
      change h ![L k ![x, y, w], y, w] = _
      rw [ih, Function.iterate_succ_apply']
  have hR_iter : ∀ k x w y, R k ![x, w, y] = (fun z => h ![x, z, w])^[k] y := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro x w y
      change h ![x, R k ![x, w, y], w] = _
      rw [ih, Function.iterate_succ_apply']
  have hLK : ∀ x y w, L K ![x, y, w] = x := by
    intro x y w
    let e : Equiv.Perm A := Equiv.ofBijective (fun z => h ![z, y, w])
      ⟨hh_inj1 y w, Finite.injective_iff_surjective.mp (hh_inj1 y w)⟩
    have hpow : ∀ k z, (fun z => h ![z, y, w])^[k] z = (e ^ k) z := by
      intro k
      induction k with
      | zero => intro z; rfl
      | succ k ih =>
        intro z
        rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply]; rfl
    rw [hL_iter, hpow, hperm_pow e]; rfl
  have hRK : ∀ x w y, R K ![x, w, y] = y := by
    intro x w y
    let e : Equiv.Perm A := Equiv.ofBijective (fun z => h ![x, z, w])
      ⟨hh_inj2 x w, Finite.injective_iff_surjective.mp (hh_inj2 x w)⟩
    have hpow : ∀ k z, (fun z => h ![x, z, w])^[k] z = (e ^ k) z := by
      intro k
      induction k with
      | zero => intro z; rfl
      | succ k ih =>
        intro z
        rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply]; rfl
    rw [hR_iter, hpow, hperm_pow e]; rfl
  let m : (Fin 3 → A) → A := fun q =>
    h ![L (K - 1) ![q 0, q 1, q 1], R (K - 1) ![q 1, q 1, q 2], q 1]
  have hm_mem : m ∈ 𝒜.clone.ops 3 := by
    have h1 : (fun q : Fin 3 → A => L (K - 1) ![q 0, q 1, q 1]) ∈ 𝒜.clone.ops 3 := by
      convert 𝒜.clone.minor (by decide : 0 < 3) (by decide : 0 < 3) (hL_mem (K - 1)) ![0, 1, 1]
        using 1
      funext q; congr 1; ext j; fin_cases j <;> rfl
    have h2 : (fun q : Fin 3 → A => R (K - 1) ![q 1, q 1, q 2]) ∈ 𝒜.clone.ops 3 := by
      convert 𝒜.clone.minor (by decide : 0 < 3) (by decide : 0 < 3) (hR_mem (K - 1)) ![1, 1, 2]
        using 1
      funext q; congr 1; ext j; fin_cases j <;> rfl
    exact 𝒜.clone.comp (by decide) (by decide) hh_mem
      (fun i => by
        fin_cases i
        · exact h1
        · exact h2
        · exact 𝒜.clone.proj 1)
  refine ⟨m, hm_mem, fun x y => ⟨?_, ?_⟩⟩
  · change h ![L (K - 1) ![y, x, x], R (K - 1) ![x, x, x], x] = y
    have hRx : R (K - 1) ![x, x, x] = x := by
      have hfun : (![x, x, x] : Fin 3 → A) = fun _ => x := by ext i; fin_cases i <;> rfl
      rw [hfun]; exact (FinAlg.mem_clone_iff.mp (hR_mem (K - 1))).idempotent hid x
    rw [hRx]
    have hKsucc : K - 1 + 1 = K := by omega
    have hstep : h ![L (K - 1) ![y, x, x], x, x] = L (K - 1 + 1) ![y, x, x] := rfl
    rw [hstep, hKsucc, hLK]
  · change h ![L (K - 1) ![x, x, x], R (K - 1) ![x, x, y], x] = y
    have hLx : L (K - 1) ![x, x, x] = x := by
      have hfun : (![x, x, x] : Fin 3 → A) = fun _ => x := by ext i; fin_cases i <;> rfl
      rw [hfun]; exact (FinAlg.mem_clone_iff.mp (hL_mem (K - 1))).idempotent hid x
    rw [hLx]
    have hKsucc : K - 1 + 1 = K := by omega
    have hstep : h ![x, R (K - 1) ![x, x, y], x] = R (K - 1 + 1) ![x, x, y] := rfl
    rw [hstep, hKsucc, hRK]

/-- Every idempotent abelian algebra with a Mal'cev term operation is an affine module. -/
theorem isAffineModule_of_isAbelian_malcev {σ : AlgSignature.{u}} {A : Type v}
    [Nonempty A] {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hab : 𝒜.IsAbelian)
    {m : (Fin 3 → A) → A} (hm : m ∈ 𝒜.clone.ops 3) (hmal : IsMalcevOp m) :
    𝒜.IsAffineModule := by
  classical
  obtain ⟨e₀⟩ := ‹Nonempty A›
  have hadd_comm : ∀ x y : A, m ![x, e₀, y] = m ![y, e₀, x] := by
    intro x y
    have h1 : m ![x, x, y] = m ![y, x, x] := by rw [(hmal x y).2, (hmal x y).1]
    exact isAbelian_term_condition hab hm
      (u := ![x, x, y]) (v := ![y, x, x]) (x := ![x, e₀, y]) (y := ![y, e₀, x])
      (fun i => by fin_cases i <;> simp) h1
  have hneg_add : ∀ x : A, m ![x, e₀, m ![e₀, x, e₀]] = e₀ := by
    intro x
    let H : (Fin 3 → A) → A := fun q => m ![q 0, q 1, m ![q 2, q 0, q 1]]
    have hH_mem : H ∈ 𝒜.clone.ops 3 :=
      𝒜.clone.comp (by decide) (by decide) hm
        (fun i => by
          fin_cases i
          · exact 𝒜.clone.proj 0
          · exact 𝒜.clone.proj 1
          · change (fun q : Fin 3 → A => m ![q 2, q 0, q 1]) ∈ 𝒜.clone.ops 3
            convert 𝒜.clone.minor (by decide : 0 < 3) (by decide : 0 < 3) hm ![2, 0, 1] using 1
            funext q; congr 1; ext j; fin_cases j <;> rfl)
    have h1 : H ![x, x, e₀] = H ![e₀, x, e₀] := by
      change m ![x, x, m ![e₀, x, x]] = m ![e₀, x, m ![e₀, e₀, x]]
      rw [(hmal x e₀).1, (hmal x e₀).2, (hmal e₀ x).2, (hmal x e₀).1]
    have htc := isAbelian_term_condition hab hH_mem
      (u := ![x, x, e₀]) (v := ![e₀, x, e₀]) (x := ![x, e₀, e₀]) (y := ![e₀, e₀, e₀])
      (fun i => by fin_cases i <;> simp) h1
    change m ![x, e₀, m ![e₀, x, e₀]] = m ![e₀, e₀, m ![e₀, e₀, e₀]] at htc
    rwa [(hmal e₀ e₀).2, (hmal e₀ e₀).2] at htc
  have hadd_assoc : ∀ x y z : A, m ![m ![x, e₀, y], e₀, z] = m ![x, e₀, m ![y, e₀, z]] := by
    intro x y z
    let W : (Fin 5 → A) → A := fun q => m ![m ![q 0, q 1, q 2], q 3, q 4]
    have hW_mem : W ∈ 𝒜.clone.ops 5 :=
      𝒜.clone.comp (by decide) (by decide) hm
        (fun i => by
          fin_cases i
          · change (fun q : Fin 5 → A => m ![q 0, q 1, q 2]) ∈ 𝒜.clone.ops 5
            convert 𝒜.clone.minor (by decide : 0 < 3) (by decide : 0 < 5) hm ![0, 1, 2] using 1
            funext q; congr 1; ext j; fin_cases j <;> rfl
          · exact 𝒜.clone.proj 3
          · exact 𝒜.clone.proj 4)
    have h1 : W ![e₀, e₀, y, e₀, z] = W ![e₀, e₀, e₀, e₀, m ![y, e₀, z]] := by
      change m ![m ![e₀, e₀, y], e₀, z] = m ![m ![e₀, e₀, e₀], e₀, m ![y, e₀, z]]
      rw [(hmal e₀ y).2, (hmal e₀ e₀).2, (hmal e₀ (m ![y, e₀, z])).2]
    have htc := isAbelian_term_condition hab hW_mem
      (u := ![e₀, e₀, y, e₀, z]) (v := ![e₀, e₀, e₀, e₀, m ![y, e₀, z]])
      (x := ![x, e₀, y, e₀, z]) (y := ![x, e₀, e₀, e₀, m ![y, e₀, z]])
      (fun i => by fin_cases i <;> simp) h1
    change m ![m ![x, e₀, y], e₀, z] = m ![m ![x, e₀, e₀], e₀, m ![y, e₀, z]] at htc
    rwa [(hmal e₀ x).1] at htc
  let _ : Zero A := ⟨e₀⟩
  let _ : Add A := ⟨fun x y => m ![x, e₀, y]⟩
  let _ : Neg A := ⟨fun x => m ![e₀, x, e₀]⟩
  let grp : AddCommGroup A :=
    { add := fun x y => m ![x, e₀, y]
      zero := e₀
      neg := fun x => m ![e₀, x, e₀]
      add_assoc := hadd_assoc
      zero_add := fun x => (hmal e₀ x).2
      add_zero := fun x => (hmal e₀ x).1
      add_comm := hadd_comm
      neg_add_cancel := fun x => (hadd_comm (m ![e₀, x, e₀]) x).trans (hneg_add x)
      nsmul := nsmulRec
      zsmul := zsmulRec }
  let _ : AddCommGroup A := grp
  have hmal_eq : ∀ x y z : A, m ![x, y, z] = x - y + z := by
    intro x y z
    have hmy0 : m ![x, y, e₀] = x + (-y) := by
      have h1 : m ![y, y, e₀] = m ![y, e₀, -y] := by
        rw [(hmal y e₀).2]; exact (hneg_add y).symm
      exact isAbelian_term_condition hab hm
        (u := ![y, y, e₀]) (v := ![y, e₀, -y]) (x := ![x, y, e₀]) (y := ![x, e₀, -y])
        (fun i => by fin_cases i <;> simp) h1
    have h2 : m ![x, y, e₀] = m ![x + (-y), e₀, e₀] := by
      rw [hmy0, (hmal e₀ (x + (-y))).1]
    have htc := isAbelian_term_condition hab hm
      (u := ![x, y, e₀]) (v := ![x + (-y), e₀, e₀]) (x := ![x, y, z]) (y := ![x + (-y), e₀, z])
      (fun i => by fin_cases i <;> simp) h2
    rw [htc, sub_eq_add_neg]; rfl
  have hadd_f : ∀ {n : ℕ} {f : (Fin n → A) → A}, f ∈ 𝒜.clone.ops n →
      ∀ a b : Fin n → A, f (fun i => a i + b i) = f a + f b := by
    intro n f hf a b
    have hn : 0 < n := 𝒜.clone.arity_pos hf
    have hnn2 : 0 < n + n + 2 := by omega
    let Ψ : (Fin (n + n + 2) → A) → A := fun q =>
      m ![f (fun i => m ![q ⟨i.1, by omega⟩, q ⟨n + n + 1, by omega⟩, q ⟨n + i.1, by omega⟩]),
          f (fun i => q ⟨n + i.1, by omega⟩), q ⟨n + n, by omega⟩]
    have hΨ_mem : Ψ ∈ 𝒜.clone.ops (n + n + 2) := by
      have h1 : (fun q : Fin (n + n + 2) → A =>
          f (fun i => m ![q ⟨i.1, by omega⟩, q ⟨n + n + 1, by omega⟩, q ⟨n + i.1, by omega⟩])) ∈
          𝒜.clone.ops (n + n + 2) :=
        𝒜.clone.comp hn hnn2 hf (fun i => by
          have hi := i.2
          convert 𝒜.clone.minor (by decide : 0 < 3) hnn2 hm
            ![⟨i.1, by omega⟩, ⟨n + n + 1, by omega⟩, ⟨n + i.1, by omega⟩] using 1
          funext q; congr 1; ext j; fin_cases j <;> rfl)
      have h2 : (fun q : Fin (n + n + 2) → A => f (fun i => q ⟨n + i.1, by omega⟩)) ∈
          𝒜.clone.ops (n + n + 2) :=
        𝒜.clone.minor hn hnn2 hf (fun i => ⟨n + i.1, by have := i.2; omega⟩)
      exact 𝒜.clone.comp (by decide) hnn2 hm
        (fun i => by
          fin_cases i
          · exact h1
          · exact h2
          · exact 𝒜.clone.proj ⟨n + n, by omega⟩)
    let mkVec : (Fin n → A) → (Fin n → A) → Fin (n + n + 2) → A := fun w u k =>
      if h1 : k.1 < n then w ⟨k.1, h1⟩
      else if h2 : k.1 < n + n then u ⟨k.1 - n, by omega⟩
      else if k.1 = n + n then f b
      else e₀
    have hmk_left : ∀ w u (i : Fin n), mkVec w u ⟨i.1, by omega⟩ = w i := by
      intro w u i; simp [mkVec, i.2]
    have hmk_right : ∀ w u (i : Fin n), mkVec w u ⟨n + i.1, by omega⟩ = u i := by
      intro w u i
      have h1 : ¬ n + i.1 < n := by omega
      have h2 : n + i.1 < n + n := by have := i.2; omega
      simp only [mkVec, h1, h2, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
    have hmk_fb : ∀ w u, mkVec w u ⟨n + n, by omega⟩ = f b := by
      intro w u
      have h1 : ¬ n + n < n := by omega
      simp [mkVec, h1]
    have hmk_e0 : ∀ w u, mkVec w u ⟨n + n + 1, by omega⟩ = e₀ := by
      intro w u
      have h1 : ¬ n + n + 1 < n := by omega
      have h2 : ¬ n + n + 1 < n + n := by omega
      simp [mkVec, h1, h2]
    have hΨ_eval : ∀ w u, Ψ (mkVec w u) = m ![f (fun i => w i + u i), f u, f b] := by
      intro w u
      dsimp only [Ψ]
      simp_rw [hmk_left, hmk_right, hmk_fb, hmk_e0]
      rfl
    have hfe0 : f (fun _ => e₀) = e₀ := (FinAlg.mem_clone_iff.mp hf).idempotent hid e₀
    have h1 : Ψ (mkVec (fun _ => e₀) b) = Ψ (mkVec (fun _ => e₀) (fun _ => e₀)) := by
      rw [hΨ_eval (fun _ => e₀) b, hΨ_eval (fun _ => e₀) (fun _ => e₀)]
      have hb0 : (fun i : Fin n => e₀ + b i) = b := funext fun i => zero_add (b i)
      have h00 : (fun _ : Fin n => e₀ + e₀) = fun _ => e₀ := funext fun _ => zero_add e₀
      rw [hb0, h00, hfe0, (hmal (f b) (f b)).2, (hmal e₀ (f b)).2]
    have htc := isAbelian_term_condition hab hΨ_mem
      (u := mkVec (fun _ => e₀) b) (v := mkVec (fun _ => e₀) (fun _ => e₀))
      (x := mkVec a b) (y := mkVec a (fun _ => e₀))
      (fun k => by
        by_cases h1 : k.1 < n
        · right; simp [mkVec, h1]
        · by_cases h2 : k.1 < n + n
          · left; simp [mkVec, h1, h2]
          · right; simp [mkVec, h1, h2]) h1
    rw [hΨ_eval a b, hΨ_eval a (fun _ => e₀)] at htc
    have ha0 : (fun i : Fin n => a i + e₀) = a := funext fun i => add_zero (a i)
    rw [ha0, hfe0, (hmal (f b) (f (fun i => a i + b i))).1] at htc
    exact htc
  have hsum_f : ∀ {n : ℕ} {f : (Fin n → A) → A}, f ∈ 𝒜.clone.ops n →
      ∀ a : Fin n → A, f a = ∑ i : Fin n, f (Function.update (fun _ => (0 : A)) i (a i)) := by
    intro n f hf a
    have hfe0 : f (fun _ => (0 : A)) = 0 := (FinAlg.mem_clone_iff.mp hf).idempotent hid 0
    have hsub : ∀ s : Finset (Fin n),
        f (fun j => if j ∈ s then a j else 0) =
          ∑ i ∈ s, f (Function.update (fun _ => (0 : A)) i (a i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hfe0]
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, ← ih]
        have hdecomp : (fun j : Fin n => if j ∈ insert k s then a j else 0) =
            fun j => Function.update (fun _ => (0 : A)) k (a k) j +
              (if j ∈ s then a j else 0) := by
          funext j
          by_cases hjk : j = k
          · subst hjk; simp [hk]
          · simp [hjk]
        rw [hdecomp, hadd_f hf]
    have hall := hsub Finset.univ
    simpa using hall
  let Rsub : Subring (AddMonoid.End A) :=
    { carrier := {h | (fun p : Fin 2 → A => h (p 0) + ((1 : AddMonoid.End A) - h) (p 1)) ∈
        𝒜.clone.ops 2}
      mul_mem' := fun {h₁ h₂} hh₁ hh₂ => by
        change (fun p : Fin 2 → A =>
          (h₁ * h₂) (p 0) + ((1 : AddMonoid.End A) - h₁ * h₂) (p 1)) ∈ 𝒜.clone.ops 2
        have hcomp := 𝒜.clone.comp (by decide : 0 < 2) (by decide : 0 < 2) hh₁
          (g := ![fun p : Fin 2 → A => h₂ (p 0) + ((1 : AddMonoid.End A) - h₂) (p 1),
            fun p : Fin 2 → A => p 1])
          (fun i => by
            fin_cases i
            · exact hh₂
            · exact 𝒜.clone.proj 1)
        convert hcomp using 1
        funext p
        change h₁ (h₂ (p 0)) + (p 1 - h₁ (h₂ (p 1))) =
          h₁ (h₂ (p 0) + (p 1 - h₂ (p 1))) + (p 1 - h₁ (p 1))
        rw [map_add, map_sub]
        abel
      one_mem' := by
        change (fun p : Fin 2 → A =>
          (1 : AddMonoid.End A) (p 0) + ((1 : AddMonoid.End A) - 1) (p 1)) ∈ 𝒜.clone.ops 2
        convert 𝒜.clone.proj (n := 2) 0 using 1
        funext p; simp
      add_mem' := fun {h₁ h₂} hh₁ hh₂ => by
        change (fun p : Fin 2 → A =>
          (h₁ + h₂) (p 0) + ((1 : AddMonoid.End A) - (h₁ + h₂)) (p 1)) ∈ 𝒜.clone.ops 2
        have hcomp := 𝒜.clone.comp (by decide : 0 < 3) (by decide : 0 < 2) hm
          (g := ![fun p : Fin 2 → A => h₁ (p 0) + ((1 : AddMonoid.End A) - h₁) (p 1),
            fun p : Fin 2 → A => p 1,
            fun p : Fin 2 → A => h₂ (p 0) + ((1 : AddMonoid.End A) - h₂) (p 1)])
          (fun i => by
            fin_cases i
            · exact hh₁
            · exact 𝒜.clone.proj 1
            · exact hh₂)
        convert hcomp using 1
        funext p
        have heq : (fun i : Fin 3 =>
            ![fun p : Fin 2 → A => h₁ (p 0) + ((1 : AddMonoid.End A) - h₁) (p 1),
              fun p : Fin 2 → A => p 1,
              fun p : Fin 2 → A => h₂ (p 0) + ((1 : AddMonoid.End A) - h₂) (p 1)] i p) =
            ![h₁ (p 0) + (p 1 - h₁ (p 1)), p 1, h₂ (p 0) + (p 1 - h₂ (p 1))] := by
          ext i; fin_cases i <;> rfl
        rw [heq, hmal_eq]
        change (h₁ (p 0) + h₂ (p 0)) + (p 1 - (h₁ (p 1) + h₂ (p 1))) = _
        abel
      zero_mem' := by
        change (fun p : Fin 2 → A =>
          (0 : AddMonoid.End A) (p 0) + ((1 : AddMonoid.End A) - 0) (p 1)) ∈ 𝒜.clone.ops 2
        convert 𝒜.clone.proj (n := 2) 1 using 1
        funext p; simp
      neg_mem' := fun {h} hh => by
        change (fun p : Fin 2 → A =>
          (-h) (p 0) + ((1 : AddMonoid.End A) - (-h)) (p 1)) ∈ 𝒜.clone.ops 2
        have hcomp := 𝒜.clone.comp (by decide : 0 < 3) (by decide : 0 < 2) hm
          (g := ![fun p : Fin 2 → A => p 1,
            fun p : Fin 2 → A => h (p 0) + ((1 : AddMonoid.End A) - h) (p 1),
            fun p : Fin 2 → A => p 1])
          (fun i => by
            fin_cases i
            · exact 𝒜.clone.proj 1
            · exact hh
            · exact 𝒜.clone.proj 1)
        convert hcomp using 1
        funext p
        have heq : (fun i : Fin 3 =>
            ![fun p : Fin 2 → A => p 1,
              fun p : Fin 2 → A => h (p 0) + ((1 : AddMonoid.End A) - h) (p 1),
              fun p : Fin 2 → A => p 1] i p) =
            ![p 1, h (p 0) + (p 1 - h (p 1)), p 1] := by
          ext i; fin_cases i <;> rfl
        rw [heq, hmal_eq]
        change -h (p 0) + (p 1 - (-h (p 1))) = _
        abel }
  let modR : Module Rsub A :=
    { smul := fun r a => r.1 a
      one_smul := fun a => rfl
      mul_smul := fun r s a => rfl
      smul_zero := fun r => r.1.map_zero
      smul_add := fun r a b => r.1.map_add a b
      add_smul := fun r s a => rfl
      zero_smul := fun a => rfl }
  have hsum_end_apply : ∀ {m' : ℕ} (s : Finset (Fin m')) (g : Fin m' → AddMonoid.End A) (x : A),
      (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
    intro m' s g x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change g a x + (∑ i ∈ s, g i) x = _
      rw [ih]
  refine ⟨grp, Rsub, inferInstance, modR, ?_⟩
  apply Clone.ext
  funext n
  by_cases hn0 : n = 0
  · subst hn0; ext f
    simp [𝒜.clone.nullary, FinAlg.not_mem_affineModuleClone_zero]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    ext f
    rw [FinAlg.mem_affineModuleClone_iff _ _ hn0]
    constructor
    · intro hf
      let rEnd : Fin n → AddMonoid.End A := fun i =>
        { toFun := fun x => f (Function.update (fun _ => (0 : A)) i x)
          map_zero' := by
            have h0 : Function.update (fun _ : Fin n => (0 : A)) i 0 = fun _ => 0 := by
              funext j; by_cases h : j = i <;> simp [h]
            rw [h0]
            exact (FinAlg.mem_clone_iff.mp hf).idempotent hid 0
          map_add' := fun x y => by
            have hxy : Function.update (fun _ : Fin n => (0 : A)) i (x + y) =
                fun j => Function.update (fun _ => 0) i x j +
                  Function.update (fun _ => 0) i y j := by
              funext j
              by_cases h : j = i
              · subst h; simp
              · simp [Function.update_of_ne h]
            rw [hxy, hadd_f hf] }
      have hsum_end : (∑ i : Fin n, rEnd i) = 1 := by
        ext x
        rw [hsum_end_apply, AddMonoid.End.one_apply]
        change (∑ i : Fin n, f (Function.update (fun _ => 0) i x)) = x
        rw [← hsum_f hf (fun _ => x)]
        exact (FinAlg.mem_clone_iff.mp hf).idempotent hid x
      have hr_mem : ∀ i : Fin n, rEnd i ∈ Rsub := by
        intro i
        change (fun p : Fin 2 → A => rEnd i (p 0) + ((1 : AddMonoid.End A) - rEnd i) (p 1)) ∈
          𝒜.clone.ops 2
        have hmin : (fun p : Fin 2 → A => f (fun j : Fin n => if j = i then p 0 else p 1)) ∈
            𝒜.clone.ops 2 := by
          convert 𝒜.clone.minor hn (by decide : 0 < 2) hf
            (fun j => if j = i then (0 : Fin 2) else 1) using 1
          funext p; congr 1; funext j; dsimp; split_ifs <;> rfl
        convert hmin using 1
        funext p
        rw [hsum_f hf]
        have hterm : ∀ j : Fin n,
            f (Function.update (fun _ => (0 : A)) j (if j = i then p 0 else p 1)) =
              if j = i then rEnd i (p 0) else rEnd j (p 1) := by
          intro j
          by_cases h : j = i
          · subst h; simp only [↓reduceIte]; rfl
          · simp only [h, ↓reduceIte]; rfl
        simp_rw [hterm]
        have hsplit : (∑ j : Fin n, if j = i then rEnd i (p 0) else rEnd j (p 1)) =
            rEnd i (p 0) + ∑ j ∈ Finset.univ.erase i, rEnd j (p 1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          congr 1
          · simp
          · exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
        rw [hsplit]
        have hsum_erase : (∑ j ∈ Finset.univ.erase i, rEnd j (p 1)) =
            ((1 : AddMonoid.End A) - rEnd i) (p 1) := by
          have h1 : rEnd i (p 1) + ∑ j ∈ Finset.univ.erase i, rEnd j (p 1) =
              ∑ j : Fin n, rEnd j (p 1) :=
            Finset.add_sum_erase Finset.univ (fun j => rEnd j (p 1)) (Finset.mem_univ i)
          have h2 : ∑ j : Fin n, rEnd j (p 1) = p 1 := by
            have := congrFun (congrArg DFunLike.coe hsum_end) (p 1)
            rwa [hsum_end_apply, AddMonoid.End.one_apply] at this
          change _ = p 1 - rEnd i (p 1)
          exact eq_sub_of_add_eq' (h1.trans h2)
        rw [hsum_erase]
      exact ⟨fun i => ⟨rEnd i, hr_mem i⟩, Subtype.ext (by simpa using hsum_end),
        fun x => hsum_f hf x⟩
    · rintro ⟨r, hr, hfeq⟩
      have hcomb : ∀ (k : ℕ) (s : Fin k → Rsub),
          (fun q : Fin (k + 1) → A =>
            q 0 + ∑ i : Fin k, (s i).1 (q i.succ - q 0)) ∈ 𝒜.clone.ops (k + 1) := by
        intro k
        induction k with
        | zero =>
          intro s
          convert 𝒜.clone.proj (n := 1) 0 using 1
          funext q; simp
        | succ k ih =>
          intro s
          let s' : Fin k → Rsub := fun i => s (Fin.castSucc i)
          have hprev := 𝒜.clone.minor (Nat.succ_pos k) (Nat.succ_pos (k + 1)) (ih s') Fin.castSucc
          have hlast_bin : (fun q : Fin (k + 2) → A =>
              (s (Fin.last k)).1 (q (Fin.last (k + 1))) +
                ((1 : AddMonoid.End A) - (s (Fin.last k)).1) (q 0)) ∈ 𝒜.clone.ops (k + 2) := by
            convert 𝒜.clone.minor (by decide : 0 < 2) (Nat.succ_pos (k + 1)) (s (Fin.last k)).2
              ![Fin.last (k + 1), 0] using 1
            funext q; simp
          have hstep := 𝒜.clone.comp (by decide : 0 < 3) (Nat.succ_pos (k + 1)) hm
            (g := ![fun q : Fin (k + 2) → A =>
                q 0 + ∑ i : Fin k, (s' i).1 (q (Fin.castSucc i.succ) - q 0),
              fun q : Fin (k + 2) → A => q 0,
              fun q : Fin (k + 2) → A =>
                (s (Fin.last k)).1 (q (Fin.last (k + 1))) +
                  ((1 : AddMonoid.End A) - (s (Fin.last k)).1) (q 0)])
            (fun i => by fin_cases i; exacts [hprev, 𝒜.clone.proj 0, hlast_bin])
          convert hstep using 1
          funext q
          have heq : (fun i : Fin 3 =>
              ![fun q : Fin (k + 2) → A =>
                  q 0 + ∑ i : Fin k, (s' i).1 (q (Fin.castSucc i.succ) - q 0),
                fun q : Fin (k + 2) → A => q 0,
                fun q : Fin (k + 2) → A =>
                  (s (Fin.last k)).1 (q (Fin.last (k + 1))) +
                    ((1 : AddMonoid.End A) - (s (Fin.last k)).1) (q 0)] i q) =
              ![q 0 + ∑ i : Fin k, (s' i).1 (q (Fin.castSucc i.succ) - q 0), q 0,
                (s (Fin.last k)).1 (q (Fin.last (k + 1))) +
                  (q 0 - (s (Fin.last k)).1 (q 0))] := by ext i; fin_cases i <;> rfl
          rw [heq, hmal_eq, Fin.sum_univ_castSucc]
          have hlast_eq : (s (Fin.last k)).1 (q (Fin.last (k + 1))) +
              (q 0 - (s (Fin.last k)).1 (q 0)) =
              q 0 + (s (Fin.last k)).1 (q (Fin.last (k + 1)) - q 0) := by rw [map_sub]; abel
          rw [hlast_eq]
          have h1 : (Fin.last k).succ = Fin.last (k + 1) := rfl
          have h2 : ∀ i : Fin k, (Fin.castSucc i).succ = Fin.castSucc i.succ := fun _ => rfl
          simp_rw [h1, h2, s']; abel
      have hmin : (fun x : Fin n → A =>
          x ⟨0, hn⟩ + ∑ i : Fin n, (r i).1 (x i - x ⟨0, hn⟩)) ∈ 𝒜.clone.ops n := by
        convert 𝒜.clone.minor (Nat.succ_pos n) hn (hcomb n r) (Fin.cases ⟨0, hn⟩ id) using 1
        funext x; simp
      convert hmin using 1
      funext x
      rw [hfeq]
      have hsum_r : (∑ i : Fin n, (r i).1 (x ⟨0, hn⟩)) = x ⟨0, hn⟩ := by
        have h1 : (∑ i : Fin n, (r i).1) = 1 := by
          have hcoe : ∀ s : Finset (Fin n), ((∑ i ∈ s, r i : Rsub) : AddMonoid.End A) =
              ∑ i ∈ s, (r i).1 := fun s => Finset.induction_on s rfl fun a s ha ih => by
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
          rw [← hcoe Finset.univ, hr]; rfl
        have h2 := congrFun (congrArg DFunLike.coe h1) (x ⟨0, hn⟩)
        rwa [hsum_end_apply Finset.univ (fun i => (r i).1) (x ⟨0, hn⟩),
          AddMonoid.End.one_apply] at h2
      have hsub_sum : (∑ i : Fin n, (r i).1 (x i - x ⟨0, hn⟩)) =
          (∑ i : Fin n, (r i).1 (x i)) - ∑ i : Fin n, (r i).1 (x ⟨0, hn⟩) := by
        simp_rw [map_sub, Finset.sum_sub_distrib]
      rw [hsub_sum, hsum_r]
      change (∑ i : Fin n, (r i).1 (x i)) = _
      abel

end

end Papers.arxiv_2104_11808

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
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Section 4 (Part 5): The Absorption Theorem and 3-Absorption of Taylor Centers

Formalizes the four-step Absorption Theorem (Propositions B.1, B.2, B.4, Corollaries B.5, B.6,
Theorem 4.1) and the 3-absorption upgrade for Taylor centers (Lemma B.7, Proposition B.8,
Corollary B.9, Proposition 4.3, and Corollary 4.5) of *Unifying the Three Algebraic Approaches to
the CSP via Minimal Taylor Algebras*.

## Main results

* `Papers.arxiv_2104_11808.prop_transitive_or_projective` (Proposition B.1): every finite
  nonempty idempotent algebra has a transitive term operation or a nontrivial projective
  subuniverse.
* `Papers.arxiv_2104_11808.prop_projective_implies_binabs` (Proposition B.2): every projective
  subuniverse of a finite idempotent Taylor algebra is 2-absorbing.
* `Papers.arxiv_2104_11808.prop_trans_and_center_implies_absorption` (Proposition B.4): a
  transitive term operation on the right side of a subdirect relation forces the left center to
  absorb.
* `Papers.arxiv_2104_11808.cor_AT` (Corollary B.5), `cor_ATvariation` (Corollary B.6), and
  `thm_AT` (Theorem 4.1): the Absorption Theorem.
* `Papers.arxiv_2104_11808.lem_alt_def_center` (Lemma B.7) and `prop_getting3abs`
  (Proposition B.8): 3-absorption upgrade criteria.
* `Papers.arxiv_2104_11808.cor_B9`, `prop_center_absorbs` (Proposition 4.3), and
  `cor_newAT` (Corollary 4.5): Taylor centers 3-absorb and linked proper relations yield
  nontrivial 3-absorbing subuniverses.

## References

* L. Barto, Z. Brady, A. Bulatov, M. Kozik, D. Zhuk, *Unifying the Three Algebraic Approaches to
  the CSP via Minimal Taylor Algebras*, TheoretiCS 3 (2024), 11361 (arXiv:2104.11808).
-/

public section

namespace Papers.arxiv_2104_11808

open Cslib.Logic

universe u v w

/-! ### Simultaneous Term Operations, `Sg` Characterization, and Arity Monotonicity -/

/-- Pair of term operations `(f, g)` of two algebras `𝒜, ℬ` of the same signature `σ` induced by
the same syntactic term. -/
inductive SimTermOp {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    (𝒜 : FinAlg σ A) (ℬ : FinAlg σ B) :
    ∀ n : ℕ, ((Fin n → A) → A) → ((Fin n → B) → B) → Prop
  | proj {n : ℕ} (i : Fin n) : SimTermOp 𝒜 ℬ n (fun x => x i) (fun y => y i)
  | comp (s : σ.Sym) {n : ℕ} (hn : 0 < n)
      {fs : Fin (σ.arity s) → (Fin n → A) → A}
      {gs : Fin (σ.arity s) → (Fin n → B) → B}
      (h : ∀ i, SimTermOp 𝒜 ℬ n (fs i) (gs i)) :
      SimTermOp 𝒜 ℬ n
        (fun x => 𝒜.interp s (fun i => fs i x))
        (fun y => ℬ.interp s (fun i => gs i y))

theorem SimTermOp.left {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} {n : ℕ} {f : (Fin n → A) → A} {g : (Fin n → B) → B}
    (h : SimTermOp 𝒜 ℬ n f g) : 𝒜.TermOp n f := by
  induction h with
  | proj i => exact FinAlg.TermOp.proj i
  | comp s hn _ ih => exact FinAlg.TermOp.comp s hn ih

theorem SimTermOp.right {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} {n : ℕ} {f : (Fin n → A) → A} {g : (Fin n → B) → B}
    (h : SimTermOp 𝒜 ℬ n f g) : ℬ.TermOp n g := by
  induction h with
  | proj i => exact FinAlg.TermOp.proj i
  | comp s hn _ ih => exact FinAlg.TermOp.comp s hn ih

theorem SimTermOp.termOp_prod {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} {ℬ : FinAlg σ B} {n : ℕ} {f : (Fin n → A) → A} {g : (Fin n → B) → B}
    (h : SimTermOp 𝒜 ℬ n f g) :
    (𝒜.prod ℬ).TermOp n (fun p => (f (fun i => (p i).1), g (fun i => (p i).2))) := by
  induction h with
  | proj i => exact FinAlg.TermOp.proj i
  | comp s hn _ ih => exact FinAlg.TermOp.comp s hn ih

/-- Any term operation of `ℬ` pairs with a term operation of `𝒜` of the same signature. -/
theorem exists_simTermOp_right {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    (𝒜 : FinAlg σ A) {ℬ : FinAlg σ B} {n : ℕ} {g : (Fin n → B) → B}
    (hg : ℬ.TermOp n g) : ∃ f : (Fin n → A) → A, SimTermOp 𝒜 ℬ n f g := by
  induction hg with
  | proj i => exact ⟨fun x => x i, SimTermOp.proj i⟩
  | comp s hn _ ih =>
    choose fs hfs using ih
    exact ⟨fun x => 𝒜.interp s (fun i => fs i x), SimTermOp.comp s hn hfs⟩

/-- Any term operation of `𝒜` pairs with a term operation of `ℬ` of the same signature. -/
theorem exists_simTermOp_left {σ : AlgSignature.{u}} {A : Type v} {B : Type w}
    {𝒜 : FinAlg σ A} (ℬ : FinAlg σ B) {n : ℕ} {f : (Fin n → A) → A}
    (hf : 𝒜.TermOp n f) : ∃ g : (Fin n → B) → B, SimTermOp 𝒜 ℬ n f g := by
  induction hf with
  | proj i => exact ⟨fun y => y i, SimTermOp.proj i⟩
  | comp s hn _ ih =>
    choose gs hgs using ih
    exact ⟨fun y => ℬ.interp s (fun i => gs i y), SimTermOp.comp s hn hgs⟩

/-- Element characterization of `𝒜.Sg X` for any subset `X ⊆ A`. -/
theorem FinAlg.mem_sg_iff {σ : AlgSignature.{u}} {A : Type v} (𝒜 : FinAlg σ A) (X : Set A) (x : A) :
    x ∈ 𝒜.Sg X ↔ ∃ (k : ℕ) (_ : 0 < k) (g : Fin k → A) (f : (Fin k → A) → A),
      f ∈ 𝒜.clone.ops k ∧ (∀ i, g i ∈ X) ∧ f g = x := by
  constructor
  · intro hx
    let S : Set A := {y | ∃ (k : ℕ) (_ : 0 < k) (g : Fin k → A) (f : (Fin k → A) → A),
      f ∈ 𝒜.clone.ops k ∧ (∀ i, g i ∈ X) ∧ f g = y}
    have hXS : X ⊆ S := fun y hy =>
      ⟨1, Nat.one_pos, fun _ => y, fun u => u 0, 𝒜.clone.proj 0, fun _ => hy, rfl⟩
    have hSsub : 𝒜.IsSubuniverse S := by
      intro s xs hxs
      have hxs' : ∀ i : Fin (σ.arity s), ∃ (k : ℕ) (_ : 0 < k) (g : Fin k → A)
          (f : (Fin k → A) → A), f ∈ 𝒜.clone.ops k ∧ (∀ j, g j ∈ X) ∧ f g = xs i := hxs
      choose ks hks gs fs hfs hgs hfeq using hxs'
      let m := σ.arity s
      have hm : 0 < m := σ.arity_pos s
      let M := Finset.univ.sup ks
      have hkle : ∀ i : Fin m, ks i ≤ M := fun i => Finset.le_sup (Finset.mem_univ i)
      have hMpos : 0 < M := lt_of_lt_of_le (hks ⟨0, hm⟩) (hkle ⟨0, hm⟩)
      let e := finProdFinEquiv (m := m) (n := M)
      let G : Fin (m * M) → A := fun idx =>
        let p := e.symm idx
        if h : p.2.1 < ks p.1 then gs p.1 ⟨p.2.1, h⟩ else gs p.1 ⟨0, hks p.1⟩
      have hG : ∀ idx, G idx ∈ X := by
        intro idx; dsimp only [G]; split_ifs <;> exact hgs _ _
      let fs' : Fin m → (Fin (m * M) → A) → A := fun i u =>
        fs i (fun j : Fin (ks i) => u (e (i, ⟨j.1, lt_of_lt_of_le j.2 (hkle i)⟩)))
      have hfs' : ∀ i : Fin m, fs' i ∈ 𝒜.clone.ops (m * M) := fun i =>
        𝒜.clone.minor (hks i) (Nat.mul_pos hm hMpos) (hfs i)
          (fun j => e (i, ⟨j.1, lt_of_lt_of_le j.2 (hkle i)⟩))
      refine ⟨m * M, Nat.mul_pos hm hMpos, G, fun u => 𝒜.interp s (fun i => fs' i u),
        𝒜.clone.comp hm (Nat.mul_pos hm hMpos) (𝒜.interp_mem_clone s) hfs', hG, ?_⟩
      dsimp only [fs']
      congr 1; funext i
      rw [← hfeq i]
      congr 1; funext j
      dsimp only [G]
      rw [e.symm_apply_apply]
      simp [j.2]
    exact 𝒜.sg_min hSsub hXS hx
  · rintro ⟨k, _, g, f, hf, hg, rfl⟩
    exact (𝒜.sg_isSubuniverse X).termOp (FinAlg.mem_clone_iff.mp hf)
      (fun i => 𝒜.subset_sg X (hg i))

/-- Monotonicity of absorption in arity: if `0 < m ≤ n` and `B ◁_m 𝒜`, then `B ◁_n 𝒜`. -/
theorem absorbs_mono_arity {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B : Set A} {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (h : 𝒜.Absorbs m B) :
    𝒜.Absorbs n B := by
  obtain ⟨hBsub, t, ht_mem, ht_abs⟩ := h
  let t' : (Fin n → A) → A := fun a => t (a ∘ Fin.castLE hmn)
  refine ⟨hBsub, t', 𝒜.clone.minor hm (lt_of_lt_of_le hm hmn) ht_mem (Fin.castLE hmn),
    fun a ha => ht_abs (a ∘ Fin.castLE hmn) fun i j hij =>
      ha (Fin.castLE hmn i) (Fin.castLE hmn j) (fun heq => hij (Fin.castLE_injective hmn heq))⟩

/-! ### Proposition B.1: Transitive Term Operation or Nontrivial Projective Subuniverse -/

/-- Proposition B.1 (Barto 2015, Lemma 2.7): every finite idempotent algebra has either a
transitive term operation or a nontrivial projective subuniverse. -/
theorem prop_transitive_or_projective {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) :
    (∃ (n : ℕ) (_ : 0 < n) (t : (Fin n → A) → A), t ∈ 𝒜.clone.ops n ∧ IsTransitiveOp t) ∨
    (∃ B : Set A, IsNontrivial B ∧ 𝒜.IsProjective B) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  by_cases hsubA : Subsingleton A
  · refine Or.inl ⟨1, Nat.one_pos, fun x => x 0, 𝒜.clone.proj 0, fun b c i =>
      ⟨fun _ => b, rfl, Subsingleton.elim _ _⟩⟩
  · by_cases hproj : ∃ B : Set A, IsNontrivial B ∧ 𝒜.IsProjective B
    · exact Or.inr hproj
    · left
      push Not at hproj
      let imSet : ∀ {n : ℕ}, ((Fin n → A) → A) → Fin n → A → Finset A :=
        fun f i b => Finset.univ.filter fun c => ∃ a, a i = b ∧ f a = c
      let coverSet : ∀ {n : ℕ}, ((Fin n → A) → A) → Finset (Finset A) :=
        fun f => Finset.univ.filter fun C => C ≠ Finset.univ ∧ ∃ i b, imSet f i b ⊆ C
      have hind : ∀ (M : ℕ) (n : ℕ), 0 < n → ∀ f ∈ 𝒜.clone.ops n, (coverSet f).card ≤ M →
          ∃ (m : ℕ) (_ : 0 < m) (t : (Fin m → A) → A), t ∈ 𝒜.clone.ops m ∧ IsTransitiveOp t := by
        intro M
        induction M with
        | zero =>
          intro n hn f hf hcard
          have hempty : coverSet f = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
          refine ⟨n, hn, f, hf, fun b c i => ?_⟩
          have hall : imSet f i b = Finset.univ := by
            by_contra hne
            have hmem : imSet f i b ∈ coverSet f :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, i, b, Finset.Subset.refl _⟩
            rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
          have hc : c ∈ imSet f i b := by rw [hall]; exact Finset.mem_univ c
          exact (Finset.mem_filter.mp hc).2
        | succ M ih =>
          intro n hn f hf hcard
          by_cases hempty : coverSet f = ∅
          · exact ih n hn f hf (by rw [hempty]; simp)
          · have hne : (coverSet f).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
            obtain ⟨B₀, hB₀mem, hB₀min⟩ := Finset.exists_min_image (coverSet f) Finset.card hne
            obtain ⟨hB₀ne_univ, i₀, b₀, hi₀sub⟩ := (Finset.mem_filter.mp hB₀mem).2
            let B : Set A := (B₀ : Set A)
            have hBne : B.Nonempty := by
              have hb₀ : b₀ ∈ imSet f i₀ b₀ := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, fun _ => b₀, rfl,
                  (FinAlg.mem_clone_iff.mp hf).idempotent hid b₀⟩
              exact ⟨b₀, hi₀sub hb₀⟩
            have hBprop : IsProper B := by
              intro hall; apply hB₀ne_univ; ext x; simp only [Finset.mem_univ, iff_true]
              change x ∈ B; rw [hall]; trivial
            have hnotp : ¬ 𝒜.IsProjective B := hproj B ⟨hBne, hBprop⟩
            have hnotp' : ∃ (k : ℕ) (g : (Fin k → A) → A), g ∈ 𝒜.clone.ops k ∧
                ∀ i : Fin k, ∃ a : Fin k → A, a i ∈ B ∧ g a ∉ B := by
              by_contra hall; push Not at hall; exact hnotp hall
            obtain ⟨k, g, hg, hg_break⟩ := hnotp'
            have hk : 0 < k := 𝒜.clone.arity_pos hg
            let f' := starComp g f
            have hf' : f' ∈ 𝒜.clone.ops (k * n) := starComp_mem_clone hg hf
            let divFin : Fin (k * n) → Fin n := fun u =>
              ⟨u.1 / k, Nat.div_lt_of_lt_mul u.isLt⟩
            have hidx_lt : ∀ (j : Fin n) (r : Fin k), j.1 * k + r.1 < k * n := fun j r =>
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 _) (by
                rw [← Nat.succ_mul, Nat.mul_comm]; exact Nat.mul_le_mul_left k j.2)
            have him_mono : ∀ (idx : Fin (k * n)) (b : A),
                imSet f (divFin idx) b ⊆ imSet f' idx b := by
              intro idx b c hc
              obtain ⟨a, hai, hfa⟩ := (Finset.mem_filter.mp hc).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun u : Fin (k * n) => a (divFin u), hai, ?_⟩
              have hinner : ∀ r : Fin k,
                  f (fun j : Fin n => a (divFin ⟨j.1 * k + r.1, hidx_lt j r⟩)) = c := by
                intro r
                rw [← hfa]; congr 1; funext j; congr 1; apply Fin.ext
                dsimp only [divFin]
                rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt r.2, Nat.add_zero]
              change g (fun r : Fin k => f (fun j : Fin n => a (divFin ⟨j.1 * k + r.1, _⟩))) = c
              simp_rw [hinner]
              exact (FinAlg.mem_clone_iff.mp hg).idempotent hid c
            have hcov_sub : coverSet f' ⊆ coverSet f := by
              intro C hC
              obtain ⟨hCne, idx, b, hsub⟩ := (Finset.mem_filter.mp hC).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCne, divFin idx,
                b, (him_mono idx b).trans hsub⟩
            have hB₀not : B₀ ∉ coverSet f' := by
              intro hmem
              obtain ⟨_, idx, b, hsub⟩ := (Finset.mem_filter.mp hmem).2
              let j₀ : Fin n := divFin idx
              let r₀ : Fin k := ⟨idx.1 % k, Nat.mod_lt idx.1 hk⟩
              have hmono := him_mono idx b
              have hsub0 : imSet f j₀ b ⊆ B₀ := hmono.trans hsub
              have him_eq : imSet f j₀ b = B₀ := by
                have hmem_im : imSet f j₀ b ∈ coverSet f :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun hu => hB₀ne_univ (Finset.eq_univ_iff_forall.mpr fun x =>
                      hsub0 (by rw [hu]; exact Finset.mem_univ x)),
                    j₀, b, Finset.Subset.refl _⟩
                exact Finset.eq_of_subset_of_card_le hsub0 (hB₀min _ hmem_im)
              obtain ⟨d, hdr, hgd⟩ := hg_break r₀
              have hdr_im : d r₀ ∈ imSet f j₀ b := him_eq ▸ hdr
              obtain ⟨a₀, ha₀j, hfa₀⟩ := (Finset.mem_filter.mp hdr_im).2
              let x : Fin (k * n) → A := fun u =>
                if u.1 % k = r₀.1 then a₀ (divFin u)
                else d ⟨u.1 % k, Nat.mod_lt u.1 hk⟩
              have hx_idx : x idx = b := by
                simp only [x, r₀, ↓reduceIte]; exact ha₀j
              have hf'x : f' x = g d := by
                change g (fun r : Fin k => f (fun j : Fin n => x ⟨j.1 * k + r.1, _⟩)) = g d
                congr 1; funext r
                have hmod : (∀ j : Fin n, (j.1 * k + r.1) % k = r.1) := fun j => by
                  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
                have hdiv : (∀ j : Fin n, (j.1 * k + r.1) / k = j.1) := fun j => by
                  rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt r.2, Nat.add_zero]
                by_cases hr : r = r₀
                · have heq : (fun j : Fin n => x ⟨j.1 * k + r.1, hidx_lt j r⟩) = a₀ := by
                    funext j
                    have hcond : (j.1 * k + r.1) % k = r₀.1 :=
                      (hmod j).trans (congrArg Fin.val hr)
                    dsimp only [x]
                    simp only [hcond, ↓reduceIte]
                    congr 1
                    dsimp only [divFin]
                    exact Fin.ext (hdiv j)
                  change f (fun j : Fin n => x ⟨j.1 * k + r.1, hidx_lt j r⟩) = d r
                  rw [heq, hfa₀, hr]
                · have hne_val : r.1 ≠ r₀.1 := fun h => hr (Fin.ext h)
                  have heq : (fun j : Fin n => x ⟨j.1 * k + r.1, hidx_lt j r⟩) = fun _ => d r := by
                    funext j; simp only [x, hmod j, hne_val, ↓reduceIte]
                  change f (fun j : Fin n => x ⟨j.1 * k + r.1, hidx_lt j r⟩) = d r
                  rw [heq]
                  exact (FinAlg.mem_clone_iff.mp hf).idempotent hid (d r)
              have hgd_im : g d ∈ imSet f' idx b :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx_idx, hf'x⟩
              exact hgd (hsub hgd_im)
            have hlt : (coverSet f').card < (coverSet f).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨hcov_sub, fun heq => hB₀not (heq ▸ hB₀mem)⟩)
            exact ih (k * n) (Nat.mul_pos hk hn) f' hf' (by omega)
      exact hind (coverSet (fun x : Fin 1 → A => x 0)).card 1 Nat.one_pos
        (fun x => x 0) (𝒜.clone.proj 0) le_rfl

/-! ### Proposition B.2: Projective Subuniverses of Taylor Algebras Are 2-Absorbing -/

/-- Proposition B.2 (Barto 2015, Lemma 3.4): every projective subuniverse of a finite idempotent
Taylor algebra is 2-absorbing. -/
theorem prop_projective_implies_binabs {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hT : 𝒜.IsTaylor) {B : Set A} (hproj : 𝒜.IsProjective B) :
    𝒜.Absorbs 2 B := by
  have hBsub : 𝒜.IsSubuniverse B := IsProjective.isSubuniverse hproj
  by_contra hnot2
  rw [prop_abs_blockers hBsub (by decide)] at hnot2
  push Not at hnot2
  obtain ⟨a, ha, hempty⟩ := hnot2
  let S : Set (Fin 2 → A) := (𝒜.pow (Fin 2)).Sg (Set.range a)
  have hSsub : (𝒜.pow (Fin 2)).IsSubuniverse S := (𝒜.pow (Fin 2)).sg_isSubuniverse _
  have hR2sub : 𝒜.IsSubpower {x : Fin 2 → A | ∃ i : Fin 2, x i ∈ B} :=
    (prop_cubetermblocker B).mp hproj 2
  have hSR2 : S ⊆ {x : Fin 2 → A | ∃ i : Fin 2, x i ∈ B} := by
    refine (𝒜.pow (Fin 2)).sg_min hR2sub ?_
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact ⟨1, ha 0 1 (by decide)⟩
    · exact ⟨0, ha 1 0 (by decide)⟩
  have hSdisj : ∀ x ∈ S, ¬ (x 0 ∈ B ∧ x 1 ∈ B) := by
    intro x hx ⟨h0, h1⟩
    have hmem : x ∈ S ∩ {y : Fin 2 → A | ∀ j : Fin 2, y j ∈ B} :=
      ⟨hx, fun j => by fin_cases j <;> assumption⟩
    exact Set.not_nonempty_iff_eq_empty.mpr hempty ⟨x, hmem⟩
  have hSiff : ∀ x ∈ S, x 0 ∈ B ↔ x 1 ∉ B := by
    intro x hx
    constructor
    · intro h0 h1; exact hSdisj x hx ⟨h0, h1⟩
    · intro h1
      rcases hSR2 hx with ⟨i, hi⟩
      fin_cases i
      · exact hi
      · exact (h1 hi).elim
  let 𝒮 := (𝒜.pow (Fin 2)).restrict S hSsub
  -- For every basic operation `s`, projectivity gives a coordinate `i` controlling `x 0 ∈ B`!
  have hop_ctrl : ∀ s : σ.Sym, ∃ i : Fin (σ.arity s), ∀ xs : Fin (σ.arity s) → S,
      (𝒮.interp s xs).1 0 ∈ B ↔ (xs i).1 0 ∈ B := by
    intro s
    obtain ⟨i, hi⟩ := hproj (σ.arity s) (𝒜.interp s) (𝒜.interp_mem_clone s)
    refine ⟨i, fun xs => ?_⟩
    constructor
    · intro h0
      by_contra hni
      have h1i : (xs i).1 1 ∈ B := not_not.mp ((hSiff (xs i).1 (xs i).2).not.mp hni)
      have h1out : (𝒮.interp s xs).1 1 ∈ B := hi (fun j => (xs j).1 1) h1i
      exact hSdisj (𝒮.interp s xs).1 (𝒮.interp s xs).2 ⟨h0, h1out⟩
    · intro hi0
      exact hi (fun j => (xs j).1 0) hi0
  let θ : 𝒮.Congruence :=
    { rel := fun x y => (x.1 0 ∈ B ↔ y.1 0 ∈ B)
      iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      compat := fun s xs ys hxy => by
        obtain ⟨i, hi⟩ := hop_ctrl s
        exact (hi xs).trans ((hxy i).trans (hi ys).symm) }
  -- `𝒮 / θ` is a 2-element projection algebra!
  have ha0_mem : a 0 ∈ S := (𝒜.pow (Fin 2)).subset_sg _ ⟨0, rfl⟩
  have ha1_mem : a 1 ∈ S := (𝒜.pow (Fin 2)).subset_sg _ ⟨1, rfl⟩
  have ha0_out : a 0 0 ∉ B := fun h => hSdisj (a 0) ha0_mem ⟨h, ha 0 1 (by decide)⟩
  have ha1_in : a 1 0 ∈ B := ha 1 0 (by decide)
  classical
  let toBool : Quotient θ.toSetoid → Bool :=
    Quotient.lift (fun x : S => decide (x.1 0 ∈ B)) (fun _ _ h => by
      rw [decide_eq_decide]; exact h)
  have hbij : Function.Bijective toBool := by
    constructor
    · intro u v huv
      induction u using Quotient.ind with | _ x =>
      induction v using Quotient.ind with | _ y =>
      refine Quotient.sound ?_
      change x.1 0 ∈ B ↔ y.1 0 ∈ B
      simpa [toBool] using huv
    · intro b
      cases b
      · exact ⟨Quotient.mk θ.toSetoid ⟨a 0, ha0_mem⟩, by simp [toBool, ha0_out]⟩
      · exact ⟨Quotient.mk θ.toSetoid ⟨a 1, ha1_mem⟩, by simp [toBool, ha1_in]⟩
  have hprojQ : (𝒮.quotient θ).IsProjectionAlg := by
    intro s
    obtain ⟨i, hi⟩ := hop_ctrl s
    refine ⟨i, fun qs => ?_⟩
    choose xs hxs using fun j => Quotient.exists_rep (qs j)
    have hqeq : qs = fun j => Quotient.mk θ.toSetoid (xs j) := funext fun j => (hxs j).symm
    rw [hqeq, FinAlg.quotient_interp_mk]
    exact Quotient.sound (hi xs)
  exact hT 2 S hSsub θ ⟨⟨Equiv.ofBijective toBool hbij⟩, hprojQ⟩

/-! ### Proposition B.4, Corollaries B.5–B.6, and Theorem 4.1 (Absorption Theorem) -/

/-- Proposition B.4 (Barto–Kozik 2012, Theorem 2.11 step): if `R ≤_sd 𝒜 × 𝒞` and `𝒞` has an
`n`-ary transitive term operation, then `leftCenter R` `n`-absorbs `𝒜`. -/
theorem prop_trans_and_center_implies_absorption {σ : AlgSignature.{u}} {A : Type v} {C : Type w}
    {𝒜 : FinAlg σ A} {𝒞 : FinAlg σ C} (hCid : 𝒞.IsIdempotent) {R : Set (A × C)}
    (hRsub : (𝒜.prod 𝒞).IsSubuniverse R) (hRsubd : IsSubdirect₂ R)
    {n : ℕ} {tC : (Fin n → C) → C} (htC : tC ∈ 𝒞.clone.ops n) (htrans : IsTransitiveOp tC) :
    𝒜.Absorbs n (leftCenter R) := by
  classical
  have hn : 0 < n := 𝒞.clone.arity_pos htC
  obtain ⟨tA, hsim⟩ := exists_simTermOp_right 𝒜 (FinAlg.mem_clone_iff.mp htC)
  refine ⟨isSubuniverse_leftCenter hCid hRsub, tA, FinAlg.mem_clone_iff.mpr hsim.left,
    fun a ha c => ?_⟩
  let i : Fin n := if h : ∃ k : Fin n, a k ∉ leftCenter R then h.choose else ⟨0, hn⟩
  have hrest : ∀ j : Fin n, j ≠ i → a j ∈ leftCenter R := by
    intro j hj
    by_cases hex : ∃ k : Fin n, a k ∉ leftCenter R
    · have hi : i = hex.choose := by simp only [i, hex, ↓reduceDIte]
      have hni : a i ∉ leftCenter R := hi ▸ hex.choose_spec
      exact (ha j i hj).resolve_right hni
    · push Not at hex; exact hex j
  obtain ⟨d, had⟩ := hRsubd.1 (a i)
  obtain ⟨ds, hdsi, htc⟩ := htrans d c i
  have hmem := hRsub.termOp hsim.termOp_prod (x := fun j => (a j, ds j)) (fun j => by
    by_cases hj : j = i
    · subst hj; rwa [hdsi]
    · exact hrest j hj (ds j))
  change (tA a, tC ds) ∈ R at hmem
  rwa [htc] at hmem

/-- Corollary B.6 (`cor:ATvariation`): if `R ≤_sd 𝒜 × 𝒞` with `𝒞` finite, idempotent, and
Taylor, then either `𝒞` has a nontrivial projective 2-absorbing subuniverse or `leftCenter R`
absorbs `𝒜`. -/
theorem cor_ATvariation {σ : AlgSignature.{u}} {A : Type v} {C : Type w} [Finite C]
    {𝒜 : FinAlg σ A} {𝒞 : FinAlg σ C} (hCid : 𝒞.IsIdempotent) (hCT : 𝒞.IsTaylor)
    {R : Set (A × C)} (hRsub : (𝒜.prod 𝒞).IsSubuniverse R) (hRsubd : IsSubdirect₂ R) :
    (∃ D : Set C, IsNontrivial D ∧ 𝒞.IsProjective D ∧ 𝒞.Absorbs 2 D) ∨
    𝒜.AbsorbsAny (leftCenter R) := by
  rcases prop_transitive_or_projective hCid with ⟨n, _, tC, htC, htrans⟩ | ⟨D, hDnt, hDproj⟩
  · exact Or.inr ⟨isSubuniverse_leftCenter hCid hRsub, n,
      (prop_trans_and_center_implies_absorption hCid hRsub hRsubd htC htrans).2⟩
  · exact Or.inl ⟨D, hDnt, hDproj, prop_projective_implies_binabs hCT hDproj⟩

/-- Corollary B.5 (`cor:AT`): if `R ≤_sd 𝒜 × 𝒞` is proper and linked with `𝒞` finite idempotent
Taylor, then `𝒜` or `𝒞` has a nontrivial absorbing subuniverse. -/
theorem cor_AT {σ : AlgSignature.{u}} {A : Type v} {C : Type w} [Finite C]
    {𝒜 : FinAlg σ A} {𝒞 : FinAlg σ C} (hCid : 𝒞.IsIdempotent) (hCT : 𝒞.IsTaylor)
    {R : Set (A × C)} (hRsub : (𝒜.prod 𝒞).IsSubuniverse R) (hRsubd : IsSubdirect₂ R)
    (hRprop : IsProper R) (hRlink : IsLinked R) :
    (∃ B : Set A, IsNontrivial B ∧ 𝒜.AbsorbsAny B) ∨
    (∃ D : Set C, IsNontrivial D ∧ 𝒞.AbsorbsAny D) := by
  rcases prop_linked_implies_central_multisorted hCid hRsub hRsubd hRprop hRlink with
      hRlc | ⟨T, hTsub, hTprop, hTsubd, _, hTcent⟩
  · rcases cor_ATvariation hCid hCT hRsub hRsubd with ⟨D, hDnt, _, hD2⟩ | hBabs
    · exact Or.inr ⟨D, hDnt, hD2.1, 2, hD2.2⟩
    · refine Or.inl ⟨leftCenter R, ⟨hRlc, fun hall => hRprop ?_⟩, hBabs⟩
      ext ⟨a, c⟩; simp only [Set.mem_univ, iff_true]
      exact (hall ▸ Set.mem_univ a : a ∈ leftCenter R) c
  · rcases cor_ATvariation hCid hCT hTsub hTsubd with ⟨D, hDnt, _, hD2⟩ | hBabs
    · exact Or.inr ⟨D, hDnt, hD2.1, 2, hD2.2⟩
    · refine Or.inr ⟨leftCenter T, ⟨hTcent.1, fun hall => hTprop ?_⟩, hBabs⟩
      ext ⟨c₁, c₂⟩; simp only [Set.mem_univ, iff_true]
      exact (hall ▸ Set.mem_univ c₁ : c₁ ∈ leftCenter T) c₂

/-- Theorem 4.1 (`thm:AT`, Absorption Theorem, Barto–Kozik 2012): if `𝒜` is finite idempotent
Taylor and `R ≤_sd 𝒜 × 𝒜` is proper and linked, then `𝒜` has a nontrivial absorbing subuniverse. -/
theorem thm_AT {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hT : 𝒜.IsTaylor)
    {R : Set (A × A)} (hRsub : (𝒜.prod 𝒜).IsSubuniverse R) (hRsubd : IsSubdirect₂ R)
    (hRprop : IsProper R) (hRlink : IsLinked R) :
    ∃ B : Set A, IsNontrivial B ∧ 𝒜.AbsorbsAny B := by
  rcases cor_AT hid hT hRsub hRsubd hRprop hRlink with h | h <;> exact h

/-! ### Lemma B.7, Proposition B.8, Corollary B.9, Proposition 4.3, and Corollary 4.5 -/

/-- Lemma B.7 (`lem:alt_def_center`): if `B` is a center of a finite idempotent algebra `𝒜` and
`a ∉ B`, then `(a, a)` is not generated in `𝒜 × 𝒜` by `({a} × B) ∪ (B × B) ∪ (B × {a})`. -/
theorem lem_alt_def_center {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) {B : Set A} (hcent : 𝒜.IsCenter B) {a : A} (ha : a ∉ B) :
    (a, a) ∉ (𝒜.prod 𝒜).Sg (({a} ×ˢ B) ∪ (B ×ˢ B) ∪ (B ×ˢ {a})) := by
  classical
  obtain ⟨C, _, _, 𝒞, R, _, hCno2, hRsub, hRsubd, rfl⟩ := hcent
  intro hmem
  rw [(𝒜.prod 𝒜).mem_sg_iff] at hmem
  obtain ⟨k, hk, p, g, hg, hp, hgp⟩ := hmem
  obtain ⟨fA₁, fA₂, hfA₁, hfA₂, hgeq⟩ := FinAlg.termOp_prod_of_same (FinAlg.mem_clone_iff.mp hg)
  -- Wait: `g` is a term operation of `𝒜 × 𝒜`, so BOTH coordinates come from the SAME term `fA`!
  have hterm_same : ∀ {n : ℕ} {h : (Fin n → A × A) → A × A}, (𝒜.prod 𝒜).TermOp n h →
      ∃ f : (Fin n → A) → A, 𝒜.TermOp n f ∧
        ∀ ps, h ps = (f (fun i => (ps i).1), f (fun i => (ps i).2)) := by
    intro n h hh
    induction hh with
    | proj i => exact ⟨fun x => x i, FinAlg.TermOp.proj i, fun _ => rfl⟩
    | comp s hn _ ih =>
      choose fs hfs hfeq using ih
      refine ⟨fun x => 𝒜.interp s (fun i => fs i x), FinAlg.TermOp.comp s hn hfs, fun ps => ?_⟩
      ext <;> (change 𝒜.interp s _ = 𝒜.interp s _; congr 1; funext i; simp [hfeq i ps])
  obtain ⟨fA, hfA, hfAeq⟩ := hterm_same (FinAlg.mem_clone_iff.mp hg)
  have hpair := (hfAeq p).symm.trans hgp
  have hfA1 : fA (fun i => (p i).1) = a := congrArg Prod.fst hpair
  have hfA2 : fA (fun i => (p i).2) = a := congrArg Prod.snd hpair
  obtain ⟨fC, hsim⟩ := exists_simTermOp_left 𝒞 hfA
  let D : Set C := setImage {a} R
  have hDsub : 𝒞.IsSubuniverse D := isSubuniverse_setImage (𝒜.isSubuniverse_singleton hid a) hRsub
  have hDne : D.Nonempty := by
    obtain ⟨c, hac⟩ := hRsubd.1 a; exact ⟨c, a, rfl, hac⟩
  have hDprop : IsProper D := by
    intro hall; apply ha; intro c
    obtain ⟨a', ha'eq, ha'c⟩ := (hall ▸ Set.mem_univ c : c ∈ D)
    rwa [Set.mem_singleton_iff.mp ha'eq] at ha'c
  -- Binary operation `bOp ![x, y] := fC (fun i => if (p i).1 ∈ leftCenter R then y else x)`
  -- witnesses `D ◁_2 𝒞`!
  let bOp : (Fin 2 → C) → C := fun z => fC (fun i => if (p i).1 ∈ leftCenter R then z 1 else z 0)
  have hbOp_mem : bOp ∈ 𝒞.clone.ops 2 := by
    have hm := 𝒞.clone.minor (n := 2) hk (by decide) (FinAlg.mem_clone_iff.mpr hsim.right)
      (fun i => if (p i).1 ∈ leftCenter R then 1 else 0)
    convert hm using 1
    funext z; dsimp only [bOp]; congr 1; funext i
    dsimp only [Function.comp_apply]
    split_ifs <;> rfl
  have hD2 : 𝒞.Absorbs 2 D := by
    refine ⟨hDsub, bOp, hbOp_mem, fun z hz => ?_⟩
    rcases hz 0 1 (by decide) with hz0 | hz1
    · -- `z 0 ∈ D`: use first coordinates `(p i).1`!
      obtain ⟨a', ha'eq, ha'z0⟩ := hz0
      rw [Set.mem_singleton_iff.mp ha'eq] at ha'z0
      have hmemR := hRsub.termOp hsim.termOp_prod
        (x := fun i => ((p i).1, if (p i).1 ∈ leftCenter R then z 1 else z 0)) (fun i => by
          by_cases h1 : (p i).1 ∈ leftCenter R
          · simp only [h1, ↓reduceIte]; exact h1 (z 1)
          · simp only [h1, ↓reduceIte]
            rcases hp i with (⟨hpi1, _⟩ | ⟨hpi1, _⟩) | ⟨hpi1, _⟩
            · rw [Set.mem_singleton_iff.mp hpi1]; exact ha'z0
            · exact (h1 hpi1).elim
            · exact (h1 hpi1).elim)
      change (fA (fun i => (p i).1), bOp z) ∈ R at hmemR
      rw [hfA1] at hmemR
      exact ⟨a, rfl, hmemR⟩
    · -- `z 1 ∈ D`: use second coordinates `(p i).2`!
      obtain ⟨a', ha'eq, ha'z1⟩ := hz1
      rw [Set.mem_singleton_iff.mp ha'eq] at ha'z1
      have hmemR := hRsub.termOp hsim.termOp_prod
        (x := fun i => ((p i).2, if (p i).1 ∈ leftCenter R then z 1 else z 0)) (fun i => by
          by_cases h1 : (p i).1 ∈ leftCenter R
          · simp only [h1, ↓reduceIte]
            rcases hp i with (⟨_, hpi2⟩ | ⟨_, hpi2⟩) | ⟨_, hpi2⟩
            · exact hpi2 (z 1)
            · exact hpi2 (z 1)
            · rw [Set.mem_singleton_iff.mp hpi2]; exact ha'z1
          · simp only [h1, ↓reduceIte]
            rcases hp i with (⟨_, hpi2⟩ | ⟨hpi1, _⟩) | ⟨hpi1, _⟩
            · exact hpi2 (z 0)
            · exact (h1 hpi1).elim
            · exact (h1 hpi1).elim)
      change (fA (fun i => (p i).2), bOp z) ∈ R at hmemR
      rw [hfA2] at hmemR
      exact ⟨a, rfl, hmemR⟩
  exact hCno2 D hD2 ⟨hDne, hDprop⟩

/-- Proposition B.8 (`prop:getting3abs`): if `B` is an absorbing subuniverse of a finite idempotent
algebra `𝒜` and `(a, a) ∉ Sg_{𝒜²}(({a} × B) ∪ (B × {a}))` for every `a ∉ B`, then `B ◁_3 𝒜`. -/
theorem prop_getting3abs {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) {B : Set A} (habs : 𝒜.AbsorbsAny B)
    (hdiag : ∀ a : A, a ∉ B → (a, a) ∉ (𝒜.prod 𝒜).Sg (({a} ×ˢ B) ∪ (B ×ˢ {a}))) :
    𝒜.Absorbs 3 B := by
  classical
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨hBsub, m₀, hm₀⟩ := habs
  have hm₀pos : 0 < m₀ := by
    obtain ⟨t, ht, _⟩ := hm₀; exact 𝒜.clone.arity_pos ht
  have hex : ∃ n : ℕ, 𝒜.Absorbs (n + 1) B :=
    ⟨m₀ - 1, by rw [Nat.sub_add_cancel hm₀pos]; exact ⟨hBsub, hm₀⟩⟩
  let n := Nat.find hex
  have hn_abs : 𝒜.Absorbs (n + 1) B := Nat.find_spec hex
  by_cases hn2 : n ≤ 2
  · exact absorbs_mono_arity (Nat.succ_pos n) (by omega) hn_abs
  · exfalso
    have hn3 : 3 ≤ n := by omega
    have hnot_n : ¬ 𝒜.Absorbs n B := by
      have hmin := Nat.find_min hex (m := n - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at hmin
    rw [prop_abs_blockers hBsub (by omega)] at hnot_n
    push Not at hnot_n
    -- Choose `a : Fin n → Fin n → A` minimizing `|Sg(range a)|`!
    let Good : Finset (Fin n → Fin n → A) := Finset.univ.filter fun a =>
      (∀ i j : Fin n, i ≠ j → a i j ∈ B) ∧
      (𝒜.pow (Fin n)).Sg (Set.range a) ∩ {x | ∀ j : Fin n, x j ∈ B} = ∅
    have hGood_ne : Good.Nonempty := by
      obtain ⟨a, ha, hempty⟩ := hnot_n
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hempty⟩⟩
    obtain ⟨a, haGood, haMin⟩ := Finset.exists_min_image Good
      (fun a' => Fintype.card ((𝒜.pow (Fin n)).Sg (Set.range a'))) hGood_ne
    obtain ⟨haB, hRdisj⟩ := (Finset.mem_filter.mp haGood).2
    let R : Set (Fin n → A) := (𝒜.pow (Fin n)).Sg (Set.range a)
    have hRsub : (𝒜.pow (Fin n)).IsSubuniverse R := (𝒜.pow (Fin n)).sg_isSubuniverse _
    let iLast : Fin n := ⟨n - 1, by omega⟩
    let alast : A := a iLast iLast
    have halast_out : alast ∉ B := by
      intro hmem
      have ha_in : a iLast ∈ R ∩ {x | ∀ j : Fin n, x j ∈ B} :=
        ⟨(𝒜.pow (Fin n)).subset_sg _ ⟨iLast, rfl⟩, fun j => by
          by_cases hj : iLast = j
          · subst hj; exact hmem
          · exact haB iLast j hj⟩
      rw [hRdisj] at ha_in; exact ha_in
    let S : Set (A × A) := (𝒜.prod 𝒜).Sg (({alast} ×ˢ B) ∪ (B ×ˢ {alast}))
    have hSsub : (𝒜.prod 𝒜).IsSubuniverse S := (𝒜.prod 𝒜).sg_isSubuniverse _
    have hS_sym : ∀ x y : A, (x, y) ∈ S → (y, x) ∈ S := by
      intro x y hxy
      let Sinv : Set (A × A) := relInv S
      have hSinv_sub : (𝒜.prod 𝒜).IsSubuniverse Sinv := isSubuniverse_relInv hSsub
      have hgen_sub : (({alast} ×ˢ B) ∪ (B ×ˢ {alast})) ⊆ Sinv := by
        rintro ⟨u, v⟩ (⟨hu, hv⟩ | ⟨hu, hv⟩)
        · exact (𝒜.prod 𝒜).subset_sg _ (Or.inr ⟨hv, hu⟩)
        · exact (𝒜.prod 𝒜).subset_sg _ (Or.inl ⟨hv, hu⟩)
      exact (𝒜.prod 𝒜).sg_min hSinv_sub hgen_sub hxy
    -- Define `R' ≤ 𝒜^{2*(n-1)}`
    let m := n - 1
    have h2m : n + 1 ≤ 2 * m := by omega
    let R' : Set (Fin (2 * m) → A) :=
      {z | ∃ u v : Fin n → A, u ∈ R ∧ v ∈ R ∧
        (∀ i : Fin m, z ⟨i.1, by omega⟩ = u ⟨i.1, by omega⟩ ∧
          z ⟨m + i.1, by omega⟩ = v ⟨i.1, by omega⟩) ∧
        (u iLast, v iLast) ∈ S}
    have hR'sub : (𝒜.pow (Fin (2 * m))).IsSubuniverse R' := by
      intro s zs hzs
      choose us vs hus hvs hzeq hSmem using hzs
      refine ⟨(𝒜.pow (Fin n)).interp s us, (𝒜.pow (Fin n)).interp s vs,
        hRsub s us hus, hRsub s vs hvs, fun i => ?_,
        hSsub s (fun r => (us r iLast, vs r iLast)) hSmem⟩
      constructor
      · change 𝒜.interp s (fun r => zs r ⟨i.1, by omega⟩) =
          𝒜.interp s (fun r => us r ⟨i.1, by omega⟩)
        congr 1; funext r; exact (hzeq r i).1
      · change 𝒜.interp s (fun r => zs r ⟨m + i.1, by omega⟩) =
          𝒜.interp s (fun r => vs r ⟨i.1, by omega⟩)
        congr 1; funext r; exact (hzeq r i).2
    -- Build the `2m` tuples in `R'` with at most one coordinate outside `B`
    let gTuple : Fin (2 * m) → Fin (2 * m) → A := fun r k =>
      if hr : r.1 < m then
        if hk : k.1 < m then a ⟨r.1, by omega⟩ ⟨k.1, by omega⟩
        else a iLast ⟨k.1 - m, by omega⟩
      else
        if hk : k.1 < m then a iLast ⟨k.1, by omega⟩
        else a ⟨r.1 - m, by omega⟩ ⟨k.1 - m, by omega⟩
    have hg_in_R' : ∀ r : Fin (2 * m), gTuple r ∈ R' := by
      intro r
      by_cases hr : r.1 < m
      · refine ⟨a ⟨r.1, by omega⟩, a iLast,
          (𝒜.pow (Fin n)).subset_sg _ ⟨_, rfl⟩, (𝒜.pow (Fin n)).subset_sg _ ⟨_, rfl⟩,
          fun i => ?_, (𝒜.prod 𝒜).subset_sg _ (Or.inr ⟨haB _ _ (by
            intro h; have := congrArg Fin.val h; dsimp [iLast] at this; omega), rfl⟩)⟩
        have hlt1 : i.1 < m := i.2
        have hlt2 : ¬ (m + i.1 < m) := by omega
        refine ⟨by simp [gTuple, hr, hlt1], ?_⟩
        simp only [gTuple, hr, hlt2, ↓reduceDIte]
        congr 1; apply Fin.ext; simp
      · refine ⟨a iLast, a ⟨r.1 - m, by omega⟩,
          (𝒜.pow (Fin n)).subset_sg _ ⟨_, rfl⟩, (𝒜.pow (Fin n)).subset_sg _ ⟨_, rfl⟩,
          fun i => ?_, (𝒜.prod 𝒜).subset_sg _ (Or.inl ⟨rfl, haB _ _ (by
            intro h; have := congrArg Fin.val h; dsimp [iLast] at this; omega)⟩)⟩
        have hlt1 : i.1 < m := i.2
        have hlt2 : ¬ (m + i.1 < m) := by omega
        refine ⟨by simp [gTuple, hr, hlt1], ?_⟩
        simp only [gTuple, hr, hlt2, ↓reduceDIte]
        congr 1; apply Fin.ext; simp
    have hg_B : ∀ r k : Fin (2 * m), r ≠ k → gTuple r k ∈ B := by
      intro r k hne
      have hne_v : r.1 ≠ k.1 := fun h => hne (Fin.ext h)
      by_cases hr : r.1 < m <;> by_cases hk : k.1 < m <;>
        simp only [gTuple, hr, hk, ↓reduceDIte]
      · exact haB _ _ (fun h => hne_v (by simpa using congrArg Fin.val h))
      · exact haB _ _ (fun h => by have := congrArg Fin.val h; dsimp [iLast] at this; omega)
      · exact haB _ _ (fun h => by have := congrArg Fin.val h; dsimp [iLast] at this; omega)
      · exact haB _ _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    -- Since `B ◁_{n+1} 𝒜` and `n + 1 ≤ 2 * m`, `B ◁_{2*m} 𝒜`, so `R' ∩ B^{2m} ≠ ∅`!
    have h2m_abs : 𝒜.Absorbs (2 * m) B := absorbs_mono_arity (Nat.succ_pos n) h2m hn_abs
    obtain ⟨z, hzSg, hzB⟩ := (prop_abs_blockers hBsub (by omega)).mp h2m_abs gTuple hg_B
    have hzR' : z ∈ R' :=
      (𝒜.pow (Fin (2 * m))).sg_min hR'sub (by rintro _ ⟨r, rfl⟩; exact hg_in_R' r) hzSg
    obtain ⟨d, d', hdR, hd'R, hzd, hdd'S⟩ := hzR'
    have hdB : ∀ i : Fin m, d ⟨i.1, by omega⟩ ∈ B := fun i => (hzd i).1 ▸ hzB ⟨i.1, by omega⟩
    have hd'B : ∀ i : Fin m, d' ⟨i.1, by omega⟩ ∈ B := fun i => (hzd i).2 ▸ hzB ⟨m + i.1, by omega⟩
    -- Define `E = { e | ∃ x ∈ R, (∀ i < n - 1, x i ∈ B) ∧ x iLast = e }`
    let E : Set A := {e | ∃ x ∈ R, (∀ i : Fin m, x ⟨i.1, by omega⟩ ∈ B) ∧ x iLast = e}
    have hEsub : 𝒜.IsSubuniverse E := by
      intro s es hes
      choose xs hxR hxB hxe using hes
      refine ⟨(𝒜.pow (Fin n)).interp s xs, hRsub s xs hxR, fun i => hBsub s _ (fun r => hxB r i),
        ?_⟩
      change 𝒜.interp s (fun r => xs r iLast) = 𝒜.interp s es
      congr 1; funext r; exact hxe r
    -- Minimality of `|R|`: for EVERY `e ∈ E`, `alast ∈ Sg_𝒜(B ∪ {e})`!
    have hmin_proj : ∀ e ∈ E, alast ∈ 𝒜.Sg (B ∪ {e}) := by
      rintro e ⟨b, hbR, hbB, hbe⟩
      let a' : Fin n → Fin n → A := Function.update a iLast b
      have ha'Good : a' ∈ Good := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => ?_, ?_⟩
        · by_cases hi : i = iLast
          · subst hi
            simp only [a', Function.update_self]
            have hjlt : j.1 < m := by
              have : j.1 ≠ n - 1 := fun h => hij (Fin.ext h.symm)
              omega
            exact hbB ⟨j.1, hjlt⟩
          · simp only [a', Function.update_of_ne hi]; exact haB i j hij
        · have hsubR : (𝒜.pow (Fin n)).Sg (Set.range a') ⊆ R := by
            refine (𝒜.pow (Fin n)).sg_min hRsub ?_
            rintro _ ⟨i, rfl⟩
            by_cases hi : i = iLast
            · subst hi; simp only [a', Function.update_self]; exact hbR
            · simp only [a', Function.update_of_ne hi]; exact (𝒜.pow (Fin n)).subset_sg _ ⟨i, rfl⟩
          ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hx1, hx2⟩
          have hmem : x ∈ R ∩ {y | ∀ j : Fin n, y j ∈ B} := ⟨hsubR hx1, hx2⟩
          rw [hRdisj] at hmem; exact hmem
      have hsubR : (𝒜.pow (Fin n)).Sg (Set.range a') ⊆ R := by
        refine (𝒜.pow (Fin n)).sg_min hRsub ?_
        rintro _ ⟨i, rfl⟩
        by_cases hi : i = iLast
        · subst hi; simp only [a', Function.update_self]; exact hbR
        · simp only [a', Function.update_of_ne hi]; exact (𝒜.pow (Fin n)).subset_sg _ ⟨i, rfl⟩
      have hcard_le := haMin a' ha'Good
      have hReq : (𝒜.pow (Fin n)).Sg (Set.range a') = R := by
        have hfs_sub : Finset.univ.filter (· ∈ (𝒜.pow (Fin n)).Sg (Set.range a')) ⊆
            Finset.univ.filter (· ∈ R) :=
          fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hsubR (Finset.mem_filter.mp hx).2⟩
        have hfs_eq := Finset.eq_of_subset_of_card_le hfs_sub (by
          simpa only [Fintype.card_subtype] using hcard_le)
        ext x
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp hfs_eq x
      have halast_R : a iLast ∈ (𝒜.pow (Fin n)).Sg (Set.range a') :=
        hReq.symm ▸ (𝒜.pow (Fin n)).subset_sg _ ⟨iLast, rfl⟩
      rw [(𝒜.pow (Fin n)).mem_sg_iff] at halast_R
      obtain ⟨k, hk, gs, fpow, hfpow, hgs_rg, hfgs⟩ := halast_R
      obtain ⟨f, hf, hfeq⟩ := FinAlg.termOp_pow_iff.mp (FinAlg.mem_clone_iff.mp hfpow)
      have hval : f (fun r => gs r iLast) = alast := by
        have h := congrFun hfgs iLast
        rwa [hfeq] at h
      rw [← hval]
      refine (𝒜.sg_isSubuniverse _).termOp hf (fun r => ?_)
      obtain ⟨i, hi⟩ := hgs_rg r
      rw [← hi]
      by_cases hil : i = iLast
      · subst hil; simp only [a', Function.update_self, hbe]; exact 𝒜.subset_sg _ (Or.inr rfl)
      · simp only [a', Function.update_of_ne hil]
        exact 𝒜.subset_sg _ (Or.inl (haB i iLast hil))
    -- Now `E' := setImage E S` is a subuniverse containing `B` and `d' iLast ∈ E`, so `alast ∈ E'`!
    have halast_E : alast ∈ E := ⟨a iLast, (𝒜.pow (Fin n)).subset_sg _ ⟨iLast, rfl⟩,
      fun i => haB iLast ⟨i.1, by omega⟩ (fun h => by
        have := congrArg Fin.val h; dsimp [iLast] at this; omega), rfl⟩
    let E' : Set A := setImage E S
    have hE'sub : 𝒜.IsSubuniverse E' := isSubuniverse_setImage hEsub hSsub
    have hBE' : B ⊆ E' := fun b hb => ⟨alast, halast_E, (𝒜.prod 𝒜).subset_sg _ (Or.inl ⟨rfl, hb⟩)⟩
    have hd'_in_E' : d' iLast ∈ E' := ⟨d iLast, ⟨d, hdR, hdB, rfl⟩, hdd'S⟩
    have halast_E' : alast ∈ E' :=
      𝒜.sg_min hE'sub (Set.union_subset hBE' (Set.singleton_subset_iff.mpr hd'_in_E'))
        (hmin_proj (d' iLast) ⟨d', hd'R, hd'B, rfl⟩)
    obtain ⟨e, heE, heS⟩ := halast_E'
    -- Finally `E'' := setImage {alast} S` is a subuniverse containing `B` and `e`, so `alast ∈
    -- E''`!
    let E'' : Set A := setImage {alast} S
    have hE''sub : 𝒜.IsSubuniverse E'' :=
      isSubuniverse_setImage (𝒜.isSubuniverse_singleton hid alast) hSsub
    have hBE'' : B ⊆ E'' := fun b hb => ⟨alast, rfl, (𝒜.prod 𝒜).subset_sg _ (Or.inl ⟨rfl, hb⟩)⟩
    have heE'' : e ∈ E'' := ⟨alast, rfl, hS_sym e alast heS⟩
    have halast_E'' : alast ∈ E'' :=
      𝒜.sg_min hE''sub (Set.union_subset hBE'' (Set.singleton_subset_iff.mpr heE''))
        (hmin_proj e heE)
    obtain ⟨u, hu, hualast⟩ := halast_E''
    rw [Set.mem_singleton_iff.mp hu] at hualast
    exact hdiag alast halast_out hualast

/-- Corollary B.9 (`AppB-Sec4.tex:205`): if `R ≤_sd 𝒜 × 𝒞` is proper and linked with `𝒜, 𝒞` finite
idempotent and `𝒞` Taylor, then `𝒜` or `𝒞` has a nontrivial 3-absorbing subuniverse. -/
theorem cor_B9 {σ : AlgSignature.{u}} {A : Type v} {C : Type v} [Finite A] [Finite C]
    {𝒜 : FinAlg σ A} {𝒞 : FinAlg σ C} (hAid : 𝒜.IsIdempotent) (hCid : 𝒞.IsIdempotent)
    (hCT : 𝒞.IsTaylor) {R : Set (A × C)} (hRsub : (𝒜.prod 𝒞).IsSubuniverse R)
    (hRsubd : IsSubdirect₂ R) (hRprop : IsProper R) (hRlink : IsLinked R) :
    (∃ B : Set A, IsNontrivial B ∧ 𝒜.Absorbs 3 B) ∨
    (∃ D : Set C, IsNontrivial D ∧ 𝒞.Absorbs 3 D) := by
  have : Fintype C := Fintype.ofFinite C
  have hneC : Nonempty C := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hRprop (Set.eq_univ_of_forall fun p => (IsEmpty.false p.2).elim)
  by_cases hC2 : ∃ D : Set C, IsNontrivial D ∧ 𝒞.Absorbs 2 D
  · obtain ⟨D, hDnt, hD2⟩ := hC2
    exact Or.inr ⟨D, hDnt, absorbs_mono_arity (by decide) (by decide) hD2⟩
  · push Not at hC2
    have hCno2 : ∀ D : Set C, 𝒞.Absorbs 2 D → ¬ IsNontrivial D := fun D hD hnt => hC2 D hnt hD
    rcases prop_linked_implies_central_multisorted hCid hRsub hRsubd hRprop hRlink with
        hRlc | ⟨T, hTsub, hTprop, hTsubd, _, hTcent⟩
    · rcases cor_ATvariation hCid hCT hRsub hRsubd with ⟨D, hDnt, _, hD2⟩ | hBabs
      · exact (hC2 D hDnt hD2).elim
      · have hBcent : 𝒜.IsCenter (leftCenter R) :=
          ⟨C, inferInstance, hneC, 𝒞, R, hCid, hCno2, hRsub, hRsubd, rfl⟩
        have hB3 : 𝒜.Absorbs 3 (leftCenter R) := prop_getting3abs hAid hBabs fun a ha hmem =>
          lem_alt_def_center hAid hBcent ha ((𝒜.prod 𝒜).sg_mono (by
            rintro p (hp | hp)
            · exact Or.inl (Or.inl hp)
            · exact Or.inr hp) hmem)
        refine Or.inl ⟨leftCenter R, ⟨hRlc, fun hall => hRprop ?_⟩, hB3⟩
        ext ⟨a, c⟩; simp only [Set.mem_univ, iff_true]
        exact (hall ▸ Set.mem_univ a : a ∈ leftCenter R) c
    · rcases cor_ATvariation hCid hCT hTsub hTsubd with ⟨D, hDnt, _, hD2⟩ | hBabs
      · exact (hC2 D hDnt hD2).elim
      · have hBcent : 𝒞.IsCenter (leftCenter T) :=
          ⟨C, inferInstance, hneC, 𝒞, T, hCid, hCno2, hTsub, hTsubd, rfl⟩
        have hB3 : 𝒞.Absorbs 3 (leftCenter T) := prop_getting3abs hCid hBabs fun a ha hmem =>
          lem_alt_def_center hCid hBcent ha ((𝒞.prod 𝒞).sg_mono (by
            rintro p (hp | hp)
            · exact Or.inl (Or.inl hp)
            · exact Or.inr hp) hmem)
        refine Or.inr ⟨leftCenter T, ⟨hTcent.1, fun hall => hTprop ?_⟩, hB3⟩
        ext ⟨c₁, c₂⟩; simp only [Set.mem_univ, iff_true]
        exact (hall ▸ Set.mem_univ c₁ : c₁ ∈ leftCenter T) c₂

/-- Proposition 4.3 (`prop:center_absorbs`, Zhuk 2020 Corollary 7.10.2): every Taylor center of a
finite idempotent algebra `𝒜` 3-absorbs `𝒜`. -/
theorem prop_center_absorbs {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) {B : Set A} (hTc : 𝒜.IsTaylorCenter B) :
    𝒜.Absorbs 3 B := by
  obtain ⟨C, _, _, 𝒞, R, hCid, hCT, hCno2, hRsub, hRsubd, rfl⟩ := hTc
  have hBcent : 𝒜.IsCenter (leftCenter R) :=
    ⟨C, inferInstance, inferInstance, 𝒞, R, hCid, hCno2, hRsub, hRsubd, rfl⟩
  rcases cor_ATvariation hCid hCT hRsub hRsubd with ⟨D, hDnt, _, hD2⟩ | hBabs
  · exact (hCno2 D hD2 hDnt).elim
  · exact prop_getting3abs hid hBabs fun a ha hmem =>
      lem_alt_def_center hid hBcent ha ((𝒜.prod 𝒜).sg_mono (by
        rintro p (hp | hp)
        · exact Or.inl (Or.inl hp)
        · exact Or.inr hp) hmem)

/-- Corollary 4.5 (`cor:newAT`): if `𝒜` is finite idempotent Taylor and `R ≤_sd 𝒜 × 𝒜` is proper
and linked, then `𝒜` has a nontrivial 3-absorbing subuniverse. -/
theorem cor_newAT {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (hT : 𝒜.IsTaylor) {R : Set (A × A)}
    (hRsub : (𝒜.prod 𝒜).IsSubuniverse R) (hRsubd : IsSubdirect₂ R)
    (hRprop : IsProper R) (hRlink : IsLinked R) :
    ∃ B : Set A, IsNontrivial B ∧ 𝒜.Absorbs 3 B := by
  rcases cor_B9 hid hid hT hRsub hRsubd hRprop hRlink with h | h <;> exact h

end Papers.arxiv_2104_11808

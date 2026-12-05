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
public import Papers.arxiv_2104_11808.Section5SymRel
import Papers.arxiv_2104_11808.CloneTransfer
import Papers.arxiv_2104_11808.AppendixA
import Papers.arxiv_2104_11808.Section4Subdirect
import Papers.arxiv_2104_11808.Section4Abs
import Papers.arxiv_2104_11808.Section5General
import Papers.arxiv_2104_11808.Section5Edges
import Papers.arxiv_2104_11808.Section5EdgeStable
import Papers.arxiv_2104_11808.Section5BinStable

/-!
# Absorption, Projectivity, and Edge Stability for General and Minimal Taylor Algebras

This module proves:
- `thm_real_abs_stable` (Theorem C.15): for a finite idempotent Taylor algebra `𝒜` and `a ∈ A`,
  if `{a}` does not absorb `𝒜` yet absorbs every proper subalgebra containing `a`, then either
  `𝒜` has a nontrivial abelian quotient or `𝒜` has a nonempty projective subuniverse avoiding `a`;
- `thm_abs_stable` (Theorem 5.20): every absorbing set of a minimal Taylor algebra is stable under
  semilattice and abelian edges, and for singletons `{b}` stability under semilattice and abelian
  edges is equivalent to `{b}` absorbing `𝒜`.

Lemma C.14 (`lem_symmetric_ternary_relation_and_strong_projectivity`) is re-exported via
`Section5SymRel`.
-/

namespace Papers.arxiv_2104_11808

universe u v

public section

/-! ### Theorem C.15 (`thm:real_abs_stable`) -/

private theorem absorbsAny_trans_restrict {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    {B C : Set A} (hCB : C ⊆ B) (hB : 𝒜.IsSubuniverse B)
    (hBabs : 𝒜.AbsorbsAny B)
    (hCabs : (𝒜.restrict B hB).AbsorbsAny {x : B | x.1 ∈ C}) :
    𝒜.AbsorbsAny C := by
  obtain ⟨_, q, t, ht_mem, ht_abs⟩ := hBabs
  obtain ⟨hCsubB, p, sB, hsB_clo, hsB_abs⟩ := hCabs
  obtain ⟨s, hs_term, hs_eq⟩ := FinAlg.termOp_of_restrict hB (FinAlg.mem_clone_iff.mp hsB_clo)
  have hCsub : 𝒜.IsSubuniverse C := fun sym xs hxs => by
    have hm := hCsubB sym (fun i => ⟨xs i, hCB (hxs i)⟩) hxs
    exact hm
  refine ⟨hCsub, p * q, starComp s t, ?_⟩
  refine absorbsBy_trans hCB hCsub (FinAlg.mem_clone_iff.mpr hs_term) (fun a haB haC => ?_)
    ⟨ht_mem, ht_abs⟩
  have h1 := hs_eq (fun i => ⟨a i, haB i⟩)
  rw [← h1]
  exact hsB_abs (fun i => ⟨a i, haB i⟩) haC

private theorem isProjective_preimage_quotient {σ : AlgSignature.{u}} {A : Type v} {𝒜 : FinAlg σ A}
    (α : 𝒜.Congruence) {B : Set (Quotient α.toSetoid)}
    (hBproj : (𝒜.quotient α).IsProjective B) :
    𝒜.IsProjective {x : A | Quotient.mk α.toSetoid x ∈ B} := by
  intro n f hf
  obtain ⟨fQ, hfQ_term, hfQ_eq⟩ := (𝒜.quotientHom α).map_termOp (FinAlg.mem_clone_iff.mp hf)
  obtain ⟨i, hi⟩ := hBproj n fQ (FinAlg.mem_clone_iff.mpr hfQ_term)
  refine ⟨i, fun a ha => ?_⟩
  change Quotient.mk α.toSetoid (f a) ∈ B
  have h1 : Quotient.mk α.toSetoid (f a) = fQ (fun j => Quotient.mk α.toSetoid (a j)) := hfQ_eq a
  rw [h1]
  exact hi (fun j => Quotient.mk α.toSetoid (a j)) ha

/-- Simple-algebra core of Theorem C.15 (`thm:real_abs_stable`). -/
private theorem thm_real_abs_stable_simple {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hT : 𝒜.IsTaylor) (hsimp : 𝒜.IsSimple)
    {a : A} (hnot : ¬ 𝒜.AbsorbsAny {a})
    (hproper : ∀ (C : Set A) (hC : 𝒜.IsSubuniverse C), C ≠ Set.univ → a ∈ C →
      (𝒜.restrict C hC).AbsorbsAny {x : C | x.1 = a}) :
    𝒜.IsAbelian ∨ ∃ B : Set A, B.Nonempty ∧ 𝒜.IsProjective B ∧ a ∉ B := by
  classical
  have : Fintype A := Fintype.ofFinite A
  -- Step 1: If any proper subdirect `S ≤_sd 𝒜²` has `a ∈ leftCenter S`, we get a projective `B`.
  by_cases hlc_bad : ∃ S : Set (A × A), (𝒜.prod 𝒜).IsSubuniverse S ∧ IsSubdirect₂ S ∧
      S ≠ Set.univ ∧ a ∈ leftCenter S
  · obtain ⟨S, hSsub, hSsd, hSprop, haLC⟩ := hlc_bad
    rcases cor_ATvariation hid hT hSsub hSsd with ⟨B, hBnt, hBproj, hB2⟩ | hLCabs
    · right
      refine ⟨B, hBnt.1, hBproj, fun haB => hnot ?_⟩
      exact absorbsAny_trans_restrict (fun x hx => hx.symm ▸ haB) hB2.1 ⟨hB2.1, 2, hB2.2⟩
        (hproper B hB2.1 hBnt.2 haB)
    · exfalso
      have hLCprop : leftCenter S ≠ Set.univ := fun hall => hSprop (by
        ext ⟨x, y⟩; simp only [Set.mem_univ, iff_true]
        exact (hall ▸ Set.mem_univ x : x ∈ leftCenter S) y)
      exact hnot (absorbsAny_trans_restrict (fun x hx => hx.symm ▸ haLC)
        hLCabs.1 hLCabs (hproper (leftCenter S) hLCabs.1 hLCprop haLC))
  · push Not at hlc_bad
    -- Helper: any subdirect `S ≤_sd 𝒜²` with `a ∈ leftCenter S` equals `Set.univ`.
    have hlc_full : ∀ S : Set (A × A), (𝒜.prod 𝒜).IsSubuniverse S → IsSubdirect₂ S →
        a ∈ leftCenter S → S = Set.univ := fun S hSsub hSsd haLC => by
      by_contra hne; exact hlc_bad S hSsub hSsd hne haLC
    -- Step 2: Build a symmetric `{a}`-essential subuniverse `R ≤ 𝒜^ℕ`.
    let IsSymEss : Set (ℕ → A) → Prop := fun R =>
      (𝒜.pow ℕ).IsSubuniverse R ∧
      (∀ (π : Equiv.Perm ℕ) (u : ℕ → A), u ∈ R → u ∘ π ∈ R) ∧
      (fun _ : ℕ => a) ∉ R ∧
      (∃ b : A, Function.update (fun _ : ℕ => a) 0 b ∈ R)
    have hex_R0 : ∃ R : Set (ℕ → A), IsSymEss R := by
      -- For every `m ≥ 1`, `prop_abs_blockers` at arity `n = m * |A| + 1` yields a `b` appearing
      -- at least `m` times.
      have hsing_sub : 𝒜.IsSubuniverse ({a} : Set A) := fun s xs hxs => by
        have : xs = fun _ => a := funext hxs; rw [this, hid s a]; rfl
      have hfreq : ∀ m : ℕ, ∃ b : A, ∃ (n : ℕ) (Rn : Set (Fin n → A)),
          𝒜.IsSubpower Rn ∧ (fun _ : Fin n => a) ∉ Rn ∧
          ∃ φ : Fin m ↪ Fin n, ∀ j : Fin m, Function.update (fun _ => a) (φ j) b ∈ Rn := by
        intro m
        let n := m * Fintype.card A + 1
        have hn : 0 < n := Nat.succ_pos _
        have hnot_n : ¬ 𝒜.Absorbs n {a} := fun h => hnot ⟨hsing_sub, n, h.2⟩
        rw [prop_abs_blockers hsing_sub hn] at hnot_n
        push Not at hnot_n
        obtain ⟨gen, hgen, hdisj⟩ := hnot_n
        let Rn := (𝒜.pow (Fin n)).Sg (Set.range gen)
        have hRnsub : 𝒜.IsSubpower Rn := (𝒜.pow (Fin n)).sg_isSubuniverse _
        have ha_not : (fun _ : Fin n => a) ∉ Rn := fun haR =>
          Set.not_nonempty_iff_eq_empty.mpr hdisj ⟨fun _ => a, haR, fun _ => rfl⟩
        -- Each `gen i` equals `Function.update (fun _ => a) i (gen i i)`!
        have hupd : ∀ i : Fin n, Function.update (fun _ => a) i (gen i i) ∈ Rn := fun i => by
          have hmem : gen i ∈ Rn := (𝒜.pow (Fin n)).subset_sg _ ⟨i, rfl⟩
          convert hmem using 1; funext j
          by_cases hji : j = i
          · subst hji; simp
          · rw [Function.update_of_ne hji]; exact (hgen i j (Ne.symm hji)).symm
        -- By pigeonhole on `i ↦ gen i i`, some `b : A` occurs `≥ m` times!
        have hex_b : ∃ b : A, m ≤ (Finset.univ.filter fun i : Fin n => gen i i = b).card := by
          by_contra hall; push Not at hall
          have hsum : ∑ b : A, (Finset.univ.filter fun i : Fin n => gen i i = b).card = n := by
            rw [← Finset.card_biUnion]
            · have hunion : Finset.univ.biUnion
                  (fun b : A => Finset.univ.filter fun i : Fin n => gen i i = b) = Finset.univ := by
                ext i; simp
              rw [hunion, Finset.card_univ, Fintype.card_fin]
            · intro b₁ _ b₂ _ hne
              exact Finset.disjoint_filter.mpr fun i _ h1 h2 => hne (h1.symm.trans h2)
          have hlt : ∑ b : A, (Finset.univ.filter fun i : Fin n => gen i i = b).card ≤
              ∑ _b : A, m := Finset.sum_le_sum fun b _ => Nat.le_of_lt (hall b)
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, hsum] at hlt
          dsimp only [n] at hlt; omega
        obtain ⟨b, hbcard⟩ := hex_b
        let F := Finset.univ.filter fun i : Fin n => gen i i = b
        have heq := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
        let φ : Fin m ↪ Fin n :=
          { toFun := fun j => (heq ⟨j.1, lt_of_lt_of_le j.2 hbcard⟩).1
            inj' := fun j₁ j₂ h => Fin.ext (by
              have h1 : heq ⟨j₁.1, _⟩ = heq ⟨j₂.1, _⟩ := Subtype.ext h
              exact congrArg (fun x : Fin F.card => x.1) (heq.injective h1)) }
        refine ⟨b, n, Rn, hRnsub, ha_not, φ, fun j => ?_⟩
        have hmemF : φ j ∈ F := (heq ⟨j.1, lt_of_lt_of_le j.2 hbcard⟩).2
        have hgb : gen (φ j) (φ j) = b := (Finset.mem_filter.mp hmemF).2
        rw [← hgb]; exact hupd (φ j)
      -- Since `A` is finite, some `b₀ : A` works for arbitrarily large `m`!
      choose bOf hbOf using hfreq
      have hex_b0 : ∃ b₀ : A, ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ bOf m = b₀ := by
        by_contra hall; push Not at hall
        choose Mof hMof using hall
        let Mmax : ℕ := Finset.univ.sup Mof
        have hge : Mof (bOf Mmax) ≤ Mmax := Finset.le_sup (Finset.mem_univ (bOf Mmax))
        exact hMof (bOf Mmax) Mmax hge rfl
      obtain ⟨b₀, hb₀⟩ := hex_b0
      let gens : Set (ℕ → A) := {u | ∃ k : ℕ, u = Function.update (fun _ => a) k b₀}
      let R₀ : Set (ℕ → A) := (𝒜.pow ℕ).Sg gens
      refine ⟨R₀, (𝒜.pow ℕ).sg_isSubuniverse gens, fun π u hu => ?_, fun haR₀ => ?_,
        ⟨b₀, (𝒜.pow ℕ).subset_sg gens ⟨0, rfl⟩⟩⟩
      · have hsub_π : (𝒜.pow ℕ).IsSubuniverse {v | v ∘ π ∈ R₀} := fun s vs hvs =>
          ((𝒜.pow ℕ).sg_isSubuniverse gens) s (fun r => vs r ∘ π) hvs
        refine (𝒜.pow ℕ).sg_min hsub_π ?_ hu
        rintro _ ⟨k, rfl⟩
        have hmem : Function.update (fun _ => a) (π.symm k) b₀ ∈ R₀ :=
          (𝒜.pow ℕ).subset_sg gens ⟨π.symm k, rfl⟩
        change (Function.update (fun _ => a) k b₀) ∘ π ∈ R₀
        convert hmem using 1; funext m
        by_cases h : π m = k
        · have hm : m = π.symm k := (π.eq_symm_apply.mpr h)
          simp [hm]
        · have hm : m ≠ π.symm k := fun hm => h (by rw [hm, π.apply_symm_apply])
          simp [Function.update_of_ne h, Function.update_of_ne hm]
      · -- `(fun _ => a) ∈ R₀` ⇒ some finitary term op applied to finitely many generators gives
        -- `(fun _ => a)`, contradicting `hb₀`!
        let P : Set (ℕ → A) := {u | ∃ (r : ℕ) (t : (Fin r → A) → A) (ks : Fin r → ℕ),
          𝒜.TermOp r t ∧ ∀ m : ℕ, u m = t (fun j => Function.update (fun _ => a) (ks j) b₀ m)}
        have hPsub : (𝒜.pow ℕ).IsSubuniverse P := by
          intro s us hus
          choose rs ts ks hts hus_eq using hus
          let idx := Fintype.equivFin (Σ i : Fin (σ.arity s), Fin (rs i))
          let rTot := Fintype.card (Σ i : Fin (σ.arity s), Fin (rs i))
          have hrTot_pos : 0 < rTot :=
            Fintype.card_pos_iff.mpr ⟨⟨⟨0, σ.arity_pos s⟩, ⟨0, (hts _).arity_pos⟩⟩⟩
          let f_i : ∀ i : Fin (σ.arity s), (Fin rTot → A) → A :=
            fun i x => ts i (fun j => x (idx ⟨i, j⟩))
          have hf_i : ∀ i, 𝒜.TermOp rTot (f_i i) := fun i =>
            FinAlg.mem_clone_iff.mp (𝒜.clone.minor (hts i).arity_pos hrTot_pos
              (FinAlg.mem_clone_iff.mpr (hts i)) (fun j => idx ⟨i, j⟩))
          refine ⟨rTot, fun x => 𝒜.interp s (fun i => f_i i x),
            fun l => ks (idx.symm l).1 (idx.symm l).2,
            FinAlg.TermOp.comp s hrTot_pos hf_i, fun m => ?_⟩
          change 𝒜.interp s (fun i => us i m) = _
          congr 1; funext i; rw [hus_eq i m]
          dsimp only [f_i]; congr 1; funext j; rw [idx.symm_apply_apply]
        have hPgen : gens ⊆ P := by
          rintro _ ⟨k, rfl⟩
          exact ⟨1, fun x => x 0, fun _ => k, FinAlg.TermOp.proj 0, fun _ => rfl⟩
        obtain ⟨r, t, ks, ht_term, ha_eq⟩ := (𝒜.pow ℕ).sg_min hPsub hPgen haR₀
        let Sk : Finset ℕ := Finset.univ.image ks
        obtain ⟨m, hmge, hbm⟩ := hb₀ Sk.card
        obtain ⟨n, Rn, hRnsub, ha_notRn, φ, hφ⟩ := hbOf m
        rw [hbm] at hφ
        let eSk : Sk ≃ Fin Sk.card := Fintype.equivFinOfCardEq (Fintype.card_coe Sk)
        let ψ : Sk ↪ Fin n :=
          { toFun := fun u => φ ⟨(eSk u).1, lt_of_lt_of_le (eSk u).2 hmge⟩
            inj' := fun u₁ u₂ h => eSk.injective (Fin.ext
              (congrArg (fun x : Fin m => x.1) (φ.injective h))) }
        let gs : Fin r → Fin n → A := fun j =>
          Function.update (fun _ => a) (ψ ⟨ks j, Finset.mem_image_of_mem ks (Finset.mem_univ j)⟩) b₀
        have hgs : ∀ j, gs j ∈ Rn := fun j => hφ _
        have hres := hRnsub.isPolymorphism_termOp ht_term gs hgs
        apply ha_notRn
        convert hres using 1
        funext ℓ
        by_cases hℓ : ∃ u : Sk, ψ u = ℓ
        · obtain ⟨u, rfl⟩ := hℓ
          change (fun _ : ℕ => a) u.1 = t (fun j => gs j (ψ u))
          rw [ha_eq u.1]; congr 1; funext j
          dsimp only [gs]
          by_cases hj : ks j = u.1
          · simp [hj]
          · have hne : ψ u ≠ ψ ⟨ks j, Finset.mem_image_of_mem ks (Finset.mem_univ j)⟩ :=
              fun he => hj (congrArg Subtype.val (ψ.injective he)).symm
            have hne' : u.1 ≠ ks j := Ne.symm hj
            simp [Function.update_of_ne hne, Function.update_of_ne hne']
        · push Not at hℓ
          have hall_a : (fun j : Fin r => gs j ℓ) = fun _ => a := funext fun j =>
            Function.update_of_ne (Ne.symm (hℓ _)) _ _
          rw [hall_a, ht_term.idempotent hid a]
    -- Step 3: Pick a symmetric `{a}`-essential `R` maximizing `|B(R)|`.
    let BR : Set (ℕ → A) → Set A := fun R => {b : A | Function.update (fun _ : ℕ => a) 0 b ∈ R}
    let Cand : Finset ℕ := (Finset.range (Fintype.card A + 1)).filter fun k : ℕ =>
      ∃ R : Set (ℕ → A), IsSymEss R ∧ (Finset.univ.filter (· ∈ BR R)).card = k
    have hcard_lt : ∀ S0 : Set A,
        (Finset.univ.filter (· ∈ S0)).card ∈ Finset.range (Fintype.card A + 1) := fun S0 =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_filter_le Finset.univ _).trans (by simp)))
    have hCand_ne : Cand.Nonempty := by
      obtain ⟨R₀, hR₀⟩ := hex_R0
      exact ⟨(Finset.univ.filter (· ∈ BR R₀)).card,
        Finset.mem_filter.mpr ⟨hcard_lt (BR R₀), R₀, hR₀, rfl⟩⟩
    obtain ⟨kmax, hkmax_mem, hkmax_ge⟩ := Finset.exists_max_image Cand id hCand_ne
    obtain ⟨R, ⟨hRsub, hRsym, haR, hbR⟩, hBRcard⟩ := (Finset.mem_filter.mp hkmax_mem).2
    let B : Set A := BR R
    have hBne : B.Nonempty := hbR
    have haB : a ∉ B := fun ha' => haR (by
      have : Function.update (fun _ : ℕ => a) 0 a = fun _ => a := by
        funext m; by_cases h : m = 0 <;> simp [h]
      rwa [← this])
    have hBmax : ∀ R' : Set (ℕ → A), IsSymEss R' → B ⊆ BR R' → BR R' = B := by
      intro R' hR' hsub
      have hsub_fin : Finset.univ.filter (· ∈ B) ⊆ Finset.univ.filter (· ∈ BR R') :=
        fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp hx).2⟩
      have hle : (Finset.univ.filter (· ∈ BR R')).card ≤ (Finset.univ.filter (· ∈ B)).card := by
        rw [hBRcard]
        exact hkmax_ge _ (Finset.mem_filter.mpr ⟨hcard_lt (BR R'), R', hR', rfl⟩)
      have heq := Finset.eq_of_subset_of_card_le hsub_fin hle
      ext x
      have := Finset.ext_iff.mp heq x
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this.symm
    -- Step 4: Every `b ∈ B` satisfies `Sg_𝒜(a, b) = Set.univ`.
    have hsg_ab : ∀ b ∈ B, 𝒜.sgPair a b = Set.univ := by
      intro b hbB
      by_contra hprop
      obtain ⟨_, k, tC, htC_clo, htC_abs⟩ :=
        hproper (𝒜.sgPair a b) (𝒜.sg_isSubuniverse {a, b}) hprop (𝒜.left_mem_sgPair a b)
      obtain ⟨t, ht_term, ht_eq⟩ := FinAlg.termOp_of_restrict (𝒜.sg_isSubuniverse {a, b})
        (FinAlg.mem_clone_iff.mp htC_clo)
      have hupd_k : ∀ j : Fin k, Function.update (fun _ : ℕ => a) j.1 b ∈ R := fun j => by
        let sw : Equiv.Perm ℕ := Equiv.swap 0 j.1
        have h1 := hRsym sw _ hbB
        convert h1 using 1; funext m
        by_cases hmj : m = j.1
        · subst hmj; simp [sw]
        · have hne0 : sw m ≠ 0 := by
            intro h0
            have h1 : m = sw.symm 0 := sw.eq_symm_apply.mpr h0
            have h2 : sw.symm 0 = j.1 := by simp [sw]
            exact hmj (h1.trans h2)
          simp [Function.update_of_ne hmj, Function.update_of_ne hne0]
      have hres := hRsub.termOp (FinAlg.termOp_pow_of_termOp ℕ ht_term)
        (x := fun j : Fin k => Function.update (fun _ : ℕ => a) j.1 b) hupd_k
      apply haR
      convert hres using 1
      funext m
      change a = t (fun j : Fin k => Function.update (fun _ : ℕ => a) j.1 b m)
      by_cases hmk : m < k
      · let xC : Fin k → 𝒜.sgPair a b := fun j =>
          if j.1 = m then ⟨b, 𝒜.right_mem_sgPair a b⟩ else ⟨a, 𝒜.left_mem_sgPair a b⟩
        have hxC : (fun j : Fin k => (xC j).1) =
            fun j : Fin k => Function.update (fun _ : ℕ => a) j.1 b m := by
          funext j; dsimp only [xC]
          by_cases h : m = j.1
          · simp [h]
          · have h' : j.1 ≠ m := Ne.symm h
            simp [h', Function.update_of_ne h]
        rw [← hxC, ← ht_eq xC]
        exact (htC_abs xC fun i j hij => by
          by_cases him : i.1 = m
          · right; dsimp only [xC]
            have hjm : j.1 ≠ m := fun h => hij (Fin.ext (him.trans h.symm))
            simp [hjm]
          · left; dsimp only [xC]; simp [him]).symm
      · have hall_a : (fun j : Fin k => Function.update (fun _ : ℕ => a) j.1 b m) = fun _ => a :=
          funext fun j => Function.update_of_ne (by have := j.2; omega) _ _
        rw [hall_a, ht_term.idempotent hid a]
    -- Helper: pad any `k`-tuple `x : Fin k → A` with `a`'s on `m ≥ k`.
    let pad : ∀ {k : ℕ}, (Fin k → A) → (ℕ → A) := fun {k} x m =>
      if h : m < k then x ⟨m, h⟩ else a
    let Rk : ∀ k : ℕ, Set (Fin k → A) := fun k => {x | pad x ∈ R}
    have hRk_sub : ∀ k : ℕ, 𝒜.IsSubpower (Rk k) := by
      intro k s xs hxs
      have hm := hRsub s (fun r => pad (xs r)) hxs
      change pad (fun i => 𝒜.interp s (fun r => xs r i)) ∈ R
      convert hm using 1
      funext m
      change (if h : m < k then 𝒜.interp s (fun r => xs r ⟨m, h⟩) else a) =
        𝒜.interp s (fun r => if h : m < k then xs r ⟨m, h⟩ else a)
      by_cases hmk : m < k
      · simp [hmk]
      · simp [hmk, hid s a]
    have hRk_sym : ∀ (k : ℕ) (σp : Equiv.Perm (Fin k)) (x : Fin k → A),
        x ∈ Rk k → x ∘ σp ∈ Rk k := by
      intro k σp x hx
      let π : Equiv.Perm ℕ :=
        { toFun := fun m => if h : m < k then (σp ⟨m, h⟩).1 else m
          invFun := fun m => if h : m < k then (σp.symm ⟨m, h⟩).1 else m
          left_inv := fun m => by
            by_cases h : m < k
            · simp [h, (σp ⟨m, h⟩).2]
            · simp [h]
          right_inv := fun m => by
            by_cases h : m < k
            · simp [h, (σp.symm ⟨m, h⟩).2]
            · simp [h] }
      have h1 := hRsym π (pad x) hx
      change pad (x ∘ σp) ∈ R
      convert h1 using 1; funext m
      by_cases h : m < k
      · simp [pad, π, h, (σp ⟨m, h⟩).2]
      · simp [pad, π, h]
    -- Helper: fixing first `k` coords to `c : Fin k → A` yields a symmetric subuniverse of `𝒜^ℕ`.
    let fixHead : ∀ {k : ℕ}, (Fin k → A) → Set (ℕ → A) := fun {k} c =>
      {u | (fun m => if h : m < k then c ⟨m, h⟩ else u (m - k)) ∈ R}
    have hfixHead_sub : ∀ {k : ℕ} (c : Fin k → A), (𝒜.pow ℕ).IsSubuniverse (fixHead c) := by
      intro k c s us hus
      have hm := hRsub s (fun r m => if h : m < k then c ⟨m, h⟩ else us r (m - k)) hus
      change (fun m => if h : m < k then c ⟨m, h⟩ else 𝒜.interp s (fun r => us r (m - k))) ∈ R
      convert hm using 1; funext m
      change (if h : m < k then c ⟨m, h⟩ else 𝒜.interp s (fun r => us r (m - k))) =
        𝒜.interp s (fun r => if h : m < k then c ⟨m, h⟩ else us r (m - k))
      by_cases h : m < k
      · simp [h, hid s (c ⟨m, h⟩)]
      · simp [h]
    have hfixHead_sym : ∀ {k : ℕ} (c : Fin k → A) (π : Equiv.Perm ℕ) (u : ℕ → A),
        u ∈ fixHead c → u ∘ π ∈ fixHead c := by
      intro k c π u hu
      let π' : Equiv.Perm ℕ :=
        { toFun := fun m => if m < k then m else k + π (m - k)
          invFun := fun m => if m < k then m else k + π.symm (m - k)
          left_inv := fun m => by
            by_cases h : m < k
            · simp [h]
            · have h2 : ¬ (k + π (m - k) < k) := by omega
              have hkm : k + (m - k) = m := by omega
              simp [h, h2, hkm]
          right_inv := fun m => by
            by_cases h : m < k
            · simp [h]
            · have h2 : ¬ (k + π.symm (m - k) < k) := by omega
              have hkm : k + (m - k) = m := by omega
              simp [h, h2, hkm] }
      have h1 := hRsym π' _ hu
      change (fun m => if h : m < k then c ⟨m, h⟩ else (u ∘ π) (m - k)) ∈ R
      convert h1 using 1; funext m
      by_cases h : m < k
      · simp [π', h]
      · have h2 : ¬ (k + π (m - k) < k) := by omega
        simp [π', h, h2]
    -- Step 5: Binary relation `S(x, y) := ![x, y] ∈ Rk 2` is symmetric and subdirect.
    let S : Set (A × A) := {p | ![p.1, p.2] ∈ Rk 2}
    have hSsub : (𝒜.prod 𝒜).IsSubuniverse S := fun s ps hps => by
      have hm := hRk_sub 2 s (fun r => ![(ps r).1, (ps r).2]) hps
      change ![𝒜.interp s (fun r => (ps r).1), 𝒜.interp s (fun r => (ps r).2)] ∈ Rk 2
      convert hm using 1; ext i; fin_cases i <;> rfl
    have hSsym : ∀ x y : A, (x, y) ∈ S → (y, x) ∈ S := fun x y hxy => by
      have h1 := hRk_sym 2 (Equiv.swap 0 1) ![x, y] hxy
      change ![y, x] ∈ Rk 2
      convert h1 using 1; ext i; fin_cases i <;> rfl
    have hS_a_iff : ∀ y : A, (a, y) ∈ S ↔ y ∈ B := fun y => by
      have h1 : pad ![y, a] = Function.update (fun _ => a) 0 y := by
        funext m; by_cases h0 : m = 0
        · subst h0; simp [pad]
        · by_cases h1 : m = 1
          · subst h1; simp [pad]
          · have h2 : ¬ m < 2 := by omega
            simp [pad, h2, Function.update_of_ne h0]
      constructor
      · intro h
        change Function.update (fun _ => a) 0 y ∈ R
        exact h1 ▸ hSsym a y h
      · intro h
        exact hSsym y a (show pad ![y, a] ∈ R from h1.symm ▸ h)
    have hSsd : IsSubdirect₂ S := by
      obtain ⟨b₀, hb₀B⟩ := hBne
      have hproj1 : {x : A | ∃ y : A, (x, y) ∈ S} = Set.univ := by
        have hsub : 𝒜.IsSubuniverse {x : A | ∃ y : A, (x, y) ∈ S} := fun s xs hxs => by
          choose ys hys using hxs
          exact ⟨𝒜.interp s ys, hSsub s (fun r => (xs r, ys r)) hys⟩
        have hgen : ({a, b₀} : Set A) ⊆ {x : A | ∃ y : A, (x, y) ∈ S} := by
          rintro z (hz | hz)
          · rw [hz]; exact ⟨b₀, (hS_a_iff b₀).mpr hb₀B⟩
          · rw [hz]; exact ⟨a, hSsym a b₀ ((hS_a_iff b₀).mpr hb₀B)⟩
        exact Set.Subset.antisymm (Set.subset_univ _)
          (fun x _ => 𝒜.sg_min hsub hgen
            (show x ∈ 𝒜.sgPair a b₀ from hsg_ab b₀ hb₀B ▸ Set.mem_univ x))
      exact ⟨fun x => show x ∈ {x : A | ∃ y : A, (x, y) ∈ S} from hproj1 ▸ Set.mem_univ x,
        fun y => by
          obtain ⟨x, hx⟩ : y ∈ {x : A | ∃ y : A, (x, y) ∈ S} := hproj1 ▸ Set.mem_univ y
          exact ⟨x, hSsym y x hx⟩⟩
    -- Step 6: `T := Rk 3` has full binary projections!
    have hT_full : ∀ i j : Fin 3, i ≠ j → ∀ x y : A, ∃ t ∈ Rk 3, t i = x ∧ t j = y := by
      have h01 : ∀ x y : A, ∃ t ∈ Rk 3, t 0 = x ∧ t 1 = y := by
        let Q : Set (A × A) := {p | ∃ z : A, ![p.1, p.2, z] ∈ Rk 3}
        have hQsub : (𝒜.prod 𝒜).IsSubuniverse Q := fun s ps hps => by
          choose zs hzs using hps
          refine ⟨𝒜.interp s zs, ?_⟩
          have hm := hRk_sub 3 s (fun r => ![(ps r).1, (ps r).2, zs r]) hzs
          convert hm using 1; ext k; fin_cases k <;> rfl
        obtain ⟨b₀, hb₀B⟩ := hBne
        have hpad3 : pad ![b₀, a, a] = Function.update (fun _ => a) 0 b₀ := by
          funext m; by_cases h0 : m = 0
          · subst h0; simp [pad]
          · by_cases h1 : m = 1
            · subst h1; simp [pad]
            · by_cases h2 : m = 2
              · subst h2; simp [pad]
              · have h3 : ¬ m < 3 := by omega
                simp [pad, h3, Function.update_of_ne h0]
        have hbaa3 : ![b₀, a, a] ∈ Rk 3 := show pad ![b₀, a, a] ∈ R from hpad3.symm ▸ hb₀B
        have haaQ : (a, a) ∈ Q := ⟨b₀, by
          have h1 := hRk_sym 3 (Equiv.swap 0 2) ![b₀, a, a] hbaa3
          change ![a, a, b₀] ∈ Rk 3
          convert h1 using 1; ext k; fin_cases k <;> rfl⟩
        have habQ : (a, b₀) ∈ Q := ⟨a, by
          have h1 := hRk_sym 3 (Equiv.swap 0 1) ![b₀, a, a] hbaa3
          change ![a, b₀, a] ∈ Rk 3
          convert h1 using 1; ext k; fin_cases k <;> rfl⟩
        have hbaQ : (b₀, a) ∈ Q := ⟨a, hbaa3⟩
        have haLC : a ∈ leftCenter Q := fun y => by
          have hsub : 𝒜.IsSubuniverse {z | (a, z) ∈ Q} := fun s zs hzs => by
            have hm := hQsub s (fun r => (a, zs r)) hzs
            change (𝒜.interp s (fun _ => a), 𝒜.interp s zs) ∈ Q at hm
            rwa [hid s a] at hm
          exact 𝒜.sg_min hsub (by
            rintro z (hz | hz)
            · rw [hz]; exact haaQ
            · rw [hz]; exact habQ) (show y ∈ 𝒜.sgPair a b₀ from hsg_ab b₀ hb₀B ▸ Set.mem_univ y)
        have hQsd : IsSubdirect₂ Q := ⟨fun x => by
          have hsub : 𝒜.IsSubuniverse {z | (z, a) ∈ Q} := fun s zs hzs => by
            have hm := hQsub s (fun r => (zs r, a)) hzs
            change (𝒜.interp s zs, 𝒜.interp s (fun _ => a)) ∈ Q at hm
            rwa [hid s a] at hm
          exact ⟨a, 𝒜.sg_min hsub (by
            rintro z (hz | hz)
            · rw [hz]; exact haaQ
            · rw [hz]; exact hbaQ) (show x ∈ 𝒜.sgPair a b₀ from hsg_ab b₀ hb₀B ▸ Set.mem_univ x)⟩,
          fun y => ⟨a, haLC y⟩⟩
        have hQuniv : Q = Set.univ := hlc_full Q hQsub hQsd haLC
        intro x y
        obtain ⟨z, hz⟩ : (x, y) ∈ Q := hQuniv ▸ Set.mem_univ (x, y)
        exact ⟨![x, y, z], hz, rfl, rfl⟩
      intro i j hij x y
      obtain ⟨t, ht, ht0, ht1⟩ := h01 x y
      -- Build a permutation `σp : Equiv.Perm (Fin 3)` sending `i ↦ 0` and `j ↦ 1`!
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact ⟨t, ht, ht0, ht1⟩
      · exact ⟨t ∘ Equiv.swap 1 2, hRk_sym 3 _ t ht, ht0, ht1⟩
      · exact ⟨t ∘ Equiv.swap 0 1, hRk_sym 3 _ t ht, ht0, ht1⟩
      · exact (hij rfl).elim
      · exact ⟨t ∘ Equiv.swap 1 2 ∘ Equiv.swap 0 1,
          hRk_sym 3 (Equiv.swap 0 1) _ (hRk_sym 3 (Equiv.swap 1 2) t ht), ht0, ht1⟩
      · exact ⟨t ∘ Equiv.swap 0 1 ∘ Equiv.swap 1 2,
          hRk_sym 3 (Equiv.swap 1 2) _ (hRk_sym 3 (Equiv.swap 0 1) t ht), ht0, ht1⟩
      · exact ⟨t ∘ Equiv.swap 0 2, hRk_sym 3 _ t ht, ht0, ht1⟩
      · exact (hij rfl).elim
    -- Step 7: Fix coord 0 of `R` to `B + S` and project to get `R'` with `B(R') = B + S + S`.
    let BS : Set A := setImage B S
    let R' : Set (ℕ → A) := {u | ∃ c ∈ BS, (fun m => if m = 0 then c else u (m - 1)) ∈ R}
    have hBsub : 𝒜.IsSubuniverse B := fun s bs hbs => by
      have hm := hRsub s (fun r => Function.update (fun _ => a) 0 (bs r)) hbs
      change Function.update (fun _ => a) 0 (𝒜.interp s bs) ∈ R
      convert hm using 1; funext m
      change Function.update (fun _ => a) 0 (𝒜.interp s bs) m =
        𝒜.interp s (fun r => Function.update (fun _ => a) 0 (bs r) m)
      by_cases h0 : m = 0
      · subst h0; simp
      · simp [Function.update_of_ne h0, hid s a]
    have hBSsub : 𝒜.IsSubuniverse BS := isSubuniverse_setImage hBsub hSsub
    have hR'sub : (𝒜.pow ℕ).IsSubuniverse R' := fun s us hus => by
      choose cs hcs hcu using hus
      refine ⟨𝒜.interp s cs, hBSsub s cs hcs, ?_⟩
      have hm := hRsub s (fun r m => if m = 0 then cs r else us r (m - 1)) hcu
      change (fun m => if m = 0 then 𝒜.interp s cs else 𝒜.interp s (fun r => us r (m - 1))) ∈ R
      convert hm using 1; funext m
      change (if m = 0 then 𝒜.interp s cs else 𝒜.interp s (fun r => us r (m - 1))) =
        𝒜.interp s (fun r => if m = 0 then cs r else us r (m - 1))
      by_cases h0 : m = 0 <;> simp [h0]
    have hR'sym : ∀ (π : Equiv.Perm ℕ) (u : ℕ → A), u ∈ R' → u ∘ π ∈ R' := by
      intro π u ⟨c, hcBS, hcu⟩
      refine ⟨c, hcBS, ?_⟩
      let π' : Equiv.Perm ℕ :=
        { toFun := fun m => if m = 0 then 0 else π (m - 1) + 1
          invFun := fun m => if m = 0 then 0 else π.symm (m - 1) + 1
          left_inv := fun m => by
            cases m with
            | zero => rfl
            | succ k => simp
          right_inv := fun m => by
            cases m with
            | zero => rfl
            | succ k => simp }
      have h1 := hRsym π' _ hcu
      convert h1 using 1; funext m
      cases m with
      | zero => simp [π']
      | succ k => simp [π']
    have hBR'_eq : BR R' = setImage BS S := by
      ext y; constructor
      · rintro ⟨c, hcBS, hcy⟩
        refine ⟨c, hcBS, ?_⟩
        change pad ![c, y] ∈ R
        convert hcy using 1; funext m
        cases m with
        | zero => simp [pad]
        | succ k =>
          cases k with
          | zero => simp [pad]
          | succ k' => simp [pad]
      · rintro ⟨c, hcBS, hcy⟩
        refine ⟨c, hcBS, ?_⟩
        change (fun m => if m = 0 then c else Function.update (fun _ => a) 0 y (m - 1)) ∈ R
        have hcyR : pad ![c, y] ∈ R := hcy
        convert hcyR using 1; funext m
        cases m with
        | zero => simp [pad]
        | succ k =>
          cases k with
          | zero => simp [pad]
          | succ k' => simp [pad]
    have hB_le_BR' : B ⊆ BR R' := by
      intro b hbB
      rw [hBR'_eq]
      obtain ⟨y, hby⟩ := hSsd.1 b
      exact ⟨y, ⟨b, hbB, hby⟩, hSsym b y hby⟩
    by_cases haBR' : a ∈ BR R'
    · -- Case 2: `a ∈ B + S + S` ⇒ `∃ (b₁, b₂) ∈ (B × B) ∩ S` ⇒ `Rk n = {x | ∃ i, x i ∈ B}`!
      rw [hBR'_eq] at haBR'
      obtain ⟨u, ⟨b₁, hb₁B, hb₁uS⟩, huaS⟩ := haBR'
      have huB : u ∈ B := (hS_a_iff u).mp (hSsym u a huaS)
      -- Show `∀ x, (x, u) ∈ S`, then `∀ b ∈ B, ∀ y, (b, y) ∈ S`.
      have hAuS : ∀ x : A, (x, u) ∈ S := fun x => by
        have hsub : 𝒜.IsSubuniverse {z | (z, u) ∈ S} := fun s zs hzs => by
          have hm := hSsub s (fun r => (zs r, u)) hzs
          change (𝒜.interp s zs, 𝒜.interp s (fun _ => u)) ∈ S at hm
          rwa [hid s u] at hm
        exact 𝒜.sg_min hsub (by
          rintro z (hz | hz)
          · rw [hz]; exact (hS_a_iff u).mpr huB
          · rw [hz]; exact hb₁uS) (show x ∈ 𝒜.sgPair a b₁ from hsg_ab b₁ hb₁B ▸ Set.mem_univ x)
      have hBAS : ∀ b ∈ B, ∀ y : A, (b, y) ∈ S := fun b hbB y => by
        have hsub : 𝒜.IsSubuniverse {z | (b, z) ∈ S} := fun s zs hzs => by
          have hm := hSsub s (fun r => (b, zs r)) hzs
          change (𝒜.interp s (fun _ => b), 𝒜.interp s zs) ∈ S at hm
          rwa [hid s b] at hm
        exact 𝒜.sg_min hsub (by
          rintro z (hz | hz)
          · rw [hz]; exact hSsym a b ((hS_a_iff b).mpr hbB)
          · rw [hz]; exact hAuS b) (show y ∈ 𝒜.sgPair a u from hsg_ab u huB ▸ Set.mem_univ y)
      have hS_eq_or : ∀ x y : A, (x, y) ∈ S ↔ x ∈ B ∨ y ∈ B := by
        intro x y; constructor
        · intro hxy
          by_contra hnotor; push Not at hnotor
          obtain ⟨hxB, hyB⟩ := hnotor
          let Rc := fixHead ![x]
          have haRc : (fun _ : ℕ => a) ∉ Rc := fun ha' => hxB (by
            have ha'R : (fun m => if h : m < 1 then (![x] : Fin 1 → A) ⟨m, h⟩ else a) ∈ R := ha'
            change Function.update (fun _ => a) 0 x ∈ R
            convert ha'R using 1; funext m; cases m <;> simp)
          have hB_le_Rc : B ⊆ BR Rc := fun b hbB => by
            have hxb : pad ![x, b] ∈ R := hSsym b x (hBAS b hbB x)
            change (fun m => if h : m < 1 then (![x] : Fin 1 → A) ⟨m, h⟩
              else Function.update (fun _ => a) 0 b (m - 1)) ∈ R
            convert hxb using 1; funext m
            cases m with
            | zero => simp [pad]
            | succ k => cases k <;> simp [pad]
          have hy_Rc : y ∈ BR Rc := by
            have hxyR : pad ![x, y] ∈ R := hxy
            change (fun m => if h : m < 1 then (![x] : Fin 1 → A) ⟨m, h⟩
              else Function.update (fun _ => a) 0 y (m - 1)) ∈ R
            convert hxyR using 1; funext m
            cases m with
            | zero => simp [pad]
            | succ k => cases k <;> simp [pad]
          have hRc_ess : IsSymEss Rc :=
            ⟨hfixHead_sub ![x], hfixHead_sym ![x], haRc, ⟨y, hy_Rc⟩⟩
          exact hyB ((hBmax Rc hRc_ess hB_le_Rc) ▸ hy_Rc)
        · rintro (hxB | hyB)
          · exact hBAS x hxB y
          · exact hSsym y x (hBAS y hyB x)
      -- Induct on `n` to prove `Rk n = {x : Fin n → A | ∃ i, x i ∈ B}`!
      have hRk_eq : ∀ n : ℕ, Rk n = {x : Fin n → A | ∃ i : Fin n, x i ∈ B} := by
        intro n
        induction n with
        | zero =>
          ext x
          have hxpad : pad x = fun _ => a := funext fun m => by simp [pad]
          simp [Rk, hxpad, haR]
        | succ k ih =>
          cases k with
          | zero =>
            ext x
            have hxpad : pad x = Function.update (fun _ => a) 0 (x 0) := by
              funext m; by_cases h0 : m = 0
              · subst h0; simp [pad]
              · have h1 : ¬ m < 1 := by omega
                simp [pad, h1, Function.update_of_ne h0]
            simp only [Rk, Set.mem_ofPred_eq, hxpad]
            exact ⟨fun h => ⟨0, h⟩, fun ⟨i, hi⟩ => by fin_cases i; exact hi⟩
          | succ m =>
            cases m with
            | zero =>
              ext x
              have hx2 : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
              constructor
              · intro hx
                rw [hx2] at hx
                rcases (hS_eq_or (x 0) (x 1)).mp hx with h0 | h1
                · exact ⟨0, h0⟩
                · exact ⟨1, h1⟩
              · rintro ⟨i, hi⟩
                rw [hx2]; apply (hS_eq_or (x 0) (x 1)).mpr
                fin_cases i
                · exact Or.inl hi
                · exact Or.inr hi
            | succ m' =>
              -- `k + 1 = m' + 3 ≥ 3`! First prove `{x | ∃ i, x i ∈ B} ⊆ Rk (m' + 3)`.
              have hsup : ∀ (x : Fin (m' + 3) → A), (∃ i, x i ∈ B) → x ∈ Rk (m' + 3) := by
                have hlast : ∀ (b : A), b ∈ B → ∀ (x : Fin (m' + 3) → A),
                    x ⟨m' + 2, by omega⟩ = b → x ∈ Rk (m' + 3) := by
                  intro b hbB x hxb
                  let U : Set (A × A) := {p | (fun i : Fin (m' + 3) =>
                    if i.1 = 0 then p.1 else if i.1 = 1 then p.2 else x i) ∈ Rk (m' + 3)}
                  have hUsub : (𝒜.prod 𝒜).IsSubuniverse U := fun s ps hps => by
                    have hm := hRk_sub (m' + 3) s (fun r i =>
                      if i.1 = 0 then (ps r).1 else if i.1 = 1 then (ps r).2 else x i) hps
                    change (fun i : Fin (m' + 3) => if i.1 = 0 then 𝒜.interp s (fun r => (ps r).1)
                      else if i.1 = 1 then 𝒜.interp s (fun r => (ps r).2) else x i) ∈ Rk (m' + 3)
                    convert hm using 1; funext i
                    by_cases h0 : i.1 = 0
                    · simp [h0]
                    · by_cases h1 : i.1 = 1
                      · simp [h1]
                      · simp [h0, h1, hid s (x i)]
                  have hdrop0 : ∀ y : A, (a, y) ∈ U := fun y => by
                    let x' : Fin (m' + 2) → A := fun i =>
                      if i.1 = 0 then y else x ⟨i.1 + 1, by have := i.2; omega⟩
                    have hx'B : x' ∈ Rk (m' + 2) := by
                      rw [ih]
                      refine ⟨⟨m' + 1, by omega⟩, ?_⟩
                      dsimp only [x']; simp [hxb, hbB]
                    -- Swap coordinate `0` (which is `a`) with coordinate `m' + 2` in `pad`!
                    let π : Equiv.Perm ℕ :=
                      { toFun := fun n => if n = 0 then m' + 2
                          else if n ≤ m' + 2 then n - 1 else n
                        invFun := fun n => if n < m' + 2 then n + 1
                          else if n = m' + 2 then 0 else n
                        left_inv := fun n => by
                          by_cases h0 : n = 0
                          · subst h0; simp
                          · by_cases hle : n ≤ m' + 2
                            · have h1 : n - 1 < m' + 2 := by omega
                              simp [h0, hle, h1]; omega
                            · have h1 : ¬ n < m' + 2 := by omega
                              have h2 : n ≠ m' + 2 := by omega
                              simp [h0, hle, h1, h2]
                        right_inv := fun n => by
                          by_cases hlt : n < m' + 2
                          · have h2 : n + 1 ≤ m' + 2 := by omega
                            simp [hlt, h2]
                          · by_cases heq : n = m' + 2
                            · subst heq; simp
                            · have h1 : n ≠ 0 := by omega
                              have h2 : ¬ n ≤ m' + 2 := by omega
                              simp [hlt, heq, h1, h2] }
                    have h1 := hRsym π (pad x') hx'B
                    change pad (fun i : Fin (m' + 3) =>
                      if i.1 = 0 then a else if i.1 = 1 then y else x i) ∈ R
                    convert h1 using 1; funext n
                    by_cases h0 : n = 0
                    · subst h0; simp [pad, π]
                    · by_cases h1' : n = 1
                      · subst h1'; simp [pad, π, x']
                      · by_cases hlt : n < m' + 3
                        · have hle : n ≤ m' + 2 := by omega
                          have hlt' : n - 1 < m' + 2 := by omega
                          have hne0 : n - 1 ≠ 0 := by omega
                          have hsub : n - 1 + 1 = n := by omega
                          have hx_eq : x ⟨n, hlt⟩ = x ⟨n - 1 + 1, by omega⟩ :=
                            congrArg x (Fin.ext hsub.symm)
                          simp [pad, π, h0, h1', hlt, hle, hlt', hne0, x', hx_eq]
                        · have hnotle : ¬ n ≤ m' + 2 := by omega
                          have hnotlt : ¬ n < m' + 2 := by omega
                          simp [pad, π, h0, hlt, hnotle, hnotlt]
                  have hdrop1 : ∀ y : A, (y, a) ∈ U := fun y => by
                    have h1 := hRk_sym (m' + 3) (Equiv.swap 0 1)
                      (fun i : Fin (m' + 3) => if i.1 = 0 then a else if i.1 = 1 then y else x i)
                      (hdrop0 y)
                    change (fun i : Fin (m' + 3) =>
                      if i.1 = 0 then y else if i.1 = 1 then a else x i) ∈ Rk (m' + 3)
                    convert h1 using 1; funext i
                    by_cases h0 : i.1 = 0
                    · have hi : i = 0 := Fin.ext h0
                      subst hi; simp
                    · by_cases h1' : i.1 = 1
                      · have hi : i = 1 := Fin.ext h1'
                        subst hi; simp
                      · have hne0 : i ≠ 0 := fun h => h0 (congrArg Fin.val h)
                        have hne1 : i ≠ 1 := fun h => h1' (congrArg Fin.val h)
                        dsimp only [Function.comp]
                        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
                        simp [h0, h1']
                  have hUuniv : U = Set.univ := hlc_full U hUsub
                    ⟨fun y => ⟨a, hdrop1 y⟩, fun y => ⟨a, hdrop0 y⟩⟩ hdrop0
                  have hmem : (x 0, x 1) ∈ U := hUuniv ▸ Set.mem_univ _
                  have hmem' : (fun i : Fin (m' + 3) =>
                      if i.1 = 0 then x 0 else if i.1 = 1 then x 1 else x i) ∈ Rk (m' + 3) := hmem
                  convert hmem' using 1; funext i
                  by_cases h0 : i.1 = 0
                  · have hi : i = 0 := Fin.ext h0; subst hi; simp
                  · by_cases h1' : i.1 = 1
                    · have hi : i = 1 := Fin.ext h1'; subst hi; simp
                    · simp [h0, h1']
                rintro x ⟨i, hiB⟩
                let sw : Equiv.Perm (Fin (m' + 3)) := Equiv.swap i ⟨m' + 2, by omega⟩
                have h1 := hlast (x i) hiB (x ∘ sw) (by simp [sw])
                have h2 := hRk_sym (m' + 3) sw (x ∘ sw) h1
                convert h2 using 1; funext j; simp [sw]
              ext x; refine ⟨fun hx => ?_, hsup x⟩
              change ∃ i, x i ∈ B
              by_contra hnotB; push Not at hnotB
              let c : Fin (m' + 2) → A := fun i => x i.castSucc
              let Rc := fixHead c
              have haRc : (fun _ : ℕ => a) ∉ Rc := fun ha' => by
                have hc_in : c ∈ Rk (m' + 2) := ha'
                rw [ih] at hc_in
                obtain ⟨i, hiB⟩ := hc_in
                exact hnotB i.castSucc hiB
              have hB_le_Rc : B ⊆ BR Rc := fun b hbB => by
                let xb : Fin (m' + 3) → A := fun i =>
                  if h : i.1 < m' + 2 then c ⟨i.1, h⟩ else b
                have hxb : pad xb ∈ R := hsup xb ⟨⟨m' + 2, by omega⟩, by simp [xb, hbB]⟩
                change (fun n => if h : n < m' + 2 then c ⟨n, h⟩
                  else Function.update (fun _ => a) 0 b (n - (m' + 2))) ∈ R
                convert hxb using 1; funext n
                by_cases h1 : n < m' + 2
                · have h2 : n < m' + 3 := by omega
                  simp [pad, h1, h2, xb]
                · by_cases h2 : n = m' + 2
                  · subst h2; simp [pad, xb]
                  · have h3 : ¬ n < m' + 3 := by omega
                    have hne : n - (m' + 2) ≠ 0 := by omega
                    simp [pad, h1, h3, Function.update_of_ne hne]
              have hxlast : x ⟨m' + 2, by omega⟩ ∈ BR Rc := by
                have hxR : pad x ∈ R := hx
                change (fun n => if h : n < m' + 2 then c ⟨n, h⟩
                  else Function.update (fun _ => a) 0 (x ⟨m' + 2, by omega⟩) (n - (m' + 2))) ∈ R
                convert hxR using 1; funext n
                by_cases h1 : n < m' + 2
                · have h2 : n < m' + 3 := by omega
                  simp [pad, h1, h2, c]
                · by_cases h2 : n = m' + 2
                  · subst h2; simp [pad]
                  · have h3 : ¬ n < m' + 3 := by omega
                    have hne : n - (m' + 2) ≠ 0 := by omega
                    simp [pad, h1, h3, Function.update_of_ne hne]
              have hRc_ess : IsSymEss Rc :=
                ⟨hfixHead_sub c, hfixHead_sym c, haRc, ⟨x ⟨m' + 2, by omega⟩, hxlast⟩⟩
              exact hnotB ⟨m' + 2, by omega⟩ ((hBmax Rc hRc_ess hB_le_Rc) ▸ hxlast)
      right
      exact ⟨B, hBne, (prop_cubetermblocker B).mpr fun n => hRk_eq n ▸ hRk_sub n, haB⟩
    · -- Case 1: `a ∉ B(R')` ⇒ `B + S + S = B` ⇒ `S` is not linked ⇒ apply Lemma C.14 to `Rk 3`!
      have haR' : (fun _ : ℕ => a) ∉ R' := fun ha' => haBR' (by
        have : Function.update (fun _ : ℕ => a) 0 a = fun _ => a := by
          funext m; by_cases h : m = 0 <;> simp [h]
        change Function.update (fun _ : ℕ => a) 0 a ∈ R'
        rwa [this])
      have hBR'_eq_B : BR R' = B := by
        obtain ⟨b₀, hb₀B⟩ := hBne
        exact hBmax R' ⟨hR'sub, hR'sym, haR', ⟨b₀, hB_le_BR' hb₀B⟩⟩ hB_le_BR'
      have hBSS : setImage (setImage B S) S = B := hBR'_eq.symm.trans hBR'_eq_B
      have hS_not_linked : ¬ IsLinked S := by
        rintro ⟨k, hk⟩
        have hstep : ∀ m : ℕ, setImage B (relIterComp (relSub S S) m) = B := by
          intro m
          have hSS : relSub S S = relComp S S := by
            ext ⟨x, y⟩; exact ⟨fun ⟨z, h1, h2⟩ => ⟨z, h1, hSsym y z h2⟩,
              fun ⟨z, h1, h2⟩ => ⟨z, h1, hSsym z y h2⟩⟩
          induction m with
          | zero =>
            rw [relIterComp_zero_eq, hSS]
            ext z; constructor
            · rintro ⟨x, hxB, w, hxw, hwz⟩; exact hBSS ▸ ⟨w, ⟨x, hxB, hxw⟩, hwz⟩
            · intro hzB
              obtain ⟨w, ⟨x, hxB, hxw⟩, hwz⟩ := hBSS.symm ▸ hzB
              exact ⟨x, hxB, w, hxw, hwz⟩
          | succ m ihm =>
            change setImage B (relComp (relIterComp (relSub S S) m) (relSub S S)) = B
            have hassoc : setImage B (relComp (relIterComp (relSub S S) m) (relSub S S)) =
                setImage (setImage B (relIterComp (relSub S S) m)) (relSub S S) := by
              ext z; exact ⟨fun ⟨x, hxB, w, h1, h2⟩ => ⟨w, ⟨x, hxB, h1⟩, h2⟩,
                fun ⟨w, ⟨x, hxB, h1⟩, h2⟩ => ⟨x, hxB, w, h1, h2⟩⟩
            rw [hassoc, ihm, hSS]
            ext z; constructor
            · rintro ⟨x, hxB, w, hxw, hwz⟩; exact hBSS ▸ ⟨w, ⟨x, hxB, hxw⟩, hwz⟩
            · intro hzB
              obtain ⟨w, ⟨x, hxB, hxw⟩, hwz⟩ := hBSS.symm ▸ hzB
              exact ⟨x, hxB, w, hxw, hwz⟩
        have hfst : Prod.fst '' S = Set.univ := by
          ext x; simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right,
            Set.mem_univ, iff_true]
          exact hSsd.1 x
        have hall : setImage B (relIterComp (relSub S S) k) = Set.univ := by
          rw [hk, hfst, Set.univ_prod_univ]
          ext y; simp only [Set.mem_univ, iff_true]
          obtain ⟨b₀, hb₀B⟩ := hBne
          exact ⟨b₀, hb₀B, trivial⟩
        exact haB (hstep k ▸ hall ▸ Set.mem_univ a)
      rcases lem_symmetric_ternary_relation_and_strong_projectivity hid hsimp
          (hRk_sub 3) (hRk_sym 3) hT_full with hAb | ⟨B₁, hB₁eq, hB₁ne, hB₁sp⟩
      · exact Or.inl hAb
      · right
        have hB₁proj : 𝒜.IsProjective B₁ := by
          intro n f hf
          have hex_ess : ∃ i : Fin n, IsEssentialCoord f i := by
            by_contra hno; push Not at hno
            obtain ⟨x₀, y₀, hxy₀⟩ := hsimp.1.exists_pair_ne
            have hconst : ∀ k : ℕ, k ≤ n →
                f (fun j : Fin n => if j.1 < k then y₀ else x₀) = f (fun _ => x₀) := by
              intro k
              induction k with
              | zero => intro _; rfl
              | succ k ih =>
                intro hk
                have hstep : f (fun j : Fin n => if j.1 < k + 1 then y₀ else x₀) =
                    f (fun j : Fin n => if j.1 < k then y₀ else x₀) := by
                  have hnot := hno ⟨k, hk⟩
                  have hnot' : ∀ a b : Fin n → A,
                      (∀ j : Fin n, j ≠ ⟨k, hk⟩ → a j = b j) → f a = f b := by
                    by_contra hall; push Not at hall; exact hnot hall
                  exact hnot' _ _ fun j hj => by
                    have hjne : j.1 ≠ k := fun h => hj (Fin.ext h)
                    by_cases hjk : j.1 < k
                    · have h1 : j.1 < k + 1 := by omega
                      simp [hjk, h1]
                    · have h1 : ¬ j.1 < k + 1 := by omega
                      simp [hjk, h1]
                exact hstep.trans (ih (by omega))
            have hf_y : f (fun _ => y₀) = y₀ := (FinAlg.mem_clone_iff.mp hf).idempotent hid y₀
            have hf_x : f (fun _ => x₀) = x₀ := (FinAlg.mem_clone_iff.mp hf).idempotent hid x₀
            have h1 := hconst n le_rfl
            have h2 : (fun j : Fin n => if j.1 < n then y₀ else x₀) = fun _ => y₀ :=
              funext fun j => by simp [j.2]
            rw [h2, hf_y, hf_x] at h1
            exact hxy₀ h1.symm
          obtain ⟨i, hi⟩ := hex_ess
          exact ⟨i, hB₁sp n f hf i hi⟩
        refine ⟨B₁, hB₁ne, hB₁proj, fun haB₁ => hS_not_linked ?_⟩
        rw [hB₁eq] at haB₁
        have hRa_eq_S : {p : A × A | ![a, p.1, p.2] ∈ Rk 3} = S := by
          ext ⟨x, y⟩
          constructor
          · intro h
            have h1 := hRk_sym 3 (Equiv.swap 0 1) _ (hRk_sym 3 (Equiv.swap 0 2) ![a, x, y] h)
            have hpad : pad ((![a, x, y] ∘ Equiv.swap 0 2) ∘ Equiv.swap 0 1) = pad ![x, y] := by
              funext m; by_cases h0 : m = 0
              · subst h0; rfl
              · by_cases h1' : m = 1
                · subst h1'; rfl
                · by_cases h2 : m = 2
                  · subst h2; rfl
                  · have h3 : ¬ m < 3 := by omega
                    have h2' : ¬ m < 2 := by omega
                    simp [pad, h3, h2']
            exact show pad ![x, y] ∈ R from hpad ▸ h1
          · intro h
            have hpad : pad ![x, y] = pad ![x, y, a] := by
              funext m; by_cases h0 : m = 0
              · subst h0; simp [pad]
              · by_cases h1' : m = 1
                · subst h1'; simp [pad]
                · by_cases h2 : m = 2
                  · subst h2; simp [pad]
                  · have h3 : ¬ m < 3 := by omega
                    have h2' : ¬ m < 2 := by omega
                    simp [pad, h3, h2']
            have h3 : ![x, y, a] ∈ Rk 3 := show pad ![x, y, a] ∈ R from hpad ▸ h
            have h1 := hRk_sym 3 (Equiv.swap 0 2) _ (hRk_sym 3 (Equiv.swap 0 1) ![x, y, a] h3)
            change ![a, x, y] ∈ Rk 3
            convert h1 using 1; ext k; fin_cases k <;> rfl
        rwa [← hRa_eq_S]

/-- Theorem C.15 (`thm:real_abs_stable`): let `𝒜` be a finite idempotent Taylor algebra and
`a ∈ A`. Suppose `{a}` does not absorb `𝒜`, yet `{a}` absorbs every proper subalgebra of `𝒜`
containing `a`. Then either `𝒜` has a nontrivial abelian quotient, or there exists a nonempty
projective subuniverse `B` of `𝒜` with `a ∉ B`. -/
theorem thm_real_abs_stable {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (hT : 𝒜.IsTaylor) {a : A}
    (hnot : ¬ 𝒜.AbsorbsAny {a})
    (hproper : ∀ (C : Set A) (hC : 𝒜.IsSubuniverse C), C ≠ Set.univ → a ∈ C →
      (𝒜.restrict C hC).AbsorbsAny {x : C | x.1 = a}) :
    (∃ θ : 𝒜.Congruence, θ.IsProper ∧ (𝒜.quotient θ).IsAbelian) ∨
    (∃ B : Set A, B.Nonempty ∧ 𝒜.IsProjective B ∧ a ∉ B) := by
  have hnt : Nontrivial A := by
    by_contra hsub
    have hss : Subsingleton A := not_nontrivial_iff_subsingleton.mp hsub
    apply hnot
    refine ⟨fun s xs hxs => by have : xs = fun _ => a := funext hxs; rw [this, hid s a]; rfl,
      1, fun x => x 0, 𝒜.clone.proj 0, fun x _ => Subsingleton.elim (x 0) a⟩
  obtain ⟨x₀, y₀, hxy₀⟩ := hnt
  have hbot_prop : (FinAlg.Congruence.bot 𝒜).IsProper := fun htop =>
    hxy₀ (show (FinAlg.Congruence.bot 𝒜).rel x₀ y₀ by rw [htop]; trivial)
  obtain ⟨α, _, hαmax⟩ := 𝒜.exists_maximal_congruence (FinAlg.Congruence.bot 𝒜) hbot_prop
  let 𝒬 := 𝒜.quotient α
  let aQ : Quotient α.toSetoid := Quotient.mk α.toSetoid a
  have h𝒬id : 𝒬.IsIdempotent := FinAlg.quotient_idempotent hid α
  have h𝒬T : 𝒬.IsTaylor := hT.quotient α
  have h𝒬simp : 𝒬.IsSimple := FinAlg.quotient_isSimple_of_isMaximal hαmax
  have hnotQ : ¬ 𝒬.AbsorbsAny {aQ} := by
    rintro ⟨_, k, fQ, hfQ_clo, hfQ_abs⟩
    obtain ⟨f, hf_term, hf_eq⟩ :=
      (FinAlg.termOp_quotient_iff α).mp (FinAlg.mem_clone_iff.mp hfQ_clo)
    have hblk_abs : 𝒜.AbsorbsAny (α.block a) := by
      refine ⟨α.block_isSubuniverse hid a, k, f, FinAlg.mem_clone_iff.mpr hf_term, fun u hu => ?_⟩
      apply @Quotient.exact _ α.toSetoid
      have h1 : fQ (fun i => Quotient.mk α.toSetoid (u i)) = Quotient.mk α.toSetoid (f u) := hf_eq u
      rw [← h1]
      exact (hfQ_abs (fun i => Quotient.mk α.toSetoid (u i)) fun i j hij =>
        (hu i j hij).imp (fun h => Quotient.sound (α.iseqv.symm h))
          (fun h => Quotient.sound (α.iseqv.symm h))).symm
    have hblk_prop : α.block a ≠ Set.univ := fun hall => hαmax.1 (by
      ext u v
      have hu : α.rel a u := show u ∈ α.block a from hall ▸ Set.mem_univ u
      have hv : α.rel a v := show v ∈ α.block a from hall ▸ Set.mem_univ v
      exact ⟨fun _ => trivial, fun _ => α.iseqv.trans (α.iseqv.symm hu) hv⟩)
    exact hnot (absorbsAny_trans_restrict (fun x hx => hx.symm ▸ α.iseqv.refl a)
      (α.block_isSubuniverse hid a) hblk_abs
      (hproper (α.block a) (α.block_isSubuniverse hid a) hblk_prop (α.iseqv.refl a)))
  have hproperQ : ∀ (D : Set (Quotient α.toSetoid)) (hD : 𝒬.IsSubuniverse D),
      D ≠ Set.univ → aQ ∈ D → (𝒬.restrict D hD).AbsorbsAny {q : D | q.1 = aQ} := by
    intro D hD hDprop haD
    let C : Set A := {x | Quotient.mk α.toSetoid x ∈ D}
    have hCsub : 𝒜.IsSubuniverse C := fun s xs hxs => by
      change Quotient.mk α.toSetoid (𝒜.interp s xs) ∈ D
      rw [← FinAlg.quotient_interp_mk]
      exact hD s (fun i => Quotient.mk α.toSetoid (xs i)) hxs
    have hCprop : C ≠ Set.univ := fun hall => hDprop (by
      ext q; simp only [Set.mem_univ, iff_true]
      induction q using Quotient.ind with | _ x => exact show x ∈ C from hall ▸ Set.mem_univ x)
    obtain ⟨_, k, fC, hfC_clo, hfC_abs⟩ := hproper C hCsub hCprop haD
    obtain ⟨f, hf_term, hf_eq⟩ := FinAlg.termOp_of_restrict hCsub (FinAlg.mem_clone_iff.mp hfC_clo)
    obtain ⟨fQ, hfQ_term, hfQ_eq⟩ := (𝒜.quotientHom α).map_termOp hf_term
    obtain ⟨fD, hfD_term, hfD_eq⟩ := termOp_restrict_spec hD hfQ_term
    refine ⟨fun s qs hqs => by
      have : qs = fun _ => ⟨aQ, haD⟩ := funext fun i => Subtype.ext (hqs i)
      rw [this]; exact h𝒬id s aQ,
      k, fD, FinAlg.mem_clone_iff.mpr hfD_term, fun qs hqs => ?_⟩
    classical
    let xs : Fin k → A := fun i =>
      if (qs i).1 = aQ then a else (Quotient.exists_rep (qs i).1).choose
    have hxs : ∀ i, Quotient.mk α.toSetoid (xs i) = (qs i).1 := fun i => by
      dsimp only [xs]; split_ifs with hi
      · exact hi.symm
      · exact (Quotient.exists_rep (qs i).1).choose_spec
    have hxsC : ∀ i, xs i ∈ C := fun i => by
      change Quotient.mk α.toSetoid (xs i) ∈ D; rw [hxs i]; exact (qs i).2
    let xC : Fin k → C := fun i => ⟨xs i, hxsC i⟩
    have hfD_val : (fD qs).1 = Quotient.mk α.toSetoid (f (fun i => (xC i).1)) := by
      rw [hfD_eq, ← show (fun i => Quotient.mk α.toSetoid (xC i).1) = fun i => (qs i).1 from
        funext hxs]
      exact (hfQ_eq (fun i => (xC i).1)).symm
    change (fD qs).1 = aQ
    rw [hfD_val, ← hf_eq xC]
    have hval : (fC xC).1 = a := hfC_abs xC fun i j hij =>
      (hqs i j hij).imp (fun hi => by change (qs i).1 = aQ at hi; dsimp only [xC, xs]; simp [hi])
        (fun hj => by change (qs j).1 = aQ at hj; dsimp only [xC, xs]; simp [hj])
    rw [hval]
  rcases thm_real_abs_stable_simple h𝒬id h𝒬T h𝒬simp hnotQ hproperQ with
    hAb | ⟨BQ, hBQne, hBQproj, haBQ⟩
  · exact Or.inl ⟨α, hαmax.1, hAb⟩
  · right
    obtain ⟨q₀, hq₀⟩ := hBQne
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep q₀
    exact ⟨{x : A | Quotient.mk α.toSetoid x ∈ BQ}, ⟨x₀, hq₀⟩,
      isProjective_preimage_quotient α hBQproj, haBQ⟩

/-! ### Theorem 5.20 (`thm:abs_stable`) -/

/-- Theorem 5.20 (`thm:abs_stable`): in a finite idempotent minimal Taylor algebra `𝒜`,
1. every absorbing set is stable under semilattice and abelian edges;
2. for any `b ∈ A`, `{b}` absorbs `𝒜` if and only if `{b}` is stable under semilattice and abelian
   edges. -/
theorem thm_abs_stable {σ : AlgSignature.{u}} {A : Type v} [Finite A] {𝒜 : FinAlg σ A}
    (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor) :
    (∀ B : Set A, 𝒜.AbsorbsAny B → 𝒜.IsStableUnderSemilatticeAndAbelianEdges B) ∧
    (∀ b : A, 𝒜.AbsorbsAny {b} ↔ 𝒜.IsStableUnderSemilatticeAndAbelianEdges {b}) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hpart1 : ∀ B : Set A, 𝒜.AbsorbsAny B → 𝒜.IsStableUnderSemilatticeAndAbelianEdges B :=
    fun B hB => (lem_absorption_implies_stable hid hMT).1 hB.2
  refine ⟨hpart1, fun b => ⟨hpart1 {b}, fun hstab => ?_⟩⟩
  by_contra hnot
  -- Pick a minimal subuniverse `U ≤ 𝒜` containing `b` such that `{b}` does NOT absorb `U`.
  let Bad : Finset (Finset A) := Finset.univ.filter fun F : Finset A =>
    ∃ hU : 𝒜.IsSubuniverse (F : Set A), b ∈ F ∧
      ¬ (𝒜.restrict (F : Set A) hU).AbsorbsAny {x : (F : Set A) | x.1 = b}
  have hBad_ne : Bad.Nonempty := by
    have huniv_sub : 𝒜.IsSubuniverse ((Finset.univ : Finset A) : Set A) :=
      fun _ _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      huniv_sub, Finset.mem_univ b, fun ⟨_, k, fU, hfU_clo, hfU_abs⟩ => hnot ?_⟩⟩
    obtain ⟨f, hf_term, hf_eq⟩ :=
      FinAlg.termOp_of_restrict huniv_sub (FinAlg.mem_clone_iff.mp hfU_clo)
    refine ⟨fun s xs hxs => by have : xs = fun _ => b := funext hxs; rw [this, hid s b]; rfl,
      k, f, FinAlg.mem_clone_iff.mpr hf_term, fun u hu => ?_⟩
    have h1 := hf_eq (fun i => ⟨u i, Finset.mem_coe.mpr (Finset.mem_univ (u i))⟩)
    rw [← h1]
    exact hfU_abs (fun i => ⟨u i, Finset.mem_coe.mpr (Finset.mem_univ (u i))⟩) hu
  obtain ⟨Ufin, hUfin_mem, hUfin_min⟩ := Finset.exists_min_image Bad Finset.card hBad_ne
  obtain ⟨hUsub, hbU, hUnot⟩ := (Finset.mem_filter.mp hUfin_mem).2
  let U : Set A := (Ufin : Set A)
  let 𝒰 := 𝒜.restrict U hUsub
  have h𝒰id : 𝒰.IsIdempotent := fun s x => Subtype.ext (hid s x.1)
  have h𝒰MT : 𝒰.IsMinimalTaylor := prop_MinimalVariety_restrict hid hMT hUsub
  let bU : U := ⟨b, hbU⟩
  have hUnot' : ¬ 𝒰.AbsorbsAny {bU} := fun h => hUnot (by
    convert h using 1; ext x; exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩)
  have hUproper : ∀ (C : Set U) (hC : 𝒰.IsSubuniverse C), C ≠ Set.univ → bU ∈ C →
      (𝒰.restrict C hC).AbsorbsAny {x : C | x.1 = bU} := by
    intro C hC hCprop hbC
    let Cfin : Finset A := Finset.univ.filter fun a : A => ∃ h : a ∈ U, (⟨a, h⟩ : U) ∈ C
    have hCfin_sub : 𝒜.IsSubuniverse (Cfin : Set A) := fun s xs hxs => by
      have hxsU : ∀ i, xs i ∈ U := fun i => (Finset.mem_filter.mp (Finset.mem_coe.mp (hxs i))).2.1
      have hxsC : ∀ i, (⟨xs i, hxsU i⟩ : U) ∈ C :=
        fun i => (Finset.mem_filter.mp (Finset.mem_coe.mp (hxs i))).2.2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hUsub s xs hxsU, hC s (fun i => ⟨xs i, hxsU i⟩) hxsC⟩)
    have hCfin_lt : Cfin.card < Ufin.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha =>
        (Finset.mem_filter.mp ha).2.1, fun heq => hCprop ?_⟩)
      ext ⟨a, haU⟩; simp only [Set.mem_univ, iff_true]
      have haC : a ∈ Cfin := heq.symm ▸ haU
      exact (Finset.mem_filter.mp haC).2.2
    have hnotBad : Cfin ∉ Bad := fun h => by
      have := hUfin_min Cfin h; omega
    have hCfin_abs : (𝒜.restrict (Cfin : Set A) hCfin_sub).AbsorbsAny
        {x : (Cfin : Set A) | x.1 = b} := by
      by_contra hno
      exact hnotBad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCfin_sub,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbU, hbC⟩, hno⟩)
    obtain ⟨_, k, fC, hfC_clo, hfC_abs⟩ := hCfin_abs
    obtain ⟨f, hf_term, hf_eq⟩ := FinAlg.termOp_of_restrict hCfin_sub
      (FinAlg.mem_clone_iff.mp hfC_clo)
    obtain ⟨fU, hfU_term, hfU_eq⟩ := termOp_restrict_spec hUsub hf_term
    obtain ⟨fUC, hfUC_term, hfUC_eq⟩ := termOp_restrict_spec hC hfU_term
    refine ⟨fun s xs hxs => by
      have : xs = fun _ => ⟨bU, hbC⟩ := funext fun i => Subtype.ext (hxs i)
      rw [this]; exact Subtype.ext (hid s b),
      k, fUC, FinAlg.mem_clone_iff.mpr hfUC_term, fun xs hxs => ?_⟩
    apply Subtype.ext
    have hval : (fUC xs).1.1 = f (fun i => (xs i).1.1) := by
      rw [hfUC_eq, hfU_eq]
    have hxCfin : ∀ i, (xs i).1.1 ∈ (Cfin : Set A) := fun i =>
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (xs i).1.2, (xs i).2⟩)
    have hval2 := hf_eq (fun i => ⟨(xs i).1.1, hxCfin i⟩)
    rw [hval, ← hval2]
    exact hfC_abs (fun i => ⟨(xs i).1.1, hxCfin i⟩) fun i j hij =>
      (hxs i j hij).imp (congrArg Subtype.val) (congrArg Subtype.val)
  rcases thm_real_abs_stable h𝒰id h𝒰MT.1 hUnot' hUproper with
    ⟨θ, hθprop, hθab⟩ | ⟨C, hCne, hCproj, hbC⟩
  · -- Case 1: `𝒰` has a nontrivial abelian quotient `θ`. Pick `x ∈ U` with `¬ θ.rel bU x`.
    have hex_x : ∃ x : U, ¬ θ.rel bU x := by
      by_contra hall; push Not at hall
      apply hθprop; ext u v
      exact ⟨fun _ => trivial, fun _ => θ.iseqv.trans (θ.iseqv.symm (hall u)) (hall v)⟩
    obtain ⟨x, hxrel⟩ := hex_x
    have hsg_le : 𝒜.sgPair b x.1 ⊆ U :=
      𝒜.sg_min hUsub (by
        rintro z (rfl | rfl)
        · exact hbU
        · exact x.2)
    let θE : (𝒜.sgPairAlg b x.1).Congruence :=
      { rel := fun u v => θ.rel ⟨u.1, hsg_le u.2⟩ ⟨v.1, hsg_le v.2⟩
        iseqv := ⟨fun _ => θ.iseqv.1 _, fun h => θ.iseqv.2 h, fun h1 h2 => θ.iseqv.3 h1 h2⟩
        compat := fun s us vs huv => θ.compat s
          (fun i => ⟨(us i).1, hsg_le (us i).2⟩) (fun i => ⟨(vs i).1, hsg_le (vs i).2⟩) huv }
    have hθE_wit : 𝒜.IsAbelianEdgeWitness b x.1 θE := by
      refine ⟨fun htop => hxrel (by
        have h : θE.rel ⟨b, 𝒜.left_mem_sgPair b x.1⟩ ⟨x.1, 𝒜.right_mem_sgPair b x.1⟩ := by
          rw [htop]; trivial
        exact h), ?_⟩
      -- `ℰ / θE` embeds into `𝒰 / θ`, hence is abelian!
      let ι : Quotient θE.toSetoid → Quotient θ.toSetoid :=
        Quotient.lift (fun u => Quotient.mk θ.toSetoid ⟨u.1, hsg_le u.2⟩)
          (fun _ _ h => Quotient.sound h)
      have hι_inj : Function.Injective ι := fun q₁ q₂ hq => by
        induction q₁ using Quotient.ind with | _ u₁ =>
        induction q₂ using Quotient.ind with | _ u₂ =>
        exact Quotient.sound (@Quotient.exact _ θ.toSetoid _ _ hq)
      have hι_hom : ∀ s (ws : Fin (σ.arity s) → Quotient θE.toSetoid),
          ι (((𝒜.sgPairAlg b x.1).quotient θE).interp s ws) =
            (𝒰.quotient θ).interp s (fun i => ι (ws i)) := fun s ws => by
        choose us hus using fun i => Quotient.exists_rep (ws i)
        have hw : ws = fun i => Quotient.mk θE.toSetoid (us i) := funext fun i => (hus i).symm
        rw [hw, FinAlg.quotient_interp_mk]
        change Quotient.mk θ.toSetoid ⟨((𝒜.sgPairAlg b x.1).interp s us).1, _⟩ =
          (𝒰.quotient θ).interp s (fun i => Quotient.mk θ.toSetoid ⟨(us i).1, hsg_le (us i).2⟩)
        exact (FinAlg.quotient_interp_mk 𝒰 θ s (fun i => ⟨(us i).1, hsg_le (us i).2⟩)).symm
      obtain ⟨η, hηd, hηo⟩ := hθab
      refine ⟨{
        rel := fun p q => η.rel (ι p.1, ι p.2) (ι q.1, ι q.2)
        iseqv := ⟨fun _ => η.iseqv.1 _, fun h => η.iseqv.2 h, fun h1 h2 => η.iseqv.3 h1 h2⟩
        compat := fun s ps qs hpq => by
          have hc := η.compat s (fun i => (ι (ps i).1, ι (ps i).2))
            (fun i => (ι (qs i).1, ι (qs i).2)) hpq
          have hp1 : (ι ((((𝒜.sgPairAlg b x.1).quotient θE).prod
              ((𝒜.sgPairAlg b x.1).quotient θE)).interp s ps).1,
              ι ((((𝒜.sgPairAlg b x.1).quotient θE).prod
              ((𝒜.sgPairAlg b x.1).quotient θE)).interp s ps).2) =
              ((𝒰.quotient θ).prod (𝒰.quotient θ)).interp s (fun i => (ι (ps i).1, ι (ps i).2)) :=
            Prod.ext (hι_hom s (fun i => (ps i).1)) (hι_hom s (fun i => (ps i).2))
          have hq1 : (ι ((((𝒜.sgPairAlg b x.1).quotient θE).prod
              ((𝒜.sgPairAlg b x.1).quotient θE)).interp s qs).1,
              ι ((((𝒜.sgPairAlg b x.1).quotient θE).prod
              ((𝒜.sgPairAlg b x.1).quotient θE)).interp s qs).2) =
              ((𝒰.quotient θ).prod (𝒰.quotient θ)).interp s (fun i => (ι (qs i).1, ι (qs i).2)) :=
            Prod.ext (hι_hom s (fun i => (qs i).1)) (hι_hom s (fun i => (qs i).2))
          rw [hp1, hq1]; exact hc },
        fun p q => hηd (ι p) (ι q),
        fun p q r h => hι_inj (hηo (ι p) (ι q) (ι r) h)⟩
    have hst := hstab b x.1 θE (Or.inr hθE_wit)
      ⟨⟨b, 𝒜.left_mem_sgPair b x.1⟩, θE.iseqv.refl _, rfl⟩ ⟨x.1, 𝒜.right_mem_sgPair b x.1⟩
    obtain ⟨z, hzrel, hzb⟩ := hst
    have hzeq : (⟨z.1, hsg_le z.2⟩ : U) = bU := Subtype.ext hzb
    exact hxrel (θ.iseqv.symm (hzeq ▸ hzrel))
  · -- Case 2: `𝒰` has a nonempty projective subuniverse `C` with `bU ∉ C` ⇒ thin semilattice edge!
    have hC2 : 𝒰.Absorbs 2 C :=
      ((thm_bin_abs h𝒰id h𝒰MT C).1.trans (thm_bin_abs h𝒰id h𝒰MT C).2.1).mpr hCproj
    obtain ⟨c, hcC, hbc_min, _⟩ := (prop_inside_abs h𝒰id h𝒰MT hCne hbC).1 hC2
    have hbc_A : 𝒜.IsMinimalSemilatticeEdge b c.1 :=
      (isSEdge_iff_thin hid hMT b c.1).mpr (by
        have := (isSEdge_restrict_iff hid hMT hUsub bU c).mp hbc_min
        exact (isSEdge_iff_thin hid hMT b c.1).mp this)
    have hsc := isSClosed_of_stable_semilattice hid hMT
      (fun x y θ hθ => hstab x y θ (Or.inl hθ))
    have hc_eq : c.1 = b := hsc b rfl c.1 hbc_A
    exact hbC ((show bU = c from Subtype.ext hc_eq.symm) ▸ hcC)

end

end Papers.arxiv_2104_11808

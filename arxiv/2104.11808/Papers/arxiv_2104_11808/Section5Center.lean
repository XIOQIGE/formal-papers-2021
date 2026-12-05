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
public import Papers.arxiv_2104_11808.Section5MajClone
import Papers.arxiv_2104_11808.CloneTransfer
import Papers.arxiv_2104_11808.AppendixA
import Papers.arxiv_2104_11808.Section4Abs
import Papers.arxiv_2104_11808.CyclicTerms
import Papers.arxiv_2104_11808.TaylorProps
import Papers.arxiv_2104_11808.Section5General
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith

/-!
# Centers and Ternary Absorption in Minimal Taylor Algebras

This module proves:
- `thm_center_abs_equiv` (Theorem C.7) and `thm_center_abs` / `thm_center_abs_singleton`
  (Theorem 5.9): equivalence of 3-absorption, `B(x) ∨ B(y)`, centrality, Taylor centrality, and
  `Clo({0, 1}; maj)` witnesses (plus absorption for singletons);
- `prop_3_abs_intersect` (Proposition 5.11): union/intersection closure and disjoint majority
  quotients of 3-absorbing subuniverses;
- `prop_trans_three_abs` (Proposition C.8): transitivity of 3-absorption in minimal Taylor
  algebras.
-/

namespace Papers.arxiv_2104_11808

universe u v

public section

/-! ### Theorems C.7 & 5.9 (`thm:center_abs`) -/

/-- Theorem C.7 (`AppC-Sec5`): equivalence of 3-absorption, `B(x) ∨ B(y)` subuniverse,
`~_B` into `Clo({0, 1}; maj)`, and (for nonempty `B`) centrality and Taylor centrality. -/
theorem thm_center_abs_equiv {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor) (B : Set A) :
    (𝒜.Absorbs 3 B ↔
      (𝒜.pow (Fin 2)).IsSubuniverse {x : Fin 2 → A | x 0 ∈ B ∨ x 1 ∈ B}) ∧
    ((𝒜.pow (Fin 2)).IsSubuniverse {x : Fin 2 → A | x 0 ∈ B ∨ x 1 ∈ B} ↔
      ∀ (n : ℕ) (f : (Fin n → A) → A), f ∈ 𝒜.clone.ops n →
        ∃ g : (Fin n → Bool) → Bool, g ∈ majClone.ops n ∧ FinAlg.SimB B f g) := by
  classical
  -- `(d_simB) → (b)` holds in every algebra.
  have hd_to_b : (∀ (n : ℕ) (f : (Fin n → A) → A), f ∈ 𝒜.clone.ops n →
        ∃ g : (Fin n → Bool) → Bool, g ∈ majClone.ops n ∧ FinAlg.SimB B f g) →
      (𝒜.pow (Fin 2)).IsSubuniverse {x : Fin 2 → A | x 0 ∈ B ∨ x 1 ∈ B} := by
    intro hsim sym xs hxs
    obtain ⟨g, hg_mem, hg_sim⟩ := hsim (σ.arity sym) (𝒜.interp sym) (𝒜.interp_mem_clone sym)
    obtain ⟨_, hmono, hsd⟩ := mem_majClone_iff.mp hg_mem
    by_cases h0 : 𝒜.interp sym (fun i => xs i 0) ∈ B
    · exact Or.inl h0
    · right
      let x0 : Fin (σ.arity sym) → Bool := fun i => decide (xs i 0 ∈ B)
      let x1 : Fin (σ.arity sym) → Bool := fun i => decide (xs i 1 ∈ B)
      have hgx0 : g x0 = false := by
        cases h : g x0
        · rfl
        · exact (h0 (hg_sim (fun i => xs i 0) x0 (fun i => by simp [x0]) h)).elim
      have hge : ∀ i, !(x0 i) = true → x1 i = true := by
        intro i hi
        have hnot0 : xs i 0 ∉ B := by simpa [x0] using hi
        have h1 : xs i 1 ∈ B := (hxs i).resolve_left hnot0
        simp [x1, h1]
      have hgx1 : g x1 = true :=
        hmono (fun i => !(x0 i)) x1 hge (by rw [hsd x0, hgx0]; rfl)
      exact hg_sim (fun i => xs i 1) x1 (fun i => by simp [x1]) hgx1
  -- `(b) → (d_simB)` holds in every algebra!
  have hb_to_d : (𝒜.pow (Fin 2)).IsSubuniverse {x : Fin 2 → A | x 0 ∈ B ∨ x 1 ∈ B} →
      ∀ (n : ℕ) (f : (Fin n → A) → A), f ∈ 𝒜.clone.ops n →
        ∃ g : (Fin n → Bool) → Bool, g ∈ majClone.ops n ∧ FinAlg.SimB B f g := by
    intro hRsub n f hf
    have hn : 0 < n := (FinAlg.mem_clone_iff.mp hf).arity_pos
    let g' : (Fin n → Bool) → Bool := fun x =>
      decide (∀ a : Fin n → A, (∀ i, x i = true → a i ∈ B) → f a ∈ B)
    have hg'_mono : FinAlg.IsMonotoneBool g' := by
      intro x y hxy hx
      simp only [g', decide_eq_true_eq] at hx ⊢
      exact fun a ha => hx a fun i hi => ha i (hxy i hi)
    have hg'_sim : FinAlg.SimB B f g' := by
      intro a x hax hgx
      simp only [g', decide_eq_true_eq] at hgx
      exact hgx a fun i hi => (hax i).mp hi
    have hg'_not_both_false : ∀ x : Fin n →
      Bool, ¬ (g' x = false ∧ g' (fun i => !(x i)) = false) := by
      rintro x ⟨h1, h2⟩
      simp only [g', decide_eq_false_iff_not, not_forall] at h1 h2
      obtain ⟨a, ha_imp, hfa⟩ := h1
      obtain ⟨b, hb_imp, hfb⟩ := h2
      have hpair : ∀ i : Fin n, (![a i, b i] : Fin 2 → A) ∈
          {u : Fin 2 → A | u 0 ∈ B ∨ u 1 ∈ B} := by
        intro i
        cases hxi : x i
        · exact Or.inr (hb_imp i (by simp [hxi]))
        · exact Or.inl (ha_imp i hxi)
      have hres := hRsub.termOp (FinAlg.termOp_pow_of_termOp (Fin 2) (FinAlg.mem_clone_iff.mp hf))
        hpair
      rcases hres with h | h
      · exact hfa h
      · exact hfb h
    let g : (Fin n → Bool) → Bool := fun x =>
      if g' x = true ∧ g' (fun i => !(x i)) = true ∧ x ⟨0, hn⟩ = false then false else g' x
    have hg_le_g' : ∀ x, g x = true → g' x = true := by
      intro x hx; dsimp only [g] at hx; split_ifs at hx
      exact hx
    have hg_mono : FinAlg.IsMonotoneBool g := by
      intro x y hxy hx
      have hg'x : g' x = true := hg_le_g' x hx
      have hg'y : g' y = true := hg'_mono x y hxy hg'x
      dsimp only [g] at hx ⊢
      split_ifs with hy
      · obtain ⟨_, hny, hy0⟩ := hy
        have hx0 : x ⟨0, hn⟩ = false := by
          cases h : x ⟨0, hn⟩
          · rfl
          · have := hxy ⟨0, hn⟩ h; rw [hy0] at this; exact Bool.noConfusion this
        have hnx : g' (fun i => !(x i)) = true :=
          hg'_mono (fun i => !(y i)) (fun i => !(x i)) (fun i hi => by
            cases hxi : x i
            · rfl
            · have := hxy i hxi; rw [this] at hi; exact Bool.noConfusion hi) hny
        have hcondx : g' x = true ∧ g' (fun i => !(x i)) = true ∧ x ⟨0, hn⟩ = false :=
          ⟨hg'x, hnx, hx0⟩
        have hif : (if g' x = true ∧ g' (fun i => !(x i)) = true ∧ x ⟨0, hn⟩ = false
            then false else g' x) = false := ite_eq_left_iff.mpr fun h => (h hcondx).elim
        rw [hif] at hx
        exact (Bool.false_ne_true hx).elim
      · exact hg'y
    have hg_sd : FinAlg.IsSelfDualBool g := by
      intro x
      cases h1 : g' x <;> cases h2 : g' (fun i => !(x i))
      · exact (hg'_not_both_false x ⟨h1, h2⟩).elim
      · simp [g, h1, h2]
      · simp [g, h1, h2]
      · cases hx0 : x ⟨0, hn⟩ <;> simp [g, h1, h2, hx0]
    exact ⟨g, mem_majClone_iff.mpr ⟨hn, hg_mono, hg_sd⟩,
      fun a x hax hgx => hg'_sim a x hax (hg_le_g' x hgx)⟩
  -- `(a) → (d_simB)` via `thm_tomajclone`!
  have ha_to_d : 𝒜.Absorbs 3 B →
      ∀ (n : ℕ) (f : (Fin n → A) → A), f ∈ 𝒜.clone.ops n →
        ∃ g : (Fin n → Bool) → Bool, g ∈ majClone.ops n ∧ FinAlg.SimB B f g := by
    intro hB3
    obtain ⟨Φ, hΦ_mem, hΦ_sim, _⟩ := thm_tomajclone hid hMT
    exact fun n f hf => ⟨Φ n f, hΦ_mem n f hf, hΦ_sim n f hf B hB3⟩
  -- `(d_simB) → (a)`: if `B = ∅` trivial; if `B.Nonempty`, build centrality witness on `Bool` and
  -- apply `prop_center_absors_in_T`!
  have hd_to_a : (∀ (n : ℕ) (f : (Fin n → A) → A), f ∈ 𝒜.clone.ops n →
        ∃ g : (Fin n → Bool) → Bool, g ∈ majClone.ops n ∧ FinAlg.SimB B f g) →
      𝒜.Absorbs 3 B := by
    intro hsim
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · refine ⟨fun sym a ha => (ha ⟨0, σ.arity_pos sym⟩).elim,
        fun a => a 0, 𝒜.clone.proj 0, fun a ha => ?_⟩
      rcases ha 0 1 (by decide) with h | h <;> exact h.elim
    · have : Nonempty A := ⟨hBne.some⟩
      choose gSym hgSym_mem hgSym_sim using fun s : σ.Sym =>
        hsim (σ.arity s) (𝒜.interp s) (𝒜.interp_mem_clone s)
      let 𝒞 : FinAlg σ Bool := ⟨gSym⟩
      have hCle : 𝒞.clone ≤ majClone := FinAlg.clone_le_iff.mpr hgSym_mem
      have hCid : 𝒞.IsIdempotent := fun s b => by
        obtain ⟨_, hm, hsd⟩ := mem_majClone_iff.mp (hgSym_mem s)
        exact isIdempotent_of_monotone_selfDual hm hsd b
      let R : Set (A × Bool) := {p | p.1 ∈ B ∨ p.2 = false}
      have hRsub : (𝒜.prod 𝒞).IsSubuniverse R := by
        intro s xs hxs
        by_cases hB : 𝒜.interp s (fun i => (xs i).1) ∈ B
        · exact Or.inl hB
        · right
          let x : Fin (σ.arity s) → Bool := fun i => decide ((xs i).1 ∈ B)
          have hgx : gSym s x = false := by
            cases h : gSym s x
            · rfl
            · exact (hB (hgSym_sim s (fun i => (xs i).1) x (fun i => by simp [x]) h)).elim
          have hle : ∀ i, (xs i).2 = true → x i = true := by
            intro i htrue
            have hmem := (hxs i).resolve_right (by rw [htrue]; decide)
            simp [x, hmem]
          change gSym s (fun i => (xs i).2) = false
          cases hval : gSym s (fun i => (xs i).2)
          · rfl
          · have h1 := (mem_majClone_iff.mp (hgSym_mem s)).2.1 _ x hle hval
            rw [hgx] at h1; exact (Bool.false_ne_true h1).elim
      have hRsd : IsSubdirect₂ R := by
        refine ⟨fun a => ⟨false, Or.inr rfl⟩, fun b => ?_⟩
        cases b
        · exact ⟨hBne.some, Or.inr rfl⟩
        · exact ⟨hBne.some, Or.inl hBne.some_mem⟩
      have hB_eq : B = leftCenter R := by
        ext a; constructor
        · intro ha b; exact Or.inl ha
        · intro ha; exact (ha true).resolve_right (fun h => Bool.noConfusion h)
      have hcent : 𝒜.IsCenter B :=
        ⟨ULift Bool, inferInstance, ⟨ULift.up false⟩,
          { interp := fun s xs => ULift.up (𝒞.interp s (fun i => (xs i).down)) },
          {p | (p.1, p.2.down) ∈ R},
          fun s b => congrArg ULift.up (hCid s b.down),
          fun D ⟨hDsub, f, hf_clo, hf_abs⟩ hDnt => by
            let D' : Set Bool := {b | ULift.up b ∈ D}
            have hD'nt : IsNontrivial D' := by
              refine ⟨⟨hDnt.1.some.down, hDnt.1.some_mem⟩, fun hall => hDnt.2 ?_⟩
              ext ⟨b⟩; exact ⟨fun _ => trivial, fun _ => show b ∈ D' from hall ▸ Set.mem_univ b⟩
            let f' : (Fin 2 → Bool) → Bool := fun x => (f (fun i => ULift.up (x i))).down
            have hf'_clo : f' ∈ 𝒞.clone.ops 2 := by
              have hterm : ({ interp := fun s xs => ULift.up (𝒞.interp s (fun i => (xs i).down)) } :
                  FinAlg σ (ULift Bool)).TermOp 2 f := FinAlg.mem_clone_iff.mp hf_clo
              have hl : ∀ {m} {h : (Fin m → ULift Bool) → ULift Bool},
                  ({ interp := fun s xs => ULift.up (𝒞.interp s (fun i => (xs i).down)) } :
                    FinAlg σ (ULift Bool)).TermOp m h →
                  (fun x : Fin m → Bool => (h (fun i => ULift.up (x i))).down) ∈ 𝒞.clone.ops m := by
                intro m h hh
                induction hh with
                | proj i => exact 𝒞.clone.proj i
                | @comp s _ hn' gs _ ih =>
                  exact 𝒞.clone.comp (σ.arity_pos s) hn' (𝒞.interp_mem_clone s) ih
              exact hl hterm
            have hD'2 : 𝒞.Absorbs 2 D' := by
              refine ⟨fun s xs hxs => hDsub s (fun i => ULift.up (xs i)) hxs, f', hf'_clo,
                fun x hx => hf_abs (fun i => ULift.up (x i)) hx⟩
            exact no_nontrivial_absorbs2_of_clone_le_majClone hCle D' hD'2 hD'nt,
          fun s xs hxs => hRsub s (fun i => ((xs i).1, (xs i).2.down)) hxs,
          ⟨fun a => let ⟨b, hb⟩ := hRsd.1 a; ⟨ULift.up b, hb⟩,
           fun ⟨b⟩ => hRsd.2 b⟩,
          by ext a; constructor
             · intro ha ⟨b⟩; exact (hB_eq ▸ ha) b
             · intro ha; rw [hB_eq]; intro b; exact ha (ULift.up b)⟩
      exact prop_center_absors_in_T hid hMT.1 hcent
  exact ⟨⟨fun h => hd_to_b (ha_to_d h), fun h => hd_to_a (hb_to_d h)⟩, ⟨hb_to_d, hd_to_b⟩⟩

/-- Theorem 5.9 (`thm:center_abs`): for any nonempty subset `B` of a finite idempotent minimal
Taylor algebra `𝒜`, 3-absorption, compatibility with `B(x) ∨ B(y)`, centrality, Taylor centrality,
and `Clo({0, 1}; maj)` centrality witnesses are all equivalent. Moreover, for singletons `B = {b}`,
these are equivalent to absorption `{b} ◁ 𝒜`. -/
theorem thm_center_abs {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor)
    {B : Set A} (hBne : B.Nonempty) :
    (𝒜.Absorbs 3 B ↔
      (𝒜.pow (Fin 2)).IsSubuniverse {x : Fin 2 → A | x 0 ∈ B ∨ x 1 ∈ B}) ∧
    (𝒜.Absorbs 3 B ↔ 𝒜.IsCenter B) ∧
    (𝒜.Absorbs 3 B ↔ 𝒜.IsTaylorCenter B) ∧
    (𝒜.Absorbs 3 B ↔
      ∃ 𝒞 : FinAlg σ Bool, 𝒞.clone ≤ majClone ∧ 𝒞.IsIdempotent ∧
        (𝒜.prod 𝒞).IsSubuniverse {p : A × Bool | p.1 ∈ B ∨ p.2 = false} ∧
        IsSubdirect₂ {p : A × Bool | p.1 ∈ B ∨ p.2 = false} ∧
        B = leftCenter {p : A × Bool | p.1 ∈ B ∨ p.2 = false}) := by
  classical
  have hbase := thm_center_abs_equiv hid hMT B
  have hTcent_to_cent : 𝒜.IsTaylorCenter B → 𝒜.IsCenter B := by
    rintro ⟨C, hft, hne, 𝒞, R, hCid, _, hCno2, hRsub, hRsd, hBeq⟩
    exact ⟨C, hft, hne, 𝒞, R, hCid, hCno2, hRsub, hRsd, hBeq⟩
  have hcent_to_3 : 𝒜.IsCenter B → 𝒜.Absorbs 3 B := prop_center_absors_in_T hid hMT.1
  -- `(a) → (d)` (Bool centrality witness with `𝒞.clone ≤ majClone`):
  have ha_to_d : 𝒜.Absorbs 3 B →
      ∃ 𝒞 : FinAlg σ Bool, 𝒞.clone ≤ majClone ∧ 𝒞.IsIdempotent ∧
        (𝒜.prod 𝒞).IsSubuniverse {p : A × Bool | p.1 ∈ B ∨ p.2 = false} ∧
        IsSubdirect₂ {p : A × Bool | p.1 ∈ B ∨ p.2 = false} ∧
        B = leftCenter {p : A × Bool | p.1 ∈ B ∨ p.2 = false} := by
    intro hB3
    have hsim := hbase.2.mp (hbase.1.mp hB3)
    choose gSym hgSym_mem hgSym_sim using fun s : σ.Sym =>
      hsim (σ.arity s) (𝒜.interp s) (𝒜.interp_mem_clone s)
    let 𝒞 : FinAlg σ Bool := ⟨gSym⟩
    have hCle : 𝒞.clone ≤ majClone := FinAlg.clone_le_iff.mpr hgSym_mem
    have hCid : 𝒞.IsIdempotent := fun s b => by
      obtain ⟨_, hm, hsd⟩ := mem_majClone_iff.mp (hgSym_mem s)
      exact isIdempotent_of_monotone_selfDual hm hsd b
    let R : Set (A × Bool) := {p | p.1 ∈ B ∨ p.2 = false}
    have hRsub : (𝒜.prod 𝒞).IsSubuniverse R := by
      intro s xs hxs
      by_cases hB : 𝒜.interp s (fun i => (xs i).1) ∈ B
      · exact Or.inl hB
      · right
        let x : Fin (σ.arity s) → Bool := fun i => decide ((xs i).1 ∈ B)
        have hgx : gSym s x = false := by
          cases h : gSym s x
          · rfl
          · exact (hB (hgSym_sim s (fun i => (xs i).1) x (fun i => by simp [x]) h)).elim
        have hle : ∀ i, (xs i).2 = true → x i = true := by
          intro i htrue
          have hmem := (hxs i).resolve_right (by rw [htrue]; decide)
          simp [x, hmem]
        change gSym s (fun i => (xs i).2) = false
        cases hval : gSym s (fun i => (xs i).2)
        · rfl
        · have h1 := (mem_majClone_iff.mp (hgSym_mem s)).2.1 _ x hle hval
          rw [hgx] at h1; exact (Bool.false_ne_true h1).elim
    refine ⟨𝒞, hCle, hCid, hRsub,
      ⟨fun _ => ⟨false, Or.inr rfl⟩, fun b => by
        cases b
        · exact ⟨hBne.some, Or.inr rfl⟩
        · exact ⟨hBne.some, Or.inl hBne.some_mem⟩⟩,
      by ext a; constructor
         · intro ha b; exact Or.inl ha
         · intro ha; exact (ha true).resolve_right (fun h => Bool.noConfusion h)⟩
  -- `(d) → IsTaylorCenter B`:
  have hd_to_Tcent : (∃ 𝒞 : FinAlg σ Bool, 𝒞.clone ≤ majClone ∧ 𝒞.IsIdempotent ∧
        (𝒜.prod 𝒞).IsSubuniverse {p : A × Bool | p.1 ∈ B ∨ p.2 = false} ∧
        IsSubdirect₂ {p : A × Bool | p.1 ∈ B ∨ p.2 = false} ∧
        B = leftCenter {p : A × Bool | p.1 ∈ B ∨ p.2 = false}) →
      𝒜.IsTaylorCenter B := by
    rintro ⟨𝒞, hCle, hCid, hRsub, hRsd, hBeq⟩
    by_cases hCT : 𝒞.IsTaylor
    · -- Lift `𝒞` from `Bool` to `ULift Bool` so universe matches `A : Type v`!
      let 𝒞u : FinAlg σ (ULift.{v} Bool) :=
        ⟨fun s xs => ULift.up (𝒞.interp s (fun i => (xs i).down))⟩
      have h𝒞u_id : 𝒞u.IsIdempotent := fun s b => congrArg ULift.up (hCid s b.down)
      have h𝒞u_T : 𝒞u.IsTaylor := by
        obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes 3
        obtain ⟨t, ht_clo, ht_cyc⟩ := exists_cyclic_of_isTaylor hCid hCT hp (by simp; omega)
        have hlift : ∀ {m} {h : (Fin m → Bool) → Bool}, 𝒞.TermOp m h →
            𝒞u.TermOp m (fun xs => ULift.up (h (fun i => (xs i).down))) := by
          intro m h hh
          induction hh with
          | proj i => exact FinAlg.TermOp.proj i
          | @comp s _ hn' gs _ ih => exact FinAlg.TermOp.comp s hn' ih
        exact (thm_cyclic h𝒞u_id).1.mpr
          ⟨p, hp.one_lt, fun xs => ULift.up (t (fun i => (xs i).down)),
            FinAlg.mem_clone_iff.mpr (hlift (FinAlg.mem_clone_iff.mp ht_clo)),
            fun xs => congrArg ULift.up (ht_cyc (fun i => (xs i).down))⟩
      refine ⟨ULift Bool, inferInstance, ⟨ULift.up false⟩, 𝒞u,
        {p | p.1 ∈ B ∨ p.2.down = false}, h𝒞u_id, h𝒞u_T, ?_, ?_, ?_, ?_⟩
      · intro D ⟨hDsub, f, hf_clo, hf_abs⟩ hDnt
        let D' : Set Bool := {b | ULift.up b ∈ D}
        have hD'nt : IsNontrivial D' := by
          refine ⟨⟨hDnt.1.some.down, hDnt.1.some_mem⟩, fun hall => hDnt.2 ?_⟩
          ext ⟨b⟩; exact ⟨fun _ => trivial, fun _ => show b ∈ D' from hall ▸ Set.mem_univ b⟩
        have hlift : ∀ {m} {h : (Fin m → ULift Bool) → ULift Bool}, 𝒞u.TermOp m h →
            (fun x : Fin m → Bool => (h (fun i => ULift.up (x i))).down) ∈ 𝒞.clone.ops m := by
          intro m h hh
          induction hh with
          | proj i => exact 𝒞.clone.proj i
          | @comp s _ hn' gs _ ih =>
            exact 𝒞.clone.comp (σ.arity_pos s) hn' (𝒞.interp_mem_clone s) ih
        exact no_nontrivial_absorbs2_of_clone_le_majClone hCle D'
          ⟨fun s xs hxs => hDsub s (fun i => ULift.up (xs i)) hxs,
            fun x => (f (fun i => ULift.up (x i))).down,
            hlift (FinAlg.mem_clone_iff.mp hf_clo),
            fun x hx => hf_abs (fun i => ULift.up (x i)) hx⟩ hD'nt
      · intro s xs hxs; exact hRsub s (fun i => ((xs i).1, (xs i).2.down)) hxs
      · exact ⟨fun a => let ⟨b, hb⟩ := hRsd.1 a; ⟨ULift.up b, hb⟩, fun ⟨b⟩ => hRsd.2 b⟩
      · ext a; constructor
        · intro ha ⟨b⟩; exact (hBeq ▸ ha) b
        · intro ha; rw [hBeq]; intro b; exact ha (ULift.up b)
    · -- `𝒞` is NOT Taylor on 2 elements ⇒ `𝒞` is a projection algebra ⇒ `B` is strongly
      -- projective ⇒ rock-paper-scissors algebra witnesses `IsTaylorCenter B`!
      have h𝒞proj : 𝒞.IsProjectionAlg := by
        intro s
        have hterm : ∀ {m} {h : (Fin m → Bool) → Bool}, h ∈ 𝒞.clone.ops m →
            ∃ i : Fin m, ∀ x, h x = x i := by
          intro m h hh
          by_contra hnotp
          -- If `𝒞` is NOT a projection algebra, since `𝒞.clone ≤ majClone`, it has a non-proj
          -- monotone self-dual op ⇒ has `majBoolOp`? Actually, even simpler: on 2 elements,
          -- any non-Taylor idempotent algebra is a projection algebra (from `isTaylor_iff`!).
          have hT_c : ¬ 𝒞.IsTaylor := hCT
          have hproj_ex := (isTaylor_iff_no_subalg_quotient_proj hCid).not.mp hT_c
          push Not at hproj_ex
          obtain ⟨U, hUsub, θ, ⟨eqB⟩, hUproj⟩ := hproj_ex
          have hUcard : 2 ≤ Nat.card U := by
            have hle := Nat.card_le_card_of_surjective (Quotient.mk θ.toSetoid)
              Quotient.mk_surjective
            rw [Nat.card_congr eqB, Nat.card_eq_fintype_card, Fintype.card_bool] at hle
            exact hle
          have hUuniv : U = Set.univ := by
            have : Fintype U := Fintype.ofFinite U
            have hle : Fintype.card U ≤ Fintype.card Bool :=
              Fintype.card_subtype_le _
            rw [Nat.card_eq_fintype_card] at hUcard
            rw [Fintype.card_bool] at hle
            have hcardU : Fintype.card U = 2 := by omega
            ext b; simp only [Set.mem_univ, iff_true]
            by_contra hb
            have hsub : Finset.univ.filter (· ∈ U) ⊆ Finset.univ.erase b := by
              intro x hx
              exact Finset.mem_erase.mpr
                ⟨fun he => hb (he ▸ (Finset.mem_filter.mp hx).2), Finset.mem_univ _⟩
            have hlt := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
              Fintype.card_bool, ← Fintype.card_subtype] at hlt
            have hce : Fintype.card { x // x ∈ U } = Fintype.card U :=
              Fintype.card_congr (Equiv.refl _)
            omega
          have hθbot : ∀ x y : U, θ.rel x y → x = y := by
            intro x y hxy
            by_contra hne
            have hqle : Nat.card (Quotient θ.toSetoid) < Nat.card U := by
              have : Fintype U := Fintype.ofFinite U
              have : Fintype (Quotient θ.toSetoid) := Fintype.ofFinite _
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
              let f : U → Quotient θ.toSetoid := Quotient.mk θ.toSetoid
              have hnotinj : ¬ Function.Injective f := fun hinj => hne (hinj (Quotient.sound hxy))
              have hcard_img : (Finset.univ.image f).card < (Finset.univ : Finset U).card := by
                by_contra hge; push Not at hge
                have hcard_eq : (Finset.univ.image f).card = (Finset.univ : Finset U).card :=
                  le_antisymm Finset.card_image_le hge
                exact hnotinj fun a b hab =>
                  Finset.injOn_of_card_image_eq hcard_eq (Finset.mem_univ a) (Finset.mem_univ b) hab
              have himg_eq : Finset.univ.image f = Finset.univ := by
                ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
                exact Quotient.exists_rep q
              rw [himg_eq, Finset.card_univ, Finset.card_univ] at hcard_img
              exact hcard_img
            have hcardU : Nat.card U ≤ 2 := by
              have hle : Fintype.card U ≤ Fintype.card Bool := Fintype.card_subtype_le _
              rw [Nat.card_eq_fintype_card]; rwa [Fintype.card_bool] at hle
            rw [Nat.card_congr eqB, Nat.card_eq_fintype_card, Fintype.card_bool] at hqle
            omega
          have hCproj_all : 𝒞.IsProjectionAlg := by
            intro s'
            obtain ⟨i, hi⟩ := hUproj s'
            refine ⟨i, fun x => ?_⟩
            have hq := hi (fun r => Quotient.mk θ.toSetoid ⟨x r, hUuniv ▸ Set.mem_univ _⟩)
            rw [FinAlg.quotient_interp_mk] at hq
            have hrel : θ.rel ((𝒞.restrict U hUsub).interp s'
                (fun r => ⟨x r, hUuniv ▸ Set.mem_univ _⟩)) ⟨x i, hUuniv ▸ Set.mem_univ _⟩ :=
              @Quotient.exact _ θ.toSetoid _ _ hq
            exact congrArg Subtype.val (hθbot _ _ hrel)
          have hmem_p : h ∈ (Clone.projClone Bool).ops m := by
            rw [← (FinAlg.isProjectionAlg_iff_clone_eq 𝒞).mp hCproj_all]; exact hh
          exact hnotp (Set.mem_ofPred.mp hmem_p)
        exact hterm (𝒞.interp_mem_clone s)
      -- Therefore `B` is projective, hence strongly projective!
      have hBproj : 𝒜.IsProjective B := by
        have hBsub : 𝒜.IsSubuniverse B := by
          intro s a ha
          have hpair := hRsub s (fun i => (a i, true)) (fun i => Or.inl (ha i))
          change 𝒜.interp s a ∈ B ∨ 𝒞.interp s (fun _ => true) = false at hpair
          rw [hCid s true] at hpair
          exact hpair.resolve_right (by decide)
        intro n f hf
        have hft : 𝒜.TermOp n f := FinAlg.mem_clone_iff.mp hf
        have hsim_proj : ∀ {m} {h : (Fin m → A) → A}, 𝒜.TermOp m h →
            ∃ i : Fin m, ∀ a : Fin m → A, a i ∈ B → h a ∈ B := by
          intro m h hh
          induction hh with
          | proj i => exact ⟨i, fun a ha => ha⟩
          | @comp s _ hn' gs _ ih =>
            obtain ⟨r₀, hr₀⟩ := h𝒞proj s
            obtain ⟨i₀, hi₀⟩ := ih r₀
            refine ⟨i₀, fun a hai₀ => ?_⟩
            have hgr : gs r₀ a ∈ B := hi₀ a hai₀
            have hpair := hRsub s (fun r => (gs r a, decide (r = r₀))) fun r => by
              by_cases hr : r = r₀
              · subst hr; exact Or.inl hgr
              · exact Or.inr (by simp [hr])
            change 𝒜.interp s (fun r => gs r a) ∈ B ∨
              𝒞.interp s (fun r => decide (r = r₀)) = false at hpair
            rw [hr₀] at hpair
            exact hpair.resolve_right (by simp)
        exact hsim_proj hft
      have hBsp : 𝒜.IsStronglyProjective B := (thm_bin_abs hid hMT B).2.2.mp hBproj
      -- Now build the rock-paper-scissors Taylor center witness!
      by_cases hBuniv : B = Set.univ
      · refine ⟨ULift.{v} PUnit, inferInstance, ⟨ULift.up PUnit.unit⟩,
          ⟨fun _ _ => ULift.up PUnit.unit⟩, Set.univ, fun _ _ => rfl, ?_, ?_,
          fun _ _ _ => trivial, ⟨fun _ => ⟨ULift.up PUnit.unit, trivial⟩,
            fun _ => ⟨hBne.some, trivial⟩⟩, ?_⟩
        · intro m S hS θ ⟨⟨eqB⟩, _⟩
          have hcard1 : Nat.card (Quotient θ.toSetoid) ≤ 1 := by
            have hle : Nat.card (Quotient θ.toSetoid) ≤ Nat.card S :=
              Nat.card_le_card_of_surjective _ Quotient.mk_surjective
            have : Fintype S := Fintype.ofFinite S
            have hS1 : Nat.card S ≤ 1 := by
              rw [Nat.card_eq_fintype_card]
              exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
            omega
          rw [Nat.card_congr eqB, Nat.card_eq_fintype_card, Fintype.card_bool] at hcard1
          omega
        · intro D _ ⟨⟨d, hd⟩, hprop⟩
          apply hprop; ext x; exact ⟨fun _ => trivial, fun _ => Subsingleton.elim x d ▸ hd⟩
        · rw [hBuniv]; ext a; simp [mem_leftCenter_iff]
      · have hAnotB : ∃ a : A, a ∉ B := by
          by_contra hall; push Not at hall; exact hBuniv (Set.eq_univ_of_forall hall)
        obtain ⟨aOut, haOut⟩ := hAnotB
        let essList : ∀ s : σ.Sym, List (Fin (σ.arity s)) := fun s =>
          (List.finRange (σ.arity s)).filter fun i => decide (IsEssentialCoord (𝒜.interp s) i)
        let 𝒞r : FinAlg σ (Fin 3) :=
          ⟨fun s x =>
            if (essList s).length = 0 then rpsFoldList (List.finRange (σ.arity s)) x
            else rpsFoldList (essList s) x⟩
        have h𝒞r_le : 𝒞r.clone ≤ (FinAlg.ofOp (by decide : 0 < 2) rpsOp).clone := by
          rw [FinAlg.clone_le_iff]
          intro s
          dsimp only [𝒞r]
          split_ifs with h0
          · exact rpsFoldList_mem_rpsClone (σ.arity_pos s) _ (by
              intro h; have hlen := congrArg List.length h
              simp only [List.length_finRange, List.length_nil] at hlen
              have := σ.arity_pos s; omega)
          · exact rpsFoldList_mem_rpsClone (σ.arity_pos s) _ (by
              intro h; rw [h] at h0; exact h0 rfl)
        have h𝒞r_id : 𝒞r.IsIdempotent := fun s a => by
          dsimp only [𝒞r]
          split_ifs with h0
          · exact rpsFoldList_idemp _ (by
              intro h; have hlen := congrArg List.length h
              simp only [List.length_finRange, List.length_nil] at hlen
              have := σ.arity_pos s; omega) a
          · exact rpsFoldList_idemp _ (by intro h; rw [h] at h0; exact h0 rfl) a
        have h𝒞r_T : 𝒞r.IsTaylor := by
          have hex2 : ∃ s : σ.Sym, 2 ≤ (essList s).length := by
            by_contra hno; push Not at hno
            have hAproj : 𝒜.IsProjectionAlg := by
              intro s
              by_cases hex1 : ∃ i : Fin (σ.arity s), IsEssentialCoord (𝒜.interp s) i
              · obtain ⟨i₀, hi₀⟩ := hex1
                refine ⟨i₀, fun a => ?_⟩
                have hunique : ∀ j, IsEssentialCoord (𝒜.interp s) j → j = i₀ := by
                  intro j hj
                  by_contra hne
                  have hi_mem : i₀ ∈ essList s := List.mem_filter.mpr
                    ⟨List.mem_finRange i₀, decide_eq_true hi₀⟩
                  have hj_mem : j ∈ essList s := List.mem_filter.mpr
                    ⟨List.mem_finRange j, decide_eq_true hj⟩
                  have hnd : (essList s).Nodup := (List.nodup_finRange _).filter _
                  have h2 : 2 ≤ (essList s).length := by
                    have hsub : ({i₀, j} : Finset (Fin (σ.arity s))) ⊆ (essList s).toFinset := by
                      intro x hx
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
                    have hc := Finset.card_le_card hsub
                    rw [Finset.card_pair (Ne.symm hne), List.toFinset_card_of_nodup hnd] at hc
                    exact hc
                  exact Nat.not_lt.mpr h2 (hno s)
                have hconst := op_eq_of_eq_on_essential (𝒜.interp s) (u := a) (v := fun _ => a i₀)
                  (fun j hj => by rw [hunique j hj])
                rw [hconst, hid s (a i₀)]
              · push Not at hex1
                refine ⟨⟨0, σ.arity_pos s⟩, fun a => ?_⟩
                have hconst := op_eq_of_eq_on_essential (𝒜.interp s) (u := a)
                  (v := fun _ => a ⟨0, σ.arity_pos s⟩) (fun j hj => (hex1 j hj).elim)
                rw [hconst, hid s]
            -- A projection algebra on `≥ 2` elements is NOT Taylor (`{bIn, aOut}` is a 2-elt
            -- subalg)!
            obtain ⟨bIn, hbIn⟩ := hBne
            have hne_ba : bIn ≠ aOut := fun he => haOut (he ▸ hbIn)
            let U2 : Set A := {bIn, aOut}
            have hU2sub : 𝒜.IsSubuniverse U2 := fun s a ha => by
              obtain ⟨i, hi⟩ := hAproj s; rw [hi a]; exact ha i
            let e2 : U2 ≃ Bool :=
              { toFun := fun x => decide (x.1 = aOut)
                invFun := fun b => if b then ⟨aOut, Or.inr rfl⟩ else ⟨bIn, Or.inl rfl⟩
                left_inv := fun ⟨x, hx⟩ => by
                  rcases hx with rfl | rfl <;> simp [hne_ba]
                right_inv := fun b => by cases b <;> simp [hne_ba] }
            let botU2 := FinAlg.Congruence.bot (𝒜.restrict U2 hU2sub)
            let eqQ : Quotient botU2.toSetoid ≃ Bool :=
              (Equiv.ofBijective (Quotient.lift id fun _ _ h => h)
                ⟨fun q₁ q₂ h => by
                  induction q₁ using Quotient.ind with | _ x =>
                  induction q₂ using Quotient.ind with | _ y =>
                  exact congrArg (Quotient.mk _) h,
                 fun x => ⟨Quotient.mk _ x, rfl⟩⟩).trans e2
            have hQproj : ((𝒜.restrict U2 hU2sub).quotient botU2).IsProjectionAlg := by
              intro s
              obtain ⟨i, hi⟩ := hAproj s
              refine ⟨i, fun q => ?_⟩
              choose x hx using fun r => Quotient.exists_rep (q r)
              have hq : q = fun r => Quotient.mk _ (x r) := funext fun r => (hx r).symm
              rw [hq, FinAlg.quotient_interp_mk]
              congr 1; apply Subtype.ext; exact hi (fun r => (x r).1)
            exact (isTaylor_iff_no_subalg_quotient_proj hid).mp hMT.1 U2 hU2sub botU2
              ⟨⟨eqQ⟩, hQproj⟩
          obtain ⟨s, hs2⟩ := hex2
          have hne0 : (essList s).length ≠ 0 := by omega
          have hnd : (essList s).Nodup := (List.nodup_finRange _).filter _
          obtain ⟨i₀, hi₀⟩ : ∃ i, i ∈ essList s := by
            cases h : essList s
            · rw [h] at hs2; simp at hs2
            · exact ⟨_, List.mem_cons_self⟩
          have hrps_in : rpsOp ∈ 𝒞r.clone.ops 2 := by
            have hmin := 𝒞r.clone.minor (σ.arity_pos s) (by decide : 0 < 2) (𝒞r.interp_mem_clone s)
              (fun j => if j = i₀ then (0 : Fin 2) else 1)
            convert hmin using 1
            funext q
            change rpsOp q = 𝒞r.interp s (fun j => q (if j = i₀ then 0 else 1))
            have harg : (fun j : Fin (σ.arity s) => q (if j = i₀ then 0 else 1)) =
                fun j => if j = i₀ then q 0 else q 1 := by funext j; split_ifs <;> rfl
            dsimp only [𝒞r]
            simp only [hne0, ↓reduceIte]
            rw [harg, rpsFoldList_minor_rps (essList s) i₀ hnd hi₀ hs2 (q 0) (q 1)]
            congr 1; ext r; fin_cases r <;> rfl
          exact (thm_cyclic h𝒞r_id).1.mpr ⟨2, by decide, rpsOp, hrps_in, fun q => by
            have hq : q = ![q 0, q 1] := by ext r; fin_cases r <;> rfl
            have hqs : (fun i => q (cycShift i)) = ![q 1, q 0] := by ext r; fin_cases r <;> rfl
            rw [hqs]; conv_lhs => rw [hq]
            exact rpsOp_comm (q 0) (q 1)⟩
        let 𝒞u : FinAlg σ (ULift.{v} (Fin 3)) :=
          ⟨fun s xs => ULift.up (𝒞r.interp s (fun i => (xs i).down))⟩
        have h𝒞u_id : 𝒞u.IsIdempotent := fun s b => congrArg ULift.up (h𝒞r_id s b.down)
        have h𝒞u_T : 𝒞u.IsTaylor := by
          obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes 5
          obtain ⟨t, ht_clo, ht_cyc⟩ := exists_cyclic_of_isTaylor h𝒞r_id h𝒞r_T hp (by simp; omega)
          have hlift : ∀ {m} {h : (Fin m → Fin 3) → Fin 3}, 𝒞r.TermOp m h →
              𝒞u.TermOp m (fun xs => ULift.up (h (fun i => (xs i).down))) := by
            intro m h hh
            induction hh with
            | proj i => exact FinAlg.TermOp.proj i
            | @comp s _ hn' gs _ ih => exact FinAlg.TermOp.comp s hn' ih
          exact (thm_cyclic h𝒞u_id).1.mpr
            ⟨p, hp.one_lt, fun xs => ULift.up (t (fun i => (xs i).down)),
              FinAlg.mem_clone_iff.mpr (hlift (FinAlg.mem_clone_iff.mp ht_clo)),
              fun xs => congrArg ULift.up (ht_cyc (fun i => (xs i).down))⟩
        refine ⟨ULift.{v} (Fin 3), inferInstance, ⟨ULift.up 0⟩, 𝒞u,
          {p | p.1 ∈ B ∨ p.2.down = 0}, h𝒞u_id, h𝒞u_T, ?_, ?_, ?_, ?_⟩
        · intro D ⟨hDsub, f, hf_clo, hf_abs⟩ hDnt
          let D' : Set (Fin 3) := {b | ULift.up b ∈ D}
          have hD'nt : IsNontrivial D' := by
            refine ⟨⟨hDnt.1.some.down, hDnt.1.some_mem⟩, fun hall => hDnt.2 ?_⟩
            ext ⟨b⟩; exact ⟨fun _ => trivial, fun _ => show b ∈ D' from hall ▸ Set.mem_univ b⟩
          have hlift : ∀ {m} {h : (Fin m → ULift (Fin 3)) → ULift (Fin 3)}, 𝒞u.TermOp m h →
              (fun x : Fin m → Fin 3 => (h (fun i => ULift.up (x i))).down) ∈ 𝒞r.clone.ops m := by
            intro m h hh
            induction hh with
            | proj i => exact 𝒞r.clone.proj i
            | @comp s _ hn' gs _ ih =>
              exact 𝒞r.clone.comp (σ.arity_pos s) hn' (𝒞r.interp_mem_clone s) ih
          exact no_nontrivial_absorbs2_of_clone_le_rps h𝒞r_le D'
            ⟨fun s xs hxs => hDsub s (fun i => ULift.up (xs i)) hxs,
              fun x => (f (fun i => ULift.up (x i))).down,
              hlift (FinAlg.mem_clone_iff.mp hf_clo),
              fun x hx => hf_abs (fun i => ULift.up (x i)) hx⟩ hD'nt
        · intro s xs hxs
          by_cases hlen : (essList s).length = 0
          · -- No essential coords: `𝒜.interp s` is constant, impossible on `Nontrivial A`!
            exfalso
            have hnotess : ∀ i, ¬ IsEssentialCoord (𝒜.interp s) i := fun i hi => by
              have hmem : i ∈ essList s := List.mem_filter.mpr
                ⟨List.mem_finRange i, decide_eq_true hi⟩
              cases h : essList s
              · rw [h] at hmem; exact List.not_mem_nil hmem
              · rw [h] at hlen; simp at hlen
            obtain ⟨bIn, hbIn⟩ := hBne
            have h1 := op_eq_of_eq_on_essential (𝒜.interp s) (u := fun _ => bIn)
              (v := fun _ => aOut) (fun i hi => (hnotess i hi).elim)
            rw [hid s bIn, hid s aOut] at h1
            exact haOut (h1 ▸ hbIn)
          · by_cases hexB : ∃ i ∈ essList s, (xs i).1 ∈ B
            · obtain ⟨i, hi_mem, hiB⟩ := hexB
              have hi_ess : IsEssentialCoord (𝒜.interp s) i :=
                of_decide_eq_true (List.mem_filter.mp hi_mem).2
              exact Or.inl (hBsp (σ.arity s) (𝒜.interp s) (𝒜.interp_mem_clone s) i hi_ess
                (fun r => (xs r).1) hiB)
            · push Not at hexB
              right
              change (𝒞r.interp s fun r => (xs r).2.down) = 0
              dsimp only [𝒞r]
              simp only [hlen, ↓reduceIte]
              exact rpsFoldList_const_on_mem (essList s)
                (by intro h; rw [h] at hlen; exact hlen rfl)
                (fun r => (xs r).2.down) 0 fun i hi => (hxs i).resolve_left (hexB i hi)
        · exact ⟨fun a => ⟨ULift.up 0, Or.inr rfl⟩,
            fun ⟨c⟩ => ⟨hBne.some, Or.inl hBne.some_mem⟩⟩
        · ext a; constructor
          · intro ha ⟨c⟩; exact Or.inl ha
          · intro ha
            exact (ha (ULift.up 1)).resolve_right (fun h => (by decide : (1 : Fin 3) ≠ 0) h)
  have hd_to_cent : (∃ 𝒞 : FinAlg σ Bool, 𝒞.clone ≤ majClone ∧ 𝒞.IsIdempotent ∧
        (𝒜.prod 𝒞).IsSubuniverse {p : A × Bool | p.1 ∈ B ∨ p.2 = false} ∧
        IsSubdirect₂ {p : A × Bool | p.1 ∈ B ∨ p.2 = false} ∧
        B = leftCenter {p : A × Bool | p.1 ∈ B ∨ p.2 = false}) →
      𝒜.IsCenter B := fun h => hTcent_to_cent (hd_to_Tcent h)
  exact ⟨hbase.1,
    ⟨fun h => hd_to_cent (ha_to_d h), hcent_to_3⟩,
    ⟨fun h => hd_to_Tcent (ha_to_d h), fun h => hcent_to_3 (hTcent_to_cent h)⟩,
    ⟨ha_to_d, fun h => hcent_to_3 (hd_to_cent h)⟩⟩

/-- Theorem 5.9 (singleton clause, `thm:center_abs`): for a singleton `{b}` in a finite idempotent
minimal Taylor algebra `𝒜`, `{b} ◁ 𝒜` iff `{b} ◁_3 𝒜`. -/
theorem thm_center_abs_singleton {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor) (b : A) :
    𝒜.AbsorbsAny {b} ↔ 𝒜.Absorbs 3 {b} := by
  constructor
  · intro habs
    apply prop_getting3abs hid habs
    intro a ha hmem
    have hne : a ≠ b := ha
    -- `(a, a) ∈ Sg_{𝒜^2}({(a, b), (b, a)})` yields binary `t` acting as semilattice with top `a`.
    let gen : Fin 2 → A × A := ![(a, b), (b, a)]
    have hrange : ({a} ×ˢ {b} ∪ {b} ×ˢ {a} : Set (A × A)) = Set.range gen := by
      ext ⟨x, y⟩; constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · rintro ⟨i, hi⟩
        fin_cases i
        · left; simpa [gen] using hi.symm
        · right; simpa [gen] using hi.symm
    rw [hrange, (𝒜.prod 𝒜).mem_sg_range_iff (by decide : 0 < 2)] at hmem
    obtain ⟨tP, htP_term, htPeq⟩ := hmem
    have hprod_extract : ∀ {m} {h : (Fin m → A × A) → A × A}, (𝒜.prod 𝒜).TermOp m h →
        ∃ t : (Fin m → A) → A, 𝒜.TermOp m t ∧
          ∀ ps : Fin m → A × A, h ps = (t (fun i => (ps i).1), t (fun i => (ps i).2)) := by
      intro m h hh
      induction hh with
      | proj i => exact ⟨fun u => u i, FinAlg.TermOp.proj i, fun _ => rfl⟩
      | @comp s _ hn' gs _ ih =>
        choose ts hts hteq using ih
        refine ⟨fun u => 𝒜.interp s (fun r => ts r u), FinAlg.TermOp.comp s hn' hts, fun ps => ?_⟩
        ext
        · simp [FinAlg.prod_interp_fst, hteq]
        · simp [FinAlg.prod_interp_snd, hteq]
    obtain ⟨t, ht_term, ht_prod⟩ := hprod_extract htP_term
    have ht_clo : t ∈ 𝒜.clone.ops 2 := FinAlg.mem_clone_iff.mpr ht_term
    have htab : t ![a, b] = a := by
      have h := congrArg Prod.fst ((ht_prod gen).symm.trans htPeq)
      change t (fun i => (gen i).1) = a at h
      convert h using 1; congr 1; ext i; fin_cases i <;> rfl
    have htba : t ![b, a] = a := by
      have h := congrArg Prod.snd ((ht_prod gen).symm.trans htPeq)
      change t (fun i => (gen i).2) = a at h
      convert h using 1; congr 1; ext i; fin_cases i <;> rfl
    have htaa : t ![a, a] = a := by
      convert ht_term.idempotent hid a using 1; congr 1; ext i; fin_cases i <;> rfl
    have htbb : t ![b, b] = b := by
      convert ht_term.idempotent hid b using 1; congr 1; ext i; fin_cases i <;> rfl
    let U : Set A := {a, b}
    have hUt : (FinAlg.ofOp (by decide : 0 < 2) t).IsSubuniverse U := by
      intro s x hx; cases s
      have hx0 := hx (0 : Fin 2); have hx1 := hx (1 : Fin 2)
      have hxeq : x = ![x (0 : Fin 2), x (1 : Fin 2)] := by ext i; fin_cases i <;> rfl
      change t x ∈ U; rw [hxeq]
      rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1 <;> rw [h0, h1]
      · exact Or.inl htaa
      · exact Or.inl htab
      · exact Or.inl htba
      · exact Or.inr htbb
    let 𝒯 := (FinAlg.ofOp (by decide : 0 < 2) t).restrict U hUt
    have h𝒯id : 𝒯.IsIdempotent := fun _ x => Subtype.ext (ht_term.idempotent hid x.1)
    have h𝒯cyc : IsCyclic (𝒯.interp PUnit.unit) := by
      intro x
      apply Subtype.ext
      have hx0 := (x (0 : Fin 2)).2; have hx1 := (x (1 : Fin 2)).2
      have h1 : (fun i : Fin 2 => (x i).1) = ![(x (0 : Fin 2)).1, (x (1 : Fin 2)).1] := by
        ext i; fin_cases i <;> rfl
      have h2 : (fun i : Fin 2 => (x (cycShift i)).1) =
          ![(x (1 : Fin 2)).1, (x (0 : Fin 2)).1] := by
        ext i; fin_cases i <;> rfl
      change t (fun i => (x i).1) = t (fun i => (x (cycShift i)).1)
      rw [h1, h2]
      rcases hx0 with h0 | h0 <;> rcases hx1 with h1' | h1' <;> rw [h0, h1']
      · exact htab.trans htba.symm
      · exact htba.trans htab.symm
    have h𝒯T : 𝒯.IsTaylor := (thm_cyclic h𝒯id).1.mpr
      ⟨2, by decide, 𝒯.interp PUnit.unit, 𝒯.interp_mem_clone PUnit.unit, h𝒯cyc⟩
    have hUsub : 𝒜.IsSubuniverse U := ff_TMsubs hid hMT (by decide : 0 < 2) ht_clo hUt h𝒯T
    let ℬ := 𝒜.restrict U hUsub
    have hℬid : ℬ.IsIdempotent := fun s x => Subtype.ext (hid s x.1)
    have hℬMT : ℬ.IsMinimalTaylor := prop_MinimalVariety_restrict hid hMT hUsub
    obtain ⟨tB, htB_term, htB_eq⟩ := termOp_restrict_spec hUsub ht_term
    have htB_cyc : IsCyclic tB := by
      intro x; apply Subtype.ext; rw [htB_eq, htB_eq]
      exact congrArg Subtype.val (h𝒯cyc x)
    have hℬgen := clone_eq_of_isMinimalTaylor_cyclic hℬid hℬMT (by decide : 1 < 2)
      (FinAlg.mem_clone_iff.mpr htB_term) htB_cyc
    obtain ⟨_, m, f, hf_clo, hf_abs⟩ := habs
    obtain ⟨fB, hfB_term, hfB_eq⟩ :=
      termOp_restrict_spec hUsub (FinAlg.mem_clone_iff.mp hf_clo)
    have hfB_t : (FinAlg.ofOp (by decide : 0 < 2) tB).TermOp m fB := by
      rw [← FinAlg.mem_clone_iff, hℬgen]; exact FinAlg.mem_clone_iff.mpr hfB_term
    -- Every `h` built from `tB` depends on a nonempty set of coordinates, and returns `a` if any
    -- of those coordinates is `a`!
    have hsemi : ∀ {k} {h : (Fin k → U) → U}, (FinAlg.ofOp (by decide : 0 < 2) tB).TermOp k h →
        ∃ i : Fin k, ∀ x : Fin k → U, (x i).1 = a → (h x).1 = a := by
      intro k h hh
      induction hh with
      | proj i => exact ⟨i, fun _ hx => hx⟩
      | @comp s _ _ gs _ ih =>
        cases s
        obtain ⟨i, hi⟩ := ih (0 : Fin 2)
        refine ⟨i, fun x hxi => ?_⟩
        change (tB (fun r => gs r x)).1 = a
        rw [htB_eq]
        have h0 : (gs (0 : Fin 2) x).1 = a := hi x hxi
        have h1 := (gs (1 : Fin 2) x).2
        have hfun : (fun r : Fin 2 => (gs r x).1) =
            ![(gs (0 : Fin 2) x).1, (gs (1 : Fin 2) x).1] := by
          ext r; fin_cases r <;> rfl
        rw [hfun, h0]
        rcases h1 with h1 | h1 <;> rw [h1]
        · exact htaa
        · exact htab
    obtain ⟨i₀, hi₀⟩ := hsemi hfB_t
    let u : Fin m → U := Function.update (fun _ => ⟨b, Or.inr rfl⟩) i₀ ⟨a, Or.inl rfl⟩
    have ha_out : (fB u).1 = a := hi₀ u (by simp [u])
    have hb_out : (fB u).1 = b := by
      rw [hfB_eq]
      exact hf_abs (fun j => (u j).1) fun j₁ j₂ hjne => by
        by_cases h1 : j₁ = i₀
        · subst h1; exact Or.inr (by simp [u, Function.update_of_ne hjne.symm])
        · exact Or.inl (by simp [u, Function.update_of_ne h1])
    exact hne (ha_out.symm.trans hb_out)
  · rintro ⟨hsub, f, hf⟩; exact ⟨hsub, 3, f, hf⟩

/-! ### Proposition 5.11 (`prop:3_abs_intersect`) -/

/-- Proposition 5.11 (`prop:3_abs_intersect`): if `B, C ◁_3 𝒜` in a finite idempotent minimal
Taylor algebra `𝒜`:
1. `B ∪ C ≤ 𝒜`;
2. if `(B ∩ C).Nonempty`, then `B ∩ C ◁_3 𝒜`;
3. if `B ∩ C = ∅` and `B, C` are nonempty, then `B² ∪ C²` is a congruence on `𝒜|_{B ∪ C}` whose
   quotient is term-equivalent to the two-element majority algebra `(Bool; maj)`. -/
theorem prop_3_abs_intersect {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor)
    {B C : Set A} (hB : 𝒜.Absorbs 3 B) (hC : 𝒜.Absorbs 3 C) :
    𝒜.IsSubuniverse (B ∪ C) ∧
    ((B ∩ C).Nonempty → 𝒜.Absorbs 3 (B ∩ C)) ∧
    (B.Nonempty → C.Nonempty → B ∩ C = ∅ →
      ∀ hBC : 𝒜.IsSubuniverse (B ∪ C),
        ∃ θ : (𝒜.restrict (B ∪ C) hBC).Congruence,
          (∀ x y : ↥(B ∪ C), θ.rel x y ↔ (x.1 ∈ B ∧ y.1 ∈ B) ∨ (x.1 ∈ C ∧ y.1 ∈ C)) ∧
          ∃ e : Quotient θ.toSetoid ≃ Bool,
            ((𝒜.restrict (B ∪ C) hBC).quotient θ).clone.mapEquiv e = majClone) := by
  classical
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max (Nat.card A + 1) 3)
  have hcard : Nat.card A < p := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hpge)
  have hp3 : 3 ≤ p := (le_max_right _ _).trans hpge
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  obtain ⟨t, ht_mem, ht_cyc, ht_sim⟩ := exists_cyclic_simB_majOdd hid hMT hp hcard hp3
  have ht_gen := clone_eq_of_isMinimalTaylor_cyclic hid hMT hp.one_lt ht_mem ht_cyc
  have htB : FinAlg.SimB B t (majOdd p) := ht_sim B hB
  have htC : FinAlg.SimB C t (majOdd p) := ht_sim C hC
  have ht_union : ∀ a : Fin p → A, (∀ i, a i ∈ B ∪ C) → t a ∈ B ∪ C := by
    intro a ha
    let SB : Finset (Fin p) := Finset.univ.filter fun i => a i ∈ B
    let SC : Finset (Fin p) := Finset.univ.filter fun i => a i ∈ C
    have hunion : SB ∪ SC = Finset.univ := by
      ext i; simp only [SB, SC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact ha i
    have hsum : p ≤ SB.card + SC.card := by
      have hle := Finset.card_union_le SB SC
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hle
      exact hle
    by_cases hBgt : p / 2 < SB.card
    · left
      exact htB a (fun i => decide (a i ∈ B)) (fun i => by simp)
        ((majOdd_eq_true_iff _ _).mpr hBgt)
    · right
      have hCgt : p / 2 < SC.card := by omega
      exact htC a (fun i => decide (a i ∈ C)) (fun i => by simp)
        ((majOdd_eq_true_iff _ _).mpr hCgt)
  have hBCsub : 𝒜.IsSubuniverse (B ∪ C) := by
    intro sym a ha
    have hsym_t : (FinAlg.ofOp hp.pos t).TermOp (σ.arity sym) (𝒜.interp sym) := by
      rw [← FinAlg.mem_clone_iff, ht_gen]; exact 𝒜.interp_mem_clone sym
    have hsub_t : (FinAlg.ofOp hp.pos t).IsSubuniverse (B ∪ C) := fun _ => ht_union
    exact hsub_t.termOp hsym_t ha
  refine ⟨hBCsub, fun _ => ?_, fun hBne hCne hdisj hBC => ?_⟩
  · -- Part (2): `f(x, y, z) = t(x^r, y^r, z)` (`r = p / 2`) witnesses both `B ◁_3` and `C ◁_3`!
    let r := p / 2
    have hpr : p = 2 * r + 1 := by omega
    have hr1 : 1 ≤ r := by omega
    let idx : Fin p → Fin 3 := fun i => if i.1 < r then 0 else if i.1 < 2 * r then 1 else 2
    let f : (Fin 3 → A) → A := fun q => t (q ∘ idx)
    have hf_clo : f ∈ 𝒜.clone.ops 3 := 𝒜.clone.minor hp.pos (by decide : 0 < 3) ht_mem idx
    have hcount_pair : ∀ (S : Set A) (hS : FinAlg.SimB S t (majOdd p)) (q : Fin 3 → A),
        (∀ i j : Fin 3, i ≠ j → q i ∈ S ∨ q j ∈ S) → f q ∈ S := by
      intro S hS q hq
      apply hS (q ∘ idx) (fun i => decide (q (idx i) ∈ S)) (fun _ => by simp)
      rw [majOdd_eq_true_iff]
      let good : Finset (Fin p) := Finset.univ.filter fun i => decide (q (idx i) ∈ S) = true
      have hcard_lt : ∀ {c₁ c₂ : Fin 3}, c₁ ≠ c₂ → q c₁ ∈ S → q c₂ ∈ S → r < good.card := by
        intro c₁ c₂ hne hc₁ hc₂
        let A0 : Finset (Fin p) := Finset.univ.filter fun i => i.1 < r
        let A1 : Finset (Fin p) := Finset.univ.filter fun i => r ≤ i.1 ∧ i.1 < 2 * r
        let A2 : Finset (Fin p) := {⟨2 * r, by omega⟩}
        have hA0 : A0.card = r := by
          let emb : Fin r ↪ Fin p := ⟨fun k => ⟨k.1, by have := k.2; omega⟩,
            fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          have himg : Finset.univ.map emb = A0 := by
            ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, A0, Finset.mem_filter, emb]
            exact ⟨fun ⟨k, hk⟩ => by rw [← hk]; exact k.2, fun h => ⟨⟨i.1, h⟩, Fin.ext rfl⟩⟩
          rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hA1 : A1.card = r := by
          let emb : Fin r ↪ Fin p := ⟨fun k => ⟨r + k.1, by have := k.2; omega⟩,
            fun a b h => Fin.ext (by have hv : r + a.1 = r + b.1 := congrArg Fin.val h; omega)⟩
          have himg : Finset.univ.map emb = A1 := by
            ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, A1, Finset.mem_filter, emb]
            exact ⟨fun ⟨k, hk⟩ => by
                rw [← hk]
                exact ⟨Nat.le_add_right r k.1, by
                  have := k.2; change r + k.1 < 2 * r; omega⟩,
              fun ⟨h1, h2⟩ =>
                ⟨⟨i.1 - r, by omega⟩, Fin.ext (by change r + (i.1 - r) = i.1; omega)⟩⟩
          rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hA2 : A2.card = 1 := Finset.card_singleton _
        have hsub_of : ∀ c : Fin 3, q c ∈ S →
            (match c with | 0 => A0 | 1 => A1 | 2 => A2) ⊆ good := by
          intro c hc i hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ?_⟩
          fin_cases c
          · have hlt := (Finset.mem_filter.mp hi).2
            simpa [idx, hlt] using hc
          · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
            have hnot : ¬ i.1 < r := by omega
            simpa [idx, hnot, h2] using hc
          · rw [Finset.mem_singleton.mp hi]
            have h1 : ¬ 2 * r < r := by omega
            have h2 : ¬ 2 * r < 2 * r := by omega
            simpa [idx, h1, h2] using hc
        have hd01 : Disjoint A0 A1 := Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
        have hd02 : Disjoint A0 A2 := Finset.disjoint_right.mpr fun i hi hi0 => by
          rw [Finset.mem_singleton.mp hi] at hi0
          have hlt := (Finset.mem_filter.mp hi0).2; change 2 * r < r at hlt; omega
        have hd12 : Disjoint A1 A2 := Finset.disjoint_right.mpr fun i hi hi1 => by
          rw [Finset.mem_singleton.mp hi] at hi1
          have hlt := (Finset.mem_filter.mp hi1).2; change r ≤ 2 * r ∧ 2 * r < 2 * r at hlt; omega
        fin_cases c₁ <;> fin_cases c₂
        · exact (hne rfl).elim
        · have hle := Finset.card_le_card (Finset.union_subset (hsub_of 0 hc₁) (hsub_of 1 hc₂))
          rw [Finset.card_union_of_disjoint hd01, hA0, hA1] at hle; omega
        · have hle := Finset.card_le_card (Finset.union_subset (hsub_of 0 hc₁) (hsub_of 2 hc₂))
          rw [Finset.card_union_of_disjoint hd02, hA0, hA2] at hle; omega
        · have hle := Finset.card_le_card (Finset.union_subset (hsub_of 1 hc₁) (hsub_of 0 hc₂))
          rw [Finset.card_union_of_disjoint hd01.symm, hA1, hA0] at hle; omega
        · exact (hne rfl).elim
        · have hle := Finset.card_le_card (Finset.union_subset (hsub_of 1 hc₁) (hsub_of 2 hc₂))
          rw [Finset.card_union_of_disjoint hd12, hA1, hA2] at hle; omega
        · have hle := Finset.card_le_card (Finset.union_subset (hsub_of 2 hc₁) (hsub_of 0 hc₂))
          rw [Finset.card_union_of_disjoint hd02.symm, hA2, hA0] at hle; omega
        · have hle := Finset.card_le_card (Finset.union_subset (hsub_of 2 hc₁) (hsub_of 1 hc₂))
          rw [Finset.card_union_of_disjoint hd12.symm, hA2, hA1] at hle; omega
        · exact (hne rfl).elim
      rcases hq 0 1 (by decide) with h0 | h1
      · rcases hq 1 2 (by decide) with h1' | h2
        · exact hcard_lt (by decide) h0 h1'
        · exact hcard_lt (by decide) h0 h2
      · rcases hq 0 2 (by decide) with h0 | h2
        · exact hcard_lt (by decide) h0 h1
        · exact hcard_lt (by decide) h1 h2
    refine ⟨fun sym a ha => ⟨hB.1 sym a (fun i => (ha i).1), hC.1 sym a (fun i => (ha i).2)⟩,
      f, hf_clo, fun q hq => ⟨hcount_pair B htB q fun i j hne => (hq i j hne).imp And.left And.left,
        hcount_pair C htC q fun i j hne => (hq i j hne).imp And.right And.right⟩⟩
  · -- Part (3): disjoint nonempty `B, C` give a congruence with 2-element majority quotient!
    have hdisj' : ∀ x, x ∈ B → x ∉ C := fun x hxB hxC => by
      have : x ∈ B ∩ C := ⟨hxB, hxC⟩; rw [hdisj] at this; exact this
    have ht_compat : ∀ x y : Fin p → ↥(B ∪ C),
        (∀ i, ((x i).1 ∈ B ∧ (y i).1 ∈ B) ∨ ((x i).1 ∈ C ∧ (y i).1 ∈ C)) →
        (t (fun i => (x i).1) ∈ B ∧ t (fun i => (y i).1) ∈ B) ∨
        (t (fun i => (x i).1) ∈ C ∧ t (fun i => (y i).1) ∈ C) := by
      intro x y hxy
      let SB : Finset (Fin p) := Finset.univ.filter fun i => (x i).1 ∈ B
      let SC : Finset (Fin p) := Finset.univ.filter fun i => (x i).1 ∈ C
      have hunion : SB ∪ SC = Finset.univ := by
        ext i; simp only [SB, SC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact (x i).2
      have hsum : p ≤ SB.card + SC.card := by
        have hle := Finset.card_union_le SB SC
        rw [hunion, Finset.card_univ, Fintype.card_fin] at hle; exact hle
      by_cases hBgt : p / 2 < SB.card
      · left
        have hSB_y : ∀ i, (y i).1 ∈ B ↔ (x i).1 ∈ B := fun i => by
          rcases hxy i with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact ⟨fun _ => hx, fun _ => hy⟩
          · exact ⟨fun h => (hdisj' _ h hy).elim, fun h => (hdisj' _ h hx).elim⟩
        refine ⟨htB _ (fun i => decide ((x i).1 ∈ B)) (fun _ => by simp)
            ((majOdd_eq_true_iff _ _).mpr hBgt),
          htB _ (fun i => decide ((y i).1 ∈ B)) (fun _ => by simp) (by
            rw [majOdd_eq_true_iff]
            convert hBgt using 2; ext i; simp [SB, hSB_y])⟩
      · right
        have hCgt : p / 2 < SC.card := by omega
        have hSC_y : ∀ i, (y i).1 ∈ C ↔ (x i).1 ∈ C := fun i => by
          rcases hxy i with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact ⟨fun h => (hdisj' _ hy h).elim, fun h => (hdisj' _ hx h).elim⟩
          · exact ⟨fun _ => hx, fun _ => hy⟩
        refine ⟨htC _ (fun i => decide ((x i).1 ∈ C)) (fun _ => by simp)
            ((majOdd_eq_true_iff _ _).mpr hCgt),
          htC _ (fun i => decide ((y i).1 ∈ C)) (fun _ => by simp) (by
            rw [majOdd_eq_true_iff]
            convert hCgt using 2; ext i; simp [SC, hSC_y])⟩
    let θ : (𝒜.restrict (B ∪ C) hBC).Congruence :=
      { rel := fun x y => (x.1 ∈ B ∧ y.1 ∈ B) ∨ (x.1 ∈ C ∧ y.1 ∈ C)
        iseqv :=
          ⟨fun x => x.2.imp (fun h => ⟨h, h⟩) (fun h => ⟨h, h⟩),
           fun h => h.imp (fun ⟨h1, h2⟩ => ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => ⟨h2, h1⟩),
           fun h1 h2 => by
             rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨hb', hc⟩ | ⟨hb', hc⟩
             · exact Or.inl ⟨ha, hc⟩
             · exact (hdisj' _ hb hb').elim
             · exact (hdisj' _ hb' hb).elim
             · exact Or.inr ⟨ha, hc⟩⟩
        compat := fun sym x y hxy => by
          have hsym_t : (FinAlg.ofOp hp.pos t).TermOp (σ.arity sym) (𝒜.interp sym) := by
            rw [← FinAlg.mem_clone_iff, ht_gen]; exact 𝒜.interp_mem_clone sym
          have hind : ∀ {m} {g : (Fin m → A) → A}, (FinAlg.ofOp hp.pos t).TermOp m g →
              ∀ u v : Fin m → ↥(B ∪ C),
                (∀ i, ((u i).1 ∈ B ∧ (v i).1 ∈ B) ∨ ((u i).1 ∈ C ∧ (v i).1 ∈ C)) →
                (g (fun i => (u i).1) ∈ B ∧ g (fun i => (v i).1) ∈ B) ∨
                (g (fun i => (u i).1) ∈ C ∧ g (fun i => (v i).1) ∈ C) := by
            intro m g hg
            induction hg with
            | proj i => intro u v huv; exact huv i
            | @comp _ _ _ gs _ ih =>
              intro u v huv
              have hgs_in : ∀ r : Fin p, gs r (fun i => (u i).1) ∈ B ∪ C ∧
                  gs r (fun i => (v i).1) ∈ B ∪ C := fun r => by
                rcases ih r u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact ⟨Or.inl h1, Or.inl h2⟩
                · exact ⟨Or.inr h1, Or.inr h2⟩
              exact ht_compat (fun r => ⟨_, (hgs_in r).1⟩) (fun r => ⟨_, (hgs_in r).2⟩)
                (fun r => ih r u v huv)
          exact hind hsym_t x y hxy }
    let toBool : Quotient θ.toSetoid → Bool :=
      Quotient.lift (fun x => decide (x.1 ∈ B)) fun x y hxy => by
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · simp [hx, hy]
        · have hx' : x.1 ∉ B := fun h => hdisj' _ h hx
          have hy' : y.1 ∉ B := fun h => hdisj' _ h hy
          simp [hx', hy']
    have hbij : Function.Bijective toBool := by
      constructor
      · intro q₁ q₂ hq
        induction q₁ using Quotient.ind with | _ x =>
        induction q₂ using Quotient.ind with | _ y =>
        apply Quotient.sound
        change decide (x.1 ∈ B) = decide (y.1 ∈ B) at hq
        by_cases hx : x.1 ∈ B
        · have hy : y.1 ∈ B := by simpa [hx] using hq.symm
          exact Or.inl ⟨hx, hy⟩
        · have hy : y.1 ∉ B := by simpa [hx] using hq.symm
          exact Or.inr ⟨x.2.resolve_left hx, y.2.resolve_left hy⟩
      · intro b
        cases b
        · refine ⟨Quotient.mk θ.toSetoid ⟨hCne.some, Or.inr hCne.some_mem⟩, ?_⟩
          have hnot : hCne.some ∉ B := fun h => hdisj' _ h hCne.some_mem
          change decide (hCne.some ∈ B) = false; simp [hnot]
        · exact ⟨Quotient.mk θ.toSetoid ⟨hBne.some, Or.inl hBne.some_mem⟩,
            by change decide (hBne.some ∈ B) = true; simp [hBne.some_mem]⟩
    let e : Quotient θ.toSetoid ≃ Bool := Equiv.ofBijective toBool hbij
    refine ⟨θ, fun _ _ => Iff.rfl, e, ?_⟩
    -- Prove `𝒬.clone.mapEquiv e = majClone`!
    let 𝒬 := (𝒜.restrict (B ∪ C) hBC).quotient θ
    apply le_antisymm
    · -- `𝒬.clone.mapEquiv e ≤ majClone`: show `e ∘ tQ ∘ e.symm = majOdd p ∈ majClone`!
      obtain ⟨tBC, htBC_term, htBC_eq⟩ :=
        termOp_restrict_spec hBC (FinAlg.mem_clone_iff.mp ht_mem)
      obtain ⟨tQ, htQ_term, htQ_eq⟩ :=
        ((𝒜.restrict (B ∪ C) hBC).quotientHom θ).map_termOp htBC_term
      have htQ_maj : (fun x : Fin p → Bool => e (tQ (fun i => e.symm (x i)))) = majOdd p := by
        funext x
        choose u hu using fun i : Fin p => Quotient.exists_rep (e.symm (x i))
        have hu_iff : ∀ i : Fin p, x i = true ↔ (u i).1 ∈ B := fun i => by
          have h1 : e (Quotient.mk θ.toSetoid (u i)) = x i := by rw [hu i, e.apply_symm_apply]
          change decide ((u i).1 ∈ B) = x i at h1
          rw [← h1]; simp
        have hqeq : (fun i => e.symm (x i)) = fun i => Quotient.mk θ.toSetoid (u i) :=
          funext fun i => (hu i).symm
        have hqt := htQ_eq u
        change Quotient.mk θ.toSetoid (tBC u) = tQ (fun i => Quotient.mk θ.toSetoid (u i)) at hqt
        rw [hqeq, ← hqt]
        change decide ((tBC u).1 ∈ B) = majOdd p x
        rw [htBC_eq]
        cases hmaj : majOdd p x
        · -- `majOdd p x = false` ⇒ majority in `C` ⇒ `t (u) ∈ C` ⇒ `∉ B`!
          have hCmaj : majOdd p (fun i => !(x i)) = true := by
            rw [isSelfDualBool_majOdd hp_odd, hmaj]; rfl
          have huC_iff : ∀ i : Fin p, !(x i) = true ↔ (u i).1 ∈ C := fun i => by
            constructor
            · intro h; exact (u i).2.resolve_left (fun hB => by
                have := (hu_iff i).mpr hB; rw [this] at h; exact Bool.false_ne_true h)
            · intro hC
              have hnotB : (u i).1 ∉ B := fun hB => hdisj' _ hB hC
              cases hx : x i
              · rfl
              · exact (hnotB ((hu_iff i).mp hx)).elim
          have htC_in : t (fun i => (u i).1) ∈ C := htC (fun i => (u i).1) _ huC_iff hCmaj
          have hnot : t (fun i => (u i).1) ∉ B := fun h => hdisj' _ h htC_in
          simp [hnot]
        · have htB_in : t (fun i => (u i).1) ∈ B := htB (fun i => (u i).1) x hu_iff hmaj
          simp [htB_in]
      -- Since `𝒬` is generated by `tQ` (as `𝒜` is generated by `t`), `𝒬.clone.mapEquiv e` is
      -- generated by `majOdd p`!
      intro n g hg
      have hgQ : (fun q : Fin n → Quotient θ.toSetoid => e.symm (g (fun i => e (q i)))) ∈
          𝒬.clone.ops n := hg
      obtain ⟨fBC, hfBC_term, hfBC_eq⟩ :=
        (FinAlg.termOp_quotient_iff θ).mp (FinAlg.mem_clone_iff.mp hgQ)
      obtain ⟨f, hf_term, hf_eq⟩ := FinAlg.termOp_of_restrict hBC hfBC_term
      have hf_t : (FinAlg.ofOp hp.pos t).TermOp n f := by
        rw [← FinAlg.mem_clone_iff, ht_gen]; exact FinAlg.mem_clone_iff.mpr hf_term
      -- Induct on `(FinAlg.ofOp hp.pos t).TermOp n f` to show the induced op on `Bool` is in
      -- `majClone`!
      have hind : ∀ {m} {h : (Fin m → A) → A}, (FinAlg.ofOp hp.pos t).TermOp m h →
          ∀ hB : (Fin m → Bool) → Bool,
            (∀ u : Fin m → ↥(B ∪ C), h (fun i => (u i).1) ∈ B ↔
              hB (fun i => decide ((u i).1 ∈ B)) = true) →
            hB ∈ majClone.ops m := by
        intro m h hh
        induction hh with
        | @proj n' i =>
          intro hB hhB
          convert majClone.proj i using 1
          funext x
          let u : Fin n' → ↥(B ∪ C) := fun j =>
            if x j then ⟨hBne.some, Or.inl hBne.some_mem⟩ else ⟨hCne.some, Or.inr hCne.some_mem⟩
          have hnotC : hCne.some ∉ B := fun h => hdisj' _ h hCne.some_mem
          have hx_eq : (fun j => decide ((u j).1 ∈ B)) = x := by
            funext j; dsimp only [u]; split_ifs with hxj
            · simp [hxj, hBne.some_mem]
            · simp [hnotC]; cases h : x j <;> simp_all
          have h1 := hhB u
          rw [hx_eq] at h1
          have h2 : (u i).1 ∈ B ↔ x i = true := by
            dsimp only [u]; split_ifs with hxi
            · simp [hxi, hBne.some_mem]
            · simp [hxi, hnotC]
          cases hx : hB x <;> cases hxi : x i <;> simp_all
        | @comp s n' hn' gs hgs ih =>
          cases s
          intro hB hhB
          have hgs_well : ∀ r : Fin p, ∃ grB : (Fin n' → Bool) → Bool,
              grB ∈ majClone.ops n' ∧ ∀ u : Fin n' → ↥(B ∪ C),
                gs r (fun i => (u i).1) ∈ B ↔ grB (fun i => decide ((u i).1 ∈ B)) = true := by
            intro r
            let grB : (Fin n' → Bool) → Bool := fun x =>
              decide (gs r (fun i => if x i then hBne.some else hCne.some) ∈ B)
            have hgr_compat : ∀ u : Fin n' → ↥(B ∪ C),
                gs r (fun i => (u i).1) ∈ B ↔ grB (fun i => decide ((u i).1 ∈ B)) = true := by
              intro u
              have hrel : ∀ i, θ.rel (u i) (if decide ((u i).1 ∈ B) then
                  ⟨hBne.some, Or.inl hBne.some_mem⟩ else ⟨hCne.some, Or.inr hCne.some_mem⟩) := by
                intro i; by_cases hi : (u i).1 ∈ B
                · simp only [hi, decide_true, ↓reduceIte]; exact Or.inl ⟨hi, hBne.some_mem⟩
                · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
                  exact Or.inr ⟨(u i).2.resolve_left hi, hCne.some_mem⟩
              have hgs_clo : gs r ∈ 𝒜.clone.ops n' :=
                (FinAlg.clone_le_iff.mpr fun _ => ht_mem) n' (FinAlg.mem_clone_iff.mpr (hgs r))
              obtain ⟨gsBC, hgsBC_t, hgsBC_eq⟩ :=
                termOp_restrict_spec hBC (FinAlg.mem_clone_iff.mp hgs_clo)
              have hq := θ.compat_termOp hgsBC_t hrel
              have h1 : (gsBC u).1 = gs r (fun i => (u i).1) := hgsBC_eq u
              have h2 : (gsBC fun i => if decide ((u i).1 ∈ B) then
                  ⟨hBne.some, Or.inl hBne.some_mem⟩ else ⟨hCne.some, Or.inr hCne.some_mem⟩).1 =
                  gs r (fun i => if decide ((u i).1 ∈ B) then hBne.some else hCne.some) := by
                rw [hgsBC_eq]; congr 1; funext i; split_ifs <;> rfl
              change ((gsBC u).1 ∈ B ∧ _) ∨ ((gsBC u).1 ∈ C ∧ _) at hq
              rw [h1, h2] at hq
              dsimp only [grB]; rw [decide_eq_true_eq]
              rcases hq with ⟨hL, hR⟩ | ⟨hL, hR⟩
              · exact ⟨fun _ => hR, fun _ => hL⟩
              · exact ⟨fun h => (hdisj' _ h hL).elim, fun h => (hdisj' _ h hR).elim⟩
            exact ⟨grB, ih r grB hgr_compat, hgr_compat⟩
          choose grB hgrB_mem hgrB_iff using hgs_well
          have hcomp := majClone.comp hp.pos hn' (majOdd_mem_majClone hp.pos hp_odd) hgrB_mem
          convert hcomp using 1
          funext x
          let u : Fin n' → ↥(B ∪ C) := fun j =>
            if x j then ⟨hBne.some, Or.inl hBne.some_mem⟩ else ⟨hCne.some, Or.inr hCne.some_mem⟩
          have hnotC : hCne.some ∉ B := fun h => hdisj' _ h hCne.some_mem
          have hx_eq : (fun j => decide ((u j).1 ∈ B)) = x := by
            funext j; dsimp only [u]; split_ifs with hxj
            · simp [hxj, hBne.some_mem]
            · simp [hnotC]; cases h : x j <;> simp_all
          have hgs_inBC : ∀ r, gs r (fun j => (u j).1) ∈ B ∪ C := fun r =>
            hBC.termOp (FinAlg.mem_clone_iff.mp
              ((FinAlg.clone_le_iff.mpr fun _ => ht_mem) n' (FinAlg.mem_clone_iff.mpr (hgs r))))
              (fun j => (u j).2)
          have hL : t (fun r => gs r (fun j => (u j).1)) ∈ B ↔ hB x = true := by
            have hh := hhB u; rw [hx_eq] at hh; exact hh
          have hR : t (fun r => gs r (fun j => (u j).1)) ∈ B ↔
              majOdd p (fun r => grB r x) = true := by
            have hchar : ∀ r, grB r x = true ↔ gs r (fun j => (u j).1) ∈ B := fun r =>
              (hx_eq ▸ hgrB_iff r u).symm
            constructor
            · intro ht_inB
              by_contra hnot
              have hmf : majOdd p (fun r => grB r x) = false := by
                cases h : majOdd p (fun r => grB r x) <;> simp_all
              have hCmaj : majOdd p (fun r => !(grB r x)) = true := by
                rw [isSelfDualBool_majOdd hp_odd, hmf]; rfl
              have hcharC : ∀ r, !(grB r x) = true ↔ gs r (fun j => (u j).1) ∈ C := fun r => by
                constructor
                · intro hn; exact (hgs_inBC r).resolve_left fun hB => by
                    have := (hchar r).mpr hB; rw [this] at hn; exact Bool.false_ne_true hn
                · intro hC
                  have hnotB : gs r (fun j => (u j).1) ∉ B := fun hB => hdisj' _ hB hC
                  cases hv : grB r x
                  · rfl
                  · exact (hnotB ((hchar r).mp hv)).elim
              exact hdisj' _ ht_inB (htC _ _ hcharC hCmaj)
            · intro hmaj; exact htB _ _ hchar hmaj
          cases hb1 : hB x <;> cases hb2 : majOdd p (fun r => grB r x) <;> simp_all
      exact hind hf_t g fun u => by
        have hq := hfBC_eq u
        have h1 : e (Quotient.mk θ.toSetoid (fBC u)) =
            g (fun i => e (Quotient.mk θ.toSetoid (u i))) := by
          rw [← hq, e.apply_symm_apply]
        change decide ((fBC u).1 ∈ B) = g (fun i => decide ((u i).1 ∈ B)) at h1
        rw [hf_eq u] at h1
        rw [← h1]; simp
    · -- `majClone ≤ 𝒬.clone.mapEquiv e`: show `FinAlg.majBoolOp ∈ (𝒬.clone.mapEquiv e).ops 3`!
      rw [majClone_le_iff]
      let r := p / 2
      have hpr : p = 2 * r + 1 := by omega
      have hr1 : 1 ≤ r := by omega
      let idx : Fin p → Fin 3 := fun i => if i.1 < r then 0 else if i.1 < 2 * r then 1 else 2
      let f : (Fin 3 → A) → A := fun q => t (q ∘ idx)
      have hf_clo : f ∈ 𝒜.clone.ops 3 := 𝒜.clone.minor hp.pos (by decide : 0 < 3) ht_mem idx
      obtain ⟨fBC, hfBC_term, hfBC_eq⟩ :=
        termOp_restrict_spec hBC (FinAlg.mem_clone_iff.mp hf_clo)
      obtain ⟨fQ, hfQ_term, hfQ_eq⟩ :=
        ((𝒜.restrict (B ∪ C) hBC).quotientHom θ).map_termOp hfBC_term
      change (fun q : Fin 3 → Quotient θ.toSetoid => e.symm (FinAlg.majBoolOp (fun i => e (q i)))) ∈
        𝒬.clone.ops 3
      convert FinAlg.mem_clone_iff.mpr hfQ_term using 1
      funext q
      apply e.injective
      rw [e.apply_symm_apply]
      choose u hu using fun i : Fin 3 => Quotient.exists_rep (q i)
      have hqeq : q = fun i => Quotient.mk θ.toSetoid (u i) := funext fun i => (hu i).symm
      have hqf := hfQ_eq u
      change Quotient.mk θ.toSetoid (fBC u) = fQ (fun i => Quotient.mk θ.toSetoid (u i)) at hqf
      rw [hqeq, ← hqf]
      change FinAlg.majBoolOp (fun i => decide ((u i).1 ∈ B)) = decide ((fBC u).1 ∈ B)
      rw [hfBC_eq]
      have hcount_in : ∀ (S : Set A) (hS : FinAlg.SimB S t (majOdd p)),
          (∀ i j : Fin 3, i ≠ j → (u i).1 ∈ S ∨ (u j).1 ∈ S) → f (fun i => (u i).1) ∈ S := by
        intro S hS hqS
        apply hS (fun i => (u (idx i)).1) (fun i => decide ((u (idx i)).1 ∈ S)) (fun _ => by simp)
        rw [majOdd_eq_true_iff]
        let good : Finset (Fin p) := Finset.univ.filter fun i => decide ((u (idx i)).1 ∈ S) = true
        have hlt : ∀ {c₁ c₂ : Fin 3}, c₁ ≠ c₂ → (u c₁).1 ∈ S → (u c₂).1 ∈ S → r < good.card := by
          intro c₁ c₂ hne hc₁ hc₂
          let A0 : Finset (Fin p) := Finset.univ.filter fun i => i.1 < r
          let A1 : Finset (Fin p) := Finset.univ.filter fun i => r ≤ i.1 ∧ i.1 < 2 * r
          let A2 : Finset (Fin p) := {⟨2 * r, by omega⟩}
          have hA0 : A0.card = r := by
            let emb : Fin r ↪ Fin p := ⟨fun k => ⟨k.1, by have := k.2; omega⟩,
              fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
            have himg : Finset.univ.map emb = A0 := by
              ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, A0, Finset.mem_filter,
                emb]
              exact ⟨fun ⟨k, hk⟩ => by rw [← hk]; exact k.2, fun h => ⟨⟨i.1, h⟩, Fin.ext rfl⟩⟩
            rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
          have hA1 : A1.card = r := by
            let emb : Fin r ↪ Fin p := ⟨fun k => ⟨r + k.1, by have := k.2; omega⟩,
              fun a b h => Fin.ext (by have hv : r + a.1 = r + b.1 := congrArg Fin.val h; omega)⟩
            have himg : Finset.univ.map emb = A1 := by
              ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, A1, Finset.mem_filter,
                emb]
              exact ⟨fun ⟨k, hk⟩ => by
                  rw [← hk]
                  exact ⟨Nat.le_add_right r k.1, by have := k.2; change r + k.1 < 2 * r; omega⟩,
                fun ⟨h1, h2⟩ => ⟨⟨i.1 - r, by omega⟩,
                  Fin.ext (by change r + (i.1 - r) = i.1; omega)⟩⟩
            rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
          have hA2 : A2.card = 1 := Finset.card_singleton _
          have hsub_of : ∀ c : Fin 3, (u c).1 ∈ S →
              (match c with | 0 => A0 | 1 => A1 | 2 => A2) ⊆ good := by
            intro c hc i hi
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ?_⟩
            fin_cases c
            · simpa [idx, (Finset.mem_filter.mp hi).2] using hc
            · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
              simpa [idx, Nat.not_lt.mpr h1, h2] using hc
            · rw [Finset.mem_singleton.mp hi]
              have h1 : ¬ 2 * r < r := by omega
              have h2 : ¬ 2 * r < 2 * r := by omega
              simpa [idx, h1, h2] using hc
          have hd01 : Disjoint A0 A1 := Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
          have hd02 : Disjoint A0 A2 := Finset.disjoint_right.mpr fun i hi hi0 => by
            rw [Finset.mem_singleton.mp hi] at hi0
            have hlt := (Finset.mem_filter.mp hi0).2; change 2 * r < r at hlt; omega
          have hd12 : Disjoint A1 A2 := Finset.disjoint_right.mpr fun i hi hi1 => by
            rw [Finset.mem_singleton.mp hi] at hi1
            have hlt := (Finset.mem_filter.mp hi1).2; change r ≤ 2 * r ∧ 2 * r < 2 * r at hlt
            omega
          fin_cases c₁ <;> fin_cases c₂
          · exact (hne rfl).elim
          · have hle := Finset.card_le_card (Finset.union_subset (hsub_of 0 hc₁) (hsub_of 1 hc₂))
            rw [Finset.card_union_of_disjoint hd01, hA0, hA1] at hle; omega
          · have hle := Finset.card_le_card (Finset.union_subset (hsub_of 0 hc₁) (hsub_of 2 hc₂))
            rw [Finset.card_union_of_disjoint hd02, hA0, hA2] at hle; omega
          · have hle := Finset.card_le_card (Finset.union_subset (hsub_of 1 hc₁) (hsub_of 0 hc₂))
            rw [Finset.card_union_of_disjoint hd01.symm, hA1, hA0] at hle; omega
          · exact (hne rfl).elim
          · have hle := Finset.card_le_card (Finset.union_subset (hsub_of 1 hc₁) (hsub_of 2 hc₂))
            rw [Finset.card_union_of_disjoint hd12, hA1, hA2] at hle; omega
          · have hle := Finset.card_le_card (Finset.union_subset (hsub_of 2 hc₁) (hsub_of 0 hc₂))
            rw [Finset.card_union_of_disjoint hd02.symm, hA2, hA0] at hle; omega
          · have hle := Finset.card_le_card (Finset.union_subset (hsub_of 2 hc₁) (hsub_of 1 hc₂))
            rw [Finset.card_union_of_disjoint hd12.symm, hA2, hA1] at hle; omega
          · exact (hne rfl).elim
        rcases hqS 0 1 (by decide) with h0 | h1
        · rcases hqS 1 2 (by decide) with h1' | h2
          · exact hlt (by decide) h0 h1'
          · exact hlt (by decide) h0 h2
        · rcases hqS 0 2 (by decide) with h0 | h2
          · exact hlt (by decide) h0 h1
          · exact hlt (by decide) h1 h2
      by_cases h0 : (u 0).1 ∈ B <;> by_cases h1 : (u 1).1 ∈ B <;> by_cases h2 : (u 2).1 ∈ B
      · have hB_in :=
        hcount_in B htB fun i j _ => by fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
        simp [FinAlg.majBoolOp_eq, h0, h1, h2, hB_in]
      · have hB_in := hcount_in B htB fun i j hne => by
          fin_cases i <;> fin_cases j <;> simp [h0, h1, h2] at hne ⊢
        simp [FinAlg.majBoolOp_eq, h0, h1, h2, hB_in]
      · have hB_in := hcount_in B htB fun i j hne => by
          fin_cases i <;> fin_cases j <;> simp [h0, h1, h2] at hne ⊢
        simp [FinAlg.majBoolOp_eq, h0, h1, h2, hB_in]
      · have hc1 := (u 1).2.resolve_left h1; have hc2 := (u 2).2.resolve_left h2
        have hC_in := hcount_in C htC fun i j hne => by
          fin_cases i <;> fin_cases j <;> simp [hc1, hc2] at hne ⊢
        have hnot : f (fun i => (u i).1) ∉ B := fun h => hdisj' _ h hC_in
        simp [FinAlg.majBoolOp_eq, h0, h1, h2, hnot]
      · have hB_in := hcount_in B htB fun i j hne => by
          fin_cases i <;> fin_cases j <;> simp [h0, h1, h2] at hne ⊢
        simp [FinAlg.majBoolOp_eq, h0, h1, h2, hB_in]
      · have hc0 := (u 0).2.resolve_left h0; have hc2 := (u 2).2.resolve_left h2
        have hC_in := hcount_in C htC fun i j hne => by
          fin_cases i <;> fin_cases j <;> simp [hc0, hc2] at hne ⊢
        have hnot : f (fun i => (u i).1) ∉ B := fun h => hdisj' _ h hC_in
        simp [FinAlg.majBoolOp_eq, h0, h1, h2, hnot]
      · have hc0 := (u 0).2.resolve_left h0; have hc1 := (u 1).2.resolve_left h1
        have hC_in := hcount_in C htC fun i j hne => by
          fin_cases i <;> fin_cases j <;> simp [hc0, hc1] at hne ⊢
        have hnot : f (fun i => (u i).1) ∉ B := fun h => hdisj' _ h hC_in
        simp [FinAlg.majBoolOp_eq, h0, h1, h2, hnot]
      · have hc0 := (u 0).2.resolve_left h0; have hc1 := (u 1).2.resolve_left h1
        have hc2 := (u 2).2.resolve_left h2
        have hC_in := hcount_in C htC fun i j _ => by fin_cases i <;> fin_cases j <;> simp [hc0,
          hc1, hc2]
        have hnot : f (fun i => (u i).1) ∉ B := fun h => hdisj' _ h hC_in
        simp [FinAlg.majBoolOp_eq, h0, h1, h2, hnot]

/-! ### Proposition C.8 (`prop:trans-three-abs`) -/

/-- Proposition C.8 (`prop:trans-three-abs`): 3-absorption is transitive in finite idempotent
minimal Taylor algebras: if `B ◁_3 𝒜` and `C ◁_3 𝒜|_B`, then `C ◁_3 𝒜`. -/
theorem prop_trans_three_abs {σ : AlgSignature.{u}} {A : Type v} [Finite A]
    {𝒜 : FinAlg σ A} (hid : 𝒜.IsIdempotent) (hMT : 𝒜.IsMinimalTaylor)
    {B : Set A} (hB : 𝒜.Absorbs 3 B)
    {C : Set B} (hC : (𝒜.restrict B hB.1).Absorbs 3 C) :
    𝒜.Absorbs 3 (Subtype.val '' C) := by
  let C' : Set A := Subtype.val '' C
  have hC'subB : C' ⊆ B := by rintro _ ⟨c, _, rfl⟩; exact c.2
  have hC'sub : 𝒜.IsSubuniverse C' := by
    intro sym a ha
    choose cs hcs hceqs using ha
    refine ⟨(𝒜.restrict B hB.1).interp sym cs, hC.1 sym cs hcs, ?_⟩
    change 𝒜.interp sym (fun i => (cs i).1) = 𝒜.interp sym a
    congr 1; funext i; exact hceqs i
  -- Transitivity of absorption gives `C' ◁ 𝒜`!
  have ⟨_, gB, hgB⟩ := hB
  have ⟨_, gC, hgC_clo, hgC_abs⟩ := hC
  obtain ⟨gC', hgC'_term, hgC'_eq⟩ :=
    FinAlg.termOp_of_restrict hB.1 (FinAlg.mem_clone_iff.mp hgC_clo)
  have hC'abs : 𝒜.AbsorbsAny C' := by
    have hstep := absorbsBy_trans (𝒜 := 𝒜) (B := B) (C := C') hC'subB hC'sub
      (FinAlg.mem_clone_iff.mpr hgC'_term) (fun a haB haC' => by
        let aB : Fin 3 → B := fun i => ⟨a i, haB i⟩
        have hmem : gC aB ∈ C := hgC_abs aB fun i j hne => by
          rcases haC' i j hne with ⟨c, hc, hce⟩ | ⟨c, hc, hce⟩
          · exact Or.inl (by convert hc; exact Subtype.ext hce.symm)
          · exact Or.inr (by convert hc; exact Subtype.ext hce.symm)
        refine ⟨gC aB, hmem, ?_⟩
        exact hgC'_eq aB) hgB
    exact ⟨hC'sub, 3 * 3, _, hstep⟩
  -- Apply `prop_getting3abs` using `B(x) ∨ B(y)` and `C(x) ∨ C(y)`!
  apply prop_getting3abs hid hC'abs
  intro a haC' hmem
  by_cases haB : a ∈ B
  · have hCrel := ((thm_center_abs_equiv (𝒜 := 𝒜.restrict B hB.1)
      (fun s x => Subtype.ext (hid s x.1)) (prop_MinimalVariety_restrict hid hMT hB.1) C).1.mp hC)
    let R : Set (A × A) := {p | p.1 ∈ B ∧ p.2 ∈ B ∧ (p.1 ∈ C' ∨ p.2 ∈ C')}
    have hRsub : (𝒜.prod 𝒜).IsSubuniverse R := by
      intro sym ps hps
      refine ⟨hB.1 sym _ (fun i => (hps i).1), hB.1 sym _ (fun i => (hps i).2.1), ?_⟩
      let xs : Fin (σ.arity sym) → Fin 2 → B := fun i =>
        ![⟨(ps i).1, (hps i).1⟩, ⟨(ps i).2, (hps i).2.1⟩]
      have hxs : ∀ i, xs i ∈ {x : Fin 2 → B | x 0 ∈ C ∨ x 1 ∈ C} := fun i => by
        rcases (hps i).2.2 with ⟨c, hc, hce⟩ | ⟨c, hc, hce⟩
        · exact Or.inl (by convert hc; exact Subtype.ext hce.symm)
        · exact Or.inr (by convert hc; exact Subtype.ext hce.symm)
      rcases hCrel sym xs hxs with h0 | h1
      · exact Or.inl ⟨_, h0, rfl⟩
      · exact Or.inr ⟨_, h1, rfl⟩
    have hgen : ({a} ×ˢ C' ∪ C' ×ˢ {a}) ⊆ R := by
      rintro ⟨x, y⟩ (⟨rfl, hy⟩ | ⟨hx, rfl⟩)
      · exact ⟨haB, hC'subB hy, Or.inr hy⟩
      · exact ⟨hC'subB hx, haB, Or.inl hx⟩
    have haa := (𝒜.prod 𝒜).sg_min hRsub hgen hmem
    rcases haa.2.2 with h | h <;> exact haC' h
  · have hBrel := (thm_center_abs_equiv hid hMT B).1.mp hB
    let R : Set (A × A) := {p | p.1 ∈ B ∨ p.2 ∈ B}
    have hRsub : (𝒜.prod 𝒜).IsSubuniverse R := fun sym ps hps =>
      hBrel sym (fun i => ![(ps i).1, (ps i).2]) hps
    have hgen : ({a} ×ˢ C' ∪ C' ×ˢ {a}) ⊆ R := by
      rintro ⟨x, y⟩ (⟨rfl, hy⟩ | ⟨hx, rfl⟩)
      · exact Or.inr (hC'subB hy)
      · exact Or.inl (hC'subB hx)
    have haa := (𝒜.prod 𝒜).sg_min hRsub hgen hmem
    rcases haa with h | h <;> exact haB h

end

end Papers.arxiv_2104_11808

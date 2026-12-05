module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Barmpalias, Lu Liu, "Irreducibility
   of enumerable betting strategies", arXiv:2112.14416, https://arxiv.org/abs/2112.14416.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14416.SidedApproxClasses
public import Papers.arxiv_2112_14416.GameRestriction
public import Papers.arxiv_2112_14416.EffectiveMLConstruction

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Computability.RE

/-!
# Irreducibility of Single-Sided Supermartingales (Theorem 1.2)

Formalizes the main single-sided supermartingale winning strategies and Theorem 1.2 (`singth3`):

1. **Ternary prefix-free DFS tree (`fin3ToBools`, `sidedEmb`, `dfsWords`)**: embeds ternary
   words into `{0, 11, 10}^*`, partitions Cantor space at levels `B r` refining `0, 11, 10`,
   and orders `2^n \ {lastWord}` in lexicographic DFS order so every prefix before `10` leaves
   conditional measure at most `3 / 4`.
2. **Restricted and unrestricted dynamic / catching games**: proves Lemma 2.15 (`singlem43`,
   `singleSided_restrictedDynamicWins`) by combining the root-gap variance bound
   (`claim_singleSided_root_gap_le_var`) with the tower variance inequality
   (`sum_strIntegral_condVarVec_le`), then derives Lemma 2.9 (`singleSided_dynamicWinsStrict`),
   Lemma 2.5 (`singleSided_catchWins_delta`), and Lemma 2.2 (`singleSided_catchWins`).
3. **Theorem 1.2 (`exists_nonRandom_not_succeedsOn_singleSided`)**: collapses arbitrary finite
   tuples of `0`- and `1`-sided strategies to `singleSidedTuple` and invokes
   `exists_nonRandom_not_succeedsOn_of_stageRat` with `sidedStageRat` and
   `exists_enumCESided_eq_of_nil_le_one`.

## Main declarations

- `Papers.arxiv_2112_14416.singleSidedTuple`
- `Papers.arxiv_2112_14416.singleSided_restrictedDynamicWins`
- `Papers.arxiv_2112_14416.singleSided_dynamicWinsStrict`
- `Papers.arxiv_2112_14416.singleSided_catchWins_delta`
- `Papers.arxiv_2112_14416.singleSided_catchWins`
- `Papers.arxiv_2112_14416.exists_nonRandom_not_succeedsOn_singleSided`

## Source correspondence

Corresponds to `singlesidedcombine.tex`:
- Theorem 1.2 (`\label{singth3}`, lines 156–249): `exists_nonRandom_not_succeedsOn_singleSided`.
- Lemma 2.2: `singleSided_catchWins`.
- Lemma 2.5: `singleSided_catchWins_delta`.
- Lemma 2.9: `singleSided_dynamicWinsStrict`.
- Lemma 2.15 (`\label{singlem43}`, lines 749–1008): `singleSided_restrictedDynamicWins`.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability InformationTheory

/-! ### 1. Canonical 2-Coordinate Single-Sided Approximation Tuple -/

/-- Canonical 2-coordinate approximation tuple for single-sided supermartingales (`false`-sided at
coordinate `0`, `true`-sided at coordinate `1`). -/
def singleSidedTuple : Fin 2 → Set (List (List Bool → ℝ)) :=
  fun j ↦ singleSidedApproxClass (decide (j.1 = 1))

/-- Definitional unfolding of `singleSidedTuple`. -/
lemma singleSidedTuple_def :
    singleSidedTuple = fun j : Fin 2 ↦ singleSidedApproxClass (decide (j.1 = 1)) := by rfl

@[simp, grind =]
lemma singleSidedTuple_apply (j : Fin 2) :
    singleSidedTuple j = singleSidedApproxClass (decide (j.1 = 1)) := by rfl

/-! ### 2. Ternary Prefix-Free Code `{0, 11, 10}` and DFS Word Order -/

private def fin3ToBools : Fin 3 → List Bool
  | 0 => [false]
  | 1 => [true, true]
  | 2 => [true, false]

private def sidedEmb (α : List (Fin 3)) : List Bool :=
  α.flatMap fin3ToBools

private lemma sidedEmb_nil : sidedEmb [] = [] := rfl

private lemma sidedEmb_cons (a : Fin 3) (α : List (Fin 3)) :
    sidedEmb (a :: α) = fin3ToBools a ++ sidedEmb α := rfl

private lemma sidedEmb_append (α β : List (Fin 3)) :
    sidedEmb (α ++ β) = sidedEmb α ++ sidedEmb β := by
  simp [sidedEmb, List.flatMap_append]

private lemma sidedEmb_append_singleton (α : List (Fin 3)) (c : Fin 3) :
    sidedEmb (α ++ [c]) = sidedEmb α ++ fin3ToBools c := by
  rw [sidedEmb_append, sidedEmb_cons, sidedEmb_nil, List.append_nil]

private lemma length_fin3ToBools_le (a : Fin 3) : (fin3ToBools a).length ≤ 2 := by
  fin_cases a <;> simp [fin3ToBools]

private lemma length_sidedEmb_le (α : List (Fin 3)) : (sidedEmb α).length ≤ 2 * α.length := by
  induction α with
  | nil => simp [sidedEmb]
  | cons a α ih =>
    rw [sidedEmb_cons, List.length_append, List.length_cons]
    have ha := length_fin3ToBools_le a
    omega

private lemma fin3ToBools_prefix_eq {a b : Fin 3} {u v : List Bool}
    (h : fin3ToBools a ++ u <+: fin3ToBools b ++ v) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all [fin3ToBools]

private lemma sidedEmb_prefix_cancel {α β : List (Fin 3)} {u v : List Bool}
    (h : sidedEmb α ++ u <+: sidedEmb β ++ v) (hlen : α.length ≤ β.length) : α <+: β := by
  induction α generalizing β with
  | nil => exact List.nil_prefix
  | cons a α ih =>
    cases β with
    | nil => simp at hlen
    | cons b β =>
      simp only [sidedEmb_cons, List.append_assoc] at h
      obtain rfl := fin3ToBools_prefix_eq h
      rw [List.prefix_append_right_inj] at h
      exact List.cons_prefix_cons.mpr ⟨rfl, ih h (by simpa using hlen)⟩

private lemma ne_sidedEmb_replicate_two_of_prefix {l : ℕ} {α : List (Fin 3)} {c : Fin 3}
    (hc : c ≠ 2) (hα : α.length < l) {t : List Bool} :
    sidedEmb (α ++ [c]) ++ t ≠ sidedEmb (List.replicate l 2) := by
  intro heq
  have hpre : sidedEmb (α ++ [c]) ++ t <+: sidedEmb (List.replicate l 2) ++ [] := by
    rw [List.append_nil, heq]
  have hαp := sidedEmb_prefix_cancel hpre (by simp; omega)
  have hi : α.length < (α ++ [c]).length := by simp
  have hget := hαp.getElem hi
  simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton,
    List.getElem_replicate] at hget
  exact hc hget

private lemma length_sidedEmb_replicate_two (m : ℕ) :
    (sidedEmb (List.replicate m 2)).length = 2 * m := by
  induction m with
  | zero => simp [sidedEmb]
  | succ m ih =>
    rw [List.replicate_succ, sidedEmb_cons, List.length_append, ih]
    simp [fin3ToBools]
    omega

private def fin3Words : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | r + 1 => (fin3Words r).flatMap fun α ↦ [α ++ [0], α ++ [1], α ++ [2]]

private lemma mem_fin3Words {r : ℕ} {α : List (Fin 3)} : α ∈ fin3Words r ↔ α.length = r := by
  induction r generalizing α with
  | zero => simp [fin3Words]
  | succ r ih =>
    simp only [fin3Words, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, ih]
    refine ⟨?_, fun hlen ↦ ?_⟩
    · rintro ⟨β, hβ, rfl | rfl | rfl⟩ <;> simp [hβ]
    · obtain ⟨β, c, rfl⟩ := List.eq_nil_or_concat α |>.resolve_left (by
        intro h0; simp [h0] at hlen)
      refine ⟨β, by simp at hlen; omega, ?_⟩
      fin_cases c <;> simp

private lemma fin3Words_cover (r : ℕ) (X : ℕ → Bool) :
    ∃ α ∈ fin3Words r, X ∈ PiNat.wordCylinder (sidedEmb α) := by
  induction r with
  | zero => exact ⟨[], by simp [fin3Words], by simp [sidedEmb]⟩
  | succ r ih =>
    obtain ⟨α, hα, hX⟩ := ih
    let k := (sidedEmb α).length
    have hstep : ∃ c : Fin 3, X ∈ PiNat.wordCylinder (sidedEmb (α ++ [c])) := by
      by_cases h0 : X k = false
      · refine ⟨0, PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_⟩
        revert hi
        rw [sidedEmb_append_singleton, fin3ToBools]
        intro hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hik : i < k
        · rw [List.getElem_append_left hik]
          exact (PiNat.mem_wordCylinder_iff.mp hX) i hik
        · have heq : i = k := by omega
          subst heq
          rw [List.getElem_append_right (le_refl _)]
          simpa [k] using h0
      · have h0t : X k = true := Bool.eq_true_of_not_eq_false h0
        by_cases h1 : X (k + 1) = true
        · refine ⟨1, PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_⟩
          revert hi
          rw [sidedEmb_append_singleton, fin3ToBools]
          intro hi
          simp only [List.length_append, List.length_cons, List.length_nil] at hi
          by_cases hik : i < k
          · rw [List.getElem_append_left hik]
            exact (PiNat.mem_wordCylinder_iff.mp hX) i hik
          · have hcase : i = k ∨ i = k + 1 := by omega
            rw [List.getElem_append_right (not_lt.mp hik)]
            rcases hcase with rfl | rfl <;> simp [k, h0t, h1]
        · have h1f : X (k + 1) = false := Bool.eq_false_of_not_eq_true h1
          refine ⟨2, PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_⟩
          revert hi
          rw [sidedEmb_append_singleton, fin3ToBools]
          intro hi
          simp only [List.length_append, List.length_cons, List.length_nil] at hi
          by_cases hik : i < k
          · rw [List.getElem_append_left hik]
            exact (PiNat.mem_wordCylinder_iff.mp hX) i hik
          · have hcase : i = k ∨ i = k + 1 := by omega
            rw [List.getElem_append_right (not_lt.mp hik)]
            rcases hcase with rfl | rfl <;> simp [k, h0t, h1f]
    obtain ⟨c, hc⟩ := hstep
    exact ⟨α ++ [c], mem_fin3Words.mpr (by simp [mem_fin3Words.mp hα]), hc⟩

private def dfsWords (l : ℕ) (α : List (Fin 3)) : ℕ → List (List Bool)
  | 0 => if α = List.replicate l 2 then []
         else (wordsOfLength (2 * l - (sidedEmb α).length)).map (sidedEmb α ++ ·)
  | k + 1 =>
    dfsWords l (α ++ [0]) k ++ dfsWords l (α ++ [1]) k ++ dfsWords l (α ++ [2]) k

private lemma dfsWords_spec (l : ℕ) : ∀ (k : ℕ) (α : List (Fin 3)), α.length + k = l →
    ∀ σ ∈ dfsWords l α k, σ.length = 2 * l ∧ sidedEmb α <+: σ
  | 0, α, hlen, σ, hσ => by
    simp only [dfsWords] at hσ
    split_ifs at hσ with hrep
    · simp at hσ
    · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hσ
      have hlen_emb : (sidedEmb α).length ≤ 2 * l := by
        have := length_sidedEmb_le α; omega
      exact ⟨by rw [List.length_append, mem_wordsOfLength.mp hτ]; omega, List.prefix_append _ _⟩
  | k + 1, α, hlen, σ, hσ => by
    simp only [dfsWords, List.mem_append] at hσ
    have hstep (c : Fin 3) : ∀ τ ∈ dfsWords l (α ++ [c]) k,
        τ.length = 2 * l ∧ sidedEmb α <+: τ := fun τ hτ ↦ by
      obtain ⟨hl, hp⟩ := dfsWords_spec l k (α ++ [c]) (by simp; omega) τ hτ
      have hpref : sidedEmb α <+: sidedEmb (α ++ [c]) := by
        rw [sidedEmb_append]
        exact List.prefix_append _ _
      exact ⟨hl, hpref.trans hp⟩
    rcases hσ with (h | h) | h
    · exact hstep 0 σ h
    · exact hstep 1 σ h
    · exact hstep 2 σ h

private lemma dfsWords_nodup (l : ℕ) : ∀ (k : ℕ) (α : List (Fin 3)), α.length + k = l →
    (dfsWords l α k).Nodup
  | 0, α, _ => by
    simp only [dfsWords]
    split_ifs
    · exact List.nodup_nil
    · exact (nodup_wordsOfLength _).map (List.append_right_injective _)
  | k + 1, α, hlen => by
    simp only [dfsWords]
    have hdisj : ∀ {a b : Fin 3}, a ≠ b →
        List.Disjoint (dfsWords l (α ++ [a]) k) (dfsWords l (α ++ [b]) k) := by
      intro a b hab σ ha hb
      have hpa := (dfsWords_spec l k (α ++ [a]) (by simp; omega) σ ha).2
      have hpb := (dfsWords_spec l k (α ++ [b]) (by simp; omega) σ hb).2
      rw [sidedEmb_append] at hpa hpb
      obtain ⟨ua, hua⟩ := hpa
      obtain ⟨ub, hub⟩ := hpb
      rw [← hua, List.append_assoc, List.append_assoc] at hub
      have heq := List.append_cancel_left hub
      have hp : fin3ToBools a ++ ua <+: fin3ToBools b ++ ub := by
        simp only [sidedEmb_cons, sidedEmb_nil, List.append_nil] at heq
        rw [heq]
      exact hab (fin3ToBools_prefix_eq hp)
    refine ((dfsWords_nodup l k (α ++ [0]) (by simp; omega)).append
      (dfsWords_nodup l k (α ++ [1]) (by simp; omega)) (hdisj (by decide))).append
      (dfsWords_nodup l k (α ++ [2]) (by simp; omega)) ?_
    intro σ h01 h2
    rcases List.mem_append.mp h01 with h0 | h1
    · exact hdisj (by decide) h0 h2
    · exact hdisj (by decide) h1 h2

private lemma lastWord_not_mem_dfsWords (l : ℕ) :
    ∀ (k : ℕ) (α : List (Fin 3)), α.length + k = l →
      sidedEmb (List.replicate l 2) ∉ dfsWords l α k
  | 0, α, hlen, hmem => by
    simp only [dfsWords] at hmem
    split_ifs at hmem with hrep
    · simp at hmem
    · obtain ⟨τ, _, heq⟩ := List.mem_map.mp hmem
      have hp : sidedEmb α ++ τ <+: sidedEmb (List.replicate l 2) ++ [] := by
        rw [List.append_nil, heq]
      have hpre := sidedEmb_prefix_cancel hp (by simp; omega)
      exact hrep (hpre.eq_of_length (by simp; omega))
  | k + 1, α, hlen, hmem => by
    simp only [dfsWords, List.mem_append] at hmem
    rcases hmem with (h | h) | h
    · exact lastWord_not_mem_dfsWords l k (α ++ [0]) (by simp; omega) h
    · exact lastWord_not_mem_dfsWords l k (α ++ [1]) (by simp; omega) h
    · exact lastWord_not_mem_dfsWords l k (α ++ [2]) (by simp; omega) h

private lemma mem_dfsWords_of_prefix (l : ℕ) :
    ∀ (k : ℕ) (α : List (Fin 3)) (σ : List Bool),
      α.length + k = l → σ.length = 2 * l → sidedEmb α <+: σ →
      σ ≠ sidedEmb (List.replicate l 2) → σ ∈ dfsWords l α k
  | 0, α, σ, hlen, hσ_len, hpref, hne => by
    simp only [dfsWords]
    have hα_ne : α ≠ List.replicate l 2 := by
      intro hrep
      subst hrep
      have hl := length_sidedEmb_replicate_two l
      exact hne (hpref.eq_of_length (by omega)).symm
    simp only [hα_ne, ↓reduceIte, List.mem_map, mem_wordsOfLength]
    obtain ⟨u, rfl⟩ := hpref
    refine ⟨u, ?_, rfl⟩
    rw [List.length_append] at hσ_len
    omega
  | k + 1, α, σ, hlen, hσ_len, hpref, hne => by
    obtain ⟨u, rfl⟩ := hpref
    have hα_len : (sidedEmb α).length ≤ 2 * α.length := length_sidedEmb_le α
    have hu_len : 2 ≤ u.length := by rw [List.length_append] at hσ_len; omega
    rcases u with _ | ⟨b₀, u'⟩
    · simp at hu_len
    · have hc : ∃ c : Fin 3, sidedEmb (α ++ [c]) <+: sidedEmb α ++ b₀ :: u' := by
        cases b₀
        · exact ⟨0, by simp [sidedEmb_append, sidedEmb_cons, sidedEmb_nil, fin3ToBools]⟩
        · rcases u' with _ | ⟨b₁, u''⟩
          · simp at hu_len
          · cases b₁
            · exact ⟨2, by simp [sidedEmb_append, sidedEmb_cons, sidedEmb_nil, fin3ToBools]⟩
            · exact ⟨1, by simp [sidedEmb_append, sidedEmb_cons, sidedEmb_nil, fin3ToBools]⟩
      obtain ⟨c, hc_pref⟩ := hc
      have hmem := mem_dfsWords_of_prefix l k (α ++ [c]) (sidedEmb α ++ b₀ :: u')
        (by simp; omega) hσ_len hc_pref hne
      simp only [dfsWords, List.mem_append]
      fin_cases c
      · exact Or.inl (Or.inl hmem)
      · exact Or.inl (Or.inr hmem)
      · exact Or.inr hmem

private lemma dfsWords_split (l : ℕ) (α : List (Fin 3)) :
    ∀ (γ : List (Fin 3)), γ.length + α.length < l →
      ∃ p q : List (List Bool),
        dfsWords l γ (l - γ.length) =
          p ++ dfsWords l (γ ++ α ++ [2]) (l - (γ ++ α).length - 1) ++ q ∧
        dfsWords l (γ ++ α ++ [0]) (l - (γ ++ α).length - 1) ⊆ p ∧
        dfsWords l (γ ++ α ++ [1]) (l - (γ ++ α).length - 1) ⊆ p := by
  induction α with
  | nil =>
    intro γ hlt
    have hk : l - γ.length = (l - γ.length - 1) + 1 := by omega
    rw [hk]
    simp only [List.append_nil]
    refine ⟨dfsWords l (γ ++ [0]) (l - γ.length - 1) ++
        dfsWords l (γ ++ [1]) (l - γ.length - 1), [], ?_, ?_, ?_⟩
    · simp [dfsWords]
    · exact List.subset_append_left _ _
    · exact List.subset_append_right _ _
  | cons c α ih =>
    intro γ hlt
    have hlt' : (γ ++ [c]).length + α.length < l := by simp at hlt ⊢; omega
    obtain ⟨p', q', heq, h0, h1⟩ := ih (γ ++ [c]) hlt'
    have hγc : l - γ.length = (l - (γ ++ [c]).length) + 1 := by simp at hlt ⊢; omega
    have hassoc : (γ ++ [c]) ++ α = γ ++ c :: α := by simp
    rw [hassoc] at heq h0 h1
    rw [hγc]
    simp only [dfsWords]
    have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
    rcases hc with rfl | rfl | rfl
    · refine ⟨p', q' ++ dfsWords l (γ ++ [1]) (l - (γ ++ [0]).length) ++
          dfsWords l (γ ++ [2]) (l - (γ ++ [0]).length), ?_, h0, h1⟩
      rw [heq]; simp [List.append_assoc]
    · refine ⟨dfsWords l (γ ++ [0]) (l - (γ ++ [1]).length) ++ p',
          q' ++ dfsWords l (γ ++ [2]) (l - (γ ++ [1]).length), ?_, ?_, ?_⟩
      · rw [heq]; simp [List.append_assoc]
      · exact fun x hx ↦ List.mem_append_right _ (h0 hx)
      · exact fun x hx ↦ List.mem_append_right _ (h1 hx)
    · refine ⟨dfsWords l (γ ++ [0]) (l - (γ ++ [2]).length) ++
          dfsWords l (γ ++ [1]) (l - (γ ++ [2]).length) ++ p', q', ?_, ?_, ?_⟩
      · rw [heq]; simp [List.append_assoc]
      · exact fun x hx ↦ List.mem_append_right _ (h0 hx)
      · exact fun x hx ↦ List.mem_append_right _ (h1 hx)

/-! ### 3. Supermartingale Child Lifting, Conditional Measure, and Variance Bounds -/

private lemma one_le_vecL1Norm_of_forall_ext {k : ℕ} {M : Fin k → List Bool → ℝ}
    (hsm : ∀ j, IsSupermartingale (M j)) {u : List Bool} {n : ℕ}
    (hext : ∀ r : List Bool, r.length = n - u.length → 1 ≤ vecL1Norm (fun j ↦ M j (u ++ r))) :
    1 ≤ vecL1Norm (fun j ↦ M j u) := by
  let F := stringsOfLength (n - u.length)
  have hFpf : IsPrefixFree (F : Set (List Bool)) :=
    IsPrefixFree.of_length_eq (n - u.length) fun r hr ↦ mem_stringsOfLength.mp hr
  have hsum1 : ∑ r ∈ F, (2 : ℝ)⁻¹ ^ r.length = 1 := by
    have hcongr : ∑ r ∈ F, (2 : ℝ)⁻¹ ^ r.length = ∑ _r ∈ F, (2 : ℝ)⁻¹ ^ (n - u.length) :=
      Finset.sum_congr rfl fun r hr ↦ by rw [mem_stringsOfLength.mp hr]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_stringsOfLength, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  calc (1 : ℝ) = ∑ r ∈ F, (2 : ℝ)⁻¹ ^ r.length * 1 := by rw [← Finset.sum_mul, hsum1, one_mul]
    _ ≤ ∑ r ∈ F, (2 : ℝ)⁻¹ ^ r.length * vecL1Norm (fun j ↦ M j (u ++ r)) :=
        Finset.sum_le_sum fun r hr ↦
          mul_le_mul_of_nonneg_left (hext r (mem_stringsOfLength.mp hr)) (by positivity)
    _ = ∑ r ∈ F, (2 : ℝ)⁻¹ ^ r.length * ∑ j : Fin k, M j (u ++ r) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [vecL1Norm_eq_sum_of_nonneg fun j ↦ (hsm j).nonneg (u ++ r)]
    _ = ∑ j : Fin k, ∑ r ∈ F, (2 : ℝ)⁻¹ ^ r.length * M j (u ++ r) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ j : Fin k, M j u :=
        Finset.sum_le_sum fun j _ ↦ by
          simpa using (isSupermartingale_shift (hsm j) u).sum_two_inv_pow_mul_le hFpf
    _ = vecL1Norm (fun j ↦ M j u) :=
        (vecL1Norm_eq_sum_of_nonneg fun j ↦ (hsm j).nonneg u).symm

private lemma condWordMeasure_le_three_fourths {n : ℕ} {pref : List (List Bool)}
    {ρ : List Bool} (hpref : ∀ σ ∈ pref, σ.length = n) (hρ : ρ.length + 2 ≤ n)
    (hno2 : ∀ σ ∈ pref, ¬ ρ ++ [true, false] <+: σ) :
    condWordMeasure n pref ρ ≤ 3 / 4 := by
  let S := (stringsOfLength n).filter (fun σ ↦ ρ <+: σ)
  let S₂ := (stringsOfLength n).filter (fun σ ↦ ρ ++ [true, false] <+: σ)
  let F := (pref.filter fun σ ↦ decide (ρ <+: σ)).toFinset
  have hS₂_sub : S₂ ⊆ S := fun σ hσ ↦ by
    obtain ⟨hl, hp⟩ := Finset.mem_filter.mp hσ
    exact Finset.mem_filter.mpr ⟨hl, (List.prefix_append _ _).trans hp⟩
  have hF_sub : F ⊆ S \ S₂ := fun σ hσ ↦ by
    simp only [F, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hσ
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem_stringsOfLength.mpr (hpref σ hσ.1),
      hσ.2⟩, fun h2 ↦ hno2 σ hσ.1 (Finset.mem_filter.mp h2).2⟩
  have hS_eq : S = (stringsOfLength (n - ρ.length)).image (ρ ++ ·) := by
    ext σ; simp only [S, Finset.mem_filter, mem_stringsOfLength, Finset.mem_image]
    refine ⟨fun ⟨hl, t, ht⟩ ↦ ⟨t, by rw [← ht, List.length_append] at hl; omega, ht⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩; exact ⟨by rw [List.length_append, ht]; omega, List.prefix_append _ _⟩
  have hS₂_eq : S₂ = (stringsOfLength (n - (ρ.length + 2))).image (ρ ++ [true, false] ++ ·) := by
    ext σ; simp only [S₂, Finset.mem_filter, mem_stringsOfLength, Finset.mem_image]
    refine ⟨fun ⟨hl, t, ht⟩ ↦ ⟨t, by
      rw [← ht, List.length_append, List.length_append] at hl; simp at hl; omega, ht⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩
    exact ⟨by simp [List.length_append, ht]; omega, List.prefix_append _ _⟩
  have hS_card : S.card = 2 ^ (n - ρ.length) := by
    rw [hS_eq, Finset.card_image_of_injective _ (List.append_right_injective ρ),
      card_stringsOfLength]
  have hS₂_card : S₂.card = 2 ^ (n - (ρ.length + 2)) := by
    rw [hS₂_eq, Finset.card_image_of_injective _ (List.append_right_injective _),
      card_stringsOfLength]
  have hF_card : F.card ≤ 3 * 2 ^ (n - (ρ.length + 2)) := by
    have hsdiff := Finset.card_sdiff_add_card_eq_card hS₂_sub
    have hpow : 2 ^ (n - ρ.length) = 4 * 2 ^ (n - (ρ.length + 2)) := by
      have : n - ρ.length = (n - (ρ.length + 2)) + 2 := by omega
      rw [this, pow_add]; ring
    exact (Finset.card_le_card hF_sub).trans (by omega)
  have hpow : (2 : ℝ) ^ ρ.length * (3 * (2 : ℝ) ^ (n - (ρ.length + 2))) * (2 : ℝ)⁻¹ ^ n =
      3 / 4 := by
    have hpow1 : (2 : ℝ) ^ ρ.length * (2 : ℝ) ^ (n - (ρ.length + 2)) * (2 : ℝ) ^ 2 =
        (2 : ℝ) ^ n := by
      rw [← pow_add, ← pow_add, show ρ.length + (n - (ρ.length + 2)) + 2 = n by omega]
    have hpow2 : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    calc (2 : ℝ) ^ ρ.length * (3 * (2 : ℝ) ^ (n - (ρ.length + 2))) * (2 : ℝ)⁻¹ ^ n
        = (3 / 4) * (((2 : ℝ) ^ ρ.length * (2 : ℝ) ^ (n - (ρ.length + 2)) * (2 : ℝ) ^ 2) *
            (2 : ℝ)⁻¹ ^ n) := by ring
      _ = 3 / 4 := by rw [hpow1, hpow2, mul_one]
  have hdedup : (pref.filter fun σ ↦ decide (ρ <+: σ)).dedup.length = F.card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
    congr 1; ext σ; simp [F]
  rw [condWordMeasure_def, wordListMeasure_def, hdedup]
  calc (2 : ℝ) ^ ρ.length * ((F.card : ℝ) * (2 : ℝ)⁻¹ ^ n)
      ≤ (2 : ℝ) ^ ρ.length * (((3 * 2 ^ (n - (ρ.length + 2)) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
        gcongr
    _ = 3 / 4 := by push_cast; linarith [hpow]

private lemma condVarVec_image_append {k : ℕ} (M : Fin k → List Bool → ℝ)
    (ρ : List Bool) {B : Finset (List Bool)} (hB : IsPrefixFree (B : Set (List Bool))) :
    condVarVec M (B.image (ρ ++ ·)) = condVarVec (fun j u ↦ M j (ρ ++ u)) B := by
  have hBρ : IsPrefixFree ((B.image (ρ ++ ·) : Finset (List Bool)) : Set (List Bool)) := by
    intro σ₁ h₁ σ₂ h₂ hpref
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
    rw [List.prefix_append_right_inj] at hpref
    rw [hB u₁ hu₁ u₂ hu₂ hpref]
  have hinj : Function.Injective (ρ ++ ·) := List.append_right_injective ρ
  have hm_eq : strSetMeasure ((B.image (ρ ++ ·) : Finset _) : Set (List Bool)) =
      (2 : ℝ)⁻¹ ^ ρ.length * strSetMeasure (B : Set (List Bool)) := by
    rw [strSetMeasure_finset_eq_sum hBρ, strSetMeasure_finset_eq_sum hB,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [List.length_append, pow_add]
  have hint_eq : ∀ f : List Bool → ℝ, strIntegral (B.image (ρ ++ ·)) f =
      (2 : ℝ)⁻¹ ^ ρ.length * strIntegral B (fun u ↦ f (ρ ++ u)) := fun f ↦ by
    rw [strIntegral_def, strIntegral_def, Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [List.length_append, pow_add]; ring
  have hce_eq : ∀ j : Fin k,
      condExpVec M (B.image (ρ ++ ·)) j = condExpVec (fun j u ↦ M j (ρ ++ u)) B j := fun j ↦ by
    rw [condExpVec_apply, condExpVec_apply, hint_eq, hm_eq]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))
  rw [condVarVec_def, condVarVec_def, hm_eq, hint_eq]
  simp_rw [hce_eq]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))

private lemma strSetMeasure_mul_condVarVec_mono {k : ℕ} (M : Fin k → List Bool → ℝ)
    {S₀ S₁ : Finset (List Bool)} (hsub : S₀ ⊆ S₁)
    (hS₀ : IsPrefixFree (S₀ : Set (List Bool))) (hS₁ : IsPrefixFree (S₁ : Set (List Bool)))
    (hne₀ : S₀.Nonempty) :
    strSetMeasure (S₀ : Set (List Bool)) * condVarVec M S₀ ≤
      strSetMeasure (S₁ : Set (List Bool)) * condVarVec M S₁ := by
  have hm₀ : 0 < strSetMeasure (S₀ : Set (List Bool)) := strSetMeasure_finset_pos hS₀ hne₀
  have hm₁ : 0 < strSetMeasure (S₁ : Set (List Bool)) :=
    strSetMeasure_finset_pos hS₁ (hne₀.mono hsub)
  rw [condVarVec_def, mul_div_cancel₀ _ hm₀.ne', condVarVec_def, mul_div_cancel₀ _ hm₁.ne']
  simp only [strIntegral_def, vecL2Sq_def]
  simp_rw [Finset.sum_mul, Finset.sum_comm (s := S₀), Finset.sum_comm (s := S₁)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let μ₀ := condExpVec M S₀ j
  let c := condExpVec M S₁ j
  let w : List Bool → ℝ := fun σ ↦ (2 : ℝ)⁻¹ ^ σ.length
  have hw₀ : ∑ σ ∈ S₀, w σ = strSetMeasure (S₀ : Set (List Bool)) :=
    (strSetMeasure_finset_eq_sum hS₀).symm
  have hcross : ∑ σ ∈ S₀, (M j σ - μ₀) * w σ = 0 := by
    have hsum_eq : ∑ σ ∈ S₀, (M j σ - μ₀) * w σ =
        strIntegral S₀ (M j) - μ₀ * strSetMeasure (S₀ : Set (List Bool)) := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw₀, strIntegral_def, w]
    rw [hsum_eq]
    dsimp only [μ₀]
    rw [condExpVec_apply, div_mul_cancel₀ _ hm₀.ne', sub_self]
  have hmin : ∑ σ ∈ S₀, (M j σ - μ₀) ^ 2 * w σ ≤ ∑ σ ∈ S₀, (M j σ - c) ^ 2 * w σ := by
    have hpt : ∀ σ ∈ S₀, (M j σ - c) ^ 2 * w σ =
        (M j σ - μ₀) ^ 2 * w σ + 2 * (μ₀ - c) * ((M j σ - μ₀) * w σ) +
          (μ₀ - c) ^ 2 * w σ := fun σ _ ↦ by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hcross, mul_zero, add_zero]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun σ _ ↦ mul_nonneg (sq_nonneg _) (by positivity))
  exact hmin.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
    mul_nonneg (sq_nonneg _) (by positivity))

/-! ### 4. Restricted Dynamic, Strict Dynamic, and Catching Games -/

private def fin3BoolsLevel (r : ℕ) : Finset (List Bool) :=
  (fin3Words r).toFinset.image sidedEmb

private lemma fin3BoolsLevel_length_le {l r : ℕ} (hr : r ≤ l) {σ : List Bool}
    (hσ : σ ∈ fin3BoolsLevel r) : σ.length ≤ 2 * l := by
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hσ
  have hlenα := mem_fin3Words.mp (List.mem_toFinset.mp hα)
  exact (length_sidedEmb_le α).trans (by omega)

private lemma isPrefixFree_fin3BoolsLevel (r : ℕ) :
    IsPrefixFree (fin3BoolsLevel r : Set (List Bool)) := by
  intro σ₁ h₁ σ₂ h₂ hpref
  obtain ⟨α₁, hα₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
  obtain ⟨α₂, hα₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
  have hl₁ := mem_fin3Words.mp (List.mem_toFinset.mp hα₁)
  have hl₂ := mem_fin3Words.mp (List.mem_toFinset.mp hα₂)
  have hpa := sidedEmb_prefix_cancel (u := []) (v := []) (by simpa using hpref) (by omega)
  rw [hpa.eq_of_length (by omega)]

private lemma biUnion_fin3BoolsLevel_eq_univ (r : ℕ) :
    (⋃ σ ∈ (fin3BoolsLevel r : Set (List Bool)), PiNat.wordCylinder σ) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun X ↦ ?_
  obtain ⟨α, hα, hX⟩ := fin3Words_cover r X
  exact Set.mem_iUnion₂.mpr ⟨sidedEmb α, Finset.mem_image.mpr
    ⟨α, List.mem_toFinset.mpr hα, rfl⟩, hX⟩

private lemma fin3BoolsLevel_refine (r : ℕ) {σ : List Bool} (hσ : σ ∈ fin3BoolsLevel (r + 1)) :
    ∃ ρ ∈ fin3BoolsLevel r, ρ <+: σ := by
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hσ
  have hl := mem_fin3Words.mp (List.mem_toFinset.mp hα)
  obtain ⟨β, c, rfl⟩ := (List.eq_nil_or_concat α).resolve_left (fun h0 ↦ by simp [h0] at hl)
  refine ⟨sidedEmb β, Finset.mem_image.mpr ⟨β, List.mem_toFinset.mpr
    (mem_fin3Words.mpr (by simp at hl; omega)), rfl⟩, ?_⟩
  rw [List.concat_eq_append, sidedEmb_append]
  exact List.prefix_append _ _

private lemma fin3BoolsLevel_filter_prefix {r : ℕ} {α : List (Fin 3)} (hα : α.length = r) :
    (fin3BoolsLevel (r + 1)).filter (fun σ ↦ sidedEmb α <+: σ) =
      ({[false], [true, true], [true, false]} : Finset (List Bool)).image (sidedEmb α ++ ·) := by
  ext σ
  simp only [fin3BoolsLevel, Finset.mem_filter, Finset.mem_image, List.mem_toFinset,
    mem_fin3Words]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨β, hβ_len, rfl⟩, hpre⟩
    have hαβ := sidedEmb_prefix_cancel (u := []) (v := []) (by simpa using hpre) (by omega)
    obtain ⟨t, rfl⟩ := hαβ
    have ht_len : t.length = 1 := by simp at hβ_len; omega
    rcases t with _ | ⟨c, _ | _⟩
    · simp at ht_len
    · refine ⟨fin3ToBools c, ?_, sidedEmb_append_singleton α c |>.symm⟩
      fin_cases c <;> simp [fin3ToBools]
    · simp at ht_len
  · rintro ⟨u, hu, rfl⟩
    have hc : ∃ c : Fin 3, fin3ToBools c = u := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    obtain ⟨c, rfl⟩ := hc
    refine ⟨⟨α ++ [c], by simp [hα], sidedEmb_append_singleton α c⟩, List.prefix_append _ _⟩

private lemma isPrefixFree_S0 :
    IsPrefixFree (({[false], [true, true]} : Finset (List Bool)) : Set (List Bool)) := by
  intro u hu v hv huv
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp at huv ⊢

private lemma isPrefixFree_S1 :
    IsPrefixFree
      (({[false], [true, true], [true, false]} : Finset (List Bool)) : Set (List Bool)) := by
  intro u hu v hv huv
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp at huv ⊢

private lemma three_sixteenth_var_le_condVarVec_S1
    {a δ : ℝ} (ha : 0 < a) (hδ_sq : δ ^ 2 ≤ ((1 / (16 * a)) ^ 2) / 4)
    {M_bef M_end : Fin 2 → List Bool → ℝ}
    (hsm_bef : ∀ j, IsSupermartingale (M_bef j))
    (hsided_bef : ∀ j, IsISided (decide (j.1 = 1)) (M_bef j))
    (hsm_end : ∀ j, IsSupermartingale (M_end j))
    (hM_le : ∀ j τ, M_bef j τ ≤ M_end j τ)
    (ρ : List Bool)
    (hgap : 1 / (4 * a) < 1 - vecL1Norm (fun j ↦ M_bef j ρ))
    (hcatch_0 : 1 ≤ vecL1Norm (fun j ↦ M_bef j (ρ ++ [false])))
    (hcatch_11 : 1 ≤ vecL1Norm (fun j ↦ M_bef j (ρ ++ [true, true])))
    (hbdd_0 : vecL1Norm (fun j ↦ M_end j (ρ ++ [false])) ≤ 1 + δ)
    (hbdd_11 : vecL1Norm (fun j ↦ M_end j (ρ ++ [true, true])) ≤ 1 + δ) :
    (3 / 16) * (1 / (16 * a)) ^ 2 ≤
      condVarVec (fun j u ↦ M_end j (ρ ++ u)) {[false], [true, true], [true, false]} := by
  let c_var : ℝ := (1 / (16 * a)) ^ 2
  let Mb : Bool → List Bool → ℝ := fun b u ↦ M_bef (if b then (1 : Fin 2) else 0) (ρ ++ u)
  have hMb_eq (i : Fin 2) (u : List Bool) : Mb (decide (i.1 = 1)) u = M_bef i (ρ ++ u) := by
    fin_cases i <;> rfl
  have h0' : 1 ≤ vecL1Norm (fun i : Fin 2 ↦ Mb (decide (i.1 = 1)) [false]) := by
    simpa only [hMb_eq] using hcatch_0
  have h11' : 1 ≤ vecL1Norm (fun i : Fin 2 ↦ Mb (decide (i.1 = 1)) [true, true]) := by
    simpa only [hMb_eq] using hcatch_11
  have hclaim := claim_singleSided_root_gap_le_var (M := Mb)
    (fun b ↦ isSupermartingale_shift (hsm_bef (if b then 1 else 0)) ρ)
    (fun b ↦ by
      cases b
      · exact (hsided_bef 0).shift ρ
      · exact (hsided_bef 1).shift ρ)
    h0' h11'
  simp only [hMb_eq, List.append_nil] at hclaim
  let S₀ : Finset (List Bool) := {[false], [true, true]}
  have hS₀_ne : S₀.Nonempty := ⟨[false], by simp [S₀]⟩
  let M_bs : Fin 2 → List Bool → ℝ := fun j u ↦ M_bef j (ρ ++ u)
  let M_es : Fin 2 → List Bool → ℝ := fun j u ↦ M_end j (ρ ++ u)
  have hMb_fun : (fun i : Fin 2 ↦ Mb (decide (i.1 = 1))) = M_bs := by
    ext i u; exact hMb_eq i u
  rw [hMb_fun] at hclaim
  have h16 : 1 / (4 * a) = 4 * (1 / (16 * a)) := by ring
  have hvar_bef : c_var ≤ condVarVec M_bs S₀ := by
    have hrt_gt : 1 / (16 * a) < Real.sqrt (condVarVec M_bs S₀) := by
      change 1 - vecL1Norm (fun j ↦ M_bef j ρ) ≤ 4 * Real.sqrt (condVarVec M_bs S₀) at hclaim
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hrt_gt.le 2
    rwa [Real.sq_sqrt (condVarVec_nonneg _ _)] at hsq
  let Δ : Fin 2 → List Bool → ℝ := fun j u ↦ M_bs j u - M_es j u
  have hM_bs_eq : M_bs = fun j u ↦ M_es j u + Δ j u := by ext j u; simp [Δ]
  have hadd_var := condVarVec_add_le M_es Δ isPrefixFree_S0 hS₀_ne
  rw [← hM_bs_eq] at hadd_var
  have hΔ_var : condVarVec Δ S₀ ≤ δ ^ 2 := by
    have havg := condVarVec_le_avg_l2Sq Δ isPrefixFree_S0 hS₀_ne
    have hmpos := strSetMeasure_finset_pos isPrefixFree_S0 hS₀_ne
    have hpt_Δ : ∀ u ∈ S₀, vecL2Sq (fun j ↦ Δ j u) ≤ δ ^ 2 := by
      intro u hu
      have h1_u : 1 ≤ vecL1Norm (fun j ↦ M_bef j (ρ ++ u)) := by
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      have hb_u : vecL1Norm (fun j ↦ M_end j (ρ ++ u)) ≤ 1 + δ := by
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      have hdiff_nn : ∀ j : Fin 2, 0 ≤ M_es j u - M_bs j u := fun j ↦ sub_nonneg.mpr (hM_le j _)
      have hsum_diff : ∑ j : Fin 2, (M_es j u - M_bs j u) ≤ δ := by
        rw [Finset.sum_sub_distrib,
          ← vecL1Norm_eq_sum_of_nonneg fun j ↦ (hsm_end j).nonneg _,
          ← vecL1Norm_eq_sum_of_nonneg fun j ↦ (hsm_bef j).nonneg _]
        linarith
      calc vecL2Sq (fun j ↦ Δ j u) = ∑ j : Fin 2, (M_es j u - M_bs j u) ^ 2 := by
            simp only [vecL2Sq_def, Δ]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ (∑ j : Fin 2, (M_es j u - M_bs j u)) ^ 2 := by
            rw [Fin.sum_univ_two, Fin.sum_univ_two]
            nlinarith [hdiff_nn 0, hdiff_nn 1]
        _ ≤ δ ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hdiff_nn j) hsum_diff 2
    have hint := strIntegral_le_strIntegral hpt_Δ
    rw [strIntegral_const, ← strSetMeasure_finset_eq_sum isPrefixFree_S0] at hint
    exact havg.trans ((div_le_iff₀ hmpos).mpr hint)
  have hvar_end0 : c_var / 4 ≤ condVarVec M_es S₀ := by linarith [hvar_bef, hadd_var, hΔ_var]
  let S₁ : Finset (List Bool) := {[false], [true, true], [true, false]}
  have hS₀_sub : S₀ ⊆ S₁ := by
    intro u hu
    simp only [S₀, S₁, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl <;> simp
  have hmeas₀ : strSetMeasure (S₀ : Set (List Bool)) = 3 / 4 := by
    rw [strSetMeasure_finset_eq_sum isPrefixFree_S0, Finset.sum_pair (by decide)]
    norm_num
  have hmeas₁ : strSetMeasure (S₁ : Set (List Bool)) = 1 := by
    rw [strSetMeasure_finset_eq_sum isPrefixFree_S1, Finset.sum_insert (by simp),
      Finset.sum_pair (by decide)]
    norm_num
  have hmono_var := strSetMeasure_mul_condVarVec_mono M_es hS₀_sub
    isPrefixFree_S0 isPrefixFree_S1 hS₀_ne
  rw [hmeas₀, hmeas₁, one_mul] at hmono_var
  change (3 / 16) * c_var ≤ condVarVec M_es S₁
  linarith

/-- **Lemma 2.15 (`singlem43`)**: Alice wins the restricted dynamic game
`ClassRestrictedDynamicWins singleSidedTuple a δ n` for every `a > 0`. -/
theorem singleSided_restrictedDynamicWins {a : ℝ} (ha : 0 < a) :
    ∃ n : ℕ, ∃ δ > 0, ClassRestrictedDynamicWins singleSidedTuple a δ n := by
  classical
  let c_var : ℝ := (1 / (16 * a)) ^ 2
  have hc_pos : 0 < c_var := by positivity
  let δ : ℝ := min 1 (Real.sqrt (c_var / 4))
  have hδ_pos : 0 < δ := lt_min one_pos (Real.sqrt_pos.mpr (by positivity))
  have hδ_sq : δ ^ 2 ≤ c_var / 4 := by
    have hle : δ ≤ Real.sqrt (c_var / 4) := min_le_right _ _
    calc δ ^ 2 ≤ (Real.sqrt (c_var / 4)) ^ 2 := pow_le_pow_left₀ hδ_pos.le hle 2
      _ = c_var / 4 := Real.sq_sqrt (by positivity)
  obtain ⟨l₀, hl₀⟩ := exists_nat_gt (40 / ((3 / 16) * c_var))
  let l : ℕ := max 1 l₀
  have hl_pos : 1 ≤ l := le_max_left 1 l₀
  have hl_gt : 40 < (l : ℝ) * ((3 / 16) * c_var) := by
    have hcast : (l₀ : ℝ) ≤ (l : ℝ) := by exact_mod_cast le_max_right 1 l₀
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (3 / 16) * c_var)).mp hl₀
    nlinarith [show (0 : ℝ) < (3 / 16) * c_var by positivity]
  let n : ℕ := 2 * l
  refine ⟨n, δ, hδ_pos, ?_⟩
  rw [classRestrictedDynamicWins_iff]
  let lastα : List (Fin 3) := List.replicate l 2
  let lastWord : List Bool := sidedEmb lastα
  let allWords : List (List Bool) := dfsWords l [] l
  have hlast_len : lastWord.length = n := length_sidedEmb_replicate_two l
  have hall_len : ∀ σ ∈ allWords, σ.length = n := fun σ hσ ↦
    (dfsWords_spec l l [] (by simp) σ hσ).1
  have hall_nodup : allWords.Nodup := dfsWords_nodup l l [] (by simp)
  have hlast_not : lastWord ∉ allWords := lastWord_not_mem_dfsWords l l [] (by simp)
  have hall_cov : ∀ σ : List Bool, σ.length = n → σ ≠ lastWord → σ ∈ allWords :=
    fun σ hσ hne ↦ mem_dfsWords_of_prefix l l [] σ (by simp) hσ (List.nil_prefix) hne
  let Inv (h : GameHistory 2) (rem : List (List Bool)) : Prop :=
    playedStrings h ++ rem = allWords ∧
    (h ≠ [] → ∀ j, h.map (fun p ↦ p.2 j) ∈ singleSidedTuple j) ∧
    (∀ h_sub : GameHistory 2, ∀ hne : h_sub ≠ [], h_sub <+: h →
      (∀ τ ∈ playedStrings h_sub, 1 ≤ vecL1Norm (fun j ↦ (h_sub.getLast hne).2 j τ)) ∧
      (¬ ∃ ρ : List Bool, ρ.length ≤ n ∧ ReceivesAttention h_sub a n ρ) ∧
      (∀ u : List Bool, u.length ≤ n → vecL1Norm (fun j ↦ (h_sub.getLast hne).2 j u) ≤ 1 + δ))
  suffices ∀ rem : List (List Bool), ∀ h : GameHistory 2, Inv h rem →
      CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
        (fun h σ M ↦ (∀ j, histCoord h M j ∈ singleSidedTuple j) ∧
          (∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ)) ∧
          (∀ ρ : List Bool, ρ.length ≤ n → vecL1Norm (fun j ↦ M j ρ) ≤ 1 + δ))
        (fun h ↦ ∃ hne : h ≠ [], 1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
          (1 / a) * (1 - wordListMeasure n (playedStrings h)))
        (fun A ↦ wordListMeasure n A < 1) h from
    this allWords [] ⟨by simp, fun h ↦ False.elim (h rfl),
      fun _ hne hp ↦ False.elim (hne (List.prefix_nil.mp hp))⟩
  intro rem
  induction rem with
  | nil =>
    intro h_end ⟨hplay_end, hmem_end, hinv_end⟩
    rw [List.append_nil] at hplay_end
    have hall_ne : allWords ≠ [] := by
      let w := [false] ++ List.replicate (n - 1) false
      have hw_len : w.length = n := by simp [w, n]; omega
      have hw_ne : w ≠ lastWord := by
        intro heq
        have h0 := congr_arg List.head? heq
        have hlast_head : lastWord.head? = some true := by
          have hl1 : l = (l - 1) + 1 := by omega
          rw [show lastWord = sidedEmb (List.replicate l 2) from rfl, hl1,
            List.replicate_succ, sidedEmb_cons]
          simp [fin3ToBools]
        simp [w, hlast_head] at h0
      exact List.ne_nil_of_mem (hall_cov w hw_len hw_ne)
    have hne_end : h_end ≠ [] := fun h0 ↦ hall_ne (by simp [← hplay_end, h0])
    have hcost_end : wordListMeasure n (playedStrings h_end) < 1 :=
      wordListMeasure_lt_one_of_exists_not_mem (fun σ hσ ↦ hall_len σ (hplay_end ▸ hσ))
        ⟨lastWord, hlast_len, hplay_end.symm ▸ hlast_not⟩
    let M_end := (h_end.getLast hne_end).2
    by_cases hwin1 : 1 ≤ vecL1Norm (fun j ↦ M_end j [])
    · refine CanWinFrom.win ⟨hne_end, ?_⟩ hcost_end
      have hnonneg : 0 ≤ (1 / a) * (1 - wordListMeasure n (playedStrings h_end)) :=
        mul_nonneg (by positivity) (by linarith)
      change 1 - vecL1Norm (fun j ↦ M_end j []) ≤ _
      linarith
    · exfalso
      have hroot_lt : vecL1Norm (fun j ↦ M_end j []) < 1 := not_le.mp hwin1
      have hM_end_mem := hmem_end hne_end
      have hsm_end : ∀ j : Fin 2, IsSupermartingale (M_end j) := fun j ↦
        (isSupermartingaleClass_singleSidedApproxClass _).isSupermartingale (hM_end_mem j)
          (List.mem_map.mpr ⟨h_end.getLast hne_end, List.getLast_mem hne_end, rfl⟩)
      obtain ⟨hcatch_end, _, hbdd_end⟩ := hinv_end h_end hne_end (List.prefix_refl _)
      have hstep_var : ∀ r ∈ Finset.range l,
          (3 / 16) * c_var ≤
            strIntegral (fin3BoolsLevel r)
              (fun ρ ↦ condVarVec M_end ((fin3BoolsLevel (r + 1)).filter (fun σ ↦ ρ <+: σ))) := by
        intro r hr
        have hr_lt : r < l := Finset.mem_range.mp hr
        have hmBr : strSetMeasure (fin3BoolsLevel r : Set (List Bool)) = 1 :=
          strSetMeasure_of_biUnion_eq_univ (biUnion_fin3BoolsLevel_eq_univ r)
        have hsum_Br : ∑ ρ ∈ fin3BoolsLevel r, (2 : ℝ)⁻¹ ^ ρ.length = 1 := by
          rw [← strSetMeasure_finset_eq_sum (isPrefixFree_fin3BoolsLevel r), hmBr]
        have hpt : ∀ ρ ∈ fin3BoolsLevel r, (3 / 16) * c_var ≤
            condVarVec M_end ((fin3BoolsLevel (r + 1)).filter (fun σ ↦ ρ <+: σ)) := by
          intro ρ hρ
          obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hρ
          have hα_len : α.length = r := mem_fin3Words.mp (List.mem_toFinset.mp hα)
          have hα_lt : α.length < l := by omega
          have hα2_le : (sidedEmb α).length + 2 ≤ n := by
            have := length_sidedEmb_le α; dsimp only [n]; omega
          obtain ⟨pref, post, hall_split, h0_sub, h1_sub⟩ :=
            dfsWords_split l α [] (by simpa using hα_lt)
          simp only [List.nil_append, List.length_nil, Nat.sub_zero] at hall_split h0_sub h1_sub
          have hpref_len : ∀ σ ∈ pref, σ.length = n := fun σ hσ ↦ hall_len σ <| by
            change σ ∈ dfsWords l [] l
            rw [hall_split]
            exact List.mem_append_left _ (List.mem_append_left _ hσ)
          have hpref_ne : pref ≠ [] := by
            let t₀ := List.replicate (n - (sidedEmb (α ++ [0])).length) false
            let w₀ := sidedEmb (α ++ [0]) ++ t₀
            have hle₀ : (sidedEmb (α ++ [0])).length ≤ n := by
              rw [sidedEmb_append_singleton, fin3ToBools, List.length_append, List.length_singleton]
              omega
            have hw₀_len : w₀.length = n := by
              simp only [w₀, t₀, List.length_append, List.length_replicate]; omega
            have hw₀_ne : w₀ ≠ lastWord :=
              ne_sidedEmb_replicate_two_of_prefix (by decide) hα_lt
            have hw₀_mem := mem_dfsWords_of_prefix l (l - α.length - 1) (α ++ [0]) w₀
              (by simp; omega) hw₀_len (List.prefix_append _ _) hw₀_ne
            exact List.ne_nil_of_mem (h0_sub hw₀_mem)
          have hpref_le : pref.length ≤ h_end.length := by
            have hlen_split := congr_arg List.length hall_split
            have hps_len : (playedStrings h_end).length = h_end.length := by
              rw [playedStrings_def, List.length_map]
            change allWords.length = _ at hlen_split
            rw [← hplay_end, hps_len] at hlen_split
            simp only [List.length_append] at hlen_split; omega
          have hpos_pref : 0 < pref.length := List.length_pos_of_ne_nil hpref_ne
          have hi_end : pref.length - 1 < h_end.length := by omega
          let h_before := h_end.take pref.length
          have hne_before : h_before ≠ [] := by
            intro h0
            have hlen0 := congr_arg List.length h0
            simp only [h_before, List.length_take, List.length_nil] at hlen0
            omega
          have hbefore_pref : h_before <+: h_end := List.take_prefix _ _
          have hbefore_ps : playedStrings h_before = pref := by
            have heq_ps : allWords.take pref.length = pref := by
              change (dfsWords l [] l).take pref.length = pref
              rw [hall_split, List.append_assoc, List.take_left]
            rw [playedStrings_def]
            dsimp only [h_before]
            rw [List.map_take, ← playedStrings_def, hplay_end, heq_ps]
          obtain ⟨hcatch_bef, hnoatt_bef, _⟩ := hinv_end h_before hne_before hbefore_pref
          let M_bef := (h_before.getLast hne_before).2
          have hlast_eq : h_before.getLast hne_before = h_end[pref.length - 1]'hi_end := by
            rw [List.getLast_eq_getElem]
            simp only [h_before, List.getElem_take, List.length_take]
            congr 1; omega
          have hM_bef_eq (j : Fin 2) : M_bef j = (h_end[pref.length - 1]'hi_end).2 j :=
            congr_arg (fun p ↦ p.2 j) hlast_eq
          have hM_bef_mem (j : Fin 2) : M_bef j ∈ h_end.map (fun p ↦ p.2 j) := by
            rw [hM_bef_eq j]
            exact List.mem_map.mpr ⟨h_end[pref.length - 1]'hi_end, List.getElem_mem hi_end, rfl⟩
          have hsm_bef : ∀ j : Fin 2, IsSupermartingale (M_bef j) := fun j ↦
            (isSupermartingaleClass_singleSidedApproxClass _).isSupermartingale
              (hM_end_mem j) (hM_bef_mem j)
          have hsided_bef : ∀ j : Fin 2, IsISided (decide (j.1 = 1)) (M_bef j) := fun j ↦
            ((mem_singleSidedApproxClass_iff.mp (hM_end_mem j)).2.1 (M_bef j) (hM_bef_mem j)).2
          have hM_bef_le : ∀ j : Fin 2, ∀ τ : List Bool, M_bef j τ ≤ M_end j τ := fun j τ ↦ by
            have hnd := (isNondecreasingClass_singleSidedApproxClass _).isNondecreasingList
              (hM_end_mem j)
            have hi : pref.length - 1 < (h_end.map fun p ↦ p.2 j).length := by
              rw [List.length_map]; exact hi_end
            have hle := hnd.le_getLast (mt List.map_eq_nil_iff.mp hne_end) hi τ
            rw [List.getElem_map, List.getLast_map] at hle
            rwa [hM_bef_eq j]
          have hno2_pref : ∀ σ ∈ pref, ¬ sidedEmb α ++ [true, false] <+: σ := by
            intro σ hσ hpre2
            have hσ_len := hpref_len σ hσ
            have hσ_ne : σ ≠ lastWord := fun heq ↦ hlast_not <| by
              change lastWord ∈ dfsWords l [] l
              rw [hall_split, ← heq]
              exact List.mem_append_left _ (List.mem_append_left _ hσ)
            have hpre_emb : sidedEmb (α ++ [2]) <+: σ := by
              rwa [sidedEmb_append_singleton, fin3ToBools]
            have hmem_mid := mem_dfsWords_of_prefix l (l - α.length - 1) (α ++ [2]) σ
              (by simp; omega) hσ_len hpre_emb hσ_ne
            have hnd_split : (pref ++ dfsWords l (α ++ [2]) (l - α.length - 1) ++ post).Nodup := by
              rw [← hall_split]; exact hall_nodup
            have hdisj := List.disjoint_of_nodup_append (List.nodup_append.mp hnd_split).1
            exact hdisj hσ hmem_mid
          have hcond_le : condWordMeasure n pref (sidedEmb α) ≤ 3 / 4 :=
            condWordMeasure_le_three_fourths hpref_len hα2_le hno2_pref
          have hgap_bef : 1 / (4 * a) < 1 - vecL1Norm (fun j ↦ M_bef j (sidedEmb α)) := by
            have hnoatt : ¬ ReceivesAttention h_before a n (sidedEmb α) := fun hatt ↦
              hnoatt_bef ⟨sidedEmb α, (Nat.le_add_right _ 2).trans hα2_le, hatt⟩
            have hgt : (1 / a) * (1 - condWordMeasure n pref (sidedEmb α)) <
                1 - vecL1Norm (fun j ↦ M_bef j (sidedEmb α)) := by
              by_contra! hle
              exact hnoatt (receivesAttention_iff.mpr
                ⟨hne_before, by rwa [hbefore_ps], by rw [hbefore_ps]; linarith⟩)
            have hquarter : 1 / 4 ≤ 1 - condWordMeasure n pref (sidedEmb α) := by linarith
            have ha_inv : 0 < 1 / a := by positivity
            calc 1 / (4 * a) = (1 / a) * (1 / 4) := by ring
              _ ≤ (1 / a) * (1 - condWordMeasure n pref (sidedEmb α)) :=
                  mul_le_mul_of_nonneg_left hquarter ha_inv.le
              _ < 1 - vecL1Norm (fun j ↦ M_bef j (sidedEmb α)) := hgt
          have hcatch_0 : 1 ≤ vecL1Norm (fun j ↦ M_bef j (sidedEmb α ++ [false])) := by
            refine one_le_vecL1Norm_of_forall_ext hsm_bef (n := n) fun t ht ↦ ?_
            let σ := (sidedEmb α ++ [false]) ++ t
            have hσ_len : σ.length = n := by
              simp only [σ, List.length_append, List.length_singleton] at ht ⊢; omega
            have hσ_ne : σ ≠ lastWord := by
              simpa only [σ, sidedEmb_append_singleton, fin3ToBools] using
                ne_sidedEmb_replicate_two_of_prefix (by decide : (0 : Fin 3) ≠ 2) hα_lt (t := t)
            have hpre_emb : sidedEmb (α ++ [0]) <+: σ := by
              rw [sidedEmb_append_singleton, fin3ToBools]
              exact List.prefix_append _ _
            have hmem := h0_sub (mem_dfsWords_of_prefix l (l - α.length - 1) (α ++ [0]) σ
              (by simp; omega) hσ_len hpre_emb hσ_ne)
            exact hcatch_bef σ (hbefore_ps ▸ hmem)
          have hcatch_11 : 1 ≤ vecL1Norm (fun j ↦ M_bef j (sidedEmb α ++ [true, true])) := by
            refine one_le_vecL1Norm_of_forall_ext hsm_bef (n := n) fun t ht ↦ ?_
            let σ := (sidedEmb α ++ [true, true]) ++ t
            have hσ_len : σ.length = n := by
              simp only [σ, List.length_append, List.length_cons, List.length_nil] at ht ⊢
              omega
            have hσ_ne : σ ≠ lastWord := by
              simpa only [σ, sidedEmb_append_singleton, fin3ToBools] using
                ne_sidedEmb_replicate_two_of_prefix (by decide : (1 : Fin 3) ≠ 2) hα_lt (t := t)
            have hpre_emb : sidedEmb (α ++ [1]) <+: σ := by
              rw [sidedEmb_append_singleton, fin3ToBools]
              exact List.prefix_append _ _
            have hmem := h1_sub (mem_dfsWords_of_prefix l (l - α.length - 1) (α ++ [1]) σ
              (by simp; omega) hσ_len hpre_emb hσ_ne)
            exact hcatch_bef σ (hbefore_ps ▸ hmem)
          have hbdd_0 : vecL1Norm (fun j ↦ M_end j (sidedEmb α ++ [false])) ≤ 1 + δ :=
            hbdd_end _ (by simp; omega)
          have hbdd_11 : vecL1Norm (fun j ↦ M_end j (sidedEmb α ++ [true, true])) ≤ 1 + δ :=
            hbdd_end _ (by simp; omega)
          have hvar_loc := three_sixteenth_var_le_condVarVec_S1 ha hδ_sq hsm_bef hsided_bef
            hsm_end hM_bef_le (sidedEmb α) hgap_bef hcatch_0 hcatch_11 hbdd_0 hbdd_11
          rw [fin3BoolsLevel_filter_prefix hα_len,
            condVarVec_image_append M_end (sidedEmb α) isPrefixFree_S1]
          exact hvar_loc
        calc (3 / 16) * c_var = strIntegral (fin3BoolsLevel r) (fun _ ↦ (3 / 16) * c_var) := by
                rw [strIntegral_const, hsum_Br, mul_one]
          _ ≤ strIntegral (fin3BoolsLevel r)
                (fun ρ ↦ condVarVec M_end ((fin3BoolsLevel (r + 1)).filter (fun σ ↦ ρ <+: σ))) :=
              strIntegral_le_strIntegral hpt
      have hsum_lo : (l : ℝ) * ((3 / 16) * c_var) ≤
          ∑ r ∈ Finset.range l, strIntegral (fin3BoolsLevel r)
            (fun ρ ↦ condVarVec M_end ((fin3BoolsLevel (r + 1)).filter (fun σ ↦ ρ <+: σ))) := by
        calc (l : ℝ) * ((3 / 16) * c_var)
            = ∑ _r ∈ Finset.range l, ((3 / 16) * c_var) := by simp [Finset.card_range]
          _ ≤ _ := Finset.sum_le_sum hstep_var
      have hbot : 1 - (2 : ℝ)⁻¹ ^ n ≤
          strIntegral (stringsOfLength n) (fun σ ↦ vecL1Norm (fun j ↦ M_end j σ)) := by
        have hlast_mem : lastWord ∈ stringsOfLength n := mem_stringsOfLength.mpr hlast_len
        have herase_le : ∑ _σ ∈ (stringsOfLength n).erase lastWord, (2 : ℝ)⁻¹ ^ n ≤
            strIntegral (stringsOfLength n) (fun σ ↦ vecL1Norm (fun j ↦ M_end j σ)) := by
          calc ∑ _σ ∈ (stringsOfLength n).erase lastWord, (2 : ℝ)⁻¹ ^ n
              ≤ ∑ σ ∈ (stringsOfLength n).erase lastWord,
                  vecL1Norm (fun j ↦ M_end j σ) * (2 : ℝ)⁻¹ ^ σ.length := by
                refine Finset.sum_le_sum fun σ hσ ↦ ?_
                obtain ⟨hne_w, hσ_mem⟩ := Finset.mem_erase.mp hσ
                rw [mem_stringsOfLength.mp hσ_mem]
                have hσ_in : σ ∈ allWords := hall_cov σ (mem_stringsOfLength.mp hσ_mem) hne_w
                have h1 := hcatch_end σ (hplay_end.symm ▸ hσ_in)
                linarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n),
                  one_mul ((2 : ℝ)⁻¹ ^ n)]
            _ ≤ strIntegral (stringsOfLength n) (fun σ ↦ vecL1Norm (fun j ↦ M_end j σ)) := by
                rw [strIntegral_def]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
                  mul_nonneg (vecL1Norm_nonneg _) (by positivity)
        have herase_eq : ∑ _σ ∈ (stringsOfLength n).erase lastWord, (2 : ℝ)⁻¹ ^ n =
            1 - (2 : ℝ)⁻¹ ^ n := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hlast_mem, card_stringsOfLength,
            nsmul_eq_mul]
          have hpos2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          rw [Nat.cast_sub hpos2, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_mul, one_mul,
            ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
        linarith
      have htop : vecL1Norm (fun j ↦ M_end j []) ≤ 1 := hroot_lt.le
      have hbnd : ∀ (j : Fin 2) (ρ : List Bool), ρ.length ≤ n → M_end j ρ ≤ 2 := fun j ρ hρ ↦ by
        have h1 := hbdd_end ρ hρ
        have hδ_le : δ ≤ 1 := min_le_left _ _
        have hle_norm : M_end j ρ ≤ vecL1Norm (fun i ↦ M_end i ρ) := by
          rw [vecL1Norm_eq_sum_of_nonneg fun i ↦ (hsm_end i).nonneg ρ]
          exact Finset.single_le_sum (fun i _ ↦ (hsm_end i).nonneg ρ) (Finset.mem_univ j)
        linarith
      have hsum_hi := sum_strIntegral_condVarVec_le (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)
        fin3BoolsLevel (fun _ hr _ hσ ↦ fin3BoolsLevel_length_le hr hσ)
        (fun r _ ↦ isPrefixFree_fin3BoolsLevel r) (fun r _ ↦ biUnion_fin3BoolsLevel_eq_univ r)
        (fun r _ _ hσ ↦ fin3BoolsLevel_refine r hσ) hsm_end hbot htop hbnd
      have hl_pow : (l : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ 1 := by
        have hle2 : l ≤ 2 ^ n := by
          have : l < 2 ^ l := Nat.lt_two_pow_self
          have : 2 ^ l ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        calc (l : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ ((2 ^ n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hle2) (by positivity)
          _ = 1 := by
              rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      have h40 : (8 * (2 : ℝ) + 4) * (1 + (l : ℝ) * (2 : ℝ)⁻¹ ^ n) ≤ 40 := by nlinarith
      linarith
  | cons σ rem ih =>
    intro h ⟨hsplit, hmem_h, hinv_h⟩
    have hσ_mem : σ ∈ allWords := by rw [← hsplit]; simp
    have hσ_len : σ.length = n := hall_len σ hσ_mem
    have hσ_not : σ ∉ playedStrings h := by
      have hnd := hall_nodup
      rw [← hsplit] at hnd
      exact (List.disjoint_of_nodup_append hnd · List.mem_cons_self)
    have hcost_step : wordListMeasure n (σ :: playedStrings h) < 1 :=
      wordListMeasure_lt_one_of_exists_not_mem
        (fun τ hτ ↦ hall_len τ (by
          rw [← hsplit]
          rcases List.mem_cons.mp hτ with rfl | hτ
          · simp
          · exact List.mem_append_left _ hτ))
        ⟨lastWord, hlast_len, fun hmem ↦ hlast_not <| by
          rw [← hsplit]
          rcases List.mem_cons.mp hmem with rfl | hmem
          · simp
          · exact List.mem_append_left _ hmem⟩
    refine CanWinFrom.step σ ⟨hσ_len, hσ_not⟩ hcost_step fun M ⟨h𝓜, hcatch, hbdd⟩ ↦ ?_
    let h' := h ++ [(σ, M)]
    have hne' : h' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    by_cases hatt : ∃ ρ : List Bool, ρ.length ≤ n ∧ ReceivesAttention h' a n ρ
    · obtain ⟨ρ, hρ, hatt_ρ⟩ := hatt
      refine canWinFrom_of_receivesAttention_restricted
        (fun _ ↦ isSupermartingaleClass_singleSidedApproxClass _)
        (fun _ ↦ isNondecreasingClass_singleSidedApproxClass _)
        ha hρ (fun τ hτ ↦ hall_len τ (by
          rw [← hsplit]
          simp only [playedStrings_append, playedStrings_cons, playedStrings_nil,
            List.mem_append, List.mem_singleton] at hτ
          rcases hτ with hτ | rfl
          · exact List.mem_append_left _ hτ
          · simp))
        (fun _ j ↦ by simpa [h', histCoord_def] using h𝓜 j)
        (fun hne τ hτ ↦ by
          have hτ' : τ ∈ σ :: playedStrings h := by
            simp only [playedStrings_append, playedStrings_cons, playedStrings_nil,
              List.mem_append, List.mem_singleton] at hτ
            exact hτ.elim (List.mem_cons_of_mem _) (fun e ↦ e ▸ List.mem_cons_self)
          simpa [h'] using hcatch τ hτ')
        hatt_ρ
    · refine ih h' ⟨?_, fun _ j ↦ by simpa [h', histCoord_def] using h𝓜 j, fun h_sub hne hsub ↦ ?_⟩
      · simp [h', playedStrings_append, List.append_assoc, hsplit]
      · by_cases hlen_le : h_sub.length ≤ h.length
        · have hsub_h : h_sub <+: h := by
            obtain ⟨t, ht⟩ := hsub
            have h1 := congr_arg (List.take h_sub.length) ht
            rw [List.take_left, List.take_append_of_le_length hlen_le] at h1
            rw [h1]
            exact List.take_prefix _ _
          exact hinv_h h_sub hne hsub_h
        · have hlen_eq : h_sub.length = h'.length := by
            have := hsub.length_le
            simp only [h', List.length_append, List.length_singleton] at this ⊢
            omega
          have heq : h_sub = h' := hsub.eq_of_length hlen_eq
          subst heq
          refine ⟨fun τ hτ ↦ ?_, hatt, fun u hu ↦ ?_⟩
          · have hτ' : τ ∈ σ :: playedStrings h := by
              simp only [h', playedStrings_append, playedStrings_cons, playedStrings_nil,
                List.mem_append, List.mem_singleton] at hτ
              exact hτ.elim (List.mem_cons_of_mem _) (fun e ↦ e ▸ List.mem_cons_self)
            simpa [h'] using hcatch τ hτ'
          · simpa [h'] using hbdd u hu

/-- **Lemma 2.9 (`singques0`)**: Alice wins `ClassDynamicWinsStrict singleSidedTuple a n` for
every `a > 0`. -/
theorem singleSided_dynamicWinsStrict {a : ℝ} (ha : 0 < a) :
    ∃ n : ℕ, ClassDynamicWinsStrict singleSidedTuple a n := by
  obtain ⟨nTilde, δ, hδ, hwin⟩ := singleSided_restrictedDynamicWins (a := 2 * a) (by positivity)
  have hstrict := classDynamicWinsStrict_of_restricted
    (fun _ ↦ isSupermartingaleClass_singleSidedApproxClass _)
    (fun _ ↦ isNondecreasingClass_singleSidedApproxClass _)
    (fun _ ↦ isScaleClosedClass_singleSidedApproxClass _)
    (fun _ ↦ isSubsequenceClosedClass_singleSidedApproxClass _)
    (by positivity) hδ hwin
  simpa [show (2 * a) / 2 = a by ring] using hstrict

/-- **Lemma 2.5 (`singlem42`)**: for every `a > 0`, there exists `ε > 0` such that for all
`0 < δ ≤ ε`, there exists `n : ℕ` for which Alice wins
`ClassCatchWins singleSidedTuple (1 - δ) 1 n (1 - a * δ)`. -/
theorem singleSided_catchWins_delta {a : ℝ} (ha : 0 < a) :
    ∃ ε > 0, ∀ δ > 0, δ ≤ ε → ∃ n : ℕ,
      ClassCatchWins singleSidedTuple (1 - δ) 1 n (1 - a * δ) := by
  obtain ⟨nHat, hstrict⟩ := singleSided_dynamicWinsStrict (a := 2 * a) (by positivity)
  have hdyn := classDynamicWins_of_strict hstrict
  refine ⟨(2 : ℝ)⁻¹ ^ nHat / (2 * a), by positivity, fun δ hδ₀ hδ₁ ↦ ?_⟩
  obtain ⟨n, hwin⟩ := classCatchWins_of_classDynamicWins
    (fun _ ↦ isSupermartingaleClass_singleSidedApproxClass _)
    (fun _ ↦ isNondecreasingClass_singleSidedApproxClass _)
    (fun _ ↦ isHomogeneousClass_singleSidedApproxClass _)
    (fun _ ↦ isSubsequenceClosedClass_singleSidedApproxClass _)
    (by positivity : 0 < 2 * a) hdyn (by positivity : 0 < δ / 2)
    (by rw [mul_comm 2 (2 * a), ← div_div]; linarith)
  rw [show 1 - 2 * (δ / 2) = 1 - δ by ring,
    show 1 - (2 * a) * (δ / 2) = 1 - a * δ by ring] at hwin
  exact ⟨n, hwin⟩

/-- **Lemma 2.2 (`singlem41`)**: Alice wins `ClassCatchWins singleSidedTuple c 1 n ε` for all
`c < 1` and `ε > 0`. -/
theorem singleSided_catchWins {c ε : ℝ} (hc : c < 1) (hε : 0 < ε) :
    ∃ n : ℕ, ClassCatchWins singleSidedTuple c 1 n ε :=
  classCatchWins_of_forall_restricted
    (fun _ ↦ isSupermartingaleClass_singleSidedApproxClass _)
    (fun _ ↦ isNondecreasingClass_singleSidedApproxClass _)
    (fun _ ↦ isHomogeneousClass_singleSidedApproxClass _)
    (fun _ ↦ isScaleClosedClass_singleSidedApproxClass _)
    (fun _ ↦ isSubsequenceClosedClass_singleSidedApproxClass _)
    (fun _ ha ↦ singleSided_restrictedDynamicWins ha) c ε hc hε

/-! ### 5. Tuple Collapse Bridge and Theorem 1.2 (`singth3`) -/

private def collapse2 (r : ℕ) (M : Fin (r + 1) → List Bool → ℝ) : Fin 2 → List Bool → ℝ :=
  fun j σ ↦ ∑ i : Fin (r + 1), if decide (i.1 % 2 = 1) = decide (j.1 = 1) then M i σ else 0

private lemma isSupermartingale_finset_sum {ι : Type*} (s : Finset ι) {f : ι → List Bool → ℝ}
    (hf : ∀ i ∈ s, IsSupermartingale (f i)) :
    IsSupermartingale (fun σ ↦ ∑ i ∈ s, f i σ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum : (fun σ ↦ ∑ x ∈ insert i s, f x σ) = fun σ ↦ f i σ + ∑ x ∈ s, f x σ := by
      ext σ; rw [Finset.sum_insert hi]
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma isISided_finset_sum {ι : Type*} (s : Finset ι) (b : Bool) {f : ι → List Bool → ℝ}
    (hf : ∀ i ∈ s, IsISided b (f i)) :
    IsISided b (fun σ ↦ ∑ i ∈ s, f i σ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum : (fun σ ↦ ∑ x ∈ insert i s, f x σ) = fun σ ↦ f i σ + ∑ x ∈ s, f x σ := by
      ext σ; rw [Finset.sum_insert hi]
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma vecL1Norm_collapse2 {r : ℕ} {M : Fin (r + 1) → List Bool → ℝ}
    (hsm : ∀ i, IsSupermartingale (M i)) (τ : List Bool) :
    vecL1Norm (fun j : Fin 2 ↦ collapse2 r M j τ) = vecL1Norm (fun i : Fin (r + 1) ↦ M i τ) := by
  have hnn_M : ∀ i, 0 ≤ M i τ := fun i ↦ (hsm i).nonneg τ
  have hnn_c : ∀ j : Fin 2, 0 ≤ collapse2 r M j τ := fun j ↦
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hnn_M i; exact le_rfl]
  rw [vecL1Norm_eq_sum_of_nonneg hnn_c, vecL1Norm_eq_sum_of_nonneg hnn_M, Fin.sum_univ_two]
  simp only [collapse2, Fin.val_zero, Fin.val_one, Nat.zero_ne_one, decide_false, decide_true,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i.1 % 2 = 1 <;> simp [h]

private lemma histCoord_getElem_lt {k : ℕ} {h : GameHistory k} {M : Fin k → List Bool → ℝ}
    {j : Fin k} {i : ℕ} (hi : i < h.length) :
    (histCoord h M j)[i]'(by rw [histCoord_length]; omega) = (h[i]'hi).2 j := by
  have hq : some ((histCoord h M j)[i]'(by rw [histCoord_length]; omega)) =
      some ((h[i]'hi).2 j) := by
    rw [← List.getElem?_eq_getElem (by rw [histCoord_length]; omega), histCoord_def,
      List.getElem?_append_left (by simpa using hi), List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some]
  exact Option.some.inj hq

private lemma histCoord_getElem_last {k : ℕ} {h : GameHistory k} {M : Fin k → List Bool → ℝ}
    {j : Fin k} {i : ℕ} (hi : i = h.length) :
    (histCoord h M j)[i]'(by rw [histCoord_length, hi]; omega) = M j := by
  subst hi
  have hq : some ((histCoord h M j)[h.length]'(by rw [histCoord_length]; omega)) =
      some (M j) := by
    rw [← List.getElem?_eq_getElem (by rw [histCoord_length]; omega), histCoord_def,
      List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
    simp
  exact Option.some.inj hq

private lemma classCatchWins_evenOdd_of_singleSidedTuple {r : ℕ} {c ε : ℝ} {n : ℕ}
    (hwin : ClassCatchWins singleSidedTuple c 1 n ε) :
    ClassCatchWins (fun j : Fin (r + 1) ↦ singleSidedApproxClass (decide (j.1 % 2 = 1)))
      c 1 n ε := by
  rw [classCatchWins_iff] at hwin ⊢
  let collapseH : GameHistory (r + 1) → GameHistory 2 :=
    fun h ↦ h.map fun p ↦ (p.1, collapse2 r p.2)
  suffices ∀ h₂ : GameHistory 2,
      CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
        (fun h σ M ↦ (∀ j, histCoord h M j ∈ singleSidedTuple j) ∧
          ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ'))
        (fun h ↦ ∃ hne : h ≠ [], c ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j []))
        (fun A ↦ wordListMeasure n A ≤ ε) h₂ →
      ∀ h_r : GameHistory (r + 1), h₂ = collapseH h_r →
        (∀ i : Fin (r + 1), h_r ≠ [] →
          h_r.map (fun p ↦ p.2 i) ∈ singleSidedApproxClass (decide (i.1 % 2 = 1))) →
        CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
          (fun h σ M ↦ (∀ j, histCoord h M j ∈ singleSidedApproxClass (decide (j.1 % 2 = 1))) ∧
            ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ'))
          (fun h ↦ ∃ hne : h ≠ [], c ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j []))
          (fun A ↦ wordListMeasure n A ≤ ε) h_r from
    this [] hwin [] rfl (fun _ h ↦ False.elim (h rfl))
  intro h₂ hw₂
  induction hw₂ with
  | @win h₂ hw hc =>
    intro h_r heq hmem_r; subst heq
    have hps : playedStrings (collapseH h_r) = playedStrings h_r := by
      simp [playedStrings_def, collapseH, Function.comp_def]
    rw [hps] at hc
    obtain ⟨hne₂, hnorm⟩ := hw
    have hne_r : h_r ≠ [] := fun h0 ↦ by simp [h0, collapseH] at hne₂
    have hlast : (collapseH h_r).getLast hne₂ =
        ((h_r.getLast hne_r).1, collapse2 r (h_r.getLast hne_r).2) := by
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
      simp [collapseH]
    have hsm_r : ∀ i : Fin (r + 1), IsSupermartingale ((h_r.getLast hne_r).2 i) := fun i ↦
      (isSupermartingaleClass_singleSidedApproxClass _).isSupermartingale (hmem_r i hne_r)
        (List.mem_map.mpr ⟨h_r.getLast hne_r, List.getLast_mem hne_r, rfl⟩)
    rw [hlast, vecL1Norm_collapse2 hsm_r] at hnorm
    exact CanWinFrom.win ⟨hne_r, hnorm⟩ hc
  | @step h₂ σ ha hc _ ih =>
    intro h_r heq hmem_r; subst heq
    have hps : playedStrings (collapseH h_r) = playedStrings h_r := by
      simp [playedStrings_def, collapseH, Function.comp_def]
    rw [hps] at ha hc
    refine CanWinFrom.step σ ha hc fun M ⟨h𝓜, hcatch⟩ ↦ ?_
    let M2 : Fin 2 → List Bool → ℝ := collapse2 r M
    have hsm_M : ∀ i : Fin (r + 1), IsSupermartingale (M i) := fun i ↦
      (isSupermartingaleClass_singleSidedApproxClass _).isSupermartingale (h𝓜 i) (by
        simp [histCoord_def])
    have hM2_mem : ∀ j : Fin 2, histCoord (collapseH h_r) M2 j ∈ singleSidedTuple j := by
      intro j
      rw [singleSidedTuple_apply, mem_singleSidedApproxClass_iff]
      refine ⟨histCoord_ne_nil _ _ _, fun f hf ↦ ?_, ?_⟩
      · have hterm (g : Fin (r + 1) → List Bool → ℝ)
            (hg : ∀ i, IsSupermartingale (g i) ∧ IsISided (decide (i.1 % 2 = 1)) (g i)) :
            IsSupermartingale (collapse2 r g j) ∧
              IsISided (decide (j.1 = 1)) (collapse2 r g j) := by
          refine ⟨isSupermartingale_finset_sum Finset.univ fun i _ ↦ ?_,
            isISided_finset_sum Finset.univ _ fun i _ ↦ ?_⟩
          · split_ifs
            · exact (hg i).1
            · exact (isMartingale_const le_rfl).isSupermartingale
          · split_ifs with hij
            · rw [← hij]; exact (hg i).2
            · exact isISided_const _ _
        simp only [histCoord_def, collapseH, List.map_map, List.mem_append, List.mem_map,
          Function.comp_def, List.mem_singleton] at hf
        rcases hf with ⟨p, hp, rfl⟩ | rfl
        · refine hterm p.2 fun i ↦ ?_
          have hL := (mem_singleSidedApproxClass_iff.mp (h𝓜 i)).2.1 (p.2 i)
          rw [histCoord_def] at hL
          exact hL (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)))
        · refine hterm M fun i ↦ ?_
          have hL := (mem_singleSidedApproxClass_iff.mp (h𝓜 i)).2.1 (M i)
          rw [histCoord_def] at hL
          exact hL (by simp)
      · rw [isNondecreasingList_iff]
        intro a b hab ha_lt hb_lt τ
        rw [histCoord_length] at ha_lt hb_lt
        simp only [collapseH, List.length_map] at ha_lt hb_lt
        have hget (k : ℕ) (hk : k < h_r.length + 1) :
            ((histCoord (collapseH h_r) M2 j)[k]'(by simp [collapseH]; omega)) τ =
              ∑ i : Fin (r + 1),
                if decide (i.1 % 2 = 1) = decide (j.1 = 1)
                then ((histCoord h_r M i)[k]'(by simp; omega)) τ else 0 := by
          by_cases hk' : k < h_r.length
          · rw [histCoord_getElem_lt (by simpa [collapseH] using hk')]
            simp only [collapseH, List.getElem_map, collapse2]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs
            · rw [histCoord_getElem_lt hk']
            · rfl
          · have hkeq : k = h_r.length := by omega
            rw [histCoord_getElem_last (by simp [collapseH, hkeq])]
            simp only [M2, collapse2]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs
            · rw [histCoord_getElem_last hkeq]
            · rfl
        rw [hget a ha_lt, hget b hb_lt]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs
        · have hnd := (mem_singleSidedApproxClass_iff.mp (h𝓜 i)).2.2
          rw [isNondecreasingList_iff] at hnd
          exact hnd a b hab (by rw [histCoord_length]; omega) (by rw [histCoord_length]; omega) τ
        · exact le_rfl
    have hM2_catch : ∀ τ ∈ σ :: playedStrings (collapseH h_r),
        ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M2 j τ') := fun τ hτ ↦ by
      rw [hps] at hτ
      obtain ⟨τ', hp, hn⟩ := hcatch τ hτ
      exact ⟨τ', hp, by simpa only [M2, vecL1Norm_collapse2 hsm_M τ'] using hn⟩
    refine ih M2 ⟨hM2_mem, hM2_catch⟩ (h_r ++ [(σ, M)]) (by simp [collapseH, M2]) fun i _ ↦ ?_
    simpa [histCoord_def] using h𝓜 i

/-- **Theorem 1.2 (`singth3`)**: there exists a non-Martin-Löf-random sequence `X : ℕ → Bool` on
which no single-sided left-c.e. supermartingale succeeds. -/
theorem exists_nonRandom_not_succeedsOn_singleSided :
    ∃ X : ℕ → Bool, ¬ IsMartinLofRandom X ∧
      ∀ M : List Bool → ℝ, IsSingleSidedCESupermartingale M → ¬ SucceedsOn M X := by
  let g : ℕ → ℕ → List Bool → ℚ := fun m s σ ↦
    sidedStageRat (decide (m % 2 = 1)) (m / 2) s σ
  have hg : Computable (fun p : (ℕ × ℕ) × List Bool ↦ g p.1.1 p.1.2 p.2) := by
    have hm : Computable (fun p : (ℕ × ℕ) × List Bool ↦ p.1.1) :=
      Computable.fst.comp Computable.fst
    have hb : Computable (fun p : (ℕ × ℕ) × List Bool ↦ decide (p.1.1 % 2 = 1)) :=
      (PrimrecRel.decide (Primrec.eq (α := ℕ))).to_comp.comp
        ((Primrec.nat_mod.to_comp.comp hm (Computable.const 2))) (Computable.const 1)
    have he : Computable (fun p : (ℕ × ℕ) × List Bool ↦ p.1.1 / 2) :=
      Primrec.nat_div.to_comp.comp hm (Computable.const 2)
    exact (computable_sidedStageRat.comp
      ((hb.pair he).pair ((Computable.snd.comp Computable.fst).pair Computable.snd))).of_eq
      fun _ ↦ rfl
  obtain ⟨_, R₀, hR₀, hR₀_spec⟩ :=
    isUniformPi01ApproxClass_iff.mp (isUniformPi01ApproxClass_singleSidedApproxClass false)
  obtain ⟨_, R₁, hR₁, hR₁_spec⟩ :=
    isUniformPi01ApproxClass_iff.mp (isUniformPi01ApproxClass_singleSidedApproxClass true)
  let R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop := fun p ↦
    (p.2.1 % 2 = 0 ∧ R₀ (p.2.2.1, p.2.2.2)) ∨ (p.2.1 % 2 = 1 ∧ R₁ (p.2.2.1, p.2.2.2))
  have hR : REPred R := by
    have hj : Computable (fun p : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) ↦ p.2.1) :=
      Computable.fst.comp Computable.snd
    have hmod : Computable (fun p : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) ↦ p.2.1 % 2) :=
      Primrec.nat_mod.to_comp.comp hj (Computable.const 2)
    have htB : Computable (fun p : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) ↦ (p.2.2.1, p.2.2.2)) :=
      (Computable.fst.comp (Computable.snd.comp Computable.snd)).pair
        (Computable.snd.comp (Computable.snd.comp Computable.snd))
    exact rePred_or
      (rePred_and (computablePred_eq hmod (Computable.const 0)).to_re (Partrec.comp hR₀ htB))
      (rePred_and (computablePred_eq hmod (Computable.const 1)).to_re (Partrec.comp hR₁ htB))
  have hR_spec : ∀ r (j : Fin (r + 1)) (t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
      (L ∉ singleSidedApproxClass (decide (j.1 % 2 = 1)) ↔
        ∃ B : RatBox (ℕ × List Bool), R (0, j.1, t, B) ∧ evalRatBox (approxAt L) B) := by
    intro r j t L hlen
    rcases Nat.mod_two_eq_zero_or_one j.1 with hj0 | hj1
    · have hb : decide (j.1 % 2 = 1) = false := by simp [hj0]
      rw [hb, hR₀_spec t L hlen]
      simp [R, hj0]
    · have hb : decide (j.1 % 2 = 1) = true := by simp [hj1]
      rw [hb, hR₁_spec t L hlen]
      simp [R, hj1]
  have hwin : ∀ r (c ε : ℚ), c < 1 → 0 < ε →
      ∃ n : ℕ, ClassCatchWins
        (fun j : Fin (r + 1) ↦ singleSidedApproxClass (decide (j.1 % 2 = 1)))
        (c : ℝ) 1 n (ε : ℝ) := by
    intro r c ε hc hε
    obtain ⟨n, hw⟩ := singleSided_catchWins
      (by exact_mod_cast hc : (c : ℝ) < 1) (by exact_mod_cast hε : (0 : ℝ) < (ε : ℝ))
    exact ⟨n, classCatchWins_evenOdd_of_singleSidedTuple hw⟩
  obtain ⟨X, hX_not, hfail⟩ := exists_nonRandom_not_succeedsOn_of_stageRat
    (lvlOf := fun _ ↦ 0) (Computable.const 0) hg
    (fun m σ ↦ monotone_sidedStageRat _ _ σ)
    (fun m s ↦ by
      rw [show g m s [] = sidedStageRat (decide (m % 2 = 1)) (m / 2) s [] from rfl,
        sidedStageRat_apply]
      exact sidedSuperEnvelope_trimmedSidedList_nil_le_one _ _ s)
    (𝓜 := fun _ j ↦ singleSidedApproxClass (decide (j % 2 = 1)))
    (fun _ _ ↦ isSupermartingaleClass_singleSidedApproxClass _)
    (fun _ _ ↦ isNondecreasingClass_singleSidedApproxClass _)
    (fun _ _ ↦ isHomogeneousClass_singleSidedApproxClass _)
    (fun _ _ ↦ isScaleClosedClass_singleSidedApproxClass _)
    (fun _ _ ↦ isSubsequenceClosedClass_singleSidedApproxClass _)
    (fun _ j s ↦ list_ofFn_sidedStageRat_mem_singleSidedApproxClass
      (decide (j.1 % 2 = 1)) (j.1 / 2) s)
    hR hR_spec hwin
  refine ⟨X, hX_not, fun M hM hsucc ↦ ?_⟩
  obtain ⟨hce, hs⟩ := isSingleSidedCESupermartingale_iff.mp hM
  obtain ⟨b, hb⟩ := isSingleSided_iff.mp hs
  obtain ⟨N, hN⟩ := exists_nat_gt (max (M []) 0)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hq_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN_pos
  let q : ℚ := (N : ℚ)⁻¹
  have hq_inv_pos : 0 < q := inv_pos.mpr hq_pos
  let d : List Bool → ℝ := fun σ ↦ (q : ℝ) * M σ
  have hd_ce : IsCESupermartingale d := hce.rat_mul_of_pos hq_inv_pos
  have hd_sided : IsISided b d := hb.const_mul (by positivity)
  have hd_nil : d [] ≤ 1 := by
    have hM_le : M [] ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
    dsimp only [d, q]
    rw [Rat.cast_inv, Rat.cast_natCast]
    calc (N : ℝ)⁻¹ * M [] ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hM_le (by positivity)
      _ = 1 := inv_mul_cancel₀ hN_pos.ne'
  obtain ⟨e, he⟩ := exists_enumCESided_eq_of_nil_le_one hd_ce hd_sided hd_nil
  let m : ℕ := 2 * e + if b then 1 else 0
  have hmod_m : decide (m % 2 = 1) = b := by cases b <;> simp [m]
  have hdiv_m : m / 2 = e := by cases b <;> simp [m]; omega
  have htend : ∀ σ : List Bool,
      Filter.Tendsto (fun s ↦ (g m s σ : ℝ)) Filter.atTop (nhds (d σ)) := fun σ ↦ by
    simpa only [g, hmod_m, hdiv_m, he σ] using tendsto_sidedStageRat b e σ
  exact hfail m d htend
    (hsucc.mono_const_mul (d₂ := d) (Rat.cast_pos.mpr hq_inv_pos) fun _ ↦ le_rfl)

end Papers.arxiv_2112_14416

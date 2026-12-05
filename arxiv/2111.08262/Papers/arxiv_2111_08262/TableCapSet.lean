module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08262.InducedMatchings
public import Papers.arxiv_2111_08262.TableCapSetMasks

/-!
# Table 1, Part I: Cap Set Hypergraph Powers (`n = 1, 2, 3`)

This module formalizes the cap-set column of Table 1 (`\label{tab:max_induced_matching}`,
L559-565) of Christandl, Fawzi, Ta, and Zuiddam (`arXiv:2111.08262v1`): exact independence
numbers and induced matching numbers for `capSetHypergraph.strongPow n` (`n = 1, 2, 3`),
establishing `\alpha = Q_{\mathrm{IM}} = 2, 4, 9`.

## Main declarations

* `Papers.«arxiv-2111.08262».indepNum_capSetHypergraph_strongPow_one`,
  `Papers.«arxiv-2111.08262».inducedMatchingNum_capSetHypergraph_strongPow_one`:
  Table 1 (`n = 1`).
* `Papers.«arxiv-2111.08262».indepNum_capSetHypergraph_strongPow_two`,
  `Papers.«arxiv-2111.08262».inducedMatchingNum_capSetHypergraph_strongPow_two`:
  Table 1 (`n = 2`).
* `Papers.«arxiv-2111.08262».indepNum_capSetHypergraph_strongPow_three`,
  `Papers.«arxiv-2111.08262».nine_le_inducedMatchingNum_capSetHypergraph_strongPow_three`,
  `Papers.«arxiv-2111.08262».inducedMatchingNum_capSetHypergraph_strongPow_three_le`,
  `Papers.«arxiv-2111.08262».inducedMatchingNum_capSetHypergraph_strongPow_three`:
  Table 1 (`n = 3`).

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Section 1.3 Table 1
  (`\label{tab:max_induced_matching}`, L559-565).

-/

public section

namespace Papers.arxiv_2111_08262

private lemma zmod3_three_nsmul {M : Type*} [AddCommMonoid M] [Module (ZMod 3) M] (x : M) :
    (3 : ℕ) • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 3) 3 x]; simp [show (3 : ZMod 3) = 0 by decide]

private lemma zmod3_add_self_self {M : Type*} [AddCommMonoid M] [Module (ZMod 3) M] (x : M) :
    x + x + x = 0 := by
  rw [← two_nsmul, ← succ_nsmul]; exact zmod3_three_nsmul x

lemma mem_capSetHypergraph_adjSupport_iff {e : Fin 3 → ZMod 3} :
    e ∈ capSetHypergraph.adjSupport ↔ e 0 + e 1 + e 2 = 0 := by
  rw [DirectedHypergraph.mem_adjSupport_iff, mem_capSetHypergraph_edges_iff]
  have hcheck : ∀ a b c : ZMod 3,
      (Function.Injective ![a, b, c] ∨ ∃ v : ZMod 3, ![a, b, c] = fun _ ↦ v) ↔
        a + b + c = 0 := by decide
  have he : e = ![e 0, e 1, e 2] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [he]
  exact hcheck (e 0) (e 1) (e 2)

lemma mem_capSetHypergraph_strongPow_adjSupport_iff {n : ℕ} {x : Fin 3 → Fin n → ZMod 3} :
    x ∈ (capSetHypergraph.strongPow n).adjSupport ↔ x 0 + x 1 + x 2 = 0 := by
  rw [DirectedHypergraph.mem_strongPow_adjSupport_iff (by decide)]
  simp only [mem_capSetHypergraph_adjSupport_iff, funext_iff, Pi.add_apply, Pi.zero_apply]

private lemma isIndepSet_capSetHypergraph_strongPow_iff_forall {n : ℕ}
    {S : Set (Fin n → ZMod 3)} :
    (capSetHypergraph.strongPow n).IsIndepSet S ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b + c = 0 → a = b := by
  rw [DirectedHypergraph.isIndepSet_iff]
  constructor
  · intro h a ha b hb c hc hsum; by_contra hab; obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    have hedge : ![a, b, c] ∈ (capSetHypergraph.strongPow n).edges := by
      refine (DirectedHypergraph.mem_strongPow_edges_iff).mpr ⟨fun j' ↦ ?_, j, ?_⟩
      · rw [mem_capSetHypergraph_adjSupport_iff]; simpa using congr_fun hsum j'
      · rw [mem_capSetHypergraph_edges_iff]
        have hfin : ∀ u v w : ZMod 3, u + v + w = 0 → u ≠ v → Function.Injective ![u, v, w] := by
          decide
        have hfun : (fun i : Fin 3 ↦ ![a, b, c] i j) = ![a j, b j, c j] := by
          ext i; fin_cases i <;> rfl
        rw [hfun]; exact hfin (a j) (b j) (c j) (congr_fun hsum j) hj
    obtain ⟨i, hi⟩ := h ![a, b, c] hedge; fin_cases i <;> exact hi (by assumption)
  · intro hcap e he; rw [DirectedHypergraph.mem_strongPow_edges_iff] at he
    rcases he with ⟨hall, j₀, hj₀⟩; by_contra hall_in; push Not at hall_in
    have hsum : e 0 + e 1 + e 2 = 0 := funext fun j ↦ by
      simpa using (mem_capSetHypergraph_adjSupport_iff).mp (hall j)
    rw [mem_capSetHypergraph_edges_iff] at hj₀
    exact (by decide : (0 : Fin 3) ≠ 1)
      (hj₀ (congr_fun (hcap (e 0) (hall_in 0) (e 1) (hall_in 1) (e 2) (hall_in 2) hsum) j₀))

lemma le_inducedMatchingNum_capSetHypergraph_strongPow_iff {n s : ℕ} :
    s ≤ inducedMatchingNum (capSetHypergraph.strongPow n).adjSupport ↔
      ∃ A B C : Fin s → (Fin n → ZMod 3),
        Function.Injective A ∧ Function.Injective B ∧ Function.Injective C ∧
        ∀ α β γ : Fin s, A α + B β + C γ = 0 ↔ α = β ∧ β = γ := by
  rw [le_inducedMatchingNum_iff_lists (by decide)]
  constructor
  · rintro ⟨I, hI, hΦ⟩; refine ⟨I 0, I 1, I 2, hI 0, hI 1, hI 2, fun α β γ ↦ ?_⟩
    have h := hΦ ![α, β, γ]
    have heq : (fun i : Fin 3 ↦ I i (![α, β, γ] i)) = ![I 0 α, I 1 β, I 2 γ] := by
      ext i : 1; fin_cases i <;> rfl
    rw [heq, mem_capSetHypergraph_strongPow_adjSupport_iff] at h
    simpa [and_assoc] using h.trans ⟨fun ⟨t, ht⟩ ↦ ⟨(ht 0).trans (ht 1).symm,
      (ht 1).trans (ht 2).symm⟩, fun ⟨h1, h2⟩ ↦ ⟨α, fun i ↦ by fin_cases i <;> simp [h1, h2]⟩⟩
  · rintro ⟨A, B, C, hA, hB, hC, hiff⟩
    refine ⟨![A, B, C], fun i ↦ by fin_cases i <;> assumption, fun f ↦ ?_⟩
    have heq : (fun i : Fin 3 ↦ ![A, B, C] i (f i)) = ![A (f 0), B (f 1), C (f 2)] := by
      ext i : 1; fin_cases i <;> rfl
    rw [heq, mem_capSetHypergraph_strongPow_adjSupport_iff]
    simpa using (hiff (f 0) (f 1) (f 2)).trans
      ⟨fun ⟨h1, h2⟩ ↦ ⟨f 0, fun i ↦ by fin_cases i <;> simp [h1, h2]⟩,
        fun ⟨t, ht⟩ ↦ ⟨(ht 0).trans (ht 1).symm, (ht 1).trans (ht 2).symm⟩⟩

/-- Table 1: `\alpha(H_{\capset}^{\boxtimes 1}) = 2` (L562). -/
theorem indepNum_capSetHypergraph_strongPow_one :
    (capSetHypergraph.strongPow 1).indepNum = 2 := by
  rw [DirectedHypergraph.indepNum_strongPow_one]; refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hS⟩ := capSetHypergraph.exists_isIndepSet_card_eq_indepNum (by decide)
    rw [DirectedHypergraph.isIndepSet_iff] at hS; by_contra hlt; push Not at hlt
    have hle3 : S.card ≤ 3 := S.card_le_univ.trans_eq (ZMod.card 3)
    have hsub : S = Finset.univ := Finset.eq_univ_of_card S (by rw [ZMod.card]; omega)
    obtain ⟨i, hi⟩ := hS ![0, 1, 2] (by rw [mem_capSetHypergraph_edges_iff]; decide)
    exact hi (hsub ▸ Finset.mem_univ _)
  · let S : Finset (ZMod 3) := {0, 1}
    have hS : capSetHypergraph.IsIndepSet (S : Set (ZMod 3)) := by
      rw [DirectedHypergraph.isIndepSet_iff]; intro e he
      rw [mem_capSetHypergraph_edges_iff] at he
      by_contra hall; push Not at hall
      have hcard : (Finset.univ.image e : Finset (ZMod 3)).card = 3 := by
        rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_card
        ((Finset.image_subset_iff (s := Finset.univ)).mpr fun i _ ↦ hall i)
      have hle : S.card ≤ 2 := Finset.card_le_two; omega
    simpa [S] using DirectedHypergraph.card_le_indepNum hS

/-- Table 1: `Q_{\mathrm{IM}}(H_{\capset}^{\boxtimes 1}) = 2` (L562). -/
theorem inducedMatchingNum_capSetHypergraph_strongPow_one :
    inducedMatchingNum (capSetHypergraph.strongPow 1).adjSupport = 2 := by
  refine le_antisymm ?_ ?_
  · by_contra hlt; push Not at hlt
    have h3 : 3 ≤ inducedMatchingNum (capSetHypergraph.strongPow 1).adjSupport := by omega
    rw [le_inducedMatchingNum_capSetHypergraph_strongPow_iff] at h3
    obtain ⟨A, B, C, _, _, hC, hiff⟩ := h3
    obtain ⟨γ, hγ⟩ :=
      ((Fintype.bijective_iff_injective_and_card C).mpr ⟨hC, by simp⟩).2 (-(A 0 + B 1))
    exact (by decide : (0 : Fin 3) ≠ 1) ((hiff 0 1 γ).mp (by rw [hγ, add_neg_cancel])).1
  · exact indepNum_capSetHypergraph_strongPow_one ▸ indepNum_le_inducedMatchingNum (by decide) _

private lemma capSet_fin2_card_le_four {S : Finset (Fin 2 → ZMod 3)}
    (hcap : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b + c = 0 → a = b) : S.card ≤ 4 := by
  let F (t : ZMod 3) : Finset (ZMod 3) := Finset.univ.filter fun y ↦ ![t, y] ∈ S
  have hS_sum : S.card = (F 0).card + (F 1).card + (F 2).card := by
    let g : ZMod 3 × ZMod 3 → Fin 2 → ZMod 3 := fun p ↦ ![p.1, p.2]
    have hbij : S.card = (Finset.univ.filter fun p : ZMod 3 × ZMod 3 ↦ g p ∈ S).card := by
      refine Finset.card_bij (fun x _ ↦ (x 0, x 1)) ?_ ?_ ?_
      · intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [g, show ![x 0, x 1] = x from by ext i; fin_cases i <;> rfl] using hx
      · intro a _ b _ h
        ext i; fin_cases i
        · exact congr_arg Prod.fst h
        · exact congr_arg Prod.snd h
      · intro p hp
        exact ⟨g p, (Finset.mem_filter.mp hp).2, Prod.ext rfl rfl⟩
    have hsum : (Finset.univ.filter fun p : ZMod 3 × ZMod 3 ↦ g p ∈ S).card =
        ∑ t : ZMod 3, (F t).card := by
      have hbi : (Finset.univ.biUnion fun t : ZMod 3 ↦ (F t).image (fun y ↦ (t, y))) =
          Finset.univ.filter fun p : ZMod 3 × ZMod 3 ↦ g p ∈ S := by
        ext ⟨t, y⟩; simp [F, g]
      rw [← hbi, Finset.card_biUnion (fun t₁ _ t₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
        by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
           obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; exact hne (congr_arg Prod.fst h2).symm)]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦
        congr_arg Prod.snd h
    rw [hbij, hsum, show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      add_assoc]
  have hle2 : ∀ t : ZMod 3, (F t).card ≤ 2 := fun t ↦ by
    by_contra hgt; push Not at hgt
    have hle3 : (F t).card ≤ 3 := (F t).card_le_univ.trans_eq (ZMod.card 3)
    have huniv : F t = Finset.univ := Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega)
    have hm : ∀ y : ZMod 3, ![t, y] ∈ S := fun y ↦ by
      have hy : y ∈ F t := huniv ▸ Finset.mem_univ y
      exact (Finset.mem_filter.mp hy).2
    have h012 : ∀ u : ZMod 3, ![u, (0 : ZMod 3)] + ![u, 1] + ![u, 2] = 0 := by decide
    exact (by decide : ∀ u : ZMod 3, ![u, (0 : ZMod 3)] ≠ ![u, 1]) t
      (hcap _ (hm 0) _ (hm 1) _ (hm 2) (h012 t))
  have hzero : ∀ t₁ t₂ : ZMod 3, t₁ ≠ t₂ →
      (F t₁).card = 2 → (F t₂).card = 2 → (F (-(t₁ + t₂))).card = 0 := by
    intro t₁ t₂ hne h1 h2; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw; let G := (F t₂).image fun v ↦ -(v + w)
    have hG : G.card = 2 := (Finset.card_image_of_injective _ fun a b h ↦
      add_right_cancel (neg_injective h)).trans h2
    have hndisj : ¬ Disjoint (F t₁) G := fun hd ↦ by
      have hle3 := (Finset.card_le_univ (F t₁ ∪ G)).trans_eq (ZMod.card 3)
      rw [Finset.card_union_of_disjoint hd, h1, hG] at hle3; omega
    obtain ⟨a, ha, haG⟩ := Finset.not_disjoint_iff.mp hndisj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp haG
    have hsum : ![t₁, -(b + w)] + ![t₂, b] + ![-(t₁ + t₂), w] = 0 := by
      ext i; fin_cases i <;> simp [add_assoc]
    have heq := hcap _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2
      _ (Finset.mem_filter.mp hw).2 hsum
    exact hne (congr_fun heq 0)
  have c0 := hle2 0; have c1 := hle2 1; have c2 := hle2 2
  have z01 := hzero 0 1 (by decide); have z02 := hzero 0 2 (by decide)
  have z12 := hzero 1 2 (by decide)
  rw [show -(0 + 1 : ZMod 3) = 2 by decide] at z01
  rw [show -(0 + 2 : ZMod 3) = 1 by decide] at z02
  rw [show -(1 + 2 : ZMod 3) = 0 by decide] at z12
  omega

/-- Table 1: `\alpha(H_{\capset}^{\boxtimes 2}) = 4` (L563). -/
theorem indepNum_capSetHypergraph_strongPow_two :
    (capSetHypergraph.strongPow 2).indepNum = 4 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hS⟩ :=
      (capSetHypergraph.strongPow 2).exists_isIndepSet_card_eq_indepNum (by decide)
    exact hScard ▸
      capSet_fin2_card_le_four ((isIndepSet_capSetHypergraph_strongPow_iff_forall).mp hS)
  · let S : Finset (Fin 2 → ZMod 3) := {![0, 0], ![0, 1], ![1, 0], ![1, 1]}
    have hS : (capSetHypergraph.strongPow 2).IsIndepSet (S : Set (Fin 2 → ZMod 3)) := by
      rw [isIndepSet_capSetHypergraph_strongPow_iff_forall]; decide
    exact (by decide : S.card = 4) ▸ DirectedHypergraph.card_le_indepNum hS

/-- Table 1: `Q_{\mathrm{IM}}(H_{\capset}^{\boxtimes 2}) = 4` (L563). -/
theorem inducedMatchingNum_capSetHypergraph_strongPow_two :
    inducedMatchingNum (capSetHypergraph.strongPow 2).adjSupport = 4 := by
  refine le_antisymm ?_ ?_
  · by_contra hlt; push Not at hlt
    have h5 : 5 ≤ inducedMatchingNum (capSetHypergraph.strongPow 2).adjSupport := by omega
    rw [le_inducedMatchingNum_capSetHypergraph_strongPow_iff] at h5
    obtain ⟨A, B, C, hA, hB, hC, hiff⟩ := h5
    let U : Finset (Fin 2 → ZMod 3) := Finset.univ \ (Finset.univ.image fun γ : Fin 5 ↦ -C γ)
    have hUcard : U.card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_image_of_injective _ (fun _ _ h ↦ hC (neg_injective h))]
      simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
    have himg : ∀ α : Fin 5, (Finset.univ.erase α).image (fun β ↦ A α + B β) = U := fun α ↦
      Finset.eq_of_subset_of_card_le (fun x hx ↦ by
        obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hx
        simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists]
        exact fun γ hγ ↦ (Finset.mem_erase.mp hβ).1
          ((hiff α β γ).mp (by rw [← hγ, neg_add_cancel])).1.symm)
        (by rw [Finset.card_image_of_injective _ (fun x y h ↦ hB (add_right_injective (A α) h)),
              Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ, Fintype.card_fin,
              hUcard])
    let c : Fin 2 → ZMod 3 := (∑ u ∈ U, u) - ∑ β : Fin 5, B β
    have hB_eq : ∀ α : Fin 5, B α = A α - c := fun α ↦ by
      have hsum : ∑ u ∈ U, u = ∑ β ∈ Finset.univ.erase α, (A α + B β) := by
        rw [← himg α, Finset.sum_image fun _ _ _ _ h ↦ hB (add_right_injective (A α) h)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.sum_erase_eq_sub (Finset.mem_univ α)] at hsum
      have h4A : (4 : ℕ) • A α = A α := by rw [succ_nsmul (A α) 3, zmod3_three_nsmul, zero_add]
      rw [h4A] at hsum; have hc_eq : A α - B α = c := by dsimp only [c]; rw [hsum]; abel
      rw [← hc_eq]; abel
    have hA_cap : ∀ α β γ : Fin 5, A α + A β + A γ = 0 → α = β := fun α β γ hsum ↦ by
      have h2 : ∀ x : Fin 2 → ZMod 3, -x = x + x := fun x ↦
        neg_eq_iff_add_eq_zero.mpr (by rw [← add_assoc]; exact zmod3_add_self_self x)
      have hAB : A α + B β = A γ + B γ := by
        calc A α + B β = (A α + A β) - c := by rw [hB_eq β]; abel
          _ = (A γ + A γ) - c := by rw [eq_neg_of_add_eq_zero_left hsum, h2]
          _ = A γ + B γ := by rw [hB_eq γ]; abel
      exact ((hiff α β γ).mp (by rw [hAB]; exact (hiff γ γ γ).mpr ⟨rfl, rfl⟩)).1
    have hS_card : (Finset.univ.image A).card = 5 := by
      rw [Finset.card_image_of_injective _ hA, Finset.card_univ, Fintype.card_fin]
    have hle4 := capSet_fin2_card_le_four (S := Finset.univ.image A)
      fun a ha b hb c hc hsum ↦ by
        obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hc; exact congr_arg A (hA_cap α β γ hsum)
    omega
  · exact indepNum_capSetHypergraph_strongPow_two ▸ indepNum_le_inducedMatchingNum (by decide) _

private lemma capSet_fin2_sumset_card_ge_eight {A B : Finset (Fin 2 → ZMod 3)}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x + y + z = 0 → x = y)
    (hAc : A.card = 4) (hBc : 3 ≤ B.card) :
    8 ≤ ((A ×ˢ B).image fun p ↦ p.1 + p.2).card := by
  by_contra hlt; push Not at hlt
  let S := (A ×ˢ B).image fun p ↦ p.1 + p.2
  have hScard : S.card < 8 := hlt
  have huniv9 : (Finset.univ : Finset (Fin 2 → ZMod 3)).card = 9 := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  have hcomp : 2 ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), huniv9]; omega
  obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
  let d := z₁ - z₂
  have hd : d ≠ 0 := sub_ne_zero.mpr hz12
  let ℓ : (Fin 2 → ZMod 3) → ZMod 3 := fun x ↦ d 1 * x 0 - d 0 * x 1
  have hℓ_sub : ∀ x y, ℓ (x - y) = ℓ x - ℓ y := fun x y ↦ by dsimp [ℓ]; ring
  have hℓ_z : ℓ z₂ = ℓ z₁ := by
    have h0 : ℓ d = 0 := by dsimp [ℓ, d, Pi.sub_apply]; ring
    have := (hℓ_sub z₁ z₂).symm.trans h0; exact (sub_eq_zero.mp this).symm
  have hF3 : ∀ s : ZMod 3, (Finset.univ.filter fun y ↦ ℓ y = s).card = 3 := fun s ↦ by
    have h : ∀ u : Fin 2 → ZMod 3, u ≠ 0 → ∀ t : ZMod 3,
        (Finset.univ.filter fun y : Fin 2 → ZMod 3 ↦ u 1 * y 0 - u 0 * y 1 = t).card = 3 := by
      decide
    exact h d hd s
  have hcol : ∀ {x y z : Fin 2 → ZMod 3},
      ℓ x = ℓ y → ℓ x = ℓ z → x ≠ y → x ≠ z → y ≠ z → x + y + z = 0 := by
    intro x y z hxy hxz hnexy hnexz hneyz
    have hker : ∀ u v : Fin 2 → ZMod 3, u ≠ 0 →
        u 1 * v 0 - u 0 * v 1 = 0 → v = 0 ∨ v = u ∨ v = -u := by decide
    have hy0 : ℓ (y - x) = 0 := by rw [hℓ_sub, hxy, sub_self]
    have hz0 : ℓ (z - x) = 0 := by rw [hℓ_sub, hxz, sub_self]
    have hy' : y - x = d ∨ y - x = -d := by
      rcases hker d (y - x) hd hy0 with h | h | h
      · exact absurd (sub_eq_zero.mp h).symm hnexy
      · exact Or.inl h
      · exact Or.inr h
    have hz' : z - x = d ∨ z - x = -d := by
      rcases hker d (z - x) hd hz0 with h | h | h
      · exact absurd (sub_eq_zero.mp h).symm hnexz
      · exact Or.inl h
      · exact Or.inr h
    have hsum_yz : (y - x) + (z - x) = 0 := by
      rcases hy' with hy' | hy' <;> rcases hz' with hz' | hz'
      · exact absurd (sub_left_injective (hy'.trans hz'.symm)) hneyz
      · rw [hy', hz', add_neg_cancel]
      · rw [hy', hz', neg_add_cancel]
      · exact absurd (sub_left_injective (hy'.trans hz'.symm)) hneyz
    calc x + y + z = (x + x + x) + ((y - x) + (z - x)) := by abel
      _ = 0 := by rw [zmod3_add_self_self, hsum_yz, add_zero]
  have hcap_fib : ∀ {C : Finset (Fin 2 → ZMod 3)},
      (∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a + b + c = 0 → a = b) →
      ∀ s : ZMod 3, (C.filter fun y ↦ ℓ y = s).card ≤ 2 := by
    intro C hC s
    by_contra hgt; push Not at hgt
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (C.filter fun y ↦ ℓ y = s).card)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hx]; omega : 0 < ((C.filter fun y ↦ ℓ y = s).erase x).card)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega :
      0 < (((C.filter fun y ↦ ℓ y = s).erase x).erase y).card)
    have hxy := (Finset.mem_erase.mp hy).1.symm
    have hxz := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1.symm
    have hyz := (Finset.mem_erase.mp hz).1.symm
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp (Finset.mem_erase.mp hy).2
    have hz' := Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    exact hxy (hC x hx'.1 y hy'.1 z hz'.1
      (hcol (hx'.2.trans hy'.2.symm) (hx'.2.trans hz'.2.symm) hxy hxz hyz))
  have hfib_le : ∀ t : ZMod 3,
      (A.filter fun a ↦ ℓ a = t).card + (B.filter fun b ↦ ℓ b = ℓ z₁ - t).card ≤ 2 := fun t ↦ by
    let At := A.filter fun a ↦ ℓ a = t
    let Bt := B.filter fun b ↦ ℓ b = ℓ z₁ - t
    let F := Finset.univ.filter fun y ↦ ℓ y = ℓ z₁ - t
    change At.card + Bt.card ≤ 2
    by_cases hne : At.Nonempty
    · have hBtF : Bt ⊆ F := fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hb).2⟩
      have himg_sub : ∀ z : Fin 2 → ZMod 3,
          z ∈ Finset.univ \ S → ℓ z = ℓ z₁ → At.image (z - ·) ⊆ F \ Bt := fun z hz hℓz y hy ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun hb ↦ ?_⟩
        · rw [hℓ_sub, hℓz, (Finset.mem_filter.mp ha).2]
        · exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_image.mpr ⟨(a, z - a),
            Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1⟩,
            by dsimp only; abel⟩)
      have hnsub : ¬ At.image (z₂ - ·) ⊆ At.image (z₁ - ·) := fun hsub ↦ by
        have hstep : ∀ a ∈ At, a + d ∈ At := fun a ha ↦ by
          obtain ⟨a', ha', haeq⟩ := Finset.mem_image.mp (hsub (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
          have had : a + d = a' := by
            dsimp only [d]
            calc a + (z₁ - z₂) = a + z₁ - (z₂ - a) - a := by abel
              _ = a + z₁ - (z₁ - a') - a := by rw [haeq]
              _ = a' := by abel
          rwa [had]
        obtain ⟨a₀, ha₀⟩ := hne
        have ha₁ := hstep a₀ ha₀; have ha₂ := hstep (a₀ + d) ha₁
        have hsum : a₀ + (a₀ + d) + (a₀ + d + d) = 0 := by
          calc a₀ + (a₀ + d) + (a₀ + d + d) = (a₀ + a₀ + a₀) + (d + d + d) := by abel
            _ = 0 := by rw [zmod3_add_self_self, zmod3_add_self_self, add_zero]
        have heq := hA a₀ (Finset.mem_filter.mp ha₀).1 (a₀ + d) (Finset.mem_filter.mp ha₁).1
          (a₀ + d + d) (Finset.mem_filter.mp ha₂).1 hsum
        exact hd (add_left_cancel ((add_zero a₀).trans heq)).symm
      obtain ⟨y, hy2, hy1⟩ := Finset.not_subset.mp hnsub
      have hcard_ins : At.card + 1 ≤ (F \ Bt).card := by
        rw [← Finset.card_image_of_injective At
              (sub_right_injective : Function.Injective (z₁ - ·)),
          ← Finset.card_insert_of_notMem hy1]
        exact Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨himg_sub z₂ hz₂ hℓ_z hy2, himg_sub z₁ hz₁ rfl⟩)
      rw [Finset.card_sdiff_of_subset hBtF, hF3 _] at hcard_ins
      have hB2 : Bt.card ≤ 2 := hcap_fib hB (ℓ z₁ - t)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, zero_add]
      exact hcap_fib hB _
  have hAsum : ∑ t : ZMod 3, (A.filter fun a ↦ ℓ a = t).card = A.card :=
    (Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _).symm
  have hBsum : ∑ t : ZMod 3, (B.filter fun b ↦ ℓ b = ℓ z₁ - t).card = B.card := by
    have hsum_eq : ∑ t : ZMod 3, (B.filter fun b ↦ ℓ b = ℓ z₁ - t).card =
        ∑ s : ZMod 3, (B.filter fun b ↦ ℓ b = s).card :=
      Finset.sum_equiv (Equiv.subLeft (ℓ z₁)) (by simp) fun _ _ ↦ rfl
    rw [hsum_eq]
    exact (Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _).symm
  have h6 : A.card + B.card ≤ 6 := by
    rw [← hAsum, ← hBsum, ← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum fun t _ ↦ hfib_le t).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ZMod.card])
  omega

/-- Table 1: `\alpha(H_{\capset}^{\boxtimes 3}) = 9` (L564). -/
theorem indepNum_capSetHypergraph_strongPow_three :
    (capSetHypergraph.strongPow 3).indepNum = 9 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hS⟩ :=
      (capSetHypergraph.strongPow 3).exists_isIndepSet_card_eq_indepNum (by decide)
    rw [← hScard]; have hcap := (isIndepSet_capSetHypergraph_strongPow_iff_forall).mp hS
    let slice (t : ZMod 3) : Finset (Fin 2 → ZMod 3) :=
      Finset.univ.filter fun y ↦ Fin.cons (α := fun _ ↦ ZMod 3) t y ∈ S
    have hslice_cap : ∀ t : ZMod 3, ∀ a ∈ slice t, ∀ b ∈ slice t, ∀ c ∈ slice t,
        a + b + c = 0 → a = b := fun t a ha b hb c hc hsum ↦ by
      have hcons : Fin.cons (α := fun _ ↦ ZMod 3) t a + Fin.cons (α := fun _ ↦ ZMod 3) t b +
          Fin.cons (α := fun _ ↦ ZMod 3) t c = 0 := by
        ext i; refine Fin.cases (zmod3_add_self_self t) (fun j ↦ ?_) i
        simpa using congr_fun hsum j
      have heq := hcap _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 _
        (Finset.mem_filter.mp hc).2 hcons
      exact funext fun j ↦ by simpa using congr_fun heq j.succ
    have hslice_le4 : ∀ t : ZMod 3, (slice t).card ≤ 4 := fun t ↦
      capSet_fin2_card_le_four (hslice_cap t)
    have hpart : S.card = ∑ t : ZMod 3, (slice t).card := by
      have hbi : (Finset.univ.biUnion fun t : ZMod 3 ↦
          (slice t).image (Fin.cons (α := fun _ ↦ ZMod 3) t)) = S := by
        ext x; constructor
        · intro hx; obtain ⟨t, -, hm⟩ := Finset.mem_biUnion.mp hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hm; exact (Finset.mem_filter.mp hy).2
        · intro hx; exact Finset.mem_biUnion.mpr ⟨x 0, Finset.mem_univ _, Finset.mem_image.mpr
            ⟨Fin.tail x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩, by simp⟩⟩
      rw [← hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun t _ ↦ Finset.card_image_of_injective _ fun a b h ↦
          funext fun j ↦ by simpa using congr_fun h j.succ
      · intro t₁ _ t₂ _ hne; refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
        obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨y₂, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (by simpa using (congr_fun heq 0).symm)
    have hdisj_sum : ∀ t₁ t₂ : ZMod 3, t₁ ≠ t₂ →
        (slice t₁).card = 4 → 3 ≤ (slice t₂).card → (slice (-(t₁ + t₂))).card ≤ 1 := by
      intro t₁ t₂ hne h4 h3
      let P : Finset (Fin 2 → ZMod 3) := ((slice t₁) ×ˢ (slice t₂)).image fun p ↦ -(p.1 + p.2)
      have hPcard : 8 ≤ P.card := by
        have hneg : P = (((slice t₁) ×ˢ (slice t₂)).image (fun p ↦ p.1 + p.2)).image (-·) := by
          ext x; simp [P, Finset.mem_image]
        rw [hneg, Finset.card_image_of_injective _ neg_injective]
        exact capSet_fin2_sumset_card_ge_eight (hslice_cap t₁) (hslice_cap t₂) h4 h3
      have hdisj : Disjoint P (slice (-(t₁ + t₂))) := Finset.disjoint_left.mpr fun x hxP hxs ↦ by
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hxP
        have hsum : Fin.cons (α := fun _ ↦ ZMod 3) t₁ a + Fin.cons (α := fun _ ↦ ZMod 3) t₂ b +
            Fin.cons (α := fun _ ↦ ZMod 3) (-(t₁ + t₂)) (-(a + b)) = 0 := by
          ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [add_assoc]
        exact hne (by simpa using congr_fun (hcap _
          (Finset.mem_filter.mp (Finset.mem_product.mp hab).1).2 _
          (Finset.mem_filter.mp (Finset.mem_product.mp hab).2).2 _
          (Finset.mem_filter.mp hxs).2 hsum) 0)
      have hle9 : P.card + (slice (-(t₁ + t₂))).card ≤ 9 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ _).trans_eq (by simp [ZMod.card])
      omega
    by_contra hgt; push Not at hgt
    have hex4 : ∃ t₁ : ZMod 3, (slice t₁).card = 4 := by
      by_contra hno; push Not at hno
      have hle9 : ∑ t : ZMod 3, (slice t).card ≤ 9 :=
        (Finset.sum_le_sum fun t _ ↦ show (slice t).card ≤ 3 by
          have := hslice_le4 t; have := hno t; omega).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ZMod.card])
      rw [← hpart] at hle9; omega
    obtain ⟨t₁, ht₁⟩ := hex4
    have hdecomp : ∀ t : ZMod 3, (Finset.univ : Finset (ZMod 3)) = {t, t + 1, t + 2} ∧
        t ≠ t + 1 ∧ t ≠ t + 2 ∧ t + 1 ≠ t + 2 ∧
        -(t + (t + 1)) = t + 2 ∧ -(t + (t + 2)) = t + 1 := by decide
    obtain ⟨huniv_t, h01, h02, h12, hn1, hn2⟩ := hdecomp t₁
    have hsum_t : S.card = (slice t₁).card + (slice (t₁ + 1)).card + (slice (t₁ + 2)).card := by
      rw [hpart, huniv_t, Finset.sum_insert (by simp [h01, h02]),
        Finset.sum_insert (Finset.notMem_singleton.mpr h12), Finset.sum_singleton, add_assoc]
    have hc1 := hslice_le4 (t₁ + 1); have hc2 := hslice_le4 (t₁ + 2)
    by_cases h3a : 3 ≤ (slice (t₁ + 1)).card
    · have hle1 := hdisj_sum t₁ (t₁ + 1) h01 ht₁ h3a; rw [hn1] at hle1; omega
    · have hle1 := hdisj_sum t₁ (t₁ + 2) h02 ht₁ (by omega); rw [hn2] at hle1; omega
  · let mk9 : ZMod 3 × ZMod 3 → (Fin 3 → ZMod 3) := fun p ↦ ![p.1, p.2, p.1 ^ 2 + p.2 ^ 2]
    let S₉ : Finset (Fin 3 → ZMod 3) := Finset.univ.image mk9
    have hS9_card : S₉.card = 9 := by
      rw [Finset.card_image_of_injective _ (fun p q h ↦ Prod.ext (congr_fun h 0) (congr_fun h 1)),
        Finset.card_univ, Fintype.card_prod, ZMod.card]
    have hS9_cap : (capSetHypergraph.strongPow 3).IsIndepSet (S₉ : Set (Fin 3 → ZMod 3)) := by
      rw [isIndepSet_capSetHypergraph_strongPow_iff_forall]; intro a ha b hb c hc hsum
      obtain ⟨⟨a0, a1⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨⟨b0, b1⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      obtain ⟨⟨c0, c1⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
      have hcheck : ∀ a0 b0 c0 a1 b1 c1 : ZMod 3, a0 + b0 + c0 = 0 → a1 + b1 + c1 = 0 →
          (a0 ^ 2 + a1 ^ 2) + (b0 ^ 2 + b1 ^ 2) + (c0 ^ 2 + c1 ^ 2) = 0 →
          a0 = b0 ∧ a1 = b1 := by decide
      obtain ⟨e0, e1⟩ := hcheck a0 b0 c0 a1 b1 c1
        (congr_fun hsum 0) (congr_fun hsum 1) (congr_fun hsum 2)
      simp only [mk9, e0, e1]
    exact hS9_card ▸ DirectedHypergraph.card_le_indepNum hS9_cap

/-- Table 1: `9 ≤ Q_{\mathrm{IM}}(H_{\capset}^{\boxtimes 3})` (L564). -/
theorem nine_le_inducedMatchingNum_capSetHypergraph_strongPow_three :
    9 ≤ inducedMatchingNum (capSetHypergraph.strongPow 3).adjSupport :=
  indepNum_capSetHypergraph_strongPow_three ▸ indepNum_le_inducedMatchingNum (by decide) _

private def CapPairBounds (a b m d : ℕ) : Prop :=
  (a = 8 → b = 2 → d = 0) ∧
  (a = 7 → 6 * m + (m + d) ≤ 2 * b + 10) ∧
  (a = 6 → b + 3 * (m + d) ≤ 13) ∧
  (a = 5 →
    (b = 5 → m ≤ 2 ∧ d = 0) ∧
    (b = 4 → m ≤ 2 ∧ d ≤ 1 ∧ m + d ≤ 2) ∧
    (b = 3 → d ≤ 3 ∧ (1 ≤ m → d ≤ 1)) ∧
    (b = 2 → d ≤ 3))

private lemma no_row0_arith {a b0 b1 b2 m0 m1 m2 s0 s1 s2 : ℕ}
    (ha5 : 5 ≤ a) (ha9 : a ≤ 9) (hb_sum : b0 + b1 + b2 = 10)
    (hm_sum : m0 + m1 + m2 = a) (hs_sum : s0 + s1 + s2 = 10)
    (hm_b : m0 ≤ b0 ∧ m1 ≤ b1 ∧ m2 ≤ b2)
    (hm_s : m0 ≤ s0 ∧ m1 ≤ s1 ∧ m2 ≤ s2)
    (hs_9 : s0 ≤ 9 ∧ s1 ≤ 9 ∧ s2 ≤ 9)
    (h0 : (b0 = 0 → m0 = 0) ∧ (b1 = 0 → m1 = 0) ∧ (b2 = 0 → m2 = 0))
    (h1 : (b0 = 1 → s0 - m0 ≤ 9 - a) ∧ (b1 = 1 → s1 - m1 ≤ 9 - a) ∧
      (b2 = 1 → s2 - m2 ≤ 9 - a))
    (h11 : (a + b0 ≥ 11 → m0 = 0 ∧ s0 = 0) ∧ (a + b1 ≥ 11 → m1 = 0 ∧ s1 = 0) ∧
      (a + b2 ≥ 11 → m2 = 0 ∧ s2 = 0))
    (hok : (2 ≤ b0 → a + b0 ≤ 10 → CapPairBounds a b0 m0 (s0 - m0)) ∧
      (2 ≤ b1 → a + b1 ≤ 10 → CapPairBounds a b1 m1 (s1 - m1)) ∧
      (2 ≤ b2 → a + b2 ≤ 10 → CapPairBounds a b2 m2 (s2 - m2))) :
    False := by
  have hslice_a9 : a = 9 → ∀ b m s : ℕ, m ≤ b → (b = 0 → m = 0) →
      (9 + b ≥ 11 → m = 0 ∧ s = 0) → 6 * m ≤ 5 * b + 1 := by
    rintro rfl b m s hmb _ hge
    by_cases hb2 : b ≥ 2
    · have := hge (by omega); omega
    · omega
  by_cases ha_eq9 : a = 9
  · subst ha_eq9
    have k0 := hslice_a9 rfl b0 m0 s0 hm_b.1 h0.1 h11.1
    have k1 := hslice_a9 rfl b1 m1 s1 hm_b.2.1 h0.2.1 h11.2.1
    have k2 := hslice_a9 rfl b2 m2 s2 hm_b.2.2 h0.2.2 h11.2.2
    omega
  have hslice_a8 : a = 8 → ∀ b m s : ℕ, m ≤ b → m ≤ s → s ≤ 9 → (b = 0 → m = 0) →
      (b = 1 → s - m ≤ 1) → (8 + b ≥ 11 → m = 0 ∧ s = 0) →
      (2 ≤ b → 8 + b ≤ 10 → CapPairBounds 8 b m (s - m)) →
      6 * m + s ≤ 3 * b + 9 := by
    rintro rfl b m s hmb hms hs9 hb0 hb1 hge hcap
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | rfl | hb3
    · have := hb0 rfl; omega
    · have := hb1 rfl; omega
    · have hc := (hcap le_rfl (by omega)).1 rfl rfl; omega
    · obtain ⟨rfl, rfl⟩ := hge (by omega); omega
  by_cases ha_eq8 : a = 8
  · subst ha_eq8
    have k0 := hslice_a8 rfl b0 m0 s0 hm_b.1 hm_s.1 hs_9.1 h0.1 h1.1 h11.1 hok.1
    have k1 := hslice_a8 rfl b1 m1 s1 hm_b.2.1 hm_s.2.1 hs_9.2.1 h0.2.1 h1.2.1 h11.2.1 hok.2.1
    have k2 := hslice_a8 rfl b2 m2 s2 hm_b.2.2 hm_s.2.2 hs_9.2.2 h0.2.2 h1.2.2 h11.2.2 hok.2.2
    omega
  have hslice_a7 : a = 7 → ∀ b m s : ℕ, m ≤ b → m ≤ s → s ≤ 9 → (b = 0 → m = 0) →
      (b = 1 → s - m ≤ 2) → (7 + b ≥ 11 → m = 0 ∧ s = 0) →
      (2 ≤ b → 7 + b ≤ 10 → CapPairBounds 7 b m (s - m)) →
      6 * m + s ≤ 2 * b + 10 := by
    rintro rfl b m s hmb hms hs9 hb0 hb1 hge hcap
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ 4 ≤ b) with
      rfl | rfl | rfl | rfl | hb4
    · have := hb0 rfl; omega
    · have := hb1 rfl; omega
    · have hc := (hcap le_rfl (by omega)).2.1 rfl; omega
    · have hc := (hcap (by omega) (by omega)).2.1 rfl; omega
    · obtain ⟨rfl, rfl⟩ := hge (by omega); omega
  by_cases ha_eq7 : a = 7
  · subst ha_eq7
    have k0 := hslice_a7 rfl b0 m0 s0 hm_b.1 hm_s.1 hs_9.1 h0.1 h1.1 h11.1 hok.1
    have k1 := hslice_a7 rfl b1 m1 s1 hm_b.2.1 hm_s.2.1 hs_9.2.1 h0.2.1 h1.2.1 h11.2.1 hok.2.1
    have k2 := hslice_a7 rfl b2 m2 s2 hm_b.2.2 hm_s.2.2 hs_9.2.2 h0.2.2 h1.2.2 h11.2.2 hok.2.2
    omega
  have hslice_a6 : a = 6 → ∀ b m s : ℕ, 1 ≤ b → b ≤ 8 → m ≤ b → m ≤ s →
      (b = 1 → s - m ≤ 3) → (6 + b ≥ 11 → m = 0 ∧ s = 0) →
      (2 ≤ b → 6 + b ≤ 10 → CapPairBounds 6 b m (s - m)) →
      b + 3 * s ≤ 13 := by
    rintro rfl b m s hb1_ge hb8 hmb hms hb1 hge hcap
    rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ 5 ≤ b) with
      rfl | rfl | rfl | rfl | hb5
    · have := hb1 rfl; omega
    · have hc := (hcap le_rfl (by omega)).2.2.1 rfl; omega
    · have hc := (hcap (by omega) (by omega)).2.2.1 rfl; omega
    · have hc := (hcap (by omega) (by omega)).2.2.1 rfl; omega
    · obtain ⟨rfl, rfl⟩ := hge (by omega); omega
  by_cases ha_eq6 : a = 6
  · subst ha_eq6
    have hm_le4 : ∀ b m s : ℕ, m ≤ b → (6 + b ≥ 11 → m = 0 ∧ s = 0) → m ≤ 4 := by
      intro b m s hmb hge; by_cases hb : b ≥ 5
      · have := hge (by omega); omega
      · omega
    have m0_4 := hm_le4 b0 m0 s0 hm_b.1 h11.1
    have m1_4 := hm_le4 b1 m1 s1 hm_b.2.1 h11.2.1
    have m2_4 := hm_le4 b2 m2 s2 hm_b.2.2 h11.2.2
    have hb_ge1 : 1 ≤ b0 ∧ 1 ≤ b1 ∧ 1 ≤ b2 := by
      refine ⟨?_, ?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
      · have hz : b0 = 0 := by omega
        have := h0.1 hz
        by_cases hb1 : b1 ≥ 5
        · have := (h11.2.1 (by omega)).1; omega
        · by_cases hb2 : b2 ≥ 5
          · have := (h11.2.2 (by omega)).1; omega
          · omega
      · have hz : b1 = 0 := by omega
        have := h0.2.1 hz
        by_cases hb0 : b0 ≥ 5
        · have := (h11.1 (by omega)).1; omega
        · by_cases hb2 : b2 ≥ 5
          · have := (h11.2.2 (by omega)).1; omega
          · omega
      · have hz : b2 = 0 := by omega
        have := h0.2.2 hz
        by_cases hb0 : b0 ≥ 5
        · have := (h11.1 (by omega)).1; omega
        · by_cases hb1 : b1 ≥ 5
          · have := (h11.2.1 (by omega)).1; omega
          · omega
    have k0 := hslice_a6 rfl b0 m0 s0 hb_ge1.1 (by omega) hm_b.1 hm_s.1 h1.1 h11.1 hok.1
    have k1 := hslice_a6 rfl b1 m1 s1 hb_ge1.2.1 (by omega) hm_b.2.1 hm_s.2.1 h1.2.1 h11.2.1 hok.2.1
    have k2 := hslice_a6 rfl b2 m2 s2 hb_ge1.2.2 (by omega) hm_b.2.2 hm_s.2.2 h1.2.2 h11.2.2 hok.2.2
    omega
  have ha5_eq : a = 5 := by omega
  subst ha5_eq
  have h5_bounds : ∀ b m s : ℕ, m ≤ b → m ≤ s → (b = 0 → m = 0) →
      (b = 1 → s - m ≤ 4) → (5 + b ≥ 11 → m = 0 ∧ s = 0) →
      (2 ≤ b → 5 + b ≤ 10 → CapPairBounds 5 b m (s - m)) →
      (b = 5 → m ≤ 2 ∧ s = m) ∧
      (b = 4 → m ≤ 2 ∧ s - m ≤ 1 ∧ s ≤ 2) ∧
      (b = 3 → s - m ≤ 3 ∧ (1 ≤ m → s - m ≤ 1)) ∧
      (b = 2 → s - m ≤ 3) ∧
      (b = 1 → s ≤ 5) ∧
      (6 ≤ b → m = 0 ∧ s = 0) := by
    intro b m s hmb hms hb0 hb1 hge hcap
    refine ⟨?_, ?_, ?_, ?_, ?_, fun hb6 ↦ hge (by omega)⟩
    · rintro rfl
      have hc := ((hcap (by omega) (by omega)).2.2.2 rfl).1 rfl; omega
    · rintro rfl
      have hc := ((hcap (by omega) (by omega)).2.2.2 rfl).2.1 rfl; omega
    · rintro rfl
      exact ((hcap (by omega) (by omega)).2.2.2 rfl).2.2.1 rfl
    · rintro rfl
      exact ((hcap (by omega) (by omega)).2.2.2 rfl).2.2.2 rfl
    · rintro rfl; have := hb1 rfl; omega
  have h_wlog : ∀ (x0 y0 z0 x1 y1 z1 x2 y2 z2 : ℕ),
      x0 + x1 + x2 = 10 → x1 ≤ x0 → x2 ≤ x0 →
      y0 + y1 + y2 = 5 → z0 + z1 + z2 = 10 →
      y0 ≤ x0 → y1 ≤ x1 → y2 ≤ x2 →
      y0 ≤ z0 → y1 ≤ z1 → y2 ≤ z2 →
      (x0 = 0 → y0 = 0) → (x1 = 0 → y1 = 0) → (x2 = 0 → y2 = 0) →
      (x0 = 5 → y0 ≤ 2 ∧ z0 = y0) →
      (x0 = 4 → y0 ≤ 2 ∧ z0 - y0 ≤ 1 ∧ z0 ≤ 2) →
      (6 ≤ x0 → y0 = 0 ∧ z0 = 0) →
      (x1 = 5 → y1 ≤ 2 ∧ z1 = y1) →
      (x1 = 4 → y1 ≤ 2 ∧ z1 - y1 ≤ 1 ∧ z1 ≤ 2) →
      (x1 = 3 → z1 - y1 ≤ 3 ∧ (1 ≤ y1 → z1 - y1 ≤ 1)) →
      (x1 = 2 → z1 - y1 ≤ 3) → (x1 = 1 → z1 ≤ 5) →
      (x2 = 5 → y2 ≤ 2 ∧ z2 = y2) →
      (x2 = 4 → y2 ≤ 2 ∧ z2 - y2 ≤ 1 ∧ z2 ≤ 2) →
      (x2 = 3 → z2 - y2 ≤ 3 ∧ (1 ≤ y2 → z2 - y2 ≤ 1)) →
      (x2 = 2 → z2 - y2 ≤ 3) → (x2 = 1 → z2 ≤ 5) → False := by
    intro x0 y0 z0 x1 y1 z1 x2 y2 z2 hxsum hx01 hx02 hysum hzsum
      hyx0 hyx1 hyx2 hyz0 hyz1 hyz2 hz0 hz1 hz2
      c05 c04 c06 c15 c14 c13 c12 c11 c25 c24 c23 c22 c21
    have hx0_ge4 : 4 ≤ x0 := by omega
    by_cases hx6 : 6 ≤ x0
    · have := c06 hx6; omega
    · by_cases hx5 : x0 = 5
      · have := c05 hx5
        rcases (by omega : x1 = 0 ∨ x1 = 1 ∨ x1 = 2 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · have := hz1 rfl; have := c25 (by omega); omega
        · have := c11 rfl; have := c24 (by omega); omega
        · have := c12 rfl; have hc2 := c23 (by omega)
          by_cases h : 1 ≤ y2
          · have := hc2.2 h; omega
          · omega
        · have hc1 := c13 rfl; have := c22 (by omega)
          by_cases h : 1 ≤ y1
          · have := hc1.2 h; omega
          · omega
        · have := c14 rfl; have := c21 (by omega); omega
        · have := c15 rfl; have := hz2 (by omega); omega
      · have hx4 : x0 = 4 := by omega
        have := c04 hx4
        rcases (by omega : x1 = 0 ∨ x1 = 1 ∨ x1 = 2 ∨ x1 = 3 ∨ x1 = 4) with
          rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · have := c12 rfl; have := c24 (by omega); omega
        · have hc1 := c13 rfl; have hc2 := c23 (by omega)
          by_cases h1 : 1 ≤ y1 <;> by_cases h2 : 1 ≤ y2
          · have := hc1.2 h1; have := hc2.2 h2; omega
          · have := hc1.2 h1; omega
          · have := hc2.2 h2; omega
          · omega
        · have := c14 rfl; have := c22 (by omega); omega
  have hb0_b := h5_bounds b0 m0 s0 hm_b.1 hm_s.1 h0.1 h1.1 h11.1 hok.1
  have hb1_b := h5_bounds b1 m1 s1 hm_b.2.1 hm_s.2.1 h0.2.1 h1.2.1 h11.2.1 hok.2.1
  have hb2_b := h5_bounds b2 m2 s2 hm_b.2.2 hm_s.2.2 h0.2.2 h1.2.2 h11.2.2 hok.2.2
  by_cases h01 : b1 ≤ b0 <;> by_cases h02 : b2 ≤ b0
  · exact h_wlog b0 m0 s0 b1 m1 s1 b2 m2 s2 hb_sum h01 h02 hm_sum hs_sum
      hm_b.1 hm_b.2.1 hm_b.2.2 hm_s.1 hm_s.2.1 hm_s.2.2 h0.1 h0.2.1 h0.2.2
      hb0_b.1 hb0_b.2.1 hb0_b.2.2.2.2.2
      hb1_b.1 hb1_b.2.1 hb1_b.2.2.1 hb1_b.2.2.2.1 hb1_b.2.2.2.2.1
      hb2_b.1 hb2_b.2.1 hb2_b.2.2.1 hb2_b.2.2.2.1 hb2_b.2.2.2.2.1
  · exact h_wlog b2 m2 s2 b0 m0 s0 b1 m1 s1 (by omega) (by omega) (by omega) (by omega) (by omega)
      hm_b.2.2 hm_b.1 hm_b.2.1 hm_s.2.2 hm_s.1 hm_s.2.1 h0.2.2 h0.1 h0.2.1
      hb2_b.1 hb2_b.2.1 hb2_b.2.2.2.2.2
      hb0_b.1 hb0_b.2.1 hb0_b.2.2.1 hb0_b.2.2.2.1 hb0_b.2.2.2.2.1
      hb1_b.1 hb1_b.2.1 hb1_b.2.2.1 hb1_b.2.2.2.1 hb1_b.2.2.2.2.1
  · by_cases h12 : b2 ≤ b1
    · exact h_wlog b1 m1 s1 b0 m0 s0 b2 m2 s2 (by omega) (by omega) h12 (by omega) (by omega)
        hm_b.2.1 hm_b.1 hm_b.2.2 hm_s.2.1 hm_s.1 hm_s.2.2 h0.2.1 h0.1 h0.2.2
        hb1_b.1 hb1_b.2.1 hb1_b.2.2.2.2.2
        hb0_b.1 hb0_b.2.1 hb0_b.2.2.1 hb0_b.2.2.2.1 hb0_b.2.2.2.2.1
        hb2_b.1 hb2_b.2.1 hb2_b.2.2.1 hb2_b.2.2.2.1 hb2_b.2.2.2.2.1
    · exact h_wlog b2 m2 s2 b0 m0 s0 b1 m1 s1 (by omega) (by omega) (by omega) (by omega) (by omega)
        hm_b.2.2 hm_b.1 hm_b.2.1 hm_s.2.2 hm_s.1 hm_s.2.1 h0.2.2 h0.1 h0.2.1
        hb2_b.1 hb2_b.2.1 hb2_b.2.2.2.2.2
        hb0_b.1 hb0_b.2.1 hb0_b.2.2.1 hb0_b.2.2.2.1 hb0_b.2.2.2.2.1
        hb1_b.1 hb1_b.2.1 hb1_b.2.2.1 hb1_b.2.2.2.1 hb1_b.2.2.2.2.1
  · by_cases h12 : b2 ≤ b1
    · exact h_wlog b1 m1 s1 b0 m0 s0 b2 m2 s2 (by omega) (by omega) h12 (by omega) (by omega)
        hm_b.2.1 hm_b.1 hm_b.2.2 hm_s.2.1 hm_s.1 hm_s.2.2 h0.2.1 h0.1 h0.2.2
        hb1_b.1 hb1_b.2.1 hb1_b.2.2.2.2.2
        hb0_b.1 hb0_b.2.1 hb0_b.2.2.1 hb0_b.2.2.2.1 hb0_b.2.2.2.2.1
        hb2_b.1 hb2_b.2.1 hb2_b.2.2.1 hb2_b.2.2.2.1 hb2_b.2.2.2.2.1
    · exact h_wlog b2 m2 s2 b0 m0 s0 b1 m1 s1 (by omega) (by omega) (by omega) (by omega) (by omega)
        hm_b.2.2 hm_b.1 hm_b.2.1 hm_s.2.2 hm_s.1 hm_s.2.1 h0.2.2 h0.1 h0.2.1
        hb2_b.1 hb2_b.2.1 hb2_b.2.2.2.2.2
        hb0_b.1 hb0_b.2.1 hb0_b.2.2.1 hb0_b.2.2.2.1 hb0_b.2.2.2.2.1
        hb1_b.1 hb1_b.2.1 hb1_b.2.2.1 hb1_b.2.2.2.1 hb1_b.2.2.2.2.1

private lemma inducedMatchingNum_capSetHypergraph_strongPow_three_le :
    inducedMatchingNum (capSetHypergraph.strongPow 3).adjSupport ≤ 9 := by
  by_contra hlt; push Not at hlt
  have h10 : 10 ≤ inducedMatchingNum (capSetHypergraph.strongPow 3).adjSupport := by omega
  rw [le_inducedMatchingNum_capSetHypergraph_strongPow_iff] at h10
  obtain ⟨A, B, C, hA, hB, hC, hiff⟩ := h10
  let dot3 (ℓ x : Fin 3 → ZMod 3) : ZMod 3 := ℓ 0 * x 0 + ℓ 1 * x 1 + ℓ 2 * x 2
  let Lnz : Finset (Fin 3 → ZMod 3) := Finset.univ.erase 0
  have hLnz_card : Lnz.card = 26 := by decide
  have hdot_sub : ∀ ℓ x y, dot3 ℓ (x - y) = dot3 ℓ x - dot3 ℓ y := fun ℓ x y ↦ by
    dsimp [dot3]; ring
  have hdot_orth : ∀ d : Fin 3 → ZMod 3, d ≠ 0 →
      (Lnz.filter fun ℓ ↦ dot3 ℓ d = 0).card = 8 := by decide
  let F (ℓ : Fin 3 → ZMod 3) (t : ZMod 3) : Finset (Fin 10) :=
    Finset.univ.filter fun α ↦ dot3 ℓ (A α) = t
  have hsum_pairs : ∑ p ∈ (Finset.univ : Finset (Fin 10)).offDiag,
      (Lnz.filter fun ℓ ↦ dot3 ℓ (A p.1) = dot3 ℓ (A p.2)).card = 720 := by
    have heach : ∀ p ∈ (Finset.univ : Finset (Fin 10)).offDiag,
        (Lnz.filter fun ℓ ↦ dot3 ℓ (A p.1) = dot3 ℓ (A p.2)).card = 8 := fun p hp ↦ by
      rw [Finset.mem_offDiag] at hp
      have hne : A p.1 - A p.2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hp.2.2 (hA h)
      have hfilt : (Lnz.filter fun ℓ ↦ dot3 ℓ (A p.1) = dot3 ℓ (A p.2)) =
          Lnz.filter fun ℓ ↦ dot3 ℓ (A p.1 - A p.2) = 0 := by
        ext ℓ; simp only [Finset.mem_filter, hdot_sub, sub_eq_zero]
      rw [hfilt]; exact hdot_orth _ hne
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.offDiag_card, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  have hswap : ∑ p ∈ (Finset.univ : Finset (Fin 10)).offDiag,
        (Lnz.filter fun ℓ ↦ dot3 ℓ (A p.1) = dot3 ℓ (A p.2)).card =
      ∑ ℓ ∈ Lnz, ∑ t : ZMod 3, (F ℓ t).card * ((F ℓ t).card - 1) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hdiag : ∑ t : ZMod 3, (F ℓ t).card * ((F ℓ t).card - 1) =
        ∑ t : ZMod 3, (F ℓ t).offDiag.card := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.offDiag_card]
      cases hc : (F ℓ t).card with | zero => simp | succ k => simp [Nat.mul_succ]
    rw [hdiag]
    have hbi : (Finset.univ.biUnion fun t : ZMod 3 ↦ (F ℓ t).offDiag) =
        (Finset.univ : Finset (Fin 10)).offDiag.filter fun p ↦
          dot3 ℓ (A p.1) = dot3 ℓ (A p.2) := by
      ext ⟨α, β⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_offDiag, Finset.mem_filter,
        true_and, F]
      exact ⟨fun ⟨t, hα, hβ, hne⟩ ↦ ⟨hne, hα.trans hβ.symm⟩,
        fun ⟨hne, heq⟩ ↦ ⟨dot3 ℓ (A α), rfl, heq.symm, hne⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 3))
        fun t ↦ (F ℓ t).offDiag := fun t₁ _ t₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      rw [Finset.mem_offDiag] at h1 h2
      exact hne ((Finset.mem_filter.mp h1.1).2.symm.trans (Finset.mem_filter.mp h2.1).2)
    rw [← Finset.card_biUnion hdisj, hbi, Finset.card_filter]
  have hex5 : ∃ ℓ ∈ Lnz, ∃ t₀ : ZMod 3, 5 ≤ (F ℓ t₀).card := by
    by_contra hall; push Not at hall
    have hle26 : ∀ ℓ ∈ Lnz, ∑ t : ZMod 3, (F ℓ t).card * ((F ℓ t).card - 1) ≤ 26 := by
      intro ℓ hℓ
      have hc4 : ∀ t : ZMod 3, (F ℓ t).card ≤ 4 := fun t ↦ Nat.lt_succ_iff.mp (hall ℓ hℓ t)
      have hsum10 : ∑ t : ZMod 3, (F ℓ t).card = 10 := by
        have hbi : (Finset.univ.biUnion fun t : ZMod 3 ↦ F ℓ t) = Finset.univ := by
          ext α; simp [F]
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 3)) (F ℓ) :=
          fun t₁ _ t₂ _ hne ↦ Finset.disjoint_left.mpr fun α h1 h2 ↦
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have := Finset.card_biUnion hdisj
        rw [hbi, Finset.card_univ, Fintype.card_fin] at this
        exact this.symm
      rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton] at hsum10 ⊢
      have hq : ∀ c0 c1 c2 : Fin 5, c0.val + c1.val + c2.val = 10 →
          c0.val * (c0.val - 1) + c1.val * (c1.val - 1) + c2.val * (c2.val - 1) ≤ 26 := by
        decide
      simpa [add_assoc] using hq ⟨(F ℓ 0).card, by have := hc4 0; omega⟩
        ⟨(F ℓ 1).card, by have := hc4 1; omega⟩
        ⟨(F ℓ 2).card, by have := hc4 2; omega⟩ (by dsimp; omega)
    have hle676 := (Finset.sum_le_sum hle26).trans_eq (by rw [Finset.sum_const, smul_eq_mul,
      hLnz_card])
    rw [← hswap, hsum_pairs] at hle676; omega
  obtain ⟨ℓ, hℓ, t₀, ht₀⟩ := hex5
  have hℓ0 : ℓ ≠ 0 := (Finset.mem_erase.mp hℓ).1
  have hex_T : ∃ T : (Fin 3 → ZMod 3) ≃+ ZMod 3 × (Fin 2 → ZMod 3),
      ∀ x, (T x).1 = dot3 ℓ x := by
    have hne : ℓ 0 ≠ 0 ∨ ℓ 1 ≠ 0 ∨ ℓ 2 ≠ 0 := by
      by_contra h; push Not at h
      exact hℓ0 (funext fun i ↦ by fin_cases i <;> simp [h])
    have mkT : ∀ (g : (Fin 3 → ZMod 3) →+ ZMod 3 × (Fin 2 → ZMod 3)),
        Function.Injective g → (∀ x, (g x).1 = dot3 ℓ x) →
        ∃ T : (Fin 3 → ZMod 3) ≃+ ZMod 3 × (Fin 2 → ZMod 3), ∀ x, (T x).1 = dot3 ℓ x :=
      fun g hg hdot ↦ ⟨AddEquiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
        ⟨hg, by simp [ZMod.card]⟩), hdot⟩
    rcases hne with h0 | h1 | h2
    · refine mkT
        { toFun := fun x ↦ (dot3 ℓ x, ![x 1, x 2])
          map_zero' := by simp [dot3]
          map_add' := fun x y ↦ Prod.ext (by dsimp [dot3]; ring)
            (by ext i; fin_cases i <;> simp) } (fun x y h ↦ ?_) (fun _ ↦ rfl)
      have h1 := congr_arg (fun p ↦ p.2 0) h
      have h2 := congr_arg (fun p ↦ p.2 1) h
      have hd := congr_arg Prod.fst h
      have h0eq : x 0 = y 0 := by
        have hmul : ℓ 0 * x 0 = ℓ 0 * y 0 := by
          dsimp [dot3] at hd h1 h2; rw [h1, h2] at hd; linear_combination hd
        exact mul_left_cancel₀ h0 hmul
      ext i; fin_cases i <;> assumption
    · refine mkT
        { toFun := fun x ↦ (dot3 ℓ x, ![x 0, x 2])
          map_zero' := by simp [dot3]
          map_add' := fun x y ↦ Prod.ext (by dsimp [dot3]; ring)
            (by ext i; fin_cases i <;> simp) } (fun x y h ↦ ?_) (fun _ ↦ rfl)
      have h0 := congr_arg (fun p ↦ p.2 0) h
      have h2 := congr_arg (fun p ↦ p.2 1) h
      have hd := congr_arg Prod.fst h
      have h1eq : x 1 = y 1 := by
        have hmul : ℓ 1 * x 1 = ℓ 1 * y 1 := by
          dsimp [dot3] at hd h0 h2; rw [h0, h2] at hd; linear_combination hd
        exact mul_left_cancel₀ h1 hmul
      ext i; fin_cases i <;> assumption
    · refine mkT
        { toFun := fun x ↦ (dot3 ℓ x, ![x 0, x 1])
          map_zero' := by simp [dot3]
          map_add' := fun x y ↦ Prod.ext (by dsimp [dot3]; ring)
            (by ext i; fin_cases i <;> simp) } (fun x y h ↦ ?_) (fun _ ↦ rfl)
      have h0 := congr_arg (fun p ↦ p.2 0) h
      have h1 := congr_arg (fun p ↦ p.2 1) h
      have hd := congr_arg Prod.fst h
      have h2eq : x 2 = y 2 := by
        have hmul : ℓ 2 * x 2 = ℓ 2 * y 2 := by
          dsimp [dot3] at hd h0 h1; rw [h0, h1] at hd; linear_combination hd
        exact mul_left_cancel₀ h2 hmul
      ext i; fin_cases i <;> assumption
  obtain ⟨T, hT⟩ := hex_T
  let v₀ := T.symm (t₀, 0)
  let A' (α : Fin 10) := T (A α - v₀)
  let B' (β : Fin 10) := T (B β)
  let S' (γ : Fin 10) := -T (C γ + v₀)
  have hA' : Function.Injective A' := fun α₁ α₂ h ↦ hA (sub_left_injective (T.injective h))
  have hB' : Function.Injective B' := fun β₁ β₂ h ↦ hB (T.injective h)
  have hS' : Function.Injective S' := fun γ₁ γ₂ h ↦
    hC (add_left_injective v₀ (T.injective (neg_injective h)))
  have hiff' : ∀ α β γ : Fin 10, A' α + B' β = S' γ ↔ α = β ∧ β = γ := fun α β γ ↦ by
    have heq : A' α + B' β = S' γ ↔ A α + B β + C γ = 0 := by
      rw [eq_neg_iff_add_eq_zero]
      simp only [A', B', ← map_add]
      rw [← map_zero T, T.injective.eq_iff]
      have : (A α - v₀) + B β + (C γ + v₀) = A α + B β + C γ := by abel
      rw [this]
    exact heq.trans (hiff α β γ)
  let A₀ : Finset (Fin 10) := Finset.univ.filter fun α ↦ (A' α).1 = 0
  have hA0_eq : A₀ = F ℓ t₀ := by
    ext α
    have : (A' α).1 = dot3 ℓ (A α) - t₀ := by
      dsimp only [A']
      rw [map_sub, Prod.fst_sub, hT (A α)]
      dsimp only [v₀]
      rw [T.apply_symm_apply]
    simp [A₀, F, this, sub_eq_zero]
  let X : Finset (Fin 2 → ZMod 3) := A₀.image fun α ↦ (A' α).2
  have hX_inj : Set.InjOn (fun α ↦ (A' α).2) (A₀ : Set (Fin 10)) := fun α₁ h1 α₂ h2 heq ↦
    hA' (Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq)
  have hX_card : X.card = A₀.card := Finset.card_image_of_injOn hX_inj
  have ha5 : 5 ≤ X.card := by rw [hX_card, hA0_eq]; exact ht₀
  have ha9 : X.card ≤ 9 := (Finset.card_le_univ X).trans_eq (by simp [ZMod.card])
  let B_j (j : ZMod 3) : Finset (Fin 10) := Finset.univ.filter fun β ↦ (B' β).1 = j
  let Y_j (j : ZMod 3) : Finset (Fin 2 → ZMod 3) := (B_j j).image fun β ↦ (B' β).2
  let S_j (j : ZMod 3) : Finset (Fin 10) := Finset.univ.filter fun γ ↦ (S' γ).1 = j
  let Z_j (j : ZMod 3) : Finset (Fin 2 → ZMod 3) := (S_j j).image fun γ ↦ (S' γ).2
  let M_j (j : ZMod 3) : Finset (Fin 10) := A₀ ∩ B_j j
  have hYj_card : ∀ j, (Y_j j).card = (B_j j).card := fun j ↦
    Finset.card_image_of_injOn fun β₁ h1 β₂ h2 heq ↦
      hB' (Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq)
  have hZj_card : ∀ j, (Z_j j).card = (S_j j).card := fun j ↦
    Finset.card_image_of_injOn fun γ₁ h1 γ₂ h2 heq ↦
      hS' (Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq)
  have hs_le9 : ∀ j, (S_j j).card ≤ 9 := fun j ↦ by
    rw [← hZj_card j]
    exact (Finset.card_le_univ _).trans_eq (by simp [ZMod.card])
  have hM_sub_B : ∀ j, M_j j ⊆ B_j j := fun _ ↦ Finset.inter_subset_right
  have hM_sub_S : ∀ j, M_j j ⊆ S_j j := fun j α hα ↦ by
    obtain ⟨hαA, hαB⟩ := Finset.mem_inter.mp hα
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hAB := (hiff' α α α).mpr ⟨rfl, rfl⟩
    rw [← hAB, Prod.fst_add, (Finset.mem_filter.mp hαA).2, (Finset.mem_filter.mp hαB).2, zero_add]
  have hb_sum : (B_j 0).card + (B_j 1).card + (B_j 2).card = 10 := by
    have hpart : ∑ j : ZMod 3, (B_j j).card = 10 := by
      have hbi : (Finset.univ.biUnion B_j) = Finset.univ := by ext β; simp [B_j]
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 3)) B_j :=
        fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun β h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have := Finset.card_biUnion hdisj
      rw [hbi, Finset.card_univ, Fintype.card_fin] at this
      exact this.symm
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hpart
    omega
  have hs_sum : (S_j 0).card + (S_j 1).card + (S_j 2).card = 10 := by
    have hpart : ∑ j : ZMod 3, (S_j j).card = 10 := by
      have hbi : (Finset.univ.biUnion S_j) = Finset.univ := by ext γ; simp [S_j]
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 3)) S_j :=
        fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun γ h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have := Finset.card_biUnion hdisj
      rw [hbi, Finset.card_univ, Fintype.card_fin] at this
      exact this.symm
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hpart
    omega
  have hm_sum : (M_j 0).card + (M_j 1).card + (M_j 2).card = X.card := by
    have hpart : ∑ j : ZMod 3, (M_j j).card = A₀.card := by
      have hbi : (Finset.univ.biUnion M_j) = A₀ := by
        ext α; simp only [Finset.mem_biUnion, Finset.mem_univ, M_j, Finset.mem_inter, B_j,
          Finset.mem_filter, true_and]
        exact ⟨fun ⟨_, hAα, _⟩ ↦ hAα, fun hAα ↦ ⟨(B' α).1, hAα, rfl⟩⟩
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 3)) M_j :=
        fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun α h1 h2 ↦
          hne ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.symm.trans
            (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2)
      rw [← hbi, Finset.card_biUnion hdisj]
    rw [hX_card, ← hpart, show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  have hm_le_um : ∀ j : ZMod 3, (M_j j).card ≤ umCount X (Y_j j) := fun j ↦ by
    have huniq_mem : ∀ α ∈ M_j j, (S' α).2 ∈ uniqSet X (Y_j j) := fun α hα ↦ by
      obtain ⟨hαA, hαB⟩ := Finset.mem_inter.mp hα
      rw [uniqSet_def]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_eq_one.mpr ⟨((A' α).2, (B' α).2),
        ?_⟩⟩
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        obtain ⟨α', hα', hα'x⟩ := Finset.mem_image.mp hx
        obtain ⟨β', hβ', hβ'y⟩ := Finset.mem_image.mp hy
        have hsum : A' α' + B' β' = S' α := Prod.ext (by
          rw [Prod.fst_add, (Finset.mem_filter.mp hα').2, (Finset.mem_filter.mp hβ').2, zero_add,
            ← (Finset.mem_filter.mp (hM_sub_S j hα)).2]) (by
          rw [Prod.snd_add, hα'x, hβ'y, hxy])
        obtain ⟨rfl, rfl⟩ := (hiff' α' β' α).mp hsum
        exact ⟨hα'x.symm, hβ'y.symm⟩
      · rintro ⟨rfl, rfl⟩
        have hAB := (hiff' α α α).mpr ⟨rfl, rfl⟩
        exact ⟨⟨Finset.mem_image.mpr ⟨α, hαA, rfl⟩, Finset.mem_image.mpr ⟨α, hαB, rfl⟩⟩,
          congr_arg Prod.snd hAB⟩
    have hm1 : (M_j j).card ≤ (uniqSet X (Y_j j)).card := by
      rw [← Finset.card_image_of_injOn (fun α₁ h1 α₂ h2 heq ↦ hS' (Prod.ext
        ((Finset.mem_filter.mp (hM_sub_S j h1)).2.trans
          (Finset.mem_filter.mp (hM_sub_S j h2)).2.symm) heq))]
      exact Finset.card_le_card fun z hz ↦ by
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hz; exact huniq_mem α hα
    have hm2 : (M_j j).card ≤ (uxSet X (Y_j j)).card := by
      rw [← Finset.card_image_of_injOn (fun α₁ h1 α₂ h2 heq ↦
        hX_inj (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1 heq)]
      refine Finset.card_le_card fun x hx ↦ ?_
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hx
      have hAB := (hiff' α α α).mpr ⟨rfl, rfl⟩
      rw [uxSet_def]
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨α, (Finset.mem_inter.mp hα).1, rfl⟩,
        (B' α).2, Finset.mem_image.mpr ⟨α, (Finset.mem_inter.mp hα).2, rfl⟩,
        by rw [← Prod.snd_add, hAB]; exact huniq_mem α hα⟩
    have hm3 : (M_j j).card ≤ (uySet X (Y_j j)).card := by
      rw [← Finset.card_image_of_injOn (fun α₁ h1 α₂ h2 heq ↦ hB' (Prod.ext
        ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.trans
          (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.symm) heq))]
      refine Finset.card_le_card fun y hy ↦ ?_
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hy
      have hAB := (hiff' α α α).mpr ⟨rfl, rfl⟩
      rw [uySet_def]
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨α, (Finset.mem_inter.mp hα).2, rfl⟩,
        (A' α).2, Finset.mem_image.mpr ⟨α, (Finset.mem_inter.mp hα).1, rfl⟩,
        by rw [← Prod.snd_add, hAB]; exact huniq_mem α hα⟩
    simp only [umCount_def, le_min_iff]
    exact ⟨hm1, hm2, hm3⟩
  have hs_diff_le_miss : ∀ j : ZMod 3, (S_j j).card - (M_j j).card ≤ missCount X (Y_j j) :=
    fun j ↦ by
      have hdisj : Disjoint ((S_j j \ M_j j).image fun γ ↦ (S' γ).2) (sumSet X (Y_j j)) := by
        rw [sumSet_def]
        refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨⟨x, y⟩, hxy, hsum⟩ := Finset.mem_image.mp hz2
        obtain ⟨hγS, hγM⟩ := Finset.mem_sdiff.mp hγ
        rw [Finset.mem_product] at hxy
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hxy.1
        obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hxy.2
        have hAB : A' α + B' β = S' γ := Prod.ext (by
          rw [Prod.fst_add, (Finset.mem_filter.mp hα).2, (Finset.mem_filter.mp hβ).2, zero_add,
            ← (Finset.mem_filter.mp hγS).2]) hsum
        obtain ⟨rfl, rfl⟩ := (hiff' α β γ).mp hAB
        exact hγM (Finset.mem_inter.mpr ⟨hα, hβ⟩)
      have himg_card : ((S_j j \ M_j j).image fun γ ↦ (S' γ).2).card =
          (S_j j).card - (M_j j).card := by
        rw [Finset.card_image_of_injOn fun γ₁ h1 γ₂ h2 heq ↦ hS' (Prod.ext
          ((Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2.trans
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2.symm) heq),
          Finset.card_sdiff_of_subset (hM_sub_S j)]
      have hle9 : ((S_j j \ M_j j).image fun γ ↦ (S' γ).2).card + (sumSet X (Y_j j)).card ≤ 9 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ _).trans_eq (by simp [ZMod.card])
      rw [himg_card] at hle9
      rw [missCount_def]
      omega
  have hb1_miss : ∀ j : ZMod 3, (B_j j).card = 1 →
      (S_j j).card - (M_j j).card ≤ 9 - X.card := fun j hbj ↦ by
    have hYj1 : (Y_j j).card = 1 := (hYj_card j).trans hbj
    obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hYj1
    have hsum_eq : sumSet X (Y_j j) = X.image (· + y₀) := by
      ext z
      simp only [sumSet_def, hy₀, Finset.mem_image, Finset.mem_product,
        Finset.mem_singleton, Prod.exists]
      exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, hb ▸ h⟩,
        fun ⟨a, ha, h⟩ ↦ ⟨a, y₀, ⟨ha, rfl⟩, h⟩⟩
    have hsum_card : (sumSet X (Y_j j)).card = X.card := by
      rw [hsum_eq, Finset.card_image_of_injective _ (add_left_injective y₀)]
    have := hs_diff_le_miss j
    rw [missCount_def, hsum_card] at this
    exact this
  have h11_zero : ∀ j : ZMod 3, X.card + (B_j j).card ≥ 11 →
      (M_j j).card = 0 ∧ (S_j j).card = 0 := fun j hge ↦ by
    have hmult : ∀ z : Fin 2 → ZMod 3,
        2 ≤ ((X ×ˢ Y_j j).filter fun p ↦ p.1 + p.2 = z).card := fun z ↦ by
      let Yz := (Y_j j).image fun y ↦ z - y
      have hYz : Yz.card = (B_j j).card := by
        rw [← hYj_card j]
        exact Finset.card_image_of_injective _ (sub_right_injective : Function.Injective (z - ·))
      have hinter : 2 ≤ (X ∩ Yz).card := by
        have hsum_int := Finset.card_union_add_card_inter X Yz
        have hu9 : (X ∪ Yz).card ≤ 9 := (Finset.card_le_univ _).trans_eq (by simp [ZMod.card])
        omega
      refine hinter.trans (Finset.card_le_card_of_injOn (fun x ↦ (x, z - x))
        (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ congr_arg Prod.fst h))
      obtain ⟨hxX, hxY⟩ := Finset.mem_inter.mp hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxY
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxX, ?_⟩, ?_⟩)
      · dsimp only
        have hy_eq : z - x = y := by rw [← hyx]; abel
        rwa [hy_eq]
      · dsimp only; abel
    have huniq0 : uniqSet X (Y_j j) = ∅ := by
      rw [uniqSet_def]
      refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
      have := hmult z; have := (Finset.mem_filter.mp hz).2; omega
    have hsum_univ : sumSet X (Y_j j) = Finset.univ := by
      rw [sumSet_def]
      refine Finset.eq_univ_iff_forall.mpr fun z ↦ ?_
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hmult z))
      rw [Finset.mem_filter] at hp
      exact Finset.mem_image.mpr ⟨p, hp.1, hp.2⟩
    have hm0 : (M_j j).card = 0 := by
      have := hm_le_um j
      simp only [umCount_def, huniq0, Finset.card_empty, Nat.zero_min] at this
      omega
    have hs0 : (S_j j).card = 0 := by
      have := hs_diff_le_miss j
      simp only [missCount_def, hsum_univ, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, hm0] at this
      omega
    exact ⟨hm0, hs0⟩
  have hok_j : ∀ j : ZMod 3, 2 ≤ (B_j j).card → X.card + (B_j j).card ≤ 10 →
      CapPairBounds X.card (B_j j).card (M_j j).card ((S_j j).card - (M_j j).card) :=
    fun j hbj hle10 ↦ by
      have hX8 : X.card ≤ 8 := by omega
      have h := capPairBounds_of_five_le_card ha5 hX8 ((hYj_card j).symm ▸ hbj)
        ((hYj_card j).symm ▸ hle10) (hm_le_um j) (hs_diff_le_miss j)
      rwa [hYj_card j] at h
  exact no_row0_arith ha5 ha9 hb_sum hm_sum hs_sum
    ⟨Finset.card_le_card (hM_sub_B 0), Finset.card_le_card (hM_sub_B 1),
      Finset.card_le_card (hM_sub_B 2)⟩
    ⟨Finset.card_le_card (hM_sub_S 0), Finset.card_le_card (hM_sub_S 1),
      Finset.card_le_card (hM_sub_S 2)⟩
    ⟨hs_le9 0, hs_le9 1, hs_le9 2⟩
    ⟨fun h ↦ by have := Finset.card_le_card (hM_sub_B 0); omega,
      fun h ↦ by have := Finset.card_le_card (hM_sub_B 1); omega,
      fun h ↦ by have := Finset.card_le_card (hM_sub_B 2); omega⟩
    ⟨hb1_miss 0, hb1_miss 1, hb1_miss 2⟩
    ⟨h11_zero 0, h11_zero 1, h11_zero 2⟩
    ⟨hok_j 0, hok_j 1, hok_j 2⟩

/-- Table 1: `Q_{\mathrm{IM}}(H_{\capset}^{\boxtimes 3}) = 9` (L564). -/
theorem inducedMatchingNum_capSetHypergraph_strongPow_three :
    inducedMatchingNum (capSetHypergraph.strongPow 3).adjSupport = 9 :=
  le_antisymm inducedMatchingNum_capSetHypergraph_strongPow_three_le
    nine_le_inducedMatchingNum_capSetHypergraph_strongPow_three

end Papers.arxiv_2111_08262

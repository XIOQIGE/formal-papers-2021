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

/-!
# Table 1, Part IIa: Corner Hypergraph Powers `n = 1, 2`

This module formalizes the `(x, y, q)` induced-matching characterization for `cornerHypergraph G`,
ZMod-2 parity helpers, and the exact Table 1 values `\alpha(H_{\cor,\mathbb{F}_2}^{\boxtimes n})`
and `Q_{\mathrm{IM}}(H_{\cor,\mathbb{F}_2}^{\boxtimes n})` for `n = 1, 2`
(`8 < 9` strict separation).

## Main declarations

* `Papers.«arxiv-2111.08262».mem_cornerHypergraph_adjSupport_iff`,
  `Papers.«arxiv-2111.08262».le_inducedMatchingNum_cornerHypergraph_iff`: corner support and
  induced-matching characterization.
* `Papers.«arxiv-2111.08262».indepNum_cornerHypergraph_ZMod2_strongPow_one`,
  `Papers.«arxiv-2111.08262».inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_one`:
  Table 1 (`n = 1`).
* `Papers.«arxiv-2111.08262».indepNum_cornerHypergraph_ZMod2_strongPow_two`,
  `Papers.«arxiv-2111.08262».inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_two`,
  `Papers.«arxiv-2111.08262».indepNum_lt_inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_two`:
  Table 1 (`n = 2`, `8 < 9`).

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Section 1.3 Table 1
  (`\label{tab:max_induced_matching}`, L568-575).

-/

public section

namespace Papers.arxiv_2111_08262

lemma zmod2_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i; simpa [Pi.add_apply] using CharTwo.add_self_eq_zero (x i)

lemma zmod2_add_eq_zero_iff {n : ℕ} {u v : Fin n → ZMod 2} : u + v = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ zmod2_add_self v⟩
  calc u = u + (v + v) := by rw [zmod2_add_self, add_zero]
    _ = (u + v) + v := by abel
    _ = v := by rw [h, zero_add]

lemma mem_cornerHypergraph_adjSupport_iff {G : Type*} [AddCommGroup G] {e : Fin 3 → G × G} :
    e ∈ (cornerHypergraph G).adjSupport ↔
      ∃ x y d : G, e = ![(x, y), (x + d, y), (x, y + d)] := by
  rw [DirectedHypergraph.mem_adjSupport_iff, mem_cornerHypergraph_edges_iff]
  constructor
  · rintro (⟨x, y, d, _, h⟩ | ⟨⟨x, y⟩, h⟩)
    · exact ⟨x, y, d, h⟩
    · refine ⟨x, y, 0, ?_⟩; ext i : 1; fin_cases i <;> simp [congr_fun h _]
  · rintro ⟨x, y, d, rfl⟩
    by_cases hd : d = 0
    · refine Or.inr ⟨(x, y), ?_⟩; ext i : 1; fin_cases i <;> simp [hd]
    · exact Or.inl ⟨x, y, d, hd, rfl⟩

lemma le_inducedMatchingNum_cornerHypergraph_iff {G : Type*} [AddCommGroup G] [Finite G]
    {s : ℕ} :
    s ≤ inducedMatchingNum (cornerHypergraph G).adjSupport ↔
      ∃ x y q : Fin s → G,
        Function.Injective (fun α ↦ (x α, y α)) ∧
        Function.Injective (fun α ↦ (y α, q α)) ∧
        Function.Injective (fun α ↦ (x α, q α)) ∧
        ∀ α β γ : Fin s, x α = x γ ∧ y α = y β ∧ q β = q γ → α = β ∧ β = γ := by
  rw [le_inducedMatchingNum_iff_lists (by decide)]
  constructor
  · rintro ⟨I, hI, hΦ⟩
    have hdiag : ∀ α : Fin s, ∃ x y q : G,
        I 0 α = (x, y) ∧ I 1 α = (q - y, y) ∧ I 2 α = (x, q - x) := fun α ↦ by
      obtain ⟨x, y, d, hd⟩ := mem_cornerHypergraph_adjSupport_iff.mp
        ((hΦ (fun _ ↦ α)).mpr ⟨α, fun _ ↦ rfl⟩)
      have hd0 : I 0 α = (x, y) := by simpa using congr_fun hd 0
      have hd1 : I 1 α = (x + d, y) := by simpa using congr_fun hd 1
      have hd2 : I 2 α = (x, y + d) := by simpa using congr_fun hd 2
      refine ⟨x, y, x + y + d, hd0, ?_, ?_⟩
      · rw [hd1]; exact Prod.ext (by abel_nf) rfl
      · rw [hd2]; exact Prod.ext rfl (by abel_nf)
    choose x y q hx0 hy1 hx2 using hdiag
    refine ⟨x, y, q, fun α β h ↦ hI 0 ((hx0 α).trans (h.trans (hx0 β).symm)),
      fun α β h ↦ ?_, fun α β h ↦ ?_, fun α β γ ⟨hax, hay, hbq⟩ ↦ ?_⟩
    · have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; dsimp only at h1 h2
      exact hI 1 ((hy1 α).trans ((Prod.ext (by rw [h1, h2]) h1).trans (hy1 β).symm))
    · have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; dsimp only at h1 h2
      exact hI 2 ((hx2 α).trans ((Prod.ext h1 (by rw [h1, h2])).trans (hx2 β).symm))
    · have hmem : (fun i : Fin 3 ↦ I i (![α, β, γ] i)) ∈ (cornerHypergraph G).adjSupport := by
        rw [mem_cornerHypergraph_adjSupport_iff]
        refine ⟨x α, y α, q β - y β - x α, ?_⟩
        ext i : 1; fin_cases i
        · exact hx0 α
        · change I 1 β = (x α + (q β - y β - x α), y α)
          rw [hy1 β, hay]; exact Prod.ext (by abel_nf) rfl
        · change I 2 γ = (x α, y α + (q β - y β - x α))
          rw [hx2 γ, hax, hbq, hay]; exact Prod.ext rfl (by abel_nf)
      obtain ⟨t, ht⟩ := (hΦ ![α, β, γ]).mp hmem
      exact ⟨(ht 0).trans (ht 1).symm, (ht 1).trans (ht 2).symm⟩
  · rintro ⟨x, y, q, hxy, hyq, hxq, hcond⟩
    let I : Fin 3 → Fin s → G × G :=
      ![fun α ↦ (x α, y α), fun β ↦ (q β - y β, y β), fun γ ↦ (x γ, q γ - x γ)]
    have hI : ∀ i : Fin 3, Function.Injective (I i) := fun i ↦ by
      fin_cases i
      · exact hxy
      · intro a b h
        have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
        change q a - y a = q b - y b at h1; change y a = y b at h2
        exact hyq (Prod.ext h2 (calc q a = (q a - y a) + y a := (sub_add_cancel _ _).symm
          _ = (q b - y b) + y b := by rw [h1, h2]
          _ = q b := sub_add_cancel _ _))
      · intro a b h
        have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
        change x a = x b at h1; change q a - x a = q b - x b at h2
        exact hxq (Prod.ext h1 (calc q a = (q a - x a) + x a := (sub_add_cancel _ _).symm
          _ = (q b - x b) + x b := by rw [h2, h1]
          _ = q b := sub_add_cancel _ _))
    refine ⟨I, hI, fun f ↦ ⟨fun hf ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩⟩
    · obtain ⟨a, b, d, hd⟩ := mem_cornerHypergraph_adjSupport_iff.mp hf
      have h0 : (x (f 0), y (f 0)) = (a, b) := congr_fun hd 0
      have h1 : (q (f 1) - y (f 1), y (f 1)) = (a + d, b) := congr_fun hd 1
      have h2 : (x (f 2), q (f 2) - x (f 2)) = (a, b + d) := congr_fun hd 2
      have hbq : q (f 1) = q (f 2) := by
        have h1f := congr_arg Prod.fst h1; have h1s := congr_arg Prod.snd h1
        have h2f := congr_arg Prod.fst h2; have h2s := congr_arg Prod.snd h2
        dsimp only at h1f h1s h2f h2s
        calc q (f 1) = (q (f 1) - y (f 1)) + y (f 1) := (sub_add_cancel _ _).symm
          _ = (a + d) + b := by rw [h1f, h1s]
          _ = a + (b + d) := by abel
          _ = x (f 2) + (q (f 2) - x (f 2)) := by rw [← h2s, ← h2f]
          _ = q (f 2) := add_sub_cancel _ _
      obtain ⟨h01, h12⟩ := hcond (f 0) (f 1) (f 2)
        ⟨(congr_arg Prod.fst h0).trans (congr_arg Prod.fst h2).symm,
         (congr_arg Prod.snd h0).trans (congr_arg Prod.snd h1).symm, hbq⟩
      exact ⟨f 0, fun i ↦ by fin_cases i <;> simp [h01, h12]⟩
    · rw [mem_cornerHypergraph_adjSupport_iff]
      refine ⟨x t, y t, q t - y t - x t, ?_⟩
      ext i : 1; fin_cases i
      · exact congr_arg (I 0) (ht 0)
      · change I 1 (f 1) = (x t + (q t - y t - x t), y t); rw [ht 1]
        exact Prod.ext (by simp [I]) rfl
      · change I 2 (f 2) = (x t, y t + (q t - y t - x t)); rw [ht 2]
        exact Prod.ext rfl (by simp [I]; abel)

lemma indepNum_cornerHypergraph_ZMod2_strongPow_eq (n : ℕ) :
    ((cornerHypergraph (ZMod 2)).strongPow n).indepNum =
      (cornerHypergraph (Fin n → ZMod 2)).indepNum :=
  (cornerHypergraphPiIso (ZMod 2) n).indepNum_eq.symm

lemma inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_eq (n : ℕ) :
    inducedMatchingNum ((cornerHypergraph (ZMod 2)).strongPow n).adjSupport =
      inducedMatchingNum (cornerHypergraph (Fin n → ZMod 2)).adjSupport :=
  (cornerHypergraphPiIso (ZMod 2) n).inducedMatchingNum_eq.symm

lemma cornerFree_slice_add_le {n : ℕ} {S : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hS : IsCornerFree (S : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))))
    {x x' : Fin n → ZMod 2} (hne : x ≠ x') {W : Finset (Fin n → ZMod 2)}
    (hW : ∀ y ∈ W, y + (x' - x) ∈ W) :
    (W.filter fun y ↦ (x, y) ∈ S).card + (W.filter fun y ↦ (x', y) ∈ S).card ≤ W.card := by
  let d : Fin n → ZMod 2 := x' - x
  have hd2' : d + d = 0 := zmod2_add_self d
  have hd2 : ∀ y : Fin n → ZMod 2, y + d + d = y := fun y ↦ by rw [add_assoc, hd2', add_zero]
  have hxd : x + d = x' := by dsimp only [d]; abel
  have hx'd : x' + d = x := by rw [← hxd, hd2]
  let Sx := W.filter fun y ↦ (x, y) ∈ S; let Sx' := W.filter fun y ↦ (x', y) ∈ S
  let f (y : Fin n → ZMod 2) : ℕ := (if y ∈ Sx then 1 else 0) + (if y ∈ Sx' then 1 else 0)
  have hsum_f : ∑ y ∈ W, f y = Sx.card + Sx'.card := by
    simp only [f, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have hsum_shift : ∑ y ∈ W, f (y + d) = Sx.card + Sx'.card := by
    have hbij : Finset.image (· + d) W = W := Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; exact hW y hy)
      (by rw [Finset.card_image_of_injective _ (add_left_injective d)])
    calc ∑ y ∈ W, f (y + d) = ∑ z ∈ W.image (· + d), f z :=
        (Finset.sum_image (fun a _ b _ h ↦ add_left_injective d h)).symm
      _ = Sx.card + Sx'.card := by rw [hbij, hsum_f]
  have hpair : ∀ y ∈ W, f y + f (y + d) ≤ 2 := fun y _ ↦ by
    dsimp only [f]
    by_cases h1 : y ∈ Sx <;> by_cases h2 : y ∈ Sx' <;>
      by_cases h3 : y + d ∈ Sx <;> by_cases h4 : y + d ∈ Sx'
    all_goals simp only [h1, h2, h3, h4, ↓reduceIte]
    all_goals first | omega | exfalso
    · exact hne (hS ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h3).2,
        (Finset.mem_filter.mp h2).2, by rw [← hxd]; abel⟩)
    · exact hne (hS ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h3).2,
        (Finset.mem_filter.mp h2).2, by rw [← hxd]; abel⟩)
    · exact hne.symm (hS ⟨(Finset.mem_filter.mp h2).2, (Finset.mem_filter.mp h4).2,
        (Finset.mem_filter.mp h1).2, by rw [← hx'd]; abel⟩)
    · exact hne (hS ⟨(Finset.mem_filter.mp h3).2, hd2 y ▸ (Finset.mem_filter.mp h1).2,
        (Finset.mem_filter.mp h4).2, by
          calc x + (y + d + d) = x + y + (d + d) := by rw [hd2 y, hd2', add_zero]
            _ = x' + (y + d) := by rw [← hxd]; abel⟩)
    · exact hne.symm (hS ⟨(Finset.mem_filter.mp h4).2, hd2 y ▸ (Finset.mem_filter.mp h2).2,
        (Finset.mem_filter.mp h3).2, by
          calc x' + (y + d + d) = x' + y + (d + d) := by rw [hd2 y, hd2', add_zero]
            _ = x + (y + d) := by rw [← hx'd]; abel⟩)
  have h2le : 2 * (Sx.card + Sx'.card) ≤ 2 * W.card := by
    calc 2 * (Sx.card + Sx'.card) = ∑ y ∈ W, (f y + f (y + d)) := by
          rw [Finset.sum_add_distrib, hsum_f, hsum_shift, two_mul]
      _ ≤ ∑ _y ∈ W, 2 := Finset.sum_le_sum fun y hy ↦ hpair y hy
      _ = 2 * W.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  dsimp only [Sx, Sx'] at h2le; omega

private lemma cornerFree_slice_card_sub_one {n : ℕ}
    {S : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hS : IsCornerFree (S : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))))
    {x x' : Fin n → ZMod 2} (hne : x ≠ x')
    (hcard : (Finset.univ.filter fun y ↦ (x, y) ∈ S).card = 2 ^ n - 1) :
    (Finset.univ.filter fun y ↦ (x', y) ∈ S).card ≤ 1 := by
  let Sx := Finset.univ.filter fun y ↦ (x, y) ∈ S
  let Sx' := Finset.univ.filter fun y ↦ (x', y) ∈ S
  have hcomp : (Finset.univ \ Sx).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, hcard]
    have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega); omega
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcomp
  have hmem_of_ne : ∀ w : Fin n → ZMod 2, w ≠ z → (x, w) ∈ S := fun w hw ↦
    (Finset.mem_filter.mp (by_contra fun h ↦ hw (Finset.mem_singleton.mp
      (hz_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, h⟩)))).2
  let d : Fin n → ZMod 2 := x' - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hd2' : d + d = 0 := zmod2_add_self d
  have hxd : x + d = x' := by dsimp only [d]; abel
  have hx'd : x' + d = x := by
    calc x' + d = x + (d + d) := by rw [← hxd]; abel
      _ = x := by rw [hd2', add_zero]
  have hSx'_sub : ∀ w ∈ Sx', w = z ∨ w = z + d := fun w hw ↦ by
    by_cases hwz : w = z
    · exact Or.inl hwz
    · by_contra hwd; push Not at hwd
      exact hne (hS ⟨hmem_of_ne w hwz, hmem_of_ne (w + d) (fun h ↦
        hwd.2 (by rw [← h, add_assoc, hd2', add_zero])),
        (Finset.mem_filter.mp hw).2, by rw [← hxd]; abel⟩)
  by_contra hgt; push Not at hgt
  obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp hgt
  have hzd : (x, z + d) ∈ S :=
    hmem_of_ne (z + d) fun heq ↦ hd (add_left_cancel (heq.trans (add_zero z).symm))
  have hm₁ : (x', w₁) ∈ S := (Finset.mem_filter.mp hw₁).2
  have hm₂ : (x', w₂) ∈ S := (Finset.mem_filter.mp hw₂).2
  have hadd_eq : x' + z = x + (z + d) := by
    calc x' + z = x' + z + (d + d) := by rw [hd2', add_zero]
      _ = x + (z + d) := by rw [← hx'd]; abel
  rcases hSx'_sub w₁ hw₁ with rfl | rfl <;> rcases hSx'_sub w₂ hw₂ with rfl | rfl
  · exact hw12 rfl
  · exact hne.symm (hS ⟨hm₂, hm₁, hzd, hadd_eq⟩)
  · exact hne.symm (hS ⟨hm₁, hm₂, hzd, hadd_eq⟩)
  · exact hw12 rfl

lemma finset_prod_card_eq_sum_slice {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (S : Finset (α × β)) :
    S.card = ∑ x : α, (Finset.univ.filter fun y : β ↦ (x, y) ∈ S).card := by
  have hbi : (Finset.univ.biUnion fun x : α ↦
      (Finset.univ.filter fun y : β ↦ (x, y) ∈ S).map
        ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩) = S := by
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, Finset.mem_filter, true_and]
    exact ⟨fun ⟨x', y', h, heq⟩ ↦ by cases heq; exact h, fun h ↦ ⟨x, y, h, rfl⟩⟩
  conv_lhs => rw [← hbi, Finset.card_biUnion (fun x₁ _ x₂ _ hne ↦
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_map] at h1 h2; rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, h2⟩; exact hne (congr_arg Prod.fst h2).symm)]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.card_map _

lemma cornerMatching_lift {G H : Type*} (e : H ≃ G) {s : ℕ} (x y q : Fin s → H)
    (hxy : Function.Injective (fun α ↦ (x α, y α)))
    (hyq : Function.Injective (fun α ↦ (y α, q α)))
    (hxq : Function.Injective (fun α ↦ (x α, q α)))
    (hc : ∀ α β γ : Fin s, x α = x γ ∧ y α = y β ∧ q β = q γ → α = β ∧ β = γ) :
    Function.Injective (fun α ↦ (e (x α), e (y α))) ∧
    Function.Injective (fun α ↦ (e (y α), e (q α))) ∧
    Function.Injective (fun α ↦ (e (x α), e (q α))) ∧
    ∀ α β γ : Fin s, e (x α) = e (x γ) ∧ e (y α) = e (y β) ∧ e (q β) = e (q γ) →
      α = β ∧ β = γ :=
  ⟨fun _ _ h ↦ hxy (Prod.ext (e.injective (congr_arg Prod.fst h))
      (e.injective (congr_arg Prod.snd h))),
    fun _ _ h ↦ hyq (Prod.ext (e.injective (congr_arg Prod.fst h))
      (e.injective (congr_arg Prod.snd h))),
    fun _ _ h ↦ hxq (Prod.ext (e.injective (congr_arg Prod.fst h))
      (e.injective (congr_arg Prod.snd h))),
    fun α β γ ⟨h1, h2, h3⟩ ↦ hc α β γ ⟨e.injective h1, e.injective h2, e.injective h3⟩⟩

/-- Table 1: `\alpha(H_{\cor, \mathbb{F}_2}^{\boxtimes 1}) = 2` (L571). -/
theorem indepNum_cornerHypergraph_ZMod2_strongPow_one :
    ((cornerHypergraph (ZMod 2)).strongPow 1).indepNum = 2 := by
  rw [indepNum_cornerHypergraph_ZMod2_strongPow_eq]; refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hS⟩ :=
      (cornerHypergraph (Fin 1 → ZMod 2)).exists_isIndepSet_card_eq_indepNum (by decide)
    rw [isIndepSet_cornerHypergraph_iff] at hS
    let x0 : Fin 1 → ZMod 2 := fun _ ↦ 0; let x1 : Fin 1 → ZMod 2 := fun _ ↦ 1
    have hne : x0 ≠ x1 := fun h ↦ (by decide : (0 : ZMod 2) ≠ 1) (congr_fun h 0)
    have hle2 := cornerFree_slice_add_le hS hne (W := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    have hsum := finset_prod_card_eq_sum_slice S
    have huniv : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {x0, x1} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases (by decide +revert : x 0 = 0 ∨ x 0 = 1) with h | h
      · exact Or.inl (funext fun i ↦ by fin_cases i; exact h)
      · exact Or.inr (funext fun i ↦ by fin_cases i; exact h)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0),
      show (Finset.univ : Finset (Fin 1 → ZMod 2)).erase x0 = {x1} from by
        rw [huniv, Finset.erase_insert (by simp [hne])], Finset.sum_singleton] at hsum
    simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle2; omega
  · let S' : Finset ((Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) :=
      {(fun _ ↦ 0, fun _ ↦ 0), (fun _ ↦ 0, fun _ ↦ 1)}
    have hS' : (cornerHypergraph (Fin 1 → ZMod 2)).IsIndepSet (S' : Set _) := by
      rw [isIndepSet_cornerHypergraph_iff]; intro x₁ y₁ x₂ y₂ hcor
      have h1 := hcor.fst_fst_mem; have h2 := hcor.snd_fst_mem
      simp only [S', Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        at h1 h2
      rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
    have hcard : S'.card = 2 := Finset.card_pair fun h ↦
      (by decide : (0 : ZMod 2) ≠ 1) (congr_fun (congr_arg Prod.snd h) 0)
    exact hcard.symm.trans_le (DirectedHypergraph.card_le_indepNum hS')

/-- Table 1: `Q_{\mathrm{IM}}(H_{\cor, \mathbb{F}_2}^{\boxtimes 1}) = 2` (L571). -/
theorem inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_one :
    inducedMatchingNum ((cornerHypergraph (ZMod 2)).strongPow 1).adjSupport = 2 := by
  rw [inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_eq]; refine le_antisymm ?_ ?_
  · by_contra hlt; push Not at hlt
    have h3 : 3 ≤ inducedMatchingNum (cornerHypergraph (Fin 1 → ZMod 2)).adjSupport := by omega
    rw [le_inducedMatchingNum_cornerHypergraph_iff] at h3
    obtain ⟨x, y, q, hxy, hyq, _, hcond⟩ := h3
    let R (r : Fin 1 → ZMod 2) : Finset (Fin 3) := Finset.univ.filter fun α ↦ y α = r
    have hfib : ∀ r, (R r).card ≤ 2 := fun r ↦ by
      have hinj : Set.InjOn x (R r : Set _) := fun a ha b hb hx ↦
        hxy (Prod.ext hx ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
      exact (Finset.card_image_of_injOn hinj).symm ▸ (Finset.card_le_univ _).trans_eq
        (by simp [ZMod.card])
    have hcontra : ∀ r, (R r).card = 2 → False := fun r hr ↦ by
      obtain ⟨γ, hγ⟩ : ∃ γ : Fin 3, γ ∉ R r := by
        by_contra hall; push Not at hall
        have := Finset.card_le_card (fun a _ ↦ hall a : Finset.univ ⊆ R r)
        simp only [Finset.card_univ, Fintype.card_fin] at this; omega
      have hx_surj : (R r).image x = Finset.univ := Finset.eq_univ_of_card _ (by
        rw [Finset.card_image_of_injOn fun a ha b hb hx ↦
          hxy (Prod.ext hx ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)),
          hr, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num)
      have hq_surj : (R r).image q = Finset.univ := Finset.eq_univ_of_card _ (by
        rw [Finset.card_image_of_injOn fun a ha b hb hq ↦
          hyq (Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hq),
          hr, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num)
      obtain ⟨α, hα, hxα⟩ := Finset.mem_image.mp (hx_surj ▸ Finset.mem_univ (x γ))
      obtain ⟨β, hβ, hqβ⟩ := Finset.mem_image.mp (hq_surj ▸ Finset.mem_univ (q γ))
      exact hγ ((hcond α β γ ⟨hxα, (Finset.mem_filter.mp hα).2.trans
        (Finset.mem_filter.mp hβ).2.symm, hqβ⟩).2 ▸ hβ)
    have hsum : ∑ r : Fin 1 → ZMod 2, (R r).card = 3 := by
      have hbi : (Finset.univ.biUnion R) = Finset.univ := by ext α; simp [R]
      have hc : (Finset.univ : Finset (Fin 3)).card = ∑ r, (R r).card := by
        rw [← hbi, Finset.card_biUnion]
        intro r₁ _ r₂ _ hne; exact Finset.disjoint_left.mpr fun α h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      simpa using hc.symm
    have hle1 : ∀ r, (R r).card ≤ 1 := fun r ↦ by
      have := hfib r; by_contra h; exact hcontra r (by omega)
    have hle2 : ∑ r : Fin 1 → ZMod 2, (R r).card ≤ 2 :=
      (Finset.sum_le_sum fun r _ ↦ hle1 r).trans_eq (by simp [ZMod.card])
    omega
  · have h1 := indepNum_le_inducedMatchingNum (by decide : 1 ≤ 3)
      ((cornerHypergraph (ZMod 2)).strongPow 1)
    rw [indepNum_cornerHypergraph_ZMod2_strongPow_one,
      inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_eq 1] at h1
    exact h1

/-- Table 1: `\alpha(H_{\cor, \mathbb{F}_2}^{\boxtimes 2}) = 8` (L572). -/
theorem indepNum_cornerHypergraph_ZMod2_strongPow_two :
    ((cornerHypergraph (ZMod 2)).strongPow 2).indepNum = 8 := by
  rw [indepNum_cornerHypergraph_ZMod2_strongPow_eq]; refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hS⟩ :=
      (cornerHypergraph (Fin 2 → ZMod 2)).exists_isIndepSet_card_eq_indepNum (by decide)
    rw [← hScard]; rw [isIndepSet_cornerHypergraph_iff] at hS
    let slice (x : Fin 2 → ZMod 2) := Finset.univ.filter fun y : Fin 2 → ZMod 2 ↦ (x, y) ∈ S
    have hcard_sum := finset_prod_card_eq_sum_slice S
    have hle4 : ∀ x, (slice x).card ≤ 4 := fun x ↦
      (Finset.card_le_univ _).trans_eq (by simp [ZMod.card])
    by_cases hex4 : ∃ x₀, (slice x₀).card = 4
    · obtain ⟨x₀, hx₀⟩ := hex4
      have h0 : ∀ x ≠ x₀, (slice x).card = 0 := fun x hx ↦ by
        have hsum := cornerFree_slice_add_le hS hx.symm (W := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)
        simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hsum
        dsimp only [slice] at hx₀ ⊢; omega
      rw [hcard_sum, Finset.sum_eq_single x₀
          (fun x _ hx ↦ by dsimp only [slice] at h0; exact h0 x hx)
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      dsimp only [slice] at hx₀; omega
    · by_cases hex3 : ∃ x₀, (slice x₀).card = 3
      · obtain ⟨x₀, hx₀⟩ := hex3
        have hle1 : ∀ x ≠ x₀, (slice x).card ≤ 1 := fun x hx ↦
          cornerFree_slice_card_sub_one hS hx.symm (by simpa using hx₀)
        rw [hcard_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
        have hsum_rest : ∑ x ∈ Finset.univ.erase x₀, (slice x).card ≤ 3 :=
          (Finset.sum_le_sum fun x hx ↦ hle1 x (Finset.mem_erase.mp hx).1).trans_eq (by
            rw [Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
              ZMod.card, Fintype.card_fin]; norm_num)
        dsimp only [slice] at hx₀ hsum_rest; omega
      · have hle2 : ∀ x, (slice x).card ≤ 2 := fun x ↦ by
          have := hle4 x; have hne4 : (slice x).card ≠ 4 := fun h ↦ hex4 ⟨x, h⟩
          have hne3 : (slice x).card ≠ 3 := fun h ↦ hex3 ⟨x, h⟩; omega
        rw [hcard_sum]
        exact (Finset.sum_le_sum fun x _ ↦
          by dsimp only [slice] at hle2; exact hle2 x).trans_eq (by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun, ZMod.card,
              Fintype.card_fin]; norm_num)
  · let S₈ : Finset ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :=
      Finset.univ.filter fun p ↦ p.1 1 = p.2 0
    have hS8_cf : (cornerHypergraph (Fin 2 → ZMod 2)).IsIndepSet (S₈ : Set _) := by
      rw [isIndepSet_cornerHypergraph_iff]; intro x₁ y₁ x₂ y₂ hcor
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hcor.fst_fst_mem)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hcor.fst_snd_mem)).2
      have h3 := (Finset.mem_filter.mp (Finset.mem_coe.mp hcor.snd_fst_mem)).2
      dsimp only at h1 h2 h3
      have heq := congr_fun hcor.add_eq_add 0
      simp only [Pi.add_apply] at heq; rw [← h1, h2] at heq
      ext i; fin_cases i
      · exact add_right_cancel heq
      · exact h1.trans h3.symm
    have hS8_card : S₈.card = 8 := by
      have hbij : S₈.card = (Finset.univ : Finset ((Fin 2 → ZMod 2) × ZMod 2)).card := by
        refine Finset.card_bij (fun p _ ↦ (p.1, p.2 1)) (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun ⟨x, b⟩ _ ↦ ⟨(x, ![x 1, b]), ?_, by simp⟩)
        · have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
          have hfst := congr_arg Prod.fst h; have hsnd := congr_arg Prod.snd h
          dsimp only at h1 h2 hfst hsnd
          exact Prod.ext hfst
            (funext fun i ↦ by fin_cases i <;> [exact h1.symm.trans (hfst ▸ h2); exact hsnd])
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card,
        Fintype.card_fin]; norm_num
    exact hS8_card ▸ DirectedHypergraph.card_le_indepNum hS8_cf

/-- Table 1: `Q_{\mathrm{IM}}(H_{\cor, \mathbb{F}_2}^{\boxtimes 2}) = 9` (L572). -/
theorem inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_two :
    inducedMatchingNum ((cornerHypergraph (ZMod 2)).strongPow 2).adjSupport = 9 := by
  rw [inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_eq]; refine le_antisymm ?_ ?_
  · by_contra hlt; push Not at hlt
    have h10 : 10 ≤ inducedMatchingNum (cornerHypergraph (Fin 2 → ZMod 2)).adjSupport := by omega
    rw [le_inducedMatchingNum_cornerHypergraph_iff] at h10
    obtain ⟨x, y, q, hxy, hyq, hxq, hcond⟩ := h10
    let E : Finset ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) := Finset.univ.image fun α ↦ (x α, q α)
    have hEcard : E.card = 10 := by
      rw [Finset.card_image_of_injective _ hxq, Finset.card_univ, Fintype.card_fin]
    have hEcomp : (Finset.univ \ E).card = 6 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fun, ZMod.card, Fintype.card_fin, hEcard]; norm_num
    let R (r : Fin 2 → ZMod 2) : Finset (Fin 10) := Finset.univ.filter fun α ↦ y α = r
    let offDiag (r : Fin 2 → ZMod 2) : Finset ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :=
      (R r).offDiag.image fun p ↦ (x p.1, q p.2)
    have hoff_sub : ∀ r, offDiag r ⊆ Finset.univ \ E := fun r p hp ↦ by
      obtain ⟨⟨α, β⟩, hmem, rfl⟩ := Finset.mem_image.mp hp; rw [Finset.mem_offDiag] at hmem
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hE ↦ ?_⟩
      obtain ⟨γ, _, hγ⟩ := Finset.mem_image.mp hE
      exact hmem.2.2 (hcond α β γ ⟨(congr_arg Prod.fst hγ).symm,
        (Finset.mem_filter.mp hmem.1).2.trans (Finset.mem_filter.mp hmem.2.1).2.symm,
        (congr_arg Prod.snd hγ).symm⟩).1
    have hoff_card : ∀ r, (offDiag r).card = (R r).card * ((R r).card - 1) := fun r ↦ by
      have hinj : Set.InjOn (fun p : Fin 10 × Fin 10 ↦ (x p.1, q p.2))
          ((R r).offDiag : Set _) := by
        rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
        rw [Finset.mem_coe, Finset.mem_offDiag] at h1 h2
        have hf := congr_arg Prod.fst heq; have hs := congr_arg Prod.snd heq; dsimp only at hf hs
        exact Prod.ext
          (hxy (Prod.ext hf
            ((Finset.mem_filter.mp h1.1).2.trans (Finset.mem_filter.mp h2.1).2.symm)))
          (hyq (Prod.ext
            ((Finset.mem_filter.mp h1.2.1).2.trans (Finset.mem_filter.mp h2.2.1).2.symm) hs))
      rw [Finset.card_image_of_injOn hinj, Finset.offDiag_card]
      cases hc : (R r).card with | zero => simp | succ k => simp [Nat.mul_succ]
    have hle3 : ∀ r, (R r).card ≤ 3 := fun r ↦ by
      have hle6 : (R r).card * ((R r).card - 1) ≤ 6 :=
        (hoff_card r) ▸ (Finset.card_le_card (hoff_sub r)).trans_eq hEcomp
      by_contra hgt; push Not at hgt
      have : 4 * (4 - 1) ≤ (R r).card * ((R r).card - 1) :=
        Nat.mul_le_mul hgt (Nat.sub_le_sub_right hgt 1)
      omega
    have hsumR : ∑ r : Fin 2 → ZMod 2, (R r).card = 10 := by
      have hbi : (Finset.univ.biUnion R) = Finset.univ := by ext α; simp [R]
      have hc : (Finset.univ : Finset (Fin 10)).card = ∑ r, (R r).card := by
        rw [← hbi, Finset.card_biUnion]
        intro r₁ _ r₂ _ hne; exact Finset.disjoint_left.mpr fun α h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      simpa using hc.symm
    have htwo3 : ∃ r₁ r₂ : Fin 2 → ZMod 2, r₁ ≠ r₂ ∧ (R r₁).card = 3 ∧ (R r₂).card = 3 := by
      let T3 := Finset.univ.filter fun r : Fin 2 → ZMod 2 ↦ (R r).card = 3
      have hT3 : 2 ≤ T3.card := by
        by_contra hlt3; push Not at hlt3
        rcases (by omega : T3.card = 0 ∨ T3.card = 1) with h0 | h1
        · have hle2 : ∀ r, (R r).card ≤ 2 := fun r ↦ by
            have hne3 : r ∉ T3 := by rw [Finset.card_eq_zero.mp h0]; simp
            have hne : (R r).card ≠ 3 := by simpa [T3] using hne3
            have := hle3 r; omega
          have h9 : ∑ r, (R r).card ≤ 8 :=
            (Finset.sum_le_sum fun r _ ↦ hle2 r).trans_eq (by simp [ZMod.card])
          omega
        · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp h1
          have hle2 : ∀ r ∈ Finset.univ.erase r₀, (R r).card ≤ 2 := fun r hr ↦ by
            have hne3 : r ∉ T3 := by
              rw [hr₀, Finset.mem_singleton]; exact (Finset.mem_erase.mp hr).1
            have hne : (R r).card ≠ 3 := by simpa [T3] using hne3
            have := hle3 r; omega
          rw [← Finset.add_sum_erase Finset.univ (fun r ↦ (R r).card)
            (Finset.mem_univ r₀)] at hsumR
          have hr0le := hle3 r₀
          have hrest : ∑ r ∈ Finset.univ.erase r₀, (R r).card ≤ 6 :=
            (Finset.sum_le_sum hle2).trans_eq (by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num)
          omega
      obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T3.card)
      exact ⟨r₁, r₂, hne, (Finset.mem_filter.mp hr₁).2, (Finset.mem_filter.mp hr₂).2⟩
    obtain ⟨r₁, r₂, hrne, hr1, hr2⟩ := htwo3
    have heq_off : offDiag r₁ = offDiag r₂ :=
      (Finset.eq_of_subset_of_card_le (hoff_sub r₁) (by rw [hoff_card r₁, hr1, hEcomp])).trans
      (Finset.eq_of_subset_of_card_le (hoff_sub r₂) (by rw [hoff_card r₂, hr2, hEcomp])).symm
    obtain ⟨α₁, hα₁⟩ := Finset.card_pos.mp (by omega : 0 < (R r₁).card)
    obtain ⟨γ₁, hγ₁, hγ₁ne⟩ : ∃ γ₁ ∈ R r₁, γ₁ ≠ α₁ := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (R r₁).card)
      by_cases ha1 : a = α₁
      · exact ⟨b, hb, fun h ↦ hab (ha1.trans h.symm)⟩
      · exact ⟨a, ha, ha1⟩
    have hp1 : (x α₁, q γ₁) ∈ offDiag r₁ := Finset.mem_image.mpr
      ⟨(α₁, γ₁), Finset.mem_offDiag.mpr ⟨hα₁, hγ₁, hγ₁ne.symm⟩, rfl⟩
    obtain ⟨⟨α₂, _⟩, hm1, heq_x⟩ := Finset.mem_image.mp (heq_off ▸ hp1)
    have hα₂ : α₂ ∈ R r₂ := (Finset.mem_offDiag.mp hm1).1
    have hp2 : (x γ₁, q α₁) ∈ offDiag r₁ := Finset.mem_image.mpr
      ⟨(γ₁, α₁), Finset.mem_offDiag.mpr ⟨hγ₁, hα₁, hγ₁ne⟩, rfl⟩
    obtain ⟨⟨_, β₂⟩, hm2, heq_q⟩ := Finset.mem_image.mp (heq_off ▸ hp2)
    have hβ₂ : β₂ ∈ R r₂ := (Finset.mem_offDiag.mp hm2).2.1
    have hfst : x α₂ = x α₁ := congr_arg Prod.fst heq_x
    have hsnd : q β₂ = q α₁ := congr_arg Prod.snd heq_q
    by_cases hαβ₂ : α₂ = β₂
    · have h12 : α₁ = α₂ := hxq (Prod.ext hfst.symm (hαβ₂ ▸ hsnd.symm))
      exact hrne ((Finset.mem_filter.mp hα₁).2.symm.trans (h12 ▸ (Finset.mem_filter.mp hα₂).2))
    · have hbad : (x α₁, q α₁) ∈ offDiag r₂ := Finset.mem_image.mpr ⟨(α₂, β₂),
        Finset.mem_offDiag.mpr ⟨hα₂, hβ₂, hαβ₂⟩, Prod.ext hfst hsnd⟩
      exact (Finset.mem_sdiff.mp (hoff_sub r₂ hbad)).2
        (Finset.mem_image.mpr ⟨α₁, Finset.mem_univ _, rfl⟩)
  · rw [le_inducedMatchingNum_cornerHypergraph_iff]
    let e2 : Fin 4 ≃ (Fin 2 → ZMod 2) :=
      { toFun := fun i ↦ ![((i.val / 2 : ℕ) : ZMod 2), ((i.val % 2 : ℕ) : ZMod 2)]
        invFun := fun v ↦ ⟨2 * (v 0).val + (v 1).val, by
          have h0 := ZMod.val_lt (v 0); have h1 := ZMod.val_lt (v 1); omega⟩
        left_inv := fun i ↦ by fin_cases i <;> decide
        right_inv := fun v ↦ by
          have h : ∀ u : Fin 2 → ZMod 2,
              ![(((2 * (u 0).val + (u 1).val) / 2 : ℕ) : ZMod 2),
                (((2 * (u 0).val + (u 1).val) % 2 : ℕ) : ZMod 2)] = u := by decide
          exact h v }
    let x4 : Fin 9 → Fin 4 := ![1, 2, 3, 0, 2, 0, 3, 0, 1]
    let y4 : Fin 9 → Fin 4 := ![0, 0, 0, 1, 1, 2, 2, 3, 3]
    let q4 : Fin 9 → Fin 4 := ![1, 2, 3, 1, 0, 2, 0, 3, 0]
    exact ⟨fun α ↦ e2 (x4 α), fun α ↦ e2 (y4 α), fun α ↦ e2 (q4 α),
      cornerMatching_lift e2 x4 y4 q4 (by decide) (by decide) (by decide) (by decide)⟩

/-- Strict separation `\alpha(H_{\cor, \mathbb{F}_2}^{\boxtimes 2}) <
Q_{\mathrm{IM}}(H_{\cor, \mathbb{F}_2}^{\boxtimes 2})` (`8 < 9`, Table 1). -/
theorem indepNum_lt_inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_two :
    ((cornerHypergraph (ZMod 2)).strongPow 2).indepNum <
      inducedMatchingNum ((cornerHypergraph (ZMod 2)).strongPow 2).adjSupport := by
  rw [indepNum_cornerHypergraph_ZMod2_strongPow_two,
    inducedMatchingNum_cornerHypergraph_ZMod2_strongPow_two]; omega

end Papers.arxiv_2111_08262

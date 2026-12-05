module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ujjwal Kumar Mishra, Kalpana Mahalingam,
   Rama Raghavan, "Generalized Linear One-Way Jumping Finite Automata", arXiv:2106.02937,
   https://arxiv.org/abs/2106.02937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02937.Defs
import Cslib.Computability.Languages.RegularLanguage
import Papers.arxiv_2106_02937.Reversal
import Papers.arxiv_2106_02937.DyckExamples
import Papers.arxiv_2106_02937.NonMembership
import Papers.arxiv_2106_02937.DyckCNonMembership
import Papers.arxiv_2106_02937.ContextFree

/-!
# Closure Properties of `GRLOWJ` and `GLLOWJ` (Section 7)

Formalizes the Section 7 closure results (`main.tex:450-493`) of `arXiv:2106.02937`:
- **Section 7 Proposition** (`main.tex:478-493`): `GRLOWJ` is not closed under intersection
  (`grlowj_not_closed_inter`), concatenation (`grlowj_not_closed_mul`), or reversal
  (`grlowj_not_closed_reverse`), combined in `grlowj_closure_properties`.
- **Section 7 `GLLOWJ` counterparts** (`main.tex:451`): `gllowj_not_closed_inter`,
  `gllowj_not_closed_mul`, `gllowj_not_closed_reverse`, and `gllowj_closure_properties`.
-/

public section

namespace Papers.arxiv_2106_02937

/-! ### Auxiliary Star and Reversal Identities -/

private lemma mem_kstar_singleton_iff {α : Type*} {sym : α} {w : List α} :
    w ∈ KStar.kstar ({[sym]} : Language α) ↔ ∃ n : ℕ, w = List.replicate n sym := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨L.length, ?_⟩
    induction L with
    | nil => rfl
    | cons x xs ih =>
      have hx : x = [sym] := hL x (by simp)
      have hxs : xs.flatten = List.replicate xs.length sym :=
        ih (fun y hy ↦ hL y (by simp [hy]))
      simp [hx, hxs, List.replicate_succ]
  · rintro ⟨n, rfl⟩
    refine ⟨List.replicate n [sym], ?_, ?_⟩
    · induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.singleton_append, ih]
    · intro x hx
      exact List.eq_of_mem_replicate hx

private lemma astar_bstar_inter_dyckLang :
    (KStar.kstar ({[.a]} : Language Alpha2) * KStar.kstar ({[.b]} : Language Alpha2)) ⊓
      dyckLang = anbnLang := by
  ext w
  change (w ∈ KStar.kstar ({[.a]} : Language Alpha2) * KStar.kstar ({[.b]} : Language Alpha2) ∧
    w ∈ dyckLang) ↔ w ∈ anbnLang
  simp only [Language.mem_mul, mem_kstar_singleton_iff, mem_anbnLang_iff]
  constructor
  · rintro ⟨⟨x, ⟨m, rfl⟩, y, ⟨n, rfl⟩, rfl⟩, hdyck⟩
    rw [mem_dyckLang_iff] at hdyck
    have hcnt := hdyck.1
    have hba : (List.replicate n Alpha2.b).count .a = 0 := by simp [List.count_replicate]
    have hab : (List.replicate m Alpha2.a).count .b = 0 := by simp [List.count_replicate]
    simp only [List.count_append, List.count_replicate_self, hba, hab, add_zero, zero_add] at hcnt
    exact ⟨m, by rw [hcnt]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨⟨List.replicate n .a, ⟨n, rfl⟩, List.replicate n .b, ⟨n, rfl⟩, rfl⟩,
      replicate_a_b_mem_dyckLang n⟩

private lemma reverse_cDyck_eq_map_swapAB_dyckC :
    (({[.c]} : Language Alpha3) * dyckLang3).reverse = Language.map Alpha3.swapAB dyckC := by
  have hswapAB_a : Alpha3.swapAB .a = .b := rfl
  have hswapAB_b : Alpha3.swapAB .b = .a := rfl
  have hswapAB_c : Alpha3.swapAB .c = .c := rfl
  have hswap2_a : Alpha2.swap .a = .b := rfl
  have hswap2_b : Alpha2.swap .b = .a := rfl
  have hto_a : Alpha2.toAlpha3 .a = .a := rfl
  have hto_b : Alpha2.toAlpha3 .b = .b := rfl
  have hswap_to : ∀ u : List Alpha2,
      (u.map Alpha2.toAlpha3).map Alpha3.swapAB = (u.map Alpha2.swap).map Alpha2.toAlpha3 := by
    intro u
    induction u with
    | nil => rfl
    | cons d ds ih =>
      cases d with
      | a => simp [List.map_cons, hto_a, hto_b, hswapAB_a, hswap2_a, ih]
      | b => simp [List.map_cons, hto_a, hto_b, hswapAB_b, hswap2_b, ih]
  ext w
  rw [Language.mem_reverse, Language.mem_mul]
  change (∃ x ∈ ({[.c]} : Language Alpha3), ∃ y ∈ dyckLang3, x ++ y = w.reverse) ↔
    ∃ v ∈ dyckC, v.map Alpha3.swapAB = w
  constructor
  · rintro ⟨x, hx, y, hy, heq⟩
    have hx' : x = [.c] := hx
    subst hx'
    rw [mem_dyckLang3_iff] at hy
    rcases hy with ⟨u, hu, rfl⟩
    let u' := (u.map Alpha2.swap).reverse
    have hu' : u' ∈ dyckLang := (dyckLang_swap_reverse_iff u).mp hu
    refine ⟨u'.map Alpha2.toAlpha3 ++ [.c], mem_dyckC_iff.mpr ⟨u', hu', rfl⟩, ?_⟩
    have hrev := congr_arg List.reverse heq
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.reverse_reverse] at hrev
    rw [← hrev]
    simp only [u', List.map_append, List.map_cons, List.map_nil, hswapAB_c,
      List.map_reverse, List.map_map]
    congr 1
    apply congr_arg List.reverse
    apply List.map_congr_left
    intro d _
    cases d <;> rfl
  · rintro ⟨v, hv, rfl⟩
    rw [mem_dyckC_iff] at hv
    rcases hv with ⟨u, hu, rfl⟩
    let u' := (u.map Alpha2.swap).reverse
    have hu' : u' ∈ dyckLang := (dyckLang_swap_reverse_iff u).mp hu
    refine ⟨[.c], rfl, u'.map Alpha2.toAlpha3, mem_dyckLang3_iff.mpr ⟨u', hu', rfl⟩, ?_⟩
    simp only [u', List.map_append, List.map_cons, List.map_nil, hswapAB_c, hswap_to,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_reverse]

/-! ### Section 7 Proposition (`main.tex:478-493`): Non-Closure of `GRLOWJ` -/

/-- **Section 7 Proposition (1) (`main.tex:481, 487`)**: `GRLOWJ` is not closed under
intersection. -/
theorem grlowj_not_closed_inter :
    ∃ L₁ L₂ : Language Alpha2, IsGRLOWJ L₁ ∧ IsGRLOWJ L₂ ∧ ¬ IsGRLOWJ (L₁ ⊓ L₂) := by
  let L₁ : Language Alpha2 :=
    KStar.kstar ({[.a]} : Language Alpha2) * KStar.kstar ({[.b]} : Language Alpha2)
  have hreg : L₁.IsRegular :=
    Cslib.Language.IsRegular.mul
      (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char Alpha2.a))
      (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char Alpha2.b))
  refine ⟨L₁, dyckLang, isGRLOWJ_of_isRegular hreg, isGRLOWJ_dyckLang, ?_⟩
  rw [astar_bstar_inter_dyckLang]
  exact not_isGRLOWJ_anbnLang

/-- **Section 7 Proposition (2) (`main.tex:482, 489`)**: `GRLOWJ` is not closed under
concatenation. -/
theorem grlowj_not_closed_mul :
    ∃ L₁ L₂ : Language Alpha3, IsGRLOWJ L₁ ∧ IsGRLOWJ L₂ ∧ ¬ IsGRLOWJ (L₁ * L₂) := by
  have hc_reg : ({[.c]} : Language Alpha3).IsRegular := Cslib.Language.IsRegular.char Alpha3.c
  have heq : dyckLang3 * ({[.c]} : Language Alpha3) = dyckC := by
    ext w
    rw [Language.mem_mul, mem_dyckC_iff]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [mem_dyckLang3_iff] at hu
      rcases hu with ⟨t, ht, rfl⟩
      have hv' : v = [.c] := hv
      subst hv'
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.map Alpha2.toAlpha3, mem_dyckLang3_iff.mpr ⟨t, ht, rfl⟩, [.c], rfl, rfl⟩
  refine ⟨dyckLang3, {[.c]}, isGRLOWJ_dyckLang3, isGRLOWJ_of_isRegular hc_reg, ?_⟩
  rw [heq]
  exact not_isGRLOWJ_dyckC

/-- **Section 7 Proposition (3) (`main.tex:483, 491`)**: `GRLOWJ` is not closed under
reversal. -/
theorem grlowj_not_closed_reverse :
    ∃ L : Language Alpha3, IsGRLOWJ L ∧ ¬ IsGRLOWJ L.reverse := by
  refine ⟨{[.c]} * dyckLang3, isGRLOWJ_cDyck, ?_⟩
  intro hrev
  rw [reverse_cDyck_eq_map_swapAB_dyckC] at hrev
  have hmap : IsGRLOWJ (Language.map Alpha3.swapAB (Language.map Alpha3.swapAB dyckC)) :=
    hrev.mapEquiv Alpha3.swapAB
  have heq : Language.map Alpha3.swapAB (Language.map Alpha3.swapAB dyckC) = dyckC := by
    ext w
    change (∃ u, (∃ v ∈ dyckC, v.map Alpha3.swapAB = u) ∧ u.map Alpha3.swapAB = w) ↔ w ∈ dyckC
    have hinv : ∀ l : List Alpha3, (l.map Alpha3.swapAB).map Alpha3.swapAB = l := by
      have ha : Alpha3.swapAB .a = .b := rfl
      have hb : Alpha3.swapAB .b = .a := rfl
      have hc : Alpha3.swapAB .c = .c := rfl
      intro l
      induction l with
      | nil => rfl
      | cons d ds ih =>
        cases d with
        | a => simp [List.map_cons, ha, hb, ih]
        | b => simp [List.map_cons, ha, hb, ih]
        | c => simp [List.map_cons, hc, ih]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rwa [hinv]
    · intro hw
      exact ⟨w.map Alpha3.swapAB, ⟨w, hw, rfl⟩, hinv w⟩
  rw [heq] at hmap
  exact not_isGRLOWJ_dyckC hmap

/-- **Section 7 Proposition (`main.tex:478-493`)**: `GRLOWJ` is not closed under intersection,
concatenation, or reversal. -/
theorem grlowj_closure_properties :
    (∃ L₁ L₂ : Language Alpha2, IsGRLOWJ L₁ ∧ IsGRLOWJ L₂ ∧ ¬ IsGRLOWJ (L₁ ⊓ L₂)) ∧
    (∃ L₁ L₂ : Language Alpha3, IsGRLOWJ L₁ ∧ IsGRLOWJ L₂ ∧ ¬ IsGRLOWJ (L₁ * L₂)) ∧
    (∃ L : Language Alpha3, IsGRLOWJ L ∧ ¬ IsGRLOWJ L.reverse) :=
  ⟨grlowj_not_closed_inter, grlowj_not_closed_mul, grlowj_not_closed_reverse⟩

/-! ### Section 7 `GLLOWJ` Counterparts (`main.tex:451`) -/

/-- **Section 7 (`main.tex:451`)**: `GLLOWJ` is not closed under intersection. -/
theorem gllowj_not_closed_inter :
    ∃ L₁ L₂ : Language Alpha2, IsGLLOWJ L₁ ∧ IsGLLOWJ L₂ ∧ ¬ IsGLLOWJ (L₁ ⊓ L₂) := by
  rcases grlowj_not_closed_inter with ⟨L₁, L₂, h₁, h₂, hni⟩
  refine ⟨L₁.reverse, L₂.reverse,
    (isGRLOWJ_iff_reverse_isGLLOWJ _).mp h₁, (isGRLOWJ_iff_reverse_isGLLOWJ _).mp h₂, ?_⟩
  intro h
  have hrev : (L₁.reverse ⊓ L₂.reverse).reverse = L₁ ⊓ L₂ := by
    ext w; simp [Language.mem_reverse]
  have hgrl : IsGRLOWJ (L₁ ⊓ L₂) := by
    rw [← hrev]
    exact (isGLLOWJ_iff_reverse_isGRLOWJ _).mp h
  exact hni hgrl

/-- **Section 7 (`main.tex:451`)**: `GLLOWJ` is not closed under concatenation. -/
theorem gllowj_not_closed_mul :
    ∃ L₁ L₂ : Language Alpha3, IsGLLOWJ L₁ ∧ IsGLLOWJ L₂ ∧ ¬ IsGLLOWJ (L₁ * L₂) := by
  rcases grlowj_not_closed_mul with ⟨L₁, L₂, h₁, h₂, hnm⟩
  refine ⟨L₂.reverse, L₁.reverse,
    (isGRLOWJ_iff_reverse_isGLLOWJ _).mp h₂, (isGRLOWJ_iff_reverse_isGLLOWJ _).mp h₁, ?_⟩
  intro h
  have hrev : (L₂.reverse * L₁.reverse).reverse = L₁ * L₂ := by
    ext w
    simp only [Language.mem_reverse, Language.mem_mul]
    constructor
    · rintro ⟨x, hx, y, hy, heq⟩
      refine ⟨y.reverse, hy, x.reverse, hx, ?_⟩
      simpa using congr_arg List.reverse heq
    · rintro ⟨x, hx, y, hy, heq⟩
      refine ⟨y.reverse, by simpa using hy, x.reverse, by simpa using hx, ?_⟩
      simpa using congr_arg List.reverse heq
  have hgrl : IsGRLOWJ (L₁ * L₂) := by
    rw [← hrev]
    exact (isGLLOWJ_iff_reverse_isGRLOWJ _).mp h
  exact hnm hgrl

/-- **Section 7 (`main.tex:451`)**: `GLLOWJ` is not closed under reversal. -/
theorem gllowj_not_closed_reverse :
    ∃ L : Language Alpha3, IsGLLOWJ L ∧ ¬ IsGLLOWJ L.reverse := by
  rcases grlowj_not_closed_reverse with ⟨L, hL, hnr⟩
  refine ⟨L.reverse, (isGRLOWJ_iff_reverse_isGLLOWJ _).mp hL, ?_⟩
  intro h
  have hrev : IsGRLOWJ L.reverse := by
    have := (isGLLOWJ_iff_reverse_isGRLOWJ _).mp h
    simpa [Language.reverse_reverse] using this
  exact hnr hrev

/-- **Section 7 (`main.tex:451`)**: `GLLOWJ` is not closed under intersection, concatenation,
or reversal. -/
theorem gllowj_closure_properties :
    (∃ L₁ L₂ : Language Alpha2, IsGLLOWJ L₁ ∧ IsGLLOWJ L₂ ∧ ¬ IsGLLOWJ (L₁ ⊓ L₂)) ∧
    (∃ L₁ L₂ : Language Alpha3, IsGLLOWJ L₁ ∧ IsGLLOWJ L₂ ∧ ¬ IsGLLOWJ (L₁ * L₂)) ∧
    (∃ L : Language Alpha3, IsGLLOWJ L ∧ ¬ IsGLLOWJ L.reverse) :=
  ⟨gllowj_not_closed_inter, gllowj_not_closed_mul, gllowj_not_closed_reverse⟩

end Papers.arxiv_2106_02937

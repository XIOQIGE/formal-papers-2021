module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Ting Keshia Yap, David Wehlau, Imed
   Zaguia, "Permutations Avoiding Certain Partially-ordered Patterns", arXiv:2101.12061 (v1),
   https://arxiv.org/abs/2101.12061, DOI: https://doi.org/10.37236/10206.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12061.FibonacciSimplesDefs

/-!
# Simple Permutations Avoiding 2413, 3412, and 3421: Recursive Maps

Subsection 6.2 (`\label{fib:f-A}`--`\label{fib:g-C}`) recursive maps from Section 6 of Yap,
Wehlau, and Zaguia, *Permutations Avoiding Certain Partially-ordered Patterns*
(`arXiv:2101.12061v1`), developed under standard Lean axioms:

- **Expansion and reduction maps**: `fibMapFA`, `fibMapFB`, `fibMapFC`, `fibMapGA`, `fibMapGB`,
  `fibMapGC`, explicit coordinate formulas (`val_perm_fibMap*`), and `PatternPerm.subperm`
  reduction identities (`fibMapG*_eq_subperm`).
- **Mutual-inverse identities**: `fibMapGA_fibMapFA`, `fibMapGB_fibMapFB`, `fibMapGC_fibMapFC`,
  `fibMapFA_fibMapGA`, `fibMapFB_fibMapGB`, and `fibMapFC_fibMapGC`.
- **Avoidance and simplicity criteria**: `avoids_of_embedding_avoid_tail`,
  `isSimplePerm_of_pin_zero_one`, `isSimplePerm_of_pin_gAB`, and `isSimplePerm_of_pin_gC`.
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm

/-! ### Subsection 6.2: Recursive maps $f_A, f_B, f_C$ and $g_A, g_B, g_C$ -/

lemma not_nontrivial_interval_of_shift {π σ : PatternPerm} (hsimp : π.IsSimplePerm)
    {a b : Fin σ.size} (hab : a < b) (a' : ℕ) (hb' : a' + (b.val - a.val) < π.size)
    (subVal : ℤ)
    (hval : ∀ r ≤ b.val - a.val,
      (permValAt σ (a.val + r) : ℤ) = (permValAt π (a' + r) : ℤ) + subVal)
    (hint : σ.IsInterval a b)
    (hne : ¬ (a' = 0 ∧ a' + (b.val - a.val) + 1 = π.size)) : False := by
  have hab' : a.val < b.val := hab
  let ia : Fin π.size := ⟨a', by omega⟩
  let ib : Fin π.size := ⟨a' + (b.val - a.val), hb'⟩
  have hiab : ia < ib := Fin.lt_def.mpr (by dsimp [ia, ib]; omega)
  rcases (isInterval_iff_exists_nat_span σ a b).mp hint with ⟨_, c, hspan⟩
  have hsp0 := span_mem_valAt hspan a.val a.isLt le_rfl (by omega)
  have h0 := hval 0 (Nat.zero_le _)
  refine not_nontrivial_interval hsimp (isInterval_of_nat_bounds hiab.le (c - subVal).toNat
    fun j hj1 hj2 ↦ ?_) hiab hne
  have hj_lo : ia.val ≤ j.val := hj1; have hj_hi : j.val ≤ ib.val := hj2
  have hia : ia.val = a' := rfl
  have hib : ib.val = a' + (b.val - a.val) := rfl
  have hsh := hval (j.val - ia.val) (by omega)
  have hjv : (π.perm j).val = permValAt π (a' + (j.val - ia.val)) := by
    rw [val_perm_eq_permValAt]; exact permValAt_congr (by omega)
  have hsp := span_mem_valAt hspan (a.val + (j.val - ia.val))
    (by have := b.isLt; omega) (by omega) (by omega)
  omega

lemma not_quad_of_mem_img {π σ : PatternPerm} (e : PatternEmbedding π σ)
    (hav : π.AvoidsFinset fibBasis) {i j k l : Fin σ.size}
    (hi : i ∈ e.img) (hj : j ∈ e.img) (hk : k ∈ e.img) (hl : l ∈ e.img)
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    ¬ (σ.perm k < σ.perm i ∧ σ.perm i < σ.perm j ∧ σ.perm l < σ.perm j) := by
  rcases PatternEmbedding.mem_img.mp hi with ⟨i', rfl⟩
  rcases PatternEmbedding.mem_img.mp hj with ⟨j', rfl⟩
  rcases PatternEmbedding.mem_img.mp hk with ⟨k', rfl⟩
  rcases PatternEmbedding.mem_img.mp hl with ⟨l', rfl⟩
  rintro ⟨hki, hij_v, hlj⟩
  exact (avoidsFinset_fibBasis_iff_quad π).mp hav i' j' k' l'
    (e.toOrderEmbedding.lt_iff_lt.mp hij) (e.toOrderEmbedding.lt_iff_lt.mp hjk)
    (e.toOrderEmbedding.lt_iff_lt.mp hkl)
    ⟨(e.perm_apply_lt_iff k' i').mp hki, (e.perm_apply_lt_iff i' j').mp hij_v,
     (e.perm_apply_lt_iff l' j').mp hlj⟩

private def faFun (π : PatternPerm) (x : Fin (π.size + 2)) : Fin (π.size + 2) :=
  if h0 : x.val = 0 then ⟨π.size, by omega⟩
  else if h1 : x.val = 1 then ⟨0, by omega⟩
  else if (π.perm ⟨x.val - 2, by have := x.isLt; omega⟩).val = π.size - 1 then
    ⟨π.size + 1, by omega⟩
  else ⟨(π.perm ⟨x.val - 2, by have := x.isLt; omega⟩).val + 1,
    by have := (π.perm ⟨x.val - 2, by have := x.isLt; omega⟩).isLt; omega⟩

private lemma faFun_injective (π : PatternPerm) : Function.Injective (faFun π) := by
  intro x y hxy; have hv := congrArg Fin.val hxy; dsimp only [faFun] at hv
  have := π.size_pos; have := x.isLt; have := y.isLt
  split_ifs at hv <;> dsimp only at hv <;>
    have hx := (π.perm ⟨x.val - 2, by omega⟩).isLt <;>
    have hy := (π.perm ⟨y.val - 2, by omega⟩).isLt <;> first
    | exact Fin.ext (by omega) | omega
    | (have h := congrArg Fin.val (π.perm.injective (Fin.ext (by omega :
        (π.perm ⟨x.val - 2, by omega⟩).val = (π.perm ⟨y.val - 2, by omega⟩).val)))
       dsimp at h; exact Fin.ext (by omega))

/-- The recursive expansion map $f_A : S_m \to S_{m+2}$, which on $Av_{n-2}^S(P)$ produces
$(n - 1) \, 1 \, (\pi_1 + 1) \cdots (\pi_{n-3} + 2) \, (\pi_{n-2} + 1)$. -/
def fibMapFA (π : PatternPerm) : PatternPerm := ofTuple (by omega) (faFun π) (faFun_injective π)

@[simp, grind =] theorem size_fibMapFA (π : PatternPerm) : (fibMapFA π).size = π.size + 2 := by rfl

/-- Pointwise coordinate formula for `fibMapFA`. -/
theorem val_perm_fibMapFA (π : PatternPerm) (x : Fin (fibMapFA π).size) :
    ((fibMapFA π).perm x).val =
      if h0 : x.val = 0 then π.size
      else if h1 : x.val = 1 then 0
      else if (π.perm ⟨x.val - 2, by have := x.isLt.trans_eq (size_fibMapFA π); omega⟩).val =
          π.size - 1 then π.size + 1
      else (π.perm ⟨x.val - 2, by have := x.isLt.trans_eq (size_fibMapFA π); omega⟩).val + 1 :=
  (val_perm_ofTuple_fin _ _ x).trans (by dsimp [faFun]; split_ifs <;> rfl)

/-- Explicit coordinate formula for `fibMapFA` on $Av_{n-2}^S(P)$ ($n \ge 6$). -/
theorem val_perm_fibMapFA_of_mem_fibSimples {n : ℕ} (hn : 6 ≤ n) {π : PatternPerm}
    (hπ : π ∈ fibSimples (n - 2)) :
    ∃ hsz : (fibMapFA π).size = n,
      ((fibMapFA π).perm ⟨0, hsz ▸ by omega⟩).val = n - 2 ∧
      ((fibMapFA π).perm ⟨1, hsz ▸ by omega⟩).val = 0 ∧
      ((fibMapFA π).perm ⟨n - 2, hsz ▸ by omega⟩).val =
        (π.perm ⟨n - 4, by rw [(mem_fibSimples.mp hπ).1]; omega⟩).val + 2 ∧
      ∀ (r : ℕ) (hr : r < n - 2), r ≠ n - 4 →
        ((fibMapFA π).perm ⟨r + 2, hsz ▸ by omega⟩).val =
          (π.perm ⟨r, (mem_fibSimples.mp hπ).1 ▸ hr⟩).val + 1 := by
  have hπsz := (mem_fibSimples.mp hπ).1
  have hk := fibSimples_valAt_sub_two (by omega) hπ
  rw [show n - 2 - 2 = n - 4 by omega, show n - 2 - 1 = n - 3 by omega] at hk
  refine ⟨by simp [hπsz]; omega, ?_, ?_, ?_, fun r hr hr_ne ↦ ?_⟩
  · rw [val_perm_fibMapFA]; simp [hπsz]
  · rw [val_perm_fibMapFA]; simp
  · rw [val_perm_fibMapFA]; simp only [val_perm_eq_permValAt]
    have hlt := permValAt_lt_of_sz hπsz (show n - 4 < n - 2 by omega)
    split_ifs <;> simp only [hπsz, show n - 2 - 2 = n - 4 by omega] at * <;> omega
  · rw [val_perm_fibMapFA]; simp only [val_perm_eq_permValAt]
    have hne := permValAt_ne_of_sz hπsz hr (show n - 4 < n - 2 by omega) hr_ne
    split_ifs <;> simp only [hπsz, show r + 2 - 2 = r by omega] at * <;> omega

private def fbFun (π : PatternPerm) (x : Fin (π.size + 2)) : Fin (π.size + 2) :=
  if x.val = 0 then ⟨π.size, by omega⟩
  else if hm : x.val < π.size then
    ⟨(π.perm ⟨x.val - 1, by omega⟩).val, by have := (π.perm ⟨x.val - 1, by omega⟩).isLt; omega⟩
  else if x.val = π.size then ⟨π.size + 1, by omega⟩
  else ⟨(π.perm ⟨π.size - 1, by have := π.size_pos; omega⟩).val,
    by have := (π.perm ⟨π.size - 1, by have := π.size_pos; omega⟩).isLt; omega⟩

private lemma fbFun_injective (π : PatternPerm) : Function.Injective (fbFun π) := by
  intro x y hxy; have hv := congrArg Fin.val hxy; dsimp only [fbFun] at hv
  have := π.size_pos; have := x.isLt; have := y.isLt
  split_ifs at hv <;> dsimp only at hv <;> first
    | exact Fin.ext (by omega)
    | (have h := congrArg Fin.val (π.perm.injective (Fin.ext hv))
       dsimp at h; exact Fin.ext (by omega))

/-- The recursive expansion map $f_B : S_m \to S_{m+2}$ sending $\pi_1 \cdots \pi_m$ to
$(m + 1) \, \pi_1 \cdots \pi_{m-1} \, (m + 2) \, \pi_m$. -/
def fibMapFB (π : PatternPerm) : PatternPerm := ofTuple (by omega) (fbFun π) (fbFun_injective π)

@[simp, grind =] theorem size_fibMapFB (π : PatternPerm) : (fibMapFB π).size = π.size + 2 := by rfl

/-- Pointwise coordinate formula for `fibMapFB`. -/
theorem val_perm_fibMapFB (π : PatternPerm) (x : Fin (fibMapFB π).size) :
    ((fibMapFB π).perm x).val =
      if h0 : x.val = 0 then π.size
      else if hm : x.val < π.size then (π.perm ⟨x.val - 1, by omega⟩).val
      else if x.val = π.size then π.size + 1
      else (π.perm ⟨π.size - 1, by have := π.size_pos; omega⟩).val :=
  (val_perm_ofTuple_fin _ _ x).trans (by dsimp [fbFun]; split_ifs <;> rfl)

/-- Explicit coordinate formula for `fibMapFB` on permutations of size $n - 2$ ($n \ge 6$). -/
theorem val_perm_fibMapFB_of_size {n : ℕ} (hn : 6 ≤ n) {π : PatternPerm} (hπsz : π.size = n - 2) :
    ∃ hsz : (fibMapFB π).size = n,
      ((fibMapFB π).perm ⟨0, hsz ▸ by omega⟩).val = n - 2 ∧
      (∀ (r : ℕ) (_ : r < n - 3),
        ((fibMapFB π).perm ⟨r + 1, hsz ▸ by omega⟩).val = (π.perm ⟨r, by omega⟩).val) ∧
      ((fibMapFB π).perm ⟨n - 2, hsz ▸ by omega⟩).val = n - 1 ∧
      ((fibMapFB π).perm ⟨n - 1, hsz ▸ by omega⟩).val = (π.perm ⟨n - 3, by omega⟩).val := by
  refine ⟨by simp [hπsz]; omega, ?_, fun r hr ↦ ?_, ?_, ?_⟩
  · rw [val_perm_fibMapFB]; simp [hπsz]
  · rw [val_perm_fibMapFB]; simp only [val_perm_eq_permValAt, hπsz]; dsimp; split_ifs <;> omega
  · rw [val_perm_fibMapFB]; dsimp; split_ifs <;> omega
  · rw [val_perm_fibMapFB]; simp only [val_perm_eq_permValAt, hπsz]; dsimp
    split_ifs <;> first | omega | exact permValAt_congr (by omega)

private def fcFun (π : PatternPerm) (x : Fin (π.size + 1)) : Fin (π.size + 1) :=
  if h0 : x.val = 0 then
    ⟨(π.perm ⟨0, π.size_pos⟩).val + 1, by have := (π.perm ⟨0, π.size_pos⟩).isLt; omega⟩
  else if h1 : x.val = 1 then ⟨0, by omega⟩
  else ⟨(π.perm ⟨x.val - 1, by have := x.isLt; omega⟩).val + 1,
    by have := (π.perm ⟨x.val - 1, by have := x.isLt; omega⟩).isLt; omega⟩

private lemma fcFun_injective (π : PatternPerm) : Function.Injective (fcFun π) := by
  intro x y hxy; have hv := congrArg Fin.val hxy; dsimp only [fcFun] at hv
  have := π.size_pos; have := x.isLt; have := y.isLt
  have := (π.perm ⟨0, π.size_pos⟩).isLt
  split_ifs at hv <;> dsimp only at hv <;>
    have hx := (π.perm ⟨x.val - 1, by omega⟩).isLt <;>
    have hy := (π.perm ⟨y.val - 1, by omega⟩).isLt <;> first
    | exact Fin.ext (by omega)
    | omega
    | (have h := congrArg Fin.val (π.perm.injective (Fin.ext (by omega :
        (π.perm ⟨0, π.size_pos⟩).val = (π.perm ⟨y.val - 1, by omega⟩).val))); dsimp at h; omega)
    | (have h := congrArg Fin.val (π.perm.injective (Fin.ext (by omega :
        (π.perm ⟨x.val - 1, by omega⟩).val = (π.perm ⟨0, π.size_pos⟩).val))); dsimp at h; omega)
    | (have h := congrArg Fin.val (π.perm.injective (Fin.ext (by omega :
        (π.perm ⟨x.val - 1, by omega⟩).val = (π.perm ⟨y.val - 1, by omega⟩).val)))
       dsimp at h; exact Fin.ext (by omega))

/-- The recursive expansion map $f_C : S_m \to S_{m+1}$ sending $\pi_1 \cdots \pi_m$ to
$(\pi_1 + 1) \, 1 \, (\pi_2 + 1) \cdots (\pi_m + 1)$. -/
def fibMapFC (π : PatternPerm) : PatternPerm := ofTuple (by omega) (fcFun π) (fcFun_injective π)

@[simp, grind =] theorem size_fibMapFC (π : PatternPerm) : (fibMapFC π).size = π.size + 1 := by rfl

/-- Pointwise coordinate formula for `fibMapFC`. -/
theorem val_perm_fibMapFC (π : PatternPerm) (x : Fin (fibMapFC π).size) :
    ((fibMapFC π).perm x).val =
      if h0 : x.val = 0 then (π.perm ⟨0, π.size_pos⟩).val + 1
      else if h1 : x.val = 1 then 0
      else (π.perm ⟨x.val - 1, by have := x.isLt.trans_eq (size_fibMapFC π); omega⟩).val + 1 :=
  (val_perm_ofTuple_fin _ _ x).trans (by dsimp [fcFun]; split_ifs <;> rfl)

/-- Explicit coordinate formula for `fibMapFC` on permutations of size $n - 1$ ($n \ge 6$). -/
theorem val_perm_fibMapFC_of_size {n : ℕ} (hn : 6 ≤ n) {π : PatternPerm} (hπsz : π.size = n - 1) :
    ∃ hsz : (fibMapFC π).size = n,
      ((fibMapFC π).perm ⟨0, hsz ▸ by omega⟩).val = (π.perm ⟨0, by omega⟩).val + 1 ∧
      ((fibMapFC π).perm ⟨1, hsz ▸ by omega⟩).val = 0 ∧
      ∀ (r : ℕ) (_ : 1 ≤ r) (_ : r < n - 1),
        ((fibMapFC π).perm ⟨r + 1, hsz ▸ by omega⟩).val = (π.perm ⟨r, by omega⟩).val + 1 := by
  refine ⟨by simp [hπsz]; omega, ?_, ?_, fun r hr1 hr2 ↦ ?_⟩
  · rw [val_perm_fibMapFC]; simp
  · rw [val_perm_fibMapFC]; simp
  · rw [val_perm_fibMapFC]; simp only [val_perm_eq_permValAt]; dsimp; split_ifs <;> omega

private def embFAIdx (π : PatternPerm) (r : Fin π.size) : Fin (fibMapFA π).size :=
  ⟨r.val + 2, by rw [size_fibMapFA]; omega⟩

/-- Canonical embedding of `π` into `fibMapFA π` on positions `2..`. -/
def embFA (π : PatternPerm) : PatternEmbedding π (fibMapFA π) where
  toOrderEmbedding := OrderEmbedding.ofStrictMono (embFAIdx π)
    (fun a b hab ↦ Fin.lt_def.mpr (by have : a.val < b.val := hab; dsimp [embFAIdx]; omega))
  orderIso_values a b := by
    have eval_fa : ∀ r : Fin π.size, ((fibMapFA π).perm (embFAIdx π r)).val =
        if (π.perm r).val = π.size - 1 then π.size + 1 else (π.perm r).val + 1 := fun r ↦ by
      rw [val_perm_fibMapFA, val_perm_eq_permValAt]; dsimp [embFAIdx]
      split_ifs <;> simp only [val_perm_eq_permValAt, show r.val + 2 - 2 = r.val by omega] at *
    change (fibMapFA π).perm (embFAIdx π a) < (fibMapFA π).perm (embFAIdx π b) ↔
      π.perm a < π.perm b
    simp only [Fin.lt_def, eval_fa]
    have := (π.perm a).isLt; have := (π.perm b).isLt; split_ifs <;> omega

lemma img_embFA (π : PatternPerm) :
    (embFA π).img = Finset.univ.filter (fun i : Fin (fibMapFA π).size ↦ 2 ≤ i.val) := by
  ext x; simp only [PatternEmbedding.mem_img, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨r, hr⟩ ↦ by rw [← hr]; change 2 ≤ r.val + 2; omega, fun hx ↦ ?_⟩
  have := x.isLt.trans_eq (size_fibMapFA π)
  exact ⟨⟨x.val - 2, by omega⟩, Fin.ext (by change (x.val - 2) + 2 = x.val; omega)⟩

private def embFBIdx (π : PatternPerm) (r : Fin π.size) : Fin (fibMapFB π).size :=
  if r.val + 1 < π.size then ⟨r.val + 1, by rw [size_fibMapFB]; omega⟩
  else ⟨π.size + 1, by rw [size_fibMapFB]; omega⟩

/-- Canonical embedding of `π` into `fibMapFB π` avoiding positions `0` and `π.size`. -/
def embFB (π : PatternPerm) : PatternEmbedding π (fibMapFB π) where
  toOrderEmbedding := OrderEmbedding.ofStrictMono (embFBIdx π) (fun a b hab ↦ by
    have : a.val < b.val := hab; have := a.isLt; have := b.isLt
    dsimp only [embFBIdx]; split_ifs <;> exact Fin.lt_def.mpr (by dsimp; omega))
  orderIso_values a b := by
    have eval_fb : ∀ r : Fin π.size, ((fibMapFB π).perm (embFBIdx π r)).val = (π.perm r).val :=
      fun r ↦ by
        have := r.isLt; dsimp only [embFBIdx]
        split_ifs with hr <;> rw [val_perm_fibMapFB] <;>
          simp only [val_perm_eq_permValAt] <;> dsimp <;>
          split_ifs <;> first | omega | exact permValAt_congr (by omega)
    change (fibMapFB π).perm (embFBIdx π a) < (fibMapFB π).perm (embFBIdx π b) ↔
      π.perm a < π.perm b
    simp only [Fin.lt_def, eval_fb]

lemma img_embFB (π : PatternPerm) :
    (embFB π).img = Finset.univ.filter
      (fun i : Fin (fibMapFB π).size ↦ i.val ≠ 0 ∧ i.val ≠ (fibMapFB π).size - 2) := by
  ext x; simp only [PatternEmbedding.mem_img, Finset.mem_filter, Finset.mem_univ, true_and,
    size_fibMapFB]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨hx0, hxs⟩ ↦ ?_⟩
  · rw [← hr]; change (embFBIdx π r).val ≠ 0 ∧ (embFBIdx π r).val ≠ π.size + 2 - 2
    have := r.isLt; dsimp only [embFBIdx]; split_ifs <;> dsimp <;> omega
  · have := x.isLt.trans_eq (size_fibMapFB π); have := π.size_pos
    by_cases hx_lt : x.val < π.size
    · refine ⟨⟨x.val - 1, by omega⟩, Fin.ext ?_⟩
      change (embFBIdx π ⟨x.val - 1, _⟩).val = x.val
      dsimp only [embFBIdx]; split_ifs <;> dsimp <;> omega
    · refine ⟨⟨π.size - 1, by omega⟩, Fin.ext ?_⟩
      change (embFBIdx π ⟨π.size - 1, _⟩).val = x.val
      dsimp only [embFBIdx]; split_ifs <;> dsimp <;> omega

private def embFCIdx (π : PatternPerm) (r : Fin π.size) : Fin (fibMapFC π).size :=
  if r.val = 0 then ⟨0, by rw [size_fibMapFC]; omega⟩
  else ⟨r.val + 1, by rw [size_fibMapFC]; omega⟩

/-- Canonical embedding of `π` into `fibMapFC π` avoiding position `1`. -/
def embFC (π : PatternPerm) : PatternEmbedding π (fibMapFC π) where
  toOrderEmbedding := OrderEmbedding.ofStrictMono (embFCIdx π) (fun a b hab ↦ by
    have : a.val < b.val := hab
    dsimp only [embFCIdx]; split_ifs <;> exact Fin.lt_def.mpr (by dsimp; omega))
  orderIso_values a b := by
    have eval_fc : ∀ r : Fin π.size, ((fibMapFC π).perm (embFCIdx π r)).val = (π.perm r).val + 1 :=
      fun r ↦ by
        dsimp only [embFCIdx]
        split_ifs with hr
        · rw [val_perm_fibMapFC]; simp [hr, val_perm_eq_permValAt]
        · rw [val_perm_fibMapFC]; simp only [val_perm_eq_permValAt]; dsimp
          split_ifs <;> omega
    change (fibMapFC π).perm (embFCIdx π a) < (fibMapFC π).perm (embFCIdx π b) ↔
      π.perm a < π.perm b
    simp only [Fin.lt_def, eval_fc]; omega

lemma img_embFC (π : PatternPerm) :
    (embFC π).img = Finset.univ.filter (fun i : Fin (fibMapFC π).size ↦ i.val ≠ 1) := by
  ext x; simp only [PatternEmbedding.mem_img, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hx1 ↦ ?_⟩
  · rw [← hr]; change (embFCIdx π r).val ≠ 1
    dsimp only [embFCIdx]; split_ifs <;> dsimp <;> omega
  · have := x.isLt.trans_eq (size_fibMapFC π); have hpos := π.size_pos
    by_cases hx0 : x.val = 0
    · refine ⟨⟨0, hpos⟩, Fin.ext ?_⟩
      change (embFCIdx π ⟨0, hpos⟩).val = x.val; dsimp [embFCIdx]; simp [hx0]
    · refine ⟨⟨x.val - 1, by omega⟩, Fin.ext ?_⟩
      change (embFCIdx π ⟨x.val - 1, _⟩).val = x.val
      dsimp [embFCIdx]; split_ifs <;> dsimp <;> omega

/-- The subsequence-reduction map $g_A$ removing the first two positions (`{0, 1}` in 0-indexed
coordinates) and standardizing $\sigma_{[3, n]}$. -/
def fibMapGA (σ : PatternPerm) : PatternPerm :=
  if h : 3 ≤ σ.size then
    σ.subperm (Finset.univ.filter fun i : Fin σ.size ↦ 2 ≤ i.val)
      ⟨⟨2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  else σ

theorem fibMapGA_def (σ : PatternPerm) :
    fibMapGA σ = if h : 3 ≤ σ.size then
      σ.subperm (Finset.univ.filter fun i : Fin σ.size ↦ 2 ≤ i.val)
        ⟨⟨2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    else σ := by rfl

/-- Reduction identity $g_A(\sigma) = \mathrm{red}(\sigma_{[3, n]})$ via `PatternPerm.subperm`. -/
theorem fibMapGA_eq_subperm {σ : PatternPerm} (h : 3 ≤ σ.size) :
    fibMapGA σ = σ.subperm (Finset.univ.filter fun i : Fin σ.size ↦ 2 ≤ i.val)
      ⟨⟨2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ := by
  rw [fibMapGA_def]; split_ifs; rfl

theorem size_fibMapGA {σ : PatternPerm} (h : 3 ≤ σ.size) : (fibMapGA σ).size = σ.size - 2 := by
  rw [fibMapGA_eq_subperm h]; refine (size_subperm _ _ _).trans ?_
  have hs : (Finset.univ.filter fun i : Fin σ.size ↦ 2 ≤ i.val) =
      (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff, and_true]; omega
  rw [hs, Finset.card_erase_of_mem (Finset.mem_erase.mpr
    ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega

/-- The subsequence-reduction map $g_B$ removing the first and penultimate positions
(`{0, σ.size - 2}` in 0-indexed coordinates) and standardizing the remaining entries. -/
def fibMapGB (σ : PatternPerm) : PatternPerm :=
  if h : 3 ≤ σ.size then
    σ.subperm (Finset.univ.filter fun i : Fin σ.size ↦ i.val ≠ 0 ∧ i.val ≠ σ.size - 2)
      ⟨⟨σ.size - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
  else σ

theorem fibMapGB_def (σ : PatternPerm) :
    fibMapGB σ = if h : 3 ≤ σ.size then
      σ.subperm (Finset.univ.filter fun i : Fin σ.size ↦ i.val ≠ 0 ∧ i.val ≠ σ.size - 2)
        ⟨⟨σ.size - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    else σ := by rfl

/-- Reduction identity $g_B(\sigma) = \mathrm{red}(\sigma_2 \cdots \sigma_{n-2} \sigma_n)$ via
`PatternPerm.subperm`. -/
theorem fibMapGB_eq_subperm {σ : PatternPerm} (h : 3 ≤ σ.size) :
    fibMapGB σ =
      σ.subperm (Finset.univ.filter fun i : Fin σ.size ↦ i.val ≠ 0 ∧ i.val ≠ σ.size - 2)
        ⟨⟨σ.size - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ := by
  rw [fibMapGB_def]; split_ifs; rfl

theorem size_fibMapGB {σ : PatternPerm} (h : 3 ≤ σ.size) : (fibMapGB σ).size = σ.size - 2 := by
  rw [fibMapGB_eq_subperm h]; refine (size_subperm _ _ _).trans ?_
  have hs : (Finset.univ.filter fun i : Fin σ.size ↦ i.val ≠ 0 ∧ i.val ≠ σ.size - 2) =
      (Finset.univ.erase ⟨0, by omega⟩).erase ⟨σ.size - 2, by omega⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff, and_true]; tauto
  rw [hs, Finset.card_erase_of_mem (Finset.mem_erase.mpr
    ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega

/-- The subsequence-reduction map $g_C$ removing the second position (`1` in 0-indexed coordinates)
and standardizing $\sigma_1 \sigma_{[3, n]}$. -/
def fibMapGC (σ : PatternPerm) : PatternPerm :=
  if h : 2 ≤ σ.size then
    σ.subperm (Finset.univ.filter fun i : Fin σ.size ↦ i.val ≠ 1)
      ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
  else σ

theorem fibMapGC_def (σ : PatternPerm) :
    fibMapGC σ = if h : 2 ≤ σ.size then
      σ.subperm (Finset.univ.filter fun i : Fin σ.size ↦ i.val ≠ 1)
        ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    else σ := by rfl

/-- Reduction identity $g_C(\sigma) = \mathrm{red}(\sigma_1 \sigma_{[3, n]})$ via
`PatternPerm.subperm`. -/
theorem fibMapGC_eq_subperm {σ : PatternPerm} (h : 2 ≤ σ.size) :
    fibMapGC σ = σ.subperm (Finset.univ.filter fun i : Fin σ.size ↦ i.val ≠ 1)
      ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ := by
  rw [fibMapGC_def]; split_ifs; rfl

theorem size_fibMapGC {σ : PatternPerm} (h : 2 ≤ σ.size) : (fibMapGC σ).size = σ.size - 1 := by
  rw [fibMapGC_eq_subperm h]; refine (size_subperm _ _ _).trans ?_
  have hs : (Finset.univ.filter fun i : Fin σ.size ↦ i.val ≠ 1) =
      Finset.univ.erase ⟨1, by omega⟩ := by
    ext i; simp [Finset.mem_filter, Finset.mem_erase, Fin.ext_iff]
  rw [hs, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

@[simp, grind =] theorem fibMapGA_fibMapFA (π : PatternPerm) : fibMapGA (fibMapFA π) = π := by
  have := π.size_pos; rw [fibMapGA_eq_subperm (by simp; omega)]
  simpa only [img_embFA] using subperm_img_eq (embFA π)

@[simp, grind =] theorem fibMapGB_fibMapFB (π : PatternPerm) : fibMapGB (fibMapFB π) = π := by
  have := π.size_pos; rw [fibMapGB_eq_subperm (by simp; omega)]
  simpa only [img_embFB] using subperm_img_eq (embFB π)

@[simp, grind =] theorem fibMapGC_fibMapFC (π : PatternPerm) : fibMapGC (fibMapFC π) = π := by
  have := π.size_pos; rw [fibMapGC_eq_subperm (by simp; omega)]
  simpa only [img_embFC] using subperm_img_eq (embFC π)

private lemma right_inv_of_tuple {m : ℕ} (hm : 0 < m) (f : PatternPerm → PatternPerm)
    (g : PatternPerm → PatternPerm) (hgf : ∀ π, g (f π) = π) (fn : Fin m → Fin m)
    (hfn : Function.Injective fn) {σ : PatternPerm} (hF : f (ofTuple hm fn hfn) = σ) :
    f (g σ) = σ ∧ ∀ (r : ℕ) (hr : r < m), permValAt (g σ) r = (fn ⟨r, hr⟩).val := by
  have hG : g σ = ofTuple hm fn hfn := (congrArg g hF.symm).trans (hgf _)
  refine ⟨(congrArg f hG).trans hF, fun r hr ↦ ?_⟩
  have hrG : r < (g σ).size := hr.trans_eq (hG ▸ size_ofTuple hm fn hfn).symm
  rw [permValAt_eq_val_perm hrG]
  exact (val_perm_congr hG hrG (hr.trans_eq (size_ofTuple hm fn hfn).symm)).trans
    (val_perm_ofTuple_fin _ _ _)

private lemma coord_fibMapGA {n : ℕ} (hn : 6 ≤ n) {σ : PatternPerm} (hσ : σ ∈ fibSetA n) :
    fibMapFA (fibMapGA σ) = σ ∧ ∀ r < n - 2,
      permValAt (fibMapGA σ) r = if r = n - 4 then n - 3 else permValAt σ (r + 2) - 1 := by
  rcases mem_fibSetA.mp hσ with ⟨hσS, _, h0, h1, _⟩
  have hsz := (mem_fibSimples.mp hσS).1
  have hk := fibSimples_valAt_sub_two (by omega) hσS
  rw [val_perm_eq_permValAt] at h0 h1; dsimp at h0 h1; rw [hsz] at h0
  have hpos_v : ∀ r < n - 2, r ≠ n - 4 →
      1 ≤ permValAt σ (r + 2) ∧ permValAt σ (r + 2) ≤ n - 3 := fun r hr hr_ne ↦ by
    have := permValAt_ne_of_sz hsz (by omega : r + 2 < n) (by omega) (by omega : r + 2 ≠ 1)
    have := permValAt_ne_of_sz hsz (by omega : r + 2 < n) (by omega) (by omega : r + 2 ≠ 0)
    have := permValAt_ne_of_sz hsz (by omega : r + 2 < n) (by omega) (by omega : r + 2 ≠ n - 2)
    have := permValAt_lt_of_sz hsz (by omega : r + 2 < n); omega
  let g : Fin (n - 2) → Fin (n - 2) := fun r ↦
    if hr : r.val = n - 4 then ⟨n - 3, by omega⟩
    else ⟨permValAt σ (r.val + 2) - 1, by have := hpos_v r.val r.isLt hr; omega⟩
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    have hv := congrArg Fin.val hab; dsimp [g] at hv
    split_ifs at hv with ha hb hb <;> dsimp only at hv
    · exact Fin.ext (by omega)
    · exfalso; have := hpos_v b.val b.isLt hb; omega
    · exfalso; have := hpos_v a.val a.isLt ha; omega
    · have := hpos_v a.val a.isLt ha; have := hpos_v b.val b.isLt hb
      have := permValAt_injOn_of_sz hsz
        (by omega : a.val + 2 < n) (by omega : b.val + 2 < n) (by omega)
      exact Fin.ext (by omega)
  let P := ofTuple (by omega) g hg_inj
  have hPsz : P.size = n - 2 := size_ofTuple _ g hg_inj
  have hFA : fibMapFA P = σ := by
    refine eq_of_permValAt_eq (by simp [P, hsz]; omega) fun k hk_lt ↦ ?_
    have hk_n : k < n := hk_lt.trans_eq (by simp [P]; omega)
    rw [permValAt_eq_val_perm hk_lt, val_perm_fibMapFA]; dsimp
    split_ifs with hk0 hk1 htv
    · rw [hk0, hPsz, h0]
    · rw [hk1, h1]
    · rw [val_perm_ofTuple_fin] at htv; dsimp [g] at htv
      have hkn4 : k - 2 = n - 4 := by
        by_contra hne; have := hpos_v (k - 2) (by omega) hne
        split_ifs at htv; dsimp only at htv; omega
      rw [show k = n - 2 by omega, hPsz, hk]; omega
    · rw [val_perm_ofTuple_fin] at htv; dsimp [g] at htv
      have hne4 : k - 2 ≠ n - 4 := fun h ↦ by
        split_ifs at htv; dsimp only at htv; omega
      have := hpos_v (k - 2) (by omega) hne4
      have hcongr : permValAt σ (k - 2 + 2) = permValAt σ k := permValAt_congr (by omega)
      rw [val_perm_ofTuple_fin]; dsimp only [g]
      split_ifs with h
      · exact absurd h hne4
      · dsimp; omega
  have hri := right_inv_of_tuple (by omega) fibMapFA fibMapGA fibMapGA_fibMapFA g hg_inj hFA
  refine ⟨hri.1, fun r hr ↦ (hri.2 r hr).trans ?_⟩
  dsimp only [g]; split_ifs <;> rfl

/-- Explicit coordinate formula for `fibMapGA` on $A_n$ ($n \ge 6$), matching
$g_A(\sigma) = (\sigma_3 - 1)\cdots(\sigma_{n-2} - 1)(\sigma_{n-1} - 2)(\sigma_n - 1)$. -/
theorem val_perm_fibMapGA_of_mem_fibSetA {n : ℕ} (hn : 6 ≤ n) {σ : PatternPerm}
    (hσ : σ ∈ fibSetA n) :
    ∃ hgsz : (fibMapGA σ).size = n - 2,
      (∀ (r : ℕ) (hr : r < n - 2), r ≠ n - 4 →
        ((fibMapGA σ).perm ⟨r, hgsz ▸ hr⟩).val =
          (σ.perm ⟨r + 2, by rw [(mem_fibSimples.mp (mem_fibSetA.mp hσ).1).1]; omega⟩).val - 1) ∧
      ((fibMapGA σ).perm ⟨n - 4, hgsz ▸ by omega⟩).val =
        (σ.perm ⟨n - 2, by rw [(mem_fibSimples.mp (mem_fibSetA.mp hσ).1).1]; omega⟩).val - 2 := by
  have hsz := (mem_fibSimples.mp (mem_fibSetA.mp hσ).1).1
  have hgsz : (fibMapGA σ).size = n - 2 := by rw [size_fibMapGA (by omega), hsz]
  have hcoord := (coord_fibMapGA hn hσ).2
  have hk := fibSimples_valAt_sub_two (by omega) (mem_fibSetA.mp hσ).1
  refine ⟨hgsz, fun r hr hr_ne ↦ ?_, ?_⟩
  · have hc := hcoord r hr
    rw [val_perm_eq_permValAt, val_perm_eq_permValAt]; dsimp
    rw [hc, ite_eq_right_iff.mpr fun h ↦ absurd h hr_ne]
  · have hc := hcoord (n - 4) (by omega)
    rw [val_perm_eq_permValAt, val_perm_eq_permValAt]; dsimp; rw [hc, hk]
    split_ifs <;> omega

/-- Right-inverse identity $f_A(g_A(\sigma)) = \sigma$ for $\sigma \in A_n$ ($n \ge 6$). -/
theorem fibMapFA_fibMapGA {n : ℕ} (hn : 6 ≤ n) {σ : PatternPerm} (hσ : σ ∈ fibSetA n) :
    fibMapFA (fibMapGA σ) = σ := (coord_fibMapGA hn hσ).1

private lemma coord_fibMapGB {n : ℕ} (hn : 6 ≤ n) {σ : PatternPerm} (hσ : σ ∈ fibSetB n) :
    fibMapFB (fibMapGB σ) = σ ∧ ∀ r < n - 2,
      permValAt (fibMapGB σ) r =
        if r < n - 3 then permValAt σ (r + 1) else permValAt σ (n - 1) := by
  rcases mem_fibSetB.mp hσ with ⟨hσS, _, h0, _⟩
  have hsz := (mem_fibSimples.mp hσS).1
  have hk := fibSimples_valAt_sub_two (by omega) hσS
  have hhi := (valAt_last_bounds_of_mem_fibSimples (by omega) hσS).2
  rw [val_perm_eq_permValAt] at h0; dsimp at h0; rw [hsz] at h0
  let g : Fin (n - 2) → Fin (n - 2) := fun r ↦
    if hr : r.val < n - 3 then
      ⟨permValAt σ (r.val + 1), by
        have := permValAt_ne_of_sz hsz (by omega : r.val + 1 < n) (by omega)
          (by omega : r.val + 1 ≠ 0)
        have := permValAt_ne_of_sz hsz (by omega : r.val + 1 < n) (by omega)
          (by omega : r.val + 1 ≠ n - 2)
        have := permValAt_lt_of_sz hsz (by omega : r.val + 1 < n); omega⟩
    else ⟨permValAt σ (n - 1), by omega⟩
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    have hv := congrArg Fin.val hab; dsimp [g] at hv
    split_ifs at hv <;> dsimp only at hv <;>
      (have := permValAt_injOn_of_sz hsz (by omega) (by omega) hv; exact Fin.ext (by omega))
  let P := ofTuple (by omega) g hg_inj
  have hPsz : P.size = n - 2 := size_ofTuple _ g hg_inj
  have hFB : fibMapFB P = σ := by
    refine eq_of_permValAt_eq (by simp [P, hsz]; omega) fun k hk_lt ↦ ?_
    have hk_n : k < n := hk_lt.trans_eq (by simp [P]; omega)
    rw [permValAt_eq_val_perm hk_lt, val_perm_fibMapFB]; dsimp
    split_ifs with hk0 hkm hks
    · rw [hk0, hPsz, h0]
    · have : k < n - 2 := hkm.trans_eq hPsz
      rw [val_perm_ofTuple_fin]; dsimp [g]
      split_ifs <;> [exact congrArg (permValAt σ) (by omega); omega]
    · rw [hks.trans hPsz, hPsz, hk]; omega
    · have : k = n - 1 := by omega
      rw [val_perm_ofTuple_fin]; dsimp [g]
      split_ifs <;> [omega; (dsimp; rw [this])]
  have hri := right_inv_of_tuple (by omega) fibMapFB fibMapGB fibMapGB_fibMapFB g hg_inj hFB
  exact ⟨hri.1, fun r hr ↦ (hri.2 r hr).trans (by dsimp [g]; split_ifs <;> rfl)⟩

/-- Explicit coordinate formula for `fibMapGB` on $B_n$ ($n \ge 6$), matching
$g_B(\sigma) = \sigma_2 \sigma_3 \cdots \sigma_{n-2} \sigma_n$. -/
theorem val_perm_fibMapGB_of_mem_fibSetB {n : ℕ} (hn : 6 ≤ n) {σ : PatternPerm}
    (hσ : σ ∈ fibSetB n) :
    ∃ hgsz : (fibMapGB σ).size = n - 2,
      (∀ (r : ℕ) (hr : r < n - 3),
        ((fibMapGB σ).perm ⟨r, hgsz ▸ by omega⟩).val =
          (σ.perm ⟨r + 1, by rw [(mem_fibSimples.mp (mem_fibSetB.mp hσ).1).1]; omega⟩).val) ∧
      ((fibMapGB σ).perm ⟨n - 3, hgsz ▸ by omega⟩).val =
        (σ.perm ⟨n - 1, by rw [(mem_fibSimples.mp (mem_fibSetB.mp hσ).1).1]; omega⟩).val := by
  have hsz := (mem_fibSimples.mp (mem_fibSetB.mp hσ).1).1
  have hgsz : (fibMapGB σ).size = n - 2 := by rw [size_fibMapGB (by omega), hsz]
  have hcoord := (coord_fibMapGB hn hσ).2
  refine ⟨hgsz, fun r hr ↦ ?_, ?_⟩
  · have hc := hcoord r (by omega)
    rw [val_perm_eq_permValAt, val_perm_eq_permValAt]; dsimp; rw [hc]
    split_ifs; rfl
  · have hc := hcoord (n - 3) (by omega)
    rw [val_perm_eq_permValAt, val_perm_eq_permValAt]; dsimp; rw [hc]
    split_ifs <;> omega

/-- Right-inverse identity $f_B(g_B(\sigma)) = \sigma$ for $\sigma \in B_n$ ($n \ge 6$). -/
theorem fibMapFB_fibMapGB {n : ℕ} (hn : 6 ≤ n) {σ : PatternPerm} (hσ : σ ∈ fibSetB n) :
    fibMapFB (fibMapGB σ) = σ := (coord_fibMapGB hn hσ).1

private lemma coord_fibMapGC {n : ℕ} (hn : 6 ≤ n) {σ : PatternPerm} (hσ : σ ∈ fibSetC n) :
    fibMapFC (fibMapGC σ) = σ ∧ ∀ r < n - 1,
      permValAt (fibMapGC σ) r =
        if r = 0 then permValAt σ 0 - 1 else permValAt σ (r + 1) - 1 := by
  rcases mem_fibSetC.mp hσ with ⟨hσS, _, _, h1, _⟩
  have hsz := (mem_fibSimples.mp hσS).1
  rw [val_perm_eq_permValAt] at h1; dsimp at h1
  have hner : ∀ r < n - 1, r ≠ 0 → permValAt σ (r + 1) ≠ 0 := fun r hr _ ↦ by
    have := permValAt_ne_of_sz hsz (by omega : r + 1 < n) (by omega) (by omega : r + 1 ≠ 1); omega
  let g : Fin (n - 1) → Fin (n - 1) := fun r ↦
    if r.val = 0 then
      ⟨permValAt σ 0 - 1, by have := permValAt_lt_of_sz hsz (by omega : 0 < n); omega⟩
    else ⟨permValAt σ (r.val + 1) - 1,
      by have := permValAt_lt_of_sz hsz (by omega : r.val + 1 < n); omega⟩
  have hne0 : permValAt σ 0 ≠ 0 := by
    have := permValAt_ne_of_sz hsz (by omega : 0 < n) (by omega) (by omega : (0 : ℕ) ≠ 1); omega
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    have hv := congrArg Fin.val hab; dsimp [g] at hv
    split_ifs at hv with ha hb hb <;> dsimp only at hv
    · exact Fin.ext (by omega)
    · have := hner b.val b.isLt hb
      have := permValAt_injOn_of_sz hsz (by omega : 0 < n) (by omega : b.val + 1 < n) (by omega)
      omega
    · have := hner a.val a.isLt ha
      have := permValAt_injOn_of_sz hsz (by omega : a.val + 1 < n) (by omega : 0 < n) (by omega)
      omega
    · have := hner a.val a.isLt ha; have := hner b.val b.isLt hb
      have := permValAt_injOn_of_sz hsz (by omega : a.val + 1 < n) (by omega : b.val + 1 < n)
        (by omega)
      exact Fin.ext (by omega)
  let P := ofTuple (by omega) g hg_inj
  have hFC : fibMapFC P = σ := by
    refine eq_of_permValAt_eq (by simp [P, hsz]; omega) fun k hk_lt ↦ ?_
    have hk_n : k < n := hk_lt.trans_eq (by simp [P]; omega)
    rw [permValAt_eq_val_perm hk_lt, val_perm_fibMapFC]; dsimp
    split_ifs with hk0 hk1
    · rw [val_perm_ofTuple_fin]; dsimp [g]; rw [hk0]; omega
    · rw [hk1, h1]
    · rw [val_perm_ofTuple_fin]; dsimp [g]; split_ifs
      · omega
      · dsimp; have := hner (k - 1) (by omega) (by omega)
        rw [show k - 1 + 1 = k by omega] at this ⊢; omega
  have hri := right_inv_of_tuple (by omega) fibMapFC fibMapGC fibMapGC_fibMapFC g hg_inj hFC
  exact ⟨hri.1, fun r hr ↦ (hri.2 r hr).trans (by dsimp [g]; split_ifs <;> rfl)⟩

/-- Explicit coordinate formula for `fibMapGC` on $C_n$ ($n \ge 6$), matching
$g_C(\sigma) = (\sigma_1 - 1)(\sigma_3 - 1)\cdots(\sigma_n - 1)$. -/
theorem val_perm_fibMapGC_of_mem_fibSetC {n : ℕ} (hn : 6 ≤ n) {σ : PatternPerm}
    (hσ : σ ∈ fibSetC n) :
    ∃ hgsz : (fibMapGC σ).size = n - 1,
      ((fibMapGC σ).perm ⟨0, hgsz ▸ by omega⟩).val =
        (σ.perm ⟨0, by rw [(mem_fibSimples.mp (mem_fibSetC.mp hσ).1).1]; omega⟩).val - 1 ∧
      ∀ (r : ℕ) (_ : 1 ≤ r) (hr : r < n - 1),
        ((fibMapGC σ).perm ⟨r, hgsz ▸ hr⟩).val =
          (σ.perm ⟨r + 1, by rw [(mem_fibSimples.mp (mem_fibSetC.mp hσ).1).1]; omega⟩).val - 1 := by
  have hsz := (mem_fibSimples.mp (mem_fibSetC.mp hσ).1).1
  have hgsz : (fibMapGC σ).size = n - 1 := by rw [size_fibMapGC (by omega), hsz]
  have hcoord := (coord_fibMapGC hn hσ).2
  refine ⟨hgsz, ?_, fun r hr1 hr2 ↦ ?_⟩
  · have hc := hcoord 0 (by omega)
    rw [val_perm_eq_permValAt, val_perm_eq_permValAt]; dsimp
    rw [hc, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · have hc := hcoord r hr2
    rw [val_perm_eq_permValAt, val_perm_eq_permValAt]; dsimp
    rw [hc, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Right-inverse identity $f_C(g_C(\sigma)) = \sigma$ for $\sigma \in C_n$ ($n \ge 6$). -/
theorem fibMapFC_fibMapGC {n : ℕ} (hn : 6 ≤ n) {σ : PatternPerm} (hσ : σ ∈ fibSetC n) :
    fibMapFC (fibMapGC σ) = σ := (coord_fibMapGC hn hσ).1

lemma valAt_last_le_of_mem_fibSetB {m : ℕ} (hm : 5 ≤ m) {σ : PatternPerm}
    (hσ : σ ∈ fibSetB m) : permValAt σ (m - 1) ≤ m - 5 := by
  rcases mem_fibSetB.mp hσ with ⟨hσS, _, h0, h1⟩; have hsz := (mem_fibSimples.mp hσS).1
  have hk := fibSimples_valAt_sub_two (by omega) hσS
  have hn3 := val_perm_sub_three_of_mem_fibSetB hm hσ
  rw [val_perm_eq_permValAt] at h0 h1 hn3; dsimp at h0 h1 hn3; rw [hsz] at h0 h1
  have := permValAt_ne_of_sz hsz (by omega : m - 1 < m) (by omega) (by omega : m - 1 ≠ 0)
  have := permValAt_ne_of_sz hsz (by omega : m - 1 < m) (by omega) (by omega : m - 1 ≠ 1)
  have := permValAt_ne_of_sz hsz (by omega : m - 1 < m) (by omega) (by omega : m - 1 ≠ m - 3)
  have := permValAt_ne_of_sz hsz (by omega : m - 1 < m) (by omega) (by omega : m - 1 ≠ m - 2)
  have := permValAt_lt_of_sz hsz (by omega : m - 1 < m); omega

lemma avoids_of_embedding_avoid_tail {π σ : PatternPerm} {n : ℕ} (hn : 4 ≤ n)
    (hσsz : σ.size = n) (e : PatternEmbedding π σ) (hav : π.AvoidsFinset fibBasis)
    (hn2 : permValAt σ (n - 2) = n - 1)
    (h_all_mem : ∀ u : Fin σ.size, u ∈ e.img ∨
      (u.val = 0 ∧ permValAt σ 0 = n - 2) ∨ (u.val = 1 ∧ permValAt σ 1 = 0) ∨
      u.val = n - 2) :
    σ.AvoidsFinset fibBasis := by
  rw [avoidsFinset_fibBasis_iff_quad]; intro i j k l hij hjk hkl ⟨hki, hij_v, hlj⟩
  have hi_j : i.val < j.val := hij; have hj_k : j.val < k.val := hjk
  have hk_l : k.val < l.val := hkl; have hi_n : i.val < n := hσsz ▸ i.isLt
  have hj_n : j.val < n := hσsz ▸ j.isLt; have hl_n : l.val < n := hσsz ▸ l.isLt
  have hki' : permValAt σ k.val < permValAt σ i.val := by
    simpa only [Fin.lt_def, val_perm_eq_permValAt] using hki
  have hij' : permValAt σ i.val < permValAt σ j.val := by
    simpa only [Fin.lt_def, val_perm_eq_permValAt] using hij_v
  have hlj' : permValAt σ l.val < permValAt σ j.val := by
    simpa only [Fin.lt_def, val_perm_eq_permValAt] using hlj
  have chk : ∀ u : Fin σ.size, u = i ∨ u = j ∨ u = k ∨ u = l → u ∈ e.img := fun u hu_ijkl ↦ by
    rcases h_all_mem u with hu | ⟨hu0, h0⟩ | ⟨hu1, h1⟩ | hun2
    · exact hu
    · have hu0_v : permValAt σ u.val = permValAt σ 0 := permValAt_congr hu0
      rcases hu_ijkl with rfl | rfl | rfl | rfl
      · have := permValAt_lt_of_sz hσsz hj_n
        have hj_idx := permValAt_injOn_of_sz hσsz hj_n (by omega : n - 2 < n) (by omega)
        omega
      all_goals omega
    · have hu1_v : permValAt σ u.val = permValAt σ 1 := permValAt_congr hu1
      rcases hu_ijkl with rfl | rfl | rfl | rfl <;> omega
    · have hun2_v : permValAt σ u.val = permValAt σ (n - 2) := permValAt_congr hun2
      rcases hu_ijkl with rfl | rfl | rfl | rfl
      · omega
      · omega
      · have := permValAt_lt_of_sz hσsz hi_n; omega
      · have := permValAt_lt_of_sz hσsz hj_n; omega
  exact not_quad_of_mem_img e hav (chk i (Or.inl rfl)) (chk j (Or.inr (Or.inl rfl)))
    (chk k (Or.inr (Or.inr (Or.inl rfl)))) (chk l (Or.inr (Or.inr (Or.inr rfl))))
    hij hjk hkl ⟨hki, hij_v, hlj⟩

lemma isSimplePerm_of_pin_zero_one {σ : PatternPerm} {n : ℕ} (hn : 6 ≤ n)
    (hsz : σ.size = n) (h0 : permValAt σ 0 = n - 2) (h1 : permValAt σ 1 = 0)
    (h2lo : n - 4 ≤ permValAt σ 2) (hn2 : permValAt σ (n - 2) = n - 1)
    (hlast : 2 ≤ permValAt σ (n - 1) ∧ permValAt σ (n - 1) ≤ n - 4)
    (hinner : ∀ a b : Fin σ.size, a < b → 2 ≤ a.val → σ.IsInterval a b → False) :
    σ.IsSimplePerm := by
  rw [isSimplePerm_iff]; intro a b hint
  rcases eq_or_lt_of_le hint.le with rfl | hab; · exact Or.inl rfl
  have hab_lt : a.val < b.val := hab; have hb_n : b.val < n := hsz ▸ b.isLt
  rcases (isInterval_iff_exists_nat_span σ a b).mp hint with ⟨_, c, hspan⟩
  by_cases ha0 : a.val = 0
  · have := span_mem_valAt hspan 0 (hsz ▸ by omega) (by omega) (by omega)
    have := span_mem_valAt hspan 1 (hsz ▸ by omega) (by omega) (by omega)
    have := span_idx_valAt hspan (n - 1) (hsz ▸ by omega) (by omega) (by omega)
    exact Or.inr ⟨ha0, by omega⟩
  · by_cases ha1 : a.val = 1
    · have := span_mem_valAt hspan 1 (hsz ▸ by omega) (by omega) (by omega)
      have := span_mem_valAt hspan 2 (hsz ▸ by omega) (by omega) (by omega)
      by_cases hb_ge : n - 2 ≤ b.val
      · have := span_mem_valAt hspan (n - 2) (hsz ▸ by omega) (by omega) (by omega)
        have := span_idx_valAt hspan 0 (hsz ▸ by omega) (by omega) (by omega); omega
      · have := span_idx_valAt hspan (n - 1) (hsz ▸ by omega) (by omega) (by omega); omega
    · exact False.elim (hinner a b hab (by omega) hint)

lemma isSimplePerm_of_pin_gAB {π : PatternPerm} {m : ℕ} (hm : 4 ≤ m)
    (hsz : π.size = m) (h0 : permValAt π 0 = m - 2) (hn2 : permValAt π (m - 2) = m - 1)
    (hlast : 1 ≤ permValAt π (m - 1) ∧ permValAt π (m - 1) ≤ m - 3)
    (hinner : ∀ a b : Fin π.size, a < b → b.val < m - 2 → π.IsInterval a b → False)
    (hlast_case : ∀ a b : Fin π.size, a < b → m - 2 ≤ b.val → a.val ≠ 0 → b.val = m - 1 →
      π.IsInterval a b → False) :
    π.IsSimplePerm := by
  rw [isSimplePerm_iff]; intro a b hint
  rcases eq_or_lt_of_le hint.le with rfl | hab; · exact Or.inl rfl
  have hab_lt : a.val < b.val := hab; have hb_m : b.val < m := hsz ▸ b.isLt
  rcases (isInterval_iff_exists_nat_span π a b).mp hint with ⟨_, c, hspan⟩
  by_cases hb_ge : m - 2 ≤ b.val
  · by_cases ha0 : a.val = 0
    · have := span_mem_valAt hspan (m - 2) (hsz ▸ by omega) (by omega) (by omega)
      have := span_mem_valAt hspan 0 (hsz ▸ by omega) (by omega) (by omega)
      rcases Nat.eq_or_lt_of_le (show b.val ≤ m - 1 by omega) with hbm | hltm
      · exact Or.inr ⟨ha0, by rw [hbm, hsz]; omega⟩
      · obtain ⟨z, hz_lt, hz_val⟩ := exists_permValAt_eq hsz (by omega : 0 < m)
        have hzn1 : z ≠ m - 1 := fun h ↦ by rw [h] at hz_val; omega
        have := span_mem_valAt hspan z (hsz ▸ hz_lt) (by omega) (by omega); omega
    · have := span_mem_valAt hspan (m - 2) (hsz ▸ by omega) (by omega) (by omega)
      by_cases hbm : b.val = m - 1
      · exact False.elim (hlast_case a b hab hb_ge ha0 hbm hint)
      · have hbm2 : b.val = m - 2 := by omega
        have hspa := span_mem_valAt hspan a.val a.isLt le_rfl hab.le
        have := permValAt_ne_of_sz hsz (by omega : a.val < m) (by omega) (by omega : a.val ≠ m - 2)
        have := permValAt_lt_of_sz hsz (by omega : a.val < m)
        have := span_idx_valAt hspan 0 (hsz ▸ by omega) (by omega) (by omega); omega
  · exact False.elim (hinner a b hab (by omega) hint)

lemma isSimplePerm_of_pin_gC {π : PatternPerm} {n : ℕ} (hn7 : 7 ≤ n)
    (hsz : π.size = n - 1) (h0 : permValAt π 0 = n - 3) (h1 : permValAt π 1 = n - 5)
    (hn4 : permValAt π (n - 4) = n - 4) (hn3 : permValAt π (n - 3) = n - 2)
    (hn2 : 1 ≤ permValAt π (n - 2) ∧ permValAt π (n - 2) ≤ n - 6)
    (hinner : ∀ a b : Fin π.size, a < b → 1 ≤ a.val → π.IsInterval a b → False) :
    π.IsSimplePerm := by
  rw [isSimplePerm_iff]; intro a b hint
  rcases eq_or_lt_of_le hint.le with rfl | hab; · exact Or.inl rfl
  have hab_lt : a.val < b.val := hab; have hb_sub : b.val < n - 1 := hsz ▸ b.isLt
  rcases (isInterval_iff_exists_nat_span π a b).mp hint with ⟨_, c, hspan⟩
  by_cases ha0 : a.val = 0
  · have := span_mem_valAt hspan 0 (hsz ▸ by omega) (by omega) (by omega)
    have := span_mem_valAt hspan 1 (hsz ▸ by omega) (by omega) (by omega)
    have := span_idx_valAt hspan (n - 4) (hsz ▸ by omega) (by omega) (by omega)
    rcases Nat.eq_or_lt_of_le (show b.val ≤ n - 2 by omega) with hb_n2 | hb_lt2
    · exact Or.inr ⟨ha0, by rw [hb_n2, hsz]; omega⟩
    · rcases Nat.eq_or_lt_of_le (show n - 4 ≤ b.val by omega) with hb_n4 | hb_gt4
      · by_cases hc1 : c ≤ 1
        · have := span_idx_valAt hspan (n - 2) (hsz ▸ by omega) (by omega) (by omega); omega
        · have := span_idx_valAt hspan (n - 3) (hsz ▸ by omega) (by omega) (by omega); omega
      · obtain ⟨z, hz_lt, hz_val⟩ := exists_permValAt_eq hsz (by omega : 0 < n - 1)
        have hzn2 : z ≠ n - 2 := fun h ↦ by rw [h] at hz_val; omega
        have := span_mem_valAt hspan z (hsz ▸ hz_lt) (by omega) (by omega)
        have := span_idx_valAt hspan (n - 2) (hsz ▸ by omega) (by omega) (by omega); omega
  · exact False.elim (hinner a b hab (by omega) hint)

end Papers.arxiv_2101_12061

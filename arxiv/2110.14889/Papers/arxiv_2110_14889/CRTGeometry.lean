module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, "The Kakeya Set Conjecture for
   $\mathbb{Z}/N\mathbb{Z}$ for general $N$", arXiv:2110.14889 (v3),
   https://arxiv.org/abs/2110.14889, DOI: https://doi.org/10.19086/aic.2024.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2110_14889.Defs

import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.RingTheory.Ideal.Span

/-!
# Chinese Remainder Geometry of Lines and Projective Spaces over $\mathbb{Z}/N\mathbb{Z}$

Formalizes Lemma 5.1 (`body.tex:526-528`) and the Chinese Remainder
product constructions of Manik Dhar, *"The Kakeya Set Conjecture for $\mathbb{Z}/N\mathbb{Z}$ for
general $N$"* (`arXiv:2110.14889v3`), under standard Lean axioms:

- Coordinatewise Chinese Remainder ring isomorphism
  $(\mathbb{Z}/(MN)\mathbb{Z})^n \simeq (\mathbb{Z}/M\mathbb{Z})^n \times
  (\mathbb{Z}/N\mathbb{Z})^n$ (`crtVecEquiv`) and unimodularity decomposition
  (`isUnimodular_crt_iff`).
- Projective space equivalence
  $\mathbb{P}(\mathbb{Z}/(MN)\mathbb{Z})^{n-1} \simeq \mathbb{P}(\mathbb{Z}/M\mathbb{Z})^{n-1}
  \times \mathbb{P}(\mathbb{Z}/N\mathbb{Z})^{n-1}$ (`crtProjectiveEquiv`).
- Product decomposition of affine and projective lines under `crtVecEquiv`
  (`image_crtVecEquiv_affineLine`, `image_crtVecEquiv_projectiveLine`, `projectiveLine_crt_symm`),
  together with its prime-power specialization $M = p^k$ (`fact:remainder`).
- Product of Kakeya sets across two and $r$ pairwise coprime moduli (`isKakeya_product`,
  `exists_isKakeya_prod_moduli`) and fiber Kakeya decomposition (`exists_crt_kakeya_lines`).

## Main declarations

- `crtVecEquiv`, `isUnimodular_crt_iff`
- `crtProjectiveEquiv`, `crtProjectiveEquiv_fst_eq_cast`, `crtProjectiveEquiv_snd_eq_cast`
- `image_crtVecEquiv_affineLine`, `image_crtVecEquiv_projectiveLine`, `projectiveLine_crt_symm`
- `crtVecEquivPrimePow`, `crtProjectiveEquivPrimePow`,
  `image_crtVecEquiv_projectiveLine_primePow`
- `exists_crt_kakeya_lines`, `isKakeya_product`, `exists_isKakeya_prod_moduli`

## Source correspondence

- Lemma 5.1 (`body.tex:526-528`): `crtVecEquiv`, `crtProjectiveEquiv`,
  `image_crtVecEquiv_projectiveLine`, `image_crtVecEquiv_projectiveLine_primePow`
- Section 5 line fiber decomposition (`body.tex:557-558`, `616-618`): `exists_crt_kakeya_lines`
- Corollary 1.12 CRT product step (`body.tex:105-107`): `isKakeya_product`,
  `exists_isKakeya_prod_moduli`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_14889

open Finset

/-- Coordinatewise Chinese Remainder Theorem ring isomorphism
$(\mathbb{Z}/(MN)\mathbb{Z})^n \simeq (\mathbb{Z}/M\mathbb{Z})^n \times
(\mathbb{Z}/N\mathbb{Z})^n$ for coprime $M, N$. -/
@[nolint defsWithUnderscore]
def crtVecEquiv {M N : ℕ} (hcop : Nat.Coprime M N) (n : ℕ) :
    (Fin n → ZMod (M * N)) ≃+* (Fin n → ZMod M) × (Fin n → ZMod N) where
  toFun u :=
    (fun i ↦ (ZMod.chineseRemainder hcop (u i)).1,
     fun i ↦ (ZMod.chineseRemainder hcop (u i)).2)
  invFun uv i := (ZMod.chineseRemainder hcop).symm (uv.1 i, uv.2 i)
  left_inv u := by ext i; exact (ZMod.chineseRemainder hcop).symm_apply_apply (u i)
  right_inv uv := by ext i <;> simp [(ZMod.chineseRemainder hcop).apply_symm_apply]
  map_mul' u v := by ext i <;> simp [map_mul]
  map_add' u v := by ext i <;> simp [map_add]

@[simp]
theorem crtVecEquiv_fst_apply {M N : ℕ} (hcop : Nat.Coprime M N) (n : ℕ)
    (u : Fin n → ZMod (M * N)) (i : Fin n) :
    (crtVecEquiv hcop n u).1 i = (ZMod.chineseRemainder hcop (u i)).1 := by
  rfl

@[simp]
theorem crtVecEquiv_snd_apply {M N : ℕ} (hcop : Nat.Coprime M N) (n : ℕ)
    (u : Fin n → ZMod (M * N)) (i : Fin n) :
    (crtVecEquiv hcop n u).2 i = (ZMod.chineseRemainder hcop (u i)).2 := by
  rfl

@[simp]
theorem crtVecEquiv_symm_apply {M N : ℕ} (hcop : Nat.Coprime M N) (n : ℕ)
    (uv : (Fin n → ZMod M) × (Fin n → ZMod N)) (i : Fin n) :
    (crtVecEquiv hcop n).symm uv i =
      (ZMod.chineseRemainder hcop).symm (uv.1 i, uv.2 i) := by
  rfl

private lemma ringHom_zmod_eq {A : ℕ} {R : Type*} [Ring R] (f g : ZMod A →+* R) (x : ZMod A) :
    f x = g x := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  simp only [map_intCast]

/-- First coordinate of `ZMod.chineseRemainder` agrees with `ZMod.castHom`. -/
theorem chineseRemainder_fst_eq_castHom {M N : ℕ} (hcop : Nat.Coprime M N)
    (x : ZMod (M * N)) :
    (ZMod.chineseRemainder hcop x).1 = ZMod.castHom (dvd_mul_right M N) (ZMod M) x := by
  exact ringHom_zmod_eq
    ((RingHom.fst (ZMod M) (ZMod N)).comp (ZMod.chineseRemainder hcop).toRingHom)
    (ZMod.castHom (dvd_mul_right M N) (ZMod M)) x

/-- Second coordinate of `ZMod.chineseRemainder` agrees with `ZMod.castHom`. -/
theorem chineseRemainder_snd_eq_castHom {M N : ℕ} (hcop : Nat.Coprime M N)
    (x : ZMod (M * N)) :
    (ZMod.chineseRemainder hcop x).2 = ZMod.castHom (dvd_mul_left N M) (ZMod N) x := by
  exact ringHom_zmod_eq
    ((RingHom.snd (ZMod M) (ZMod N)).comp (ZMod.chineseRemainder hcop).toRingHom)
    (ZMod.castHom (dvd_mul_left N M) (ZMod N)) x

/-- First projection of `crtVecEquiv` agrees coordinatewise with modular reduction modulo $M$. -/
theorem crtVecEquiv_fst_eq_castHom {M N : ℕ} (hcop : Nat.Coprime M N) (n : ℕ)
    (u : Fin n → ZMod (M * N)) :
    (crtVecEquiv hcop n u).1 = fun i ↦ ZMod.castHom (dvd_mul_right M N) (ZMod M) (u i) := by
  ext i; exact chineseRemainder_fst_eq_castHom hcop (u i)

/-- Second projection of `crtVecEquiv` agrees coordinatewise with modular reduction modulo $N$. -/
theorem crtVecEquiv_snd_eq_castHom {M N : ℕ} (hcop : Nat.Coprime M N) (n : ℕ)
    (u : Fin n → ZMod (M * N)) :
    (crtVecEquiv hcop n u).2 = fun i ↦ ZMod.castHom (dvd_mul_left N M) (ZMod N) (u i) := by
  ext i; exact chineseRemainder_snd_eq_castHom hcop (u i)

/-- Scalar multiplication compatibility under `crtVecEquiv`. -/
theorem crtVecEquiv_smul {M N : ℕ} (hcop : Nat.Coprime M N) (n : ℕ)
    (lam : ZMod (M * N)) (u : Fin n → ZMod (M * N)) :
    crtVecEquiv hcop n (lam • u) =
      ((ZMod.chineseRemainder hcop lam).1 • (crtVecEquiv hcop n u).1,
       (ZMod.chineseRemainder hcop lam).2 • (crtVecEquiv hcop n u).2) := by
  ext i <;>
  [change (ZMod.chineseRemainder hcop (lam * u i)).1 = _;
   change (ZMod.chineseRemainder hcop (lam * u i)).2 = _] <;>
  · rw [map_mul]; rfl

private def crtUnitsEquiv {M N : ℕ} (hcop : Nat.Coprime M N) :
    (ZMod (M * N))ˣ ≃* (ZMod M)ˣ × (ZMod N)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits

private lemma crtVecEquiv_units_smul {M N n : ℕ} (hcop : Nat.Coprime M N)
    (c : (ZMod (M * N))ˣ) (u : Fin n → ZMod (M * N)) :
    crtVecEquiv hcop n (c • u) =
      ((crtUnitsEquiv hcop c).1 • (crtVecEquiv hcop n u).1,
       (crtUnitsEquiv hcop c).2 • (crtVecEquiv hcop n u).2) := by
  change crtVecEquiv hcop n ((c : ZMod (M * N)) • u) = _; rw [crtVecEquiv_smul]; rfl

/-- Unimodularity over $MN$ ($1 \le M, 1 \le N$, $\gcd(M, N) = 1$) is equivalent to
unimodularity of both CRT projections modulo $M$ and modulo $N$. -/
theorem isUnimodular_crt_iff {M N n : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hcop : Nat.Coprime M N)
    (u : Fin n → ZMod (M * N)) :
    IsUnimodular (M * N) n u ↔
      IsUnimodular M n (crtVecEquiv hcop n u).1 ∧
        IsUnimodular N n (crtVecEquiv hcop n u).2 := by
  have hMN : 1 ≤ M * N := Nat.mul_pos hM hN
  rw [isUnimodular_iff_ideal_span_eq_top hMN, isUnimodular_iff_ideal_span_eq_top hM,
    isUnimodular_iff_ideal_span_eq_top hN]
  simp only [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
  let φ := ZMod.chineseRemainder hcop
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨⟨fun i ↦ (φ (c i)).1, ?_⟩, ⟨fun i ↦ (φ (c i)).2, ?_⟩⟩
    · simpa [φ, map_sum, map_mul, Prod.fst_sum, Prod.fst_mul] using congrArg (fun x ↦ (φ x).1) hc
    · simpa [φ, map_sum, map_mul, Prod.snd_sum, Prod.snd_mul] using congrArg (fun x ↦ (φ x).2) hc
  · rintro ⟨⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩⟩
    refine ⟨fun i ↦ φ.symm (c₀ i, c₁ i), φ.injective ?_⟩
    rw [map_sum, map_one]; ext
    · simpa [Prod.fst_sum, map_mul, Prod.fst_mul, φ.apply_symm_apply] using hc₀
    · simpa [Prod.snd_sum, map_mul, Prod.snd_mul, φ.apply_symm_apply] using hc₁

/-- Chinese Remainder equivalence of projective spaces
$\mathbb{P}(\mathbb{Z}/(MN)\mathbb{Z})^{n-1} \simeq \mathbb{P}(\mathbb{Z}/M\mathbb{Z})^{n-1}
\times \mathbb{P}(\mathbb{Z}/N\mathbb{Z})^{n-1}$ for coprime $M, N \ge 1$. -/
@[nolint defsWithUnderscore]
noncomputable def crtProjectiveEquiv {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hcop : Nat.Coprime M N) (n : ℕ) :
    ProjectiveSpaceZMod (M * N) n ≃ ProjectiveSpaceZMod M n × ProjectiveSpaceZMod N n where
  toFun d :=
    (ProjectiveSpaceZMod.cast (Nat.mul_pos hM hN) hM (dvd_mul_right M N) d,
     ProjectiveSpaceZMod.cast (Nat.mul_pos hM hN) hN (dvd_mul_left N M) d)
  invFun p :=
    ProjectiveSpaceZMod.mk ((crtVecEquiv hcop n).symm (p.1.rep, p.2.rep))
      ((isUnimodular_crt_iff hM hN hcop _).mpr
        (by simpa [(crtVecEquiv hcop n).apply_symm_apply] using
          ⟨p.1.rep_isUnimodular, p.2.rep_isUnimodular⟩))
  left_inv d := by
    let d₀ := ProjectiveSpaceZMod.cast (Nat.mul_pos hM hN) hM (dvd_mul_right M N) d
    let d₁ := ProjectiveSpaceZMod.cast (Nat.mul_pos hM hN) hN (dvd_mul_left N M) d
    have hd₀ : ProjectiveSpaceZMod.mk (crtVecEquiv hcop n d.rep).1
        ((isUnimodular_crt_iff hM hN hcop d.rep).mp d.rep_isUnimodular).1 = d₀ := by
      change _ = ProjectiveSpaceZMod.cast _ _ _ d
      conv_rhs => rw [← ProjectiveSpaceZMod.mk_rep d, ProjectiveSpaceZMod.cast_mk]
      congr 1
      exact crtVecEquiv_fst_eq_castHom hcop n d.rep
    have hd₁ : ProjectiveSpaceZMod.mk (crtVecEquiv hcop n d.rep).2
        ((isUnimodular_crt_iff hM hN hcop d.rep).mp d.rep_isUnimodular).2 = d₁ := by
      change _ = ProjectiveSpaceZMod.cast _ _ _ d
      conv_rhs => rw [← ProjectiveSpaceZMod.mk_rep d, ProjectiveSpaceZMod.cast_mk]
      congr 1
      exact crtVecEquiv_snd_eq_castHom hcop n d.rep
    obtain ⟨c₀, hc₀⟩ := ProjectiveSpaceZMod.exists_units_smul_rep _ hd₀
    obtain ⟨c₁, hc₁⟩ := ProjectiveSpaceZMod.exists_units_smul_rep _ hd₁
    conv_rhs => rw [← ProjectiveSpaceZMod.mk_rep d]
    refine (ProjectiveSpaceZMod.mk_eq_mk_iff _ _).mpr ⟨(crtUnitsEquiv hcop).symm (c₀, c₁), ?_⟩
    apply (crtVecEquiv hcop n).injective
    rw [crtVecEquiv_units_smul, (crtUnitsEquiv hcop).apply_symm_apply,
      (crtVecEquiv hcop n).apply_symm_apply]
    ext i
    · exact congrFun hc₀ i
    · exact congrFun hc₁ i
  right_inv := by
    rintro ⟨d₀, d₁⟩
    ext
    · dsimp only
      rw [ProjectiveSpaceZMod.cast_mk]
      conv_rhs => rw [← ProjectiveSpaceZMod.mk_rep d₀]
      congr 1
      rw [← crtVecEquiv_fst_eq_castHom hcop n]
      exact congrArg Prod.fst ((crtVecEquiv hcop n).apply_symm_apply (d₀.rep, d₁.rep))
    · dsimp only
      rw [ProjectiveSpaceZMod.cast_mk]
      conv_rhs => rw [← ProjectiveSpaceZMod.mk_rep d₁]
      congr 1
      rw [← crtVecEquiv_snd_eq_castHom hcop n]
      exact congrArg Prod.snd ((crtVecEquiv hcop n).apply_symm_apply (d₀.rep, d₁.rep))

/-- First coordinate of `crtProjectiveEquiv` agrees with `ProjectiveSpaceZMod.cast` modulo $M$. -/
theorem crtProjectiveEquiv_fst_eq_cast {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hcop : Nat.Coprime M N) {n : ℕ} (d : ProjectiveSpaceZMod (M * N) n) :
    (crtProjectiveEquiv hM hN hcop n d).1 =
      ProjectiveSpaceZMod.cast (Nat.mul_pos hM hN) hM (dvd_mul_right M N) d := by
  rfl

/-- Second coordinate of `crtProjectiveEquiv` agrees with `ProjectiveSpaceZMod.cast` modulo
$N$. -/
theorem crtProjectiveEquiv_snd_eq_cast {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hcop : Nat.Coprime M N) {n : ℕ} (d : ProjectiveSpaceZMod (M * N) n) :
    (crtProjectiveEquiv hM hN hcop n d).2 =
      ProjectiveSpaceZMod.cast (Nat.mul_pos hM hN) hN (dvd_mul_left N M) d := by
  rfl

@[simp]
theorem crtProjectiveEquiv_mk {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hcop : Nat.Coprime M N)
    {n : ℕ} (u : Fin n → ZMod (M * N)) (hu : IsUnimodular (M * N) n u) :
    crtProjectiveEquiv hM hN hcop n (ProjectiveSpaceZMod.mk u hu) =
      (ProjectiveSpaceZMod.mk (crtVecEquiv hcop n u).1
         ((isUnimodular_crt_iff hM hN hcop u).mp hu).1,
       ProjectiveSpaceZMod.mk (crtVecEquiv hcop n u).2
         ((isUnimodular_crt_iff hM hN hcop u).mp hu).2) := by
  ext
  · rw [crtProjectiveEquiv_fst_eq_cast, ProjectiveSpaceZMod.cast_mk]
    dsimp only
    congr 1
    exact (crtVecEquiv_fst_eq_castHom hcop n u).symm
  · rw [crtProjectiveEquiv_snd_eq_cast, ProjectiveSpaceZMod.cast_mk]
    dsimp only
    congr 1
    exact (crtVecEquiv_snd_eq_castHom hcop n u).symm

@[simp]
theorem crtProjectiveEquiv_symm_mk {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hcop : Nat.Coprime M N)
    {n : ℕ} (u₀ : Fin n → ZMod M) (hu₀ : IsUnimodular M n u₀)
    (u₁ : Fin n → ZMod N) (hu₁ : IsUnimodular N n u₁) :
    (crtProjectiveEquiv hM hN hcop n).symm
        (ProjectiveSpaceZMod.mk u₀ hu₀, ProjectiveSpaceZMod.mk u₁ hu₁) =
      ProjectiveSpaceZMod.mk ((crtVecEquiv hcop n).symm (u₀, u₁))
        ((isUnimodular_crt_iff hM hN hcop _).mpr
          (by simpa [(crtVecEquiv hcop n).apply_symm_apply] using ⟨hu₀, hu₁⟩)) := by
  apply (crtProjectiveEquiv hM hN hcop n).injective
  rw [(crtProjectiveEquiv hM hN hcop n).apply_symm_apply, crtProjectiveEquiv_mk]
  ext <;>
  · congr 1
    simp [(crtVecEquiv hcop n).apply_symm_apply]

/-- Under `crtVecEquiv`, every affine line in $(\mathbb{Z}/(MN)\mathbb{Z})^n$ maps to the product
of its projected affine lines in $(\mathbb{Z}/M\mathbb{Z})^n$ and $(\mathbb{Z}/N\mathbb{Z})^n$. -/
theorem image_crtVecEquiv_affineLine {M N n : ℕ} [NeZero M] [NeZero N]
    (hcop : Nat.Coprime M N) (a u : Fin n → ZMod (M * N)) :
    (affineLine a u).image (crtVecEquiv hcop n) =
      affineLine (crtVecEquiv hcop n a).1 (crtVecEquiv hcop n u).1 ×ˢ
        affineLine (crtVecEquiv hcop n a).2 (crtVecEquiv hcop n u).2 := by
  ext ⟨x₀, x₁⟩
  simp only [mem_image, mem_product, mem_affineLine_iff]
  constructor
  · rintro ⟨x, ⟨lam, rfl⟩, hcrt⟩
    let lamCrt := ZMod.chineseRemainder hcop lam
    have hmap : crtVecEquiv hcop n (a + lam • u) =
        ((crtVecEquiv hcop n a).1 + lamCrt.1 • (crtVecEquiv hcop n u).1,
         (crtVecEquiv hcop n a).2 + lamCrt.2 • (crtVecEquiv hcop n u).2) := by
      rw [map_add, crtVecEquiv_smul]; rfl
    rw [hmap, Prod.mk.injEq] at hcrt
    exact ⟨⟨lamCrt.1, hcrt.1⟩, ⟨lamCrt.2, hcrt.2⟩⟩
  · rintro ⟨⟨lam₀, rfl⟩, ⟨lam₁, rfl⟩⟩
    let lam : ZMod (M * N) := (ZMod.chineseRemainder hcop).symm (lam₀, lam₁)
    refine ⟨a + lam • u, ⟨lam, rfl⟩, ?_⟩
    rw [map_add, crtVecEquiv_smul]
    ext i <;> simp [lam, (ZMod.chineseRemainder hcop).apply_symm_apply]

/-- Under `crtVecEquiv`, any projective line in $(\mathbb{Z}/(MN)\mathbb{Z})^n$ decomposes as the
Cartesian product of projective lines in $(\mathbb{Z}/M\mathbb{Z})^n$ and
$(\mathbb{Z}/N\mathbb{Z})^n$. -/
theorem image_crtVecEquiv_projectiveLine {M N n : ℕ} [NeZero M] [NeZero N]
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hcop : Nat.Coprime M N)
    (a : Fin n → ZMod (M * N)) (a₀ : Fin n → ZMod M) (a₁ : Fin n → ZMod N)
    (d : ProjectiveSpaceZMod (M * N) n)
    (d₀ : ProjectiveSpaceZMod M n) (d₁ : ProjectiveSpaceZMod N n)
    (ha : crtVecEquiv hcop n a = (a₀, a₁))
    (hd : crtProjectiveEquiv hM hN hcop n d = (d₀, d₁)) :
    (projectiveLine a d).image (crtVecEquiv hcop n) =
      projectiveLine a₀ d₀ ×ˢ projectiveLine a₁ d₁ := by
  rw [← ProjectiveSpaceZMod.mk_rep d] at hd ⊢
  rw [crtProjectiveEquiv_mk, Prod.mk.injEq] at hd
  rcases hd with ⟨rfl, rfl⟩
  have ha₀ : (crtVecEquiv hcop n a).1 = a₀ := congrArg Prod.fst ha
  have ha₁ : (crtVecEquiv hcop n a).2 = a₁ := congrArg Prod.snd ha
  rw [projectiveLine_mk, projectiveLine_mk, projectiveLine_mk,
    image_crtVecEquiv_affineLine, ha₀, ha₁]

/-- A projective line in $(\mathbb{Z}/(MN)\mathbb{Z})^n$ equals the inverse CRT image of the
product of projective lines in $(\mathbb{Z}/M\mathbb{Z})^n$ and $(\mathbb{Z}/N\mathbb{Z})^n$. -/
theorem projectiveLine_crt_symm {M N n : ℕ} [NeZero M] [NeZero N]
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hcop : Nat.Coprime M N)
    (a₀ : Fin n → ZMod M) (a₁ : Fin n → ZMod N)
    (d₀ : ProjectiveSpaceZMod M n) (d₁ : ProjectiveSpaceZMod N n) :
    projectiveLine ((crtVecEquiv hcop n).symm (a₀, a₁))
        ((crtProjectiveEquiv hM hN hcop n).symm (d₀, d₁)) =
      (projectiveLine a₀ d₀ ×ˢ projectiveLine a₁ d₁).image (crtVecEquiv hcop n).symm := by
  have himg := image_crtVecEquiv_projectiveLine hM hN hcop
    ((crtVecEquiv hcop n).symm (a₀, a₁)) a₀ a₁
    ((crtProjectiveEquiv hM hN hcop n).symm (d₀, d₁)) d₀ d₁
    ((crtVecEquiv hcop n).apply_symm_apply (a₀, a₁))
    ((crtProjectiveEquiv hM hN hcop n).apply_symm_apply (d₀, d₁))
  rw [← himg, Finset.image_image]
  ext x; simp [(crtVecEquiv hcop n).symm_apply_apply]

/-- Prime-power specialization of `crtVecEquiv` for $M = p^k$ with $p$ coprime to $N$. -/
@[nolint defsWithUnderscore]
def crtVecEquivPrimePow {p k N : ℕ} (hcop : Nat.Coprime p N) (n : ℕ) :
    (Fin n → ZMod (p ^ k * N)) ≃+* (Fin n → ZMod (p ^ k)) × (Fin n → ZMod N) :=
  crtVecEquiv (hcop.pow_left k) n

/-- Prime-power specialization of `crtProjectiveEquiv` for $M = p^k$ with $p$ prime and coprime to
$N \ge 1$. -/
@[nolint defsWithUnderscore]
noncomputable def crtProjectiveEquivPrimePow {p k N : ℕ} (hp : p.Prime) (hN : 1 ≤ N)
    (hcop : Nat.Coprime p N) (n : ℕ) :
    ProjectiveSpaceZMod (p ^ k * N) n ≃
      ProjectiveSpaceZMod (p ^ k) n × ProjectiveSpaceZMod N n :=
  crtProjectiveEquiv (Nat.one_le_pow k p hp.pos) hN (hcop.pow_left k) n

/-- Prime-power specialization of `image_crtVecEquiv_projectiveLine` for $M = p^k$. -/
theorem image_crtVecEquiv_projectiveLine_primePow {p k N n : ℕ} (hp : p.Prime) [NeZero N]
    (hcop : Nat.Coprime p N)
    (a : Fin n → ZMod (p ^ k * N)) (a₀ : Fin n → ZMod (p ^ k)) (a₁ : Fin n → ZMod N)
    (d : ProjectiveSpaceZMod (p ^ k * N) n)
    (d₀ : ProjectiveSpaceZMod (p ^ k) n) (d₁ : ProjectiveSpaceZMod N n)
    (ha : crtVecEquivPrimePow hcop n a = (a₀, a₁))
    (hd : crtProjectiveEquivPrimePow hp NeZero.one_le hcop n d = (d₀, d₁)) :
    have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
    (projectiveLine a d).image (crtVecEquivPrimePow hcop n) =
      projectiveLine a₀ d₀ ×ˢ projectiveLine a₁ d₁ := by
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
  exact image_crtVecEquiv_projectiveLine (Nat.one_le_pow k p hp.pos) NeZero.one_le
    (hcop.pow_left k) a a₀ a₁ d d₀ d₁ ha hd

/-- For any Kakeya set $S$ in $(\mathbb{Z}/(MN)\mathbb{Z})^n$, choosing a line in $S$ for each
direction yields component base points $a_0(d_0, d_1), a_1(d_0, d_1)$ such that the CRT product
lines lie in $S$ and, for every fixed $d_0$, $\bigcup_{d_1} L_1(d_0, d_1)$ is a Kakeya set in
$(\mathbb{Z}/N\mathbb{Z})^n$. -/
theorem exists_crt_kakeya_lines {M N n : ℕ} [NeZero M] [NeZero N]
    (hcop : Nat.Coprime M N) {S : Finset (Fin n → ZMod (M * N))}
    (hS : IsKakeya (M * N) n S) :
    ∃ (a₀ : ProjectiveSpaceZMod M n → ProjectiveSpaceZMod N n → (Fin n → ZMod M))
      (a₁ : ProjectiveSpaceZMod M n → ProjectiveSpaceZMod N n → (Fin n → ZMod N)),
      (∀ (d₀ : ProjectiveSpaceZMod M n) (d₁ : ProjectiveSpaceZMod N n),
        (projectiveLine (a₀ d₀ d₁) d₀ ×ˢ projectiveLine (a₁ d₀ d₁) d₁).image
          (crtVecEquiv hcop n).symm ⊆ S) ∧
      (∀ d₀ : ProjectiveSpaceZMod M n,
        IsKakeya N n (Finset.univ.biUnion fun d₁ ↦ projectiveLine (a₁ d₀ d₁) d₁)) := by
  have hM : 1 ≤ M := NeZero.one_le
  have hN : 1 ≤ N := NeZero.one_le
  rw [isKakeya_iff] at hS
  choose a ha using hS
  let f := fun (d₀ : ProjectiveSpaceZMod M n) (d₁ : ProjectiveSpaceZMod N n) ↦
    crtVecEquiv hcop n (a ((crtProjectiveEquiv hM hN hcop n).symm (d₀, d₁)))
  refine ⟨fun d₀ d₁ ↦ (f d₀ d₁).1, fun d₀ d₁ ↦ (f d₀ d₁).2, ?_, ?_⟩
  · intro d₀ d₁
    rw [← projectiveLine_crt_symm hM hN hcop]
    have heq : (crtVecEquiv hcop n).symm ((f d₀ d₁).1, (f d₀ d₁).2) =
        a ((crtProjectiveEquiv hM hN hcop n).symm (d₀, d₁)) := by
      simp [f, (crtVecEquiv hcop n).symm_apply_apply]
    rw [heq]; exact ha ((crtProjectiveEquiv hM hN hcop n).symm (d₀, d₁))
  · intro d₀; rw [isKakeya_iff]; intro d₁
    exact ⟨(f d₀ d₁).2, Finset.subset_biUnion_of_mem
      (fun d₁' ↦ projectiveLine (f d₀ d₁').2 d₁') (Finset.mem_univ d₁)⟩

/-- Product of Kakeya sets in $(\mathbb{Z}/M\mathbb{Z})^n$ and $(\mathbb{Z}/N\mathbb{Z})^n$ for
coprime $M, N$ is a Kakeya set in $(\mathbb{Z}/(MN)\mathbb{Z})^n$ of cardinality
$|S_0| \cdot |S_1|$. -/
theorem isKakeya_product {M N n : ℕ} [NeZero M] [NeZero N]
    (hcop : Nat.Coprime M N)
    {S₀ : Finset (Fin n → ZMod M)} {S₁ : Finset (Fin n → ZMod N)}
    (hS₀ : IsKakeya M n S₀) (hS₁ : IsKakeya N n S₁) :
    let S := (S₀ ×ˢ S₁).image (crtVecEquiv hcop n).symm
    IsKakeya (M * N) n S ∧ S.card = S₀.card * S₁.card := by
  have hM : 1 ≤ M := NeZero.one_le
  have hN : 1 ≤ N := NeZero.one_le
  rw [isKakeya_iff] at hS₀ hS₁
  refine ⟨?_, ?_⟩
  · rw [isKakeya_iff]; intro d
    let d₀ := (crtProjectiveEquiv hM hN hcop n d).1
    let d₁ := (crtProjectiveEquiv hM hN hcop n d).2
    obtain ⟨a₀, ha₀⟩ := hS₀ d₀
    obtain ⟨a₁, ha₁⟩ := hS₁ d₁
    refine ⟨(crtVecEquiv hcop n).symm (a₀, a₁), ?_⟩
    have hd : (crtProjectiveEquiv hM hN hcop n).symm (d₀, d₁) = d :=
      (crtProjectiveEquiv hM hN hcop n).symm_apply_apply d
    rw [← hd, projectiveLine_crt_symm hM hN hcop]
    exact Finset.image_subset_image (Finset.product_subset_product ha₀ ha₁)
  · rw [Finset.card_image_of_injective _ (crtVecEquiv hcop n).symm.injective, Finset.card_product]

private lemma isKakeya_congr_mod {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂] (heq : M₁ = M₂)
    {S : Finset (Fin n → ZMod M₁)} (hS : IsKakeya M₁ n S) :
    ∃ T : Finset (Fin n → ZMod M₂), IsKakeya M₂ n T ∧ T.card = S.card := by
  subst heq; exact ⟨S, hS, rfl⟩

/-- Iterated Chinese Remainder product of Kakeya sets across $r$ pairwise coprime moduli
$M_0, \dots, M_{r-1}$. -/
theorem exists_isKakeya_prod_moduli {r n : ℕ} (M : Fin r → ℕ) [∀ i, NeZero (M i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (M i) (M j))
    (S : ∀ i : Fin r, Finset (Fin n → ZMod (M i)))
    (hS : ∀ i : Fin r, IsKakeya (M i) n (S i)) :
    have : NeZero (∏ i : Fin r, M i) :=
      ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ NeZero.ne (M i)⟩
    ∃ T : Finset (Fin n → ZMod (∏ i : Fin r, M i)),
      IsKakeya (∏ i : Fin r, M i) n T ∧ T.card = ∏ i : Fin r, (S i).card := by
  induction r with
  | zero =>
    have : NeZero (∏ i : Fin 0, M i) := ⟨by simp⟩
    refine ⟨Finset.univ, ?_, ?_⟩
    · rw [isKakeya_iff]
      intro d
      exact ⟨0, Finset.subset_univ _⟩
    · simp only [Finset.card_univ, Finset.univ_eq_empty, Finset.prod_empty]
      change Fintype.card (Fin n → ZMod 1) = 1
      simp
  | succ r ih =>
    have hcop' : Pairwise fun i j : Fin r ↦ Nat.Coprime (M i.succ) (M j.succ) :=
      fun i j hij ↦ hcop ((Fin.succ_injective r).ne hij)
    have hprod_ne : (∏ j : Fin r, M j.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ NeZero.ne (M j.succ)
    have : NeZero (∏ j : Fin r, M j.succ) := ⟨hprod_ne⟩
    obtain ⟨T', hT'_kak, hT'_card⟩ := ih (fun j ↦ M j.succ) hcop'
      (fun j ↦ S j.succ) (fun j ↦ hS j.succ)
    have hcop0 : Nat.Coprime (M 0) (∏ j : Fin r, M j.succ) :=
      Nat.coprime_prod_right_iff.mpr fun j _ ↦ hcop (Fin.succ_ne_zero j).symm
    obtain ⟨hprod_kak, hprod_card⟩ := isKakeya_product hcop0 (hS 0) hT'_kak
    have : NeZero (∏ i : Fin (r + 1), M i) :=
      ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ NeZero.ne (M i)⟩
    obtain ⟨T, hT_kak, hT_card⟩ :=
      isKakeya_congr_mod (Fin.prod_univ_succ M).symm hprod_kak
    refine ⟨T, hT_kak, ?_⟩
    rw [hT_card, hprod_card, hT'_card, Fin.prod_univ_succ]

end Papers.arxiv_2110_14889

import Lib.NumberField.Ideal.LatticeBasis
import New.Faltings.Shafarevich.Hypersurfaces.SmallTranslate

/-!
# An effective analogue of Shafarevich's conjecture for smooth hypersurfaces

This is the main file of the folder; its theorems apply the log tensor bound. Let `K` be a number
field, `S` a finite set of primes and `cond S = 1 + ∑_{v ∈ S} log N v + log |D_K|`. A *transform* of
a form `F` of degree `d ≥ 3` in `n` variables is `a • F ∘ g`, with `a ∈ Kˣ` and `g ∈ GL_n(K)`, and
`F` has good reduction at `v` if some transform is `v`-integral with smooth reduction. Put
`κ = (2 [K : ℚ]) ^ ack 8 (n + d)`. A form with good reduction outside `S` has a transform with
coefficients of height at most `κ * cond S`, relative to `K` (`exists_logHeight₁_coeff_le`), and up
to transforms there are at most `exp (κ * cond S)` such forms (`exists_finset_card_le_exp_cond`).

The local transforms are glued to one that is smooth outside a set of comparable conductor
(`exists_forall_isSmoothOver`). The bound of `SmallTranslate` applies to it, and Northcott's theorem
counts. The words are those of the glossary in `SmallTranslate`, with the scale written `σ`; a
*translate* is a transform with `a = 1`. The theorems write forms as polynomials; the proof writes
them as vectors of coefficients (`Form`) and uses `pullback`.
-/

open MvPolynomial Form NumberField Real IsDedekindDomain Module Hypersurface Size GrowthScale

namespace Shafarevich.Hypersurface

variable {K : Type} [Field K] [NumberField K] {n d : ℕ} {F : Form K n d}

omit [NumberField K] in
/-- The transform `a F(g x)` is the polynomial of the form `a • F.pullback g`. -/
theorem smul_aeval_toMvPolynomial (a : Kˣ) (g : Matrix (Fin n) (Fin n) K) :
    a • aeval g.toMvPolynomial F.poly = (a.val • F.pullback g).poly := by
  rw [map_smul, poly_pullback, Units.smul_def]

/-- If `F` has good reduction at `v`, then some `a • F ∘ g` with `a ∈ Kˣ` and `g ∈ GL_n(K)` is a
form that is integral and smooth at `v`. -/
theorem exists_isSmoothOver {v : HeightOneSpectrum (𝓞 K)} (good : F.poly.HasGoodReduction v) :
    ∃ (g : GL (Fin n) K) (a : Kˣ), IsSmoothOver v.valuationRing (a.val • F.pullback g) := by
  -- The integral polynomial `F₀` is a form `G`.
  set O := v.valuationRing
  obtain ⟨a, g, F₀, eq, smooth : IsSmoothForm F₀⟩ := good
  replace eq : F₀.map O.subtype = (a.val • F.pullback g).poly :=
    eq.trans (smul_aeval_toMvPolynomial ..)
  have homogeneous : F₀.IsHomogeneous d := .of_map O.subtype_injective (eq ▸ isHomogeneous_poly _)
  obtain ⟨G, rfl⟩ : ∃ G : Form O n d, G.poly = F₀ := ⟨_, poly_ofPoly homogeneous⟩
  have smooth_G : IsSmoothOver O (O.subtype ∘ G) := (isSmooth_iff.2 smooth).isSmoothOver (·.2)
  have coe_eq : O.subtype ∘ G = a.val • F.pullback g := poly_injective (by rwa [← map_poly])
  exact ⟨g, a, coe_eq ▸ smooth_G⟩

variable {σ : GrowthScale} {S : Finset (HeightOneSpectrum (𝓞 K))}

/-- **One model with good reduction outside few primes.** Let each prime `v ∉ S` have a transform
`a F(g x)`, `a ∈ Kˣ`, `g ∈ GL_n(K)`, that is smooth at `v`: it has `v`-integral coefficients and its
reduction defines a smooth hypersurface. Then one transform `a F(γ x)` is smooth at all primes
outside a finite set `S'` of comparable conductor: `cond S' ≤ ([K : ℚ] + 2) ^ σ (n + 11) * cond S`.
More primes are needed because the lattice that the local `g` define need not be free; a short basis
from Minkowski's theorem generates it outside a few primes (`exists_gluing_cond_le`). -/
theorem exists_forall_isSmoothOver (good : ∀ v ∉ S, F.poly.HasGoodReduction v) :
    ∃ (a : Kˣ) (γ : GL (Fin n) K) (S' : Finset (HeightOneSpectrum (𝓞 K))),
      cond S' ≤ σ.exp (finrank ℚ K + 2) (n + 11) * cond S ∧
        ∀ v ∉ S', IsSmoothOver v.valuationRing (a.val • F.pullback γ) := by
  -- Glue the local substitutions. The condition `Q v g` spreads from one prime to almost all, and
  -- an integral substitution preserves it.
  let Q (v : HeightOneSpectrum (𝓞 K)) (g : GL (Fin n) K) :=
    ∃ a : Kˣ, IsSmoothOver v.valuationRing (a.val • F.pullback g)
  have spreads_Q (v g) : Q v g → ∀ᶠ w in .cofinite, Q w g := fun ⟨a, ha⟩ ↦
    ha.isSmooth.eventually_definesSmoothSystemOver.mono fun _ smooth ↦ ⟨a, smooth⟩
  have mul_Q (v g) : Q v g → ∀ h : GL (Fin n) v.valuationRing,
      Q v (g * h.map v.valuationRing.subtype) := fun ⟨a, ha⟩ h ↦
    ⟨a, by simpa [pullback_mul] using ha.pullback h⟩
  obtain ⟨γ, T, cond_T : cond T ≤ σ.exp (finrank ℚ K + 2) (n + 9) * cond S, hγ : ∀ v ∉ T, Q v γ⟩ :=
    exists_gluing_cond_le
      (fun v hv ↦ exists_isSmoothOver (good v hv)) spreads_Q mul_Q
  -- Glue the local scalars, which are the determinants of `1 × 1` matrices.
  let P (v : HeightOneSpectrum (𝓞 K)) (g : GL (Fin 1) K) :=
    IsSmoothOver v.valuationRing (g.det.val • F.pullback γ)
  have good_P (v) (hv : v ∉ T) : ∃ g, P v g :=
    (hγ v hv).elim fun a ha ↦ ⟨.scalar (Fin 1) a, by simpa [P] using ha⟩
  have mul_P (v g) (hg : P v g) (h : GL (Fin 1) v.valuationRing) :
      P v (g * h.map v.valuationRing.subtype) := by
    simp only [P, map_mul, mul_comm g.det, Units.val_mul, mul_smul,
      Matrix.GeneralLinearGroup.map_det]
    exact hg.smul h.det
  obtain ⟨c, S', cond_S' : cond S' ≤ σ.exp (finrank ℚ K + 2) (1 + 9) * cond T,
      hc : ∀ v ∉ S', P v c⟩ :=
    exists_gluing_cond_le good_P
      (fun _ _ hg ↦ hg.isSmooth.eventually_definesSmoothSystemOver) mul_P
  exact ⟨c.det, γ, S', cond_S'.trans (mul_le_pow_mul_cond le_rfl cond_T), hc⟩

/-- **A form with good reduction has a transform of small height.** Let `F` be homogeneous of degree
`d ≥ 3` in `n` variables with good reduction outside `S`. Let `σ` be a sequence of bounds so fast
that `x ≤ σ s` implies `ack 6 x ≤ σ.dim (s + 1)`. Then some transform `a F(g x)` over `K` has degree
at most `d` and coefficients of absolute height at most
`([K : ℚ] + 2) ^ σ (σ (n + d + 40) + 1) * cond S`, which is what `lowNumbersOfLevel` means. -/
theorem exists_coeff_mem_lowNumbersOfLevel {F : MvPolynomial (Fin n) K} (hF : F.IsHomogeneous d)
    (good : ∀ v ∉ S, F.HasGoodReduction v)
    (hσ : σ.Absorbs (ack 6)) (hd : 3 ≤ d) :
    ∃ (a : Kˣ) (g : GL (Fin n) K), (a • aeval g.val.toMvPolynomial F).totalDegree ≤ d ∧
      ∀ α, (a • aeval g.val.toMvPolynomial F).coeff α ∈
        lowNumbersOfLevel S σ (σ (n + d + 40) + 1) := by
  -- Take a translate of small height of an integral model `y`.
  obtain ⟨F, rfl⟩ : ∃ F₀ : Form K n d, F₀.poly = F := ⟨_, poly_ofPoly hF⟩
  have one_le : 1 ≤ cond S := one_le_cond
  set e := σ (n + d + 40)
  obtain ⟨a, γ, S', cond_le : cond S' ≤ σ.exp (finrank ℚ K + 2) (n + 11) * cond S, smooth⟩ :=
    exists_forall_isSmoothOver good
  set y := a.val • F.pullback γ
  obtain ⟨δ, low : ∀ α : Exponent n d, y.pullback δ.val α ∈ lowNumbersOfLevel S' σ e⟩ :=
    exists_pullback_mem_lowNumbersOfLevel hd hσ smooth
  refine ⟨a, γ * δ, ?_⟩
  rw [smul_aeval_toMvPolynomial, Units.val_mul, pullback_mul, ← map_smul]
  refine ⟨(isHomogeneous_poly _).totalDegree_le,
    forall_coeff_poly (P := fun _ c ↦ c ∈ lowNumbersOfLevel S σ (e + 1))
      (fun _ _ ↦ ?_) fun α ↦ ?_⟩
  · -- The coefficient `0` of a monomial of another degree has height zero.
    simpa using by positivity
  -- Passing from `S'` to `S` raises the level.
  have level : n + d + 40 ≤ e := σ.strictMono.le_apply
  exact lowNumbersOfLevel_subset_of_cond_le cond_le (by omega) (low α)

variable (hd : 3 ≤ d)
include hd

/-- On the scale `σ = ack 7` the exponent `σ (σ (n + d + 40) + 7)` is at most `ack 8 (n + d)`. -/
theorem pow_ack_mul_cond_le : (2 * finrank ℚ K) ^ ack 7 (ack 7 (n + d + 40) + 7) * cond S ≤
    (2 * finrank ℚ K) ^ ack 8 (n + d) * cond S := by
  obtain ⟨g, eq⟩ : ∃ g, n + d = g + 2 := ⟨n + d - 2, by omega⟩
  rw [eq]
  exact two_mul_pow_mul_cond_mono (Growth.ack_ack_add_le_ack_succ (by omega))

/-- **The height of a hypersurface with good reduction.** A form of degree `d ≥ 3` in `n` variables
with good reduction outside `S` has a transform with coefficients of height, relative to `K`, at
most `(2 [K : ℚ]) ^ ack 8 (n + d) * cond S`. -/
theorem exists_logHeight₁_coeff_le {F : MvPolynomial (Fin n) K} (hF : F.IsHomogeneous d)
    (good : ∀ v ∉ S, F.HasGoodReduction v) : ∃ (a : Kˣ) (g : GL (Fin n) K), ∀ α,
      Height.logHeight₁ ((a • aeval g.val.toMvPolynomial F).coeff α) ≤
        (2 * finrank ℚ K) ^ ack 8 (n + d) * cond S := by
  obtain ⟨a, g, -, low⟩ :=
    exists_coeff_mem_lowNumbersOfLevel hF good (absorbs_ackermann (by norm_num)) hd
  exact ⟨a, g, fun α ↦
    (logHeight₁_le_of_mem_lowNumbersOfLevel (low α)).trans (pow_ack_mul_cond_le hd)⟩

variable (n S) in
/-- **The number of hypersurfaces with good reduction.** Up to transforms there are at most
`exp ((2 [K : ℚ]) ^ ack 8 (n + d) * cond S)` forms of degree `d ≥ 3` in `n` variables with good
reduction outside `S`. -/
theorem exists_finset_card_le_exp_cond : ∃ T : Finset (MvPolynomial (Fin n) K),
    T.card ≤ Real.exp ((2 * finrank ℚ K) ^ ack 8 (n + d) * cond S) ∧
      ∀ F : MvPolynomial (Fin n) K, F.IsHomogeneous d → (∀ v ∉ S, F.HasGoodReduction v) →
        ∃ (a : Kˣ) (g : GL (Fin n) K), a • aeval g.val.toMvPolynomial F ∈ T := by
  -- The finite set `T` holds all polynomials whose degree and height are small at level `e`.
  let σ := GrowthScale.ackermann 6 (by norm_num)
  let e := σ (n + d + 40) + 1
  have le_e : n + d < e := Nat.lt_succ_of_le (by small)
  have le : n + d ≤ σ e := by small
  obtain ⟨T, card_le, mem⟩ := northcott_mvPolynomial S (le_of_add_le_left le)
  refine ⟨T, card_le.trans (exp_le_exp.2 (pow_ack_mul_cond_le hd)), fun F hF good ↦ ?_⟩
  obtain ⟨a, g, degree, low⟩ := exists_coeff_mem_lowNumbersOfLevel hF good (absorbs_ackermann _) hd
  exact ⟨a, g, mem _ (by omega) low⟩

end Shafarevich.Hypersurface

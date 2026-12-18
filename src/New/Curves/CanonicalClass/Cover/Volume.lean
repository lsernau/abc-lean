import Lib.Mass.Value
import New.Curves.CanonicalClass.Cover.Copy

/-!
# Norms and volumes at close absolute values

The degree `dₙ` of `H⁰(ωⁿ)` is the degree of a function of the places, `-log` of the volume of a
basis, and `d₂ - d₁` stands for `ω²` (over a number field it is not Arakelov's intersection
number). This file compares these local terms on a curve and on a close
Freiman copy (`IsCloseFreimanCopy`), so that degrees can pass from one field to another. Let covers
`C`, `C'` over algebraically closed fields `k`, `k'` be given by the same formulas, in constants and
their *partners*, and let `v`, `v'` give small fractions in them the same absolute value up to
`exp ε`. At a nonarchimedean place a form has the *canonical norm*, the supremum of its absolute
values at the Gauss points; its unit ball is `H⁰(ωⁿ)` of a stable model. At a complex place it has
the *mass quasinorm* `(∫ |φ|^(2/n))^(n/2)`. The *volume* of a basis is the infimum of the product of
the norms over its changes of determinant one (`wedgeNorm`).

Main result (`IsCloseFreimanCopy.log_localVolume_le`), for a nonarchimedean `v'`, in use for `C`
over `ℚ̄` and `C'` over `ℂ(t)^alg`. Take a basis of weight at most `𝒮 s` whose members are small
fractions (`SameFunction`). Its volume `V` and the volume `V'` of the same fractions on `C'` satisfy
`log V' ≤ log V + 𝒮 (s + 20) ε` and `log V ≤ log V' + 𝒮 (s + 20) ε + R / 𝒮 (s + 39)`, where
`R = ∑ |log |b i - b j|_v|`. Only the small coefficient of `R` matters: its average is at most a
multiple of the heights of the `b i`. Idea: norms are compared with values at points, which have
partners (note below). Used in `FunctionField.ReductionModP`, `CanonicalClass.ChangeOfField`,
`CanonicalClass.Main`.
-/

open IntermediateField Module Set Size NormedLattice Curve NumberField
open NormedField (toAbsoluteValue)
open Real (log exp)

noncomputable section

namespace CanonicalClass

/-! ### Local volumes -/

section LocalVolume

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsFunctionField k K]
  {x : K} {n r : ℕ} {φ : Fin r → K} {v : AbsoluteValue k ℝ}

variable (x n φ) in
/-- The number `L` is the logarithm of a *local volume* of the forms `φ a (dx)ⁿ` at an absolute
value of `k`, that is, `exp L` is this volume: the volume for the canonical norm at a
nonarchimedean one, the volume for the mass quasinorm `(∫ |φ|^(2/n))^(n/2)` on the complex curve at
one induced by an embedding in `ℂ`. For a basis these are the local terms of minus the arithmetic
degree of the `n`-canonical forms. -/
inductive IsLogVolume : AbsoluteValue k ℝ → ℝ → Prop
  /-- At a nonarchimedean absolute value, the volume for the canonical norm. -/
  | finite {v : AbsoluteValue k ℝ} {L : ℝ} (hv : IsNonarchimedean v)
      (eq : exp L = wedgeNorm k (canonicalNorm v x n) φ) : IsLogVolume v L
  /-- At an embedding in `ℂ`, the volume for the mass quasinorm on the complex curve `F`, which
  needs a positive weight. -/
  | infinite {F : Type} [Field F] [Algebra k ℂ] [Algebra ℂ F] [Algebra K F] {L : ℝ}
      (h : IsConstantExtension k K ℂ F) (pos : 0 < n)
      (eq : exp L = wedgeNorm ℂ (massQuasinorm (algebraMap K F x) n) (algebraMap K F ∘ φ)) :
    IsLogVolume (place (algebraMap k ℂ)) L

open scoped Matrix.Module in
/-- An invertible matrix multiplies a local volume by the absolute value of its determinant. -/
theorem IsLogVolume.smul {L : ℝ} (h : IsLogVolume x n φ v L) {T : Matrix (Fin r) (Fin r) k}
    (ne : T.det ≠ 0) : IsLogVolume x n (T • φ) v (log (v T.det) + L) := by
  have scale : exp (log (v T.det) + L) = v T.det * exp L := by
    rw [Real.exp_add, Real.exp_log (v.pos ne)]
  obtain ⟨hv, eq⟩ | ⟨extension, pos, eq⟩ := h
  · exact .finite hv (by rw [scale, eq, wedgeNorm_smul canonicalNorm_smul ne])
  · -- On the complex curve `T` acts through the embedding of its entries in `ℂ`.
    refine .infinite extension pos ?_
    rw [scale, eq, wedgeNorm_comp (v := toAbsoluteValue ℂ) extension.apply_smul
      (massQuasinorm_smul · pos) ne rfl]
    simp

end LocalVolume

namespace BranchedCover

variable {k K k' K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']
  {N g : ℕ} {C : BranchedCover k K N g} {C' : BranchedCover k' K' N g} {s t n : ℕ} {ε : ℝ}
  {G : Set (k × k')} {v : AbsoluteValue k ℝ} {v' : AbsoluteValue k' ℝ}

/-! ### Notation and idea

In `C.IsCloseFreimanCopy C' s t ε G v v'` the set `G` pairs the constants with their partners, `𝒮 s`
is the size of the formulas, and fractions are compared up to the size `𝒮 t`. The hypotheses `room`
keep `t` so far above `s` that more pairs can be added; the shifts are not sharp. Two functions
*correspond at level `u`* (`SameFunction G C.xy C'.xy u`) if one fraction of size `𝒮 u` gives
both, like `(x - b i) / y` and `(x' - b' i) / y'`.

Let `ρ(Q)` be the distance from `x(Q)` to the nearest `b i`, and `d = deg x`. For a regular form
`φ (dx)ⁿ` put `W = sup |φ(Q)| ρ(Q)ⁿ` over the points `Q` (`WeightedValuesLE`). Then
  `|d!| ^ n W ≤ canonical norm ≤ W` at a nonarchimedean place, `W ≤ mass quasinorm` over `ℂ`.
The number `W` does not bound the mass, as `∫ ρ⁻²` diverges at the `b i` and at infinity. Bounds
with the exponents `n - 1` and `n + 1` do; they cost a distance `|b i - b j|` or its inverse, at
most `exp R`. The proof applies this to `φ ^ D` and takes the `D`-th root, so the loss is
`exp (R / D)`. -/

variable (C v) in
/-- The sum of `|log |b i - b j||` at `v` over all pairs, with `log 0 = 0` for `i = j`. It measures
how far the distances of the numbers `b i` are from one, and is the error term in the comparison of
volumes. -/
abbrev logDistanceSum : ℝ := ∑ p : Fin (N + 2) × Fin (N + 2), |log (v (C.b p.1 - C.b p.2))|

/-- The distance `|b' j - b' i|` of two numbers `b'` of a copy that is close up to `exp ε`, and its
inverse, are at most `exp (ε + R)`, where `R = ∑ |log |b i - b j||` is the sum (`logDistanceSum`) on
`C`. The exponent `u` is `1` or `-1`. -/
theorem IsCloseFreimanCopy.abs_sub_zpow_le (h : C.IsCloseFreimanCopy C' s t ε G v v') {u : ℤ}
    (hu : |u| = 1) (i j) (room : s + 2 ≤ t := by omega) :
    v' (C'.b j - C'.b i) ^ u ≤ exp (ε + C.logDistanceSum v) := by
  set d := C.b j - C.b i
  set d' := C'.b j - C'.b i
  have same : SameFraction 𝒮 G (s + 2) d d' := .sub (.of_mem (h.b_mem j)) (.of_mem (h.b_mem i))
  have partner : SameFraction 𝒮 G (s + 2) (d ^ u) (d' ^ u) := by
    obtain rfl | rfl := (abs_eq zero_le_one).1 hu
    · simpa using same
    · simpa using same.inv
  have term_le : |log (v d)| ≤ C.logDistanceSum v :=
    (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (j, i))).trans_eq' rfl
  have log_le : log (v d ^ u) ≤ |log (v d)| := by
    grw [Real.log_zpow, le_abs_self (_ * _), abs_mul, ← Int.cast_abs, hu, Int.cast_one, one_mul]
  grw [Real.exp_add, ← Real.le_exp_of_log_le (log_le.trans term_le)]
  simpa using h.le (partner.of_le room)

variable [IsAlgClosed k] [IsFunctionField k K] [IsAlgClosed k'] [IsFunctionField k' K']

namespace IsCloseFreimanCopy

section

variable (h : C.IsCloseFreimanCopy C' s t ε G v v')
include h

/-- **Bounds for a form at points pass from `C'` to `C`.** This is the step that compares norms on
the two curves. Let `φ dxⁿ` be regular on `C`, let one fraction of size `𝒮 (s + 50)` give `φ`
and `φ'` (`SameFunction`), and let `m ≤ 𝒮 (s + 50)`. If `|φ'(Q')| dist(x'(Q'), b')ᵐ ≤ A` whenever
`x'(Q')` is finite and none of the `b' i`, then the same holds for `φ` on `C` with the bound
`exp (9 ε) A`. Here `dist` is the distance to the nearest `b' i`, and the exponent `m` need not be
the weight `n` (`WeightedValuesLE`). -/
theorem weightedValuesLE {n m : ℕ} {φ : K} {φ' : K'} {A : ℝ} (hφ : φ ∈ pluricanonical k C.x n)
    (same : SameFunction G C.xy C'.xy (s + 50) φ φ') (hm : m ≤ 𝒮 (s + 50))
    (bound : WeightedValuesLE v' C'.x C'.b m φ' A) (room : s + 750 ≤ t := by omega) :
    WeightedValuesLE v C.x C.b m φ (exp (9 * ε) * A) := by
  -- Add partners of the values of `x` and `φ` at `Q`. They are the values at the counterpart `Q'`.
  intro a off Q above
  let z := ![a, Q.value φ]
  obtain ⟨H, larger, copy, z', partner⟩ := h.exists_partners z s (𝒮.two_le s)
  obtain ⟨Q', -, valuation_eq⟩ := copy.symm.exists_place_valuation_eq (s + 52) Q
  have passes {f f'} (hf : SameFunction H C.xy C'.xy (s + 50) f f') (i)
      (value : Q ∈ fibre k f (z i)) : Q' ∈ fibre k' f' (z' i) := by
    rwa [mem_fibre, valuation_eq (hf.sub (.algebraMap (.of_mem (partner i)))).symm]
  have above' : Q' ∈ fibre k' C'.x (z' 0) := passes sameFunction_fst 0 above
  have value : Q' ∈ fibre k' φ' (z' 1) := passes (same.enlarge larger le_rfl) 1
    (Q.mem_fibre_value Q.deg_eq_one (C.isBranchSet.valuation_le_one_of_mem_fibre hφ off above))
  -- The partner of `a` is none of the `b' i`, since `a` is none of the `b i`.
  have off' : z' 0 ∉ range C'.b := fun ⟨i, eq⟩ ↦
    off ⟨i, (copy.sameSmallRelations.eq_iff_eq (copy.b_mem i) (partner 0)).2 eq⟩
  -- The bound at `Q'` passes to `Q`, as the weighted values correspond.
  obtain ⟨i, le : v' (Q'.value φ') * v' (z' 0 - C'.b i) ^ m ≤ A⟩ := bound _ off' Q' above'
  have distance : SameFraction 𝒮 H (s + 50) (a - C.b i) (z' 0 - C'.b i) :=
    .sub (.of_mem (partner 0)) (.of_mem (copy.b_mem i))
  have weighted : SameFraction 𝒮 H (s + 52) (Q.value φ * (a - C.b i) ^ m)
      (z' 1 * (z' 0 - C'.b i) ^ m) :=
    .mul (.of_mem (partner 1)) (distance.pow hm)
  refine ⟨i, ?_⟩
  calc v (Q.value φ) * v (a - C.b i) ^ m
    _ ≤ exp (9 * ε) * (v' (Q'.value φ') * v' (z' 0 - C'.b i) ^ m) := by
      simpa [fibre.value_eq value] using copy.abs_le_of_sameFraction weighted
    _ ≤ exp (9 * ε) * A := by grw [le]

/-- **The canonical norm on the copy bounds the values on `C`.** Let `v'` be nonarchimedean, and let
the regular form `φ` of weight `n` correspond to `φ'`. Let `m` differ from `n` by at most
`n / deg x`, and let `|b' j - b' i| ^ (m - n) ≤ exp R`. Then `|φ(Q)| dist(x(Q), b)ᵐ` is at most
`exp (10 ε + R)` times the canonical norm of `φ'` (`WeightedValuesLE`). The bound `n ≤ 𝒮 (s + 40)`
keeps the exponents small enough for the comparison. The case `m = n`, `R = 0` compares canonical
norms, and the cases `m = n ± 1` bound the integral `∫ |φ|^(2/n)` on a complex curve. -/
theorem weightedValuesLE_canonicalNorm (hv' : IsNonarchimedean v') {n m : ℕ} {R : ℝ} {φ : K}
    {φ' : K'} (hφ : φ ∈ pluricanonical k C.x n)
    (same : SameFunction G C.xy C'.xy (s + 50) φ φ') (n_le : n ≤ 𝒮 (s + 40))
    (hm : |(n - m : ℤ)| * finrank k'⟮C'.x⟯ K' ≤ n)
    (hR : ∀ i j, v' (C'.b j - C'.b i) ^ (m - n : ℤ) ≤ exp R) (room : s + 750 ≤ t := by omega) :
    WeightedValuesLE v C.x C.b m φ (exp (10 * ε + R) * canonicalNorm v' C'.x n φ') := by
  -- The norm `A` bounds the values on the copy, up to the factor `1 / |w|` for wild ramification,
  -- where `w = d! ^ n`.
  set A := canonicalNorm v' C'.x n φ'
  have nonneg : 0 ≤ A := canonicalNorm_nonneg
  let w := (finrank k'⟮C'.x⟯ K').factorial ^ n
  have values : WeightedValuesLE v' C'.x C'.b m φ' (A / v' w * exp R) := by
    simpa [w] using
      C'.isBranchSet.weightedValuesLE_canonicalNorm hv' (h.mem_pluricanonical same hφ) hm hR
  -- A small integer has absolute value one on one side, so within `exp ε` of one on both.
  have w_le : w ≤ 𝒮 (s + 50) := by
    unfold w
    small [h.absorbs, h.symm.finrank_le le_rfl]
  have near_one : (v' w)⁻¹ ≤ exp ε := (h.symm.natCast_le (by small)).2
  -- As `deg x ≥ 1`, the exponent `m` is small. The bound passes to `C` with the factor `exp (9 ε)`.
  have m_le : m ≤ 2 * n := by
    have := finiteDimensional_adjoin C'.transcendental
    have one_le : (1 : ℤ) ≤ finrank k'⟮C'.x⟯ K' := mod_cast finrank_pos
    nlinarith [neg_le_abs (n - m : ℤ), abs_nonneg (n - m : ℤ)]
  refine (h.weightedValuesLE hφ same (m_le.trans (by small)) values).mono ?_
  calc exp (9 * ε) * (A / v' w * exp R)
    _ ≤ exp (9 * ε) * (A * exp ε * exp R) := by grw [div_eq_mul_inv, near_one]
    _ = exp (9 * ε + ε + R) * A := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ = exp (10 * ε + R) * A := by ring_nf

/-- **A one-sided bound for the canonical norms of corresponding forms.** Let `v'` be
nonarchimedean, and let the regular form `φ` of weight `n ≤ 𝒮 (s + 5)` correspond to `φ'` at level
`s + 5`. Then the norm of `φ` is at most `exp (10 ε)` times that of `φ'`, since values at points
bound the norm. -/
theorem canonicalNorm_le_mul_canonicalNorm (hv' : IsNonarchimedean v') {n : ℕ} (hn : n ≤ 𝒮 (s + 5))
    {φ : K} {φ' : K'} (hφ : φ ∈ pluricanonical k C.x n)
    (same : SameFunction G C.xy C'.xy (s + 5) φ φ') (room : s + 750 ≤ t := by omega) :
    canonicalNorm v C.x n φ ≤ exp (10 * ε) * canonicalNorm v' C'.x n φ' := by
  -- The case `m = n`, `R = 0` of the last bound.
  have values :
      WeightedValuesLE v C.x C.b n φ (exp (10 * ε + 0) * canonicalNorm v' C'.x n φ') :=
    h.weightedValuesLE_canonicalNorm hv' hφ (same.of_le (by omega)) (n_le := by small)
      (hm := by simp) (hR := by simp)
  rw [add_zero] at values
  exact values.canonicalNorm_le C.transcendental
    (mul_nonneg (Real.exp_nonneg _) canonicalNorm_nonneg)

variable {m r : ℕ} {φ : Fin r → K} {φ' : Fin r → K'} (rank : r ≤ 𝒮 (s + 5))
  (mem : ∀ a, φ a ∈ pluricanonical k C.x m)
  (same : ∀ a, SameFunction G C.xy C'.xy s (φ a) (φ' a))
include rank mem same

omit [IsFunctionField k K] [IsFunctionField k' K'] in
/-- **A comparison of norms gives a comparison of volumes** (`wedgeNorm`). Let `φ` be a family of
`r ≤ 𝒮 (s + 5)` regular forms of weight `m` on `C`, and let the same fractions give `φ'` on the copy
(`SameFunction`). Let `ν ≥ 0` and `ν'` be norms on these forms. Suppose
`ν ψ ≤ exp η * ν' ψ'` whenever a regular form `ψ` and `ψ'` are the same fraction in
pairs of constants `H` at which `v`, `v'` agree up to `exp (9 ε)`. Then
`vol φ ≤ exp (r η) * vol φ'`. The hypothesis is asked for each `H` because the entries of a change
of basis have to be added to the constants, which costs the factor `9` and `90` levels of size
(`exists_partners`). -/
theorem wedgeNorm_le_mul {ν : K → ℝ} {ν' : K' → ℝ} {η : ℝ} (nonneg : ∀ ψ, 0 ≤ ν ψ)
    (le : ∀ {H ψ ψ'}, C.IsCloseFreimanCopy C' (s + 10) (t - 90) (9 * ε) H v v' →
      ψ ∈ pluricanonical k C.x m → SameFunction H C.xy C'.xy (s + 15) ψ ψ' →
      ν ψ ≤ exp η * ν' ψ')
    (room : s + 850 ≤ t := by omega) :
    wedgeNorm k ν φ ≤ exp (r * η) * wedgeNorm k' ν' φ' := by
  -- The entries of a matrix `A'` of determinant one have partners, which form such a matrix `A`.
  -- The two matrices change the families into families that still correspond.
  refine (le_ciInf fun ⟨A', det_eq⟩ ↦ ?_).trans_eq (Real.mul_iInf_of_nonneg (by positivity) _).symm
  obtain ⟨H, subset, copy, z, paired⟩ :=
    h.symm.exists_partners (Function.uncurry A') (s + 9) (by small)
  let A := Matrix.of z.curry
  have entries (a b) : (A' a b, A a b) ∈ H := paired (a, b)
  have det : SameFraction 𝒮 H (s + 20) A'.det A.det :=
    .det (by small) fun a b ↦ .of_mem (entries a b)
  have det_one : A.det = 1 := (Agree.eq det .one (copy.of_le (by omega))).1 det_eq
  have rows (a) : SameFunction H C'.xy C.xy (s + 15) (∑ b, A' a b • φ' b) (∑ b, A a b • φ b) := by
    simp only [Algebra.smul_def]
    exact .sum (by small) fun b ↦ .mul (.algebraMap (.of_mem (entries a b)))
      ((same b).symm.enlarge subset)
  calc wedgeNorm k ν φ
    _ ≤ ∏ a, ν (∑ b, A a b • φ b) := wedgeNorm_le_of_det_eq_one nonneg det_one
    _ ≤ ∏ a, exp η * ν' (∑ b, A' a b • φ' b) := Finset.prod_le_prod₀ (fun _ _ ↦ nonneg _) fun a _ ↦
        le copy.symm (Submodule.sum_smul_mem _ _ fun b _ ↦ mem b) (rows a).symm
    _ = exp (r * η) * ∏ a, ν' (∑ b, A' a b • φ' b) := by
      simp [Finset.prod_mul_distrib, Real.exp_nat_mul]

/-- Let `φ` be `r ≤ 𝒮 (s + 5)` regular forms of weight `m ≤ 𝒮 s` on `C`, and let the same fractions
give `φ'` on the copy (`SameFunction`), where `v'` is nonarchimedean. The volume of `φ` for the
canonical norm is at most `exp (90 r ε)` times that of `φ'`. -/
theorem wedgeNorm_canonicalNorm_le (hv' : IsNonarchimedean v') (hm : m ≤ 𝒮 s)
    (room : s + 850 ≤ t := by omega) :
    wedgeNorm k (canonicalNorm v C.x m) φ ≤
      exp (r * (10 * (9 * ε))) * wedgeNorm k' (canonicalNorm v' C'.x m) φ' :=
  h.wedgeNorm_le_mul rank mem same (fun _ ↦ canonicalNorm_nonneg)
    fun copy hψ same ↦ copy.canonicalNorm_le_mul_canonicalNorm hv' (by small) hψ same

end

/-! ### Comparison with a complex curve -/

section Mass

variable [Algebra ℂ K] [IsFunctionField ℂ K] {C : BranchedCover ℂ K N g} {G : Set (ℂ × k')}
  (h : C.IsCloseFreimanCopy C' s t ε G (toAbsoluteValue ℂ) v') {φ : K} {φ' : K'}
  (same : SameFunction G C.xy C'.xy (s + 5) φ φ') (pos : 0 < n) (hn : n ≤ 𝒮 s)
include h same pos hn

/-- Let a form `φ` of weight `0 < n ≤ 𝒮 s` on a complex curve correspond to a regular form `φ'` on a
close copy. The canonical norm of `φ'` is at most `exp (10 ε)` times the mass quasinorm of `φ`,
since the quasinorm bounds the values at points by the mean value inequality. -/
theorem canonicalNorm_le_mul_massQuasinorm (hφ' : φ' ∈ pluricanonical k' C'.x n)
    (room : s + 750 ≤ t := by omega) :
    canonicalNorm v' C'.x n φ' ≤ exp (10 * ε) * massQuasinorm C.x n φ := by
  have hφ := h.symm.mem_pluricanonical same.symm hφ'
  have nonneg : 0 ≤ massQuasinorm C.x n φ := massQuasinorm_nonneg
  have points := h.symm.weightedValuesLE hφ' (same.symm.of_le (by omega)) (by small)
    (C.isBranchSet.weightedValuesLE_massQuasinorm pos hφ)
  grw [points.canonicalNorm_le C'.transcendental (by positivity),
    show 9 * ε ≤ 10 * ε by linarith [h.pos]]

/-- **The canonical norm on a close copy bounds the mass quasinorm on a complex curve.** Let `v'` be
nonarchimedean, and let the regular form `φ` of weight `0 < n ≤ 𝒮 s` correspond to `φ'`. Then
`(∫ |φ|^(2/n))^(n/2)` is at most `exp (10 ε + R / D)` times the canonical norm of `φ'`. Here
`R = ∑ |log |b i - b j||` on `C`, and `D = 𝒮 (s + 35)` is the large power to which the proof raises
the forms. -/
theorem massQuasinorm_le_mul_canonicalNorm (hv' : IsNonarchimedean v')
    (hφ : φ ∈ pluricanonical ℂ C.x n) (room : s + 750 ≤ t := by omega) :
    massQuasinorm C.x n φ ≤
      exp (10 * ε + C.logDistanceSum (toAbsoluteValue ℂ) / 𝒮 (s + 35)) *
        canonicalNorm v' C'.x n φ' := by
  -- Pass to the `D`-th powers of the forms. Their values decay on the copy, hence on the complex
  -- curve, and this bounds the mass.
  have powers := (same.of_le (u := s + 35) (by omega)).pow le_rfl
  have weight : n * 𝒮 (s + 35) ≤ 𝒮 (s + 36) := by small
  set D := 𝒮 (s + 35)
  have D_pos : 0 < D := 𝒮.one_le _
  have weight_pos : 0 < n * D := mul_pos pos D_pos
  have large : finrank k'⟮C'.x⟯ K' ≤ n * D :=
    h.symm.finrank_le.trans (Nat.le_mul_of_pos_left D pos)
  set R := C.logDistanceSum (toAbsoluteValue ℂ)
  set ν := canonicalNorm v' C'.x n φ'
  have ⟨ν_nonneg, ε_pos⟩ : 0 ≤ ν ∧ 0 < ε := ⟨canonicalNorm_nonneg, h.pos⟩
  -- The canonical norm of `φ' ^ D` bounds the values of `φ ^ D` with the exponents `n D ± 1`.
  let A := exp (10 * ε + (ε + R)) * ν ^ D
  have decay {m : ℕ} (hm : |(m - (n * D : ℕ) : ℤ)| = 1) :
      WeightedValuesLE (toAbsoluteValue ℂ) C.x C.b m (φ ^ D) A := by
    refine (h.weightedValuesLE_canonicalNorm hv' (pow_mem_pluricanonical hφ D)
      (powers.of_le (by omega)) (n_le := by small)
      (hm := by grw [abs_sub_comm, hm, large, one_mul]) (hR := h.abs_sub_zpow_le hm)).mono ?_
    grw [canonicalNorm_pow_le C'.transcendental (h.mem_pluricanonical same hφ)]
  have near := decay (m := n * D - 1) (by grind)
  have far := decay (m := n * D + 1) (by simp)
  -- The integer `κ` in the bound for the mass is at most `exp ε`.
  let κ := (4 * (n * D * finrank ℂ⟮C.x⟯ K * (N + 2))) ^ (n * D)
  have κ_le : κ ≤ exp ε := by
    have small : κ ≤ 𝒮 (s + 50) := by
      unfold κ
      small [h.absorbs, h.finrank_le le_rfl, h.card_branch]
    simpa using (h.natCast_le (m := κ) (by small)).1
  -- Bound the mass of the power, and take the `D`-th root.
  refine le_of_pow_le_pow_left₀ D_pos.ne' (by positivity) ?_
  calc massQuasinorm C.x n φ ^ D = massQuasinorm C.x (n * D) (φ ^ D) :=
        (massQuasinorm_pow D_pos).symm
    _ ≤ exp ε * A := by
        grw [near.massQuasinorm_le far weight_pos C.transcendental (by positivity),
          Fintype.card_fin, κ_le]
    _ ≤ exp (D * (10 * ε) + R) * ν ^ D := by
        grw [← show (2 : ℝ) ≤ D from mod_cast 𝒮.two_le _, ← mul_assoc, ← Real.exp_add]
        gcongr exp ?_ * _
        linarith
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ (by positivity)]

end Mass

/-- **Volumes nearly agree at close absolute values.** Let `C'` be given by the formulas of `C`, of
size `𝒮 s`, in the constants that `G` pairs with those of `C`. Let fractions of size `𝒮 t` have the
same absolute values at `v` and a nonarchimedean `v'` up to `exp ε` (`IsCloseFreimanCopy`). Let `φ`
be a basis of the forms of weight `n ≤ 𝒮 s`, and let the same fractions give `φ'` (`SameFunction`).
Let `L`, `L'` be the logarithms of their volumes for the canonical norm; if `v` is complex, `L` is
taken for the `L^(2/n)` quasinorm (`massQuasinorm`).
Put `R = ∑ |log |b i - b j|_v|`. Then `L' ≤ L + 𝒮 (s + 20) ε`
and `L ≤ L' + 𝒮 (s + 20) ε + R / 𝒮 (s + 39)`. The term in `R` comes from the complex case; it is
kept for all `v` to have one statement. -/
theorem log_localVolume_le (h : C.IsCloseFreimanCopy C' s t ε G v v') (hv' : IsNonarchimedean v')
    {r : ℕ} {φ : Fin r → K} {φ' : Fin r → K'} (hn : n ≤ 𝒮 s)
    (basis : IsPluricanonicalBasis k C.x n φ)
    (same : ∀ a, SameFunction G C.xy C'.xy s (φ a) (φ' a)) {L : ℝ}
    (hL : IsLogVolume C.x n φ v L) (room : s + 850 ≤ t := by omega) :
    log (wedgeNorm k' (canonicalNorm v' C'.x n) φ') ≤ L + 𝒮 (s + 20) * ε ∧
      L ≤ log (wedgeNorm k' (canonicalNorm v' C'.x n) φ') +
        𝒮 (s + 20) * ε + C.logDistanceSum v / 𝒮 (s + 39) := by
  have rank : r ≤ 𝒮 (s + 5) := h.rank_le hn basis
  have mem' (a) : φ' a ∈ pluricanonical k' C'.x n := h.mem_pluricanonical (same a) (basis.mem a)
  set V' := wedgeNorm k' (canonicalNorm v' C'.x n) φ'
  -- Compare the volumes `exp L` and `V'`, with one error for each of the `r` members.
  suffices compare : V' ≤ exp (r * (10 * (9 * ε))) * exp L ∧
      exp L ≤ exp (r * (10 * (9 * ε) + C.logDistanceSum v / 𝒮 (s + 45))) * V' by
    -- The second bound shows that `V'` is positive, so it is the exponential of its logarithm.
    have pos : 0 < V' :=
      (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 ((Real.exp_pos L).trans_le compare.2)
    rw [← Real.exp_log pos] at compare
    simp only [← Real.exp_add, Real.exp_le_exp] at compare
    -- The basis has few members, so the errors are small.
    have error : r * 90 * ε ≤ 𝒮 (s + 20) * ε := mul_le_mul_of_nonneg_right (by small) h.pos.le
    have distances : r * (C.logDistanceSum v / 𝒮 (s + 45)) ≤ C.logDistanceSum v / 𝒮 (s + 39) :=
      𝒮.mul_div_le (by positivity) (by small) (by omega)
    constructor
    · linear_combination compare.1 + error
    · linear_combination compare.2 + error + distances
  obtain ⟨hv, eq⟩ | @⟨F, _, _, _, _, _, extension, pos, eq⟩ := hL <;> rw [eq]
  · -- At a prime both volumes are those of the canonical norm. Each is at most `exp (90 r ε)` times
    -- the other, and the term in `logDistanceSum` is not needed.
    refine ⟨h.symm.wedgeNorm_canonicalNorm_le rank mem' (same · |>.symm) hv hn, ?_⟩
    have nonneg : 0 ≤ C.logDistanceSum v / 𝒮 (s + 45) := by positivity
    have volume_nonneg : 0 ≤ V' :=
      Real.iInf_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ canonicalNorm_nonneg
    grw [h.wedgeNorm_canonicalNorm_le rank basis.mem same hv' hn, ← nonneg, add_zero]
  -- Pass to the complex curve `B` with the function field `F`. It is a close copy of `C'` and has
  -- the same sum of log-distances as `C`.
  have := extension.isFunctionField
  obtain ⟨B, H, x_eq : B.x = algebraMap K F C.x, b_eq : B.b = algebraMap k ℂ ∘ C.b,
      close : C'.IsCloseFreimanCopy B s t ε H v' (toAbsoluteValue ℂ), extend⟩ :=
    h.symm.exists_baseChange extension
  have sum_eq :
      C.logDistanceSum (place (algebraMap k ℂ)) = B.logDistanceSum (toAbsoluteValue ℂ) := by
    simp [logDistanceSum, b_eq]
  rw [← x_eq, sum_eq]
  let ψ := algebraMap K F ∘ φ
  replace same (a) : SameFunction H C'.xy B.xy s (φ' a) (ψ a) := extend (same a).symm
  have mem (a) : ψ a ∈ pluricanonical ℂ B.x n := close.mem_pluricanonical (same a) (mem' a)
  -- Both claims now compare the volume `V'` of `φ'` for the canonical norm on `C'` with the volume
  -- `V` of `ψ` for the mass on `B`. It is enough to compare the norms of corresponding forms
  -- (`wedgeNorm_le_mul`).
  constructor
  · -- `V' ≤ exp (90 r ε) V`, as the mass on `B` bounds the canonical norm on `C'`.
    show _ ≤ _ * wedgeNorm ℂ (massQuasinorm B.x n) ψ
    refine close.wedgeNorm_le_mul rank mem' same (fun _ ↦ canonicalNorm_nonneg)
      fun copy regular corresponds ↦ ?_
    exact copy.symm.canonicalNorm_le_mul_massQuasinorm corresponds.symm pos (by small) regular
  · -- `V ≤ exp (r (90 ε + R / 𝒮 (s + 45))) V'`, as the canonical norm bounds the mass at the cost
    -- of a small part of the sum `R` of log-distances. Here `C'` is seen as a copy of `B`.
    refine close.symm.wedgeNorm_le_mul rank mem (same · |>.symm) (fun _ ↦ massQuasinorm_nonneg)
      fun copy regular corresponds ↦ ?_
    exact copy.massQuasinorm_le_mul_canonicalNorm corresponds pos (by small) hv' regular

end IsCloseFreimanCopy

end BranchedCover

end CanonicalClass

import Mathlib

/-!
# Squares up to finitely many factors, and a descent for `y ^ 2 = f (x)`

In the ring of integers of a number field `K` fix `D ≠ 0`. If `c` divides a power of `D` and
`z (z q + c)` is a square, then `z` is a square up to one of finitely many factors, because the
class group is finite and the unit group is finitely generated (`exists_finite_isSquare_mul`).
Applied to `x - r` for a root `r` of a squarefree `f`, as in Siegel's proof for hyperelliptic
equations, this shows that `y ^ 2 = f (x)` has finitely many points integral away from `p` if, over
every number field, so has each `y ^ 2 = g (u)` with `g` squarefree of degree `2 deg f - 2`
(`finite_isSquare_eval_of_double`). An element `x` is *integral away from* a natural number `p ≠ 0`
if `p ^ N x` is an algebraic integer for some `N`.
-/

open NumberField IsDedekindDomain Polynomial Ideal nonZeroDivisors

namespace Theorems.Bridge

/-- If `z (z q + D) = y ^ 2`, then `(z) (z, y, D) = (z, y) ^ 2` as ideals. -/
theorem span_mul_span_eq_sq {R : Type*} [CommRing R] {z q D y : R} (hy : z * (z * q + D) = y * y) :
    span {z} * span {z, y, D} = span {z, y} ^ 2 := by
  -- Both sides are `(z ^ 2, z y, z D)`, since `y ^ 2 = z ^ 2 q + z D`.
  have hyy : y * y = z * D + q * (z * z) := by linear_combination -hy
  calc span {z} * span {z, y, D}
    _ = span {z * y} ⊔ span {z * z, z * D} := by
      simp only [span_insert, Ideal.mul_sup, span_singleton_mul_span_singleton, sup_left_comm]
    _ = span {z * y} ⊔ span {z * z, y * y} := by rw [hyy, span_pair_add_mul_left]
    _ = span {z, y} ^ 2 := by
      rw [sq, span_pair_mul_span_pair]
      simp [span_insert, mul_comm y z, sup_left_comm]

/-- Let `R` be a Dedekind domain with finite class group and finitely generated unit group, and let
`D ≠ 0`. There is a finite set `A` of nonzero elements such that, whenever `z ≠ 0`, `c` divides a
power of `D` and `z (z q + c)` is a square, `a z` is a square for some `a ∈ A`. -/
theorem exists_finite_isSquare_mul {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Finite (ClassGroup R)] [Group.FG Rˣ] {D : R} (hD : D ≠ 0) :
    ∃ A : Set R, A.Finite ∧ 0 ∉ A ∧ ∀ (z q c : R) (N : ℕ), z ≠ 0 → c ∣ D ^ N →
      IsSquare (z * (z * q + c)) → ∃ a ∈ A, IsSquare (a * z) := by
  -- Write `(z) I = L ^ 2` with `I ∣ (D)`. The pair of `I` and the class of `L` takes finitely many
  -- values, and it determines `z` up to a unit and a square. Units modulo squares are finite.
  have factor (z : {z : R // z ≠ 0 ∧
      ∃ (q c : R) (N : ℕ), c ∣ D ^ N ∧ IsSquare (z * (z * q + c))}) :
      ∃ (I : {I // I ∣ span {D}}) (L : (Ideal R)⁰), span {z.1} * I.1 = L.1 ^ 2 := by
    obtain ⟨z, hz, q, c, N, hc, y, hy⟩ := z
    -- `I` is the squarefree part of `(z, y, c)`.
    obtain ⟨M, I, hI, squarefree⟩ := exists_sq_mul_squarefree (span {z, y, c})
    have square : M ^ 2 * (span {z} * I) = span {z, y} ^ 2 := by
      rw [mul_left_comm, hI, span_mul_span_eq_sq hy]
    obtain ⟨L, hL⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 ⟨_, square.symm⟩
    have ne_zero : M * L ≠ 0 := by simp [← hL, hz]
    refine ⟨⟨I, squarefree.isRadical N _ ?_⟩,
      ⟨L, mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul ne_zero)⟩,
      mul_left_cancel₀ (pow_ne_zero 2 (left_ne_zero_of_mul ne_zero)) (by rw [square, hL, mul_pow])⟩
    rw [span_singleton_pow]
    have mem : D ^ N ∈ span {z, y, c} := mem_of_dvd _ hc (subset_span (by simp))
    exact (Dvd.intro_left _ hI).trans (dvd_span_singleton.2 mem)
  choose I L factor using factor
  have := UniqueFactorizationMonoid.fintypeSubtypeDvd (span {D}) (by simpa using hD)
  obtain ⟨Z, -, Z_finite, hZ⟩ := Set.Finite.exists_subset_finite_image_eq
    (f := fun z ↦ (I z, ClassGroup.mk0 (L z))) (s := .univ) (Set.toFinite _) le_rfl
  have := Subgroup.finiteIndex_range_powMonoidHom_of_fg Rˣ two_ne_zero
  let squareClass := Rˣ ⧸ (powMonoidHom 2 : Rˣ →* Rˣ).range
  refine ⟨Set.image2 (fun (c : squareClass) w ↦ c.out * w.1) .univ Z,
    Set.finite_univ.image2 _ Z_finite, ?_, fun z q c N hz hc hzq ↦ ?_⟩
  · rintro ⟨c, -, w, -, hw⟩
    exact mul_ne_zero c.out.ne_zero w.2.1 hw
  obtain ⟨w, hw, same⟩ := hZ.ge ⟨⟨z, hz, q, c, N, hc, hzq⟩, trivial, rfl⟩
  obtain ⟨same_I, same_class⟩ := Prod.ext_iff.1 same
  obtain ⟨α, β, hα, -, hαβ⟩ := ClassGroup.mk0_eq_mk0_iff.1 same_class.symm
  have associated : Associated (β ^ 2 * w.1) (α ^ 2 * z) := by
    have hI : (I w).1 ≠ 0 := ne_zero_of_dvd_ne_zero (by simpa using hD) (I w).2
    rw [← span_singleton_eq_span_singleton, ← mul_left_inj' hI,
      ← span_singleton_mul_span_singleton, ← span_singleton_mul_span_singleton, mul_assoc,
      mul_assoc, factor, show I w = I _ from same_I, factor ⟨z, hz, q, c, N, hc, hzq⟩,
      ← span_singleton_pow, ← span_singleton_pow, ← mul_pow, ← mul_pow, hαβ]
  obtain ⟨u, hu⟩ := associated
  obtain ⟨⟨_, s, rfl⟩, hs⟩ := QuotientGroup.mk_out_eq_mul (powMonoidHom 2 : Rˣ →* Rˣ).range u
  refine ⟨_, ⟨(u : squareClass), trivial, w, hw, rfl⟩, ?_⟩
  have square : (u * s * β * w.1) ^ 2 = α ^ 2 * ((u : squareClass).out * w.1 * z) := by
    rw [hs]
    push_cast [powMonoidHom_apply]
    linear_combination u * s ^ 2 * w.1 * hu
  obtain ⟨t, ht⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 ⟨_, square⟩
  exact ⟨t, mul_left_cancel₀ (pow_ne_zero 2 hα) (by rw [← square, ht]; ring)⟩

variable {K : Type} [Field K] [NumberField K] {p : ℕ}

/-- For a finite set `S` of primes there is a natural number `p ≠ 0` whose powers clear the
denominators of all `S`-integers. -/
theorem exists_isIntegral_pow_mul {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    ∃ p : ℕ, p ≠ 0 ∧ ∀ x ∈ S.integer K, ∃ N : ℕ, IsIntegral ℤ (p ^ N * x) := by
  -- Take the product of the norms. A denominator `s` of `x` lies only in primes of `S`.
  refine ⟨∏ v ∈ hS.toFinset, absNorm v.asIdeal,
    Finset.prod_ne_zero_iff.2 fun v _ ↦ absNorm_eq_zero_iff.not.2 v.ne_bot, fun x hx ↦ ?_⟩
  obtain ⟨⟨a, s, hs⟩, ha⟩ := exists_mul_algebraMap_eq_algebraMap _ S K ⟨x, hx⟩
  obtain ⟨outside, hs⟩ := (Localization.mem_submonoid_iff S).1 hs
  obtain ⟨N, hN⟩ : ((∏ v ∈ hS.toFinset, absNorm v.asIdeal : ℕ) : 𝓞 K) ∈ (span {s}).radical := by
    rw [radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hP, prime⟩
    have mem : s ∈ P := (span_singleton_le_iff_mem P).1 hP
    let v : HeightOneSpectrum (𝓞 K) := ⟨P, prime, fun h ↦ nonZeroDivisors.ne_zero hs (by simp_all)⟩
    have hv : v ∈ hS.toFinset := hS.mem_toFinset.2 (by_contra fun hv ↦ outside v hv mem)
    exact mem_of_dvd _ (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem _ hv)) (absNorm_mem P)
  obtain ⟨c, hc⟩ := mem_span_singleton'.1 hN
  have ha : x * algebraMap _ K s = algebraMap _ K a := congrArg Subtype.val ha
  refine ⟨N, ?_⟩
  convert (c * a).isIntegral_coe using 1
  rw [← map_natCast (algebraMap (𝓞 K) K), ← map_pow, ← hc, map_mul, map_mul, ← ha]
  ring

/-- Let `h (r) ≠ 0` and let `x ≠ r` be integral away from `p ≠ 0`. If `(x - r) h (x)` is a square,
then `x = r + u ^ 2 / e` with `u` integral away from `p` and `e` in a finite set of nonzero elements
independent of `x`. -/
theorem exists_finite_eq_add_sq_div (hp : p ≠ 0) {r : K} {h : K[X]} (hr : h.eval r ≠ 0) :
    ∃ E : Set K, E.Finite ∧ 0 ∉ E ∧ ∀ x : K, (∃ N : ℕ, IsIntegral ℤ (p ^ N * x)) → x ≠ r →
      IsSquare ((x - r) * h.eval x) →
      ∃ e ∈ E, ∃ u : K, (∃ N : ℕ, IsIntegral ℤ (p ^ N * u)) ∧ x = r + e⁻¹ * u ^ 2 := by
  -- Clear denominators: with `t = d (x - r)` we have `b h (x) / d = G (t) = t Q (t) + G (0)` for an
  -- integral polynomial `G`, and `z = m ^ 2 t` is an integer for a power `m` of `p`.
  obtain ⟨ρ, d, hd, rfl⟩ : ∃ ρ d : 𝓞 K, d ∈ (𝓞 K)⁰ ∧ (ρ / d : K) = r := by
    simpa using IsFractionRing.div_surjective (A := 𝓞 K) r
  have hd : (d : K) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hd
  obtain ⟨G, b, hb, hG⟩ : ∃ G : (𝓞 K)[X], ∃ b ∈ (𝓞 K)⁰, G.map (algebraMap _ K) =
      b • (C (d : K)⁻¹ * h.comp (C (ρ / d : K) + C (d : K)⁻¹ * X)) :=
    ⟨_, IsLocalization.integerNormalization_spec _ _⟩
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have split (t : K) :
      t * aeval t G.divX + G.coeff 0 = b * ((d : K)⁻¹ * h.eval (ρ / d + (d : K)⁻¹ * t)) := by
    have := congrArg (eval t) hG
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply _ K, eval_map_algebraMap,
      ← G.X_mul_divX_add] at this
    simpa [-X_mul_divX_add] using this
  have hG₀ : G.coeff 0 ≠ 0 := fun h₀ ↦ by simpa [h₀, hb, hd, hr] using split 0
  obtain ⟨A, A_finite, hA, square⟩ :=
    exists_finite_isSquare_mul (mul_ne_zero (mul_ne_zero hb hG₀) (Nat.cast_ne_zero.2 hp))
  refine ⟨(fun a : 𝓞 K ↦ (a * d : K)) '' A, A_finite.image _, ?_, fun x ⟨N, hN⟩ hx ⟨y, hy⟩ ↦ ?_⟩
  · rintro ⟨a, ha, h₀⟩
    obtain rfl : a = 0 := by simpa [hd] using h₀
    exact hA ha
  have hp : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp
  obtain ⟨ξ, hξ⟩ : ∃ ξ : 𝓞 K, ξ = p ^ N * x := ⟨⟨_, hN⟩, rfl⟩
  obtain ⟨t, ζ, ht, hζ⟩ : ∃ (t : K) (ζ : 𝓞 K), x = ρ / d + (d : K)⁻¹ * t ∧ ζ = p ^ N * t :=
    ⟨d * x - ρ, d * ξ - p ^ N * ρ, by field, by push_cast [hξ]; ring⟩
  obtain ⟨M, z, q, hz, hq⟩ : ∃ (M : ℕ) (z q : 𝓞 K),
      z = (p ^ M) ^ 2 * t ∧ (q : K) = (p ^ M) ^ 2 * aeval t G.divX := by
    refine ⟨N * (G.divX.natDegree + 1), (p ^ N) ^ (2 * G.divX.natDegree + 1) * ζ,
      (p ^ N) ^ (G.divX.natDegree + 2) * (G.divX.scaleRoots (p ^ N)).eval ζ, ?_, ?_⟩
    · push_cast [hζ]
      ring
    · have := scaleRoots_eval₂_mul (p := G.divX) (algebraMap (𝓞 K) K) t (p ^ N)
      rw [map_pow, map_natCast, ← hζ, eval₂_at_apply, ← aeval_def] at this
      push_cast [this]
      ring
  have hz₀ : z ≠ 0 := fun h₀ ↦ hx (by simp_all)
  have integral :
      ((p ^ M) ^ 3 * b * y : K) ^ 2 = (z * (z * (b * q) + (p ^ M) ^ 4 * b * G.coeff 0) : 𝓞 K) := by
    have value := split t
    rw [← ht] at value
    push_cast [hz, hq]
    linear_combination (p ^ M) ^ 6 * b * (-b * hy + b * h.eval x * ht - t * value)
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := 𝓞 K)
    two_pos (by rw [integral]; exact isIntegral_algebraMap)
  obtain ⟨a, ha, u, hu⟩ := square z (b * q) ((p ^ M) ^ 4 * b * G.coeff 0) (M * 4 + 1) hz₀
    ⟨(b * G.coeff 0) ^ (M * 4) * p, by ring⟩
    ⟨w, RingOfIntegers.ext (by simp [← integral, ← hw, sq])⟩
  have ha₀ : (a : K) ≠ 0 := by simpa using ne_of_mem_of_not_mem ha hA
  have hu : (u : K) ^ 2 = a * z := by exact_mod_cast (hu.trans (sq u).symm).symm
  refine ⟨_, ⟨a, ha, rfl⟩, u / p ^ M, ⟨M, ?_⟩, ?_⟩
  · rw [mul_div_cancel₀ _ (pow_ne_zero M hp)]
    exact u.isIntegral_coe
  · rw [ht, div_pow, hu, hz]
    field

/-- If `h` is separable and `h (r) ≠ 0`, then `h (r + c u ^ 2)` is separable in `u`. -/
theorem separable_comp_add_sq {r c : K} {h : K[X]} (separable : h.Separable) (hr : h.eval r ≠ 0)
    (hc : c ≠ 0) : (h.comp (C r + C c * X ^ 2)).Separable := by
  have coprime_X : IsCoprime (h.comp (C r + C c * X ^ 2)) X :=
    ((irreducible_X.coprime_iff_not_dvd).2 (by simpa [X_dvd_iff, coeff_zero_eq_eval_zero])).symm
  have inner : derivative (C r + C c * X ^ 2) = C (c * 2) * X := by
    simp [mul_assoc, C_ofNat, one_add_one_eq_two]
  rw [separable_def, derivative_comp, inner]
  refine .mul_right ?_ (IsCoprime.map separable (compRingHom _))
  exact (isCoprime_mul_unit_left_right (isUnit_C.2 (by simpa)) _ _).2 coprime_X

/-- **Descent to degree `2 n`.** Let `p ≠ 0`. Suppose that over every number field each squarefree
polynomial of degree `2 n` takes square values at finitely many elements integral away from `p`.
Then so does each squarefree polynomial of degree `n + 1`. -/
theorem finite_isSquare_eval_of_double (hp : p ≠ 0) {n : ℕ}
    (double : ∀ (L : Type) [Field L] [NumberField L] (g : L[X]), Squarefree g →
      g.natDegree = 2 * n →
      {u : L | (∃ N : ℕ, IsIntegral ℤ (p ^ N * u)) ∧ IsSquare (g.eval u)}.Finite)
    {f : K[X]} (squarefree : Squarefree f) (degree : f.natDegree = n + 1) :
    {x : K | (∃ N : ℕ, IsIntegral ℤ (p ^ N * x)) ∧ IsSquare (f.eval x)}.Finite := by
  -- Over the splitting field `f = (X - r) h`, and `x = r + u ^ 2 / e` makes
  -- `f (x) / u ^ 2 = h (r + u ^ 2 / e) / e` a square.
  let L := f.SplittingField
  have : NumberField L := .of_module_finite K L
  have separable : (f.map (algebraMap K L)).Separable :=
    (PerfectField.separable_iff_squarefree.2 squarefree).map
  obtain ⟨r, hr⟩ := (SplittingField.splits f).exists_eval_eq_zero
    (by rw [degree_map]; exact (natDegree_pos_iff_degree_pos.1 (by omega)).ne')
  obtain ⟨h, hf⟩ := dvd_iff_isRoot.2 hr
  rw [hf] at separable
  have hr : h.eval r ≠ 0 := fun h₀ ↦ by
    have coprime := separable.isCoprime.map (evalRingHom r)
    simp [h₀] at coprime
  have degree_h : h.natDegree = n := by
    have := natDegree_map (algebraMap K L) (p := f)
    rw [hf, natDegree_mul (X_sub_C_ne_zero r) (by rintro rfl; simp at hr),
      natDegree_X_sub_C] at this
    omega
  obtain ⟨E, E_finite, hE, descent⟩ := exists_finite_eq_add_sq_div hp hr
  have finite (e : L) (he : e ∈ E) : {u : L | (∃ N : ℕ, IsIntegral ℤ (p ^ N * u)) ∧
      IsSquare ((C e⁻¹ * h.comp (C r + C e⁻¹ * X ^ 2)).eval u)}.Finite := by
    have he : e⁻¹ ≠ 0 := inv_ne_zero (ne_of_mem_of_not_mem he hE)
    refine double L _ (Separable.squarefree (.unit_mul (isUnit_C.2 he.isUnit) ?_)) ?_
    · exact separable_comp_add_sq separable.of_mul_right hr he
    · rw [natDegree_C_mul he, natDegree_comp, natDegree_C_add, natDegree_C_mul_X_pow _ _ he,
        degree_h, mul_comm]
  refine (((E_finite.biUnion fun e he ↦ (finite e he).image fun u ↦ r + e⁻¹ * u ^ 2).insert
    r).preimage (algebraMap K L).injective.injOn).subset fun x ⟨⟨N, hN⟩, hx⟩ ↦ ?_
  have square : IsSquare ((algebraMap K L x - r) * h.eval (algebraMap K L x)) := by
    have := hx.map (algebraMap K L)
    rwa [← eval_map_apply, hf, eval_mul, eval_sub, eval_X, eval_C] at this
  refine (eq_or_ne _ r).imp_right fun hxr ↦ ?_
  obtain ⟨e, he, u, integral, hu⟩ :=
    descent _ ⟨N, by simpa using map_isIntegral_int (algebraMap K L) hN⟩ hxr square
  have hu₀ : u ≠ 0 := fun h₀ ↦ hxr (by simpa [h₀] using hu)
  have value : (C e⁻¹ * h.comp (C r + C e⁻¹ * X ^ 2)).eval u =
      (r + e⁻¹ * u ^ 2 - r) * h.eval (r + e⁻¹ * u ^ 2) / u ^ 2 := by
    simp only [eval_mul, eval_comp, eval_add, eval_C, eval_pow, eval_X]
    field
  refine Set.mem_biUnion he ⟨u, ⟨integral, ?_⟩, hu.symm⟩
  rw [value, ← hu]
  exact square.div (.sq u)

end Theorems.Bridge
